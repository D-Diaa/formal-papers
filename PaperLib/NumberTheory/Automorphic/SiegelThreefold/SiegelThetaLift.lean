/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Weil Representation and Siegel--Weil Theta Kernel for $(\mathrm{O}(V), \mathrm{Sp}_4)$

Standalone textbook foundations of the genus-$2$ Weil representation and Siegel--Weil theta
correspondence for the dual reductive pair $(\mathrm{O}(V), \mathrm{Sp}_4)$ over an
even-dimensional quadratic space $(V, Q)$ of dimension $2m$, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ThetaLiftHalfInt`, `ThetaLiftHalfInt.disc`, `ThetaLiftHalfInt.IsPosSemiDef`,
  `ThetaLiftHalfInt.IsPosDef`, `ThetaLiftHalfInt.toRealMat`, `ThetaLiftHalfInt.gl2Act`:
  half-integral binary forms $\Lambda_2$, Sylvester positivity, and $\mathrm{GL}_2$ action.
* `thetaLiftDoubledGram`, `thetaLiftMomentForm`, `thetaLiftRightAct`, `thetaLiftSymTrace`,
  `thetaLiftSiegelLevi`, `thetaLiftSiegelUnip`, `thetaLiftWeylElem`: quadratic moment map and
  Siegel parabolic generators in `Matrix.symplecticGroup (Fin 2) R`.
* `ThetaLiftSchwartz`, `thetaLiftSchwartzInner`, `thetaLiftWeilOrtho`, `thetaLiftWeilLevi`,
  `thetaLiftWeilUnip`, `thetaLiftWeilWeyl`: Schwartz--Bruhat space $\mathcal{S}(V^2)$ and Weil
  representation operators.
* `ThetaLiftEvenLattice`, `thetaLiftRepFinset`, `thetaLiftRepCount`, `ThetaLiftUpperHalf`,
  `thetaLiftExpKernel`, `thetaLiftWeightedCoeff`, `thetaLiftThetaKernel`, `thetaLiftGenusAvg`:
  even positive-definite lattices, representation counts, Siegel--Weil kernel, and genus average.

## Main results

* `thetaLift_doubledGram_ortho`, `thetaLift_doubledGram_rightAct`,
  `thetaLift_posDef_disc_nonneg`, `thetaLift_posDef_disc_pos_iff`,
  `thetaLiftSiegelLevi_conj_unip`: moment-map equivariance and Siegel parabolic relations.
* `thetaLiftWeilOrtho_comm_levi`, `thetaLiftWeilOrtho_comm_unip`,
  `thetaLiftWeilOrtho_comm_weyl`, `thetaLiftWeilLevi_comp_unip`,
  `thetaLiftSchwartzInner_ortho`, `thetaLiftSchwartzInner_unip`, `thetaLiftSchwartzInner_levi`:
  dual reductive pair commutation, Siegel parabolic Weil laws, and unitarity on $\mathcal{S}(V^2)$.
* `thetaLiftRepCount_pos_iff`, `thetaLiftRepCount_zero`, `thetaLiftRepCount_gl2Act`,
  `thetaLift_norm_expKernel_lt_one`, `thetaLiftWeightedCoeff_pos_iff`,
  `thetaLiftGenusAvg_pos_iff`, `thetaLift_ground_diag2_rep_pos`,
  `thetaLift_ground_diag2_sharpness_neg`: representation invariance, exponential decay on
  $\mathbb{H}_2$, Siegel--Weil positivity, and rank-$4$ realization.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. **111** (1964), 143--211,
  doi:10.1007/bf02391012.
* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. **113**
  (1965), 1--87, doi:10.1007/bf02391774.
* S. S. Kudla and S. Rallis, *A regularized Siegel--Weil formula: the first term identity*,
  Ann. of Math. **140** (1994), 1--80, doi:10.2307/2118540.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

open scoped Matrix

/-! ### 1. Half-Integral Binary Quadratic Forms $\Lambda_2$ and $\mathrm{GL}_2$-Action -/

section HalfIntegralForms

/-- Half-integral symmetric $2 \times 2$ matrix $T = \begin{pmatrix} n & r/2 \\ r/2 & m
\end{pmatrix}$ with $(n, r, m) \in \mathbb{Z}^3$. -/
@[ext]
structure ThetaLiftHalfInt where
  /-- Top-left diagonal entry $n \in \mathbb{Z}$. -/
  n : ℤ
  /-- Doubled off-diagonal entry $r \in \mathbb{Z}$. -/
  r : ℤ
  /-- Bottom-right diagonal entry $m \in \mathbb{Z}$. -/
  m : ℤ
  deriving DecidableEq

namespace ThetaLiftHalfInt

/-- Zero half-integral binary quadratic form. -/
@[expose]
def zeroForm : ThetaLiftHalfInt := ⟨0, 0, 0⟩

/-- Four times the determinant $\Delta(T) = 4 n m - r^2 \in \mathbb{Z}$. -/
@[expose]
def disc (T : ThetaLiftHalfInt) : ℤ := 4 * T.n * T.m - T.r ^ 2

/-- Positive-semidefiniteness predicate $T \ge 0$ on $\Lambda_2$. -/
@[expose]
def IsPosSemiDef (T : ThetaLiftHalfInt) : Prop :=
  0 ≤ T.n ∧ 0 ≤ T.m ∧ 0 ≤ T.disc

/-- Positive-definiteness predicate $T > 0$ on $\Lambda_2^+$. -/
@[expose]
def IsPosDef (T : ThetaLiftHalfInt) : Prop :=
  0 < T.n ∧ 0 < T.disc

/-- Real $2 \times 2$ symmetric matrix realization $\begin{pmatrix} n & r/2 \\ r/2 & m
\end{pmatrix}$. -/
@[expose]
noncomputable def toRealMat (T : ThetaLiftHalfInt) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (T.n : ℝ)
    | 0, 1 => (T.r : ℝ) / 2
    | 1, 0 => (T.r : ℝ) / 2
    | 1, 1 => (T.m : ℝ)

/-- Complex $2 \times 2$ symmetric matrix realization of $T \in \Lambda_2$. -/
@[expose]
noncomputable def toComplexMat (T : ThetaLiftHalfInt) : Matrix (Fin 2) (Fin 2) ℂ :=
  T.toRealMat.map Complex.ofReal

/-- Right congruence action $T[U] = U^{\mathsf{T}} T U$ of $U \in M_2(\mathbb{Z})$ on
$\Lambda_2$. -/
@[expose]
def gl2Act (T : ThetaLiftHalfInt) (U : Matrix (Fin 2) (Fin 2) ℤ) : ThetaLiftHalfInt where
  n := T.n * U 0 0 ^ 2 + T.r * U 0 0 * U 1 0 + T.m * U 1 0 ^ 2
  r := 2 * T.n * U 0 0 * U 0 1 + T.r * (U 0 0 * U 1 1 + U 1 0 * U 0 1) +
    2 * T.m * U 1 0 * U 1 1
  m := T.n * U 0 1 ^ 2 + T.r * U 0 1 * U 1 1 + T.m * U 1 1 ^ 2

/-- Symmetry of the real matrix realization `toRealMat T`. -/
theorem toRealMat_isSymm (T : ThetaLiftHalfInt) : T.toRealMat.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Exact determinant formula $\det(T) = \Delta(T) / 4$. -/
theorem det_toRealMat (T : ThetaLiftHalfInt) : T.toRealMat.det = (T.disc : ℝ) / 4 := by
  rw [Matrix.det_fin_two]
  simp only [toRealMat, Matrix.of_apply, disc, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat]
  ring

/-- Every positive-definite half-integral form is positive-semidefinite. -/
theorem isPosSemiDef_of_isPosDef {T : ThetaLiftHalfInt} (hT : T.IsPosDef) :
    T.IsPosSemiDef := by
  refine ⟨hT.1.le, ?_, hT.2.le⟩
  have hd : 0 < 4 * T.n * T.m - T.r ^ 2 := hT.2
  nlinarith [hT.1, sq_nonneg T.r]

/-- Sylvester's criterion: `T.IsPosDef` holds if and only if `T.toRealMat` is positive
definite. -/
theorem isPosDef_iff_posDef (T : ThetaLiftHalfInt) : T.IsPosDef ↔ T.toRealMat.PosDef := by
  constructor
  · intro hT
    have hH : T.toRealMat.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact T.toRealMat_isSymm.eq
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
    have hn : (0 : ℝ) < (T.n : ℝ) := Int.cast_pos.mpr hT.1
    have hd : (0 : ℝ) < (T.disc : ℝ) := Int.cast_pos.mpr hT.2
    have hquad : 4 * (T.n : ℝ) * (star v ⬝ᵥ (T.toRealMat *ᵥ v)) =
        (2 * (T.n : ℝ) * v 0 + (T.r : ℝ) * v 1) ^ 2 + (T.disc : ℝ) * (v 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, toRealMat, Matrix.of_apply,
        star_trivial, disc, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; ring
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i <;> assumption)
      rw [hv1] at hquad
      have hnz : 2 * (T.n : ℝ) * v 0 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hn.ne') hv0
      nlinarith [sq_pos_of_ne_zero hnz]
    · nlinarith [sq_nonneg (2 * (T.n : ℝ) * v 0 + (T.r : ℝ) * v 1),
        mul_pos hd (sq_pos_of_ne_zero hv1)]
  · intro hP
    have h00 : (0 : ℝ) < (T.n : ℝ) := by simpa [toRealMat] using hP.diag_pos (i := 0)
    have hdet : 0 < (T.disc : ℝ) / 4 := by simpa [T.det_toRealMat] using hP.det_pos
    exact ⟨Int.cast_pos.mp h00, Int.cast_pos.mp (by linarith : (0 : ℝ) < (T.disc : ℝ))⟩

/-- Identity matrix acts trivially under `gl2Act`. -/
theorem gl2Act_one (T : ThetaLiftHalfInt) : T.gl2Act 1 = T := by ext <;> simp [gl2Act]

/-- Right action law `T[U₁ * U₂] = (T[U₁])[U₂]`. -/
theorem gl2Act_mul (T : ThetaLiftHalfInt) (U₁ U₂ : Matrix (Fin 2) (Fin 2) ℤ) :
    T.gl2Act (U₁ * U₂) = (T.gl2Act U₁).gl2Act U₂ := by
  ext <;> simp only [gl2Act, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Exact discriminant transformation $\Delta(T[U]) = (\det U)^2 \Delta(T)$. -/
theorem disc_gl2Act (T : ThetaLiftHalfInt) (U : Matrix (Fin 2) (Fin 2) ℤ) :
    (T.gl2Act U).disc = U.det ^ 2 * T.disc := by
  simp only [disc, gl2Act, Matrix.det_fin_two]; ring

/-- Unimodular congruence $U \in \mathrm{GL}_2(\mathbb{Z})$ preserves positive definiteness. -/
theorem isPosDef_gl2Act {T : ThetaLiftHalfInt} (hT : T.IsPosDef)
    (U : Matrix (Fin 2) (Fin 2) ℤ) (hU : U.det ^ 2 = 1) : (T.gl2Act U).IsPosDef := by
  have hd : 0 < (T.gl2Act U).disc := by rw [disc_gl2Act, hU, one_mul]; exact hT.2
  refine ⟨?_, hd⟩
  have hcol : U 0 0 ≠ 0 ∨ U 1 0 ≠ 0 := by
    by_contra hc; push Not at hc
    have h0 : U.det = 0 := by rw [Matrix.det_fin_two, hc.1, hc.2]; ring
    rw [h0] at hU; norm_num at hU
  have hident : 4 * T.n * (T.gl2Act U).n =
      (2 * T.n * U 0 0 + T.r * U 1 0) ^ 2 + T.disc * U 1 0 ^ 2 := by simp only [gl2Act, disc]; ring
  have hpos : 0 < 4 * T.n * (T.gl2Act U).n := by
    rw [hident]
    by_cases h1 : U 1 0 = 0
    · have h0 : U 0 0 ≠ 0 := hcol.resolve_right (not_not.mpr h1)
      rw [h1]
      have hnz : 2 * T.n * U 0 0 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hT.1.ne') h0
      nlinarith [sq_pos_of_ne_zero hnz]
    · nlinarith [sq_nonneg (2 * T.n * U 0 0 + T.r * U 1 0), mul_pos hT.2 (sq_pos_of_ne_zero h1)]
  nlinarith [hT.1]

end ThetaLiftHalfInt

end HalfIntegralForms

/-! ### 2. Quadratic Moment Map and Dual Pair $(\mathrm{O}(V), \mathrm{GL}_2)$ Equivariance -/

section QuadraticMomentMap

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Right action of $a \in M_2(R)$ on pairs $v = (v_0, v_1) \in V^2$, sending
$(v \cdot a)_j = \sum_{i=0}^1 a_{ij} v_i$. -/
@[expose]
def thetaLiftRightAct (v : Fin 2 → V) (a : Matrix (Fin 2) (Fin 2) R) : Fin 2 → V :=
  fun j ↦ ∑ i : Fin 2, a i j • v i

private lemma thetaLift_quad_lincomb (Q : QuadraticForm R V) (v₀ v₁ : V) (c₁ c₂ : R) :
    Q (c₁ • v₀ + c₂ • v₁) =
      c₁ ^ 2 * Q v₀ + c₁ * c₂ * QuadraticMap.polar Q v₀ v₁ + c₂ ^ 2 * Q v₁ := by
  have hadd : Q (c₁ • v₀ + c₂ • v₁) =
      Q (c₁ • v₀) + Q (c₂ • v₁) + QuadraticMap.polar Q (c₁ • v₀) (c₂ • v₁) := by
    simp [QuadraticMap.polar]
  rw [hadd, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, Q.map_smul, Q.map_smul]
  simp only [smul_eq_mul]; ring

/-- The identity matrix acts trivially under `thetaLiftRightAct`. -/
theorem thetaLiftRightAct_one (v : Fin 2 → V) :
    thetaLiftRightAct v (1 : Matrix (Fin 2) (Fin 2) R) = v := by
  funext j
  fin_cases j <;> simp [thetaLiftRightAct, Matrix.one_apply]

/-- Right action associativity $(v \cdot a) \cdot b = v \cdot (a b)$. -/
theorem thetaLiftRightAct_mul (v : Fin 2 → V) (a b : Matrix (Fin 2) (Fin 2) R) :
    thetaLiftRightAct (thetaLiftRightAct v a) b = thetaLiftRightAct v (a * b) := by
  funext j
  simp only [thetaLiftRightAct, Matrix.mul_apply, Fin.sum_univ_two, smul_add, add_smul, smul_smul]
  simp only [mul_comm]
  abel

/-- Left linear maps on $V$ commute with the right $\mathrm{GL}_2$-action on $V^2$. -/
theorem thetaLift_linearMap_rightAct_comm (f : V →ₗ[R] V) (v : Fin 2 → V)
    (a : Matrix (Fin 2) (Fin 2) R) :
    (fun j ↦ f (thetaLiftRightAct v a j)) = thetaLiftRightAct (fun j ↦ f (v j)) a := by
  funext j; simp [thetaLiftRightAct, map_smul]

/-- Doubled Gram matrix $2 T(v_0, v_1) = \begin{pmatrix} 2 Q(v_0) & B_Q(v_0, v_1) \\
B_Q(v_0, v_1) & 2 Q(v_1) \end{pmatrix}$ of a pair $v \in V^2$. -/
@[expose]
def thetaLiftDoubledGram (Q : QuadraticForm R V) (v : Fin 2 → V) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ QuadraticMap.polar Q (v i) (v j)

/-- Symmetry of the doubled Gram matrix `thetaLiftDoubledGram Q v`. -/
theorem thetaLift_doubledGram_isSymm (Q : QuadraticForm R V) (v : Fin 2 → V) :
    (thetaLiftDoubledGram Q v).IsSymm := by
  ext i j; simp [thetaLiftDoubledGram, QuadraticMap.polar_comm]

/-- Diagonal entries of `thetaLiftDoubledGram Q v` equal $2 Q(v_i)$. -/
theorem thetaLift_doubledGram_diag (Q : QuadraticForm R V) (v : Fin 2 → V) (i : Fin 2) :
    thetaLiftDoubledGram Q v i i = 2 * Q (v i) := by
  simp [thetaLiftDoubledGram, QuadraticMap.polar_self, two_smul, two_mul]

/-- **Orthogonal Invariance of the Moment Map**: every isometry $h \in \mathrm{O}(V, Q)$ preserves
`thetaLiftDoubledGram`. -/
theorem thetaLift_doubledGram_ortho (Q : QuadraticForm R V) (h : Q.IsometryEquiv Q)
    (v : Fin 2 → V) :
    thetaLiftDoubledGram Q (fun i ↦ h (v i)) = thetaLiftDoubledGram Q v := by
  ext i j
  simp only [thetaLiftDoubledGram, Matrix.of_apply, QuadraticMap.polar]
  rw [← map_add, h.map_app, h.map_app, h.map_app]

/-- **$\mathrm{GL}_2$-Equivariance of the Moment Map**: acting on $V^2$ on the right by $a$
transforms the doubled Gram matrix by congruence $a^{\mathsf{T}} (2 T(v)) a$. -/
theorem thetaLift_doubledGram_rightAct (Q : QuadraticForm R V) (v : Fin 2 → V)
    (a : Matrix (Fin 2) (Fin 2) R) :
    thetaLiftDoubledGram Q (thetaLiftRightAct v a) = aᵀ * thetaLiftDoubledGram Q v * a := by
  ext i j
  simp only [thetaLiftDoubledGram, thetaLiftRightAct, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, QuadraticMap.polar_add_left,
    QuadraticMap.polar_add_right, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
    smul_eq_mul]
  ring

/-- Half-integral binary quadratic form $T(v) = (Q(v_0), B_Q(v_0, v_1), Q(v_1)) \in \Lambda_2$
attached to a pair $v \in L^2$ for an integral quadratic form $Q$. -/
@[expose]
def thetaLiftMomentForm {L : Type*} [AddCommGroup L] (Q : QuadraticForm ℤ L)
    (v : Fin 2 → L) : ThetaLiftHalfInt where
  n := Q (v 0)
  r := QuadraticMap.polar Q (v 0) (v 1)
  m := Q (v 1)

/-- Moment form of a rank-$1$ degenerate pair $(x, 0)$ is $\mathrm{diag}(Q(x), 0)$. -/
@[simp]
theorem thetaLift_momentForm_diagZero {L : Type*} [AddCommGroup L] (Q : QuadraticForm ℤ L)
    (x : L) : thetaLiftMomentForm Q ![x, 0] = ⟨Q x, 0, 0⟩ := by
  ext <;> simp [thetaLiftMomentForm, QuadraticMap.polar_zero_right]

/-- Orthogonal invariance of the integral moment map `thetaLiftMomentForm`. -/
theorem thetaLift_momentForm_ortho {L : Type*} [AddCommGroup L] (Q : QuadraticForm ℤ L)
    (h : Q.IsometryEquiv Q) (v : Fin 2 → L) :
    thetaLiftMomentForm Q (fun i ↦ h (v i)) = thetaLiftMomentForm Q v := by
  ext
  · simp [thetaLiftMomentForm, h.map_app]
  · simp only [thetaLiftMomentForm, QuadraticMap.polar]; rw [← map_add, h.map_app, h.map_app,
      h.map_app]
  · simp [thetaLiftMomentForm, h.map_app]

/-- Exact $\mathrm{GL}_2(\mathbb{Z})$-equivariance $T(v \cdot U) = T(v)[U]$. -/
theorem thetaLift_momentForm_rightAct {L : Type*} [AddCommGroup L] (Q : QuadraticForm ℤ L)
    (v : Fin 2 → L) (U : Matrix (Fin 2) (Fin 2) ℤ) :
    thetaLiftMomentForm Q (thetaLiftRightAct v U) = (thetaLiftMomentForm Q v).gl2Act U := by
  ext
  · simp only [thetaLiftMomentForm, thetaLiftRightAct, Fin.sum_univ_two, ThetaLiftHalfInt.gl2Act,
      thetaLift_quad_lincomb]; ring
  · simp only [thetaLiftMomentForm, thetaLiftRightAct, Fin.sum_univ_two, ThetaLiftHalfInt.gl2Act,
      QuadraticMap.polar_add_left, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
      QuadraticMap.polar_comm Q (v 1) (v 0), smul_eq_mul]; ring
  · simp only [thetaLiftMomentForm, thetaLiftRightAct, Fin.sum_univ_two, ThetaLiftHalfInt.gl2Act,
      thetaLift_quad_lincomb]; ring

/-- Symmetric trace pairing $\mathrm{tr}(b \cdot T(v)) = b_{00} Q(v_0) + b_{01} B_Q(v_0, v_1) +
b_{11} Q(v_1)$ for symmetric $b \in M_2(R)$, avoiding division by $2$. -/
@[expose]
def thetaLiftSymTrace (Q : QuadraticForm R V) (b : Matrix (Fin 2) (Fin 2) R)
    (v : Fin 2 → V) : R :=
  b 0 0 * Q (v 0) + b 0 1 * QuadraticMap.polar Q (v 0) (v 1) + b 1 1 * Q (v 1)

/-- Orthogonal invariance of `thetaLiftSymTrace`. -/
theorem thetaLift_symTrace_ortho (Q : QuadraticForm R V) (h : Q.IsometryEquiv Q)
    (b : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → V) :
    thetaLiftSymTrace Q b (fun i ↦ h (v i)) = thetaLiftSymTrace Q b v := by
  simp only [thetaLiftSymTrace, QuadraticMap.polar]
  rw [← map_add, h.map_app, h.map_app, h.map_app]

/-- Additivity of `thetaLiftSymTrace` in the symmetric matrix $b$. -/
theorem thetaLift_symTrace_add (Q : QuadraticForm R V) (b₁ b₂ : Matrix (Fin 2) (Fin 2) R)
    (v : Fin 2 → V) :
    thetaLiftSymTrace Q (b₁ + b₂) v = thetaLiftSymTrace Q b₁ v + thetaLiftSymTrace Q b₂ v := by
  simp only [thetaLiftSymTrace, Matrix.add_apply]; ring

/-- Vanishing of `thetaLiftSymTrace` at $b = 0$. -/
theorem thetaLift_symTrace_zero (Q : QuadraticForm R V) (v : Fin 2 → V) :
    thetaLiftSymTrace Q 0 v = 0 := by
  simp [thetaLiftSymTrace]

/-- Exact Levi conjugation identity: for symmetric $b \in M_2(R)$ and $a \in M_2(R)$,
$\mathrm{tr}(b \cdot T(v \cdot a)) = \mathrm{tr}((a b a^{\mathsf{T}}) \cdot T(v))$. -/
theorem thetaLift_symTrace_rightAct (Q : QuadraticForm R V) (b : Matrix (Fin 2) (Fin 2) R)
    (hb : b.IsSymm) (a : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → V) :
    thetaLiftSymTrace Q b (thetaLiftRightAct v a) = thetaLiftSymTrace Q (a * b * aᵀ) v := by
  have hb10 : b 1 0 = b 0 1 := by
    simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 1) hb.eq
  simp only [thetaLiftSymTrace, thetaLiftRightAct, Fin.sum_univ_two, thetaLift_quad_lincomb,
    QuadraticMap.polar_add_left, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
    QuadraticMap.polar_comm Q (v 1) (v 0), Matrix.mul_apply, Matrix.transpose_apply,
    hb10, smul_eq_mul, two_smul]
  ring

private lemma thetaLift_real_complete_square {W : Type*} [AddCommGroup W] [Module ℝ W]
    (Q : QuadraticForm ℝ W) (v : Fin 2 → W) (c₀ c₁ : ℝ) :
    4 * Q (v 0) * Q (c₀ • v 0 + c₁ • v 1) =
      (2 * Q (v 0) * c₀ + QuadraticMap.polar Q (v 0) (v 1) * c₁) ^ 2 +
        (4 * Q (v 0) * Q (v 1) - QuadraticMap.polar Q (v 0) (v 1) ^ 2) * c₁ ^ 2 := by
  rw [thetaLift_quad_lincomb]; ring

/-- Cauchy--Schwarz inequality for positive-definite real quadratic spaces:
$4 Q(v_0) Q(v_1) - B_Q(v_0, v_1)^2 \ge 0$. -/
theorem thetaLift_posDef_disc_nonneg {W : Type*} [AddCommGroup W] [Module ℝ W]
    (Q : QuadraticForm ℝ W) (hQ : ∀ x : W, x ≠ 0 → 0 < Q x) (v : Fin 2 → W) :
    0 ≤ 4 * Q (v 0) * Q (v 1) - QuadraticMap.polar Q (v 0) (v 1) ^ 2 := by
  by_cases hv0 : v 0 = 0
  · simp [hv0, QuadraticMap.polar_zero_left]
  · have hq0 : 0 < Q (v 0) := hQ (v 0) hv0
    let t : ℝ := -QuadraticMap.polar Q (v 0) (v 1) / (2 * Q (v 0))
    have hnonneg : 0 ≤ Q (t • v 0 + (1 : ℝ) • v 1) := by
      by_cases hz : t • v 0 + (1 : ℝ) • v 1 = 0
      · rw [hz, map_zero]
      · exact (hQ _ hz).le
    have hsq := thetaLift_real_complete_square Q v t 1
    have hlin : 2 * Q (v 0) * t + QuadraticMap.polar Q (v 0) (v 1) * 1 = 0 := by
      simp only [t]; field_simp [hq0.ne']; ring
    rw [hlin] at hsq
    nlinarith

/-- Strict positivity of the moment discriminant on a positive-definite real quadratic space
characterizes linear independence of $(v_0, v_1)$. -/
theorem thetaLift_posDef_disc_pos_iff {W : Type*} [AddCommGroup W] [Module ℝ W]
    (Q : QuadraticForm ℝ W) (hQ : ∀ x : W, x ≠ 0 → 0 < Q x) (v : Fin 2 → W) :
    0 < 4 * Q (v 0) * Q (v 1) - QuadraticMap.polar Q (v 0) (v 1) ^ 2 ↔
      LinearIndependent ℝ v := by
  constructor
  · intro hdisc
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hq0 : 0 < Q (v 0) := by
      by_cases hv0 : v 0 = 0
      · simp [hv0, QuadraticMap.polar_zero_left] at hdisc
      · exact hQ (v 0) hv0
    have hQ0 : Q (c 0 • v 0 + c 1 • v 1) = 0 := by
      rw [show c 0 • v 0 + c 1 • v 1 = 0 by simpa [Fin.sum_univ_two] using hc, map_zero]
    have hident := thetaLift_real_complete_square Q v (c 0) (c 1)
    rw [hQ0, mul_zero] at hident
    have hc1 : c 1 = 0 := by
      by_contra h1
      nlinarith [sq_nonneg (2 * Q (v 0) * c 0 + QuadraticMap.polar Q (v 0) (v 1) * c 1),
        mul_pos hdisc (sq_pos_of_ne_zero h1)]
    have hc0 : c 0 = 0 := by
      rw [hc1] at hident
      have hprod : 2 * Q (v 0) * c 0 = 0 := sq_eq_zero_iff.mp (by linarith)
      exact (mul_eq_zero.mp hprod).resolve_left (by linarith)
    intro i; fin_cases i <;> assumption
  · intro hli
    have hq0 : 0 < Q (v 0) := hQ (v 0) (hli.ne_zero 0)
    let t : ℝ := -QuadraticMap.polar Q (v 0) (v 1) / (2 * Q (v 0))
    have hne : t • v 0 + (1 : ℝ) • v 1 ≠ 0 := fun hz ↦ by
      have h1 := Fintype.linearIndependent_iff.mp hli ![t, 1]
        (by simpa [Fin.sum_univ_two] using hz) 1
      norm_num at h1
    have hpos : 0 < Q (t • v 0 + (1 : ℝ) • v 1) := hQ _ hne
    have hsq := thetaLift_real_complete_square Q v t 1
    have hlin : 2 * Q (v 0) * t + QuadraticMap.polar Q (v 0) (v 1) * 1 = 0 := by
      simp only [t]; field_simp [hq0.ne']; ring
    rw [hlin] at hsq; nlinarith

end QuadraticMomentMap

/-! ### 3. Genus-$2$ Siegel Parabolic Generators in $\mathrm{Sp}_4(R)$ -/

/-- Standard Weyl element $w_2 = J_2 \in \mathrm{Sp}_4(R)$. -/
@[expose]
def thetaLiftWeylElem (R : Type*) [CommRing R] : Matrix.symplecticGroup (Fin 2) R :=
  SymplecticGroup.symJ (Fin 2) R

section SiegelParabolic

variable {R : Type*} [CommRing R]

/-- Siegel Levi embedding $m(a) = \mathrm{diag}(a, (a^{-1})^{\mathsf{T}}) \in \mathrm{Sp}_4(R)$. -/
@[expose]
def thetaLiftSiegelLevi (a : GL (Fin 2) R) : Matrix.symplecticGroup (Fin 2) R :=
  ⟨Matrix.fromBlocks a.1 0 0 (a⁻¹).1ᵀ, by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨by simp, by simp, ?_⟩
    rw [Matrix.transpose_zero, Matrix.zero_mul, sub_zero, ← Matrix.transpose_mul, a.inv_mul,
      Matrix.transpose_one]⟩

/-- Siegel unipotent embedding $n(b) = \begin{pmatrix} I_2 & b \\ 0 & I_2 \end{pmatrix} \in
\mathrm{Sp}_4(R)$ for symmetric $b \in \mathrm{Sym}_2(R)$. -/
@[expose]
def thetaLiftSiegelUnip (b : Matrix (Fin 2) (Fin 2) R) (hb : b.IsSymm) :
    Matrix.symplecticGroup (Fin 2) R :=
  ⟨Matrix.fromBlocks 1 b 0 1, by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    exact ⟨by simp, by simpa using hb.eq, by simp⟩⟩

/-- `thetaLiftSiegelLevi 1 = 1` in $\mathrm{Sp}_4(R)$. -/
theorem thetaLiftSiegelLevi_one : thetaLiftSiegelLevi (1 : GL (Fin 2) R) = 1 := by
  apply Subtype.ext
  change Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0 0 (1 : Matrix _ _ _)ᵀ = 1
  rw [Matrix.transpose_one, Matrix.fromBlocks_one]

/-- Multiplicativity of the Siegel Levi embedding $m(a_1 a_2) = m(a_1) m(a_2)$. -/
theorem thetaLiftSiegelLevi_mul (a₁ a₂ : GL (Fin 2) R) :
    thetaLiftSiegelLevi (a₁ * a₂) = thetaLiftSiegelLevi a₁ * thetaLiftSiegelLevi a₂ := by
  apply Subtype.ext
  change Matrix.fromBlocks (a₁ * a₂).1 0 0 ((a₁ * a₂)⁻¹).1ᵀ =
    Matrix.fromBlocks a₁.1 0 0 (a₁⁻¹).1ᵀ * Matrix.fromBlocks a₂.1 0 0 (a₂⁻¹).1ᵀ
  rw [Matrix.fromBlocks_multiply, mul_inv_rev]
  simp [Matrix.transpose_mul]

/-- `thetaLiftSiegelUnip 0 = 1` in $\mathrm{Sp}_4(R)$. -/
theorem thetaLiftSiegelUnip_zero :
    thetaLiftSiegelUnip (0 : Matrix (Fin 2) (Fin 2) R) Matrix.isSymm_zero = 1 := by
  apply Subtype.ext
  change Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0 0 1 = 1
  exact Matrix.fromBlocks_one

/-- Additivity of the Siegel unipotent embedding $n(b_1 + b_2) = n(b_1) n(b_2)$. -/
theorem thetaLiftSiegelUnip_add {b₁ b₂ : Matrix (Fin 2) (Fin 2) R}
    (hb₁ : b₁.IsSymm) (hb₂ : b₂.IsSymm) :
    thetaLiftSiegelUnip (b₁ + b₂) (hb₁.add hb₂) =
      thetaLiftSiegelUnip b₁ hb₁ * thetaLiftSiegelUnip b₂ hb₂ := by
  apply Subtype.ext
  change Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) (b₁ + b₂) 0 1 =
    Matrix.fromBlocks 1 b₁ 0 1 * Matrix.fromBlocks 1 b₂ 0 1
  rw [Matrix.fromBlocks_multiply]; simp [add_comm]

/-- **Exact Siegel Parabolic Conjugation Law**:
$m(a) n(b) m(a)^{-1} = n(a b a^{\mathsf{T}})$ in $\mathrm{Sp}_4(R)$. -/
theorem thetaLiftSiegelLevi_conj_unip (a : GL (Fin 2) R) {b : Matrix (Fin 2) (Fin 2) R}
    (hb : b.IsSymm) :
    thetaLiftSiegelLevi a * thetaLiftSiegelUnip b hb * (thetaLiftSiegelLevi a)⁻¹ =
      thetaLiftSiegelUnip (a.1 * b * a.1ᵀ)
        (by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hb.eq, Matrix.mul_assoc]) := by
  have hinv : (thetaLiftSiegelLevi a)⁻¹ = thetaLiftSiegelLevi a⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    rw [← thetaLiftSiegelLevi_mul, mul_inv_cancel, thetaLiftSiegelLevi_one]
  rw [hinv]; apply Subtype.ext
  change Matrix.fromBlocks a.1 0 0 (a⁻¹).1ᵀ * Matrix.fromBlocks 1 b 0 1 *
      Matrix.fromBlocks (a⁻¹).1 0 0 ((a⁻¹)⁻¹).1ᵀ =
    Matrix.fromBlocks 1 (a.1 * b * a.1ᵀ) 0 1
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have ha1 : a.1 * (a⁻¹).1 = 1 := a.mul_inv
  have ha2 : (a⁻¹).1ᵀ * a.1ᵀ = 1 := by rw [← Matrix.transpose_mul, ha1, Matrix.transpose_one]
  simp only [inv_inv, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
    ha1, ha2, Matrix.mul_assoc]

end SiegelParabolic

/-! ### 4. Schwartz--Bruhat Space $\mathcal{S}(V^2)$ and Weil Representation Operators -/

section SchwartzInner

variable {V : Type*}

/-- Finitely-supported Schwartz--Bruhat test space $\mathcal{S}(V^2)$ on pairs $V^2$. -/
abbrev ThetaLiftSchwartz (V : Type*) : Type _ := (Fin 2 → V) →₀ ℂ

/-- Hermitian $L^2$ inner product $\langle \phi_1, \phi_2 \rangle = \sum_{v \in V^2}
\overline{\phi_1(v)} \phi_2(v)$ on $\mathcal{S}(V^2)$. -/
@[expose]
noncomputable def thetaLiftSchwartzInner (φ₁ φ₂ : ThetaLiftSchwartz V) : ℂ :=
  φ₁.sum fun v c ↦ star c * φ₂ v

/-- Conjugate symmetry of `thetaLiftSchwartzInner`. -/
theorem thetaLiftSchwartzInner_conj_symm (φ₁ φ₂ : ThetaLiftSchwartz V) :
    star (thetaLiftSchwartzInner φ₁ φ₂) = thetaLiftSchwartzInner φ₂ φ₁ := by
  classical
  let s := φ₁.support ∪ φ₂.support
  have h1 : thetaLiftSchwartzInner φ₁ φ₂ = ∑ v ∈ s, star (φ₁ v) * φ₂ v := by
    refine Finset.sum_subset Finset.subset_union_left fun v _ hv ↦ ?_
    simp [Finsupp.notMem_support_iff.mp hv]
  have h2 : thetaLiftSchwartzInner φ₂ φ₁ = ∑ v ∈ s, star (φ₂ v) * φ₁ v := by
    refine Finset.sum_subset Finset.subset_union_right fun v _ hv ↦ ?_
    simp [Finsupp.notMem_support_iff.mp hv]
  rw [h1, h2, star_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [star_mul, star_star, mul_comm]

/-- Positivity of the self-inner product $\langle \phi, \phi \rangle$ on $\mathcal{S}(V^2)$. -/
theorem thetaLiftSchwartzInner_self_pos_iff (φ : ThetaLiftSchwartz V) :
    0 < (thetaLiftSchwartzInner φ φ).re ↔ φ ≠ 0 := by
  have hre : (thetaLiftSchwartzInner φ φ).re =
      ∑ v ∈ φ.support, ((φ v).re ^ 2 + (φ v).im ^ 2) := by
    rw [thetaLiftSchwartzInner, Finsupp.sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [hre]
  constructor
  · intro hpos h0; rw [h0] at hpos; simp at hpos
  · intro hne
    obtain ⟨v₀, hv₀⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hterm : 0 < (φ v₀).re ^ 2 + (φ v₀).im ^ 2 := by
      by_contra hle
      have hre0 : (φ v₀).re = 0 := by nlinarith [sq_nonneg (φ v₀).re, sq_nonneg (φ v₀).im]
      have him0 : (φ v₀).im = 0 := by nlinarith [sq_nonneg (φ v₀).re, sq_nonneg (φ v₀).im]
      exact Finsupp.mem_support_iff.mp hv₀ (Complex.ext hre0 him0)
    exact Finset.sum_pos' (fun v _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) ⟨v₀, hv₀, hterm⟩

private lemma thetaLift_schwartzInner_equiv_smul (e : (Fin 2 → V) ≃ (Fin 2 → V)) (c : ℂ)
    (hc : star c * c = 1) (ψ₁ ψ₂ φ₁ φ₂ : ThetaLiftSchwartz V)
    (h₁ : ∀ v, ψ₁ v = c * φ₁ (e.symm v)) (h₂ : ∀ v, ψ₂ v = c * φ₂ (e.symm v)) :
    thetaLiftSchwartzInner ψ₁ ψ₂ = thetaLiftSchwartzInner φ₁ φ₂ := by
  classical
  have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hc; exact zero_ne_one hc
  have hsupp : ψ₁.support = φ₁.support.map e.toEmbedding := by
    ext v
    simp only [Finsupp.mem_support_iff, Finset.mem_map, Equiv.toEmbedding_apply, h₁,
      mul_ne_zero_iff]
    exact ⟨fun hv ↦ ⟨e.symm v, hv.2, e.apply_symm_apply v⟩,
      fun ⟨w, hw, hwv⟩ ↦ ⟨hc0, by subst hwv; simpa only [e.symm_apply_apply] using hw⟩⟩
  rw [thetaLiftSchwartzInner, thetaLiftSchwartzInner, Finsupp.sum, Finsupp.sum, hsupp,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Equiv.toEmbedding_apply, h₁, h₂, e.symm_apply_apply, star_mul]
  calc star (φ₁ w) * star c * (c * φ₂ w) = star (φ₁ w) * (star c * c) * φ₂ w := by ring
    _ = star (φ₁ w) * φ₂ w := by rw [hc, mul_one]

end SchwartzInner

section WeilRepresentation

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private def thetaLiftOrthoEquiv (Q : QuadraticForm R V) (h : Q.IsometryEquiv Q) :
    (Fin 2 → V) ≃ (Fin 2 → V) where
  toFun w i := h (w i)
  invFun w i := h.symm (w i)
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

private def thetaLiftLeviEquiv (a : GL (Fin 2) R) : (Fin 2 → V) ≃ (Fin 2 → V) where
  toFun w := thetaLiftRightAct w (a⁻¹).1
  invFun w := thetaLiftRightAct w a.1
  left_inv w := by dsimp; rw [thetaLiftRightAct_mul, a.inv_mul, thetaLiftRightAct_one]
  right_inv w := by dsimp; rw [thetaLiftRightAct_mul, a.mul_inv, thetaLiftRightAct_one]

/-- Natural $\mathrm{O}(V, Q)$-action $(\omega_O(h)\phi)(v) = \phi(h^{-1} \circ v)$ on
$\mathcal{S}(V^2)$. -/
@[expose]
noncomputable def thetaLiftWeilOrtho (Q : QuadraticForm R V) (h : Q.IsometryEquiv Q) :
    ThetaLiftSchwartz V →ₗ[ℂ] ThetaLiftSchwartz V :=
  Finsupp.lmapDomain ℂ ℂ (fun w : Fin 2 → V ↦ fun i ↦ h (w i))

/-- Pointwise evaluation formula $(\omega_O(h) \phi)(v) = \phi(h^{-1} \circ v)$. -/
theorem thetaLiftWeilOrtho_apply (Q : QuadraticForm R V) (h : Q.IsometryEquiv Q)
    (φ : ThetaLiftSchwartz V) (v : Fin 2 → V) :
    thetaLiftWeilOrtho Q h φ v = φ (fun i ↦ h.symm (v i)) := by
  let e := thetaLiftOrthoEquiv Q h
  change Finsupp.mapDomain e φ v = φ (e.symm v)
  rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply]

/-- Identity isometry acts trivially under `thetaLiftWeilOrtho`. -/
theorem thetaLiftWeilOrtho_refl (Q : QuadraticForm R V) :
    thetaLiftWeilOrtho Q (QuadraticMap.IsometryEquiv.refl Q) = LinearMap.id := by
  apply LinearMap.ext; intro φ; ext v; rw [thetaLiftWeilOrtho_apply]; rfl

/-- Group homomorphism law $\omega_O(h_1 \circ h_2) = \omega_O(h_1) \circ \omega_O(h_2)$. -/
theorem thetaLiftWeilOrtho_trans (Q : QuadraticForm R V) (h₁ h₂ : Q.IsometryEquiv Q) :
    thetaLiftWeilOrtho Q (h₂.trans h₁) =
      (thetaLiftWeilOrtho Q h₁).comp (thetaLiftWeilOrtho Q h₂) := by
  apply LinearMap.ext; intro φ; ext v
  simp only [LinearMap.comp_apply, thetaLiftWeilOrtho_apply]; rfl

/-- Siegel Levi Weil operator $(\omega_M(a)\phi)(v) = \chi(\det a) |\det a|^m \phi(v \cdot a)$
for even dimension $2m$, quadratic character $\chi$, and local norm character `detNorm`. -/
@[expose]
noncomputable def thetaLiftWeilLevi (m : ℕ) (χ detNorm : Rˣ →* ℂˣ)
    (a : GL (Fin 2) R) : ThetaLiftSchwartz V →ₗ[ℂ] ThetaLiftSchwartz V :=
  (((χ (Matrix.GeneralLinearGroup.det a) : ℂ) *
      ((detNorm (Matrix.GeneralLinearGroup.det a) : ℂ) ^ m)) •
    Finsupp.lmapDomain ℂ ℂ (fun w : Fin 2 → V ↦ thetaLiftRightAct w (a⁻¹).1))

/-- Pointwise evaluation formula $(\omega_M(a)\phi)(v) = \chi(\det a) |\det a|^m \phi(v \cdot a)$.
-/
theorem thetaLiftWeilLevi_apply (m : ℕ) (χ detNorm : Rˣ →* ℂˣ)
    (a : GL (Fin 2) R) (φ : ThetaLiftSchwartz V) (v : Fin 2 → V) :
    thetaLiftWeilLevi m χ detNorm a φ v =
      (χ (Matrix.GeneralLinearGroup.det a) : ℂ) *
        ((detNorm (Matrix.GeneralLinearGroup.det a) : ℂ) ^ m) *
        φ (thetaLiftRightAct v a.1) := by
  let e := thetaLiftLeviEquiv (V := V) a
  have hval : Finsupp.mapDomain e φ v = φ (e.symm v) := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply]
  change (χ (Matrix.GeneralLinearGroup.det a) : ℂ) *
      ((detNorm (Matrix.GeneralLinearGroup.det a) : ℂ) ^ m) *
      Finsupp.mapDomain e φ v = _
  rw [hval]; rfl

/-- Identity element acts trivially under `thetaLiftWeilLevi`. -/
theorem thetaLiftWeilLevi_one (m : ℕ) (χ detNorm : Rˣ →* ℂˣ) :
    thetaLiftWeilLevi (V := V) m χ detNorm 1 = LinearMap.id := by
  apply LinearMap.ext; intro φ; ext v; rw [thetaLiftWeilLevi_apply]; simp [thetaLiftRightAct_one]

/-- **Splitting of the Metaplectic Cover on the Siegel Levi**: for even dimension $2m$,
$\omega_M(a_1 a_2) = \omega_M(a_1) \circ \omega_M(a_2)$ with trivial $2$-cocycle. -/
theorem thetaLiftWeilLevi_mul (m : ℕ) (χ detNorm : Rˣ →* ℂˣ) (a₁ a₂ : GL (Fin 2) R) :
    thetaLiftWeilLevi (V := V) m χ detNorm (a₁ * a₂) =
      (thetaLiftWeilLevi (V := V) m χ detNorm a₁).comp
        (thetaLiftWeilLevi (V := V) m χ detNorm a₂) := by
  apply LinearMap.ext; intro φ; ext v
  simp only [LinearMap.comp_apply, thetaLiftWeilLevi_apply, map_mul, Units.val_mul, mul_pow,
    ← thetaLiftRightAct_mul]
  ring

/-- Siegel unipotent Weil operator $(\omega_N(b)\phi)(v) = \psi(\mathrm{tr}(b \cdot T(v)))
\phi(v)$ for an additive character $\psi : \mathrm{AddChar}\,R\,\mathbb{C}$. -/
@[expose]
noncomputable def thetaLiftWeilUnip (Q : QuadraticForm R V) (ψ : AddChar R ℂ)
    (b : Matrix (Fin 2) (Fin 2) R) :
    ThetaLiftSchwartz V →ₗ[ℂ] ThetaLiftSchwartz V where
  toFun φ :=
    Finsupp.onFinset φ.support (fun v ↦ ψ (thetaLiftSymTrace Q b v) * φ v)
      (fun v hv ↦ by
        by_contra hnot
        exact hv (by simp [Finsupp.notMem_support_iff.mp hnot]))
  map_add' φ₁ φ₂ := by
    ext v; simp only [Finsupp.onFinset_apply, Finsupp.add_apply, mul_add]
  map_smul' c φ := by
    ext v; simp only [Finsupp.onFinset_apply, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Pointwise evaluation formula $(\omega_N(b)\phi)(v) = \psi(\mathrm{tr}(b \cdot T(v)))
\phi(v)$. -/
theorem thetaLiftWeilUnip_apply (Q : QuadraticForm R V) (ψ : AddChar R ℂ)
    (b : Matrix (Fin 2) (Fin 2) R) (φ : ThetaLiftSchwartz V) (v : Fin 2 → V) :
    thetaLiftWeilUnip Q ψ b φ v = ψ (thetaLiftSymTrace Q b v) * φ v := rfl

/-- Zero symmetric matrix acts trivially under `thetaLiftWeilUnip`. -/
theorem thetaLiftWeilUnip_zero (Q : QuadraticForm R V) (ψ : AddChar R ℂ) :
    thetaLiftWeilUnip Q ψ 0 = LinearMap.id := by
  apply LinearMap.ext; intro φ; ext v; simp [thetaLiftWeilUnip_apply, thetaLift_symTrace_zero]

/-- Additive homomorphism law $\omega_N(b_1 + b_2) = \omega_N(b_1) \circ \omega_N(b_2)$. -/
theorem thetaLiftWeilUnip_add (Q : QuadraticForm R V) (ψ : AddChar R ℂ)
    (b₁ b₂ : Matrix (Fin 2) (Fin 2) R) :
    thetaLiftWeilUnip Q ψ (b₁ + b₂) =
      (thetaLiftWeilUnip Q ψ b₁).comp (thetaLiftWeilUnip Q ψ b₂) := by
  apply LinearMap.ext; intro φ; ext v
  simp only [LinearMap.comp_apply, thetaLiftWeilUnip_apply, thetaLift_symTrace_add,
    AddChar.map_add_eq_mul, mul_assoc]

/-- **Siegel Parabolic Weil Commutation Law**:
$\omega_M(a) \circ \omega_N(b) = \omega_N(a b a^{\mathsf{T}}) \circ \omega_M(a)$. -/
theorem thetaLiftWeilLevi_comp_unip (Q : QuadraticForm R V) (m : ℕ)
    (χ detNorm : Rˣ →* ℂˣ) (ψ : AddChar R ℂ) (a : GL (Fin 2) R)
    (b : Matrix (Fin 2) (Fin 2) R) (hb : b.IsSymm) :
    (thetaLiftWeilLevi (V := V) m χ detNorm a).comp (thetaLiftWeilUnip Q ψ b) =
      (thetaLiftWeilUnip Q ψ (a.1 * b * a.1ᵀ)).comp
        (thetaLiftWeilLevi (V := V) m χ detNorm a) := by
  apply LinearMap.ext; intro φ; ext v
  simp only [LinearMap.comp_apply, thetaLiftWeilLevi_apply, thetaLiftWeilUnip_apply,
    thetaLift_symTrace_rightAct Q b hb a.1 v]
  ring

/-- **Dual Pair Commutation (Levi)**: $\omega_O(h)$ commutes with $\omega_M(a)$ on
$\mathcal{S}(V^2)$. -/
theorem thetaLiftWeilOrtho_comm_levi (Q : QuadraticForm R V) (m : ℕ)
    (χ detNorm : Rˣ →* ℂˣ) (h : Q.IsometryEquiv Q) (a : GL (Fin 2) R) :
    (thetaLiftWeilOrtho Q h).comp (thetaLiftWeilLevi (V := V) m χ detNorm a) =
      (thetaLiftWeilLevi (V := V) m χ detNorm a).comp (thetaLiftWeilOrtho Q h) := by
  apply LinearMap.ext; intro φ; ext v
  simp only [LinearMap.comp_apply, thetaLiftWeilOrtho_apply, thetaLiftWeilLevi_apply]
  congr 1
  exact congrArg φ
    (thetaLift_linearMap_rightAct_comm (h.symm.toLinearEquiv.toLinearMap) v a.1).symm

/-- **Dual Pair Commutation (Unipotent)**: $\omega_O(h)$ commutes with $\omega_N(b)$ on
$\mathcal{S}(V^2)$. -/
theorem thetaLiftWeilOrtho_comm_unip (Q : QuadraticForm R V) (ψ : AddChar R ℂ)
    (h : Q.IsometryEquiv Q) (b : Matrix (Fin 2) (Fin 2) R) :
    (thetaLiftWeilOrtho Q h).comp (thetaLiftWeilUnip Q ψ b) =
      (thetaLiftWeilUnip Q ψ b).comp (thetaLiftWeilOrtho Q h) := by
  apply LinearMap.ext; intro φ; ext v
  simp only [LinearMap.comp_apply, thetaLiftWeilOrtho_apply, thetaLiftWeilUnip_apply,
    thetaLift_symTrace_ortho Q h.symm b v]

/-- Weil Weyl-element Fourier transform operator on finite quadratic spaces. -/
@[expose]
noncomputable def thetaLiftWeilWeyl [Fintype V] (Q : QuadraticForm R V) (ψ : AddChar R ℂ)
    (γ : ℂ) : ThetaLiftSchwartz V →ₗ[ℂ] ThetaLiftSchwartz V where
  toFun φ :=
    Finsupp.onFinset Finset.univ
      (fun x ↦ γ * ((Fintype.card V : ℂ)⁻¹) *
        ∑ y : Fin 2 → V,
          ψ (QuadraticMap.polar Q (x 0) (y 0) + QuadraticMap.polar Q (x 1) (y 1)) * φ y)
      (fun _ _ ↦ Finset.mem_univ _)
  map_add' φ₁ φ₂ := by
    ext x; simp only [Finsupp.onFinset_apply, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    ext x
    simp only [Finsupp.onFinset_apply, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    ring

/-- Pointwise evaluation formula for `thetaLiftWeilWeyl`. -/
theorem thetaLiftWeilWeyl_apply [Fintype V] (Q : QuadraticForm R V) (ψ : AddChar R ℂ)
    (γ : ℂ) (φ : ThetaLiftSchwartz V) (x : Fin 2 → V) :
    thetaLiftWeilWeyl Q ψ γ φ x =
      γ * ((Fintype.card V : ℂ)⁻¹) *
        ∑ y : Fin 2 → V,
          ψ (QuadraticMap.polar Q (x 0) (y 0) + QuadraticMap.polar Q (x 1) (y 1)) * φ y := rfl

/-- **Dual Pair Commutation (Weyl Element)**: $\omega_O(h)$ commutes with $\omega_W$. -/
theorem thetaLiftWeilOrtho_comm_weyl [Fintype V] (Q : QuadraticForm R V) (ψ : AddChar R ℂ)
    (γ : ℂ) (h : Q.IsometryEquiv Q) :
    (thetaLiftWeilOrtho Q h).comp (thetaLiftWeilWeyl Q ψ γ) =
      (thetaLiftWeilWeyl Q ψ γ).comp (thetaLiftWeilOrtho Q h) := by
  apply LinearMap.ext; intro φ; ext x
  simp only [LinearMap.comp_apply, thetaLiftWeilOrtho_apply, thetaLiftWeilWeyl_apply]
  congr 1
  rw [← Equiv.sum_comp (thetaLiftOrthoEquiv Q h).symm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hpol : ∀ i : Fin 2,
      QuadraticMap.polar Q (h.symm (x i)) (h.symm (y i)) = QuadraticMap.polar Q (x i) (y i) :=
    fun i ↦ by
      have hi := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 1)
        (thetaLift_doubledGram_ortho Q h.symm ![x i, y i])
      simpa [thetaLiftDoubledGram] using hi
  simp only [thetaLiftOrthoEquiv, Equiv.coe_fn_symm_mk, hpol 0, hpol 1]

/-- **Unitarity of $\omega_O(h)$**: the orthogonal action preserves `thetaLiftSchwartzInner`. -/
theorem thetaLiftSchwartzInner_ortho (Q : QuadraticForm R V) (h : Q.IsometryEquiv Q)
    (φ₁ φ₂ : ThetaLiftSchwartz V) :
    thetaLiftSchwartzInner (thetaLiftWeilOrtho Q h φ₁) (thetaLiftWeilOrtho Q h φ₂) =
      thetaLiftSchwartzInner φ₁ φ₂ :=
  thetaLift_schwartzInner_equiv_smul (thetaLiftOrthoEquiv Q h) 1 (by simp) _ _ φ₁ φ₂
    (fun v ↦ by rw [thetaLiftWeilOrtho_apply, one_mul]; rfl)
    (fun v ↦ by rw [thetaLiftWeilOrtho_apply, one_mul]; rfl)

/-- **Unitarity of $\omega_N(b)$**: for any unitary additive character $\psi$, $\omega_N(b)$
preserves `thetaLiftSchwartzInner`. -/
theorem thetaLiftSchwartzInner_unip (Q : QuadraticForm R V) (ψ : AddChar R ℂ)
    (hψ : ∀ r : R, star (ψ r) * ψ r = 1) (b : Matrix (Fin 2) (Fin 2) R)
    (φ₁ φ₂ : ThetaLiftSchwartz V) :
    thetaLiftSchwartzInner (thetaLiftWeilUnip Q ψ b φ₁) (thetaLiftWeilUnip Q ψ b φ₂) =
      thetaLiftSchwartzInner φ₁ φ₂ := by
  classical
  have hsupp : (thetaLiftWeilUnip Q ψ b φ₁).support = φ₁.support := by
    ext v
    simp only [Finsupp.mem_support_iff, thetaLiftWeilUnip_apply, mul_ne_zero_iff]
    have hnz : ψ (thetaLiftSymTrace Q b v) ≠ 0 := fun h0 ↦ by
      have h1 := hψ (thetaLiftSymTrace Q b v); rw [h0, mul_zero] at h1; exact zero_ne_one h1
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hnz, h⟩⟩
  rw [thetaLiftSchwartzInner, thetaLiftSchwartzInner, Finsupp.sum, Finsupp.sum, hsupp]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [thetaLiftWeilUnip_apply, star_mul]
  calc star (φ₁ v) * star (ψ (thetaLiftSymTrace Q b v)) * (ψ (thetaLiftSymTrace Q b v) * φ₂ v)
      = star (φ₁ v) * (star (ψ (thetaLiftSymTrace Q b v)) * ψ (thetaLiftSymTrace Q b v)) *
          φ₂ v := by ring
    _ = star (φ₁ v) * φ₂ v := by rw [hψ, mul_one]

/-- **Unitarity of $\omega_M(a)$** when $|\chi(\det a)| = 1$ and
$|\mathrm{detNorm}(\det a)| = 1$. -/
theorem thetaLiftSchwartzInner_levi (m : ℕ) (χ detNorm : Rˣ →* ℂˣ) (a : GL (Fin 2) R)
    (hχ : star (χ (Matrix.GeneralLinearGroup.det a) : ℂ) *
      (χ (Matrix.GeneralLinearGroup.det a) : ℂ) = 1)
    (hN : star (detNorm (Matrix.GeneralLinearGroup.det a) : ℂ) *
      (detNorm (Matrix.GeneralLinearGroup.det a) : ℂ) = 1)
    (φ₁ φ₂ : ThetaLiftSchwartz V) :
    thetaLiftSchwartzInner (thetaLiftWeilLevi m χ detNorm a φ₁)
      (thetaLiftWeilLevi m χ detNorm a φ₂) = thetaLiftSchwartzInner φ₁ φ₂ := by
  let x : ℂ := χ (Matrix.GeneralLinearGroup.det a)
  let y : ℂ := detNorm (Matrix.GeneralLinearGroup.det a)
  have hc : star (x * y ^ m) * (x * y ^ m) = 1 := by
    rw [star_mul, star_pow]
    calc star y ^ m * star x * (x * y ^ m) = (star x * x) * (star y * y) ^ m := by
          rw [mul_pow]; ring
      _ = 1 := by rw [hχ, hN, one_pow, mul_one]
  exact thetaLift_schwartzInner_equiv_smul (thetaLiftLeviEquiv (V := V) a) (x * y ^ m) hc _ _ φ₁ φ₂
    (fun v ↦ thetaLiftWeilLevi_apply m χ detNorm a φ₁ v)
    (fun v ↦ thetaLiftWeilLevi_apply m χ detNorm a φ₂ v)

end WeilRepresentation

/-! ### 5. Even Positive-Definite Lattices, Representation Numbers, and Siegel--Weil Kernel -/

section SiegelWeilThetaKernel

/-- An even positive-definite integral quadratic lattice of even rank $2m$, given by its even
symmetric Gram matrix $S \in M_{2m}(\mathbb{Z})$ with $S_{\mathbb{R}} > 0$. -/
structure ThetaLiftEvenLattice (m : ℕ) where
  /-- Symmetric integral Gram matrix $S$ of size $2m \times 2m$. -/
  gram : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ
  /-- Symmetry $S^{\mathsf{T}} = S$. -/
  isSymm : gram.IsSymm
  /-- Evenness: every diagonal entry $S_{ii}$ is even. -/
  evenDiag : ∀ i, Even (gram i i)
  /-- Positive definiteness of the real extension $S_{\mathbb{R}}$. -/
  realPosDef : (gram.map (Int.cast : ℤ → ℝ)).PosDef

namespace ThetaLiftEvenLattice

/-- Exact integer quadratic form $Q_L(v) = \tfrac{1}{2} v^{\mathsf{T}} S v \in \mathbb{Z}$ on
$\mathbb{Z}^{2m}$ for an even lattice $L$. -/
@[expose]
def quadFun {m : ℕ} (L : ThetaLiftEvenLattice m) (v : Fin (2 * m) → ℤ) : ℤ :=
  ∑ i : Fin (2 * m), (L.gram i i / 2) * (v i) ^ 2 +
    ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
      if i < j then L.gram i j * v i * v j else 0

/-- Exact doubling identity $2 Q_L(v) = v^{\mathsf{T}} S v$ for every $v \in \mathbb{Z}^{2m}$. -/
theorem two_mul_quadFun {m : ℕ} (L : ThetaLiftEvenLattice m) (v : Fin (2 * m) → ℤ) :
    2 * L.quadFun v = dotProduct v (L.gram *ᵥ v) := by
  have hdiag : ∀ i, 2 * (L.gram i i / 2) = L.gram i i := fun i ↦ by
    obtain ⟨k, hk⟩ := L.evenDiag i; omega
  have hsym : ∀ i j, L.gram j i = L.gram i j := fun i j ↦ by
    simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix _ _ ℤ ↦ M i j) L.isSymm.eq
  have hpart : ∀ i : Fin (2 * m),
      ∑ j : Fin (2 * m), v i * (L.gram i j * v j) =
        L.gram i i * (v i) ^ 2 +
          (∑ j : Fin (2 * m), if i < j then L.gram i j * v i * v j else 0) +
          (∑ j : Fin (2 * m), if j < i then L.gram i j * v i * v j else 0) := fun i ↦ by
    have htri : ∑ j : Fin (2 * m), v i * (L.gram i j * v j) =
        ∑ j : Fin (2 * m), ((if j = i then L.gram i i * (v i) ^ 2 else 0) +
          ((if i < j then L.gram i j * v i * v j else 0) +
            if j < i then L.gram i j * v i * v j else 0)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp only [hij.ne', hij, not_lt.mpr hij.le, ↓reduceIte, zero_add, add_zero]; ring
        · simp only [lt_irrefl, ↓reduceIte, add_zero]; ring
        · simp only [hji.ne, not_lt.mpr hji.le, hji, ↓reduceIte, zero_add]; ring
    rw [htri, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, ↓reduceIte]; ring
  have hswap : (∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
      if j < i then L.gram i j * v i * v j else 0) =
      ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), if i < j then L.gram i j * v i * v j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> [ (rw [hsym j i]; ring); rfl ]
  have hdot : dotProduct v (L.gram *ᵥ v) =
      ∑ i : Fin (2 * m), L.gram i i * (v i) ^ 2 +
        2 * ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
          if i < j then L.gram i j * v i * v j else 0 := by
    have hlhs : dotProduct v (L.gram *ᵥ v) =
        ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), v i * (L.gram i j * v j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hlhs]
    simp_rw [hpart]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hswap]
    ring
  rw [hdot, quadFun, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, hdiag i]

private lemma quadFun_add_eq {m : ℕ} (L : ThetaLiftEvenLattice m) (u v : Fin (2 * m) → ℤ) :
    L.quadFun (u + v) = L.quadFun u + L.quadFun v + dotProduct u (L.gram *ᵥ v) := by
  have hsym : dotProduct v (L.gram *ᵥ u) = dotProduct u (L.gram *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, L.isSymm.eq, dotProduct_comm]
  have h1 := L.two_mul_quadFun (u + v)
  have h2 := L.two_mul_quadFun u
  have h3 := L.two_mul_quadFun v
  have hexp : dotProduct (u + v) (L.gram *ᵥ (u + v)) =
      dotProduct u (L.gram *ᵥ u) + dotProduct v (L.gram *ᵥ v) +
        2 * dotProduct u (L.gram *ᵥ v) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym]; ring
  linarith

/-- Canonical `QuadraticForm ℤ (Fin (2 * m) → ℤ)` of an even lattice $L$. -/
@[expose]
def quadForm {m : ℕ} (L : ThetaLiftEvenLattice m) : QuadraticForm ℤ (Fin (2 * m) → ℤ) where
  toFun := L.quadFun
  toFun_smul a v := by
    have h1 := L.two_mul_quadFun (a • v); have h2 := L.two_mul_quadFun v
    have h3 : dotProduct (a • v) (L.gram *ᵥ (a • v)) = a * a * dotProduct v (L.gram *ᵥ v) := by
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
    rw [h3, ← h2] at h1; simp only [smul_eq_mul]; linarith
  exists_companion' :=
    ⟨LinearMap.mk₂ ℤ (fun u v ↦ dotProduct u (L.gram *ᵥ v))
      (fun _ _ _ ↦ by simp [add_dotProduct]) (fun _ _ _ ↦ by rw [smul_dotProduct, smul_eq_mul])
      (fun _ _ _ ↦ by simp [Matrix.mulVec_add, dotProduct_add])
      (fun _ _ _ ↦ by rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]),
      fun u v ↦ by simpa only [LinearMap.mk₂_apply] using L.quadFun_add_eq u v⟩

/-- Polar bilinear form of `L.quadForm` equals the Gram inner product $u^{\mathsf{T}} S v$. -/
theorem polar_quadForm {m : ℕ} (L : ThetaLiftEvenLattice m) (u v : Fin (2 * m) → ℤ) :
    QuadraticMap.polar L.quadForm u v = dotProduct u (L.gram *ᵥ v) := by
  have h := L.quadFun_add_eq u v
  change L.quadFun (u + v) - L.quadFun u - L.quadFun v = dotProduct u (L.gram *ᵥ v); linarith

/-- Real extension identity
$2 Q_L(v) = v_{\mathbb{R}}^{\mathsf{T}} S_{\mathbb{R}} v_{\mathbb{R}}$. -/
theorem real_two_mul_quadForm {m : ℕ} (L : ThetaLiftEvenLattice m) (v : Fin (2 * m) → ℤ) :
    2 * (L.quadForm v : ℝ) =
      dotProduct (fun i ↦ (v i : ℝ))
        ((L.gram.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i ↦ (v i : ℝ))) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (L.two_mul_quadFun v)
  simpa [quadForm, dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul] using h

/-- Positive definiteness on $\mathbb{Z}^{2m}$: $Q_L(v) > 0$ for all $v \neq 0$. -/
theorem quadForm_pos_of_ne_zero {m : ℕ} (L : ThetaLiftEvenLattice m) {v : Fin (2 * m) → ℤ}
    (hv : v ≠ 0) : 0 < L.quadForm v := by
  have hvr : (fun i ↦ (v i : ℝ)) ≠ 0 := fun h0 ↦
    hv (funext fun i ↦ Int.cast_eq_zero.mp (congrFun h0 i))
  have hpos := L.realPosDef.dotProduct_mulVec_pos hvr
  have hreal : 0 < 2 * (L.quadForm v : ℝ) := by
    rw [L.real_two_mul_quadForm]; simpa [star_trivial] using hpos
  have hq : (0 : ℝ) < (L.quadForm v : ℝ) := by linarith
  exact Int.cast_pos.mp hq

/-- Nonnegativity $0 \le Q_L(v)$ for every lattice vector $v \in \mathbb{Z}^{2m}$. -/
theorem quadForm_nonneg {m : ℕ} (L : ThetaLiftEvenLattice m) (v : Fin (2 * m) → ℤ) :
    0 ≤ L.quadForm v := by
  by_cases hv : v = 0
  · rw [hv, map_zero]
  · exact (L.quadForm_pos_of_ne_zero hv).le

/-- $Q_L(v) = 0$ if and only if $v = 0$. -/
theorem quadForm_eq_zero_iff {m : ℕ} (L : ThetaLiftEvenLattice m) (v : Fin (2 * m) → ℤ) :
    L.quadForm v = 0 ↔ v = 0 :=
  ⟨fun h0 ↦ by by_contra hv; exact (L.quadForm_pos_of_ne_zero hv).ne' h0,
    fun hv ↦ by rw [hv, map_zero]⟩

/-- Coercivity lower bound: there exists $c > 0$ such that
$c \sum_i x_i^2 \le x^{\mathsf{T}} S_{\mathbb{R}} x$ for all $x \in \mathbb{R}^{2m}$. -/
theorem exists_coercivity_const {m : ℕ} (L : ThetaLiftEvenLattice m) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin (2 * m) → ℝ,
      c * (∑ i : Fin (2 * m), (x i) ^ 2) ≤
        dotProduct x ((L.gram.map (Int.cast : ℤ → ℝ)) *ᵥ x) := by
  by_cases hm : m = 0
  · subst hm; exact ⟨1, one_pos, fun _ ↦ by simp⟩
  · let S := L.gram.map (Int.cast : ℤ → ℝ)
    let f : EuclideanSpace ℝ (Fin (2 * m)) → ℝ := fun u ↦ dotProduct u.ofLp (S *ᵥ u.ofLp)
    have hcont : Continuous f := by
      change Continuous fun u : EuclideanSpace ℝ (Fin (2 * m)) ↦
        ∑ i : Fin (2 * m), u i * ∑ j : Fin (2 * m), S i j * u j
      fun_prop
    let K : Set (EuclideanSpace ℝ (Fin (2 * m))) := Metric.sphere 0 1
    have hKne : K.Nonempty := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp [K]⟩
    obtain ⟨u₀, hu₀K, hu₀min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1).exists_isMinOn
        hKne hcont.continuousOn
    have hu₀_ne : u₀.ofLp ≠ 0 := fun h0 ↦ by
      have hnorm : ‖u₀‖ = 1 := by simpa [K, Metric.mem_sphere, dist_zero_right] using hu₀K
      have hu0 : u₀ = 0 := by ext i; exact congrFun h0 i
      rw [hu0, norm_zero] at hnorm; norm_num at hnorm
    refine ⟨f u₀, by simpa [f, star_trivial] using L.realPosDef.dotProduct_mulVec_pos hu₀_ne,
      fun x ↦ ?_⟩
    let ux : EuclideanSpace ℝ (Fin (2 * m)) := WithLp.toLp 2 x
    by_cases hx : ux = 0
    · have hx0 : x = 0 := by funext i; exact congrArg (fun u : EuclideanSpace ℝ _ ↦ u i) hx
      simp [hx0]
    · have hnp : 0 < ‖ux‖ := norm_pos_iff.mpr hx
      let w : EuclideanSpace ℝ (Fin (2 * m)) := ‖ux‖⁻¹ • ux
      have hwK : w ∈ K := by
        simp only [K, Metric.mem_sphere, dist_zero_right, w, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hnp.ne'
      have hfw : f w = (‖ux‖ ^ 2)⁻¹ * dotProduct x (S *ᵥ x) := by
        have hwo : w.ofLp = ‖ux‖⁻¹ • x := rfl
        simp only [f, hwo, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      have hmin : f u₀ ≤ (‖ux‖ ^ 2)⁻¹ * dotProduct x (S *ᵥ x) := by
        have h1 : f u₀ ≤ f w := hu₀min hwK; rwa [hfw] at h1
      have hnsq : ∑ i : Fin (2 * m), (x i) ^ 2 = ‖ux‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [ux, Real.norm_eq_abs, sq_abs]
      rw [hnsq]
      have hsqp : 0 < ‖ux‖ ^ 2 := sq_pos_of_pos hnp
      have := mul_le_mul_of_nonneg_left hmin hsqp.le
      rwa [← mul_assoc, mul_inv_cancel₀ hsqp.ne', one_mul, mul_comm] at this

/-- **Finiteness of Bounded Lattice Shells**: $\{v \in \mathbb{Z}^{2m} \mid Q_L(v) \le N\}$ is
finite for every $N \in \mathbb{Z}$. -/
theorem finite_shell {m : ℕ} (L : ThetaLiftEvenLattice m) (N : ℤ) :
    {v : Fin (2 * m) → ℤ | L.quadForm v ≤ N}.Finite := by
  obtain ⟨c, hc, hcoerc⟩ := L.exists_coercivity_const
  let B : ℤ := Int.ceil (Real.sqrt (max 0 (2 * (N : ℝ) / c)))
  have hsub : {v : Fin (2 * m) → ℤ | L.quadForm v ≤ N} ⊆
      Set.pi Set.univ (fun _ : Fin (2 * m) ↦ (Finset.Icc (-B) B : Set ℤ)) := by
    intro v hv i _
    simp only [Finset.mem_coe, Finset.mem_Icc]
    have hvN : (L.quadForm v : ℝ) ≤ (N : ℝ) := Int.cast_le.mpr hv
    have h1 := hcoerc (fun j ↦ (v j : ℝ))
    rw [← L.real_two_mul_quadForm v] at h1
    have hsq_i : (v i : ℝ) ^ 2 ≤ ∑ j : Fin (2 * m), (v j : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ (v j : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hsq_le : (v i : ℝ) ^ 2 ≤ max 0 (2 * (N : ℝ) / c) :=
      le_trans hsq_i (le_trans ((le_div_iff₀ hc).mpr (by linarith)) (le_max_right _ _))
    have habs : |(v i : ℝ)| ≤ (B : ℝ) := by
      have h0 : |(v i : ℝ)| ≤ Real.sqrt (max 0 (2 * (N : ℝ) / c)) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le
      exact h0.trans (Int.le_ceil _)
    have hp := abs_le.mp habs
    exact ⟨Int.cast_le.mp (by simpa using hp.1), Int.cast_le.mp hp.2⟩
  exact (Set.Finite.pi fun _ ↦ (Finset.Icc (-B) B).finite_toSet).subset hsub

end ThetaLiftEvenLattice

/-- Representation fiber $\{v \in L^2 \mid T(v) = T\}$ of $T \in \Lambda_2$ by $L$. -/
@[expose]
def thetaLiftRepSet {m : ℕ} (L : ThetaLiftEvenLattice m) (T : ThetaLiftHalfInt) :
    Set (Fin 2 → Fin (2 * m) → ℤ) :=
  {v | thetaLiftMomentForm L.quadForm v = T}

/-- Every representation fiber `thetaLiftRepSet L T` is finite. -/
theorem thetaLift_finite_repSet {m : ℕ} (L : ThetaLiftEvenLattice m) (T : ThetaLiftHalfInt) :
    (thetaLiftRepSet L T).Finite := by
  have hprod : (Set.pi Set.univ fun i : Fin 2 ↦
      if i = 0 then {x : Fin (2 * m) → ℤ | L.quadForm x ≤ T.n}
      else {x : Fin (2 * m) → ℤ | L.quadForm x ≤ T.m}).Finite :=
    Set.Finite.pi fun i ↦ by
      fin_cases i <;> [simpa using L.finite_shell T.n; simpa using L.finite_shell T.m]
  refine hprod.subset fun v hv i _ ↦ ?_
  have hv' : thetaLiftMomentForm L.quadForm v = T := hv
  fin_cases i
  · exact (congrArg ThetaLiftHalfInt.n hv').le
  · exact (congrArg ThetaLiftHalfInt.m hv').le

/-- Canonical `Finset` of pairs $v \in L^2$ representing $T \in \Lambda_2$. -/
@[expose]
noncomputable def thetaLiftRepFinset {m : ℕ} (L : ThetaLiftEvenLattice m)
    (T : ThetaLiftHalfInt) : Finset (Fin 2 → Fin (2 * m) → ℤ) :=
  (thetaLift_finite_repSet L T).toFinset

/-- Membership characterization for `thetaLiftRepFinset`. -/
theorem mem_thetaLiftRepFinset {m : ℕ} (L : ThetaLiftEvenLattice m) (T : ThetaLiftHalfInt)
    (v : Fin 2 → Fin (2 * m) → ℤ) :
    v ∈ thetaLiftRepFinset L T ↔ thetaLiftMomentForm L.quadForm v = T :=
  Set.Finite.mem_toFinset _

/-- Exact representation number $r_L(T) = \#\{v \in L^2 \mid T(v) = T\} \in \mathbb{N}$. -/
@[expose]
noncomputable def thetaLiftRepCount {m : ℕ} (L : ThetaLiftEvenLattice m)
    (T : ThetaLiftHalfInt) : ℕ :=
  (thetaLiftRepFinset L T).card

/-- Representation count as the cardinality of the representation `Finset`. -/
theorem thetaLiftRepCount_eq_card {m : ℕ} (L : ThetaLiftEvenLattice m) (T : ThetaLiftHalfInt) :
    thetaLiftRepCount L T = (thetaLiftRepFinset L T).card := rfl

/-- Strict positivity characterization: $r_L(T) > 0$ iff $T$ is represented by $L$. -/
theorem thetaLiftRepCount_pos_iff {m : ℕ} (L : ThetaLiftEvenLattice m) (T : ThetaLiftHalfInt) :
    0 < thetaLiftRepCount L T ↔
      ∃ v : Fin 2 → Fin (2 * m) → ℤ, thetaLiftMomentForm L.quadForm v = T := by
  rw [thetaLiftRepCount, Finset.card_pos]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, (mem_thetaLiftRepFinset L T v).mp hv⟩,
    fun ⟨v, hv⟩ ↦ ⟨v, (mem_thetaLiftRepFinset L T v).mpr hv⟩⟩

/-- Non-positive-semidefinite forms are never represented: if $\neg(T \ge 0)$, then $r_L(T) = 0$. -/
theorem thetaLiftRepCount_eq_zero_of_not_psd {m : ℕ} (L : ThetaLiftEvenLattice m)
    {T : ThetaLiftHalfInt} (hT : ¬ T.IsPosSemiDef) : thetaLiftRepCount L T = 0 := by
  by_contra hne
  obtain ⟨v, hv⟩ := (thetaLiftRepCount_pos_iff L T).mp (Nat.pos_of_ne_zero hne)
  apply hT
  have hn : 0 ≤ T.n := congrArg ThetaLiftHalfInt.n hv ▸ L.quadForm_nonneg (v 0)
  have hm : 0 ≤ T.m := congrArg ThetaLiftHalfInt.m hv ▸ L.quadForm_nonneg (v 1)
  have hdisc : 0 ≤ T.disc := by
    have hv0 : T.n = L.quadForm (v 0) := (congrArg ThetaLiftHalfInt.n hv).symm
    have hvr : T.r = QuadraticMap.polar L.quadForm (v 0) (v 1) :=
      (congrArg ThetaLiftHalfInt.r hv).symm
    have hv1 : T.m = L.quadForm (v 1) := (congrArg ThetaLiftHalfInt.m hv).symm
    have hnonneg : 0 ≤ L.quadForm ((-T.r) • v 0 + (2 * T.n) • v 1) := L.quadForm_nonneg _
    rw [thetaLift_quad_lincomb, ← hv0, ← hvr, ← hv1] at hnonneg
    have hfac : (-T.r) ^ 2 * T.n + (-T.r) * (2 * T.n) * T.r + (2 * T.n) ^ 2 * T.m =
        T.n * T.disc := by simp only [ThetaLiftHalfInt.disc]; ring
    rw [hfac] at hnonneg
    by_cases hn0 : T.n = 0
    · have hv0z : v 0 = 0 := (L.quadForm_eq_zero_iff (v 0)).mp (by omega)
      have hr0 : T.r = 0 := by rw [hvr, hv0z, QuadraticMap.polar_zero_left]
      simp [ThetaLiftHalfInt.disc, hn0, hr0]
    · have hnp : 0 < T.n := lt_of_le_of_ne hn (Ne.symm hn0)
      nlinarith
  exact ⟨hn, hm, hdisc⟩

/-- Exact constant-term representation count: $r_L(0) = 1$. -/
theorem thetaLiftRepCount_zero {m : ℕ} (L : ThetaLiftEvenLattice m) :
    thetaLiftRepCount L ThetaLiftHalfInt.zeroForm = 1 := by
  have hset : thetaLiftRepFinset L ThetaLiftHalfInt.zeroForm = {0} := by
    ext v
    rw [mem_thetaLiftRepFinset, Finset.mem_singleton]
    constructor
    · intro hv
      funext i; fin_cases i
      · exact (L.quadForm_eq_zero_iff (v 0)).mp (congrArg ThetaLiftHalfInt.n hv)
      · exact (L.quadForm_eq_zero_iff (v 1)).mp (congrArg ThetaLiftHalfInt.m hv)
    · rintro rfl
      ext <;> simp [thetaLiftMomentForm, ThetaLiftHalfInt.zeroForm]
  rw [thetaLiftRepCount, hset, Finset.card_singleton]

/-- **$\mathrm{GL}_2(\mathbb{Z})$-Invariance of Representation Numbers**:
$r_L(T[U]) = r_L(T)$ for all $U \in \mathrm{GL}_2(\mathbb{Z})$. -/
theorem thetaLiftRepCount_gl2Act {m : ℕ} (L : ThetaLiftEvenLattice m)
    (T : ThetaLiftHalfInt) (U : GL (Fin 2) ℤ) :
    thetaLiftRepCount L (T.gl2Act U.1) = thetaLiftRepCount L T := by
  let e := thetaLiftLeviEquiv (V := Fin (2 * m) → ℤ) U
  unfold thetaLiftRepCount
  refine Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun w hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩)
  · rw [mem_thetaLiftRepFinset] at hv ⊢
    change thetaLiftMomentForm L.quadForm (thetaLiftRightAct v (U⁻¹).1) = T
    rw [thetaLift_momentForm_rightAct, hv, ← ThetaLiftHalfInt.gl2Act_mul, U.mul_inv,
      ThetaLiftHalfInt.gl2Act_one]
  · rw [mem_thetaLiftRepFinset] at hw ⊢
    change thetaLiftMomentForm L.quadForm (thetaLiftRightAct w U.1) = T.gl2Act U.1
    rw [thetaLift_momentForm_rightAct, hw]

/-- **Isometry Invariance of Representation Numbers**: isometric lattices have equal $r_L(T)$. -/
theorem thetaLiftRepCount_isometry {m : ℕ} (L₁ L₂ : ThetaLiftEvenLattice m)
    (h : L₁.quadForm.IsometryEquiv L₂.quadForm) (T : ThetaLiftHalfInt) :
    thetaLiftRepCount L₁ T = thetaLiftRepCount L₂ T := by
  have hmom : ∀ {A B : ThetaLiftEvenLattice m} (e : A.quadForm.IsometryEquiv B.quadForm) v,
      thetaLiftMomentForm B.quadForm (fun i ↦ e (v i)) = thetaLiftMomentForm A.quadForm v := by
    intro A B e v
    ext
    · simp [thetaLiftMomentForm, e.map_app]
    · simp only [thetaLiftMomentForm, QuadraticMap.polar]
      rw [← map_add, e.map_app, e.map_app, e.map_app]
    · simp [thetaLiftMomentForm, e.map_app]
  unfold thetaLiftRepCount
  refine Finset.card_bij (fun v _ i ↦ h (v i))
    (fun v hv ↦ (mem_thetaLiftRepFinset L₂ T _).mpr
      ((hmom h v).trans ((mem_thetaLiftRepFinset L₁ T v).mp hv)))
    (fun _ _ _ _ heq ↦ funext fun i ↦ h.injective (congrFun heq i))
    (fun w hw ↦ ⟨fun i ↦ h.symm (w i),
      (mem_thetaLiftRepFinset L₁ T _).mpr
        ((hmom h.symm w).trans ((mem_thetaLiftRepFinset L₂ T w).mp hw)),
      by funext i; simp⟩)

/-- Standalone genus-$2$ Siegel upper half-space
$\mathbb{H}_2 = \{Z \in M_2(\mathbb{C}) \mid Z^{\mathsf{T}} = Z,\; \mathrm{Im}(Z) > 0\}$. -/
structure ThetaLiftUpperHalf where
  /-- Underlying $2 \times 2$ complex matrix $Z$. -/
  mat : Matrix (Fin 2) (Fin 2) ℂ
  /-- Symmetry $Z^{\mathsf{T}} = Z$. -/
  isSymm : mat.IsSymm
  /-- Positive definiteness of the imaginary part $Y = \mathrm{Im}(Z)$. -/
  imPosDef : (mat.map Complex.im).PosDef

/-- Exponential Fourier character $e^{2 \pi i \,\mathrm{tr}(T Z)}$ on $\mathbb{H}_2$. -/
@[expose]
noncomputable def thetaLiftExpKernel (T : ThetaLiftHalfInt) (Z : ThetaLiftUpperHalf) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * Matrix.trace (T.toComplexMat * Z.mat))

/-- **Positivity of $\mathrm{tr}(T \cdot \mathrm{Im}(Z))$** for $T \in \Lambda_2^+$ and
$Z \in \mathbb{H}_2$. -/
theorem thetaLift_trace_im_pos {T : ThetaLiftHalfInt} (hT : T.IsPosDef)
    (Z : ThetaLiftUpperHalf) : 0 < Matrix.trace (T.toRealMat * Z.mat.map Complex.im) := by
  let Y := Z.mat.map Complex.im
  have hY00 : 0 < Y 0 0 := Z.imPosDef.diag_pos (i := 0)
  have hYdet : 0 < Y.det := Z.imPosDef.det_pos
  have hYsym : Y 1 0 = Y 0 1 := by
    simpa [Y, Matrix.transpose_apply] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).im) Z.isSymm.eq
  have hn : (0 : ℝ) < (T.n : ℝ) := Int.cast_pos.mpr hT.1
  have hdisc : (0 : ℝ) < (T.disc : ℝ) := Int.cast_pos.mpr hT.2
  have htr : Matrix.trace (T.toRealMat * Y) =
      (T.n : ℝ) * Y 0 0 + (T.r : ℝ) * Y 0 1 + (T.m : ℝ) * Y 1 1 := by
    rw [Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ThetaLiftHalfInt.toRealMat, Matrix.of_apply,
      hYsym]; ring
  have hY11 : Y 1 1 = (Y.det + (Y 0 1) ^ 2) / Y 0 0 := by
    rw [Matrix.det_fin_two, hYsym]; field_simp [hY00.ne']; ring
  have hTm : (T.m : ℝ) = ((T.disc : ℝ) + (T.r : ℝ) ^ 2) / (4 * (T.n : ℝ)) := by
    simp only [ThetaLiftHalfInt.disc, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    field_simp [hn.ne']; ring
  have hmul : 4 * (T.n : ℝ) * Y 0 0 * Matrix.trace (T.toRealMat * Y) =
      (2 * (T.n : ℝ) * Y 0 0 + (T.r : ℝ) * Y 0 1) ^ 2 +
        (T.disc : ℝ) * (Y.det + (Y 0 1) ^ 2) + (T.r : ℝ) ^ 2 * Y.det := by
    rw [htr, hY11, hTm]; field_simp [hn.ne', hY00.ne']; ring
  nlinarith [sq_nonneg (2 * (T.n : ℝ) * Y 0 0 + (T.r : ℝ) * Y 0 1), sq_nonneg (Y 0 1),
    sq_nonneg (T.r : ℝ), mul_pos hdisc (by nlinarith [sq_nonneg (Y 0 1)] : 0 < Y.det + (Y 0 1) ^ 2),
    mul_nonneg (sq_nonneg (T.r : ℝ)) hYdet.le, mul_pos hn hY00]

/-- **Strict Exponential Decay on $\mathbb{H}_2$**: $\|e^{2\pi i\,\mathrm{tr}(T Z)}\| < 1$
for every $T \in \Lambda_2^+$ and $Z \in \mathbb{H}_2$. -/
theorem thetaLift_norm_expKernel_lt_one {T : ThetaLiftHalfInt} (hT : T.IsPosDef)
    (Z : ThetaLiftUpperHalf) : ‖thetaLiftExpKernel T Z‖ < 1 := by
  unfold thetaLiftExpKernel; rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * Matrix.trace (T.toComplexMat * Z.mat)).re =
      -(2 * Real.pi * Matrix.trace (T.toRealMat * Z.mat.map Complex.im)) := by
    have him : (Matrix.trace (T.toComplexMat * Z.mat)).im =
        Matrix.trace (T.toRealMat * Z.mat.map Complex.im) := by
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        ThetaLiftHalfInt.toComplexMat, Matrix.map_apply, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, him]; ring
  rw [hre]
  exact Real.exp_lt_one_iff.mpr (by nlinarith [thetaLift_trace_im_pos hT Z, Real.pi_pos])

/-- Weighted Siegel--Weil Fourier coefficient
$a_T(\theta_{L, \phi}) = \sum_{v \in L^2,\; T(v) = T} \phi(v)$. -/
@[expose]
noncomputable def thetaLiftWeightedCoeff {m : ℕ} (L : ThetaLiftEvenLattice m)
    (φ : (Fin 2 → Fin (2 * m) → ℤ) → ℂ) (T : ThetaLiftHalfInt) : ℂ :=
  ∑ v ∈ thetaLiftRepFinset L T, φ v

/-- Finite-cutoff Siegel--Weil theta kernel
$\Theta_B(Z; L, \phi) = \sum_{T \in B} a_T(\theta_{L, \phi}) e^{2\pi i \,\mathrm{tr}(T Z)}$. -/
@[expose]
noncomputable def thetaLiftThetaKernel {m : ℕ} (L : ThetaLiftEvenLattice m)
    (φ : (Fin 2 → Fin (2 * m) → ℤ) → ℂ) (B : Finset ThetaLiftHalfInt)
    (Z : ThetaLiftUpperHalf) : ℂ :=
  ∑ T ∈ B, thetaLiftWeightedCoeff L φ T * thetaLiftExpKernel T Z

/-- For the characteristic weight $\phi \equiv 1$, the Fourier coefficient equals $r_L(T)$. -/
theorem thetaLiftWeightedCoeff_indicator {m : ℕ} (L : ThetaLiftEvenLattice m)
    (T : ThetaLiftHalfInt) :
    thetaLiftWeightedCoeff L (fun _ ↦ 1) T = (thetaLiftRepCount L T : ℂ) := by
  simp [thetaLiftWeightedCoeff, thetaLiftRepCount]

/-- Additivity of `thetaLiftWeightedCoeff` in the Schwartz weight $\phi$. -/
theorem thetaLiftWeightedCoeff_add {m : ℕ} (L : ThetaLiftEvenLattice m)
    (φ₁ φ₂ : (Fin 2 → Fin (2 * m) → ℤ) → ℂ) (T : ThetaLiftHalfInt) :
    thetaLiftWeightedCoeff L (fun v ↦ φ₁ v + φ₂ v) T =
      thetaLiftWeightedCoeff L φ₁ T + thetaLiftWeightedCoeff L φ₂ T :=
  Finset.sum_add_distrib

/-- $\mathbb{C}$-linearity of `thetaLiftWeightedCoeff` in the Schwartz weight $\phi$. -/
theorem thetaLiftWeightedCoeff_smul {m : ℕ} (L : ThetaLiftEvenLattice m) (c : ℂ)
    (φ : (Fin 2 → Fin (2 * m) → ℤ) → ℂ) (T : ThetaLiftHalfInt) :
    thetaLiftWeightedCoeff L (fun v ↦ c * φ v) T = c * thetaLiftWeightedCoeff L φ T :=
  (Finset.mul_sum _ _ _).symm

/-- **Positivity and Non-Vanishing of Siegel--Weil Fourier Coefficients**: for any real-nonnegative
Schwartz weight $\phi$, $\mathrm{Re}\,a_T(\theta_{L, \phi}) > 0$ iff $T$ is represented by some
$v \in L^2$ with $\mathrm{Re}\,\phi(v) > 0$. -/
theorem thetaLiftWeightedCoeff_pos_iff {m : ℕ} (L : ThetaLiftEvenLattice m)
    (φ : (Fin 2 → Fin (2 * m) → ℤ) → ℂ) (hφ : ∀ v, 0 ≤ (φ v).re) (T : ThetaLiftHalfInt) :
    0 < (thetaLiftWeightedCoeff L φ T).re ↔
      ∃ v : Fin 2 → Fin (2 * m) → ℤ, thetaLiftMomentForm L.quadForm v = T ∧ 0 < (φ v).re := by
  rw [thetaLiftWeightedCoeff, Complex.re_sum]
  constructor
  · intro hpos; by_contra hall; push Not at hall
    have hzero : ∑ v ∈ thetaLiftRepFinset L T, (φ v).re = 0 :=
      Finset.sum_eq_zero fun v hv ↦
        le_antisymm (hall v ((mem_thetaLiftRepFinset L T v).mp hv)) (hφ v)
    linarith
  · rintro ⟨v, hv, hvp⟩
    exact Finset.sum_pos' (fun w _ ↦ hφ w) ⟨v, (mem_thetaLiftRepFinset L T v).mpr hv, hvp⟩

/-- Siegel--Weil genus average Fourier coefficient
$a_T(\Theta_{\mathcal{G}}) = (\sum_i w_i^{-1})^{-1} \sum_i w_i^{-1} r_{L_i}(T)$. -/
@[expose]
noncomputable def thetaLiftGenusAvg {ι : Type*} [Fintype ι] {m : ℕ}
    (genus : ι → ThetaLiftEvenLattice m) (autOrder : ι → ℝ) (T : ThetaLiftHalfInt) : ℝ :=
  (∑ i : ι, (autOrder i)⁻¹)⁻¹ * ∑ i : ι, (autOrder i)⁻¹ * (thetaLiftRepCount (genus i) T : ℝ)

/-- **Siegel--Weil Genus Positivity and Non-Vanishing**: $a_T(\Theta_{\mathcal{G}}) > 0$ iff $T$
is represented by at least one lattice in the genus. -/
theorem thetaLiftGenusAvg_pos_iff {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ}
    (genus : ι → ThetaLiftEvenLattice m) (autOrder : ι → ℝ) (hw : ∀ i, 0 < autOrder i)
    (T : ThetaLiftHalfInt) :
    0 < thetaLiftGenusAvg genus autOrder T ↔
      ∃ (i : ι) (v : Fin 2 → Fin (2 * m) → ℤ), thetaLiftMomentForm (genus i).quadForm v = T := by
  have hmass : 0 < ∑ i : ι, (autOrder i)⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hw i)) Finset.univ_nonempty
  unfold thetaLiftGenusAvg; rw [mul_pos_iff_of_pos_left (inv_pos.mpr hmass)]
  constructor
  · intro hpos; by_contra hall; push Not at hall
    have hzero : ∑ i : ι, (autOrder i)⁻¹ * (thetaLiftRepCount (genus i) T : ℝ) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have h0 : thetaLiftRepCount (genus i) T = 0 := by
          by_contra hne
          obtain ⟨v, hv⟩ := (thetaLiftRepCount_pos_iff (genus i) T).mp (Nat.pos_of_ne_zero hne)
          exact hall i v hv
        simp [h0]
    linarith
  · rintro ⟨i₀, v₀, hv₀⟩
    have hcnt : 0 < (thetaLiftRepCount (genus i₀) T : ℝ) :=
      Nat.cast_pos.mpr ((thetaLiftRepCount_pos_iff (genus i₀) T).mpr ⟨v₀, hv₀⟩)
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hw i).le) (Nat.cast_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (inv_pos.mpr (hw i₀)) hcnt⟩

end SiegelWeilThetaKernel

/-! ### 6. Rank-$4$ Ground Realization and Negative-Index Sharpness -/

section GroundRealization

/-- Standard rank-$4$ ($m = 2$) positive-definite even lattice with Gram matrix $2 I_4$ and
quadratic form $Q(v) = v_0^2 + v_1^2 + v_2^2 + v_3^2$. -/
@[expose]
def thetaLiftDiag2Lattice : ThetaLiftEvenLattice 2 where
  gram := Matrix.diagonal fun _ : Fin 4 ↦ (2 : ℤ)
  isSymm := Matrix.diagonal_transpose _
  evenDiag i := ⟨1, by simp⟩
  realPosDef := by
    have hmap : (Matrix.diagonal fun _ : Fin 4 ↦ (2 : ℤ)).map (Int.cast : ℤ → ℝ) =
        Matrix.diagonal fun _ : Fin 4 ↦ (2 : ℝ) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hmap]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.diagonal_transpose]) fun v hv ↦ ?_
    have hval : star v ⬝ᵥ ((Matrix.diagonal fun _ : Fin 4 ↦ (2 : ℝ)) *ᵥ v) =
        2 * ∑ i : Fin 4, (v i) ^ 2 := by
      simp only [Matrix.mulVec_diagonal, dotProduct, star_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hval]
    have hex : ∃ i : Fin 4, v i ≠ 0 := by by_contra h0; push Not at h0; exact hv (funext h0)
    obtain ⟨i₀, hi₀⟩ := hex
    linarith [Finset.sum_pos' (fun i _ ↦ sq_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩]

/-- Ground positivity: the standard rank-$4$ even lattice represents $T = \mathrm{diag}(1, 1)$
with strictly positive representation number $r_{2 I_4}(\mathrm{diag}(1, 1)) > 0$. -/
theorem thetaLift_ground_diag2_rep_pos :
    0 < thetaLiftRepCount thetaLiftDiag2Lattice ⟨1, 0, 1⟩ := by
  rw [thetaLiftRepCount_pos_iff]; refine ⟨![Pi.single 0 1, Pi.single 1 1], ?_⟩
  ext
  · change thetaLiftDiag2Lattice.quadFun (Pi.single 0 1) = 1; decide
  · rw [thetaLiftMomentForm, thetaLiftDiag2Lattice.polar_quadForm]; decide
  · change thetaLiftDiag2Lattice.quadFun (Pi.single 1 1) = 1; decide

/-- Sharpness check: the non-positive-semidefinite form $T = \mathrm{diag}(-1, 1)$ has
representation number $r_{2 I_4}(T) = 0$. -/
theorem thetaLift_ground_diag2_sharpness_neg :
    thetaLiftRepCount thetaLiftDiag2Lattice ⟨-1, 0, 1⟩ = 0 :=
  thetaLiftRepCount_eq_zero_of_not_psd thetaLiftDiag2Lattice fun h ↦ by
    have : (0 : ℤ) ≤ -1 := h.1; omega

end GroundRealization

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
