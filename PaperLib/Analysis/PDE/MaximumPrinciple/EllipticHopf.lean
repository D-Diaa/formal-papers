/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.PDE.Ellipticity.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Maximum Principles and Hopf's Lemma for Non-Divergence Elliptic Operators

This module develops a bundled interface for linear second-order uniformly elliptic differential
operators in non-divergence form on subsets of Euclidean space `EuclideanSpace ℝ ι`:
`L u(x) = ∑ᵢ ∑ⱼ aᵢⱼ(x) ∂ᵢ∂ⱼu(x) + b(x) · ∇u(x) + c(x) u(x)`,
where `a` is symmetric and uniformly elliptic (`TauCeti.PDE.UniformlyEllipticOn`), `b` is
uniformly bounded in Euclidean norm by `B ≥ 0`, and `c ≤ 0` on the domain `Ω`.

All theorems are proved under standard Lean axioms.

## Main declarations

* `PDE.MaxPrinciple.trace_mul_nonpos_of_posSemidef` and
  `PDE.MaxPrinciple.sum_mul_nonpos_of_posSemidef`: Schur-trace nonpositivity for the product of a
  positive semidefinite matrix with a negative semidefinite matrix.
* `PDE.MaxPrinciple.NondivEllipticOp`: bundled uniformly elliptic non-divergence operator with
  action `NondivEllipticOp.apply`, linearity API, Laplacian constructor, and a non-diagonal
  variable-coefficient witness on `EuclideanSpace ℝ (Fin 2)`.
* `PDE.MaxPrinciple.NondivEllipticOp.exp_inner_barrier_le` and
  `PDE.MaxPrinciple.NondivEllipticOp.exp_coord_barrier_pos`: exponential barrier lower bounds.
* `PDE.MaxPrinciple.elliptic_weak_max_principle_pointwise`,
  `PDE.MaxPrinciple.elliptic_weak_max_principle`,
  `PDE.MaxPrinciple.elliptic_weak_max_principle_of_c_eq_zero`,
  `PDE.MaxPrinciple.elliptic_weak_min_principle`,
  `PDE.MaxPrinciple.elliptic_comparison_principle`, and
  `PDE.MaxPrinciple.elliptic_dirichlet_uniqueness`: weak maximum, minimum, comparison, and
  Dirichlet uniqueness principles on arbitrary bounded open sets `Ω`.
* `PDE.MaxPrinciple.elliptic_apriori_sup_bound_pointwise` and
  `PDE.MaxPrinciple.elliptic_apriori_sup_bound`: quantitative `L^∞` a priori barrier estimates.
* `PDE.MaxPrinciple.hopfRadialBarrier`, `PDE.MaxPrinciple.hopf_boundary_ball_lemma`,
  `PDE.MaxPrinciple.hopf_boundary_ball_deriv_pos`, and
  `PDE.MaxPrinciple.hopf_boundary_ball_fderiv_pos`: Hopf's boundary-point lemma on interior balls.
* `PDE.MaxPrinciple.elliptic_strong_max_principle`,
  `PDE.MaxPrinciple.elliptic_strong_max_principle_of_c_eq_zero`, and
  `PDE.MaxPrinciple.elliptic_strong_comparison_principle`: elliptic strong maximum and comparison
  principles on preconnected open sets.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Chapter 3, Sections 3.1–3.3.
* E. Hopf, *A remark on linear elliptic differential equations of second order*, Proc. Amer. Math.
  Soc. 3 (1952), 791–793.
-/

public section

noncomputable section

namespace PDE.MaxPrinciple

open Filter Matrix Metric Set Topology
open scoped RealInnerProductSpace

section SchurTrace

variable {ι : Type*} [Fintype ι]

/-- **Schur-trace lemma.** If `A` is positive semidefinite and `-H` is positive semidefinite,
then `tr(A H) ≤ 0`. -/
theorem trace_mul_nonpos_of_posSemidef {A H : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hH : (-H).PosSemidef) : (A * H).trace ≤ 0 := by
  classical
  have hsymmA : ∀ i j, A j i = A i j := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.isHermitian i) j
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hH
  have hneg : (A * (-H)).trace = ∑ k : Fin m, star (v k) ⬝ᵥ (A *ᵥ v k) := by
    rw [hv, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsymmA j i]
    ring
  have hnonneg : 0 ≤ (A * (-H)).trace := by
    rw [hneg]
    exact Finset.sum_nonneg fun k _ ↦ by
      simpa [star_trivial] using hA.dotProduct_mulVec_nonneg (v k)
  rw [Matrix.mul_neg, Matrix.trace_neg] at hnonneg
  linarith

/-- **Entrywise Schur-trace lemma.** If `A` is positive semidefinite and `-H` is positive
semidefinite, then `∑ i, ∑ j, A i j * H i j ≤ 0`. -/
theorem sum_mul_nonpos_of_posSemidef {A H : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hH : (-H).PosSemidef) : ∑ i, ∑ j, A i j * H i j ≤ 0 := by
  have hsymmH : ∀ i j, H j i = H i j := fun i j ↦ by
    have h := congrFun (congrFun hH.isHermitian i) j
    simpa [Matrix.conjTranspose_apply, neg_inj] using h
  have htr : ∑ i, ∑ j, A i j * H i j = (A * H).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymmH i j]
  rw [htr]
  exact trace_mul_nonpos_of_posSemidef hA hH

end SchurTrace

section Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A linear second-order uniformly elliptic differential operator in non-divergence form on
`Ω ⊆ EuclideanSpace ℝ ι`, representing
`L u(x) = ∑ᵢ ∑ⱼ aᵢⱼ(x) ∂ᵢ∂ⱼu(x) + ∂_{b(x)} u(x) + c(x) u(x)`
with symmetric uniformly elliptic principal matrix `a`, uniformly bounded drift `b`, and
nonpositive zeroth-order coefficient `c`. -/
structure NondivEllipticOp (Ω : Set (EuclideanSpace ℝ ι)) where
  /-- Principal second-order diffusion matrix `a(x)`. -/
  a : EuclideanSpace ℝ ι → Matrix ι ι ℝ
  /-- First-order drift vector field `b(x)`. -/
  b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι
  /-- Zeroth-order potential coefficient `c(x)`. -/
  c : EuclideanSpace ℝ ι → ℝ
  /-- Uniform lower ellipticity constant `λ > 0`. -/
  lam : ℝ
  /-- Uniform upper ellipticity constant `Λ ≥ λ`. -/
  Lam : ℝ
  /-- Uniform bound `B ≥ 0` on the drift vector norm `‖b(x)‖`. -/
  B : ℝ
  /-- Symmetry of the diffusion matrix on `Ω`. -/
  isSymm_a : ∀ ⦃x⦄, x ∈ Ω → (a x).IsSymm
  /-- Uniform ellipticity of the diffusion matrix on `Ω`. -/
  uniformlyElliptic : TauCeti.PDE.UniformlyEllipticOn Ω a lam Lam
  /-- Uniform norm bound on the drift field on `Ω`. -/
  drift_bound : ∀ ⦃x⦄, x ∈ Ω → ‖b x‖ ≤ B
  /-- Nonnegativity of the drift bound `B`. -/
  B_nonneg : 0 ≤ B
  /-- Nonpositivity of the zeroth-order coefficient `c` on `Ω`. -/
  c_nonpos : ∀ ⦃x⦄, x ∈ Ω → c x ≤ 0

namespace NondivEllipticOp

variable {Ω : Set (EuclideanSpace ℝ ι)}

/-- Pointwise evaluation of a non-divergence elliptic operator on a scalar function `u`:
`L u(x) = ∑ᵢ ∑ⱼ aᵢⱼ(x) ∂ᵢ∂ⱼu(x) + D u(x)(b(x)) + c(x) u(x)`. -/
def apply (L : NondivEllipticOp Ω) (u : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (∑ i, ∑ j, L.a x i j *
    fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
  fderiv ℝ u x (L.b x) + L.c x * u x

/-- Unfolding formula for `NondivEllipticOp.apply`. -/
theorem apply_def (L : NondivEllipticOp Ω) (u : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    L.apply u x =
      (∑ i, ∑ j, L.a x i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      fderiv ℝ u x (L.b x) + L.c x * u x := by
  rfl

/-- Coordinate-sum expansion of the operator action, writing `D u(x)(b(x))` as
`∑ i, bᵢ(x) ∂ᵢu(x)`. -/
theorem apply_eq_coord_sum (L : NondivEllipticOp Ω) (u : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    L.apply u x =
      (∑ i, ∑ j, L.a x i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      (∑ i, L.b x i * fderiv ℝ u x (EuclideanSpace.single i 1)) + L.c x * u x := by
  rw [apply_def]
  have hdrift : fderiv ℝ u x (L.b x) =
      ∑ i, L.b x i * fderiv ℝ u x (EuclideanSpace.single i 1) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr (L.b x)]
    simp [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, smul_eq_mul]
  rw [hdrift]

/-- The lower ellipticity constant of `L` is strictly positive. -/
theorem lam_pos (L : NondivEllipticOp Ω) : 0 < L.lam :=
  L.uniformlyElliptic.pos

/-- The lower ellipticity constant of `L` is at most its upper ellipticity constant. -/
theorem lam_le_Lam (L : NondivEllipticOp Ω) : L.lam ≤ L.Lam :=
  L.uniformlyElliptic.le

/-- At every point `x ∈ Ω`, the diffusion matrix `L.a x` is positive definite. -/
theorem a_posDef (L : NondivEllipticOp Ω) {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) :
    (L.a x).PosDef :=
  L.uniformlyElliptic.posDef hx (L.isSymm_a hx)

/-- At every point `x ∈ Ω`, the diffusion matrix `L.a x` is positive semidefinite. -/
theorem a_posSemidef (L : NondivEllipticOp Ω) {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) :
    (L.a x).PosSemidef :=
  (L.a_posDef hx).posSemidef

/-- At every point `x ∈ Ω`, the trace of `L.a x` is bounded by `card ι * L.Lam`. -/
theorem trace_a_le (L : NondivEllipticOp Ω) {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) :
    (L.a x).trace ≤ Fintype.card ι * L.Lam :=
  L.uniformlyElliptic.trace_le hx

/-- At an interior local maximum of a `C²` function, the principal second-order part of `L` is
nonpositive. -/
theorem principalPart_nonpos_of_isLocalMax (L : NondivEllipticOp Ω)
    {u : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ Ω) (hu : ContDiffAt ℝ 2 u x) (hmax : IsLocalMax u x) :
    ∑ i, ∑ j, L.a x i j *
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ 0 :=
  TauCeti.PDE.sum_mul_fderiv_fderiv_nonpos_of_isLocalMax
    (L.uniformlyElliptic.quadraticForm_nonneg hx) hu hmax

/-- Applying `L` to the zero function yields zero. -/
@[simp]
theorem apply_zero (L : NondivEllipticOp Ω) (x : EuclideanSpace ℝ ι) :
    L.apply 0 x = 0 := by
  rw [apply_def]
  have h1 : fderiv ℝ (0 : EuclideanSpace ℝ ι → ℝ) = 0 := by
    ext y v
    change fderiv ℝ (fun _ : EuclideanSpace ℝ ι ↦ (0 : ℝ)) y v = 0
    simp
  simp [h1]

/-- Applying `L` to a constant function `fun _ ↦ r` yields `L.c x * r`. -/
@[simp]
theorem apply_const (L : NondivEllipticOp Ω) (r : ℝ) (x : EuclideanSpace ℝ ι) :
    L.apply (fun _ ↦ r) x = L.c x * r := by
  rw [apply_def]
  have h1 : fderiv ℝ (fun _ : EuclideanSpace ℝ ι ↦ r) = 0 := by
    ext y v
    simp
  simp [h1]

/-- Applying `L` commutes with negation. -/
@[simp]
theorem apply_neg (L : NondivEllipticOp Ω) (u : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    L.apply (-u) x = -L.apply u x := by
  rw [apply_def, apply_def, TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_neg, Pi.neg_apply]
  ring

/-- Applying `L` commutes with scalar multiplication. -/
@[simp]
theorem apply_smul (L : NondivEllipticOp Ω) (r : ℝ) (u : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    L.apply (r • u) x = r * L.apply u x := by
  rw [apply_def, apply_def]
  have hprin : ∑ i, ∑ j, L.a x i j *
      fderiv ℝ (fderiv ℝ (r • u)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      r * ∑ i, ∑ j, L.a x i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    simpa [Pi.smul_def, smul_eq_mul] using
      TauCeti.PDE.sum_mul_fderiv_fderiv_const_mul (L.a x) u r x
  have hdrift : fderiv ℝ (r • u) x (L.b x) = r * fderiv ℝ u x (L.b x) := by
    rw [fderiv_const_smul_field]
    simp [smul_eq_mul]
  rw [hprin, hdrift, Pi.smul_apply, smul_eq_mul]
  ring

/-- Applying `L` is additive on functions that are `C²` at `x`. -/
theorem apply_add (L : NondivEllipticOp Ω) {u v : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    L.apply (u + v) x = L.apply u x + L.apply v x := by
  rw [apply_def, apply_def, apply_def]
  have hlin := TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := L.a x) hu hv 1 (L.b x)
  rw [one_smul, one_mul] at hlin
  rw [hlin, Pi.add_apply]
  ring

/-- Applying `L` is subtractive on functions that are `C²` at `x`. -/
theorem apply_sub (L : NondivEllipticOp Ω) {u v : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    L.apply (u - v) x = L.apply u x - L.apply v x := by
  have huv : u - v = u + (-1 : ℝ) • v := by rw [neg_one_smul, sub_eq_add_neg]
  have hv' : ContDiffAt ℝ 2 ((-1 : ℝ) • v) x := hv.const_smul (-1 : ℝ)
  rw [huv, L.apply_add hu hv', L.apply_smul]
  ring

/-- The classical Laplacian `Δ u = ∑ᵢ ∂ᵢ² u` as a `NondivEllipticOp Ω` with `a = I`, `b = 0`,
`c = 0`, `λ = Λ = 1`, and `B = 0`. -/
def laplacian (Ω : Set (EuclideanSpace ℝ ι)) : NondivEllipticOp Ω where
  a := fun _ ↦ 1
  b := fun _ ↦ 0
  c := fun _ ↦ 0
  lam := 1
  Lam := 1
  B := 0
  isSymm_a := fun _ _ ↦ Matrix.isSymm_one
  uniformlyElliptic := TauCeti.PDE.uniformlyEllipticOn_const_one_one Ω
  drift_bound := fun _ _ ↦ by simp
  B_nonneg := le_rfl
  c_nonpos := fun _ _ ↦ le_rfl

/-- The diffusion matrix of the Laplacian is the identity matrix. -/
@[simp]
theorem laplacian_a (Ω : Set (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) :
    (laplacian Ω).a x = 1 := by rfl

/-- The drift field of the Laplacian vanishes identically. -/
@[simp]
theorem laplacian_b (Ω : Set (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) :
    (laplacian Ω).b x = 0 := by rfl

/-- The zeroth-order potential of the Laplacian vanishes identically. -/
@[simp]
theorem laplacian_c (Ω : Set (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) :
    (laplacian Ω).c x = 0 := by rfl

/-- The lower ellipticity constant of the Laplacian is `1`. -/
@[simp]
theorem laplacian_lam (Ω : Set (EuclideanSpace ℝ ι)) : (laplacian Ω).lam = 1 := by rfl

/-- The upper ellipticity constant of the Laplacian is `1`. -/
@[simp]
theorem laplacian_Lam (Ω : Set (EuclideanSpace ℝ ι)) : (laplacian Ω).Lam = 1 := by rfl

/-- The drift bound of the Laplacian is `0`. -/
@[simp]
theorem laplacian_B (Ω : Set (EuclideanSpace ℝ ι)) : (laplacian Ω).B = 0 := by rfl

/-- The Laplacian acts on `u` at `x` as the trace of the Hessian `∑ᵢ ∂ᵢ² u(x)`. -/
@[simp]
theorem laplacian_apply (Ω : Set (EuclideanSpace ℝ ι)) (u : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    (laplacian Ω).apply u x =
      ∑ i, fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [apply_def]
  simp [laplacian, Matrix.one_apply]

/-- An explicit non-trivial variable-coefficient, non-diagonal symmetric elliptic operator on
`EuclideanSpace ℝ (Fin 2)` with nonzero drift and strictly negative zeroth-order coefficient:
`a(x) = [[2 + (1 + ‖x‖²)⁻¹, 1/2], [1/2, 3]]`, `b(x) = (sin x₁, cos x₀)`, and
`c(x) = -(1 + x₀²)⁻¹`, with constants `λ = 3/2`, `Λ = 4`, and `B = 2`. -/
def exampleVarCoeff (Ω : Set (EuclideanSpace ℝ (Fin 2))) : NondivEllipticOp Ω where
  a := fun x ↦ Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 2 + (1 + ‖x‖ ^ 2)⁻¹
    | 0, 1 => (1 / 2 : ℝ)
    | 1, 0 => (1 / 2 : ℝ)
    | 1, 1 => 3
  b := fun x ↦ EuclideanSpace.single 0 (Real.sin (x 1)) + EuclideanSpace.single 1 (Real.cos (x 0))
  c := fun x ↦ -(1 + (x 0) ^ 2)⁻¹
  lam := 3 / 2
  Lam := 4
  B := 2
  isSymm_a := fun x _ ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  uniformlyElliptic := by
    refine TauCeti.PDE.UniformlyEllipticOn.of_bounds (by norm_num) (by norm_num)
      (fun {x} _ ξ ↦ ?_) (fun {x} _ η ξ ↦ ?_)
    · have hinv : 0 ≤ (1 + ‖x‖ ^ 2)⁻¹ := by positivity
      have hnorm : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + (ξ 1) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      rw [hnorm, Matrix.toQuadraticForm'_apply, dotProduct, Fin.sum_univ_two]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
      nlinarith [sq_nonneg (ξ 0 + ξ 1), sq_nonneg (ξ 0)]
    · have hinv0 : 0 ≤ (1 + ‖x‖ ^ 2)⁻¹ := by positivity
      have hinv1 : (1 + ‖x‖ ^ 2)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]
        linarith [sq_nonneg ‖x‖]
      have hηsq : |η 0| ^ 2 + |η 1| ^ 2 = ‖η‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs, sq_abs]
      have hξsq : |ξ 0| ^ 2 + |ξ 1| ^ 2 = ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs, sq_abs]
      have hcs : |η 0| * |ξ 0| + |η 1| * |ξ 1| ≤ ‖η‖ * ‖ξ‖ := by
        refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg η) (norm_nonneg ξ))
        rw [mul_pow, ← hηsq, ← hξsq]
        nlinarith [sq_nonneg (|η 0| * |ξ 1| - |η 1| * |ξ 0|)]
      have hcs' : |η 0| * |ξ 1| + |η 1| * |ξ 0| ≤ ‖η‖ * ‖ξ‖ := by
        refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg η) (norm_nonneg ξ))
        rw [mul_pow, ← hηsq, ← hξsq]
        nlinarith [sq_nonneg (|η 0| * |ξ 0| - |η 1| * |ξ 1|)]
      rw [dotProduct, Fin.sum_univ_two]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
      have habs :
          |η 0 * ((2 + (1 + ‖x‖ ^ 2)⁻¹) * ξ 0 + 1 / 2 * ξ 1) +
            η 1 * (1 / 2 * ξ 0 + 3 * ξ 1)| ≤
            3 * (|η 0| * |ξ 0|) + (1 / 2) * (|η 0| * |ξ 1| + |η 1| * |ξ 0|) +
              3 * (|η 1| * |ξ 1|) := by
        have hterm1 : |η 0 * ((2 + (1 + ‖x‖ ^ 2)⁻¹) * ξ 0)| ≤ 3 * (|η 0| * |ξ 0|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (a := 2 + (1 + ‖x‖ ^ 2)⁻¹) (by linarith)]
          nlinarith [mul_nonneg (abs_nonneg (η 0)) (abs_nonneg (ξ 0))]
        have hrew : η 0 * ((2 + (1 + ‖x‖ ^ 2)⁻¹) * ξ 0 + 1 / 2 * ξ 1) +
            η 1 * (1 / 2 * ξ 0 + 3 * ξ 1) =
            η 0 * ((2 + (1 + ‖x‖ ^ 2)⁻¹) * ξ 0) +
              (1 / 2 * (η 0 * ξ 1) + 1 / 2 * (η 1 * ξ 0)) + 3 * (η 1 * ξ 1) := by ring
        rw [hrew]
        refine (abs_add_le _ _).trans ?_
        have h2 := abs_add_le (η 0 * ((2 + (1 + ‖x‖ ^ 2)⁻¹) * ξ 0))
          (1 / 2 * (η 0 * ξ 1) + 1 / 2 * (η 1 * ξ 0))
        have h3 := abs_add_le (1 / 2 * (η 0 * ξ 1)) (1 / 2 * (η 1 * ξ 0))
        have h4 : |1 / 2 * (η 0 * ξ 1)| = 1 / 2 * (|η 0| * |ξ 1|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (a := (1 / 2 : ℝ)) (by norm_num)]
        have h5 : |1 / 2 * (η 1 * ξ 0)| = 1 / 2 * (|η 1| * |ξ 0|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (a := (1 / 2 : ℝ)) (by norm_num)]
        have h6 : |3 * (η 1 * ξ 1)| = 3 * (|η 1| * |ξ 1|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (a := (3 : ℝ)) (by norm_num)]
        linarith
      nlinarith [norm_nonneg η, norm_nonneg ξ]
  drift_bound := fun x _ ↦ by
    refine (norm_add_le _ _).trans ?_
    simp only [PiLp.norm_single, Real.norm_eq_abs]
    linarith [Real.abs_sin_le_one (x 1), Real.abs_cos_le_one (x 0)]
  B_nonneg := by norm_num
  c_nonpos := fun x _ ↦ by
    rw [neg_nonpos]
    positivity

/-- The off-diagonal entry of `exampleVarCoeff` is nonzero (`1/2`), confirming non-diagonality. -/
theorem exampleVarCoeff_offDiag_ne_zero (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (exampleVarCoeff Ω).a x 0 1 ≠ 0 := by
  change (1 / 2 : ℝ) ≠ 0
  norm_num

/-- The drift field of `exampleVarCoeff` is nonzero at the origin. -/
theorem exampleVarCoeff_drift_zero_ne_zero (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    (exampleVarCoeff Ω).b 0 ≠ 0 := by
  intro h
  have h1 : (exampleVarCoeff Ω).b 0 1 = 0 := by rw [h]; rfl
  change (EuclideanSpace.single (0 : Fin 2) (Real.sin ((0 : EuclideanSpace ℝ (Fin 2)) 1)) +
    EuclideanSpace.single (1 : Fin 2) (Real.cos ((0 : EuclideanSpace ℝ (Fin 2)) 0))) 1 = 0 at h1
  simp at h1

/-- The zeroth-order coefficient of `exampleVarCoeff` is strictly negative everywhere. -/
theorem exampleVarCoeff_c_neg (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (exampleVarCoeff Ω).c x < 0 := by
  change -(1 + (x 0) ^ 2)⁻¹ < 0
  rw [neg_lt_zero]
  positivity

/-! ### Exponential barriers -/

/-- **Exponential inner-product barrier lower bound.** For any unit vector `e`, exponent `γ ≥ 0`,
and point `x ∈ Ω`, the principal plus drift part of `L` applied to `w(y) = exp(γ ⟪e, y⟫)` is at
least `γ (γ λ - B) exp(γ ⟪e, x⟫)`. -/
theorem exp_inner_barrier_le (L : NondivEllipticOp Ω) {x e : EuclideanSpace ℝ ι}
    (hx : x ∈ Ω) (he : ‖e‖ = 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    γ * (γ * L.lam - L.B) * Real.exp (γ * ⟪e, x⟫) ≤
      (∑ i, ∑ j, L.a x i j *
        fderiv ℝ (fderiv ℝ fun y ↦ Real.exp (γ * ⟪e, y⟫)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      fderiv ℝ (fun y ↦ Real.exp (γ * ⟪e, y⟫)) x (L.b x) := by
  have hinner : -L.B ≤ ⟪e, L.b x⟫ := by
    have h := (abs_le.mp (abs_real_inner_le_norm e (L.b x))).1
    rw [he, one_mul] at h
    linarith [L.drift_bound hx]
  have hQ : L.lam ≤ (L.a x).toQuadraticForm' e := by
    simpa [he] using L.uniformlyElliptic.lower_bound hx e
  have hprin : ∑ i, ∑ j, L.a x i j *
      fderiv ℝ (fderiv ℝ fun y ↦ Real.exp (γ * ⟪e, y⟫)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      γ ^ 2 * (L.a x).toQuadraticForm' e * Real.exp (γ * ⟪e, x⟫) := by
    simp only [TauCeti.fderiv_fderiv_exp_inner_apply, EuclideanSpace.inner_single_right, one_mul,
      conj_trivial, Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hprin, TauCeti.fderiv_exp_inner_apply]
  have hw : 0 < Real.exp (γ * ⟪e, x⟫) := Real.exp_pos _
  nlinarith [mul_le_mul_of_nonneg_right hQ (mul_nonneg (sq_nonneg γ) hw.le),
    mul_le_mul_of_nonneg_right hinner (mul_nonneg hγ hw.le)]

/-- **Coordinate exponential barrier positivity.** For any coordinate `i : ι` and exponent
`γ > B / λ`, the principal plus drift part of `L` applied to `y ↦ exp(γ yᵢ)` is strictly positive
at every `x ∈ Ω`. -/
theorem exp_coord_barrier_pos (L : NondivEllipticOp Ω) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ Ω) (i : ι) {γ : ℝ} (hγ : L.B / L.lam < γ) :
    0 < (∑ j, ∑ k, L.a x j k *
          fderiv ℝ (fderiv ℝ fun y ↦ Real.exp (γ * y i)) x
            (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) +
        fderiv ℝ (fun y ↦ Real.exp (γ * y i)) x (L.b x) := by
  have he : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  have hfn : (fun y : EuclideanSpace ℝ ι ↦ Real.exp (γ * y i)) =
      (fun y : EuclideanSpace ℝ ι ↦ Real.exp (γ * ⟪EuclideanSpace.single i 1, y⟫)) := by
    ext y
    simp [EuclideanSpace.inner_single_left]
  rw [hfn]
  have hγpos : 0 < γ := (div_nonneg L.B_nonneg L.lam_pos.le).trans_lt hγ
  have hγlam : L.B < γ * L.lam := (div_lt_iff₀ L.lam_pos).mp hγ
  have hpos : 0 < γ * (γ * L.lam - L.B) * Real.exp (γ * ⟪EuclideanSpace.single i 1, x⟫) :=
    mul_pos (mul_pos hγpos (sub_pos.mpr hγlam)) (Real.exp_pos _)
  exact hpos.trans_le (L.exp_inner_barrier_le hx he hγpos.le)

/-- When `L.c x = 0`, the coordinate exponential barrier `y ↦ exp(γ yᵢ)` with `γ > B / λ`
satisfies `0 < L.apply (fun y ↦ Real.exp (γ * y i)) x`. -/
theorem exp_coord_barrier_apply_pos_of_c_eq_zero (L : NondivEllipticOp Ω)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) (hc0 : L.c x = 0) (i : ι)
    {γ : ℝ} (hγ : L.B / L.lam < γ) :
    0 < L.apply (fun y ↦ Real.exp (γ * y i)) x := by
  rw [apply_def, hc0, zero_mul, add_zero]
  exact L.exp_coord_barrier_pos hx i hγ

end NondivEllipticOp

end Operator

section WeakMaximumPrinciple

/-- Every nonempty bounded open subset of a nontrivial Euclidean space has nonempty frontier. -/
theorem frontier_nonempty_of_isOpen_isBounded {ι : Type*} [Finite ι] [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) : (frontier Ω).Nonempty := by
  have := Fintype.ofFinite ι
  classical
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hclosed : IsClosed Ω := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    by_contra hyΩ
    have hyfr : y ∈ frontier Ω := ⟨hy, by rwa [hΩ_open.interior_eq]⟩
    rw [h] at hyfr
    exact hyfr
  have hclopen : IsClopen Ω := ⟨hclosed, hΩ_open⟩
  have huniv : Ω = Set.univ := hclopen.eq_univ hΩ_ne
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hΩ_bdd
  obtain ⟨i⟩ := ‹Nonempty ι›
  set x : EuclideanSpace ℝ ι := (max R 0 + 1) • EuclideanSpace.single i 1
  have hx : ‖x‖ ≤ R := hR x (huniv ▸ Set.mem_univ x)
  have hnorm : ‖x‖ = max R 0 + 1 := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg]
    linarith [le_max_right R 0]
  linarith [le_max_left R 0]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Pointwise weak maximum principle for non-divergence elliptic operators.** Let `Ω` be a
bounded open subset of `EuclideanSpace ℝ ι` (`[Nonempty ι]`), and let `u` be continuous on
`closure Ω`, `C²` on `Ω`, and a subsolution `0 ≤ L u` on `Ω`. Then every nonnegative upper bound
`m` for `u` on `frontier Ω` bounds `u` on all of `closure Ω`.

This theorem requires no regularity on `Ω` beyond openness and boundedness; in particular it does
not assume `interior (closure Ω) = Ω`. -/
theorem elliptic_weak_max_principle_pointwise [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (L : NondivEllipticOp Ω) {u : EuclideanSpace ℝ ι → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hcont : ContinuousOn u (closure Ω)) (hcd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (hsub : ∀ x ∈ Ω, 0 ≤ L.apply u x) (hbdry : ∀ z ∈ frontier Ω, u z ≤ m) :
    ∀ x ∈ closure Ω, u x ≤ m := by
  intro x hx
  have hK : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ ι)
  set e : EuclideanSpace ℝ ι := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := norm_smul_inv_norm hv
  set α : ℝ := L.B / L.lam + 1
  have hαpos : 0 < α := by
    have := div_nonneg L.B_nonneg L.lam_pos.le
    linarith
  set w : EuclideanSpace ℝ ι → ℝ := fun y ↦ Real.exp (α * ⟪e, y⟫)
  have hwcd : ContDiff ℝ 2 w := (TauCeti.contDiff_exp_inner α e).of_le (by norm_cast)
  refine BddAbove.le_of_forall_pos_exists_add_mul_le
    (hK.bddAbove_image hwcd.continuous.continuousOn) fun ε hε ↦ ?_
  obtain ⟨z, hzcl, hzmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩
    (hcont.add (hwcd.continuous.continuousOn.const_smul ε))
  have huz : u z ≤ m := by
    by_cases hzΩ : z ∈ Ω
    · by_contra hlt
      have huzpos : 0 ≤ u z := hm.trans (not_le.mp hlt).le
      have hαlam : α * L.lam - L.B = L.lam := by
        simp only [α]
        field_simp [L.lam_pos.ne']
        ring
      have hLw : 0 < (∑ i, ∑ j, L.a z i j *
          fderiv ℝ (fderiv ℝ w) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          fderiv ℝ w z (L.b z) := by
        have hbar := L.exp_inner_barrier_le hzΩ he hαpos.le
        rw [hαlam] at hbar
        exact (mul_pos (mul_pos hαpos L.lam_pos) (Real.exp_pos _)).trans_le hbar
      have hgcd : ContDiffAt ℝ 2 (u + ε • w) z :=
        (hcd z hzΩ).add (hwcd.contDiffAt.const_smul ε)
      have hzloc : IsLocalMax (u + ε • w) z :=
        hzmax.isLocalMax (Filter.mem_of_superset (hΩ_open.mem_nhds hzΩ) subset_closure)
      refine TauCeti.PDE.not_isLocalMax_of_sum_mul_fderiv_fderiv_add_fderiv_pos (v := L.b z)
        (L.uniformlyElliptic.quadraticForm_nonneg hzΩ) hgcd ?_ hzloc
      rw [TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_add_smul (hcd z hzΩ) hwcd.contDiffAt]
      have hsubz := hsub z hzΩ
      rw [NondivEllipticOp.apply_def] at hsubz
      have hcu : L.c z * u z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (L.c_nonpos hzΩ) huzpos
      nlinarith [mul_pos hε hLw]
    · have hzfr : z ∈ frontier Ω := ⟨hzcl, by rwa [hΩ_open.interior_eq]⟩
      exact hbdry z hzfr
  refine ⟨z, hzcl, ?_, huz⟩
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using isMaxOn_iff.mp hzmax x hx

/-- **Pointwise weak maximum principle when `c = 0`.** Without a zeroth-order term, no sign
restriction on the boundary upper bound `m` is needed. -/
theorem elliptic_weak_max_principle_pointwise_of_c_eq_zero [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (L : NondivEllipticOp Ω) (hc0 : ∀ x ∈ Ω, L.c x = 0)
    {u : EuclideanSpace ℝ ι → ℝ} {m : ℝ}
    (hcont : ContinuousOn u (closure Ω)) (hcd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (hsub : ∀ x ∈ Ω, 0 ≤ L.apply u x) (hbdry : ∀ z ∈ frontier Ω, u z ≤ m) :
    ∀ x ∈ closure Ω, u x ≤ m := by
  intro x hx
  have hfn : (fun z : EuclideanSpace ℝ ι ↦ u z - m) = u - (fun _ ↦ m) := rfl
  have h := elliptic_weak_max_principle_pointwise hΩ_open hΩ_bdd L (u := fun y ↦ u y - m)
    (m := 0) le_rfl (hcont.sub continuousOn_const)
    (fun y hy ↦ (hcd y hy).sub contDiffAt_const)
    (fun y hy ↦ by
      rw [hfn, L.apply_sub (hcd y hy) contDiffAt_const, L.apply_const, hc0 y hy, zero_mul, sub_zero]
      exact hsub y hy)
    (fun z hz ↦ sub_nonpos.mpr (hbdry z hz)) x hx
  exact sub_nonpos.mp h

/-- **Supremum weak maximum principle.** On a nonempty bounded open domain `Ω`, a `C²` subsolution
`u` continuous up to `closure Ω` satisfies `sup_Ω u ≤ sup_{∂Ω} max(u, 0)`. -/
theorem elliptic_weak_max_principle [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) (L : NondivEllipticOp Ω) {u : EuclideanSpace ℝ ι → ℝ}
    (hcont : ContinuousOn u (closure Ω)) (hcd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (hsub : ∀ x ∈ Ω, 0 ≤ L.apply u x) :
    sSup (u '' Ω) ≤ sSup ((fun x ↦ max (u x) 0) '' frontier Ω) := by
  have hfr_ne : (frontier Ω).Nonempty :=
    frontier_nonempty_of_isOpen_isBounded hΩ_open hΩ_bdd hΩ_ne
  have hfr_compact : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hmax_cont : ContinuousOn (fun x ↦ max (u x) 0) (frontier Ω) :=
    ContinuousOn.sup (hcont.mono frontier_subset_closure) continuousOn_const
  have hbdd : BddAbove ((fun x ↦ max (u x) 0) '' frontier Ω) :=
    (hfr_compact.image_of_continuousOn hmax_cont).bddAbove
  set m : ℝ := sSup ((fun x ↦ max (u x) 0) '' frontier Ω)
  have hm : 0 ≤ m := by
    obtain ⟨z₀, hz₀⟩ := hfr_ne
    exact (le_max_right (u z₀) 0).trans (le_csSup hbdd ⟨z₀, hz₀, rfl⟩)
  have hle : ∀ x ∈ closure Ω, u x ≤ m :=
    elliptic_weak_max_principle_pointwise hΩ_open hΩ_bdd L hm hcont hcd hsub fun z hz ↦
      (le_max_left (u z) 0).trans (le_csSup hbdd ⟨z, hz, rfl⟩)
  refine csSup_le (hΩ_ne.image u) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hle x (subset_closure hx)

/-- **Supremum weak maximum principle when `c = 0`.** On a nonempty bounded open domain `Ω`, if
`L.c = 0` on `Ω` and `0 ≤ L u`, then `sup_Ω u = sup_{∂Ω} u`. -/
theorem elliptic_weak_max_principle_of_c_eq_zero [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) (L : NondivEllipticOp Ω) (hc0 : ∀ x ∈ Ω, L.c x = 0)
    {u : EuclideanSpace ℝ ι → ℝ} (hcont : ContinuousOn u (closure Ω))
    (hcd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (hsub : ∀ x ∈ Ω, 0 ≤ L.apply u x) :
    sSup (u '' Ω) = sSup (u '' frontier Ω) := by
  have hfr_ne : (frontier Ω).Nonempty :=
    frontier_nonempty_of_isOpen_isBounded hΩ_open hΩ_bdd hΩ_ne
  have hfr_compact : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hbdd_fr : BddAbove (u '' frontier Ω) :=
    (hfr_compact.image_of_continuousOn (hcont.mono frontier_subset_closure)).bddAbove
  have hbdd_Ω : BddAbove (u '' Ω) :=
    (hΩ_bdd.isCompact_closure.image_of_continuousOn hcont).bddAbove.mono
      (Set.image_mono subset_closure)
  apply le_antisymm
  · refine csSup_le (hΩ_ne.image u) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact elliptic_weak_max_principle_pointwise_of_c_eq_zero hΩ_open hΩ_bdd L hc0 hcont hcd hsub
      (fun z hz ↦ le_csSup hbdd_fr ⟨z, hz, rfl⟩) x (subset_closure hx)
  · refine csSup_le (hfr_ne.image u) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hzcl : z ∈ closure Ω := frontier_subset_closure hz
    have : (𝓝[Ω] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hzcl
    have htend : Tendsto u (𝓝[Ω] z) (𝓝 (u z)) :=
      (hcont z hzcl).mono subset_closure
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact le_csSup hbdd_Ω ⟨y, hy, rfl⟩

/-- **Pointwise weak minimum principle.** On a bounded open set `Ω`, a `C²` supersolution
`L u ≤ 0` continuous on `closure Ω` is bounded below on `closure Ω` by every nonpositive lower
bound on `frontier Ω`. -/
theorem elliptic_weak_min_principle_pointwise [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (L : NondivEllipticOp Ω) {u : EuclideanSpace ℝ ι → ℝ} {m : ℝ} (hm : m ≤ 0)
    (hcont : ContinuousOn u (closure Ω)) (hcd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (hsuper : ∀ x ∈ Ω, L.apply u x ≤ 0) (hbdry : ∀ z ∈ frontier Ω, m ≤ u z) :
    ∀ x ∈ closure Ω, m ≤ u x := by
  intro x hx
  have h := elliptic_weak_max_principle_pointwise hΩ_open hΩ_bdd L (u := -u) (m := -m)
    (neg_nonneg.mpr hm) hcont.neg (fun y hy ↦ (hcd y hy).neg)
    (fun y hy ↦ by rw [L.apply_neg]; exact neg_nonneg.mpr (hsuper y hy))
    (fun z hz ↦ by simpa using hbdry z hz) x hx
  simpa using h

/-- **Infimum weak minimum principle.** On a nonempty bounded open domain `Ω`, a `C²` supersolution
`L u ≤ 0` continuous up to `closure Ω` satisfies `inf_{∂Ω} min(u, 0) ≤ inf_Ω u`. -/
theorem elliptic_weak_min_principle [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) (L : NondivEllipticOp Ω) {u : EuclideanSpace ℝ ι → ℝ}
    (hcont : ContinuousOn u (closure Ω)) (hcd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (hsuper : ∀ x ∈ Ω, L.apply u x ≤ 0) :
    sInf ((fun x ↦ min (u x) 0) '' frontier Ω) ≤ sInf (u '' Ω) := by
  have hfr_ne : (frontier Ω).Nonempty :=
    frontier_nonempty_of_isOpen_isBounded hΩ_open hΩ_bdd hΩ_ne
  have hfr_compact : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hmin_cont : ContinuousOn (fun x ↦ min (u x) 0) (frontier Ω) :=
    ContinuousOn.inf (hcont.mono frontier_subset_closure) continuousOn_const
  have hbdd : BddBelow ((fun x ↦ min (u x) 0) '' frontier Ω) :=
    (hfr_compact.image_of_continuousOn hmin_cont).bddBelow
  set m : ℝ := sInf ((fun x ↦ min (u x) 0) '' frontier Ω)
  have hm : m ≤ 0 := by
    obtain ⟨z₀, hz₀⟩ := hfr_ne
    exact (csInf_le hbdd ⟨z₀, hz₀, rfl⟩).trans (min_le_right (u z₀) 0)
  have hge : ∀ x ∈ closure Ω, m ≤ u x :=
    elliptic_weak_min_principle_pointwise hΩ_open hΩ_bdd L hm hcont hcd hsuper fun z hz ↦
      (csInf_le hbdd ⟨z, hz, rfl⟩).trans (min_le_left (u z) 0)
  refine le_csInf (hΩ_ne.image u) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hge x (subset_closure hx)

/-- **Weak comparison principle.** If `u` and `v` are continuous on `closure Ω` and `C²` on `Ω`
with `L v ≤ L u` on `Ω` and `u ≤ v` on `frontier Ω`, then `u ≤ v` on `closure Ω`. -/
theorem elliptic_comparison_principle [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (L : NondivEllipticOp Ω) {u v : EuclideanSpace ℝ ι → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hv_cont : ContinuousOn v (closure Ω))
    (hu_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (hv_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
    (hL : ∀ x ∈ Ω, L.apply v x ≤ L.apply u x) (hbdry : ∀ z ∈ frontier Ω, u z ≤ v z) :
    ∀ x ∈ closure Ω, u x ≤ v x := by
  intro x hx
  have h := elliptic_weak_max_principle_pointwise hΩ_open hΩ_bdd L (u := u - v) (m := 0) le_rfl
    (hu_cont.sub hv_cont) (fun y hy ↦ (hu_cd y hy).sub (hv_cd y hy))
    (fun y hy ↦ by rw [L.apply_sub (hu_cd y hy) (hv_cd y hy)]; exact sub_nonneg.mpr (hL y hy))
    (fun z hz ↦ sub_nonpos.mpr (hbdry z hz)) x hx
  exact sub_nonpos.mp h

/-- **Uniqueness for the classical Dirichlet problem.** Two functions continuous on `closure Ω`
and `C²` on `Ω` that have the same image under `L` on `Ω` and agree on `frontier Ω` agree on
all of `closure Ω`. -/
theorem elliptic_dirichlet_uniqueness [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (L : NondivEllipticOp Ω) {u v : EuclideanSpace ℝ ι → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hv_cont : ContinuousOn v (closure Ω))
    (hu_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (hv_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
    (hL : ∀ x ∈ Ω, L.apply u x = L.apply v x) (hbdry : Set.EqOn u v (frontier Ω)) :
    Set.EqOn u v (closure Ω) := fun x hx ↦
  le_antisymm
    (elliptic_comparison_principle hΩ_open hΩ_bdd L hu_cont hv_cont hu_cd hv_cd
      (fun y hy ↦ (hL y hy).ge) (fun _ hz ↦ (hbdry hz).le) x hx)
    (elliptic_comparison_principle hΩ_open hΩ_bdd L hv_cont hu_cont hv_cd hu_cd
      (fun y hy ↦ (hL y hy).le) (fun _ hz ↦ (hbdry hz).ge) x hx)

end WeakMaximumPrinciple

section AprioriEstimate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Pointwise quantitative `L^∞` a priori estimate.** Let `Ω` be a bounded open set in
`EuclideanSpace ℝ ι` (`[Nonempty ι]`). If `u` is continuous on `closure Ω` and `C²` on `Ω`, with
`|L u| ≤ F` on `Ω` and `|u| ≤ M` on `frontier Ω`, then on all of `closure Ω`,
`|u(x)| ≤ M + ((exp((B/λ + 1) diam Ω) - 1) / λ) F`. -/
theorem elliptic_apriori_sup_bound_pointwise [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (L : NondivEllipticOp Ω) {u : EuclideanSpace ℝ ι → ℝ} {M F : ℝ}
    (hM : 0 ≤ M) (hF : 0 ≤ F) (hcont : ContinuousOn u (closure Ω))
    (hcd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (hL : ∀ x ∈ Ω, |L.apply u x| ≤ F) (hbdry : ∀ z ∈ frontier Ω, |u z| ≤ M) :
    ∀ x ∈ closure Ω,
      |u x| ≤ M + ((Real.exp ((L.B / L.lam + 1) * Metric.diam Ω) - 1) / L.lam) * F := by
  intro x hx
  have hK : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ ι)
  set e : EuclideanSpace ℝ ι := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := norm_smul_inv_norm hv
  set α : ℝ := L.B / L.lam + 1
  have hαge1 : 1 ≤ α := le_add_of_nonneg_left (div_nonneg L.B_nonneg L.lam_pos.le)
  have hαpos : 0 < α := zero_lt_one.trans_le hαge1
  set d : ℝ := Metric.diam Ω
  obtain ⟨x₀, hx₀cl, hx₀min⟩ := hK.exists_isMinOn ⟨x, hx⟩
    (by fun_prop : Continuous fun y : EuclideanSpace ℝ ι ↦ ⟪e, y⟫).continuousOn
  have hslab : ∀ y ∈ closure Ω, 0 ≤ ⟪e, y⟫ - ⟪e, x₀⟫ ∧ ⟪e, y⟫ - ⟪e, x₀⟫ ≤ d := by
    intro y hy
    refine ⟨sub_nonneg.mpr (hx₀min hy), ?_⟩
    rw [← inner_sub_right]
    calc ⟪e, y - x₀⟫ ≤ ‖e‖ * ‖y - x₀‖ := real_inner_le_norm _ _
      _ = dist y x₀ := by rw [he, one_mul, dist_eq_norm]
      _ ≤ Metric.diam (closure Ω) := Metric.dist_le_diam_of_mem hK.isBounded hy hx₀cl
      _ = d := Metric.diam_closure Ω
  set w : EuclideanSpace ℝ ι → ℝ := fun y ↦ Real.exp (α * ⟪e, y⟫)
  have hwcd : ContDiff ℝ 2 w := (TauCeti.contDiff_exp_inner α e).of_le (by norm_cast)
  set r : ℝ := F / L.lam * Real.exp (-(α * ⟪e, x₀⟫))
  have hr : 0 ≤ r := by
    have := div_nonneg hF L.lam_pos.le
    positivity
  set g : EuclideanSpace ℝ ι → ℝ :=
    (fun _ ↦ M + F / L.lam * Real.exp (α * d)) + (-r) • w
  have hrw : ∀ y, r * w y = F / L.lam * Real.exp (α * (⟪e, y⟫ - ⟪e, x₀⟫)) := fun y ↦ by
    simp only [r, w, mul_assoc, ← Real.exp_add]
    ring_nf
  have hg_eval : ∀ y, g y = M + F / L.lam * Real.exp (α * d) - r * w y := fun y ↦ by
    simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hFl : 0 ≤ F / L.lam := div_nonneg hF L.lam_pos.le
  have hrw_bounds : ∀ y ∈ closure Ω,
      F / L.lam ≤ r * w y ∧ r * w y ≤ F / L.lam * Real.exp (α * d) := fun y hy ↦ by
    rw [hrw]
    obtain ⟨h0, hd⟩ := hslab y hy
    exact ⟨le_mul_of_one_le_right hFl (Real.one_le_exp (mul_nonneg hαpos.le h0)),
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hαpos.le)) hFl⟩
  have hgcd : ContDiff ℝ 2 g := contDiff_const.add (hwcd.const_smul (-r))
  have hLg : ∀ y ∈ Ω, L.apply g y ≤ -F := fun y hy ↦ by
    have hgy_nonneg : 0 ≤ g y := by
      linarith [hg_eval y, (hrw_bounds y (subset_closure hy)).2]
    have hαlam : α * L.lam - L.B = L.lam := by
      simp only [α]
      field_simp [L.lam_pos.ne']
      ring
    have hLw : α * L.lam * w y ≤
        (∑ i, ∑ j, L.a y i j *
          fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        fderiv ℝ w y (L.b y) := by
      have hbar := L.exp_inner_barrier_le hy he hαpos.le
      rw [hαlam] at hbar
      exact hbar
    have hL_split : L.apply g y =
        -r * ((∑ i, ∑ j, L.a y i j *
          fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          fderiv ℝ w y (L.b y)) + L.c y * g y := by
      have hw' : ContDiffAt ℝ 2 ((-r) • w) y := hwcd.contDiffAt.const_smul (-r)
      have h1 : L.apply g y = L.apply (fun _ ↦ M + F / L.lam * Real.exp (α * d)) y +
          (-r) * L.apply w y := by
        simpa only [g] using (L.apply_add contDiffAt_const hw').trans (by rw [L.apply_smul])
      rw [h1, L.apply_const, NondivEllipticOp.apply_def, hg_eval y]
      ring
    have hc_nonpos : L.c y * g y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (L.c_nonpos hy) hgy_nonneg
    have hF_le : F ≤ r * (α * L.lam * w y) := by
      have h1 : r * (α * L.lam * w y) = α * L.lam * (r * w y) := by ring
      have h2 : α * L.lam * (F / L.lam) = α * F := by field_simp [L.lam_pos.ne']
      have h3 : α * L.lam * (F / L.lam) ≤ α * L.lam * (r * w y) :=
        mul_le_mul_of_nonneg_left (hrw_bounds y (subset_closure hy)).1
          (mul_nonneg hαpos.le L.lam_pos.le)
      have h4 : F ≤ α * F := le_mul_of_one_le_left hF hαge1
      linarith
    have hmul := mul_le_mul_of_nonneg_left hLw hr
    rw [hL_split]
    linarith
  have hu_le_g : u x ≤ g x :=
    elliptic_comparison_principle hΩ_open hΩ_bdd L hcont hgcd.continuous.continuousOn
      hcd (fun _ _ ↦ hgcd.contDiffAt)
      (fun y hy ↦ (hLg y hy).trans (abs_le.mp (hL y hy)).1)
      (fun z hz ↦ (abs_le.mp (hbdry z hz)).2.trans
        (by linarith [hg_eval z, (hrw_bounds z (frontier_subset_closure hz)).2])) x hx
  have hnegu_le_g : -u x ≤ g x :=
    elliptic_comparison_principle hΩ_open hΩ_bdd L hcont.neg hgcd.continuous.continuousOn
      (fun y hy ↦ (hcd y hy).neg) (fun _ _ ↦ hgcd.contDiffAt)
      (fun y hy ↦ (hLg y hy).trans (by rw [L.apply_neg]; linarith [(abs_le.mp (hL y hy)).2]))
      (fun z hz ↦ by
        rw [Pi.neg_apply]
        have h1 := (abs_le.mp (hbdry z hz)).1
        linarith [hg_eval z, (hrw_bounds z (frontier_subset_closure hz)).2]) x hx
  have hgx_le : g x ≤ M + ((Real.exp (α * d) - 1) / L.lam) * F := by
    have hring : ((Real.exp (α * d) - 1) / L.lam) * F =
        F / L.lam * Real.exp (α * d) - F / L.lam := by ring
    rw [hring, hg_eval x]
    linarith [(hrw_bounds x hx).1]
  exact abs_le.mpr ⟨by linarith, hu_le_g.trans hgx_le⟩

/-- **Supremum quantitative `L^∞` a priori estimate.** On a nonempty bounded open domain `Ω`, if
`u` is continuous on `closure Ω` and `C²` on `Ω` with `|L u|` bounded above on `Ω`, then
`sup_Ω |u| ≤ sup_{∂Ω} |u| + ((exp((B/λ + 1) diam Ω) - 1) / λ) sup_Ω |L u|`. -/
theorem elliptic_apriori_sup_bound [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) (L : NondivEllipticOp Ω) {u : EuclideanSpace ℝ ι → ℝ}
    (hcont : ContinuousOn u (closure Ω)) (hcd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (hL_bdd : BddAbove ((fun x ↦ |L.apply u x|) '' Ω)) :
    sSup ((fun x ↦ |u x|) '' Ω) ≤
      sSup ((fun x ↦ |u x|) '' frontier Ω) +
        ((Real.exp ((L.B / L.lam + 1) * Metric.diam Ω) - 1) / L.lam) *
          sSup ((fun x ↦ |L.apply u x|) '' Ω) := by
  have hfr_ne : (frontier Ω).Nonempty :=
    frontier_nonempty_of_isOpen_isBounded hΩ_open hΩ_bdd hΩ_ne
  have hfr_compact : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have habs_cont : ContinuousOn (fun x ↦ |u x|) (frontier Ω) :=
    (hcont.mono frontier_subset_closure).abs
  have hbdd_M : BddAbove ((fun x ↦ |u x|) '' frontier Ω) :=
    (hfr_compact.image_of_continuousOn habs_cont).bddAbove
  set M : ℝ := sSup ((fun x ↦ |u x|) '' frontier Ω)
  set F : ℝ := sSup ((fun x ↦ |L.apply u x|) '' Ω)
  have hM : 0 ≤ M := by
    obtain ⟨z₀, hz₀⟩ := hfr_ne
    exact (abs_nonneg (u z₀)).trans (le_csSup hbdd_M ⟨z₀, hz₀, rfl⟩)
  have hF : 0 ≤ F := by
    obtain ⟨x₀, hx₀⟩ := hΩ_ne
    exact (abs_nonneg (L.apply u x₀)).trans (le_csSup hL_bdd ⟨x₀, hx₀, rfl⟩)
  refine csSup_le (hΩ_ne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact elliptic_apriori_sup_bound_pointwise hΩ_open hΩ_bdd L hM hF hcont hcd
    (fun y hy ↦ le_csSup hL_bdd ⟨y, hy, rfl⟩)
    (fun z hz ↦ le_csSup hbdd_M ⟨z, hz, rfl⟩) x (subset_closure hx)

end AprioriEstimate

section HopfBarrier

variable {ι : Type*} [Fintype ι]

/-- **Hopf's radial Gaussian barrier** centered at `y` with radius `R` and exponent `α`:
`v(x) = exp(-α ‖x - y‖²) - exp(-α R²)`. -/
def hopfRadialBarrier (y : EuclideanSpace ℝ ι) (R α : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (-α * ‖x - y‖ ^ 2) - Real.exp (-α * R ^ 2)

/-- Unfolding formula for `hopfRadialBarrier`. -/
theorem hopfRadialBarrier_def (y : EuclideanSpace ℝ ι) (R α : ℝ) (x : EuclideanSpace ℝ ι) :
    hopfRadialBarrier y R α x = Real.exp (-α * ‖x - y‖ ^ 2) - Real.exp (-α * R ^ 2) := by
  rfl

/-- Hopf's radial barrier vanishes when `‖x - y‖ = R`. -/
@[simp]
theorem hopfRadialBarrier_eq_zero_of_norm_sub_eq {y x : EuclideanSpace ℝ ι} {R α : ℝ}
    (hx : ‖x - y‖ = R) :
    hopfRadialBarrier y R α x = 0 := by
  rw [hopfRadialBarrier_def, hx, sub_self]

/-- Hopf's radial barrier vanishes on the sphere `Metric.sphere y R`. -/
theorem hopfRadialBarrier_eq_zero_of_mem_sphere {y x : EuclideanSpace ℝ ι} {R α : ℝ}
    (hx : x ∈ Metric.sphere y R) :
    hopfRadialBarrier y R α x = 0 :=
  hopfRadialBarrier_eq_zero_of_norm_sub_eq (mem_sphere_iff_norm.mp hx)

/-- Hopf's radial barrier is strictly positive on the open ball `Metric.ball y R` for `α > 0`. -/
theorem hopfRadialBarrier_pos_of_mem_ball {y x : EuclideanSpace ℝ ι} {R α : ℝ}
    (hα : 0 < α) (hx : x ∈ Metric.ball y R) :
    0 < hopfRadialBarrier y R α x := by
  rw [hopfRadialBarrier_def, sub_pos]
  apply Real.exp_lt_exp.mpr
  have hdist : ‖x - y‖ < R := by rwa [← dist_eq_norm, ← mem_ball]
  have hsq : ‖x - y‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg (x - y)]
  nlinarith

end HopfBarrier

section HopfLemma

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Explicit formula for `L` applied to Hopf's radial barrier `hopfRadialBarrier y R α`. -/
theorem NondivEllipticOp.apply_hopfRadialBarrier {Ω : Set (EuclideanSpace ℝ ι)}
    (L : NondivEllipticOp Ω) (y : EuclideanSpace ℝ ι) (R α : ℝ) (x : EuclideanSpace ℝ ι) :
    L.apply (hopfRadialBarrier y R α) x =
      (4 * α ^ 2 * (L.a x).toQuadraticForm' (x - y) - 2 * α * (L.a x).trace -
        2 * α * ⟪x - y, L.b x⟫) * Real.exp (-α * ‖x - y‖ ^ 2) +
      L.c x * hopfRadialBarrier y R α x := by
  rw [NondivEllipticOp.apply_def]
  have hD : fderiv ℝ (hopfRadialBarrier y R α) =
      fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦ Real.exp (-α * ‖z - y‖ ^ 2)) :=
    funext fun _ ↦ fderiv_sub_const _
  rw [hD, TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_exp_neg_mul_norm_sub_sq]

/-- On the annulus `R / 2 ≤ ‖x - y‖ < R` inside `Metric.ball y R ⊆ Ω`, Hopf's radial barrier is
a strict subsolution `0 < L v(x)` once `α ≥ 1` satisfies
`2 (card ι * Λ) + 2 R B + |γ| < 4 λ (R / 2)² α`. -/
theorem NondivEllipticOp.hopfRadialBarrier_apply_pos {Ω : Set (EuclideanSpace ℝ ι)}
    (L : NondivEllipticOp Ω) {y x : EuclideanSpace ℝ ι} {R α γ : ℝ}
    (hball : Metric.ball y R ⊆ Ω) (hR : 0 < R)
    (hc_lb : ∀ z ∈ Metric.ball y R, -γ ≤ L.c z)
    (hx_ball : x ∈ Metric.ball y R) (hx_ann : R / 2 ≤ ‖x - y‖)
    (hα1 : 1 ≤ α)
    (hαbig : 2 * (Fintype.card ι * L.Lam) + 2 * R * L.B + |γ| <
      4 * L.lam * (R / 2) ^ 2 * α) :
    0 < L.apply (hopfRadialBarrier y R α) x := by
  rw [L.apply_hopfRadialBarrier]
  have hxΩ : x ∈ Ω := hball hx_ball
  have hαpos : 0 < α := zero_lt_one.trans_le hα1
  set g : ℝ := Real.exp (-α * ‖x - y‖ ^ 2)
  have hg : 0 < g := Real.exp_pos _
  have hdist_lt : ‖x - y‖ < R := by rwa [← dist_eq_norm, ← mem_ball]
  have hv_pos : 0 < hopfRadialBarrier y R α x := hopfRadialBarrier_pos_of_mem_ball hαpos hx_ball
  have hv_lt : hopfRadialBarrier y R α x < g := by
    rw [hopfRadialBarrier_def]
    linarith [Real.exp_pos (-α * R ^ 2)]
  have hc_ge : -|γ| ≤ L.c x := (neg_le_neg (le_abs_self γ)).trans (hc_lb x hx_ball)
  have hcv : -|γ| * g ≤ L.c x * hopfRadialBarrier y R α x := by
    have h1 : -|γ| * g ≤ -|γ| * hopfRadialBarrier y R α x :=
      mul_le_mul_of_nonpos_left hv_lt.le (neg_nonpos.mpr (abs_nonneg γ))
    have h2 : -|γ| * hopfRadialBarrier y R α x ≤ L.c x * hopfRadialBarrier y R α x :=
      mul_le_mul_of_nonneg_right hc_ge hv_pos.le
    exact h1.trans h2
  have hQ : L.lam * (R / 2) ^ 2 ≤ (L.a x).toQuadraticForm' (x - y) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx_ann 2) L.lam_pos.le).trans
      (L.uniformlyElliptic.lower_bound hxΩ (x - y))
  have htr : (L.a x).trace ≤ Fintype.card ι * L.Lam := L.trace_a_le hxΩ
  have hinner : ⟪x - y, L.b x⟫ ≤ R * L.B :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul hdist_lt.le (L.drift_bound hxΩ) (norm_nonneg _) hR.le)
  have hcoeff : |γ| < 4 * α ^ 2 * (L.a x).toQuadraticForm' (x - y) -
      2 * α * (L.a x).trace - 2 * α * ⟪x - y, L.b x⟫ := by
    nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 4 * α ^ 2),
      mul_lt_mul_of_pos_left hαbig hαpos,
      mul_le_mul_of_nonneg_left htr (by positivity : (0 : ℝ) ≤ 2 * α),
      mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ 2 * α),
      mul_le_mul_of_nonneg_right hα1 (abs_nonneg γ)]
  have hmain : |γ| * g < (4 * α ^ 2 * (L.a x).toQuadraticForm' (x - y) -
      2 * α * (L.a x).trace - 2 * α * ⟪x - y, L.b x⟫) * g :=
    mul_lt_mul_of_pos_right hcoeff hg
  linarith

/-- **Hopf's boundary-point lemma.** Let `Metric.ball y R ⊆ Ω` be an interior ball tangent to
`frontier Ω` at `x₀ ∈ frontier Ω ∩ Metric.sphere y R`. Suppose `L.c` is bounded below on the ball,
`u` is `C²` on `Metric.ball y R`, continuous within `Metric.ball y R` at `x₀`, satisfies
`0 ≤ L u` and `u < u x₀` on the ball, and either `L.c = 0` on the ball or `0 ≤ u x₀`. Then `u`
decreases at least linearly along the inward normal: there exist `ε > 0` and `δ > 0` such that
`ε t ≤ u x₀ - u (x₀ - t • (R⁻¹ • (x₀ - y)))` for all `t ∈ (0, δ)`. -/
theorem hopf_boundary_ball_lemma {Ω : Set (EuclideanSpace ℝ ι)} (L : NondivEllipticOp Ω)
    {y x₀ : EuclideanSpace ℝ ι} {R γ : ℝ} {u : EuclideanSpace ℝ ι → ℝ}
    (hball : Metric.ball y R ⊆ Ω) (hR : 0 < R) (hx₀ : x₀ ∈ frontier Ω ∩ Metric.sphere y R)
    (hc_lb : ∀ x ∈ Metric.ball y R, -γ ≤ L.c x)
    (hcd : ∀ x ∈ Metric.ball y R, ContDiffAt ℝ 2 u x)
    (hcont : ContinuousWithinAt u (Metric.ball y R) x₀)
    (hsub : ∀ x ∈ Metric.ball y R, 0 ≤ L.apply u x)
    (hlt : ∀ x ∈ Metric.ball y R, u x < u x₀)
    (hsign : (∀ x ∈ Metric.ball y R, L.c x = 0) ∨ 0 ≤ u x₀) :
    ∃ ε > 0, ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ, ε * t ≤ u x₀ - u (x₀ - t • (R⁻¹ • (x₀ - y))) := by
  refine TauCeti.PDE.exists_pos_mul_le_sub_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv
    (a := L.a) (b := L.b) (c := fun x ↦ -L.c x) (u := u) (y := y) (x₀ := x₀) (R := R)
    (lam := L.lam) (Λ := Fintype.card ι * L.Lam) (β := L.B) (γ := γ)
    hR hx₀.2 L.lam_pos
    (fun x hx ↦ L.uniformlyElliptic.lower_bound (hball hx))
    (fun x hx ↦ L.trace_a_le (hball hx))
    (fun x hx ↦ L.drift_bound (hball hx))
    (fun x hx ↦ neg_le.mp (hc_lb x hx))
    hcd hcont
    (fun x hx ↦ by
      have h := hsub x hx
      rw [NondivEllipticOp.apply_def] at h
      linarith)
    hlt ?_
  rcases hsign with hc0 | hnonneg
  · exact Or.inl fun x hx ↦ by rw [hc0 x hx, neg_zero]
  · exact Or.inr (Or.inl ⟨fun x hx ↦ neg_nonneg.mpr (L.c_nonpos (hball hx)), hnonneg⟩)

/-- **Hopf's boundary-point lemma (outward normal derivative form).** Under the hypotheses of
`hopf_boundary_ball_lemma`, if `t ↦ u (x₀ + t • ν)` has a left derivative `d` at `0` along the
outward unit normal `ν = R⁻¹ • (x₀ - y)`, then `0 < d`. -/
theorem hopf_boundary_ball_deriv_pos {Ω : Set (EuclideanSpace ℝ ι)} (L : NondivEllipticOp Ω)
    {y x₀ : EuclideanSpace ℝ ι} {R γ d : ℝ} {u : EuclideanSpace ℝ ι → ℝ}
    (hball : Metric.ball y R ⊆ Ω) (hR : 0 < R) (hx₀ : x₀ ∈ frontier Ω ∩ Metric.sphere y R)
    (hc_lb : ∀ x ∈ Metric.ball y R, -γ ≤ L.c x)
    (hcd : ∀ x ∈ Metric.ball y R, ContDiffAt ℝ 2 u x)
    (hcont : ContinuousWithinAt u (Metric.ball y R) x₀)
    (hsub : ∀ x ∈ Metric.ball y R, 0 ≤ L.apply u x)
    (hlt : ∀ x ∈ Metric.ball y R, u x < u x₀)
    (hsign : (∀ x ∈ Metric.ball y R, L.c x = 0) ∨ 0 ≤ u x₀)
    (hd : HasDerivWithinAt (fun t : ℝ ↦ u (x₀ + t • (R⁻¹ • (x₀ - y)))) d (Set.Iic 0) 0) :
    0 < d := by
  refine TauCeti.PDE.pos_of_hasDerivWithinAt_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv
    (a := L.a) (b := L.b) (c := fun x ↦ -L.c x) (u := u) (y := y) (x₀ := x₀) (R := R)
    (lam := L.lam) (Λ := Fintype.card ι * L.Lam) (β := L.B) (γ := γ)
    hR hx₀.2 L.lam_pos
    (fun x hx ↦ L.uniformlyElliptic.lower_bound (hball hx))
    (fun x hx ↦ L.trace_a_le (hball hx))
    (fun x hx ↦ L.drift_bound (hball hx))
    (fun x hx ↦ neg_le.mp (hc_lb x hx))
    hcd hcont
    (fun x hx ↦ by
      have h := hsub x hx
      rw [NondivEllipticOp.apply_def] at h
      linarith)
    hlt ?_ hd
  rcases hsign with hc0 | hnonneg
  · exact Or.inl fun x hx ↦ by rw [hc0 x hx, neg_zero]
  · exact Or.inr (Or.inl ⟨fun x hx ↦ neg_nonneg.mpr (L.c_nonpos (hball hx)), hnonneg⟩)

/-- **Hopf's boundary-point lemma (Fréchet derivative form).** When `u` is differentiable at `x₀`,
the directional derivative along the outward unit normal `R⁻¹ • (x₀ - y)` is strictly positive. -/
theorem hopf_boundary_ball_fderiv_pos {Ω : Set (EuclideanSpace ℝ ι)} (L : NondivEllipticOp Ω)
    {y x₀ : EuclideanSpace ℝ ι} {R γ : ℝ} {u : EuclideanSpace ℝ ι → ℝ}
    (hball : Metric.ball y R ⊆ Ω) (hR : 0 < R) (hx₀ : x₀ ∈ frontier Ω ∩ Metric.sphere y R)
    (hc_lb : ∀ x ∈ Metric.ball y R, -γ ≤ L.c x)
    (hcd : ∀ x ∈ Metric.ball y R, ContDiffAt ℝ 2 u x)
    (hdiff : DifferentiableAt ℝ u x₀)
    (hsub : ∀ x ∈ Metric.ball y R, 0 ≤ L.apply u x)
    (hlt : ∀ x ∈ Metric.ball y R, u x < u x₀)
    (hsign : (∀ x ∈ Metric.ball y R, L.c x = 0) ∨ 0 ≤ u x₀) :
    0 < fderiv ℝ u x₀ (R⁻¹ • (x₀ - y)) := by
  set ν : EuclideanSpace ℝ ι := R⁻¹ • (x₀ - y)
  have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • ν) ν 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add x₀
  have hd : HasDerivAt (fun t : ℝ ↦ u (x₀ + t • ν)) (fderiv ℝ u x₀ ν) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  exact hopf_boundary_ball_deriv_pos L hball hR hx₀ hc_lb hcd
    hdiff.continuousAt.continuousWithinAt hsub hlt hsign hd.hasDerivWithinAt

end HopfLemma

section StrongMaximumPrinciple

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma locallyElliptic {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_open : IsOpen Ω)
    (L : NondivEllipticOp Ω) :
    ∀ x ∈ Ω, ∃ lam > 0, ∀ᶠ z in 𝓝 x,
      ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (L.a z).toQuadraticForm' ξ :=
  fun _ hx ↦ ⟨L.lam, L.lam_pos,
    Filter.eventually_of_mem (hΩ_open.mem_nhds hx) fun _ hz ↦ L.uniformlyElliptic.lower_bound hz⟩

private lemma locallyBoundedTrace {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_open : IsOpen Ω)
    (L : NondivEllipticOp Ω) :
    ∀ x ∈ Ω, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ (L.a z).trace :=
  fun _ hx ↦ Filter.isBoundedUnder_of_eventually_le
    (Filter.eventually_of_mem (hΩ_open.mem_nhds hx) fun _ hz ↦ L.trace_a_le hz)

private lemma locallyBoundedDrift {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_open : IsOpen Ω)
    (L : NondivEllipticOp Ω) :
    ∀ x ∈ Ω, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ ‖L.b z‖ :=
  fun _ hx ↦ Filter.isBoundedUnder_of_eventually_le
    (Filter.eventually_of_mem (hΩ_open.mem_nhds hx) fun _ hz ↦ L.drift_bound hz)

private lemma locallyBoundedNegC {Ω : Set (EuclideanSpace ℝ ι)} (L : NondivEllipticOp Ω)
    (hc_lb : ∀ x ∈ Ω, (𝓝 x).IsBoundedUnder (· ≥ ·) L.c) :
    ∀ x ∈ Ω, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ -L.c z := fun x hx ↦ by
  obtain ⟨m, hm⟩ := hc_lb x hx
  exact Filter.isBoundedUnder_of_eventually_le
    ((Filter.eventually_map.mp hm).mono fun _ hz ↦ neg_le_neg hz)

/-- **Elliptic strong maximum principle.** Let `Ω` be an open preconnected subset of
`EuclideanSpace ℝ ι`, and let `L : NondivEllipticOp Ω` have locally lower-bounded zeroth-order
coefficient `L.c`. If `u` is `C²` on `Ω`, satisfies `0 ≤ L u` on `Ω`, and attains a nonnegative
maximum over `Ω` at an interior point `p ∈ Ω`, then `u` is constant on `Ω`. -/
theorem elliptic_strong_max_principle {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (L : NondivEllipticOp Ω) (hc_lb : ∀ x ∈ Ω, (𝓝 x).IsBoundedUnder (· ≥ ·) L.c)
    {u : EuclideanSpace ℝ ι → ℝ} {p : EuclideanSpace ℝ ι}
    (hcd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (hsub : ∀ x ∈ Ω, 0 ≤ L.apply u x)
    (hp : p ∈ Ω) (hmax : IsMaxOn u Ω p) (hnonneg : 0 ≤ u p) :
    Set.EqOn u (Function.const _ (u p)) Ω :=
  TauCeti.PDE.eqOn_const_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isMaxOn
    (a := L.a) (b := L.b) (c := fun x ↦ -L.c x) (u := u)
    hΩ_open hp hΩ_conn hcd (locallyElliptic hΩ_open L) (locallyBoundedTrace hΩ_open L)
    (locallyBoundedDrift hΩ_open L) (fun _ hx ↦ neg_nonneg.mpr (L.c_nonpos hx))
    (locallyBoundedNegC L hc_lb)
    (fun x hx ↦ by have h := hsub x hx; rw [NondivEllipticOp.apply_def] at h; linarith)
    hnonneg hmax

/-- **Elliptic strong maximum principle when `c = 0`.** Without a zeroth-order term, neither a
lower bound on `L.c` nor nonnegativity of the interior maximum is required. -/
theorem elliptic_strong_max_principle_of_c_eq_zero {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (L : NondivEllipticOp Ω) (hc0 : ∀ x ∈ Ω, L.c x = 0)
    {u : EuclideanSpace ℝ ι → ℝ} {p : EuclideanSpace ℝ ι}
    (hcd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (hsub : ∀ x ∈ Ω, 0 ≤ L.apply u x)
    (hp : p ∈ Ω) (hmax : IsMaxOn u Ω p) :
    Set.EqOn u (Function.const _ (u p)) Ω :=
  TauCeti.PDE.eqOn_const_of_sum_mul_fderiv_fderiv_add_fderiv_nonneg_of_isMaxOn
    (a := L.a) (b := L.b) (u := u)
    hΩ_open hp hΩ_conn hcd (locallyElliptic hΩ_open L) (locallyBoundedTrace hΩ_open L)
    (locallyBoundedDrift hΩ_open L)
    (fun x hx ↦ by
      have h := hsub x hx
      rw [NondivEllipticOp.apply_def, hc0 x hx, zero_mul, add_zero] at h
      exact h)
    hmax

/-- **Elliptic strong comparison principle.** On a preconnected open set `Ω`, if `L v ≤ L u` and
`u ≤ v` on `Ω` with `u p = v p` at some interior point `p ∈ Ω`, and `L.c` is locally bounded
below on `Ω`, then `u = v` throughout `Ω`. -/
theorem elliptic_strong_comparison_principle {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (L : NondivEllipticOp Ω) (hc_lb : ∀ x ∈ Ω, (𝓝 x).IsBoundedUnder (· ≥ ·) L.c)
    {u v : EuclideanSpace ℝ ι → ℝ} {p : EuclideanSpace ℝ ι}
    (hu_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (hv_cd : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
    (hL : ∀ x ∈ Ω, L.apply v x ≤ L.apply u x) (hle : ∀ x ∈ Ω, u x ≤ v x)
    (hp : p ∈ Ω) (heq : u p = v p) :
    Set.EqOn u v Ω :=
  TauCeti.PDE.eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_of_eq
    (a := L.a) (b := L.b) (c := fun x ↦ -L.c x) (u := u) (v := v)
    hΩ_open hp hΩ_conn hu_cd hv_cd (locallyElliptic hΩ_open L) (locallyBoundedTrace hΩ_open L)
    (locallyBoundedDrift hΩ_open L) (locallyBoundedNegC L hc_lb)
    (fun x hx ↦ by
      have h := hL x hx
      rw [NondivEllipticOp.apply_def, NondivEllipticOp.apply_def] at h
      linarith)
    hle heq

end StrongMaximumPrinciple

section Witnesses

/-- **Non-vacuity witness on the unit disk in `ℝ²`.** For `u(x) = ‖x‖²` on
`Ω = Metric.ball 0 1 ⊆ EuclideanSpace ℝ (Fin 2)` and the Laplacian
`L = NondivEllipticOp.laplacian Ω`, `u` satisfies the weak maximum principle and Hopf's outward
normal derivative lemma at `e₀ = EuclideanSpace.single 0 1` (with outward normal derivative
`2 > 0`), while the constant function `1` satisfies the strong maximum principle on `Ω`. -/
theorem witness_unitBall_laplacian :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let L := NondivEllipticOp.laplacian Ω
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    (∀ x ∈ Ω, 0 ≤ L.apply u x) ∧
    (sSup (u '' Ω) ≤ sSup ((fun x ↦ max (u x) 0) '' frontier Ω)) ∧
    (0 < fderiv ℝ u x₀ ((1 : ℝ)⁻¹ • (x₀ - 0))) ∧
    Set.EqOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) (Function.const _ 1) Ω := by
  intro Ω L u x₀
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_ball
  have hΩ_ne : Ω.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hu_cd : ContDiff ℝ 2 u := (contDiff_id.norm_sq ℝ).of_le (by norm_cast)
  have hLu : ∀ x ∈ Ω, 0 ≤ L.apply u x := fun x _ ↦ by
    rw [NondivEllipticOp.apply_def]
    have h := TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_norm_sq
      (A := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (x := x) (v := 0)
    simp only [L, NondivEllipticOp.laplacian_a, NondivEllipticOp.laplacian_b,
      NondivEllipticOp.laplacian_c, zero_mul, add_zero]
    rw [h]
    simp [Matrix.trace]
  have hx₀_sphere : x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [x₀, PiLp.norm_single]
  have hx₀_fr : x₀ ∈ frontier Ω ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    refine ⟨?_, hx₀_sphere⟩
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    exact hx₀_sphere
  refine ⟨hLu, ?_, ?_, ?_⟩
  · exact elliptic_weak_max_principle hΩ_open hΩ_bdd hΩ_ne L
      hu_cd.continuous.continuousOn (fun _ _ ↦ hu_cd.contDiffAt) hLu
  · exact hopf_boundary_ball_fderiv_pos L Subset.rfl zero_lt_one hx₀_fr (γ := 0)
      (fun _ _ ↦ by simp [L]) (fun _ _ ↦ hu_cd.contDiffAt)
      (hu_cd.contDiffAt.differentiableAt (by norm_num)) hLu
      (fun x hx ↦ by
        have hlt : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hx
        have hx₀u : u x₀ = 1 := by simp [u, x₀, PiLp.norm_single]
        rw [hx₀u]
        change ‖x‖ ^ 2 < 1
        nlinarith [norm_nonneg x])
      (Or.inl fun _ _ ↦ rfl)
  · exact elliptic_strong_max_principle hΩ_open (convex_ball 0 1).isPreconnected L
      (fun _ _ ↦ Filter.isBoundedUnder_const)
      (fun _ _ ↦ contDiffAt_const)
      (fun _ _ ↦ by simp [L])
      (Metric.mem_ball_self zero_lt_one)
      (fun _ _ ↦ le_rfl) zero_le_one

/-- **Non-vacuity witness for the variable-coefficient non-diagonal operator.** On the unit disk
`Ω = Metric.ball 0 1 ⊆ EuclideanSpace ℝ (Fin 2)`, `u(x) = ‖x‖²` is a strict subsolution of
`NondivEllipticOp.exampleVarCoeff Ω`, demonstrating simultaneous joint satisfiability of the weak
maximum principle and Hopf's boundary-point lemma for a non-diagonal operator with nonzero drift
and strictly negative zeroth-order coefficient. -/
theorem witness_unitBall_exampleVarCoeff :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let L := NondivEllipticOp.exampleVarCoeff Ω
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    (∀ x ∈ Ω, 0 ≤ L.apply u x) ∧
    (sSup (u '' Ω) ≤ sSup ((fun x ↦ max (u x) 0) '' frontier Ω)) ∧
    (0 < fderiv ℝ u x₀ ((1 : ℝ)⁻¹ • (x₀ - 0))) := by
  intro Ω L u x₀
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_ball
  have hΩ_ne : Ω.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hu_cd : ContDiff ℝ 2 u := (contDiff_id.norm_sq ℝ).of_le (by norm_cast)
  have hLu : ∀ x ∈ Ω, 0 ≤ L.apply u x := fun x hx ↦ by
    rw [NondivEllipticOp.apply_def,
      TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_norm_sq]
    have hxlt : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball] using hx
    have htr : (5 : ℝ) ≤ (L.a x).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
      change (5 : ℝ) ≤ (2 + (1 + ‖x‖ ^ 2)⁻¹) + 3
      have : 0 ≤ (1 + ‖x‖ ^ 2)⁻¹ := by positivity
      linarith
    have hinner : -2 ≤ ⟪x, L.b x⟫ := by
      have h1 := (abs_le.mp (abs_real_inner_le_norm x (L.b x))).1
      have h2 : ‖x‖ * ‖L.b x‖ ≤ 1 * 2 :=
        mul_le_mul hxlt.le (L.drift_bound hx) (norm_nonneg _) zero_le_one
      linarith
    have hc_lb : -1 ≤ L.c x := by
      change -1 ≤ -(1 + (x 0) ^ 2)⁻¹
      rw [neg_le_neg_iff, inv_le_one₀ (by positivity)]
      linarith [sq_nonneg (x 0)]
    have hu_le : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have hcu : -1 ≤ L.c x * ‖x‖ ^ 2 := by
      have h1 : -1 * ‖x‖ ^ 2 ≤ L.c x * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hc_lb (sq_nonneg ‖x‖)
      linarith
    change 0 ≤ 2 * (L.a x).trace + 2 * ⟪x, L.b x⟫ + L.c x * ‖x‖ ^ 2
    linarith
  have hx₀_sphere : x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [x₀, PiLp.norm_single]
  have hx₀_fr : x₀ ∈ frontier Ω ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    refine ⟨?_, hx₀_sphere⟩
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    exact hx₀_sphere
  refine ⟨hLu, ?_, ?_⟩
  · exact elliptic_weak_max_principle hΩ_open hΩ_bdd hΩ_ne L
      hu_cd.continuous.continuousOn (fun _ _ ↦ hu_cd.contDiffAt) hLu
  · exact hopf_boundary_ball_fderiv_pos L Subset.rfl zero_lt_one hx₀_fr (γ := 1)
      (fun x _ ↦ by
        change -1 ≤ -(1 + (x 0) ^ 2)⁻¹
        rw [neg_le_neg_iff, inv_le_one₀ (by positivity)]
        linarith [sq_nonneg (x 0)])
      (fun _ _ ↦ hu_cd.contDiffAt)
      (hu_cd.contDiffAt.differentiableAt (by norm_num)) hLu
      (fun x hx ↦ by
        have hlt : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hx
        have hx₀u : u x₀ = 1 := by simp [u, x₀, PiLp.norm_single]
        rw [hx₀u]
        change ‖x‖ ^ 2 < 1
        nlinarith [norm_nonneg x])
      (Or.inr (by simp [u, x₀, PiLp.norm_single]))

end Witnesses

end PDE.MaxPrinciple
