module

public import PaperLib.Geometry.AffineDifferentialGeometry.HessianRankInvariance
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Infinitesimal Affine Vector Fields and Exponential Graph Flows

Develops the Lie algebra of affine vector fields on $\mathbb{R}^n \times \mathbb{R}$, their
homogeneous $(n + 2) \times (n + 2)$ matrix representation, one-parameter affine exponential flows,
adjoint-exponential invariance of matrix Lie subalgebras, and the integrating-factor criterion for
flow invariance of smooth Monge graphs.

## Main declarations

- `Affine.HomogIdx`, `Affine.VectorField`, `Affine.VectorField.eval`,
  `Affine.VectorField.toHomogMatrix`, `Affine.VectorField.IsTangentToGraphAt`: affine vector fields
  on $\mathbb{R}^n \times \mathbb{R}$, their evaluation and homogeneous matrix embedding, and
  infinitesimal tangency to a scalar graph $u = f(x)$.
- `Affine.VectorField.instLieRing`, `Affine.VectorField.instLieAlgebra`,
  `Affine.VectorField.lie_toHomogMatrix`, `Affine.VectorField.lie_eval`: Lie algebra structure on
  `Affine.VectorField n` matching the negative matrix commutator of homogeneous matrices
  (equivalently $[X, Y](p) = DY(p)(X(p)) - DX(p)(Y(p))$).
- `Affine.VectorField.homogAffineMap`, `Affine.VectorField.homogAffineEquiv`,
  `Affine.VectorField.flowAffineEquiv`, `Affine.VectorField.hasDerivAt_flowAffineEquiv`,
  `Affine.VectorField.conj_exp_mem_of_mem`: one-parameter affine group flow $\exp(t \widehat{X})$ as
  an invertible affine equivalence of $(\mathbb{R}^n \times \mathbb{R})$ and
  $\mathrm{Ad}_{\exp(t X)}$-invariance of Lie subalgebras.
- `Affine.VectorField.flow_preserves_graph_of_tangent`: integrating-factor theorem proving that an
  affine vector field tangent to a $C^1$ graph on an open set preserves the graph under its
  exponential flow.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory NormedSpace Set Topology
open scoped ContDiff Matrix Matrix.Norms.Operator

namespace Affine

/-- Index type `(Fin n ⊕ Unit) ⊕ Unit` for homogeneous `(n + 2) × (n + 2)` affine matrices
representing coordinates `(x, u, 1)`. -/
abbrev HomogIdx (n : ℕ) : Type := (Fin n ⊕ Unit) ⊕ Unit

/-- An infinitesimal affine vector field on `(Fin n → ℝ) × ℝ`, written in block coordinates
`(x, u) ↦ (A x + u • b + t, ⟨c, x⟩ + d * u + u₀)`. -/
@[ext]
structure VectorField (n : ℕ) where
  /-- Base linear endomorphism `A : Matrix (Fin n) (Fin n) ℝ` acting on `x`. -/
  matA : Matrix (Fin n) (Fin n) ℝ
  /-- Base vertical shear vector `b : Fin n → ℝ` multiplying `u`. -/
  vecB : Fin n → ℝ
  /-- Base translation vector `t : Fin n → ℝ`. -/
  vecT : Fin n → ℝ
  /-- Vertical linear functional `c : Fin n → ℝ` pairing with `x`. -/
  vecC : Fin n → ℝ
  /-- Vertical scaling scalar `d : ℝ` multiplying `u`. -/
  scalD : ℝ
  /-- Vertical translation scalar `u₀ : ℝ`. -/
  scalU : ℝ

namespace VectorField

section AlgebraicStructure

variable {n : ℕ}

instance instZero : Zero (VectorField n) where
  zero := ⟨0, 0, 0, 0, 0, 0⟩

instance instAdd : Add (VectorField n) where
  add X Y :=
    ⟨X.matA + Y.matA, X.vecB + Y.vecB, X.vecT + Y.vecT,
     X.vecC + Y.vecC, X.scalD + Y.scalD, X.scalU + Y.scalU⟩

instance instNeg : Neg (VectorField n) where
  neg X := ⟨-X.matA, -X.vecB, -X.vecT, -X.vecC, -X.scalD, -X.scalU⟩

instance instSub : Sub (VectorField n) where
  sub X Y :=
    ⟨X.matA - Y.matA, X.vecB - Y.vecB, X.vecT - Y.vecT,
     X.vecC - Y.vecC, X.scalD - Y.scalD, X.scalU - Y.scalU⟩

instance instSMulReal : SMul ℝ (VectorField n) where
  smul r X := ⟨r • X.matA, r • X.vecB, r • X.vecT, r • X.vecC, r • X.scalD, r • X.scalU⟩

@[simp] theorem zero_matA : (0 : VectorField n).matA = 0 := rfl

@[simp] theorem zero_vecB : (0 : VectorField n).vecB = 0 := rfl

@[simp] theorem zero_vecT : (0 : VectorField n).vecT = 0 := rfl

@[simp] theorem zero_vecC : (0 : VectorField n).vecC = 0 := rfl

@[simp] theorem zero_scalD : (0 : VectorField n).scalD = 0 := rfl

@[simp] theorem zero_scalU : (0 : VectorField n).scalU = 0 := rfl

@[simp] theorem add_matA (X Y : VectorField n) : (X + Y).matA = X.matA + Y.matA := rfl

@[simp] theorem add_vecB (X Y : VectorField n) : (X + Y).vecB = X.vecB + Y.vecB := rfl

@[simp] theorem add_vecT (X Y : VectorField n) : (X + Y).vecT = X.vecT + Y.vecT := rfl

@[simp] theorem add_vecC (X Y : VectorField n) : (X + Y).vecC = X.vecC + Y.vecC := rfl

@[simp] theorem add_scalD (X Y : VectorField n) : (X + Y).scalD = X.scalD + Y.scalD := rfl

@[simp] theorem add_scalU (X Y : VectorField n) : (X + Y).scalU = X.scalU + Y.scalU := rfl

@[simp] theorem neg_matA (X : VectorField n) : (-X).matA = -X.matA := rfl

@[simp] theorem neg_vecB (X : VectorField n) : (-X).vecB = -X.vecB := rfl

@[simp] theorem neg_vecT (X : VectorField n) : (-X).vecT = -X.vecT := rfl

@[simp] theorem neg_vecC (X : VectorField n) : (-X).vecC = -X.vecC := rfl

@[simp] theorem neg_scalD (X : VectorField n) : (-X).scalD = -X.scalD := rfl

@[simp] theorem neg_scalU (X : VectorField n) : (-X).scalU = -X.scalU := rfl

@[simp] theorem sub_matA (X Y : VectorField n) : (X - Y).matA = X.matA - Y.matA := rfl

@[simp] theorem sub_vecB (X Y : VectorField n) : (X - Y).vecB = X.vecB - Y.vecB := rfl

@[simp] theorem sub_vecT (X Y : VectorField n) : (X - Y).vecT = X.vecT - Y.vecT := rfl

@[simp] theorem sub_vecC (X Y : VectorField n) : (X - Y).vecC = X.vecC - Y.vecC := rfl

@[simp] theorem sub_scalD (X Y : VectorField n) : (X - Y).scalD = X.scalD - Y.scalD := rfl

@[simp] theorem sub_scalU (X Y : VectorField n) : (X - Y).scalU = X.scalU - Y.scalU := rfl

@[simp] theorem smul_matA (r : ℝ) (X : VectorField n) : (r • X).matA = r • X.matA := rfl

@[simp] theorem smul_vecB (r : ℝ) (X : VectorField n) : (r • X).vecB = r • X.vecB := rfl

@[simp] theorem smul_vecT (r : ℝ) (X : VectorField n) : (r • X).vecT = r • X.vecT := rfl

@[simp] theorem smul_vecC (r : ℝ) (X : VectorField n) : (r • X).vecC = r • X.vecC := rfl

@[simp] theorem smul_scalD (r : ℝ) (X : VectorField n) : (r • X).scalD = r • X.scalD := rfl

@[simp] theorem smul_scalU (r : ℝ) (X : VectorField n) : (r • X).scalU = r • X.scalU := rfl

instance instAddCommGroup : AddCommGroup (VectorField n) where
  add_assoc X Y Z := by ext <;> simp [add_assoc]
  zero_add X := by ext <;> simp
  add_zero X := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel X := by ext <;> simp
  add_comm X Y := by ext <;> simp [add_comm]
  sub_eq_add_neg X Y := by ext <;> simp [sub_eq_add_neg]

instance instModuleReal : Module ℝ (VectorField n) where
  one_smul X := by ext <;> simp
  mul_smul r s X := by ext <;> simp <;> ring
  smul_zero r := by ext <;> simp
  smul_add r X Y := by ext <;> simp <;> ring
  add_smul r s X := by ext <;> simp <;> ring
  zero_smul X := by ext <;> simp

/-- Linear part of `X : VectorField n` on `(Fin n → ℝ) × ℝ`. -/
def linearPart (X : VectorField n) (p : (Fin n → ℝ) × ℝ) : (Fin n → ℝ) × ℝ :=
  (X.matA.mulVec p.1 + p.2 • X.vecB, dotProduct X.vecC p.1 + X.scalD * p.2)

/-- Definitional unfolding of `Affine.VectorField.linearPart`. -/
theorem linearPart_def (X : VectorField n) (p : (Fin n → ℝ) × ℝ) :
    X.linearPart p =
      (X.matA.mulVec p.1 + p.2 • X.vecB, dotProduct X.vecC p.1 + X.scalD * p.2) := rfl

@[simp, grind =]
theorem linearPart_apply (X : VectorField n) (x : Fin n → ℝ) (u : ℝ) :
    X.linearPart (x, u) = (X.matA.mulVec x + u • X.vecB, dotProduct X.vecC x + X.scalD * u) := rfl

/-- Pointwise evaluation of an affine vector field `X` at `p = (x, u) : (Fin n → ℝ) × ℝ`. -/
def eval (X : VectorField n) (p : (Fin n → ℝ) × ℝ) : (Fin n → ℝ) × ℝ :=
  X.linearPart p + (X.vecT, X.scalU)

/-- Definitional unfolding of `Affine.VectorField.eval`. -/
theorem eval_def (X : VectorField n) (p : (Fin n → ℝ) × ℝ) :
    X.eval p = X.linearPart p + (X.vecT, X.scalU) := rfl

@[simp, grind =]
theorem eval_apply (X : VectorField n) (x : Fin n → ℝ) (u : ℝ) :
    X.eval (x, u) =
      (X.matA.mulVec x + u • X.vecB + X.vecT,
       dotProduct X.vecC x + X.scalD * u + X.scalU) := rfl

@[simp]
theorem eval_zero_pt (X : VectorField n) : X.eval 0 = (X.vecT, X.scalU) := by
  change X.eval (0, 0) = _
  simp

@[simp]
theorem eval_zero (p : (Fin n → ℝ) × ℝ) : (0 : VectorField n).eval p = 0 := by
  rcases p with ⟨x, u⟩
  simp

@[simp]
theorem eval_add (X Y : VectorField n) (p : (Fin n → ℝ) × ℝ) :
    (X + Y).eval p = X.eval p + Y.eval p := by
  rcases p with ⟨x, u⟩
  ext i
  · simp [Matrix.add_mulVec, Pi.add_apply]
    ring
  · simp [add_dotProduct]
    ring

@[simp]
theorem eval_smul (r : ℝ) (X : VectorField n) (p : (Fin n → ℝ) × ℝ) :
    (r • X).eval p = r • X.eval p := by
  rcases p with ⟨x, u⟩
  ext i
  · simp [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    ring
  · simp [smul_dotProduct, smul_eq_mul]
    ring

/-- Infinitesimal tangency of `X : VectorField n` to the Monge graph `u = f(x)` at `x : Fin n → ℝ`:
the vertical component of `X(x, f x)` equals `Df(x)` applied to its horizontal component. -/
def IsTangentToGraphAt (X : VectorField n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Prop :=
  (X.eval (x, f x)).2 = fderiv ℝ f x (X.eval (x, f x)).1

/-- Definitional unfolding of `Affine.VectorField.IsTangentToGraphAt`. -/
theorem isTangentToGraphAt_def (X : VectorField n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    X.IsTangentToGraphAt f x = ((X.eval (x, f x)).2 = fderiv ℝ f x (X.eval (x, f x)).1) := rfl

@[simp, grind =]
theorem isTangentToGraphAt_iff (X : VectorField n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    X.IsTangentToGraphAt f x ↔ (X.eval (x, f x)).2 = fderiv ℝ f x (X.eval (x, f x)).1 :=
  Iff.rfl

/-- Homogeneous `(n + 2) × (n + 2)` matrix of `X : VectorField n`, indexed by
`HomogIdx n = (Fin n ⊕ Unit) ⊕ Unit` corresponding to `(x, u, 1)`. -/
def toHomogMatrix (X : VectorField n) : Matrix (HomogIdx n) (HomogIdx n) ℝ :=
  Matrix.of fun row col ↦
    match row, col with
    | Sum.inl (Sum.inl i), Sum.inl (Sum.inl j) => X.matA i j
    | Sum.inl (Sum.inl i), Sum.inl (Sum.inr Unit.unit) => X.vecB i
    | Sum.inl (Sum.inl i), Sum.inr Unit.unit => X.vecT i
    | Sum.inl (Sum.inr Unit.unit), Sum.inl (Sum.inl j) => X.vecC j
    | Sum.inl (Sum.inr Unit.unit), Sum.inl (Sum.inr Unit.unit) => X.scalD
    | Sum.inl (Sum.inr Unit.unit), Sum.inr Unit.unit => X.scalU
    | Sum.inr Unit.unit, _ => 0

/-- Definitional unfolding of `Affine.VectorField.toHomogMatrix`. -/
theorem toHomogMatrix_def (X : VectorField n) :
    X.toHomogMatrix = Matrix.of fun row col ↦
      match row, col with
      | Sum.inl (Sum.inl i), Sum.inl (Sum.inl j) => X.matA i j
      | Sum.inl (Sum.inl i), Sum.inl (Sum.inr Unit.unit) => X.vecB i
      | Sum.inl (Sum.inl i), Sum.inr Unit.unit => X.vecT i
      | Sum.inl (Sum.inr Unit.unit), Sum.inl (Sum.inl j) => X.vecC j
      | Sum.inl (Sum.inr Unit.unit), Sum.inl (Sum.inr Unit.unit) => X.scalD
      | Sum.inl (Sum.inr Unit.unit), Sum.inr Unit.unit => X.scalU
      | Sum.inr Unit.unit, _ => 0 := rfl

@[simp]
theorem toHomogMatrix_inl_inl_inl_inl (X : VectorField n) (i j : Fin n) :
    X.toHomogMatrix (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) = X.matA i j := rfl

@[simp]
theorem toHomogMatrix_inl_inl_inl_inr (X : VectorField n) (i : Fin n) (u : Unit) :
    X.toHomogMatrix (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr u)) = X.vecB i := rfl

@[simp]
theorem toHomogMatrix_inl_inl_inr (X : VectorField n) (i : Fin n) (u : Unit) :
    X.toHomogMatrix (Sum.inl (Sum.inl i)) (Sum.inr u) = X.vecT i := rfl

@[simp]
theorem toHomogMatrix_inl_inr_inl_inl (X : VectorField n) (u : Unit) (j : Fin n) :
    X.toHomogMatrix (Sum.inl (Sum.inr u)) (Sum.inl (Sum.inl j)) = X.vecC j := rfl

@[simp]
theorem toHomogMatrix_inl_inr_inl_inr (X : VectorField n) (u₁ u₂ : Unit) :
    X.toHomogMatrix (Sum.inl (Sum.inr u₁)) (Sum.inl (Sum.inr u₂)) = X.scalD := rfl

@[simp]
theorem toHomogMatrix_inl_inr_inr (X : VectorField n) (u₁ u₂ : Unit) :
    X.toHomogMatrix (Sum.inl (Sum.inr u₁)) (Sum.inr u₂) = X.scalU := rfl

@[simp]
theorem toHomogMatrix_inr (X : VectorField n) (u : Unit) (c : HomogIdx n) :
    X.toHomogMatrix (Sum.inr u) c = 0 := rfl

@[simp]
theorem toHomogMatrix_zero : (0 : VectorField n).toHomogMatrix = 0 := by
  ext r c
  rcases r with (i | ⟨⟩) | ⟨⟩ <;> rcases c with (j | ⟨⟩) | ⟨⟩ <;> simp

@[simp]
theorem toHomogMatrix_add (X Y : VectorField n) :
    (X + Y).toHomogMatrix = X.toHomogMatrix + Y.toHomogMatrix := by
  ext r c
  rcases r with (i | ⟨⟩) | ⟨⟩ <;> rcases c with (j | ⟨⟩) | ⟨⟩ <;> simp

@[simp]
theorem toHomogMatrix_neg (X : VectorField n) :
    (-X).toHomogMatrix = -X.toHomogMatrix := by
  ext r c
  rcases r with (i | ⟨⟩) | ⟨⟩ <;> rcases c with (j | ⟨⟩) | ⟨⟩ <;> simp

@[simp]
theorem toHomogMatrix_smul (a : ℝ) (X : VectorField n) :
    (a • X).toHomogMatrix = a • X.toHomogMatrix := by
  ext r c
  rcases r with (i | ⟨⟩) | ⟨⟩ <;> rcases c with (j | ⟨⟩) | ⟨⟩ <;> simp

/-- Bundled `ℝ`-linear embedding `toHomogLinearMap` into homogeneous matrices. -/
def toHomogLinearMap (n : ℕ) :
    VectorField n →ₗ[ℝ] Matrix (HomogIdx n) (HomogIdx n) ℝ where
  toFun := toHomogMatrix
  map_add' := toHomogMatrix_add
  map_smul' := toHomogMatrix_smul

@[simp]
theorem toHomogLinearMap_apply (X : VectorField n) :
    toHomogLinearMap n X = X.toHomogMatrix := rfl

/-- `toHomogMatrix` is injective. -/
theorem toHomogMatrix_injective : Function.Injective (@toHomogMatrix n) := by
  intro X Y hXY
  ext i j
  · exact congrFun (congrFun hXY (Sum.inl (Sum.inl i))) (Sum.inl (Sum.inl j))
  · exact congrFun (congrFun hXY (Sum.inl (Sum.inl i))) (Sum.inl (Sum.inr Unit.unit))
  · exact congrFun (congrFun hXY (Sum.inl (Sum.inl i))) (Sum.inr Unit.unit)
  · exact congrFun (congrFun hXY (Sum.inl (Sum.inr Unit.unit))) (Sum.inl (Sum.inl i))
  · exact congrFun (congrFun hXY (Sum.inl (Sum.inr Unit.unit))) (Sum.inl (Sum.inr Unit.unit))
  · exact congrFun (congrFun hXY (Sum.inl (Sum.inr Unit.unit))) (Sum.inr Unit.unit)

instance instFiniteDimensional : FiniteDimensional ℝ (VectorField n) :=
  FiniteDimensional.of_injective (toHomogLinearMap n) toHomogMatrix_injective

/-- Homogeneous vector `(x, u, 1)` associated with `p = (x, u) : (Fin n → ℝ) × ℝ`. -/
def toHomogVec (p : (Fin n → ℝ) × ℝ) : HomogIdx n → ℝ
  | Sum.inl (Sum.inl i) => p.1 i
  | Sum.inl (Sum.inr Unit.unit) => p.2
  | Sum.inr Unit.unit => 1

@[simp]
theorem toHomogVec_inl_inl (p : (Fin n → ℝ) × ℝ) (i : Fin n) :
    toHomogVec p (Sum.inl (Sum.inl i)) = p.1 i := rfl

@[simp]
theorem toHomogVec_inl_inr (p : (Fin n → ℝ) × ℝ) (u : Unit) :
    toHomogVec p (Sum.inl (Sum.inr u)) = p.2 := rfl

@[simp]
theorem toHomogVec_inr (p : (Fin n → ℝ) × ℝ) (u : Unit) :
    toHomogVec p (Sum.inr u) = 1 := rfl

/-- Homogeneous displacement vector `(v, r, 0)` associated with `v : (Fin n → ℝ) × ℝ`. -/
def toHomogDisp (v : (Fin n → ℝ) × ℝ) : HomogIdx n → ℝ
  | Sum.inl (Sum.inl i) => v.1 i
  | Sum.inl (Sum.inr Unit.unit) => v.2
  | Sum.inr Unit.unit => 0

/-- Ambient point `(x, u)` extracted from a homogeneous vector by dropping the last slot. -/
def ofHomogVec (v : HomogIdx n → ℝ) : (Fin n → ℝ) × ℝ :=
  (fun i ↦ v (Sum.inl (Sum.inl i)), v (Sum.inl (Sum.inr Unit.unit)))

@[simp]
theorem ofHomogVec_fst (v : HomogIdx n → ℝ) (i : Fin n) :
    (ofHomogVec v).1 i = v (Sum.inl (Sum.inl i)) := rfl

@[simp]
theorem ofHomogVec_snd (v : HomogIdx n → ℝ) :
    (ofHomogVec v).2 = v (Sum.inl (Sum.inr Unit.unit)) := rfl

@[simp]
theorem ofHomogVec_toHomogVec (p : (Fin n → ℝ) × ℝ) : ofHomogVec (toHomogVec p) = p := by
  rcases p with ⟨x, u⟩
  rfl

@[simp]
theorem ofHomogVec_mulVec_toHomogMatrix (X : VectorField n) (p : (Fin n → ℝ) × ℝ) :
    ofHomogVec (X.toHomogMatrix.mulVec (toHomogVec p)) = X.eval p := by
  rcases p with ⟨x, u⟩
  ext i
  · simp [Matrix.mulVec, dotProduct, add_assoc, mul_comm]
  · simp [Matrix.mulVec, dotProduct, add_assoc]

@[simp]
theorem mulVec_toHomogMatrix_inr (X : VectorField n) (v : HomogIdx n → ℝ) :
    X.toHomogMatrix.mulVec v (Sum.inr Unit.unit) = 0 := by
  simp [Matrix.mulVec, dotProduct]

@[simp]
theorem mulVec_toHomogMatrix_zero_eq_zero_of_eval_zero {X : VectorField n}
    (hT : X.vecT = 0) (hU : X.scalU = 0) :
    X.toHomogMatrix.mulVec (toHomogVec 0) = 0 := by
  ext idx
  rcases idx with (k | ⟨⟩) | ⟨⟩ <;> simp [Matrix.mulVec, dotProduct, hT, hU]

/-- The Lie bracket `[X, Y]` of two affine vector fields `X, Y : VectorField n`, defined by
`[X, Y](p) = DY(p)(X(p)) - DX(p)(Y(p))`, equivalently `-(X.toHomogMatrix * Y.toHomogMatrix -
Y.toHomogMatrix * X.toHomogMatrix)`. -/
instance instBracket : Bracket (VectorField n) (VectorField n) where
  bracket X Y :=
    { matA := Y.matA * X.matA - X.matA * Y.matA +
        Matrix.of (fun i j ↦ Y.vecB i * X.vecC j - X.vecB i * Y.vecC j)
      vecB := Y.matA.mulVec X.vecB + X.scalD • Y.vecB -
        (X.matA.mulVec Y.vecB + Y.scalD • X.vecB)
      vecT := Y.matA.mulVec X.vecT + X.scalU • Y.vecB -
        (X.matA.mulVec Y.vecT + Y.scalU • X.vecB)
      vecC := X.matA.vecMul Y.vecC + Y.scalD • X.vecC -
        (Y.matA.vecMul X.vecC + X.scalD • Y.vecC)
      scalD := dotProduct Y.vecC X.vecB - dotProduct X.vecC Y.vecB
      scalU := dotProduct Y.vecC X.vecT + Y.scalD * X.scalU -
        (dotProduct X.vecC Y.vecT + X.scalD * Y.scalU) }

/-- Under `toHomogMatrix`, the vector-field Lie bracket `⁅X, Y⁆` equals the negative matrix
commutator `Y.toHomogMatrix * X.toHomogMatrix - X.toHomogMatrix * Y.toHomogMatrix`. -/
theorem lie_toHomogMatrix (X Y : VectorField n) :
    ⁅X, Y⁆.toHomogMatrix =
      Y.toHomogMatrix * X.toHomogMatrix - X.toHomogMatrix * Y.toHomogMatrix := by
  ext r c
  rcases r with (i | ⟨⟩) | ⟨⟩ <;> rcases c with (j | ⟨⟩) | ⟨⟩
  · simp only [toHomogMatrix, Bracket.bracket, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
    ring
  · simp only [toHomogMatrix, Bracket.bracket, Matrix.of_apply, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Fintype.sum_unique]
    ring
  · simp only [toHomogMatrix, Bracket.bracket, Matrix.of_apply, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Fintype.sum_unique]
    ring
  · simp only [toHomogMatrix, Bracket.bracket, Matrix.of_apply, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Fintype.sum_unique]
    ring
  · simp only [toHomogMatrix, Bracket.bracket, Matrix.of_apply, dotProduct, Matrix.sub_apply,
      Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
    ring
  · simp only [toHomogMatrix, Bracket.bracket, Matrix.of_apply, dotProduct, Matrix.sub_apply,
      Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
    ring
  · simp [toHomogMatrix, Matrix.mul_apply]
  · simp [toHomogMatrix, Matrix.mul_apply]
  · simp [toHomogMatrix, Matrix.mul_apply]

/-- Pointwise evaluation of the Lie bracket `⁅X, Y⁆`: `⁅X, Y⁆(p) = Y_lin(X(p)) - X_lin(Y(p))`. -/
theorem lie_eval (X Y : VectorField n) (p : (Fin n → ℝ) × ℝ) :
    ⁅X, Y⁆.eval p = Y.linearPart (X.eval p) - X.linearPart (Y.eval p) := by
  have hhom : ∀ Z : VectorField n, ∀ v : HomogIdx n → ℝ,
      v (Sum.inr Unit.unit) = 0 →
      ofHomogVec (Z.toHomogMatrix.mulVec v) = Z.linearPart (ofHomogVec v) := by
    intro Z v hv0
    ext i
    · simp [ofHomogVec, toHomogMatrix, linearPart, Matrix.mulVec, dotProduct, hv0, mul_comm]
    · simp [ofHomogVec, toHomogMatrix, linearPart, Matrix.mulVec, dotProduct, hv0]
  rw [← ofHomogVec_mulVec_toHomogMatrix, lie_toHomogMatrix, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hof_sub : ∀ u w : HomogIdx n → ℝ,
      ofHomogVec (u - w) = ofHomogVec u - ofHomogVec w := fun _ _ ↦ rfl
  rw [hof_sub,
    hhom Y _ (mulVec_toHomogMatrix_inr X (toHomogVec p)),
    hhom X _ (mulVec_toHomogMatrix_inr Y (toHomogVec p)),
    ofHomogVec_mulVec_toHomogMatrix, ofHomogVec_mulVec_toHomogMatrix]

instance instLieRing : LieRing (VectorField n) where
  add_lie X Y Z := toHomogMatrix_injective <| by
    simp only [toHomogMatrix_add, lie_toHomogMatrix]
    noncomm_ring
  lie_add X Y Z := toHomogMatrix_injective <| by
    simp only [toHomogMatrix_add, lie_toHomogMatrix]
    noncomm_ring
  lie_self X := toHomogMatrix_injective <| by
    rw [lie_toHomogMatrix, sub_self, toHomogMatrix_zero]
  leibniz_lie X Y Z := toHomogMatrix_injective <| by
    simp only [toHomogMatrix_add, lie_toHomogMatrix]
    noncomm_ring

instance instLieAlgebra : LieAlgebra ℝ (VectorField n) where
  lie_smul r X Y := toHomogMatrix_injective <| by
    simp only [toHomogMatrix_smul, lie_toHomogMatrix, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

end AlgebraicStructure

section ExponentialFlow

attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {n : ℕ}

private lemma pow_toHomogMatrix_inr (X : VectorField n) :
    ∀ k : ℕ, k ≠ 0 → ∀ c : HomogIdx n, (X.toHomogMatrix ^ k) (Sum.inr Unit.unit) c = 0
  | 0, hk, _ => (hk rfl).elim
  | 1, _, c => by simp [pow_one, toHomogMatrix]
  | k + 2, _, c => by
    rw [pow_succ', Matrix.mul_apply]
    simp [toHomogMatrix]

private lemma exp_toHomogMatrix_inr (X : VectorField n) (c : HomogIdx n) :
    NormedSpace.exp X.toHomogMatrix (Sum.inr Unit.unit) c =
      if c = Sum.inr Unit.unit then 1 else 0 := by
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X.toHomogMatrix
  let evHom : Matrix (HomogIdx n) (HomogIdx n) ℝ →+ ℝ :=
    { toFun := fun M ↦ M (Sum.inr Unit.unit) c
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have h_eval : Continuous evHom :=
    (continuous_apply c).comp (continuous_apply (Sum.inr Unit.unit))
  have hsum_entry : HasSum
      (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹ • X.toHomogMatrix ^ k) (Sum.inr Unit.unit) c)
      (NormedSpace.exp X.toHomogMatrix (Sum.inr Unit.unit) c) :=
    hsum.map evHom h_eval
  have h0 : (((Nat.factorial 0 : ℝ)⁻¹ • X.toHomogMatrix ^ 0) (Sum.inr Unit.unit) c) =
      if c = Sum.inr Unit.unit then 1 else 0 := by
    simp [Matrix.one_apply, eq_comm]
  have hsingle : HasSum
      (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹ • X.toHomogMatrix ^ k) (Sum.inr Unit.unit) c)
      (if c = Sum.inr Unit.unit then 1 else 0) := by
    rw [← h0]
    refine hasSum_single 0 fun k hk ↦ ?_
    simp [Matrix.smul_apply, pow_toHomogMatrix_inr X k hk c]
  exact hsum_entry.unique hsingle

/-- The last entry of `exp(X.toHomogMatrix) *ᵥ toHomogVec p` is `1`. -/
theorem mulVec_exp_toHomogMatrix_inr (X : VectorField n) (p : (Fin n → ℝ) × ℝ) :
    (NormedSpace.exp X.toHomogMatrix).mulVec (toHomogVec p) (Sum.inr Unit.unit) = 1 := by
  simp only [Matrix.mulVec, dotProduct, exp_toHomogMatrix_inr, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, toHomogVec]

/-- Ambient affine map associated to any homogeneous matrix `M`. -/
def homogAffineMap (M : Matrix (HomogIdx n) (HomogIdx n) ℝ) :
    ((Fin n → ℝ) × ℝ) →ᵃ[ℝ] ((Fin n → ℝ) × ℝ) where
  toFun p := ofHomogVec (M.mulVec (toHomogVec p))
  linear :=
    { toFun := fun v ↦ ofHomogVec (M.mulVec (toHomogDisp v))
      map_add' := fun v w ↦ by
        have hvec : toHomogDisp (v + w) = toHomogDisp v + toHomogDisp w := by
          ext idx; rcases idx with (i | ⟨⟩) | ⟨⟩ <;> simp [toHomogDisp]
        rw [hvec, Matrix.mulVec_add]
        rfl
      map_smul' := fun r v ↦ by
        have hvec : toHomogDisp (r • v) = r • toHomogDisp v := by
          ext idx; rcases idx with (i | ⟨⟩) | ⟨⟩ <;> simp [toHomogDisp]
        rw [hvec, Matrix.mulVec_smul]
        rfl }
  map_vadd' p v := by
    have hsplit : toHomogVec (v +ᵥ p) = toHomogDisp v + toHomogVec p := by
      ext idx; rcases idx with (i | ⟨⟩) | ⟨⟩ <;> simp [toHomogVec, toHomogDisp, vadd_eq_add]
    change ofHomogVec (M.mulVec (toHomogVec (v +ᵥ p))) =
      ofHomogVec (M.mulVec (toHomogDisp v)) + ofHomogVec (M.mulVec (toHomogVec p))
    rw [hsplit, Matrix.mulVec_add]
    rfl

@[simp]
theorem homogAffineMap_apply (M : Matrix (HomogIdx n) (HomogIdx n) ℝ) (p : (Fin n → ℝ) × ℝ) :
    homogAffineMap M p = ofHomogVec (M.mulVec (toHomogVec p)) := rfl

/-- Composition of `homogAffineMap` for matrices preserving the hyperplane `v_last = 1`. -/
theorem homogAffineMap_comp {M₁ M₂ : Matrix (HomogIdx n) (HomogIdx n) ℝ}
    (h₂ : ∀ p : (Fin n → ℝ) × ℝ, M₂.mulVec (toHomogVec p) (Sum.inr Unit.unit) = 1)
    (p : (Fin n → ℝ) × ℝ) :
    homogAffineMap M₁ (homogAffineMap M₂ p) = homogAffineMap (M₁ * M₂) p := by
  simp only [homogAffineMap_apply]
  have hvec : toHomogVec (ofHomogVec (M₂.mulVec (toHomogVec p))) = M₂.mulVec (toHomogVec p) := by
    ext idx
    rcases idx with (i | ⟨⟩) | ⟨⟩
    · rfl
    · rfl
    · exact (h₂ p).symm
  rw [hvec, Matrix.mulVec_mulVec]

/-- Bundled affine equivalence from mutually inverse homogeneous matrices `M` and `Minv` preserving
the homogeneous hyperplane `v_last = 1`. -/
def homogAffineEquiv (M Minv : Matrix (HomogIdx n) (HomogIdx n) ℝ)
    (hM_one : ∀ p : (Fin n → ℝ) × ℝ, M.mulVec (toHomogVec p) (Sum.inr Unit.unit) = 1)
    (hMinv_one : ∀ p : (Fin n → ℝ) × ℝ, Minv.mulVec (toHomogVec p) (Sum.inr Unit.unit) = 1)
    (hLeft : Minv * M = 1) (hRight : M * Minv = 1) :
    ((Fin n → ℝ) × ℝ) ≃ᵃ[ℝ] ((Fin n → ℝ) × ℝ) :=
  AffineEquiv.ofBijective (φ := homogAffineMap M)
    (Function.bijective_iff_has_inverse.mpr ⟨homogAffineMap Minv,
      fun p ↦ by rw [homogAffineMap_comp hM_one, hLeft]; simp [Matrix.one_mulVec],
      fun p ↦ by rw [homogAffineMap_comp hMinv_one, hRight]; simp [Matrix.one_mulVec]⟩)

@[simp]
theorem homogAffineEquiv_apply (M Minv : Matrix (HomogIdx n) (HomogIdx n) ℝ)
    (hM_one : ∀ p, M.mulVec (toHomogVec p) (Sum.inr Unit.unit) = 1)
    (hMinv_one : ∀ p, Minv.mulVec (toHomogVec p) (Sum.inr Unit.unit) = 1)
    (hLeft : Minv * M = 1) (hRight : M * Minv = 1) (p : (Fin n → ℝ) × ℝ) :
    homogAffineEquiv M Minv hM_one hMinv_one hLeft hRight p =
      ofHomogVec (M.mulVec (toHomogVec p)) := rfl

/-- One-parameter affine automorphism `exp(t X)` of `(Fin n → ℝ) × ℝ` generated by
`X : VectorField n`. -/
def flowAffineEquiv (t : ℝ) (X : VectorField n) : ((Fin n → ℝ) × ℝ) ≃ᵃ[ℝ] ((Fin n → ℝ) × ℝ) :=
  homogAffineEquiv
    (NormedSpace.exp ((t • X).toHomogMatrix))
    (NormedSpace.exp (((-t) • X).toHomogMatrix))
    (mulVec_exp_toHomogMatrix_inr (t • X))
    (mulVec_exp_toHomogMatrix_inr ((-t) • X))
    (by
      have hcomm : Commute (((-t) • X).toHomogMatrix) ((t • X).toHomogMatrix) := by
        rw [toHomogMatrix_smul, toHomogMatrix_smul]
        exact (Commute.refl X.toHomogMatrix).smul_left (-t) |>.smul_right t
      rw [← Matrix.exp_add_of_commute _ _ hcomm, ← toHomogMatrix_add, neg_smul, neg_add_cancel,
        toHomogMatrix_zero, NormedSpace.exp_zero])
    (by
      have hcomm : Commute ((t • X).toHomogMatrix) (((-t) • X).toHomogMatrix) := by
        rw [toHomogMatrix_smul, toHomogMatrix_smul]
        exact (Commute.refl X.toHomogMatrix).smul_left t |>.smul_right (-t)
      rw [← Matrix.exp_add_of_commute _ _ hcomm, ← toHomogMatrix_add, neg_smul, add_neg_cancel,
        toHomogMatrix_zero, NormedSpace.exp_zero])

/-- Evaluation of `Affine.VectorField.flowAffineEquiv` on points. -/
theorem flowAffineEquiv_apply_eq (t : ℝ) (X : VectorField n) (p : (Fin n → ℝ) × ℝ) :
    flowAffineEquiv t X p =
      ofHomogVec ((NormedSpace.exp ((t • X).toHomogMatrix)).mulVec (toHomogVec p)) := rfl

@[simp]
theorem flowAffineEquiv_zero (X : VectorField n) :
    flowAffineEquiv 0 X = AffineEquiv.refl ℝ ((Fin n → ℝ) × ℝ) := by
  ext p <;> simp [flowAffineEquiv_apply_eq, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

/-- Additivity of the one-parameter flow: `flowAffineEquiv (s + t) X p =
flowAffineEquiv s X (flowAffineEquiv t X p)`. -/
theorem flowAffineEquiv_add (s t : ℝ) (X : VectorField n) (p : (Fin n → ℝ) × ℝ) :
    flowAffineEquiv (s + t) X p = flowAffineEquiv s X (flowAffineEquiv t X p) := by
  simp only [flowAffineEquiv_apply_eq]
  have hc := homogAffineMap_comp (M₁ := NormedSpace.exp ((s • X).toHomogMatrix))
    (mulVec_exp_toHomogMatrix_inr (t • X)) p
  simp only [homogAffineMap_apply] at hc
  rw [hc]
  have hcomm : Commute ((s • X).toHomogMatrix) ((t • X).toHomogMatrix) := by
    rw [toHomogMatrix_smul, toHomogMatrix_smul]
    exact (Commute.refl X.toHomogMatrix).smul_left s |>.smul_right t
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← toHomogMatrix_add, ← add_smul]

@[simp]
theorem flowAffineEquiv_symm (t : ℝ) (X : VectorField n) :
    (flowAffineEquiv t X).symm = flowAffineEquiv (-t) X := by
  apply AffineEquiv.coeFn_injective
  funext p
  have h := (flowAffineEquiv t X).apply_symm_apply p
  have h2 := flowAffineEquiv_add (-t) t X ((flowAffineEquiv t X).symm p)
  rw [neg_add_cancel, flowAffineEquiv_zero, AffineEquiv.refl_apply, h] at h2
  exact h2

/-- Time derivative of `t ↦ flowAffineEquiv t X p`:
`d/dt (exp(t X) p) = X(exp(t X) p)`. -/
theorem hasDerivAt_flowAffineEquiv (X : VectorField n) (p : (Fin n → ℝ) × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ flowAffineEquiv s X p) (X.eval (flowAffineEquiv t X p)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • X.toHomogMatrix))
      (X.toHomogMatrix * NormedSpace.exp (t • X.toHomogMatrix)) t :=
    hasDerivAt_exp_smul_const' X.toHomogMatrix t
  let evalCLM : Matrix (HomogIdx n) (HomogIdx n) ℝ →L[ℝ] ((Fin n → ℝ) × ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ ofHomogVec (M.mulVec (toHomogVec p))
        map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec]; rfl
        map_smul' := fun r M ↦ by rw [Matrix.smul_mulVec]; rfl }
  have hcomp : (fun s : ℝ ↦ flowAffineEquiv s X p) =
      evalCLM ∘ fun s : ℝ ↦ NormedSpace.exp (s • X.toHomogMatrix) := by
    ext s <;> simp [flowAffineEquiv_apply_eq, evalCLM]
  rw [hcomp]
  refine (evalCLM.hasFDerivAt.comp_hasDerivAt t hexp).congr_deriv ?_
  change ofHomogVec ((X.toHomogMatrix * NormedSpace.exp (t • X.toHomogMatrix)).mulVec
      (toHomogVec p)) =
    X.eval (ofHomogVec ((NormedSpace.exp ((t • X).toHomogMatrix)).mulVec (toHomogVec p)))
  rw [← toHomogMatrix_smul t X, ← Matrix.mulVec_mulVec]
  have hvec : toHomogVec (ofHomogVec ((NormedSpace.exp ((t • X).toHomogMatrix)).mulVec
      (toHomogVec p))) = (NormedSpace.exp ((t • X).toHomogMatrix)).mulVec (toHomogVec p) := by
    ext idx
    rcases idx with (i | ⟨⟩) | ⟨⟩
    · rfl
    · rfl
    · exact (mulVec_exp_toHomogMatrix_inr (t • X) p).symm
  rw [← ofHomogVec_mulVec_toHomogMatrix, hvec]

private lemma conj_exp_nonneg_mem_of_mem (𝔤 : LieSubalgebra ℝ (VectorField n))
    {A B : VectorField n} (hA : A ∈ 𝔤) (hB : B ∈ 𝔤) {r : ℝ} (hr : 0 ≤ r) :
    NormedSpace.exp (r • A.toHomogMatrix) * B.toHomogMatrix *
      NormedSpace.exp ((-r) • A.toHomogMatrix) ∈
      Submodule.map (toHomogLinearMap n) 𝔤.toSubmodule := by
  let S : Submodule ℝ (Matrix (HomogIdx n) (HomogIdx n) ℝ) :=
    Submodule.map (toHomogLinearMap n) 𝔤.toSubmodule
  have hS_inv : ∀ M ∈ S, A.toHomogMatrix * M - M * A.toHomogMatrix ∈ S := by
    rintro _ ⟨W, hW, rfl⟩
    refine ⟨⁅W, A⁆, 𝔤.lie_mem hW hA, ?_⟩
    simp [lie_toHomogMatrix]
  obtain ⟨C_sub, hCompl⟩ := S.exists_isCompl
  have hCS : IsCompl C_sub S := hCompl.symm
  let π : Matrix (HomogIdx n) (HomogIdx n) ℝ →L[ℝ] C_sub :=
    LinearMap.toContinuousLinearMap (C_sub.projectionOnto S hCS)
  have hπ_S : ∀ M ∈ S, π M = 0 := fun M hM ↦
    Submodule.projectionOnto_apply_right hCS ⟨M, hM⟩
  have hπ_zero_iff : ∀ M, π M = 0 ↔ M ∈ S := fun M ↦ by
    change C_sub.projectionOnto S hCS M = 0 ↔ M ∈ S
    exact Submodule.projectionOnto_apply_eq_zero_iff hCS
  let γ : ℝ → Matrix (HomogIdx n) (HomogIdx n) ℝ :=
    fun s ↦ NormedSpace.exp (s • A.toHomogMatrix) * B.toHomogMatrix *
      NormedSpace.exp (s • (-A.toHomogMatrix))
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (A.toHomogMatrix * γ s - γ s * A.toHomogMatrix) s := by
    intro s
    have hd1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A.toHomogMatrix) * B.toHomogMatrix)
        ((A.toHomogMatrix * NormedSpace.exp (s • A.toHomogMatrix)) * B.toHomogMatrix) s :=
      (hasDerivAt_exp_smul_const' A.toHomogMatrix s).mul_const B.toHomogMatrix
    have hd2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-A.toHomogMatrix)))
        (NormedSpace.exp (s • (-A.toHomogMatrix)) * (-A.toHomogMatrix)) s :=
      hasDerivAt_exp_smul_const (-A.toHomogMatrix) s
    refine (hd1.mul hd2).congr_deriv ?_
    simp only [γ, Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_assoc]
  let L_end : C_sub →L[ℝ] C_sub :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ π (A.toHomogMatrix * v.1 - v.1 * A.toHomogMatrix)
        map_add' := fun v w ↦ by
          have : A.toHomogMatrix * (v.1 + w.1) - (v.1 + w.1) * A.toHomogMatrix =
              (A.toHomogMatrix * v.1 - v.1 * A.toHomogMatrix) +
                (A.toHomogMatrix * w.1 - w.1 * A.toHomogMatrix) := by noncomm_ring
          rw [Submodule.coe_add, this, map_add]
        map_smul' := fun c v ↦ by
          have : A.toHomogMatrix * (c • v.1) - (c • v.1) * A.toHomogMatrix =
              c • (A.toHomogMatrix * v.1 - v.1 * A.toHomogMatrix) := by
            simp [smul_sub]
          rw [SetLike.val_smul, this, map_smul]; rfl }
  let f : ℝ → C_sub := fun s ↦ π (γ s)
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (L_end (f s)) s := by
    intro s
    have hd := π.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
    refine hd.congr_deriv ?_
    have hdiff_S : γ s - (f s).1 ∈ S := by
      rw [← hπ_zero_iff, map_sub]
      have hidem : π (f s).1 = f s := Submodule.projectionOnto_apply_left hCS (f s)
      rw [hidem, sub_self]
    have had_S : A.toHomogMatrix * (γ s - (f s).1) - (γ s - (f s).1) * A.toHomogMatrix ∈ S :=
      hS_inv _ hdiff_S
    have hsplit_ad : A.toHomogMatrix * γ s - γ s * A.toHomogMatrix =
        (A.toHomogMatrix * (γ s - (f s).1) - (γ s - (f s).1) * A.toHomogMatrix) +
          (A.toHomogMatrix * (f s).1 - (f s).1 * A.toHomogMatrix) := by noncomm_ring
    change π (A.toHomogMatrix * γ s - γ s * A.toHomogMatrix) = L_end (f s)
    rw [hsplit_ad, map_add, hπ_S _ had_S, zero_add]
    rfl
  have hf0 : f 0 = 0 := by
    change π (γ 0) = 0
    have hγ0 : γ 0 = B.toHomogMatrix := by simp [γ, NormedSpace.exp_zero]
    rw [hγ0]
    exact hπ_S _ ⟨B, hB, rfl⟩
  have hf_diff : Differentiable ℝ f := fun s ↦ (hf_deriv s).differentiableAt
  have hf_cont : Continuous f := hf_diff.continuous
  have hf_eq0 : ∀ s ∈ Set.Icc 0 r, f s = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      hf_cont.continuousOn
      (fun s _ ↦ (hf_deriv s).hasDerivWithinAt)
      hf0
      (fun s _ ↦ L_end.le_opNorm (f s))
  have hfr : f r = 0 := hf_eq0 r ⟨hr, le_rfl⟩
  have hmem : γ r ∈ S := (hπ_zero_iff (γ r)).mp hfr
  have hneg : r • (-A.toHomogMatrix) = (-r) • A.toHomogMatrix := by
    rw [smul_neg, neg_smul]
  simpa only [γ, hneg] using hmem

/-- **Adjoint-Exponential Invariance of Affine Lie Subalgebras**: if `𝔤` is a Lie subalgebra of
`VectorField n` and `X, Y ∈ 𝔤`, then for every `t : ℝ` there exists `Z ∈ 𝔤` such that
`exp(t X) * Y * exp(-t X) = Z` in homogeneous matrices. -/
theorem conj_exp_mem_of_mem (𝔤 : LieSubalgebra ℝ (VectorField n))
    {X Y : VectorField n} (hX : X ∈ 𝔤) (hY : Y ∈ 𝔤) (t : ℝ) :
    ∃ Z ∈ 𝔤,
      NormedSpace.exp ((t • X).toHomogMatrix) * Y.toHomogMatrix *
        NormedSpace.exp (((-t) • X).toHomogMatrix) = Z.toHomogMatrix := by
  rcases le_total 0 t with ht | ht
  · have hmem := conj_exp_nonneg_mem_of_mem 𝔤 hX hY ht
    rcases hmem with ⟨Z, hZ, hZ_eq⟩
    refine ⟨Z, hZ, ?_⟩
    simpa only [toHomogMatrix_smul, toHomogLinearMap_apply] using hZ_eq.symm
  · have ht' : 0 ≤ -t := neg_nonneg.mpr ht
    have hmem := conj_exp_nonneg_mem_of_mem 𝔤 (𝔤.neg_mem hX) hY ht'
    rcases hmem with ⟨Z, hZ, hZ_eq⟩
    refine ⟨Z, hZ, ?_⟩
    have hnegX : (-X).toHomogMatrix = -X.toHomogMatrix := (toHomogLinearMap n).map_neg X
    rw [hnegX, smul_neg, neg_smul, neg_neg, smul_neg, neg_smul, neg_neg] at hZ_eq
    simpa only [toHomogMatrix_smul, toHomogLinearMap_apply] using hZ_eq.symm

end ExponentialFlow

section IntegratingFactor

variable {n : ℕ}

/-- **Affine Graph Flow Invariance via Integrating Factor**: if `f : (Fin n → ℝ) → ℝ` is `C¹` on an
open set `U` and `X : VectorField n` is tangent to the graph `u = f(x)` at every `x ∈ U`, then for
every `x₀ : Fin n → ℝ` and `t : ℝ` such that the base trajectory
`s ↦ (flowAffineEquiv s X (x₀, f x₀)).1` remains in `U` on `Set.uIcc 0 t`, the point
`flowAffineEquiv t X (x₀, f x₀)` lies on the graph `u = f(x)`. -/
theorem flow_preserves_graph_of_tangent
    {X : VectorField n} {f : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (htan : ∀ x ∈ U, X.IsTangentToGraphAt f x)
    {x₀ : Fin n → ℝ} {t : ℝ}
    (htraj : ∀ s ∈ Set.uIcc 0 t, (flowAffineEquiv s X (x₀, f x₀)).1 ∈ U) :
    (flowAffineEquiv t X (x₀, f x₀)).2 = f (flowAffineEquiv t X (x₀, f x₀)).1 := by
  let γ : ℝ → (Fin n → ℝ) × ℝ := fun s ↦ flowAffineEquiv s X (x₀, f x₀)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (X.eval (γ s)) s :=
    hasDerivAt_flowAffineEquiv X (x₀, f x₀)
  have hγ_diff : Differentiable ℝ γ := fun s ↦ (hγ_deriv s).differentiableAt
  have hγ_cont : Continuous γ := hγ_diff.continuous
  let I : Set ℝ := {s : ℝ | (γ s).1 ∈ U}
  have hI_open : IsOpen I := hU.preimage (continuous_fst.comp hγ_cont)
  let h : ℝ → ℝ := fun s ↦ (γ s).2 - f (γ s).1
  let c : ℝ → ℝ := fun s ↦ X.scalD - fderiv ℝ f (γ s).1 X.vecB
  have hh_deriv : ∀ s ∈ I, HasDerivAt h (c s * h s) s := by
    intro s hs
    have hf_cd : ContDiffAt ℝ 1 f (γ s).1 := hf.contDiffAt (hU.mem_nhds hs)
    have hf_d : HasFDerivAt f (fderiv ℝ f (γ s).1) (γ s).1 :=
      (hf_cd.differentiableAt one_ne_zero).hasFDerivAt
    have hγ1 : HasDerivAt (fun r ↦ (γ r).1) (X.eval (γ s)).1 s :=
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
    have hγ2 : HasDerivAt (fun r ↦ (γ r).2) (X.eval (γ s)).2 s :=
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
    have hfγ : HasDerivAt (fun r ↦ f (γ r).1) (fderiv ℝ f (γ s).1 (X.eval (γ s)).1) s :=
      hf_d.comp_hasDerivAt s hγ1
    refine (hγ2.sub hfγ).congr_deriv ?_
    have htan_s := (isTangentToGraphAt_iff X f (γ s).1).mp (htan (γ s).1 hs)
    let x₁ := (γ s).1
    let u₁ := (γ s).2
    have heval1 : (X.eval (x₁, u₁)).1 = (X.eval (x₁, f x₁)).1 + (u₁ - f x₁) • X.vecB := by
      ext i; simp [eval_apply, sub_smul]; ring
    have heval2 : (X.eval (x₁, u₁)).2 = (X.eval (x₁, f x₁)).2 + X.scalD * (u₁ - f x₁) := by
      simp [eval_apply]; ring
    change (X.eval (x₁, u₁)).2 - fderiv ℝ f x₁ (X.eval (x₁, u₁)).1 =
      (X.scalD - fderiv ℝ f x₁ X.vecB) * (u₁ - f x₁)
    rw [heval1, heval2, map_add, map_smul, smul_eq_mul, htan_s]
    ring
  have hc_contOn : ContinuousOn c I := by
    refine continuousOn_const.sub ?_
    have h1 : ContinuousOn (fderivWithin ℝ f U) U :=
      hf.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl
    have h2 : ContinuousOn (fderiv ℝ f) U :=
      h1.congr fun x hx ↦ (fderivWithin_of_isOpen hU hx).symm
    have hfd_cont : ContinuousOn (fun x ↦ fderiv ℝ f x X.vecB) U :=
      (ContinuousLinearMap.apply ℝ ℝ X.vecB).continuous.comp_continuousOn h2
    exact hfd_cont.comp (continuous_fst.comp hγ_cont).continuousOn fun s hs ↦ hs
  obtain ⟨δ, hδ, hthick⟩ := isCompact_uIcc.exists_thickening_subset_open hI_open htraj
  let a : ℝ := min 0 t - δ / 2
  let b : ℝ := max 0 t + δ / 2
  have hab : a ≤ b := by
    dsimp only [a, b]
    linarith [min_le_max (a := (0 : ℝ)) (b := t)]
  have hIcc_sub : Set.Icc a b ⊆ I := by
    intro s hs
    apply hthick
    rw [Metric.mem_thickening_iff]
    let q : ℝ := max (min 0 t) (min (max 0 t) s)
    refine ⟨q, ?_, ?_⟩
    · rw [Set.uIcc]
      exact ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩
    · rw [Real.dist_eq, abs_lt]
      dsimp only [q, a, b] at hs ⊢
      have hmm : min (0 : ℝ) t ≤ max 0 t := min_le_max
      rcases le_total s (max 0 t) with hs1 | hs1
      · rw [min_eq_right hs1]
        rcases le_total (min 0 t) s with hs2 | hs2
        · rw [max_eq_right hs2]; constructor <;> linarith
        · rw [max_eq_left hs2]; constructor <;> linarith [hs.1]
      · rw [min_eq_left hs1, max_eq_right hmm]; constructor <;> linarith [hs.2]
  let cExt : ℝ → ℝ := fun s ↦ c (Set.projIcc a b hab s)
  have hcExt_cont : Continuous cExt :=
    (continuousOn_iff_continuous_domRestrict.mp (hc_contOn.mono hIcc_sub)).comp continuous_projIcc
  let J : Set ℝ := Set.Ioo a b
  have hJ_open : IsOpen J := isOpen_Ioo
  have hJ_conn : IsPreconnected J := isPreconnected_Ioo
  have hJ_sub_Icc : J ⊆ Set.Icc a b := Set.Ioo_subset_Icc_self
  have h0_mem : (0 : ℝ) ∈ J := by
    dsimp only [J, a, b]
    exact ⟨by linarith [min_le_left (0 : ℝ) t], by linarith [le_max_left (0 : ℝ) t]⟩
  have ht_mem : t ∈ J := by
    dsimp only [J, a, b]
    exact ⟨by linarith [min_le_right (0 : ℝ) t], by linarith [le_max_right (0 : ℝ) t]⟩
  let g : ℝ → ℝ := fun s ↦ Real.exp (-(∫ τ in (0 : ℝ)..s, cExt τ)) * h s
  have hg_deriv : ∀ s ∈ J, HasDerivAt g 0 s := by
    intro s hs
    have hs_Icc : s ∈ Set.Icc a b := hJ_sub_Icc hs
    have hs_I : s ∈ I := hIcc_sub hs_Icc
    have hint : HasDerivAt (fun r ↦ ∫ τ in (0 : ℝ)..r, cExt τ) (c s) s := by
      have hd := (hcExt_cont.integral_hasStrictDerivAt 0 s).hasDerivAt
      simpa only [cExt, Set.projIcc_of_mem hab hs_Icc] using hd
    have hexp : HasDerivAt (fun r ↦ Real.exp (-(∫ τ in (0 : ℝ)..r, cExt τ)))
        (Real.exp (-(∫ τ in (0 : ℝ)..s, cExt τ)) * (-c s)) s :=
      (Real.hasDerivAt_exp _).comp s hint.neg
    exact (hexp.mul (hh_deriv s hs_I)).congr_deriv (by ring)
  have hg_diff : DifferentiableOn ℝ g J :=
    fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt
  have hg_const : g t = g 0 :=
    hJ_open.is_const_of_deriv_eq_zero hJ_conn hg_diff
      (fun s hs ↦ (hg_deriv s hs).deriv) ht_mem h0_mem
  have hg0 : g 0 = 0 := by simp [g, h, γ]
  rw [hg0] at hg_const
  have hexp_ne : Real.exp (-(∫ τ in (0 : ℝ)..t, cExt τ)) ≠ 0 := Real.exp_ne_zero _
  exact sub_eq_zero.mp ((mul_eq_zero.mp hg_const).resolve_left hexp_ne)

end IntegratingFactor

end VectorField

end Affine
