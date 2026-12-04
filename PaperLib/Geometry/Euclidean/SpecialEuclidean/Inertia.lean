/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.SpecialEuclidean.Exponential
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Spatial Rigid-Body Inertia, Binet Pseudo-Inertia Trace Identities, and Newton–Euler Balance

Under standard Lean axioms, this module formalizes the $6 \times 6$ spatial inertia tensor of a
rigid body in $\mathrm{SE}(3, \mathbb{R})$, Steiner's parallel-axis block expansion, preservation
of symmetry and positive-definiteness under adjoint frame transformations, Binet's $4 \times 4$
pseudo-inertia bilinear trace identity, Maißer's $4 \times 4$ Lie-algebraic Christoffel trilinear
trace identity, and the spatial and body-fixed Newton–Euler momentum balance equations with
passivity skew-symmetry.

## Main definitions

- `PaperLib.EuclideanGeometry.SpatialInertia`: a rigid body's mass $m \in \mathbb{R}$, symmetric
  $3 \times 3$ center-of-mass rotational inertia tensor $\mathbf{\Theta}_{\mathrm{c}}$, and
  body-to-COM frame offset
  $S_{\mathrm{bc}} = (\mathbf{R}_{\mathrm{bc}}, \mathbf{d}_{\mathrm{bc}}) \in
  \mathrm{SE}(3, \mathbb{R})$.
- `PaperLib.EuclideanGeometry.SpatialInertia.comInertiaMatrix`,
  `PaperLib.EuclideanGeometry.SpatialInertia.bodyInertiaMatrix`,
  `PaperLib.EuclideanGeometry.SpatialInertia.spatialInertiaMatrix`,
  `PaperLib.EuclideanGeometry.SpatialInertia.bodyRotInertia`: the $6 \times 6$ inertia matrices in
  the COM, body-fixed, and spatial frames, together with the body-frame rotational inertia tensor.
- `PaperLib.EuclideanGeometry.SpatialInertia.binetPseudoInertia`: Binet's symmetric $4 \times 4$
  pseudo-inertia matrix $\mathbf{J}_4$.
- `PaperLib.EuclideanGeometry.SpatialInertia.kineticEnergy`,
  `PaperLib.EuclideanGeometry.SpatialInertia.bodyMomentum`,
  `PaperLib.EuclideanGeometry.SpatialInertia.spatialMomentum`,
  `PaperLib.EuclideanGeometry.SpatialInertia.spatialCoriolisMatrix`: kinetic energy, body-fixed and
  spatial momentum co-screws, and the spatial Coriolis operator.

## Main results

- `PaperLib.EuclideanGeometry.SpatialInertia.bodyInertiaMatrix_isSymm`,
  `PaperLib.EuclideanGeometry.SpatialInertia.spatialInertiaMatrix_isSymm`,
  `PaperLib.EuclideanGeometry.SpatialInertia.bodyInertiaMatrix_eq_fromBlocks`: symmetry and
  Steiner's parallel-axis block formula.
- `PaperLib.EuclideanGeometry.SpatialInertia.spatialMomentum_adjoint`,
  `PaperLib.EuclideanGeometry.SpatialInertia.dotProduct_spatialInertiaMatrix_adjoint`: coadjoint
  and bilinear-form frame invariance.
- `PaperLib.EuclideanGeometry.SpatialInertia.comInertiaMatrix_posDef`,
  `PaperLib.EuclideanGeometry.SpatialInertia.bodyInertiaMatrix_posDef`,
  `PaperLib.EuclideanGeometry.SpatialInertia.spatialInertiaMatrix_posDef`: preservation of
  `Matrix.PosDef` when $m > 0$ and $\mathbf{\Theta}_{\mathrm{c}}$ is positive-definite.
- `PaperLib.EuclideanGeometry.SpatialInertia.binetPseudoInertia_isSymm`,
  `PaperLib.EuclideanGeometry.SpatialInertia.dotProduct_bodyInertiaMatrix_eq_trace_binet`,
  `PaperLib.EuclideanGeometry.SpatialInertia.christoffel_bodyInertiaMatrix_eq_trace_binet`: Binet's
  bilinear and Maißer–Christoffel trilinear $4 \times 4$ trace identities.
- `PaperLib.EuclideanGeometry.SpatialInertia.deriv_spatialInertiaMatrix`,
  `SpatialInertia.deriv_spatialInertiaMatrix_sub_two_spatialCoriolisMatrix_skew`,
  `PaperLib.EuclideanGeometry.SpatialInertia.deriv_spatialMomentum`,
  `PaperLib.EuclideanGeometry.SpatialInertia.coadjointPullback_deriv_spatialMomentum`: spatial
  inertia derivative, passivity skew-symmetry of
  $\dot{\mathbf{M}}^{\mathrm{s}} - 2\mathbf{C}^{\mathrm{s}}$, and the spatial and body-fixed
  Newton–Euler momentum balance operators.

## References

- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*,
  CRC Press, 1994 (Ch. 4: rigid-body spatial inertia and Newton–Euler dynamics).
- R. Featherstone, *Rigid Body Dynamics Algorithms*, Springer, 2008 (Ch. 2: spatial inertia
  tensors and passivity identities).
- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge
  University Press, 2017 (Ch. 8: Lie-algebraic Newton–Euler formulation).
-/

public section

noncomputable section

open Matrix EuclideanGeometry
open scoped Matrix Matrix.Norms.Operator

namespace PaperLib.EuclideanGeometry

namespace SpecialEuclidean

open _root_.EuclideanGeometry.SpecialEuclidean

/-- Helper embedding a 3-vector as a $1 \times 3$ row matrix indexed by `Unit`. -/
@[expose] def rowUnit {R : Type*} (v : Fin 3 → R) : Matrix Unit (Fin 3) R :=
  Matrix.of fun _ j ↦ v j

/-- Definitional characterization of `rowUnit`. -/
lemma rowUnit_def {R : Type*} (v : Fin 3 → R) :
    rowUnit v = Matrix.of (fun _ j ↦ v j) :=
  rfl

/-- Entrywise evaluation of `rowUnit`. -/
@[simp, grind =]
lemma rowUnit_apply {R : Type*} (v : Fin 3 → R) (u : Unit) (j : Fin 3) :
    rowUnit v u j = v j :=
  rfl

/-- Transpose of `colUnit v` is `rowUnit v`. -/
@[simp, grind =]
lemma transpose_colUnit {R : Type*} (v : Fin 3 → R) :
    (colUnit v)ᵀ = rowUnit v := by
  ext u j
  rfl

/-- Transpose of `rowUnit v` is `colUnit v`. -/
@[simp, grind =]
lemma transpose_rowUnit {R : Type*} (v : Fin 3 → R) :
    (rowUnit v)ᵀ = colUnit v := by
  ext i u
  rfl

/-- Multiplication by `C.AdMatrix` is injective on 6-vectors over any commutative ring. -/
lemma AdMatrix_mulVec_injective {R : Type*} [CommRing R] (C : SpecialEuclidean R) :
    Function.Injective C.AdMatrix.mulVec := by
  intro x y h
  have h' := congrArg C⁻¹.AdMatrix.mulVec h
  simpa only [Matrix.mulVec_mulVec, AdMatrix_inv_mul, one_mulVec] using h'

section DerivAdMatrixInv

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- Spatial-twist form of the derivative of `s ↦ (C s)⁻¹.AdMatrix`:
$\frac{d}{dt}\mathbf{Ad}_{C(t)^{-1}} =
-\mathbf{Ad}_{C(t)^{-1}}\mathbf{ad}_{\mathbf{V}^{\mathrm{s}}_C(t)}$. -/
theorem deriv_AdMatrix_inv_eq_mul_adMatrix_spatialTwist
    {C : ℝ → SpecialEuclidean ℝ} {t : ℝ} (hC : DifferentiableAtSE3 C t) :
    deriv (fun s ↦ (C s)⁻¹.AdMatrix) t =
      -((C t)⁻¹.AdMatrix * Screw.adMatrix ℝ (spatialTwist C t)) := by
  rw [deriv_AdMatrix_inv hC, spatialTwist_eq_adjoint_bodyTwist hC,
    ← AdMatrix_mul_adMatrix_mul_inv]
  simp only [← Matrix.mul_assoc, AdMatrix_inv_mul, Matrix.one_mul]

end DerivAdMatrixInv

end SpecialEuclidean

/-! ### Rigid-Body Spatial Inertia and Steiner Parallel-Axis Transform -/

/-- Inertial parameters of a three-dimensional rigid body: mass $m \in \mathbb{R}$, symmetric
$3 \times 3$ center-of-mass rotational inertia tensor $\mathbf{\Theta}_{\mathrm{c}}$, and rigid
offset $S_{\mathrm{bc}} = (\mathbf{R}_{\mathrm{bc}}, \mathbf{d}_{\mathrm{bc}}) \in
\mathrm{SE}(3, \mathbb{R})$ from the body reference frame to the center-of-mass frame. -/
@[ext]
structure SpatialInertia where
  /-- Total mass $m \in \mathbb{R}$. -/
  mass : ℝ
  /-- Center-of-mass $3 \times 3$ rotational inertia tensor $\mathbf{\Theta}_{\mathrm{c}}$. -/
  comRotInertia : Matrix (Fin 3) (Fin 3) ℝ
  /-- Symmetry $\mathbf{\Theta}_{\mathrm{c}}^T = \mathbf{\Theta}_{\mathrm{c}}$. -/
  comRotInertia_symm : comRotInertia.IsSymm
  /-- Rigid frame transformation $S_{\mathrm{bc}} \in \mathrm{SE}(3, \mathbb{R})$ from the body
  reference frame to the center-of-mass frame. -/
  comOffset : SpecialEuclidean ℝ

namespace SpatialInertia

/-- Center-of-mass $6 \times 6$ spatial inertia matrix
$\mathbf{M}_{\mathrm{c}} = \mathrm{diag}(\mathbf{\Theta}_{\mathrm{c}}, m\mathbf{I}_3)$. -/
@[expose] def comInertiaMatrix (I : SpatialInertia) : Matrix Screw.ScrewIdx Screw.ScrewIdx ℝ :=
  Matrix.fromBlocks I.comRotInertia 0 0 (I.mass • (1 : Matrix (Fin 3) (Fin 3) ℝ))

/-- Body-fixed $6 \times 6$ spatial inertia matrix
$\mathbf{M}^{\mathrm{b}} = \mathbf{Ad}_{S_{\mathrm{bc}}^{-1}}^T \mathbf{M}_{\mathrm{c}}
\mathbf{Ad}_{S_{\mathrm{bc}}^{-1}}$. -/
@[expose] def bodyInertiaMatrix (I : SpatialInertia) : Matrix Screw.ScrewIdx Screw.ScrewIdx ℝ :=
  I.comOffset⁻¹.AdMatrixᵀ * I.comInertiaMatrix * I.comOffset⁻¹.AdMatrix

/-- Spatial $6 \times 6$ inertia matrix at configuration $C \in \mathrm{SE}(3, \mathbb{R})$:
$\mathbf{M}^{\mathrm{s}}(C) = \mathbf{Ad}_{C^{-1}}^T \mathbf{M}^{\mathrm{b}}
\mathbf{Ad}_{C^{-1}}$. -/
@[expose] def spatialInertiaMatrix (I : SpatialInertia) (C : SpecialEuclidean ℝ) :
    Matrix Screw.ScrewIdx Screw.ScrewIdx ℝ :=
  C⁻¹.AdMatrixᵀ * I.bodyInertiaMatrix * C⁻¹.AdMatrix

/-- Rotational $3 \times 3$ inertia tensor at the body reference origin:
$\mathbf{\Theta}_{\mathrm{b}} = \mathbf{R}_{\mathrm{bc}}\mathbf{\Theta}_{\mathrm{c}}
\mathbf{R}_{\mathrm{bc}}^T - m\widetilde{\mathbf{d}}_{\mathrm{bc}}^2$. -/
@[expose] def bodyRotInertia (I : SpatialInertia) : Matrix (Fin 3) (Fin 3) ℝ :=
  I.comOffset.rotMat * I.comRotInertia * I.comOffset.rotMatᵀ -
    I.mass • (TauCeti.crossProductMatrix ℝ I.comOffset.trans) ^ 2

/-- Binet's symmetric $4 \times 4$ pseudo-inertia matrix
$\mathbf{J}_4 = \begin{psmallmatrix}
\frac{1}{2}\mathrm{tr}(\mathbf{\Theta}_{\mathrm{b}})\mathbf{I}_3 - \mathbf{\Theta}_{\mathrm{b}} &
m\mathbf{d}_{\mathrm{bc}} \\
m\mathbf{d}_{\mathrm{bc}}^T & m \end{psmallmatrix}$. -/
@[expose] def binetPseudoInertia (I : SpatialInertia) :
    Matrix SpecialEuclidean.HomIdx SpecialEuclidean.HomIdx ℝ :=
  Matrix.fromBlocks
    ((I.bodyRotInertia.trace / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - I.bodyRotInertia)
    (SpecialEuclidean.colUnit (I.mass • I.comOffset.trans))
    (SpecialEuclidean.rowUnit (I.mass • I.comOffset.trans))
    (Matrix.of fun _ _ ↦ I.mass)

/-- Rigid-body kinetic energy $T = \frac{1}{2}(\mathbf{V}^{\mathrm{b}})^T \mathbf{M}^{\mathrm{b}}
\mathbf{V}^{\mathrm{b}}$. -/
@[expose] def kineticEnergy (I : SpatialInertia) (Vb : Screw ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Vb.toVec ⬝ᵥ (I.bodyInertiaMatrix *ᵥ Vb.toVec))

/-- Body-fixed momentum co-screw $\mathbf{\Pi}^{\mathrm{b}} =
\mathbf{M}^{\mathrm{b}}\mathbf{V}^{\mathrm{b}}$. -/
@[expose] def bodyMomentum (I : SpatialInertia) (Vb : Screw ℝ) : Screw ℝ :=
  Screw.ofVec (I.bodyInertiaMatrix *ᵥ Vb.toVec)

/-- Spatial momentum co-screw $\mathbf{\Pi}^{\mathrm{s}}(C, \mathbf{V}^{\mathrm{s}}) =
\mathbf{M}^{\mathrm{s}}(C)\mathbf{V}^{\mathrm{s}}$. -/
@[expose] def spatialMomentum (I : SpatialInertia) (C : SpecialEuclidean ℝ) (Vs : Screw ℝ) :
    Screw ℝ :=
  Screw.ofVec (I.spatialInertiaMatrix C *ᵥ Vs.toVec)

/-- Spatial Coriolis operator $\mathbf{C}^{\mathrm{s}}(C, \mathbf{V}^{\mathrm{s}}) =
-\mathbf{ad}_{\mathbf{V}^{\mathrm{s}}}^T \mathbf{M}^{\mathrm{s}}(C)$. -/
@[expose] def spatialCoriolisMatrix (I : SpatialInertia) (C : SpecialEuclidean ℝ) (Vs : Screw ℝ) :
    Matrix Screw.ScrewIdx Screw.ScrewIdx ℝ :=
  -(Screw.adMatrix ℝ Vs)ᵀ * I.spatialInertiaMatrix C

/-- Definitional characterization of `comInertiaMatrix`. -/
lemma comInertiaMatrix_def (I : SpatialInertia) :
    I.comInertiaMatrix =
      Matrix.fromBlocks I.comRotInertia 0 0 (I.mass • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :=
  rfl

/-- Definitional characterization of `bodyInertiaMatrix`. -/
lemma bodyInertiaMatrix_def (I : SpatialInertia) :
    I.bodyInertiaMatrix =
      I.comOffset⁻¹.AdMatrixᵀ * I.comInertiaMatrix * I.comOffset⁻¹.AdMatrix :=
  rfl

/-- Definitional characterization of `spatialInertiaMatrix`. -/
lemma spatialInertiaMatrix_def (I : SpatialInertia) (C : SpecialEuclidean ℝ) :
    I.spatialInertiaMatrix C =
      C⁻¹.AdMatrixᵀ * I.bodyInertiaMatrix * C⁻¹.AdMatrix :=
  rfl

/-- Definitional characterization of `bodyRotInertia`. -/
lemma bodyRotInertia_def (I : SpatialInertia) :
    I.bodyRotInertia =
      I.comOffset.rotMat * I.comRotInertia * I.comOffset.rotMatᵀ -
        I.mass • (TauCeti.crossProductMatrix ℝ I.comOffset.trans) ^ 2 :=
  rfl

/-- Definitional characterization of `binetPseudoInertia`. -/
lemma binetPseudoInertia_def (I : SpatialInertia) :
    I.binetPseudoInertia =
      Matrix.fromBlocks
        ((I.bodyRotInertia.trace / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - I.bodyRotInertia)
        (SpecialEuclidean.colUnit (I.mass • I.comOffset.trans))
        (SpecialEuclidean.rowUnit (I.mass • I.comOffset.trans))
        (Matrix.of fun _ _ ↦ I.mass) :=
  rfl

/-- Definitional characterization of `kineticEnergy`. -/
lemma kineticEnergy_def (I : SpatialInertia) (Vb : Screw ℝ) :
    I.kineticEnergy Vb = (1 / 2 : ℝ) * (Vb.toVec ⬝ᵥ (I.bodyInertiaMatrix *ᵥ Vb.toVec)) :=
  rfl

/-- Definitional characterization of `spatialCoriolisMatrix`. -/
lemma spatialCoriolisMatrix_def (I : SpatialInertia) (C : SpecialEuclidean ℝ) (Vs : Screw ℝ) :
    I.spatialCoriolisMatrix C Vs = -(Screw.adMatrix ℝ Vs)ᵀ * I.spatialInertiaMatrix C :=
  rfl

/-- Coordinate vector of `I.bodyMomentum Vb`. -/
@[simp, grind =]
lemma toVec_bodyMomentum (I : SpatialInertia) (Vb : Screw ℝ) :
    (I.bodyMomentum Vb).toVec = I.bodyInertiaMatrix *ᵥ Vb.toVec :=
  Screw.toVec_ofVec _

/-- Coordinate vector of `I.spatialMomentum C Vs`. -/
@[simp, grind =]
lemma toVec_spatialMomentum (I : SpatialInertia) (C : SpecialEuclidean ℝ) (Vs : Screw ℝ) :
    (I.spatialMomentum C Vs).toVec = I.spatialInertiaMatrix C *ᵥ Vs.toVec :=
  Screw.toVec_ofVec _

/-- At the identity configuration, the spatial inertia matrix equals the body inertia matrix. -/
@[simp, grind =]
lemma spatialInertiaMatrix_one (I : SpatialInertia) :
    I.spatialInertiaMatrix 1 = I.bodyInertiaMatrix := by
  simp [spatialInertiaMatrix_def]

/-- Multiplicative adjoint transformation rule for `spatialInertiaMatrix`. -/
lemma spatialInertiaMatrix_mul (I : SpatialInertia) (C₁ C₂ : SpecialEuclidean ℝ) :
    I.spatialInertiaMatrix (C₁ * C₂) =
      C₁⁻¹.AdMatrixᵀ * I.spatialInertiaMatrix C₂ * C₁⁻¹.AdMatrix := by
  simp only [spatialInertiaMatrix_def, _root_.mul_inv_rev, SpecialEuclidean.AdMatrix_mul,
    Matrix.transpose_mul, Matrix.mul_assoc]

/-! ### Symmetry, Steiner Block Expansion, and Positive-Definiteness -/

/-- The center-of-mass $6 \times 6$ inertia matrix is symmetric. -/
lemma comInertiaMatrix_isSymm (I : SpatialInertia) : I.comInertiaMatrix.IsSymm := by
  rw [Matrix.IsSymm, comInertiaMatrix_def, Matrix.fromBlocks_transpose, I.comRotInertia_symm.eq]
  simp

/-- The body-frame $3 \times 3$ rotational inertia tensor is symmetric. -/
lemma bodyRotInertia_isSymm (I : SpatialInertia) : I.bodyRotInertia.IsSymm := by
  rw [Matrix.IsSymm, bodyRotInertia_def, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, I.comRotInertia_symm.eq,
    Matrix.transpose_smul, sq, Matrix.transpose_mul, TauCeti.transpose_crossProductMatrix,
    neg_mul_neg, ← Matrix.mul_assoc]

/-- The body-fixed $6 \times 6$ inertia matrix is symmetric. -/
lemma bodyInertiaMatrix_isSymm (I : SpatialInertia) : I.bodyInertiaMatrix.IsSymm := by
  rw [Matrix.IsSymm, bodyInertiaMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, I.comInertiaMatrix_isSymm.eq, Matrix.mul_assoc]

/-- The spatial $6 \times 6$ inertia matrix is symmetric at every configuration. -/
lemma spatialInertiaMatrix_isSymm (I : SpatialInertia) (C : SpecialEuclidean ℝ) :
    (I.spatialInertiaMatrix C).IsSymm := by
  rw [Matrix.IsSymm, spatialInertiaMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, I.bodyInertiaMatrix_isSymm.eq, Matrix.mul_assoc]

/-- Steiner's parallel-axis block expansion of the $6 \times 6$ body-fixed inertia matrix:
$\mathbf{M}^{\mathrm{b}} = \begin{psmallmatrix} \mathbf{\Theta}_{\mathrm{b}} &
m\widetilde{\mathbf{d}}_{\mathrm{bc}} \\ -m\widetilde{\mathbf{d}}_{\mathrm{bc}} & m\mathbf{I}_3
\end{psmallmatrix}$. -/
theorem bodyInertiaMatrix_eq_fromBlocks (I : SpatialInertia) :
    I.bodyInertiaMatrix =
      Matrix.fromBlocks I.bodyRotInertia
        (I.mass • TauCeti.crossProductMatrix ℝ I.comOffset.trans)
        (-(I.mass • TauCeti.crossProductMatrix ℝ I.comOffset.trans))
        (I.mass • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  rw [bodyInertiaMatrix_def, SpecialEuclidean.AdMatrix_inv, Matrix.fromBlocks_transpose,
    comInertiaMatrix_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  set R := I.comOffset.rotMat
  set d := I.comOffset.trans
  have hRRt : R * Rᵀ = 1 := I.comOffset.rotMat_mul_transpose
  have h21T : (-(Rᵀ * TauCeti.crossProductMatrix ℝ d))ᵀ =
      TauCeti.crossProductMatrix ℝ d * R := by
    rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
      TauCeti.transpose_crossProductMatrix, Matrix.neg_mul, neg_neg]
  congr 1
  · rw [Matrix.transpose_transpose, h21T, bodyRotInertia_def]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg, smul_neg,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    rw [← sub_eq_add_neg]
    congr 2
    calc
      TauCeti.crossProductMatrix ℝ d * R * (Rᵀ * TauCeti.crossProductMatrix ℝ d)
        = TauCeti.crossProductMatrix ℝ d * (R * Rᵀ) * TauCeti.crossProductMatrix ℝ d :=
            by simp only [Matrix.mul_assoc]
      _ = (TauCeti.crossProductMatrix ℝ d) ^ 2 := by rw [hRRt, Matrix.mul_one, sq]
  · rw [Matrix.transpose_transpose, h21T]
    simp only [Matrix.mul_zero, zero_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Matrix.mul_one]
    rw [Matrix.mul_assoc, hRRt, Matrix.mul_one]
  · rw [Matrix.transpose_transpose]
    simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_neg, smul_neg, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hRRt, Matrix.one_mul]
  · rw [Matrix.transpose_transpose]
    simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.mul_one, hRRt]

/-- Coadjoint transformation between body-fixed and spatial momentum co-screws:
$\mathbf{\Pi}^{\mathrm{s}}(C, \mathrm{Ad}_C \mathbf{V}^{\mathrm{b}}) =
\mathrm{Ad}_C^* \mathbf{\Pi}^{\mathrm{b}}(\mathbf{V}^{\mathrm{b}})$. -/
theorem spatialMomentum_adjoint (I : SpatialInertia) (C : SpecialEuclidean ℝ) (Vb : Screw ℝ) :
    I.spatialMomentum C (C.adjoint Vb) = C.coadjoint (I.bodyMomentum Vb) := by
  apply Screw.toVec_injective
  rw [toVec_spatialMomentum, SpecialEuclidean.toVec_adjoint, spatialInertiaMatrix_def,
    SpecialEuclidean.toVec_coadjoint, toVec_bodyMomentum, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, SpecialEuclidean.AdMatrix_inv_mul, Matrix.mul_one]

/-- Frame invariance of the spatial inertia bilinear form:
$(\mathrm{Ad}_C \mathbf{V}^{\mathrm{b}})^T \mathbf{M}^{\mathrm{s}}(C)
(\mathrm{Ad}_C \mathbf{W}^{\mathrm{b}}) = (\mathbf{V}^{\mathrm{b}})^T \mathbf{M}^{\mathrm{b}}
\mathbf{W}^{\mathrm{b}}$. -/
theorem dotProduct_spatialInertiaMatrix_adjoint (I : SpatialInertia) (C : SpecialEuclidean ℝ)
    (Vb Wb : Screw ℝ) :
    (C.adjoint Vb).toVec ⬝ᵥ (I.spatialInertiaMatrix C *ᵥ (C.adjoint Wb).toVec) =
      Vb.toVec ⬝ᵥ (I.bodyInertiaMatrix *ᵥ Wb.toVec) := by
  rw [SpecialEuclidean.toVec_adjoint, SpecialEuclidean.toVec_adjoint,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (I.spatialInertiaMatrix_isSymm C).eq, spatialInertiaMatrix_def]
  simp only [Matrix.mulVec_mulVec]
  have hmat : C⁻¹.AdMatrixᵀ * I.bodyInertiaMatrix * C⁻¹.AdMatrix * C.AdMatrix =
      C⁻¹.AdMatrixᵀ * I.bodyInertiaMatrix := by
    rw [Matrix.mul_assoc, SpecialEuclidean.AdMatrix_inv_mul, Matrix.mul_one]
  rw [hmat, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, ← Matrix.transpose_mul, SpecialEuclidean.AdMatrix_inv_mul,
    Matrix.transpose_one, Matrix.one_mul, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, I.bodyInertiaMatrix_isSymm.eq, dotProduct_comm]

/-- When $m > 0$ and $\mathbf{\Theta}_{\mathrm{c}}$ is positive-definite, the $6 \times 6$
center-of-mass inertia matrix $\mathbf{M}_{\mathrm{c}}$ is symmetric positive-definite. -/
theorem comInertiaMatrix_posDef (I : SpatialInertia) (hm : 0 < I.mass)
    (hΘ : I.comRotInertia.PosDef) : I.comInertiaMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr I.comInertiaMatrix_isSymm) ?_
  intro x hx
  set X := Screw.ofVec x
  have hxEq : x = X.toVec := (Screw.toVec_ofVec x).symm
  have hne : X.ang ≠ 0 ∨ X.lin ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    rw [hxEq]
    ext idx
    cases idx with
    | inl i => simp [h.1]
    | inr i => simp [h.2]
  have hquad : star x ⬝ᵥ (I.comInertiaMatrix *ᵥ x) =
      X.ang ⬝ᵥ (I.comRotInertia *ᵥ X.ang) + I.mass * (X.lin ⬝ᵥ X.lin) := by
    rw [star_trivial, hxEq]
    suffices ∑ i : Fin 3, X.lin i * (I.mass * X.lin i) =
        ∑ i : Fin 3, I.mass * (X.lin i * X.lin i) by
      simpa [comInertiaMatrix_def, Screw.toVec_def, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Finset.mul_sum, Matrix.one_apply] using this
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hquad]
  have hang_nonneg : 0 ≤ X.ang ⬝ᵥ (I.comRotInertia *ᵥ X.ang) := by
    simpa using hΘ.posSemidef.dotProduct_mulVec_nonneg X.ang
  have hlin_sq_nonneg : 0 ≤ X.lin ⬝ᵥ X.lin :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (X.lin i)
  rcases hne with hang | hlin
  · have hang_pos : 0 < X.ang ⬝ᵥ (I.comRotInertia *ᵥ X.ang) := by
      simpa using hΘ.dotProduct_mulVec_pos hang
    exact add_pos_of_pos_of_nonneg hang_pos (mul_nonneg hm.le hlin_sq_nonneg)
  · have hex : ∃ i : Fin 3, X.lin i ≠ 0 := Function.ne_iff.mp hlin
    rcases hex with ⟨i, hi⟩
    have hlin_pos : 0 < X.lin ⬝ᵥ X.lin :=
      Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (X.lin j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    exact add_pos_of_nonneg_of_pos hang_nonneg (mul_pos hm hlin_pos)

/-- When $m > 0$ and $\mathbf{\Theta}_{\mathrm{c}}$ is positive-definite, the $6 \times 6$
body-fixed inertia matrix $\mathbf{M}^{\mathrm{b}}$ is symmetric positive-definite. -/
theorem bodyInertiaMatrix_posDef (I : SpatialInertia) (hm : 0 < I.mass)
    (hΘ : I.comRotInertia.PosDef) : I.bodyInertiaMatrix.PosDef := by
  simpa only [bodyInertiaMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (I.comInertiaMatrix_posDef hm hΘ).conjTranspose_mul_mul_same
      (SpecialEuclidean.AdMatrix_mulVec_injective I.comOffset⁻¹)

/-- When $m > 0$ and $\mathbf{\Theta}_{\mathrm{c}}$ is positive-definite, the $6 \times 6$ spatial
inertia matrix $\mathbf{M}^{\mathrm{s}}(C)$ is symmetric positive-definite for every
$C \in \mathrm{SE}(3, \mathbb{R})$. -/
theorem spatialInertiaMatrix_posDef (I : SpatialInertia) (C : SpecialEuclidean ℝ) (hm : 0 < I.mass)
    (hΘ : I.comRotInertia.PosDef) : (I.spatialInertiaMatrix C).PosDef := by
  simpa only [spatialInertiaMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (I.bodyInertiaMatrix_posDef hm hΘ).conjTranspose_mul_mul_same
      (SpecialEuclidean.AdMatrix_mulVec_injective C⁻¹)

/-! ### Binet Bilinear and Maißer–Christoffel Trilinear $4 \times 4$ Trace Identities -/

/-- Binet's $4 \times 4$ pseudo-inertia matrix $\mathbf{J}_4$ is symmetric. -/
theorem binetPseudoInertia_isSymm (I : SpatialInertia) : I.binetPseudoInertia.IsSymm := by
  rw [Matrix.IsSymm, binetPseudoInertia_def, Matrix.fromBlocks_transpose,
    Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, I.bodyRotInertia_isSymm.eq,
    SpecialEuclidean.transpose_colUnit, SpecialEuclidean.transpose_rowUnit]
  congr 1

/-- Block-trace reduction of $\mathrm{tr}(H_1\,\mathbf{J}_4\,H_2^T)$ for $4 \times 4$ matrices
with zero bottom row. -/
lemma trace_fromBlocks_mul_binetPseudoInertia (I : SpatialInertia)
    (A C : Matrix (Fin 3) (Fin 3) ℝ) (u w : Fin 3 → ℝ) :
    ((Matrix.fromBlocks A (SpecialEuclidean.colUnit u)
        (0 : Matrix Unit (Fin 3) ℝ) (0 : Matrix Unit Unit ℝ)) * I.binetPseudoInertia *
      (Matrix.fromBlocks C (SpecialEuclidean.colUnit w)
        (0 : Matrix Unit (Fin 3) ℝ) (0 : Matrix Unit Unit ℝ))ᵀ).trace =
      (A * ((I.bodyRotInertia.trace / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - I.bodyRotInertia) *
          Cᵀ).trace +
        I.mass * (u ⬝ᵥ (C *ᵥ I.comOffset.trans) + w ⬝ᵥ (A *ᵥ I.comOffset.trans) + u ⬝ᵥ w) := by
  rw [binetPseudoInertia_def, Matrix.fromBlocks_transpose, SpecialEuclidean.transpose_colUnit,
    Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have htr : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      (Matrix.fromBlocks M (0 : Matrix (Fin 3) Unit ℝ)
        (0 : Matrix Unit (Fin 3) ℝ) (0 : Matrix Unit Unit ℝ)).trace = M.trace := by
    intro M
    simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, htr]
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.trace_add, add_assoc]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, Fintype.sum_unique, SpecialEuclidean.colUnit_apply,
    SpecialEuclidean.rowUnit_apply, Matrix.transpose_apply, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

private lemma dotProduct_bodyInertiaMatrix_eq (I : SpatialInertia) (U V : Screw ℝ) :
    U.toVec ⬝ᵥ (I.bodyInertiaMatrix *ᵥ V.toVec) =
      U.ang ⬝ᵥ (I.bodyRotInertia *ᵥ V.ang) +
        I.mass * (U.ang ⬝ᵥ (I.comOffset.trans ⨯₃ V.lin) -
          U.lin ⬝ᵥ (I.comOffset.trans ⨯₃ V.ang) + U.lin ⬝ᵥ V.lin) := by
  rw [I.bodyInertiaMatrix_eq_fromBlocks]
  simp [Screw.toVec_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    TauCeti.crossProductMatrix_apply, cross_apply, Fin.sum_univ_three]
  ring

/-- Binet's $4 \times 4$ bilinear trace identity:
$\mathbf{X}^T \mathbf{M}^{\mathrm{b}} \mathbf{Y} =
\mathrm{tr}\!\left(\widehat{\mathbf{X}}\,\mathbf{J}_4\,\widehat{\mathbf{Y}}^T\right)$. -/
theorem dotProduct_bodyInertiaMatrix_eq_trace_binet (I : SpatialInertia) (X Y : Screw ℝ) :
    X.toVec ⬝ᵥ (I.bodyInertiaMatrix *ᵥ Y.toVec) =
      (Screw.hatMatrix ℝ X * I.binetPseudoInertia * (Screw.hatMatrix ℝ Y)ᵀ).trace := by
  rw [Screw.hatMatrix_apply_def, Screw.hatMatrix_apply_def,
    I.trace_fromBlocks_mul_binetPseudoInertia, I.dotProduct_bodyInertiaMatrix_eq,
    TauCeti.crossProductMatrix_mulVec, TauCeti.crossProductMatrix_mulVec]
  set Θ := I.bodyRotInertia
  have h10 : Θ 1 0 = Θ 0 1 := I.bodyRotInertia_isSymm.apply (0 : Fin 3) 1
  have h20 : Θ 2 0 = Θ 0 2 := I.bodyRotInertia_isSymm.apply (0 : Fin 3) 2
  have h21 : Θ 2 1 = Θ 1 2 := I.bodyRotInertia_isSymm.apply (1 : Fin 3) 2
  simp only [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
    TauCeti.crossProductMatrix_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.mulVec, dotProduct,
    cross_apply, smul_eq_mul, h10, h20, h21]
  norm_num
  ring

/-- Maißer's Lie-algebraic Christoffel $4 \times 4$ trilinear trace identity:
$\frac{1}{2}\bigl(\mathbf{X}^T\mathbf{M}^{\mathrm{b}}[\mathbf{Y}, \mathbf{Z}] +
\mathbf{Y}^T\mathbf{M}^{\mathrm{b}}[\mathbf{X}, \mathbf{Z}] +
\mathbf{Z}^T\mathbf{M}^{\mathrm{b}}[\mathbf{X}, \mathbf{Y}]\bigr) =
\mathrm{tr}\!\left(\widehat{\mathbf{X}}\,\mathbf{J}_4\,
\bigl(\widehat{\mathbf{Y}}\widehat{\mathbf{Z}}\bigr)^T\right)$. -/
theorem christoffel_bodyInertiaMatrix_eq_trace_binet (I : SpatialInertia) (X Y Z : Screw ℝ) :
    (1 / 2 : ℝ) *
      (X.toVec ⬝ᵥ (I.bodyInertiaMatrix *ᵥ ⁅Y, Z⁆.toVec) +
        Y.toVec ⬝ᵥ (I.bodyInertiaMatrix *ᵥ ⁅X, Z⁆.toVec) +
        Z.toVec ⬝ᵥ (I.bodyInertiaMatrix *ᵥ ⁅X, Y⁆.toVec)) =
      (Screw.hatMatrix ℝ X * I.binetPseudoInertia *
        (Screw.hatMatrix ℝ Y * Screw.hatMatrix ℝ Z)ᵀ).trace := by
  have hYZ : Screw.hatMatrix ℝ Y * Screw.hatMatrix ℝ Z =
      Matrix.fromBlocks (TauCeti.crossProductMatrix ℝ Y.ang * TauCeti.crossProductMatrix ℝ Z.ang)
        (SpecialEuclidean.colUnit (Y.ang ⨯₃ Z.lin)) 0 0 := by
    rw [Screw.hatMatrix_apply_def, Screw.hatMatrix_apply_def, Matrix.fromBlocks_multiply]
    simp [SpecialEuclidean.mul_colUnit]
  rw [I.dotProduct_bodyInertiaMatrix_eq X ⁅Y, Z⁆, I.dotProduct_bodyInertiaMatrix_eq Y ⁅X, Z⁆,
    I.dotProduct_bodyInertiaMatrix_eq Z ⁅X, Y⁆, hYZ, Screw.hatMatrix_apply_def X,
    I.trace_fromBlocks_mul_binetPseudoInertia, ← Matrix.mulVec_mulVec,
    TauCeti.crossProductMatrix_mulVec, TauCeti.crossProductMatrix_mulVec,
    TauCeti.crossProductMatrix_mulVec]
  set Θ := I.bodyRotInertia
  have h10 : Θ 1 0 = Θ 0 1 := I.bodyRotInertia_isSymm.apply (0 : Fin 3) 1
  have h20 : Θ 2 0 = Θ 0 2 := I.bodyRotInertia_isSymm.apply (0 : Fin 3) 2
  have h21 : Θ 2 1 = Θ 1 2 := I.bodyRotInertia_isSymm.apply (1 : Fin 3) 2
  simp only [Screw.lie_ang, Screw.lie_lin, Matrix.trace_fin_three, Matrix.mul_apply,
    Fin.sum_univ_three, TauCeti.crossProductMatrix_apply, Matrix.transpose_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.mulVec, dotProduct, cross_apply,
    Pi.add_apply, smul_eq_mul, h10, h20, h21]
  norm_num
  ring

/-! ### Spatial and Body-Fixed Newton–Euler Momentum Balance and Passivity -/

section NewtonEuler

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- Differentiability of `s ↦ I.spatialInertiaMatrix (C s)` along a differentiable rigid
trajectory. -/
lemma hasDerivAt_spatialInertiaMatrix (I : SpatialInertia) {C : ℝ → SpecialEuclidean ℝ} {t : ℝ}
    (hC : SpecialEuclidean.DifferentiableAtSE3 C t) :
    HasDerivAt (fun s ↦ I.spatialInertiaMatrix (C s))
      (-(Screw.adMatrix ℝ (SpecialEuclidean.spatialTwist C t))ᵀ * I.spatialInertiaMatrix (C t) -
        I.spatialInertiaMatrix (C t) * Screw.adMatrix ℝ (SpecialEuclidean.spatialTwist C t)) t := by
  have hInv : HasDerivAt (fun s ↦ (C s)⁻¹.AdMatrix)
      (-((C t)⁻¹.AdMatrix * Screw.adMatrix ℝ (SpecialEuclidean.spatialTwist C t))) t := by
    have hd : HasDerivAt (fun s ↦ (C s)⁻¹.AdMatrix)
        (deriv (fun s ↦ (C s)⁻¹.AdMatrix) t) t :=
      (SpecialEuclidean.differentiableAt_AdMatrix hC.inv).hasDerivAt
    rwa [SpecialEuclidean.deriv_AdMatrix_inv_eq_mul_adMatrix_spatialTwist hC] at hd
  have hInvT := SpecialEuclidean.hasDerivAt_transpose hInv
  have hprod := (hInvT.fun_mul (hasDerivAt_const t I.bodyInertiaMatrix)).fun_mul hInv
  have hfn : (fun s ↦ (C s)⁻¹.AdMatrixᵀ * I.bodyInertiaMatrix * (C s)⁻¹.AdMatrix) =
      fun s ↦ I.spatialInertiaMatrix (C s) := rfl
  rw [hfn] at hprod
  convert hprod using 1
  simp only [spatialInertiaMatrix_def, Matrix.transpose_neg, Matrix.transpose_mul, mul_zero,
    add_zero, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]

/-- Differentiability of `s ↦ I.spatialInertiaMatrix (C s)` at `t`. -/
lemma differentiableAt_spatialInertiaMatrix (I : SpatialInertia)
    {C : ℝ → SpecialEuclidean ℝ} {t : ℝ} (hC : SpecialEuclidean.DifferentiableAtSE3 C t) :
    DifferentiableAt ℝ (fun s ↦ I.spatialInertiaMatrix (C s)) t :=
  (I.hasDerivAt_spatialInertiaMatrix hC).differentiableAt

/-- Time derivative of the spatial inertia matrix:
$\frac{d}{dt}\mathbf{M}^{\mathrm{s}}(C(t)) =
-\mathbf{ad}_{\mathbf{V}^{\mathrm{s}}_C(t)}^T \mathbf{M}^{\mathrm{s}}(C(t)) -
\mathbf{M}^{\mathrm{s}}(C(t))\mathbf{ad}_{\mathbf{V}^{\mathrm{s}}_C(t)}$. -/
theorem deriv_spatialInertiaMatrix (I : SpatialInertia)
    {C : ℝ → SpecialEuclidean ℝ} {t : ℝ} (hC : SpecialEuclidean.DifferentiableAtSE3 C t) :
    deriv (fun s ↦ I.spatialInertiaMatrix (C s)) t =
      -(Screw.adMatrix ℝ (SpecialEuclidean.spatialTwist C t))ᵀ * I.spatialInertiaMatrix (C t) -
        I.spatialInertiaMatrix (C t) * Screw.adMatrix ℝ (SpecialEuclidean.spatialTwist C t) :=
  (I.hasDerivAt_spatialInertiaMatrix hC).deriv

/-- Passivity skew-symmetry of $\dot{\mathbf{M}}^{\mathrm{s}} - 2\mathbf{C}^{\mathrm{s}}$:
$\bigl(\frac{d}{dt}\mathbf{M}^{\mathrm{s}}(C(t)) -
2\mathbf{C}^{\mathrm{s}}(C(t), \mathbf{V}^{\mathrm{s}}_C(t))\bigr)^T =
-\bigl(\frac{d}{dt}\mathbf{M}^{\mathrm{s}}(C(t)) -
2\mathbf{C}^{\mathrm{s}}(C(t), \mathbf{V}^{\mathrm{s}}_C(t))\bigr)$. -/
theorem deriv_spatialInertiaMatrix_sub_two_spatialCoriolisMatrix_skew (I : SpatialInertia)
    {C : ℝ → SpecialEuclidean ℝ} {t : ℝ} (hC : SpecialEuclidean.DifferentiableAtSE3 C t) :
    (deriv (fun s ↦ I.spatialInertiaMatrix (C s)) t -
        (2 : ℝ) • I.spatialCoriolisMatrix (C t) (SpecialEuclidean.spatialTwist C t))ᵀ =
      -(deriv (fun s ↦ I.spatialInertiaMatrix (C s)) t -
        (2 : ℝ) • I.spatialCoriolisMatrix (C t) (SpecialEuclidean.spatialTwist C t)) := by
  set adS := Screw.adMatrix ℝ (SpecialEuclidean.spatialTwist C t)
  set Ms := I.spatialInertiaMatrix (C t)
  have hdiff : deriv (fun s ↦ I.spatialInertiaMatrix (C s)) t -
      (2 : ℝ) • I.spatialCoriolisMatrix (C t) (SpecialEuclidean.spatialTwist C t) =
      adSᵀ * Ms - Ms * adS := by
    rw [I.deriv_spatialInertiaMatrix hC, spatialCoriolisMatrix_def]
    ext i j
    simp [adS, Ms]
    ring
  rw [hdiff, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (I.spatialInertiaMatrix_isSymm (C t)).eq, neg_sub]

/-- Differentiability of the spatial momentum co-screw `s ↦ I.spatialMomentum (C s) (Vs s)`. -/
lemma differentiableAt_spatialMomentum (I : SpatialInertia)
    {C : ℝ → SpecialEuclidean ℝ} {Vs : ℝ → Screw ℝ} {t : ℝ}
    (hC : SpecialEuclidean.DifferentiableAtSE3 C t) (hVs : DifferentiableAt ℝ Vs t) :
    DifferentiableAt ℝ (fun s ↦ I.spatialMomentum (C s) (Vs s)) t := by
  have hmv := SpecialEuclidean.hasDerivAt_mulVec (I.hasDerivAt_spatialInertiaMatrix hC)
    (Screw.hasDerivAt_toVec hVs.hasDerivAt)
  have hcomp := Screw.toVecCLE.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hmv
  have heq : (fun s ↦ Screw.toVecCLE.symm (I.spatialInertiaMatrix (C s) *ᵥ (Vs s).toVec)) =
      fun s ↦ I.spatialMomentum (C s) (Vs s) := by
    ext s i <;> simp [Screw.toVecCLE_symm_apply, SpatialInertia.spatialMomentum]
  rw [← heq]
  exact hcomp.differentiableAt

/-- Spatial Newton–Euler momentum derivative:
$\frac{d}{dt}\mathbf{\Pi}^{\mathrm{s}}(C(t), \mathbf{V}^{\mathrm{s}}(t)) =
\mathbf{M}^{\mathrm{s}}(C(t))\dot{\mathbf{V}}^{\mathrm{s}}(t) -
\mathbf{ad}_{\mathbf{V}^{\mathrm{s}}(t)}^T \mathbf{M}^{\mathrm{s}}(C(t))
\mathbf{V}^{\mathrm{s}}(t)$. -/
theorem deriv_spatialMomentum (I : SpatialInertia)
    {C : ℝ → SpecialEuclidean ℝ} {Vs : ℝ → Screw ℝ} {t : ℝ}
    (hC : SpecialEuclidean.DifferentiableAtSE3 C t) (hVs : DifferentiableAt ℝ Vs t)
    (hVs_eq : Vs t = SpecialEuclidean.spatialTwist C t) :
    (deriv (fun s ↦ I.spatialMomentum (C s) (Vs s)) t).toVec =
      I.spatialInertiaMatrix (C t) *ᵥ (deriv Vs t).toVec -
        (Screw.adMatrix ℝ (Vs t))ᵀ *ᵥ (I.spatialInertiaMatrix (C t) *ᵥ (Vs t).toVec) := by
  have hdiff := I.differentiableAt_spatialMomentum hC hVs
  rw [Screw.deriv_toVec hdiff]
  have heq : (fun s ↦ (I.spatialMomentum (C s) (Vs s)).toVec) =
      fun s ↦ I.spatialInertiaMatrix (C s) *ᵥ (Vs s).toVec := by
    ext s idx
    simp
  rw [heq, SpecialEuclidean.deriv_mulVec (I.differentiableAt_spatialInertiaMatrix hC)
      (Screw.hasDerivAt_toVec hVs.hasDerivAt).differentiableAt,
    I.deriv_spatialInertiaMatrix hC, ← Screw.deriv_toVec hVs, ← hVs_eq,
    Matrix.sub_mulVec, Matrix.neg_mul, Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Screw.adMatrix_mulVec_self, Matrix.mulVec_zero, sub_zero, add_comm, ← sub_eq_add_neg]

/-- Body-fixed Newton–Euler operator obtained by coadjoint pullback of the spatial momentum
derivative:
$\mathbf{Ad}_{C(t)}^T \frac{d}{dt}\mathbf{\Pi}^{\mathrm{s}}(C(t), \mathbf{V}^{\mathrm{s}}(t)) =
\mathbf{M}^{\mathrm{b}}\dot{\mathbf{V}}^{\mathrm{b}}(t) -
\mathbf{ad}_{\mathbf{V}^{\mathrm{b}}(t)}^T \mathbf{M}^{\mathrm{b}}\mathbf{V}^{\mathrm{b}}(t)$. -/
theorem coadjointPullback_deriv_spatialMomentum (I : SpatialInertia)
    {C : ℝ → SpecialEuclidean ℝ} {Vb : ℝ → Screw ℝ} {t : ℝ}
    (hC : SpecialEuclidean.DifferentiableAtSE3 C t) (hVb : DifferentiableAt ℝ Vb t)
    (hVb_eq : Vb t = SpecialEuclidean.bodyTwist C t) :
    ((C t).coadjointPullback
      (deriv (fun s ↦ I.spatialMomentum (C s) ((C s).adjoint (Vb s))) t)).toVec =
      I.bodyInertiaMatrix *ᵥ (deriv Vb t).toVec -
        (Screw.adMatrix ℝ (Vb t))ᵀ *ᵥ (I.bodyInertiaMatrix *ᵥ (Vb t).toVec) := by
  set Vs : ℝ → Screw ℝ := fun s ↦ (C s).adjoint (Vb s)
  have hVs : DifferentiableAt ℝ Vs t := SpecialEuclidean.differentiableAt_adjoint_screw hC hVb
  have hVs_eq : Vs t = SpecialEuclidean.spatialTwist C t := by
    simp [Vs, hVb_eq, SpecialEuclidean.spatialTwist_eq_adjoint_bodyTwist hC]
  have heuler : (C t)⁻¹.AdMatrix *ᵥ (deriv Vs t).toVec = (deriv Vb t).toVec := by
    have h := SpecialEuclidean.adjoint_inv_deriv_adjoint hC hVb
    rw [← hVb_eq, lie_self, add_zero] at h
    simpa [Vs, SpecialEuclidean.toVec_adjoint] using congrArg Screw.toVec h
  have hadT : (C t).AdMatrixᵀ * (Screw.adMatrix ℝ (Vs t))ᵀ * (C t)⁻¹.AdMatrixᵀ =
      (Screw.adMatrix ℝ (Vb t))ᵀ := by
    have hconj := SpecialEuclidean.AdMatrix_inv_mul_adMatrix_mul (C t) (Vs t)
    have hinvVb : (C t)⁻¹.adjoint (Vs t) = Vb t := by
      simp [Vs]
    rw [hinvVb] at hconj
    have hT := congrArg Matrix.transpose hconj
    simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using hT
  rw [SpecialEuclidean.toVec_coadjointPullback, I.deriv_spatialMomentum hC hVs hVs_eq,
    Matrix.mulVec_sub]
  congr 1
  · have hmat : (C t).AdMatrixᵀ * I.spatialInertiaMatrix (C t) =
        I.bodyInertiaMatrix * (C t)⁻¹.AdMatrix := by
      rw [spatialInertiaMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.transpose_mul, SpecialEuclidean.AdMatrix_inv_mul, Matrix.transpose_one,
        Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec, heuler]
  · have hMsVs : I.spatialInertiaMatrix (C t) *ᵥ (Vs t).toVec =
        (C t)⁻¹.AdMatrixᵀ *ᵥ (I.bodyInertiaMatrix *ᵥ (Vb t).toVec) := by
      simp [Vs, spatialInertiaMatrix_def, SpecialEuclidean.toVec_adjoint, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, SpecialEuclidean.AdMatrix_inv_mul]
    rw [hMsVs, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hadT]

end NewtonEuler

/-! ### Witness -/

-- Non-degenerate positive-definite rigid body with nontrivial rotation and translation offsets.
example :
    let I : SpatialInertia :=
      { mass := 2
        comRotInertia := Matrix.diagonal ![1, 2, 3]
        comRotInertia_symm := Matrix.isSymm_diagonal _
        comOffset := SpecialEuclidean.se3Exp ⟨![0, 0, Real.pi / 2], ![1, 2, 3]⟩ }
    0 < I.mass ∧ I.comRotInertia.PosDef ∧
      (I.spatialInertiaMatrix
        (SpecialEuclidean.se3Exp ⟨![0, Real.pi / 3, 0], ![0, 2, -1]⟩)).PosDef := by
  intro I
  have hΘ : I.comRotInertia.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr I.comRotInertia_symm) fun x hx ↦ ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hsum : star x ⬝ᵥ (Matrix.diagonal (![1, 2, 3] : Fin 3 → ℝ) *ᵥ x) =
        x 0 ^ 2 + 2 * x 1 ^ 2 + 3 * x 2 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal]
      ring
    rw [show I.comRotInertia = Matrix.diagonal ![1, 2, 3] from rfl, hsum]
    fin_cases i <;> simp at hi <;>
      nlinarith [sq_pos_iff.mpr hi, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  exact ⟨by norm_num, hΘ, I.spatialInertiaMatrix_posDef _ (by norm_num) hΘ⟩

end SpatialInertia

end PaperLib.EuclideanGeometry
