/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Dynamics.RigidBody.FrameMotion

/-!
# Geometrically Exact Timoshenko Beam: Kinematics, Material Tensors, and Energy Functionals

Foundational geometric, kinematic, material, Lagrangian, and Hamiltonian structures for the
three-dimensional geometrically exact Timoshenko (Cosserat) beam in Lagrangian coordinates.

## Main definitions

* `PaperLib.MeasureTheory.TimoshenkoBeam.frobeniusInner`: scaled Frobenius inner product
  $\ll A, B \gg = \frac{1}{2}\mathrm{Tr}(A^\top B)$ on $3 \times 3$ real matrices.
* `PaperLib.MeasureTheory.TimoshenkoBeam.director`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.mobileTensor`: moving orthonormal director frame
  $\mathbf{d}_i = R e_i$ and convected material tensors $R X R^\top$.
* `PaperLib.MeasureTheory.TimoshenkoBeam`: uniform beam material parameters
  $(L, \rho, A, G, E, I_i)$ (with unit shear correction factors and equal polar/torsional
  moment $I_3$) with body rigidity tensors `rigidityG`, `rigidityH`, inertia tensors
  `inertiaA`, `inertiaJ`, inverses `inertiaAInv`, `inertiaJInv`, and mobile-frame counterparts
  `mobileG`, `mobileH`, `mobileJ`.
* `PaperLib.MeasureTheory.TimoshenkoBeam.Configuration`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.TangentVector`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.CotangentVector`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.riemannianMetric`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.cotangentPairing`: pointwise beam configurations
  $\mathbb{R} \to \mathbb{R}^3 \times \mathrm{Mat}_{3\times 3}(\mathbb{R})$ constrained to
  $\mathrm{SO}(3)$ on $[0, L]$ (without built-in continuity or integrability fields), their
  tangent and cotangent fibers, and the formal $L^2$-integral metric and pairing over $[0, L]$.
* `PaperLib.MeasureTheory.TimoshenkoBeam.partialS`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.partialT`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.matrixPartialS`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.matrixPartialT`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.bodyCurvatureMat`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.bodySpinMat`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.spatialCurvatureMat`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.spatialSpinMat`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.bodyCurvature`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.bodySpin`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.mobileCurvature`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.mobileSpin`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.mobileStrain`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.bodyStrain`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.mobileVelocity`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.bodyVelocity`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.configCurvature`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.configMobileStrain`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.configBodyStrain`: spacetime partial derivatives and
  Cosserat kinematics.
* `PaperLib.MeasureTheory.TimoshenkoBeam.strainEnergyDensity`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.kineticEnergyDensity`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.lagrangianDensity`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.beamLagrangian`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.beamAction`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.firstHamiltonian`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.canonicalHamiltonian`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.trivHamiltonian`: energy densities, Lagrangians,
  action, and Hamiltonians.
* `PaperLib.MeasureTheory.TimoshenkoBeam.exampleBeam`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.helicalConfig`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.helicalTangent`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.helicalCotangent`: concrete helical beam examples.

## Main results

* `PaperLib.MeasureTheory.TimoshenkoBeam.frobeniusInner_mul_left`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.frobeniusInner_mul_right`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.frobeniusInner_crossProductMatrix`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.dotProduct_skewAxialVec_eq_frobeniusInner`:
  bilinearity, positive-definiteness, $\mathrm{O}(3)$-invariance, and isometry with $\mathbb{R}^3$.
* `PaperLib.MeasureTheory.TimoshenkoBeam.dotProduct_mobileTensor_mulVec`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.dotProduct_mulVec_mobileTensor_mulVec`:
  convected quadratic-form identities.
* `PaperLib.MeasureTheory.TimoshenkoBeam.inertiaA_mul_inertiaAInv`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.inertiaJ_mul_inertiaJInv`,
  `PaperLib.MeasureTheory.TimoshenkoBeam.cross_inertiaA_mulVec`: rigidity/inertia symmetry,
  inverse relations, and isotropy of `inertiaA`.
* `PaperLib.MeasureTheory.TimoshenkoBeam.bodyStrain_eq_transpose_mulVec_sub_e3`: body-frame
  strain identity $\varepsilon = R^\top \partial_S \boldsymbol{\varphi} - e_3$ for
  $R \in \mathrm{O}(3)$.
* `PaperLib.MeasureTheory.TimoshenkoBeam.lagrangianDensity_eq_mobile`: body-to-mobile equivalence
  of the beam Lagrangian density for $R \in \mathrm{O}(3)$.

## References

* S. S. Antman, *Nonlinear Problems of Elasticity*, 2nd ed., Springer, New York, 2005,
  doi:10.1007/0-387-27649-1.
* M. A. Crisfield and G. Jelenić, "Objectivity of strain measures in the geometrically exact
  three-dimensional beam theory and its finite-element implementation", *Proceedings of the
  Royal Society A* 455 (1999), 1125–1147, doi:10.1098/rspa.1999.0352.
* J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Springer,
  1999, doi:10.1007/978-0-387-21792-5.
* E. Reissner, "On one-dimensional large-displacement finite-strain beam theory", *Studies in
  Applied Mathematics* 52 (1973), 87–95, doi:10.1002/sapm197352287.
* J. C. Simo, "A finite strain beam formulation. The three-dimensional dynamic problem. Part I",
  *Computer Methods in Applied Mechanics and Engineering* 49 (1985), 55–70,
  doi:10.1016/0045-7825(85)90070-2.
-/

public section

namespace PaperLib.MeasureTheory

open Matrix _root_.Dynamics _root_.PaperLib.Dynamics
open scoped Matrix

/-- A uniform three-dimensional Timoshenko beam specified by its reference length $L$, mass
density $\rho$, cross-sectional area $A$, shear modulus $G$, Young's modulus $E$, and principal
second moments of area $I_1, I_2, I_3$ along the director axes. This parameterization specializes
to unit shear correction factors and equal polar and torsional moments $I_3$ (as for a circular
cross-section). -/
@[ext]
structure TimoshenkoBeam where
  /-- Reference length $L > 0$ of the centerline interval $[0, L]$. -/
  length : ℝ
  /-- Mass density $\rho > 0$. -/
  density : ℝ
  /-- Cross-sectional area $A > 0$. -/
  area : ℝ
  /-- Shear modulus $G > 0$. -/
  shearModulus : ℝ
  /-- Young's / bulk modulus $E > 0$. -/
  youngModulus : ℝ
  /-- Principal quadratic moments $(I_1, I_2, I_3)$ of the cross-section. -/
  inertia : Fin 3 → ℝ
  /-- Positivity of beam length. -/
  length_pos : 0 < length
  /-- Positivity of mass density. -/
  density_pos : 0 < density
  /-- Positivity of cross-sectional area. -/
  area_pos : 0 < area
  /-- Positivity of shear modulus. -/
  shearModulus_pos : 0 < shearModulus
  /-- Positivity of Young's modulus. -/
  youngModulus_pos : 0 < youngModulus
  /-- Positivity of principal moments of inertia. -/
  inertia_pos : ∀ i, 0 < inertia i

namespace TimoshenkoBeam

/-! ### 1. Scaled Frobenius inner product on `3 × 3` matrices -/

/-- The scaled Frobenius inner product $\ll A, B \gg = \frac{1}{2}\mathrm{Tr}(A^\top B)$ on
$3 \times 3$ real matrices. -/
@[expose] noncomputable def frobeniusInner (A B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Aᵀ * B).trace

/-- Unfolding formula for the scaled Frobenius inner product. -/
theorem frobeniusInner_def (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner A B = (1 / 2 : ℝ) * (Aᵀ * B).trace := rfl

/-- Alternative form $\ll A, B \gg = \frac{1}{2}\mathrm{Tr}(A B^\top)$. -/
theorem frobeniusInner_eq_mul_transpose (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner A B = (1 / 2 : ℝ) * (A * Bᵀ).trace := by
  rw [frobeniusInner_def, ← Matrix.trace_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.trace_mul_comm]

/-- Symmetry of the scaled Frobenius inner product. -/
theorem frobeniusInner_comm (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner A B = frobeniusInner B A := by
  rw [frobeniusInner_def, frobeniusInner_def, ← Matrix.trace_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose]

@[simp]
theorem frobeniusInner_zero_left (B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner 0 B = 0 := by
  simp [frobeniusInner_def]

@[simp]
theorem frobeniusInner_zero_right (A : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner A 0 = 0 := by
  simp [frobeniusInner_def]

@[simp]
theorem frobeniusInner_add_left (A₁ A₂ B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner (A₁ + A₂) B = frobeniusInner A₁ B + frobeniusInner A₂ B := by
  simp only [frobeniusInner_def, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add, mul_add]

@[simp]
theorem frobeniusInner_add_right (A B₁ B₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner A (B₁ + B₂) = frobeniusInner A B₁ + frobeniusInner A B₂ := by
  simp only [frobeniusInner_def, mul_add, Matrix.trace_add]

@[simp]
theorem frobeniusInner_sub_left (A₁ A₂ B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner (A₁ - A₂) B = frobeniusInner A₁ B - frobeniusInner A₂ B := by
  simp only [frobeniusInner_def, Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub, mul_sub]

@[simp]
theorem frobeniusInner_sub_right (A B₁ B₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner A (B₁ - B₂) = frobeniusInner A B₁ - frobeniusInner A B₂ := by
  simp only [frobeniusInner_def, mul_sub, Matrix.trace_sub]

@[simp]
theorem frobeniusInner_neg_left (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner (-A) B = -frobeniusInner A B := by
  simp only [frobeniusInner_def, Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg, mul_neg]

@[simp]
theorem frobeniusInner_neg_right (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner A (-B) = -frobeniusInner A B := by
  simp only [frobeniusInner_def, mul_neg, Matrix.trace_neg]

@[simp]
theorem frobeniusInner_smul_left (c : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner (c • A) B = c * frobeniusInner A B := by
  simp only [frobeniusInner_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  ring

@[simp]
theorem frobeniusInner_smul_right (c : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner A (c • B) = c * frobeniusInner A B := by
  simp only [frobeniusInner_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Non-negativity of the scaled Frobenius inner product. -/
theorem frobeniusInner_self_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ frobeniusInner A A := by
  rw [frobeniusInner_def, Matrix.trace]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (A k i)

/-- Positive-definiteness of the scaled Frobenius inner product. -/
theorem frobeniusInner_self_eq_zero_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner A A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [frobeniusInner_def, mul_eq_zero] at h
    have htr : (Aᵀ * A).trace = 0 := h.resolve_left (by norm_num)
    rw [Matrix.trace] at htr
    have hsum : ∀ j ∈ (Finset.univ : Finset (Fin 3)), (Aᵀ * A) j j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (A k j)).mp htr
    ext i j
    have hj := hsum j (Finset.mem_univ j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hj
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (A k j)).mp hj i
      (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · rintro rfl
    exact frobeniusInner_zero_left 0

/-- Left invariance of the Frobenius inner product under orthogonal matrices. -/
theorem frobeniusInner_mul_left {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner (R * A) (R * B) = frobeniusInner A B := by
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR
  rw [frobeniusInner_def, frobeniusInner_def, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Rᵀ R B, hRtR, Matrix.one_mul]

/-- Right invariance of the Frobenius inner product under orthogonal matrices. -/
theorem frobeniusInner_mul_right {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner (A * R) (B * R) = frobeniusInner A B := by
  have hRRt : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hR
  rw [frobeniusInner_eq_mul_transpose, frobeniusInner_eq_mul_transpose, Matrix.transpose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc R Rᵀ Bᵀ, hRRt, Matrix.one_mul]

/-- Adjunction of left multiplication under `frobeniusInner`:
$\ll R A, B \gg = \ll A, R^\top B \gg$. -/
theorem frobeniusInner_mul_left_eq_transpose {R : Matrix (Fin 3) (Fin 3) ℝ}
    (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner (R * A) B = frobeniusInner A (Rᵀ * B) := by
  rw [frobeniusInner_def, frobeniusInner_def, Matrix.transpose_mul, Matrix.mul_assoc]

/-- The hat map `TauCeti.crossProductMatrix ℝ` is an isometry from `(ℝ³, ⬝ᵥ)` to
`(so(3), frobeniusInner)`. -/
@[simp]
theorem frobeniusInner_crossProductMatrix (u v : Fin 3 → ℝ) :
    frobeniusInner (TauCeti.crossProductMatrix ℝ u) (TauCeti.crossProductMatrix ℝ v) = u ⬝ᵥ v := by
  simp only [frobeniusInner_def, TauCeti.crossProductMatrix_apply, Matrix.trace_fin_three,
    vec3_dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Matrix.cons_val_fin_one, Matrix.cons_val_succ]
  ring

/-- Isometry of `Dynamics.skewAxialVec` on skew-symmetric matrices. -/
theorem dotProduct_skewAxialVec_eq_frobeniusInner {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Aᵀ = -A) (hB : Bᵀ = -B) :
    skewAxialVec A ⬝ᵥ skewAxialVec B = frobeniusInner A B := by
  rw [← frobeniusInner_crossProductMatrix,
    ← crossProductMatrix_skewAxialVec_of_transpose_eq_neg hA,
    ← crossProductMatrix_skewAxialVec_of_transpose_eq_neg hB]

/-! ### 2. Director frame and convected material tensors -/

/-- The `i`-th moving director vector $\mathbf{d}_i = R e_i$. -/
@[expose] def director (R : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : Fin 3 → ℝ :=
  R *ᵥ Pi.single i 1

/-- Unfolding formula for the `i`-th moving director vector. -/
theorem director_def (R : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    director R i = R *ᵥ Pi.single i 1 := rfl

/-- Entrywise evaluation of the `i`-th moving director vector $\mathbf{d}_i = R e_i$. -/
@[simp]
theorem director_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    director R i j = R j i := by
  simp [director, Matrix.mulVec_single]

/-- Action of a constant body-frame tensor $X$ in the moving frame:
$X_{\mathrm{mob}}(R) = R X R^\top$. -/
@[expose] def mobileTensor (R X : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  R * X * Rᵀ

/-- Unfolding formula for a convected (mobile-frame) tensor. -/
theorem mobileTensor_def (R X : Matrix (Fin 3) (Fin 3) ℝ) :
    mobileTensor R X = R * X * Rᵀ := rfl

/-- Conjugating a symmetric tensor by `R` preserves symmetry. -/
theorem mobileTensor_transpose {R X : Matrix (Fin 3) (Fin 3) ℝ} (hX : Xᵀ = X) :
    (mobileTensor R X)ᵀ = mobileTensor R X := by
  simp [mobileTensor, Matrix.transpose_mul, Matrix.mul_assoc, hX]

/-- A scalar multiple of the identity is invariant under orthogonal frame changes. -/
theorem mobileTensor_smul_one {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (c : ℝ) :
    mobileTensor R (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = c • 1 := by
  have hRRt : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hR
  simp [mobileTensor, hRRt]

/-- Moving-frame action on a vector expressed in body coordinates:
$(R X R^\top) (R u) = R (X u)$ for $R \in \mathrm{O}(3)$. -/
theorem mobileTensor_mulVec_mulVec {R X : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (u : Fin 3 → ℝ) :
    mobileTensor R X *ᵥ (R *ᵥ u) = R *ᵥ (X *ᵥ u) := by
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR
  simp only [mobileTensor, Matrix.mulVec_mulVec, Matrix.mul_assoc, hRtR, Matrix.mul_one]

/-- Quadratic form invariance between mobile and algebraic (body) coordinates:
$\langle u_{\mathrm{mob}}, (R X R^\top) v_{\mathrm{mob}} \rangle =
\langle R^\top u_{\mathrm{mob}}, X (R^\top v_{\mathrm{mob}}) \rangle$. -/
theorem dotProduct_mobileTensor_mulVec (R X : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    u ⬝ᵥ (mobileTensor R X *ᵥ v) = (Rᵀ *ᵥ u) ⬝ᵥ (X *ᵥ (Rᵀ *ᵥ v)) := by
  rw [mobileTensor, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Algebraic-to-mobile quadratic form identity:
$\langle R u, (R X R^\top) (R v) \rangle = \langle u, X v \rangle$ for $R \in \mathrm{O}(3)$. -/
theorem dotProduct_mulVec_mobileTensor_mulVec {R X : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    (R *ᵥ u) ⬝ᵥ (mobileTensor R X *ᵥ (R *ᵥ v)) = u ⬝ᵥ (X *ᵥ v) := by
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR
  rw [mobileTensor_mulVec_mulVec hR, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, hRtR, Matrix.one_mulVec]

/-! ### 3. Uniform Timoshenko beam material and rigidity/inertia tensors -/

section BeamTensors

variable (B : TimoshenkoBeam)

/-- Body-frame translational rigidity matrix $\mathbb{G} = \mathrm{diag}(GA, GA, EA)$ (with unit
shear correction factors). -/
@[expose] def rigidityG : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![B.shearModulus * B.area, B.shearModulus * B.area, B.youngModulus * B.area]

/-- Body-frame rotational rigidity matrix $\mathbb{H} = \mathrm{diag}(EI_1, EI_2, GI_3)$ (using
`B.inertia 2` as the torsional constant). -/
@[expose] def rigidityH : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![B.youngModulus * B.inertia 0, B.youngModulus * B.inertia 1,
    B.shearModulus * B.inertia 2]

/-- Translational inertia matrix
$\mathbb{A} = \mathrm{diag}(\rho A, \rho A, \rho A) = \rho A I_3$. -/
@[expose] def inertiaA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun _ ↦ B.density * B.area

/-- Body-frame rotational inertia matrix
$\mathbb{J} = \mathrm{diag}(\rho I_1, \rho I_2, \rho I_3)$. -/
@[expose] def inertiaJ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i ↦ B.density * B.inertia i

/-- Inverse translational inertia matrix $\mathbb{A}^{-1} = (\rho A)^{-1} I_3$. -/
@[expose] noncomputable def inertiaAInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun _ ↦ (B.density * B.area)⁻¹

/-- Inverse body-frame rotational inertia matrix
$\mathbb{J}^{-1} = \mathrm{diag}((\rho I_i)^{-1})$. -/
@[expose] noncomputable def inertiaJInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i ↦ (B.density * B.inertia i)⁻¹

/-- Mobile-frame translational rigidity tensor $R \mathbb{G} R^\top$. -/
@[expose] def mobileG (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  mobileTensor R B.rigidityG

/-- Mobile-frame rotational rigidity tensor $R \mathbb{H} R^\top$. -/
@[expose] def mobileH (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  mobileTensor R B.rigidityH

/-- Mobile-frame rotational inertia tensor $R \mathbb{J} R^\top$. -/
@[expose] def mobileJ (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  mobileTensor R B.inertiaJ

/-- Symmetry of the translational rigidity matrix $\mathbb{G}$. -/
theorem rigidityG_transpose : B.rigidityGᵀ = B.rigidityG := Matrix.diagonal_transpose _

/-- Symmetry of the rotational rigidity matrix $\mathbb{H}$. -/
theorem rigidityH_transpose : B.rigidityHᵀ = B.rigidityH := Matrix.diagonal_transpose _

/-- Symmetry of the translational inertia matrix $\mathbb{A}$. -/
theorem inertiaA_transpose : B.inertiaAᵀ = B.inertiaA := Matrix.diagonal_transpose _

/-- Symmetry of the rotational inertia matrix $\mathbb{J}$. -/
theorem inertiaJ_transpose : B.inertiaJᵀ = B.inertiaJ := Matrix.diagonal_transpose _

/-- Symmetry of the inverse translational inertia matrix $\mathbb{A}^{-1}$. -/
theorem inertiaAInv_transpose : B.inertiaAInvᵀ = B.inertiaAInv := Matrix.diagonal_transpose _

/-- Symmetry of the inverse rotational inertia matrix $\mathbb{J}^{-1}$. -/
theorem inertiaJInv_transpose : B.inertiaJInvᵀ = B.inertiaJInv := Matrix.diagonal_transpose _

/-- Scalar multiple form $\mathbb{A} = (\rho A) I_3$. -/
theorem inertiaA_eq_smul_one :
    B.inertiaA = (B.density * B.area) • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  (Matrix.smul_one_eq_diagonal _).symm

/-- Scalar multiple form $\mathbb{A}^{-1} = (\rho A)^{-1} I_3$. -/
theorem inertiaAInv_eq_smul_one :
    B.inertiaAInv = (B.density * B.area)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  (Matrix.smul_one_eq_diagonal _).symm

/-- Action of $\mathbb{A}$ on a vector: $\mathbb{A} v = (\rho A) v$. -/
@[simp]
theorem inertiaA_mulVec (v : Fin 3 → ℝ) :
    B.inertiaA *ᵥ v = (B.density * B.area) • v := by
  rw [inertiaA_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Action of $\mathbb{A}^{-1}$ on a momentum vector: $\mathbb{A}^{-1} p = (\rho A)^{-1} p$. -/
@[simp]
theorem inertiaAInv_mulVec (p : Fin 3 → ℝ) :
    B.inertiaAInv *ᵥ p = (B.density * B.area)⁻¹ • p := by
  rw [inertiaAInv_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Right inverse identity $\mathbb{A} \mathbb{A}^{-1} = I_3$. -/
@[simp]
theorem inertiaA_mul_inertiaAInv : B.inertiaA * B.inertiaAInv = 1 := by
  have hne : B.density * B.area ≠ 0 := mul_ne_zero B.density_pos.ne' B.area_pos.ne'
  rw [inertiaA, inertiaAInv, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one
  exact mul_inv_cancel₀ hne

/-- Left inverse identity $\mathbb{A}^{-1} \mathbb{A} = I_3$. -/
@[simp]
theorem inertiaAInv_mul_inertiaA : B.inertiaAInv * B.inertiaA = 1 := by
  have hne : B.density * B.area ≠ 0 := mul_ne_zero B.density_pos.ne' B.area_pos.ne'
  rw [inertiaA, inertiaAInv, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one
  exact inv_mul_cancel₀ hne

/-- Right inverse identity $\mathbb{J} \mathbb{J}^{-1} = I_3$. -/
@[simp]
theorem inertiaJ_mul_inertiaJInv : B.inertiaJ * B.inertiaJInv = 1 := by
  rw [inertiaJ, inertiaJInv, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  exact mul_inv_cancel₀ (mul_ne_zero B.density_pos.ne' (B.inertia_pos i).ne')

/-- Left inverse identity $\mathbb{J}^{-1} \mathbb{J} = I_3$. -/
@[simp]
theorem inertiaJInv_mul_inertiaJ : B.inertiaJInv * B.inertiaJ = 1 := by
  rw [inertiaJ, inertiaJInv, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  exact inv_mul_cancel₀ (mul_ne_zero B.density_pos.ne' (B.inertia_pos i).ne')

/-- Action cancellation $\mathbb{A}^{-1}(\mathbb{A} v) = v$. -/
theorem inertiaAInv_mulVec_inertiaA (v : Fin 3 → ℝ) :
    B.inertiaAInv *ᵥ (B.inertiaA *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, inertiaAInv_mul_inertiaA, Matrix.one_mulVec]

/-- Action cancellation $\mathbb{A}(\mathbb{A}^{-1} p) = p$. -/
theorem inertiaA_mulVec_inertiaAInv (p : Fin 3 → ℝ) :
    B.inertiaA *ᵥ (B.inertiaAInv *ᵥ p) = p := by
  rw [Matrix.mulVec_mulVec, inertiaA_mul_inertiaAInv, Matrix.one_mulVec]

/-- Action cancellation $\mathbb{J}^{-1}(\mathbb{J} \omega) = \omega$. -/
theorem inertiaJInv_mulVec_inertiaJ (ω : Fin 3 → ℝ) :
    B.inertiaJInv *ᵥ (B.inertiaJ *ᵥ ω) = ω := by
  rw [Matrix.mulVec_mulVec, inertiaJInv_mul_inertiaJ, Matrix.one_mulVec]

/-- Action cancellation $\mathbb{J}(\mathbb{J}^{-1} \sigma) = \sigma$. -/
theorem inertiaJ_mulVec_inertiaJInv (σ : Fin 3 → ℝ) :
    B.inertiaJ *ᵥ (B.inertiaJInv *ᵥ σ) = σ := by
  rw [Matrix.mulVec_mulVec, inertiaJ_mul_inertiaJInv, Matrix.one_mulVec]

/-- Because $\mathbb{A} = \rho A I_3$ is isotropic, it commutes with every matrix and satisfies
$\mathbf{v} \times (\mathbb{A}\mathbf{v}) = 0$. -/
theorem cross_inertiaA_mulVec (v : Fin 3 → ℝ) : v ⨯₃ (B.inertiaA *ᵥ v) = 0 := by
  rw [inertiaA_mulVec, map_smul, cross_self, smul_zero]

/-- Because $\mathbb{A}^{-1} = (\rho A)^{-1} I_3$ is isotropic,
$p \times (\mathbb{A}^{-1} p) = 0$. -/
theorem cross_inertiaAInv_mulVec (p : Fin 3 → ℝ) : p ⨯₃ (B.inertiaAInv *ᵥ p) = 0 := by
  rw [inertiaAInv_mulVec, map_smul, cross_self, smul_zero]

end BeamTensors

/-! ### 4. Configuration, velocity, and phase spaces with Riemannian metric -/

/-- A beam configuration $(\boldsymbol{\varphi}, \mathbf{R})$ of reference length $L$,
represented as maps on $\mathbb{R}$ with $\mathbf{R}(S) \in \mathrm{SO}(3)$ for
$S \in [0, L]$. No continuity or integrability conditions are bundled into the structure, and
equality is pointwise on all of $\mathbb{R}$. -/
@[ext]
structure Configuration (L : ℝ) where
  /-- Placement of cross-section centroids $\boldsymbol{\varphi}(S) \in \mathbb{R}^3$. -/
  phi : ℝ → Fin 3 → ℝ
  /-- Cross-section orientation $\mathbf{R}(S) \in \mathrm{SO}(3)$. -/
  rot : ℝ → Matrix (Fin 3) (Fin 3) ℝ
  /-- Orthogonality and orientation preservation along the fiber $[0, L]$. -/
  rot_mem_so3 : ∀ S ∈ Set.Icc (0 : ℝ) L, rot S ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ

instance (L : ℝ) : Inhabited (Configuration L) where
  default :=
    { phi := 0
      rot := fun _ ↦ 1
      rot_mem_so3 := fun _ _ ↦ one_mem (Matrix.specialOrthogonalGroup (Fin 3) ℝ) }

/-- A tangent vector $(\delta\boldsymbol{\varphi}, \delta\mathbf{R})$ above a configuration
$q = (\boldsymbol{\varphi}, \mathbf{R})$, represented as maps on $\mathbb{R}$ with
$\mathbf{R}(S)^\top \delta\mathbf{R}(S) \in \mathfrak{so}(3)$ along $[0, L]$ (without bundled
continuity or integrability hypotheses). -/
@[ext]
structure TangentVector {L : ℝ} (q : Configuration L) where
  /-- Translational velocity / variation $\delta\boldsymbol{\varphi}(S) \in \mathbb{R}^3$. -/
  dPhi : ℝ → Fin 3 → ℝ
  /-- Rotational velocity / variation $\delta\mathbf{R}(S) \in T_{\mathbf{R}(S)}\mathrm{SO}(3)$. -/
  dRot : ℝ → Matrix (Fin 3) (Fin 3) ℝ
  /-- Left-trivialized tangent condition
  $\mathbf{R}(S)^\top \delta\mathbf{R}(S) \in \mathfrak{so}(3)$. -/
  dRot_mem_tangent : ∀ S ∈ Set.Icc (0 : ℝ) L,
    ((q.rot S)ᵀ * dRot S)ᵀ = -((q.rot S)ᵀ * dRot S)

instance {L : ℝ} (q : Configuration L) : Inhabited (TangentVector q) where
  default :=
    { dPhi := 0
      dRot := 0
      dRot_mem_tangent := fun _ _ ↦ by simp }

/-- A cotangent vector $(\mathbf{p}, \Sigma)$ above $q$, represented via the left-invariant
Frobenius pairing as maps on $\mathbb{R}$ with
$\mathbf{R}(S)^\top \Sigma(S) \in \mathfrak{so}(3)$ along $[0, L]$ (without bundled continuity
or integrability hypotheses). -/
@[ext]
structure CotangentVector {L : ℝ} (q : Configuration L) where
  /-- Translational momentum $\mathbf{p}(S) \in \mathbb{R}^3$. -/
  momPhi : ℝ → Fin 3 → ℝ
  /-- Rotational momentum $\Sigma(S) \in T^*_{\mathbf{R}(S)}\mathrm{SO}(3)$. -/
  momRot : ℝ → Matrix (Fin 3) (Fin 3) ℝ
  /-- Left-trivialized cotangent condition
  $\mathbf{R}(S)^\top \Sigma(S) \in \mathfrak{so}(3)$. -/
  momRot_mem_cotangent : ∀ S ∈ Set.Icc (0 : ℝ) L,
    ((q.rot S)ᵀ * momRot S)ᵀ = -((q.rot S)ᵀ * momRot S)

instance {L : ℝ} (q : Configuration L) : Inhabited (CotangentVector q) where
  default :=
    { momPhi := 0
      momRot := 0
      momRot_mem_cotangent := fun _ _ ↦ by simp }

/-- The $L^2$-inner product on $\mathbb{R}^3$-valued fields over $[0, L]$. -/
@[expose] noncomputable def vecL2Inner (L : ℝ) (u v : ℝ → Fin 3 → ℝ) : ℝ :=
  ∫ S in (0 : ℝ)..L, u S ⬝ᵥ v S

/-- The $L^2$-Frobenius inner product on $3 \times 3$ matrix-valued fields over $[0, L]$. -/
@[expose] noncomputable def matL2Inner (L : ℝ) (A B : ℝ → Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∫ S in (0 : ℝ)..L, frobeniusInner (A S) (B S)

/-- The formal $L^2$-integral metric pairing on `TangentVector q` over $[0, L]$, given by the
sum of `vecL2Inner` on translational variations and `matL2Inner` on rotational variations.
Bilinearity and positive-definiteness hold on continuous or square-integrable fields restricted
to $[0, L]$. -/
@[expose] noncomputable def riemannianMetric {L : ℝ} {q : Configuration L}
    (v₁ v₂ : TangentVector q) : ℝ :=
  vecL2Inner L v₁.dPhi v₂.dPhi + matL2Inner L v₁.dRot v₂.dRot

/-- The formal $L^2$-integral pairing between a cotangent vector $\pi = (\mathbf{p}, \Sigma)$
and a tangent vector $\delta q = (\delta\boldsymbol{\varphi}, \delta\mathbf{R})$ over $[0, L]$.
Bilinearity and non-degeneracy hold on continuous or square-integrable fields restricted to
$[0, L]$. -/
@[expose] noncomputable def cotangentPairing {L : ℝ} {q : Configuration L}
    (π : CotangentVector q) (v : TangentVector q) : ℝ :=
  vecL2Inner L π.momPhi v.dPhi + matL2Inner L π.momRot v.dRot

/-- Unfolding formula for the $L^2$-inner product on $\mathbb{R}^3$-valued fields. -/
theorem vecL2Inner_def (L : ℝ) (u v : ℝ → Fin 3 → ℝ) :
    vecL2Inner L u v = ∫ S in (0 : ℝ)..L, u S ⬝ᵥ v S := rfl

/-- Unfolding formula for the $L^2$-Frobenius inner product on matrix-valued fields. -/
theorem matL2Inner_def (L : ℝ) (A B : ℝ → Matrix (Fin 3) (Fin 3) ℝ) :
    matL2Inner L A B = ∫ S in (0 : ℝ)..L, frobeniusInner (A S) (B S) := rfl

/-- Unfolding formula for the $L^2$-Riemannian metric on $T_q C$. -/
theorem riemannianMetric_def {L : ℝ} {q : Configuration L} (v₁ v₂ : TangentVector q) :
    riemannianMetric v₁ v₂ = vecL2Inner L v₁.dPhi v₂.dPhi + matL2Inner L v₁.dRot v₂.dRot := rfl

/-- Unfolding formula for the canonical pairing on $T^*_q C \times T_q C$. -/
theorem cotangentPairing_def {L : ℝ} {q : Configuration L}
    (π : CotangentVector q) (v : TangentVector q) :
    cotangentPairing π v = vecL2Inner L π.momPhi v.dPhi + matL2Inner L π.momRot v.dRot := rfl

/-! ### 5. Spacetime partial derivatives and Cosserat beam kinematics -/

/-- Spatial partial derivative $\partial_S f(S, t)$ of a spacetime field. -/
@[expose] noncomputable def partialS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ → E) (S t : ℝ) : E :=
  deriv (fun s ↦ f s t) S

/-- Temporal partial derivative $\partial_t f(S, t)$ of a spacetime field. -/
@[expose] noncomputable def partialT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ → E) (S t : ℝ) : E :=
  deriv (fun τ ↦ f S τ) t

/-- Entrywise spatial partial derivative $\partial_S R(S, t)$ of a matrix field. -/
@[expose] noncomputable def matrixPartialS (R : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (S t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Dynamics.matrixEntryDeriv (fun s ↦ R s t) S

/-- Entrywise temporal partial derivative $\partial_t R(S, t)$ of a matrix field. -/
@[expose] noncomputable def matrixPartialT (R : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (S t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Dynamics.matrixEntryDeriv (fun τ ↦ R S τ) t

/-- Unfolding formula for the spatial partial derivative $\partial_S f(S, t)$. -/
theorem partialS_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ → E) (S t : ℝ) : partialS f S t = deriv (fun s ↦ f s t) S := rfl

/-- Unfolding formula for the temporal partial derivative $\partial_t f(S, t)$. -/
theorem partialT_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ → E) (S t : ℝ) : partialT f S t = deriv (fun τ ↦ f S τ) t := rfl

/-- Unfolding formula for the entrywise spatial partial derivative $\partial_S R(S, t)$. -/
theorem matrixPartialS_def (R : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (S t : ℝ) :
    matrixPartialS R S t = Dynamics.matrixEntryDeriv (fun s ↦ R s t) S := rfl

/-- Unfolding formula for the entrywise temporal partial derivative $\partial_t R(S, t)$. -/
theorem matrixPartialT_def (R : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (S t : ℝ) :
    matrixPartialT R S t = Dynamics.matrixEntryDeriv (fun τ ↦ R S τ) t := rfl

/-- Body-frame curvature skew matrix $\mathbb{K}(S, t) = R^\top \partial_S R$. -/
@[expose] noncomputable def bodyCurvatureMat (R : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (S t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Dynamics.bodySkewMat (R S t) (matrixPartialS R S t)

/-- Body-frame spin skew matrix $\mathbb{W}(S, t) = R^\top \partial_t R$. -/
@[expose] noncomputable def bodySpinMat (R : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (S t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Dynamics.bodySkewMat (R S t) (matrixPartialT R S t)

/-- Spatial (mobile) curvature skew matrix $(\partial_S R) R^\top$. -/
@[expose] noncomputable def spatialCurvatureMat (R : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (S t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Dynamics.spatialSkewMat (R S t) (matrixPartialS R S t)

/-- Spatial (mobile) spin skew matrix $(\partial_t R) R^\top$. -/
@[expose] noncomputable def spatialSpinMat (R : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (S t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Dynamics.spatialSkewMat (R S t) (matrixPartialT R S t)

/-- Body-frame curvature vector $\kappa(S, t) = j(\mathbb{K}(S, t))$. -/
@[expose] noncomputable def bodyCurvature (R : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (S t : ℝ) :
    Fin 3 → ℝ :=
  Dynamics.bodyAngularVel (R S t) (matrixPartialS R S t)

/-- Body-frame spin vector $\omega(S, t) = j(\mathbb{W}(S, t))$. -/
@[expose] noncomputable def bodySpin (R : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (S t : ℝ) :
    Fin 3 → ℝ :=
  Dynamics.bodyAngularVel (R S t) (matrixPartialT R S t)

/-- Mobile (ambient) curvature vector $\boldsymbol{\kappa}(S, t) = R(S, t)\,\kappa(S, t)$. -/
@[expose] noncomputable def mobileCurvature (R : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (S t : ℝ) :
    Fin 3 → ℝ :=
  Dynamics.spatialAngularVel (R S t) (matrixPartialS R S t)

/-- Mobile (ambient) spin vector $\boldsymbol{\omega}(S, t) = R(S, t)\,\omega(S, t)$. -/
@[expose] noncomputable def mobileSpin (R : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (S t : ℝ) :
    Fin 3 → ℝ :=
  Dynamics.spatialAngularVel (R S t) (matrixPartialT R S t)

/-- Mobile strain vector
$\boldsymbol{\varepsilon}(S, t) = \partial_S \boldsymbol{\varphi}(S, t) - \mathbf{d}_3(S, t)$. -/
@[expose] noncomputable def mobileStrain (φ : ℝ → ℝ → Fin 3 → ℝ)
    (R : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (S t : ℝ) : Fin 3 → ℝ :=
  partialS φ S t - director (R S t) 2

/-- Body-frame strain coordinates
$\varepsilon(S, t) = R(S, t)^\top \boldsymbol{\varepsilon}(S, t)$. -/
@[expose] noncomputable def bodyStrain (φ : ℝ → ℝ → Fin 3 → ℝ)
    (R : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (S t : ℝ) : Fin 3 → ℝ :=
  (R S t)ᵀ *ᵥ mobileStrain φ R S t

/-- Mobile velocity vector $\mathbf{v}(S, t) = \partial_t \boldsymbol{\varphi}(S, t)$. -/
@[expose] noncomputable def mobileVelocity (φ : ℝ → ℝ → Fin 3 → ℝ) (S t : ℝ) : Fin 3 → ℝ :=
  partialT φ S t

/-- Body-frame velocity coordinates $v(S, t) = R(S, t)^\top \mathbf{v}(S, t)$. -/
@[expose] noncomputable def bodyVelocity (φ : ℝ → ℝ → Fin 3 → ℝ)
    (R : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (S t : ℝ) : Fin 3 → ℝ :=
  (R S t)ᵀ *ᵥ mobileVelocity φ S t

/-- Spatial-only curvature vector $\kappa_q(S) = j(R(S)^\top R'(S))$ along a static configuration
$q \in C$. -/
@[expose] noncomputable def configCurvature (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (S : ℝ) :
    Fin 3 → ℝ :=
  Dynamics.bodyAngularVel (R S) (Dynamics.matrixEntryDeriv R S)

/-- Spatial-only mobile strain vector
$\boldsymbol{\varepsilon}_q(S) = \boldsymbol{\varphi}'(S) - \mathbf{d}_3(S)$
along a static configuration $q \in C$. -/
@[expose] noncomputable def configMobileStrain (φ : ℝ → Fin 3 → ℝ)
    (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (S : ℝ) : Fin 3 → ℝ :=
  deriv φ S - director (R S) 2

/-- Spatial-only body strain vector
$\varepsilon_q(S) = R(S)^\top (\boldsymbol{\varphi}'(S) - \mathbf{d}_3(S))$. -/
@[expose] noncomputable def configBodyStrain (φ : ℝ → Fin 3 → ℝ)
    (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (S : ℝ) : Fin 3 → ℝ :=
  (R S)ᵀ *ᵥ configMobileStrain φ R S

/-- For `R ∈ O(3)`, body strain equals $R^\top \partial_S \boldsymbol{\varphi} - e_3$. -/
theorem bodyStrain_eq_transpose_mulVec_sub_e3 {φ : ℝ → ℝ → Fin 3 → ℝ}
    {R : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ} {S t : ℝ}
    (hR : R S t ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    bodyStrain φ R S t = (R S t)ᵀ *ᵥ partialS φ S t - Pi.single 2 1 := by
  have hRtR : (R S t)ᵀ * R S t = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR
  simp only [bodyStrain, mobileStrain, director, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hRtR,
    Matrix.one_mulVec]

/-! ### 6. Energy densities, Lagrangians, action, and Hamiltonians -/

/-- Strain energy density
$U(\varepsilon, \kappa) = \frac{1}{2}\varepsilon \cdot \mathbb{G}\varepsilon +
\frac{1}{2}\kappa \cdot \mathbb{H}\kappa$ in body coordinates. -/
@[expose] noncomputable def strainEnergyDensity (B : TimoshenkoBeam) (ε κ : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (ε ⬝ᵥ (B.rigidityG *ᵥ ε)) + (1 / 2 : ℝ) * (κ ⬝ᵥ (B.rigidityH *ᵥ κ))

/-- Kinetic energy density
$T(v, \omega) = \frac{1}{2}v \cdot \mathbb{A}v + \frac{1}{2}\omega \cdot \mathbb{J}\omega$
in body coordinates. -/
@[expose] noncomputable def kineticEnergyDensity (B : TimoshenkoBeam) (v ω : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (v ⬝ᵥ (B.inertiaA *ᵥ v)) + (1 / 2 : ℝ) * (ω ⬝ᵥ (B.inertiaJ *ᵥ ω))

/-- Lagrangian density
$\ell(v, \omega, \varepsilon, \kappa) = T(v, \omega) - U(\varepsilon, \kappa)$. -/
@[expose] noncomputable def lagrangianDensity (B : TimoshenkoBeam) (v ω ε κ : Fin 3 → ℝ) : ℝ :=
  kineticEnergyDensity B v ω - strainEnergyDensity B ε κ

/-- Total Lagrangian $\mathcal{L}(q, \delta q)$ on the tangent bundle $TC$. -/
@[expose] noncomputable def beamLagrangian (B : TimoshenkoBeam)
    (q : Configuration B.length) (v : TangentVector q) : ℝ :=
  ∫ S in (0 : ℝ)..B.length,
    lagrangianDensity B
      ((q.rot S)ᵀ *ᵥ v.dPhi S)
      (Dynamics.bodyAngularVel (q.rot S) (v.dRot S))
      (configBodyStrain q.phi q.rot S)
      (configCurvature q.rot S)

/-- Action functional $\mathcal{S} = \int_{t_1}^{t_2} \int_0^L \ell\,dS\,dt$ along a spacetime
beam trajectory $(\boldsymbol{\varphi}, \mathbf{R})$. -/
@[expose] noncomputable def beamAction (B : TimoshenkoBeam) (t₁ t₂ : ℝ)
    (φ : ℝ → ℝ → Fin 3 → ℝ) (R : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∫ t in t₁..t₂, ∫ S in (0 : ℝ)..B.length,
    lagrangianDensity B
      (bodyVelocity φ R S t) (bodySpin R S t) (bodyStrain φ R S t) (bodyCurvature R S t)

/-- First Hamiltonian $H(p, \sigma, \varepsilon, \kappa)$ in body coordinates. -/
@[expose] noncomputable def firstHamiltonian (B : TimoshenkoBeam)
    (p σ ε κ : ℝ → Fin 3 → ℝ) : ℝ :=
  ∫ S in (0 : ℝ)..B.length,
    ((1 / 2 : ℝ) * (p S ⬝ᵥ (B.inertiaAInv *ᵥ p S))
      + (1 / 2 : ℝ) * (σ S ⬝ᵥ (B.inertiaJInv *ᵥ σ S))
      + (1 / 2 : ℝ) * (ε S ⬝ᵥ (B.rigidityG *ᵥ ε S))
      + (1 / 2 : ℝ) * (κ S ⬝ᵥ (B.rigidityH *ᵥ κ S)))

/-- Second (canonical) Hamiltonian $H(q, \pi)$ on $T^*C$. -/
@[expose] noncomputable def canonicalHamiltonian (B : TimoshenkoBeam)
    (q : Configuration B.length) (π : CotangentVector q) : ℝ :=
  ∫ S in (0 : ℝ)..B.length,
    ((1 / 2 : ℝ) * (π.momPhi S ⬝ᵥ (B.inertiaAInv *ᵥ π.momPhi S))
      + (1 / 2 : ℝ) * (skewAxialVec ((q.rot S)ᵀ * π.momRot S) ⬝ᵥ
          (B.inertiaJInv *ᵥ skewAxialVec ((q.rot S)ᵀ * π.momRot S)))
      + (1 / 2 : ℝ) * (configBodyStrain q.phi q.rot S ⬝ᵥ
          (B.rigidityG *ᵥ configBodyStrain q.phi q.rot S))
      + (1 / 2 : ℝ) * (configCurvature q.rot S ⬝ᵥ
          (B.rigidityH *ᵥ configCurvature q.rot S)))

/-- Third (left-trivialized) Hamiltonian
$H(\boldsymbol{\varphi}, \mathbf{p}, \mathbf{R}, \boldsymbol{\sigma})$ on
$T^*(\mathbb{R}^3)^{[0,L]} \times \mathrm{SO}(3)^{[0,L]} \times (\mathbb{R}^3)^{[0,L]}$. -/
@[expose] noncomputable def trivHamiltonian (B : TimoshenkoBeam)
    (φ p : ℝ → Fin 3 → ℝ) (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (σ : ℝ → Fin 3 → ℝ) : ℝ :=
  ∫ S in (0 : ℝ)..B.length,
    ((1 / 2 : ℝ) * (p S ⬝ᵥ (B.inertiaAInv *ᵥ p S))
      + (1 / 2 : ℝ) * (σ S ⬝ᵥ (B.inertiaJInv *ᵥ σ S))
      + (1 / 2 : ℝ) * (configBodyStrain φ R S ⬝ᵥ
          (B.rigidityG *ᵥ configBodyStrain φ R S))
      + (1 / 2 : ℝ) * (configCurvature R S ⬝ᵥ
          (B.rigidityH *ᵥ configCurvature R S)))

/-- Unfolding formula for the strain energy density $U(\varepsilon, \kappa)$. -/
theorem strainEnergyDensity_def (B : TimoshenkoBeam) (ε κ : Fin 3 → ℝ) :
    strainEnergyDensity B ε κ =
      (1 / 2 : ℝ) * (ε ⬝ᵥ (B.rigidityG *ᵥ ε)) + (1 / 2 : ℝ) * (κ ⬝ᵥ (B.rigidityH *ᵥ κ)) := rfl

/-- Unfolding formula for the kinetic energy density $T(v, \omega)$. -/
theorem kineticEnergyDensity_def (B : TimoshenkoBeam) (v ω : Fin 3 → ℝ) :
    kineticEnergyDensity B v ω =
      (1 / 2 : ℝ) * (v ⬝ᵥ (B.inertiaA *ᵥ v)) + (1 / 2 : ℝ) * (ω ⬝ᵥ (B.inertiaJ *ᵥ ω)) := rfl

/-- Unfolding formula for the Lagrangian density $\ell(v, \omega, \varepsilon, \kappa)$. -/
theorem lagrangianDensity_def (B : TimoshenkoBeam) (v ω ε κ : Fin 3 → ℝ) :
    lagrangianDensity B v ω ε κ = kineticEnergyDensity B v ω - strainEnergyDensity B ε κ := rfl

/-- The body-frame Lagrangian density equals the mobile-frame Lagrangian density when
$R \in \mathrm{O}(3)$. -/
theorem lagrangianDensity_eq_mobile (B : TimoshenkoBeam) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v ω ε κ : Fin 3 → ℝ) :
    lagrangianDensity B (Rᵀ *ᵥ v) (Rᵀ *ᵥ ω) (Rᵀ *ᵥ ε) (Rᵀ *ᵥ κ) =
      (1 / 2 : ℝ) * (v ⬝ᵥ (B.inertiaA *ᵥ v))
      + (1 / 2 : ℝ) * (ω ⬝ᵥ (B.mobileJ R *ᵥ ω))
      - (1 / 2 : ℝ) * (ε ⬝ᵥ (B.mobileG R *ᵥ ε))
      - (1 / 2 : ℝ) * (κ ⬝ᵥ (B.mobileH R *ᵥ κ)) := by
  have hA : (Rᵀ *ᵥ v) ⬝ᵥ (B.inertiaA *ᵥ (Rᵀ *ᵥ v)) = v ⬝ᵥ (B.inertiaA *ᵥ v) := by
    rw [← dotProduct_mobileTensor_mulVec, B.inertiaA_eq_smul_one, mobileTensor_smul_one hR]
  simp only [lagrangianDensity, kineticEnergyDensity, strainEnergyDensity,
    TimoshenkoBeam.mobileJ, TimoshenkoBeam.mobileG, TimoshenkoBeam.mobileH,
    dotProduct_mobileTensor_mulVec, hA]
  ring

/-! ### 7. Non-degenerate helical beam examples -/

/-- A concrete anisotropic uniform Timoshenko beam with distinct principal moments of inertia
$(I_1, I_2, I_3) = (1, 2, 3)$ and distinct elastic moduli $G = 1, E = 2$. -/
@[expose] def exampleBeam : TimoshenkoBeam where
  length := 1
  density := 1
  area := 1
  shearModulus := 1
  youngModulus := 2
  inertia := ![1, 2, 3]
  length_pos := by norm_num
  density_pos := by norm_num
  area_pos := by norm_num
  shearModulus_pos := by norm_num
  youngModulus_pos := by norm_num
  inertia_pos i := by fin_cases i <;> norm_num

instance : Inhabited TimoshenkoBeam := ⟨exampleBeam⟩

/-- A concrete non-trivial twisted configuration along `[0, 1]` with nonzero curvature
$\kappa = (0, 0, 1)^\top$ and nonzero shear strain. -/
@[expose] noncomputable def helicalConfig : Configuration exampleBeam.length where
  phi S := ![S, 0, S]
  rot S := NormedSpace.exp (S • TauCeti.crossProductMatrix ℝ ![0, 0, 1])
  rot_mem_so3 S _ := exp_crossProductMatrix_mem_specialOrthogonalGroup S ![0, 0, 1]

/-- A concrete nonzero tangent vector above `helicalConfig` with non-axial spin
$\omega = (1, 1, 0)^\top$. -/
@[expose] noncomputable def helicalTangent : TangentVector helicalConfig where
  dPhi _ := ![1, 0, 0]
  dRot S := helicalConfig.rot S * TauCeti.crossProductMatrix ℝ ![1, 1, 0]
  dRot_mem_tangent S hS := by
    have hRtR : (helicalConfig.rot S)ᵀ * helicalConfig.rot S = 1 :=
      (Matrix.mem_orthogonalGroup_iff' _ _).mp (helicalConfig.rot_mem_so3 S hS).1
    rw [← Matrix.mul_assoc, hRtR, Matrix.one_mul, TauCeti.transpose_crossProductMatrix]

/-- A concrete nonzero cotangent vector above `helicalConfig` with angular momentum
$\sigma = (1, 2, 0)^\top$. -/
@[expose] noncomputable def helicalCotangent : CotangentVector helicalConfig where
  momPhi _ := ![1, 0, 0]
  momRot S := helicalConfig.rot S * TauCeti.crossProductMatrix ℝ ![1, 2, 0]
  momRot_mem_cotangent S hS := by
    have hRtR : (helicalConfig.rot S)ᵀ * helicalConfig.rot S = 1 :=
      (Matrix.mem_orthogonalGroup_iff' _ _).mp (helicalConfig.rot_mem_so3 S hS).1
    rw [← Matrix.mul_assoc, hRtR, Matrix.one_mul, TauCeti.transpose_crossProductMatrix]

end TimoshenkoBeam

end PaperLib.MeasureTheory
