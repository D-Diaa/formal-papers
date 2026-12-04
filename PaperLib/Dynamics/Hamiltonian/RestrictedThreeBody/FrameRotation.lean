module

public import PaperLib.Algebra.Quaternion.AttitudeRotation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three-Dimensional Orbital Frame Rotations and Rotating-Frame Kinematics

Reusable special-orthogonal coordinate frame transformations $\mathrm{SO}(3)$ and continuous-time
rotating-frame kinematics for three-dimensional orbital mechanics and the Circular Restricted
Three-Body Problem (CR3BP):

1. **Elementary passive coordinate rotations** (`PaperLib.Dynamics.rotX`,
   `PaperLib.Dynamics.rotZ`): passive axis-rotation matrices $\mathbf{R}_1(\theta)$ and
   $\mathbf{R}_3(\theta)$ in $\mathrm{SO}(3)$, addition and transpose laws, exact correspondence
   with Hamilton axis–angle quaternion rotation matrices (`Quaternion.rotMatrix` and
   `Quaternion.axisAngle`), and Euclidean inner-product and cross-product preservation for
   arbitrary $M \in \mathrm{SO}(3)$.
2. **Synodic and RSW (3-1-3 Euler) frame transformations** (`PaperLib.Dynamics.synodicRot`,
   `PaperLib.Dynamics.rswRot`, `PaperLib.Dynamics.rswRadial`, `PaperLib.Dynamics.rswTransverse`,
   `PaperLib.Dynamics.rswNormal`): barycentric inertial-to-synodic rotation
   $\mathbf{R}_3(\omega(t - t_0))$, inertial-to-RSW $3\text{-}1\text{-}3$ Euler product
   $\mathbf{R}_3(\theta_t)\mathbf{R}_1(i)\mathbf{R}_3(\Omega)$, explicit expressions, unit-norm
   and mutual orthogonality, right-handed cross product, and polar axis projection.
3. **Continuous-time rotating-frame kinematics and Coriolis–centrifugal acceleration**
   (`PaperLib.Dynamics.coriolisVelocity`, `PaperLib.Dynamics.coriolisAccel`,
   `PaperLib.Dynamics.hasDerivAt_inertialPos_of_synodic`,
   `PaperLib.Dynamics.hasDerivAt_inertialVel_of_synodic`): derivatives of
   $\mathbf{R}_3(\theta) v$ and $\mathbf{R}_{\mathrm{syn}}(t)^\top v$, coordinate formulas for
   rotating-frame transport velocity and Coriolis–centrifugal acceleration, and exact inertial
   velocity and acceleration transport theorems.
4. **Explicit frame evaluations**: noncommutativity of $\mathbf{R}_1$ and $\mathbf{R}_3$,
   polar-orbit RSW axis alignment, and circular inertial motion from a synodic stationary point.

## Main definitions

- `PaperLib.Dynamics.rotX`, `PaperLib.Dynamics.rotZ`, `PaperLib.Dynamics.rotXSO3`,
  `PaperLib.Dynamics.rotZSO3`.
- `PaperLib.Dynamics.synodicRot`, `PaperLib.Dynamics.synodicRotSO3`, `PaperLib.Dynamics.rswRot`,
  `PaperLib.Dynamics.rswRotSO3`, `PaperLib.Dynamics.rswRadial`,
  `PaperLib.Dynamics.rswTransverse`, `PaperLib.Dynamics.rswNormal`.
- `PaperLib.Dynamics.coriolisVelocity`, `PaperLib.Dynamics.coriolisAccel`.

## Main results

- `PaperLib.Dynamics.rotX_mem_specialOrthogonalGroup`,
  `PaperLib.Dynamics.rotZ_mem_specialOrthogonalGroup`,
  `PaperLib.Dynamics.rotX_eq_rotMatrix_axisAngle`,
  `PaperLib.Dynamics.rotZ_eq_rotMatrix_axisAngle`,
  `PaperLib.Dynamics.dotProduct_mulVec_of_mem_SO3`, `PaperLib.Dynamics.sum_sq_mulVec_of_mem_SO3`,
  `PaperLib.Dynamics.mulVec_cross_of_mem_SO3`.
- `PaperLib.Dynamics.synodicRot_mem_SO3`, `PaperLib.Dynamics.rswRot_mem_SO3`,
  `PaperLib.Dynamics.rswRadial_cross_rswTransverse`, `PaperLib.Dynamics.rswRot_mulVec_single_two`.
- `PaperLib.Dynamics.hasDerivAt_rotZ_mulVec`,
  `PaperLib.Dynamics.hasDerivAt_synodicRot_transpose_mulVec`,
  `PaperLib.Dynamics.hasDerivAt_inertialPos_of_synodic`,
  `PaperLib.Dynamics.hasDerivAt_inertialVel_of_synodic`,
  `PaperLib.Dynamics.hasDerivAt_deriv_inertialPos_of_synodic`.

## References

- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics, vol. 60, Springer-Verlag, New York, 1989. DOI: `10.1007/978-1-4757-2063-1`,
  ISBN: `978-0-387-96890-2`.
- K. R. Meyer and D. C. Offin, *Introduction to Hamiltonian Dynamical Systems and the N-Body
  Problem*, 3rd ed., Applied Mathematical Sciences, vol. 90, Springer, Cham, 2017.
  DOI: `10.1007/978-3-319-53691-0`, ISBN: `978-3-319-53690-3`.
-/

public section

namespace PaperLib.Dynamics

open scoped Matrix

/-! ### 1. Elementary passive coordinate rotations -/

section ElementaryRotations

/-- Passive coordinate rotation matrix $\mathbf{R}_1(\theta)$ about the first axis. -/
noncomputable def rotX (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then 1
    else if i.1 = 1 ∧ j.1 = 1 then Real.cos θ
    else if i.1 = 1 ∧ j.1 = 2 then Real.sin θ
    else if i.1 = 2 ∧ j.1 = 1 then -Real.sin θ
    else if i.1 = 2 ∧ j.1 = 2 then Real.cos θ
    else 0

/-- Definitional characterization of `PaperLib.Dynamics.rotX`. -/
theorem rotX_def (θ : ℝ) :
    rotX θ = Matrix.of fun i j ↦
      if i.1 = 0 ∧ j.1 = 0 then 1
      else if i.1 = 1 ∧ j.1 = 1 then Real.cos θ
      else if i.1 = 1 ∧ j.1 = 2 then Real.sin θ
      else if i.1 = 2 ∧ j.1 = 1 then -Real.sin θ
      else if i.1 = 2 ∧ j.1 = 2 then Real.cos θ
      else 0 := by rfl

/-- Entrywise evaluation of `PaperLib.Dynamics.rotX`. -/
@[simp, grind =]
theorem rotX_apply (θ : ℝ) (i j : Fin 3) :
    rotX θ i j =
      if i.1 = 0 ∧ j.1 = 0 then 1
      else if i.1 = 1 ∧ j.1 = 1 then Real.cos θ
      else if i.1 = 1 ∧ j.1 = 2 then Real.sin θ
      else if i.1 = 2 ∧ j.1 = 1 then -Real.sin θ
      else if i.1 = 2 ∧ j.1 = 2 then Real.cos θ
      else 0 := by rfl

/-- Passive coordinate rotation matrix $\mathbf{R}_3(\theta)$ about the third axis. -/
noncomputable def rotZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then Real.cos θ
    else if i.1 = 0 ∧ j.1 = 1 then Real.sin θ
    else if i.1 = 1 ∧ j.1 = 0 then -Real.sin θ
    else if i.1 = 1 ∧ j.1 = 1 then Real.cos θ
    else if i.1 = 2 ∧ j.1 = 2 then 1
    else 0

/-- Definitional characterization of `PaperLib.Dynamics.rotZ`. -/
theorem rotZ_def (θ : ℝ) :
    rotZ θ = Matrix.of fun i j ↦
      if i.1 = 0 ∧ j.1 = 0 then Real.cos θ
      else if i.1 = 0 ∧ j.1 = 1 then Real.sin θ
      else if i.1 = 1 ∧ j.1 = 0 then -Real.sin θ
      else if i.1 = 1 ∧ j.1 = 1 then Real.cos θ
      else if i.1 = 2 ∧ j.1 = 2 then 1
      else 0 := by rfl

/-- Entrywise evaluation of `PaperLib.Dynamics.rotZ`. -/
@[simp, grind =]
theorem rotZ_apply (θ : ℝ) (i j : Fin 3) :
    rotZ θ i j =
      if i.1 = 0 ∧ j.1 = 0 then Real.cos θ
      else if i.1 = 0 ∧ j.1 = 1 then Real.sin θ
      else if i.1 = 1 ∧ j.1 = 0 then -Real.sin θ
      else if i.1 = 1 ∧ j.1 = 1 then Real.cos θ
      else if i.1 = 2 ∧ j.1 = 2 then 1
      else 0 := by rfl

@[simp]
theorem rotX_zero : rotX 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem rotZ_zero : rotZ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem rotX_transpose (θ : ℝ) : (rotX θ)ᵀ = rotX (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem rotZ_transpose (θ : ℝ) : (rotZ θ)ᵀ = rotZ (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Negating the angle of `PaperLib.Dynamics.rotX` transposes the matrix. -/
theorem rotX_neg (θ : ℝ) : rotX (-θ) = (rotX θ)ᵀ :=
  (rotX_transpose θ).symm

/-- Negating the angle of `PaperLib.Dynamics.rotZ` transposes the matrix. -/
theorem rotZ_neg (θ : ℝ) : rotZ (-θ) = (rotZ θ)ᵀ :=
  (rotZ_transpose θ).symm

/-- Angle-addition law for `PaperLib.Dynamics.rotX`: $\mathbf{R}_1(\theta_1 + \theta_2) =
\mathbf{R}_1(\theta_1) \mathbf{R}_1(\theta_2)$. -/
theorem rotX_add (θ₁ θ₂ : ℝ) : rotX (θ₁ + θ₂) = rotX θ₁ * rotX θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;>
    ring

/-- Angle-addition law for `PaperLib.Dynamics.rotZ`: $\mathbf{R}_3(\theta_1 + \theta_2) =
\mathbf{R}_3(\theta_1) \mathbf{R}_3(\theta_2)$. -/
theorem rotZ_add (θ₁ θ₂ : ℝ) : rotZ (θ₁ + θ₂) = rotZ θ₁ * rotZ θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;>
    ring

/-- Left orthogonality identity `(rotX θ)ᵀ * rotX θ = 1`. -/
theorem rotX_transpose_mul_self (θ : ℝ) : (rotX θ)ᵀ * rotX θ = 1 := by
  rw [rotX_transpose, ← rotX_add, neg_add_cancel, rotX_zero]

/-- Right orthogonality identity `rotX θ * (rotX θ)ᵀ = 1`. -/
theorem rotX_mul_transpose_self (θ : ℝ) : rotX θ * (rotX θ)ᵀ = 1 := by
  rw [rotX_transpose, ← rotX_add, add_neg_cancel, rotX_zero]

/-- Left orthogonality identity `(rotZ θ)ᵀ * rotZ θ = 1`. -/
theorem rotZ_transpose_mul_self (θ : ℝ) : (rotZ θ)ᵀ * rotZ θ = 1 := by
  rw [rotZ_transpose, ← rotZ_add, neg_add_cancel, rotZ_zero]

/-- Right orthogonality identity `rotZ θ * (rotZ θ)ᵀ = 1`. -/
theorem rotZ_mul_transpose_self (θ : ℝ) : rotZ θ * (rotZ θ)ᵀ = 1 := by
  rw [rotZ_transpose, ← rotZ_add, add_neg_cancel, rotZ_zero]

@[simp]
theorem det_rotX (θ : ℝ) : (rotX θ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [Fin.isValue, rotX_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  linear_combination Real.cos_sq_add_sin_sq θ

@[simp]
theorem det_rotZ (θ : ℝ) : (rotZ θ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [Fin.isValue, rotZ_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  linear_combination Real.cos_sq_add_sin_sq θ

/-- Every `PaperLib.Dynamics.rotX θ` lies in $\mathrm{SO}(3)$. -/
theorem rotX_mem_specialOrthogonalGroup (θ : ℝ) :
    rotX θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  exact ⟨rotX_transpose_mul_self θ, det_rotX θ⟩

/-- Every `PaperLib.Dynamics.rotZ θ` lies in $\mathrm{SO}(3)$. -/
theorem rotZ_mem_specialOrthogonalGroup (θ : ℝ) :
    rotZ θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  exact ⟨rotZ_transpose_mul_self θ, det_rotZ θ⟩

/-- Bundled $\mathrm{SO}(3)$ element for `PaperLib.Dynamics.rotX θ`. -/
noncomputable def rotXSO3 (θ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨rotX θ, rotX_mem_specialOrthogonalGroup θ⟩

/-- Definitional characterization of `PaperLib.Dynamics.rotXSO3`. -/
theorem rotXSO3_def (θ : ℝ) : (rotXSO3 θ : Matrix (Fin 3) (Fin 3) ℝ) = rotX θ := by rfl

@[simp, grind =]
theorem rotXSO3_val (θ : ℝ) : (rotXSO3 θ).1 = rotX θ := by rfl

/-- Bundled $\mathrm{SO}(3)$ element for `PaperLib.Dynamics.rotZ θ`. -/
noncomputable def rotZSO3 (θ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨rotZ θ, rotZ_mem_specialOrthogonalGroup θ⟩

/-- Definitional characterization of `PaperLib.Dynamics.rotZSO3`. -/
theorem rotZSO3_def (θ : ℝ) : (rotZSO3 θ : Matrix (Fin 3) (Fin 3) ℝ) = rotZ θ := by rfl

@[simp, grind =]
theorem rotZSO3_val (θ : ℝ) : (rotZSO3 θ).1 = rotZ θ := by rfl

private lemma cos_half_sq_add_sin_half_sq (θ : ℝ) :
    Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq (θ / 2)

private lemma cos_eq_cos_half_sq_sub_sin_half_sq (θ : ℝ) :
    Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul' (θ / 2)
  have h2 : 2 * (θ / 2) = θ := by ring
  rwa [h2] at h

private lemma sin_eq_two_mul_sin_half_mul_cos_half (θ : ℝ) :
    Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  have h := Real.sin_two_mul (θ / 2)
  have h2 : 2 * (θ / 2) = θ := by ring
  rwa [h2] at h

/-- Bridge to quaternion rotations: `PaperLib.Dynamics.rotX θ` equals the Hamilton rotation matrix
`Quaternion.rotMatrix (Quaternion.axisAngle (-θ) (Pi.single 0 1))`. -/
theorem rotX_eq_rotMatrix_axisAngle (θ : ℝ) :
    rotX θ = Quaternion.rotMatrix (Quaternion.axisAngle (-θ) (Pi.single 0 1)) := by
  have hneg : -θ / 2 = -(θ / 2) := by ring
  have h1 : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := cos_half_sq_add_sin_half_sq θ
  have hc := cos_eq_cos_half_sq_sub_sin_half_sq θ
  have hs := sin_eq_two_mul_sin_half_mul_cos_half θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hneg, Quaternion.rotMatrix_zero_zero, Quaternion.rotMatrix_zero_one,
      Quaternion.rotMatrix_zero_two, Quaternion.rotMatrix_one_zero, Quaternion.rotMatrix_one_one,
      Quaternion.rotMatrix_one_two, Quaternion.rotMatrix_two_zero, Quaternion.rotMatrix_two_one,
      Quaternion.rotMatrix_two_two] <;>
    nlinarith [h1, hc, hs]

/-- Bridge to quaternion rotations: `PaperLib.Dynamics.rotZ θ` equals the Hamilton rotation matrix
`Quaternion.rotMatrix (Quaternion.axisAngle (-θ) (Pi.single 2 1))`. -/
theorem rotZ_eq_rotMatrix_axisAngle (θ : ℝ) :
    rotZ θ = Quaternion.rotMatrix (Quaternion.axisAngle (-θ) (Pi.single 2 1)) := by
  have hneg : -θ / 2 = -(θ / 2) := by ring
  have h1 : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := cos_half_sq_add_sin_half_sq θ
  have hc := cos_eq_cos_half_sq_sub_sin_half_sq θ
  have hs := sin_eq_two_mul_sin_half_mul_cos_half θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hneg, Quaternion.rotMatrix_zero_zero, Quaternion.rotMatrix_zero_one,
      Quaternion.rotMatrix_zero_two, Quaternion.rotMatrix_one_zero, Quaternion.rotMatrix_one_one,
      Quaternion.rotMatrix_one_two, Quaternion.rotMatrix_two_zero, Quaternion.rotMatrix_two_one,
      Quaternion.rotMatrix_two_two] <;>
    nlinarith [h1, hc, hs]

/-- Every $M \in \mathrm{SO}(3)$ preserves the Euclidean dot product on $\mathbb{R}^3$. -/
theorem dotProduct_mulVec_of_mem_SO3 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    dotProduct (M *ᵥ u) (M *ᵥ v) = dotProduct u v := by
  have hO : Mᵀ * M = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hM).1
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO,
    Matrix.one_mulVec]

/-- Every $M \in \mathrm{SO}(3)$ preserves the Euclidean squared norm on $\mathbb{R}^3$. -/
theorem sum_sq_mulVec_of_mem_SO3 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    (∑ i : Fin 3, (M *ᵥ v) i ^ 2) = ∑ i : Fin 3, v i ^ 2 := by
  have hdot := dotProduct_mulVec_of_mem_SO3 hM v v
  simpa [dotProduct, sq] using hdot

/-- Every $M \in \mathrm{SO}(3)$ preserves the 3D cross product on $\mathbb{R}^3$. -/
theorem mulVec_cross_of_mem_SO3 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    M *ᵥ (u ⨯₃ v) = (M *ᵥ u) ⨯₃ (M *ᵥ v) :=
  (Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hM u v).symm

private lemma transpose_mem_SO3 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Mᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hM ⊢
  exact ⟨Matrix.transpose_mem_unitaryGroup_iff.mpr hM.1, by simp [hM.2]⟩

end ElementaryRotations

/-! ### 2. Synodic and RSW (3-1-3 Euler) frame transformations -/

section SynodicAndRSW

/-- Barycentric inertial-to-synodic rotation matrix
$\mathbf{R}_3(\omega(t - t_0))$ with mean motion $\omega$ and reference epoch $t_0$. -/
noncomputable def synodicRot (ω t₀ t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotZ (ω * (t - t₀))

/-- Definitional characterization of `PaperLib.Dynamics.synodicRot`. -/
theorem synodicRot_def (ω t₀ t : ℝ) : synodicRot ω t₀ t = rotZ (ω * (t - t₀)) := by rfl

/-- Entrywise evaluation of `PaperLib.Dynamics.synodicRot`. -/
@[simp, grind =]
theorem synodicRot_apply (ω t₀ t : ℝ) (i j : Fin 3) :
    synodicRot ω t₀ t i j = rotZ (ω * (t - t₀)) i j := by rfl

@[simp]
theorem synodicRot_at_epoch (ω t₀ : ℝ) : synodicRot ω t₀ t₀ = 1 := by
  rw [synodicRot_def, sub_self, mul_zero, rotZ_zero]

/-- Every synodic rotation matrix lies in $\mathrm{SO}(3)$. -/
theorem synodicRot_mem_SO3 (ω t₀ t : ℝ) :
    synodicRot ω t₀ t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rotZ_mem_specialOrthogonalGroup (ω * (t - t₀))

/-- Bundled $\mathrm{SO}(3)$ element for `PaperLib.Dynamics.synodicRot ω t₀ t`. -/
noncomputable def synodicRotSO3 (ω t₀ t : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨synodicRot ω t₀ t, synodicRot_mem_SO3 ω t₀ t⟩

/-- Definitional characterization of `PaperLib.Dynamics.synodicRotSO3`. -/
theorem synodicRotSO3_def (ω t₀ t : ℝ) :
    (synodicRotSO3 ω t₀ t : Matrix (Fin 3) (Fin 3) ℝ) = synodicRot ω t₀ t := by rfl

@[simp, grind =]
theorem synodicRotSO3_val (ω t₀ t : ℝ) : (synodicRotSO3 ω t₀ t).1 = synodicRot ω t₀ t := by rfl

/-- Left orthogonality identity `(synodicRot ω t₀ t)ᵀ * synodicRot ω t₀ t = 1`. -/
theorem synodicRot_transpose_mul_self (ω t₀ t : ℝ) :
    (synodicRot ω t₀ t)ᵀ * synodicRot ω t₀ t = 1 :=
  rotZ_transpose_mul_self (ω * (t - t₀))

/-- Right orthogonality identity `synodicRot ω t₀ t * (synodicRot ω t₀ t)ᵀ = 1`. -/
theorem synodicRot_mul_transpose_self (ω t₀ t : ℝ) :
    synodicRot ω t₀ t * (synodicRot ω t₀ t)ᵀ = 1 :=
  rotZ_mul_transpose_self (ω * (t - t₀))

@[simp]
theorem det_synodicRot (ω t₀ t : ℝ) : (synodicRot ω t₀ t).det = 1 :=
  det_rotZ (ω * (t - t₀))

/-- Inertial-to-RSW $3\text{-}1\text{-}3$ Euler rotation matrix
$\mathbf{R}_3(\theta_t) \mathbf{R}_1(i) \mathbf{R}_3(\Omega)$ parameterized by longitude of the
ascending node $\Omega$, inclination $i$, and argument of latitude $\theta_t$. -/
noncomputable def rswRot (Ω inc θt : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotZ θt * rotX inc * rotZ Ω

/-- Definitional characterization of `PaperLib.Dynamics.rswRot`. -/
theorem rswRot_def (Ω inc θt : ℝ) : rswRot Ω inc θt = rotZ θt * rotX inc * rotZ Ω := by rfl

/-- Every RSW 3-1-3 Euler rotation matrix lies in $\mathrm{SO}(3)$. -/
theorem rswRot_mem_SO3 (Ω inc θt : ℝ) :
    rswRot Ω inc θt ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (rotZ_mem_specialOrthogonalGroup θt)
      (rotX_mem_specialOrthogonalGroup inc))
    (rotZ_mem_specialOrthogonalGroup Ω)

/-- Bundled $\mathrm{SO}(3)$ element for `PaperLib.Dynamics.rswRot Ω inc θt`. -/
noncomputable def rswRotSO3 (Ω inc θt : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨rswRot Ω inc θt, rswRot_mem_SO3 Ω inc θt⟩

/-- Definitional characterization of `PaperLib.Dynamics.rswRotSO3`. -/
theorem rswRotSO3_def (Ω inc θt : ℝ) :
    (rswRotSO3 Ω inc θt : Matrix (Fin 3) (Fin 3) ℝ) = rswRot Ω inc θt := by rfl

@[simp, grind =]
theorem rswRotSO3_val (Ω inc θt : ℝ) : (rswRotSO3 Ω inc θt).1 = rswRot Ω inc θt := by rfl

/-- Left orthogonality identity `(rswRot Ω inc θt)ᵀ * rswRot Ω inc θt = 1`. -/
theorem rswRot_transpose_mul_self (Ω inc θt : ℝ) :
    (rswRot Ω inc θt)ᵀ * rswRot Ω inc θt = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp (rswRot_mem_SO3 Ω inc θt)).1

/-- Right orthogonality identity `rswRot Ω inc θt * (rswRot Ω inc θt)ᵀ = 1`. -/
theorem rswRot_mul_transpose_self (Ω inc θt : ℝ) :
    rswRot Ω inc θt * (rswRot Ω inc θt)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp (rswRot_mem_SO3 Ω inc θt)).1

@[simp]
theorem det_rswRot (Ω inc θt : ℝ) : (rswRot Ω inc θt).det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp (rswRot_mem_SO3 Ω inc θt)).2

/-- Radial unit vector $\mathbf{u}_r$ of the RSW frame expressed in inertial coordinates
(first row of `PaperLib.Dynamics.rswRot`). -/
noncomputable def rswRadial (Ω inc θt : ℝ) : Fin 3 → ℝ :=
  (rswRot Ω inc θt)ᵀ *ᵥ Pi.single 0 1

/-- Definitional characterization of `PaperLib.Dynamics.rswRadial`. -/
theorem rswRadial_def (Ω inc θt : ℝ) :
    rswRadial Ω inc θt = (rswRot Ω inc θt)ᵀ *ᵥ Pi.single 0 1 := by rfl

/-- Transverse unit vector $\mathbf{u}_\theta$ of the RSW frame expressed in inertial coordinates
(second row of `PaperLib.Dynamics.rswRot`). -/
noncomputable def rswTransverse (Ω inc θt : ℝ) : Fin 3 → ℝ :=
  (rswRot Ω inc θt)ᵀ *ᵥ Pi.single 1 1

/-- Definitional characterization of `PaperLib.Dynamics.rswTransverse`. -/
theorem rswTransverse_def (Ω inc θt : ℝ) :
    rswTransverse Ω inc θt = (rswRot Ω inc θt)ᵀ *ᵥ Pi.single 1 1 := by rfl

/-- Orbit-normal unit vector $\mathbf{u}_h$ of the RSW frame expressed in inertial coordinates
(third row of `PaperLib.Dynamics.rswRot`). -/
noncomputable def rswNormal (Ω inc θt : ℝ) : Fin 3 → ℝ :=
  (rswRot Ω inc θt)ᵀ *ᵥ Pi.single 2 1

/-- Definitional characterization of `PaperLib.Dynamics.rswNormal`. -/
theorem rswNormal_def (Ω inc θt : ℝ) :
    rswNormal Ω inc θt = (rswRot Ω inc θt)ᵀ *ᵥ Pi.single 2 1 := by rfl

/-- Explicit inertial coordinate expression for `PaperLib.Dynamics.rswRadial`. -/
theorem rswRadial_eq (Ω inc θt : ℝ) :
    rswRadial Ω inc θt =
      ![Real.cos θt * Real.cos Ω - Real.sin θt * Real.cos inc * Real.sin Ω,
        Real.cos θt * Real.sin Ω + Real.sin θt * Real.cos inc * Real.cos Ω,
        Real.sin θt * Real.sin inc] := by
  rw [rswRadial_def, rswRot_def]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, sub_eq_add_neg]

/-- Explicit inertial coordinate expression for `PaperLib.Dynamics.rswTransverse`. -/
theorem rswTransverse_eq (Ω inc θt : ℝ) :
    rswTransverse Ω inc θt =
      ![-(Real.sin θt * Real.cos Ω) - Real.cos θt * Real.cos inc * Real.sin Ω,
        -(Real.sin θt * Real.sin Ω) + Real.cos θt * Real.cos inc * Real.cos Ω,
        Real.cos θt * Real.sin inc] := by
  rw [rswTransverse_def, rswRot_def]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, sub_eq_add_neg]

/-- Explicit inertial coordinate expression for `PaperLib.Dynamics.rswNormal`. -/
theorem rswNormal_eq (Ω inc θt : ℝ) :
    rswNormal Ω inc θt =
      ![Real.sin inc * Real.sin Ω, -(Real.sin inc * Real.cos Ω), Real.cos inc] := by
  rw [rswNormal_def, rswRot_def]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]

/-- The RSW radial vector has unit Euclidean norm. -/
theorem dotProduct_rswRadial_self (Ω inc θt : ℝ) :
    dotProduct (rswRadial Ω inc θt) (rswRadial Ω inc θt) = 1 := by
  rw [rswRadial_def, dotProduct_mulVec_of_mem_SO3 (transpose_mem_SO3 (rswRot_mem_SO3 Ω inc θt))]
  simp [dotProduct, Fin.sum_univ_three]

/-- The RSW transverse vector has unit Euclidean norm. -/
theorem dotProduct_rswTransverse_self (Ω inc θt : ℝ) :
    dotProduct (rswTransverse Ω inc θt) (rswTransverse Ω inc θt) = 1 := by
  rw [rswTransverse_def, dotProduct_mulVec_of_mem_SO3 (transpose_mem_SO3 (rswRot_mem_SO3 Ω inc θt))]
  simp [dotProduct, Fin.sum_univ_three]

/-- The RSW orbit-normal vector has unit Euclidean norm. -/
theorem dotProduct_rswNormal_self (Ω inc θt : ℝ) :
    dotProduct (rswNormal Ω inc θt) (rswNormal Ω inc θt) = 1 := by
  rw [rswNormal_def, dotProduct_mulVec_of_mem_SO3 (transpose_mem_SO3 (rswRot_mem_SO3 Ω inc θt))]
  simp [dotProduct, Fin.sum_univ_three]

/-- Mutual orthogonality of the RSW radial and transverse unit vectors. -/
theorem dotProduct_rswRadial_rswTransverse (Ω inc θt : ℝ) :
    dotProduct (rswRadial Ω inc θt) (rswTransverse Ω inc θt) = 0 := by
  rw [rswRadial_def, rswTransverse_def,
    dotProduct_mulVec_of_mem_SO3 (transpose_mem_SO3 (rswRot_mem_SO3 Ω inc θt))]
  simp [dotProduct, Fin.sum_univ_three]

/-- Mutual orthogonality of the RSW radial and orbit-normal unit vectors. -/
theorem dotProduct_rswRadial_rswNormal (Ω inc θt : ℝ) :
    dotProduct (rswRadial Ω inc θt) (rswNormal Ω inc θt) = 0 := by
  rw [rswRadial_def, rswNormal_def,
    dotProduct_mulVec_of_mem_SO3 (transpose_mem_SO3 (rswRot_mem_SO3 Ω inc θt))]
  simp [dotProduct, Fin.sum_univ_three]

/-- Mutual orthogonality of the RSW transverse and orbit-normal unit vectors. -/
theorem dotProduct_rswTransverse_rswNormal (Ω inc θt : ℝ) :
    dotProduct (rswTransverse Ω inc θt) (rswNormal Ω inc θt) = 0 := by
  rw [rswTransverse_def, rswNormal_def,
    dotProduct_mulVec_of_mem_SO3 (transpose_mem_SO3 (rswRot_mem_SO3 Ω inc θt))]
  simp [dotProduct, Fin.sum_univ_three]

/-- Right-handed orientation of the RSW frame: $\mathbf{u}_r \times \mathbf{u}_\theta =
\mathbf{u}_h$. -/
theorem rswRadial_cross_rswTransverse (Ω inc θt : ℝ) :
    rswRadial Ω inc θt ⨯₃ rswTransverse Ω inc θt = rswNormal Ω inc θt := by
  rw [rswRadial_def, rswTransverse_def, rswNormal_def,
    ← mulVec_cross_of_mem_SO3 (transpose_mem_SO3 (rswRot_mem_SO3 Ω inc θt))]
  congr 1
  ext i
  fin_cases i <;> simp [cross_apply]

/-- Polar-axis projection in the RSW frame: transforming the inertial $Z$-axis unit vector
`Pi.single 2 1` into RSW coordinates yields
`![sin inc * sin θt, sin inc * cos θt, cos inc]`. -/
theorem rswRot_mulVec_single_two (Ω inc θt : ℝ) :
    rswRot Ω inc θt *ᵥ Pi.single 2 1 =
      ![Real.sin inc * Real.sin θt, Real.sin inc * Real.cos θt, Real.cos inc] := by
  rw [rswRot_def]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

end SynodicAndRSW

/-! ### 3. Continuous-time kinematics and Coriolis–centrifugal acceleration -/

section Kinematics

private lemma hasDerivAt_rotZ_entry (θ : ℝ) (i j : Fin 3) :
    HasDerivAt (fun φ ↦ rotZ φ i j)
      (-(rotZ θ * TauCeti.crossProductMatrix ℝ (Pi.single 2 1)) i j) θ := by
  have hc := Real.hasDerivAt_cos θ
  have hs := Real.hasDerivAt_sin θ
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, rotZ_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.mul_apply, Fin.sum_univ_three,
      TauCeti.crossProductMatrix_apply, Matrix.of_apply, Pi.single_apply] <;>
    dsimp
  · exact hc.congr_deriv (by simp)
  · exact hs.congr_deriv (by simp)
  · exact (hasDerivAt_const θ 0).congr_deriv (by simp)
  · exact hs.neg.congr_deriv (by simp)
  · exact hc.congr_deriv (by simp)
  · exact (hasDerivAt_const θ 0).congr_deriv (by simp)
  · exact (hasDerivAt_const θ 0).congr_deriv (by simp)
  · exact (hasDerivAt_const θ 0).congr_deriv (by simp)
  · exact (hasDerivAt_const θ 1).congr_deriv (by simp)

private lemma hasDerivAt_rotZ_matrix (θ : ℝ) :
    HasDerivAt rotZ (-(rotZ θ * TauCeti.crossProductMatrix ℝ (Pi.single 2 1))) θ :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hasDerivAt_rotZ_entry θ i j

private lemma hasDerivAt_matrix_mulVec {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {M' : Matrix (Fin 3) (Fin 3) ℝ} {r : ℝ → Fin 3 → ℝ} {r' : Fin 3 → ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hr : HasDerivAt r r' t) :
    HasDerivAt (fun s ↦ M s *ᵥ r s) (M' *ᵥ r t + M t *ᵥ r') t := by
  rw [hasDerivAt_pi]
  intro i
  have hM_ij : ∀ j : Fin 3, HasDerivAt (fun s ↦ M s i j) (M' i j) t :=
    fun j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j
  have hr_j : ∀ j : Fin 3, HasDerivAt (fun s ↦ r s j) (r' j) t :=
    fun j ↦ hasDerivAt_pi.mp hr j
  have hsum : HasDerivAt (fun s ↦ ∑ j : Fin 3, M s i j * r s j)
      (∑ j : Fin 3, (M' i j * r t j + M t i j * r' j)) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hM_ij j).mul (hr_j j)
  refine hsum.congr_deriv ?_
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

/-- Derivative of the rotated vector $\mathbf{R}_3(\theta) v$ with respect to the rotation angle
$\theta$: $\frac{d}{d\theta}(\mathbf{R}_3(\theta) v) =
\mathbf{R}_3(\theta)(v \times \mathbf{e}_3)$. -/
theorem hasDerivAt_rotZ_mulVec (v : Fin 3 → ℝ) (θ : ℝ) :
    HasDerivAt (fun φ ↦ rotZ φ *ᵥ v) (rotZ θ *ᵥ (v ⨯₃ Pi.single 2 1)) θ := by
  have h := hasDerivAt_matrix_mulVec (hasDerivAt_rotZ_matrix θ) (hasDerivAt_const θ v)
  refine h.congr_deriv ?_
  rw [Matrix.mulVec_zero, add_zero, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
    TauCeti.crossProductMatrix_mulVec, ← Matrix.mulVec_neg, cross_anticomm]

private lemma hasDerivAt_synodicRot_transpose_matrix (ω t₀ t : ℝ) :
    HasDerivAt (fun s ↦ (synodicRot ω t₀ s)ᵀ)
      ((synodicRot ω t₀ t)ᵀ * TauCeti.crossProductMatrix ℝ (ω • Pi.single 2 1)) t := by
  have hlin : HasDerivAt (fun s ↦ -(ω * (s - t₀))) (-ω) t := by
    have hs : HasDerivAt (fun s ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    exact ((hs.const_mul ω).neg).congr_deriv (by ring)
  have hfun : (fun s ↦ (synodicRot ω t₀ s)ᵀ) = fun s ↦ rotZ (-(ω * (s - t₀))) := by
    ext s i j
    rw [synodicRot_def, rotZ_transpose]
  rw [hfun]
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  have hcomp := HasDerivAt.comp t (hasDerivAt_rotZ_entry (-(ω * (t - t₀))) i j) hlin
  refine hcomp.congr_deriv ?_
  rw [synodicRot_def, rotZ_transpose, LinearMap.map_smul, Matrix.mul_smul, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- Derivative of the transposed synodic rotation applied to a constant vector $v$:
$\frac{d}{dt}\bigl(\mathbf{R}_{\mathrm{syn}}(t)^\top v\bigr) =
\mathbf{R}_{\mathrm{syn}}(t)^\top \bigl((\omega\,\mathbf{e}_3) \times v\bigr)$. -/
theorem hasDerivAt_synodicRot_transpose_mulVec (ω t₀ : ℝ) (v : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (synodicRot ω t₀ s)ᵀ *ᵥ v)
      ((synodicRot ω t₀ t)ᵀ *ᵥ ((ω • Pi.single 2 1) ⨯₃ v)) t := by
  have h := hasDerivAt_matrix_mulVec (hasDerivAt_synodicRot_transpose_matrix ω t₀ t)
    (hasDerivAt_const t v)
  refine h.congr_deriv ?_
  rw [Matrix.mulVec_zero, add_zero, ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec]

/-- Rotating-frame transport velocity $\mathbf{v} + (\omega\,\mathbf{e}_3) \times \mathbf{r}$
for angular rate $\omega$ about the third axis. -/
def coriolisVelocity (ω : ℝ) (r v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  v + (ω • Pi.single 2 1) ⨯₃ r

/-- Definitional characterization of `PaperLib.Dynamics.coriolisVelocity`. -/
theorem coriolisVelocity_def (ω : ℝ) (r v : Fin 3 → ℝ) :
    coriolisVelocity ω r v = v + (ω • Pi.single 2 1) ⨯₃ r := by rfl

@[simp, grind =]
theorem coriolisVelocity_apply_zero (ω : ℝ) (r v : Fin 3 → ℝ) :
    coriolisVelocity ω r v 0 = v 0 - ω * r 1 := by
  simp [coriolisVelocity_def, cross_apply]
  ring

@[simp, grind =]
theorem coriolisVelocity_apply_one (ω : ℝ) (r v : Fin 3 → ℝ) :
    coriolisVelocity ω r v 1 = v 1 + ω * r 0 := by
  simp [coriolisVelocity_def, cross_apply]

@[simp, grind =]
theorem coriolisVelocity_apply_two (ω : ℝ) (r v : Fin 3 → ℝ) :
    coriolisVelocity ω r v 2 = v 2 := by
  simp [coriolisVelocity_def, cross_apply]

/-- Rotating-frame Coriolis–centrifugal acceleration
$\mathbf{a} + 2(\omega\,\mathbf{e}_3) \times \mathbf{v} +
(\omega\,\mathbf{e}_3) \times ((\omega\,\mathbf{e}_3) \times \mathbf{r})$. -/
def coriolisAccel (ω : ℝ) (r v a : Fin 3 → ℝ) : Fin 3 → ℝ :=
  a + ((2 * ω) • Pi.single 2 1) ⨯₃ v +
    (ω • Pi.single 2 1) ⨯₃ ((ω • Pi.single 2 1) ⨯₃ r)

/-- Definitional characterization of `PaperLib.Dynamics.coriolisAccel`. -/
theorem coriolisAccel_def (ω : ℝ) (r v a : Fin 3 → ℝ) :
    coriolisAccel ω r v a = a + ((2 * ω) • Pi.single 2 1) ⨯₃ v +
      (ω • Pi.single 2 1) ⨯₃ ((ω • Pi.single 2 1) ⨯₃ r) := by rfl

@[simp, grind =]
theorem coriolisAccel_apply_zero (ω : ℝ) (r v a : Fin 3 → ℝ) :
    coriolisAccel ω r v a 0 = a 0 - 2 * ω * v 1 - ω ^ 2 * r 0 := by
  simp [coriolisAccel_def, cross_apply, Matrix.vecHead, Matrix.vecTail]
  ring

@[simp, grind =]
theorem coriolisAccel_apply_one (ω : ℝ) (r v a : Fin 3 → ℝ) :
    coriolisAccel ω r v a 1 = a 1 + 2 * ω * v 0 - ω ^ 2 * r 1 := by
  simp [coriolisAccel_def, cross_apply, Matrix.vecHead, Matrix.vecTail]
  ring

@[simp, grind =]
theorem coriolisAccel_apply_two (ω : ℝ) (r v a : Fin 3 → ℝ) :
    coriolisAccel ω r v a 2 = a 2 := by
  simp [coriolisAccel_def, cross_apply, Matrix.vecHead, Matrix.vecTail]

/-- **Velocity transport theorem** for the synodic frame: if $r_{\mathrm{syn}}$ has derivative
$v_{\mathrm{syn}}$ at time $t$, then the inertial curve
$r_{\mathrm{inert}}(s) = \mathbf{R}_{\mathrm{syn}}(s)^\top r_{\mathrm{syn}}(s)$ has derivative
$\mathbf{R}_{\mathrm{syn}}(t)^\top (\mathbf{v}_{\mathrm{syn}} +
(\omega\,\mathbf{e}_3) \times \mathbf{r}_{\mathrm{syn}}(t))$ at $t$. -/
theorem hasDerivAt_inertialPos_of_synodic (ω t₀ : ℝ) {r_syn : ℝ → Fin 3 → ℝ}
    {v_syn : Fin 3 → ℝ} {t : ℝ} (hr : HasDerivAt r_syn v_syn t) :
    HasDerivAt (fun s ↦ (synodicRot ω t₀ s)ᵀ *ᵥ r_syn s)
      ((synodicRot ω t₀ t)ᵀ *ᵥ coriolisVelocity ω (r_syn t) v_syn) t := by
  have h := hasDerivAt_matrix_mulVec (hasDerivAt_synodicRot_transpose_matrix ω t₀ t) hr
  refine h.congr_deriv ?_
  rw [← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec, ← Matrix.mulVec_add,
    coriolisVelocity_def, add_comm]

/-- **Acceleration transport theorem** for the synodic frame: if $r_{\mathrm{syn}}$ has
derivative $v_{\mathrm{syn}}(t)$ at $t$ and $v_{\mathrm{syn}}$ has derivative $a_{\mathrm{syn}}$
at $t$, then the inertial velocity
$v_{\mathrm{inert}}(s) = \mathbf{R}_{\mathrm{syn}}(s)^\top
\mathrm{coriolisVelocity}(\omega, r_{\mathrm{syn}}(s), v_{\mathrm{syn}}(s))$ has derivative
$\mathbf{R}_{\mathrm{syn}}(t)^\top
\mathrm{coriolisAccel}(\omega, r_{\mathrm{syn}}(t), v_{\mathrm{syn}}(t), a_{\mathrm{syn}})$
at $t$. -/
theorem hasDerivAt_inertialVel_of_synodic (ω t₀ : ℝ) {r_syn v_syn : ℝ → Fin 3 → ℝ}
    {a_syn : Fin 3 → ℝ} {t : ℝ}
    (hr : HasDerivAt r_syn (v_syn t) t) (hv : HasDerivAt v_syn a_syn t) :
    HasDerivAt (fun s ↦ (synodicRot ω t₀ s)ᵀ *ᵥ coriolisVelocity ω (r_syn s) (v_syn s))
      ((synodicRot ω t₀ t)ᵀ *ᵥ coriolisAccel ω (r_syn t) (v_syn t) a_syn) t := by
  have hr_j : ∀ j : Fin 3, HasDerivAt (fun s ↦ r_syn s j) (v_syn t j) t :=
    fun j ↦ hasDerivAt_pi.mp hr j
  have hcross : HasDerivAt (fun s ↦ (ω • Pi.single 2 1) ⨯₃ r_syn s)
      ((ω • Pi.single 2 1) ⨯₃ v_syn t) t := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · have h0 : HasDerivAt (fun s ↦ -(ω * r_syn s 1)) (-(ω * v_syn t 1)) t :=
        ((hr_j 1).const_mul ω).neg
      simpa [cross_apply] using h0
    · have h1 : HasDerivAt (fun s ↦ ω * r_syn s 0) (ω * v_syn t 0) t :=
        (hr_j 0).const_mul ω
      simpa [cross_apply] using h1
    · simpa [cross_apply] using hasDerivAt_const t (0 : ℝ)
  have hcor : HasDerivAt (fun s ↦ coriolisVelocity ω (r_syn s) (v_syn s))
      (a_syn + (ω • Pi.single 2 1) ⨯₃ v_syn t) t := by
    simpa [coriolisVelocity_def] using hv.fun_add hcross
  have h := hasDerivAt_matrix_mulVec (hasDerivAt_synodicRot_transpose_matrix ω t₀ t) hcor
  refine h.congr_deriv ?_
  rw [← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec, ← Matrix.mulVec_add,
    coriolisVelocity_def, map_add, coriolisAccel_def]
  congr 1
  have htwo : ((2 * ω) • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) ⨯₃ v_syn t =
      (ω • Pi.single 2 1) ⨯₃ v_syn t + (ω • Pi.single 2 1) ⨯₃ v_syn t := by
    ext i; fin_cases i <;> simp [cross_apply] <;> ring
  rw [htwo]
  abel

/-- Second-derivative acceleration transport theorem directly on the inertial position curve: if
$\dot{r}_{\mathrm{syn}}(s) = v_{\mathrm{syn}}(s)$ for all $s \in \mathbb{R}$ and
$\dot{v}_{\mathrm{syn}}(t) = a_{\mathrm{syn}}$, then
$\frac{d}{dt}\bigl(\frac{d}{ds}\bigl(\mathbf{R}_{\mathrm{syn}}(s)^\top
r_{\mathrm{syn}}(s)\bigr)\bigr) = \mathbf{R}_{\mathrm{syn}}(t)^\top
\mathrm{coriolisAccel}(\omega, r_{\mathrm{syn}}(t), v_{\mathrm{syn}}(t), a_{\mathrm{syn}})$. -/
theorem hasDerivAt_deriv_inertialPos_of_synodic (ω t₀ : ℝ) {r_syn v_syn : ℝ → Fin 3 → ℝ}
    {a_syn : Fin 3 → ℝ} {t : ℝ}
    (hr : ∀ s : ℝ, HasDerivAt r_syn (v_syn s) s) (hv : HasDerivAt v_syn a_syn t) :
    HasDerivAt (deriv fun s ↦ (synodicRot ω t₀ s)ᵀ *ᵥ r_syn s)
      ((synodicRot ω t₀ t)ᵀ *ᵥ coriolisAccel ω (r_syn t) (v_syn t) a_syn) t := by
  have hfun : (deriv fun s ↦ (synodicRot ω t₀ s)ᵀ *ᵥ r_syn s) =
      fun s ↦ (synodicRot ω t₀ s)ᵀ *ᵥ coriolisVelocity ω (r_syn s) (v_syn s) :=
    funext fun s ↦ (hasDerivAt_inertialPos_of_synodic ω t₀ (hr s)).deriv
  rw [hfun]
  exact hasDerivAt_inertialVel_of_synodic ω t₀ (hr t) hv

end Kinematics

/-! ### 4. Nontrivial witnesses -/

section Witnesses

/-- Noncommutativity witness in $\mathrm{SO}(3)$: elementary rotations $\mathbf{R}_1(\pi/2)$ and
$\mathbf{R}_3(\pi/2)$ do not commute. -/
private theorem witness_rotX_rotZ_noncomm :
    rotX (Real.pi / 2) * rotZ (Real.pi / 2) ≠ rotZ (Real.pi / 2) * rotX (Real.pi / 2) := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, Real.cos_pi_div_two, Real.sin_pi_div_two] at h01

/-- Polar-orbit RSW witness: at $\Omega = \pi/2$, $i = \pi/2$, $\theta_t = \pi/2$, the RSW radial
vector aligns with the inertial polar axis $\mathbf{e}_3$, the inertial polar axis maps to
$\mathbf{e}_1$ in RSW coordinates, and the RSW triad is right-handed orthonormal. -/
private theorem witness_rswRot_polar_axis :
    rswRot (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) *ᵥ Pi.single 2 1 = Pi.single 0 1 ∧
      rswRadial (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) = Pi.single 2 1 ∧
      rswTransverse (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) = -Pi.single 1 1 ∧
      rswNormal (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) = Pi.single 0 1 ∧
      rswRadial (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) ⨯₃
        rswTransverse (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) =
          rswNormal (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) := by
  refine ⟨?_, ?_, ?_, ?_, rswRadial_cross_rswTransverse _ _ _⟩
  · rw [rswRot_mulVec_single_two, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ext i; fin_cases i <;> simp
  · rw [rswRadial_eq, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ext i; fin_cases i <;> simp
  · rw [rswTransverse_eq, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ext i; fin_cases i <;> simp
  · rw [rswNormal_eq, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ext i; fin_cases i <;> simp

/-- Synodic-stationary circular-orbit witness: a point fixed at $\mathbf{e}_1$ in a synodic
frame rotating at rate $\omega = 1$ ($t_0 = 0$) traces a unit circle in inertial coordinates with
nonzero purely centripetal acceleration $-\mathbf{r}_{\mathrm{inert}}(t)$. -/
private theorem witness_circular_synodic_stationary :
    let r_inert : ℝ → Fin 3 → ℝ := fun s ↦ (synodicRot 1 0 s)ᵀ *ᵥ Pi.single 0 1
    (∀ t : ℝ, HasDerivAt r_inert
      ((synodicRot 1 0 t)ᵀ *ᵥ coriolisVelocity 1 (Pi.single 0 1) 0) t) ∧
    (∀ t : ℝ, HasDerivAt (fun s ↦ (synodicRot 1 0 s)ᵀ *ᵥ coriolisVelocity 1 (Pi.single 0 1) 0)
      (-r_inert t) t) ∧
    r_inert 0 = Pi.single 0 1 ∧
    r_inert (Real.pi / 2) = Pi.single 1 1 ∧
    coriolisAccel 1 (Pi.single 0 1) 0 0 = -Pi.single 0 1 := by
  intro r_inert
  have hr : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (Pi.single 0 1 : Fin 3 → ℝ)) 0 t :=
    fun t ↦ hasDerivAt_const t _
  have hv : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : Fin 3 → ℝ)) 0 t :=
    fun t ↦ hasDerivAt_const t _
  have hacc : coriolisAccel 1 (Pi.single 0 1) 0 0 = -Pi.single 0 1 := by
    ext i; fin_cases i <;> simp
  refine ⟨fun t ↦ hasDerivAt_inertialPos_of_synodic 1 0 (hr t), fun t ↦ ?_, ?_, ?_, hacc⟩
  · have h := hasDerivAt_inertialVel_of_synodic 1 0 (hr t) (hv t)
    simpa [hacc, Matrix.mulVec_neg, r_inert] using h
  · ext i; fin_cases i <;> simp [r_inert]
  · ext i; fin_cases i <;> simp [r_inert, Real.cos_pi_div_two, Real.sin_pi_div_two]

end Witnesses

end PaperLib.Dynamics
