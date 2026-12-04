module

public import PaperLib.Algebra.Quaternion.AttitudeRotation
public import Mathlib.Algebra.Lie.Basic

import PaperLib.Dynamics.RigidBody.FrameMotion
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Special Euclidean Group $\mathrm{SE}(3)$ and Lie Algebra $\mathfrak{se}(3)$

Foundational algebraic, geometric, matrix, and Lie-theoretic infrastructure for the
three-dimensional special Euclidean group $\mathrm{SE}(3) = \mathrm{SO}(3) \ltimes \mathbb{R}^3$
and its Lie algebra $\mathfrak{se}(3)$:

1. **Group structure and rigid action on $\mathbb{R}^3$ (`PaperLib.SpecialEuclidean.Group3`)**:
   pairs `(rot, trans)` with `rot ∈ SO(3)` and `trans ∈ ℝ³`, semidirect multiplication
   `(R₁, p₁) * (R₂, p₂) = (R₁ * R₂, p₁ + R₁ *ᵥ p₂)`, inverse `(Rᵀ, -(Rᵀ *ᵥ p))`, rigid action
   `T • x = T.trans + T.rot.1 *ᵥ x`, and Euclidean inner-product invariance
   `PaperLib.SpecialEuclidean.dotProduct_sub_smul`.
2. **Homogeneous $4 \times 4$ matrix representation (`PaperLib.SpecialEuclidean.toHomMatrix`,
   `PaperLib.SpecialEuclidean.toHomMatrixHom`)**: injective group homomorphism into $4 \times 4$
   real matrices with unit determinant `PaperLib.SpecialEuclidean.det_toHomMatrix` and homogeneous
   point action `PaperLib.SpecialEuclidean.toHomMatrix_mulVec_snoc`.
3. **Lie algebra of twists $\mathfrak{se}(3)$ (`PaperLib.SpecialEuclidean.Twist3`)**:
   six-dimensional real Lie algebra of pairs `(linear, angular)` with bracket
   `⁅(v₁, ω₁), (v₂, ω₂)⁆ = (ω₁ ⨯₃ v₂ - ω₂ ⨯₃ v₁, ω₁ ⨯₃ ω₂)`, coordinate equivalence
   `PaperLib.SpecialEuclidean.Twist3.toVecEquiv`, matrix hat/vee maps
   `PaperLib.SpecialEuclidean.Twist3.hat` and `PaperLib.SpecialEuclidean.Twist3.vee`, left-inverse
   identity `PaperLib.SpecialEuclidean.Twist3.vee_hat`, and commutator compatibility
   `PaperLib.SpecialEuclidean.Twist3.hat_lie`.
4. **Adjoint representation (`PaperLib.SpecialEuclidean.adjointEquiv`,
   `PaperLib.SpecialEuclidean.adjointHom`)**: linear automorphism
   `ξ ↦ (R *ᵥ v + p ⨯₃ (R *ᵥ ω), R *ᵥ ω)` intertwined with homogeneous matrix conjugation
   `PaperLib.SpecialEuclidean.toHomMatrix_mul_hat_mul_inv`.
5. **Unit-quaternion representation (`PaperLib.SpecialEuclidean.ofUnitaryQuaternion`)**: two-to-one
   parametrization from `unitary ℍ[ℝ] × (Fin 3 → ℝ)` via `Quaternion.toSO3Hom`, multiplication
   law, antipodal invariance, and fiber characterization
   `PaperLib.SpecialEuclidean.ofUnitaryQuaternion_eq_iff`.

## Main definitions

- `PaperLib.SpecialEuclidean.Group3`: the three-dimensional special Euclidean group
  $\mathrm{SE}(3) = \mathrm{SO}(3) \ltimes \mathbb{R}^3$ and its rigid action on $\mathbb{R}^3$.
- `PaperLib.SpecialEuclidean.toHomMatrix`, `PaperLib.SpecialEuclidean.toHomMatrixHom`: homogeneous
  $4 \times 4$ matrix representation of $\mathrm{SE}(3)$.
- `PaperLib.SpecialEuclidean.Twist3`, `PaperLib.SpecialEuclidean.Twist3.toVecEquiv`,
  `PaperLib.SpecialEuclidean.Twist3.hat`, `PaperLib.SpecialEuclidean.Twist3.vee`: Lie algebra
  $\mathfrak{se}(3)$ of twists, six-vector coordinate equivalence, and $4 \times 4$ hat/vee maps.
- `PaperLib.SpecialEuclidean.adjointEquiv`, `PaperLib.SpecialEuclidean.adjointHom`: adjoint
  representation $\mathrm{Ad}_T$ of $\mathrm{SE}(3)$ on $\mathfrak{se}(3)$.
- `PaperLib.SpecialEuclidean.ofUnitaryQuaternion`: unit-quaternion parametrization of
  $\mathrm{SE}(3)$.

## Main results

- `PaperLib.SpecialEuclidean.rot_inv_coe`, `PaperLib.SpecialEuclidean.smul_def`,
  `PaperLib.SpecialEuclidean.dotProduct_sub_smul`,
  `PaperLib.SpecialEuclidean.dotProduct_sub_smul_self`.
- `PaperLib.SpecialEuclidean.toHomMatrix_injective`,
  `PaperLib.SpecialEuclidean.det_toHomMatrix`,
  `PaperLib.SpecialEuclidean.toHomMatrix_mulVec_snoc`.
- `PaperLib.SpecialEuclidean.Twist3.vee_hat`, `PaperLib.SpecialEuclidean.Twist3.hat_lie`.
- `PaperLib.SpecialEuclidean.toHomMatrix_mul_hat_mul_inv`,
  `PaperLib.SpecialEuclidean.adjointEquiv_lie`.
- `PaperLib.SpecialEuclidean.ofUnitaryQuaternion_mul`,
  `PaperLib.SpecialEuclidean.ofUnitaryQuaternion_neg`,
  `PaperLib.SpecialEuclidean.ofUnitaryQuaternion_eq_iff`.

## References

- B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer, Cham, 2015,
  doi:10.1007/978-3-319-13467-3.
- G. S. Chirikjian, *Stochastic Models, Information Theory, and Lie Groups, Volume 1*, Birkhäuser,
  Boston, 2009, doi:10.1007/978-0-8176-4803-9.
- G. S. Chirikjian, *Stochastic Models, Information Theory, and Lie Groups, Volume 2*, Birkhäuser,
  Boston, 2011, doi:10.1007/978-0-8176-4944-9.
- F. C. Park and B. J. Martin, *Robot sensor calibration: solving AX=XB on the Euclidean group*,
  IEEE Trans. Robotics and Automation 10 (1994), 717–721, doi:10.1109/70.326576.
- F. C. Park, *Distance Metrics on the Rigid-Body Motions with Applications to Mechanism Design*,
  J. Mech. Des. 117 (1995), 48–54, doi:10.1115/1.2826116.
-/

public section

namespace PaperLib.SpecialEuclidean

open Matrix
open scoped Matrix Quaternion

/-! ### 1. Special Euclidean group `SE(3)` and rigid action on `ℝ³` -/

/-- Element of the three-dimensional special Euclidean group `SE(3) = SO(3) ⋉ ℝ³`, consisting
of a proper rotation `rot ∈ SO(3)` and a translation vector `trans ∈ ℝ³`. -/
@[ext]
structure Group3 where
  /-- Proper orthogonal rotation component in `SO(3)`. -/
  rot : Matrix.specialOrthogonalGroup (Fin 3) ℝ
  /-- Euclidean translation vector in `ℝ³`. -/
  trans : Fin 3 → ℝ

private lemma specialOrthogonal_mul_transpose (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.1 * R.1ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff _ _).mp R.2.1

private lemma specialOrthogonal_transpose_mul (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.1ᵀ * R.1 = 1 :=
  (Matrix.mem_orthogonalGroup_iff' _ _).mp R.2.1

@[simp]
private lemma val_inv_specialOrthogonal (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (R⁻¹).1 = R.1ᵀ := by
  have hinv : (R⁻¹).1 * R.1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel R)
  calc
    (R⁻¹).1 = (R⁻¹).1 * (R.1 * R.1ᵀ) := by
      rw [specialOrthogonal_mul_transpose, Matrix.mul_one]
    _ = ((R⁻¹).1 * R.1) * R.1ᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = R.1ᵀ := by rw [hinv, Matrix.one_mul]

/-- Group structure on `PaperLib.SpecialEuclidean.Group3` via the semidirect product
`SO(3) ⋉ ℝ³`. -/
instance : Group Group3 where
  one := ⟨1, 0⟩
  mul T₁ T₂ := ⟨T₁.rot * T₂.rot, T₁.trans + T₁.rot.1 *ᵥ T₂.trans⟩
  inv T := ⟨T.rot⁻¹, -(T.rot.1ᵀ *ᵥ T.trans)⟩
  mul_assoc T₁ T₂ T₃ := by
    ext1
    · exact mul_assoc T₁.rot T₂.rot T₃.rot
    · change (T₁.trans + T₁.rot.1 *ᵥ T₂.trans) + (T₁.rot * T₂.rot).1 *ᵥ T₃.trans =
        T₁.trans + T₁.rot.1 *ᵥ (T₂.trans + T₂.rot.1 *ᵥ T₃.trans)
      simp only [Submonoid.coe_mul, Matrix.mulVec_add, ← Matrix.mulVec_mulVec, add_assoc]
  one_mul T := by
    ext1
    · exact one_mul T.rot
    · change 0 + (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 *ᵥ T.trans = T.trans
      simp only [OneMemClass.coe_one, Matrix.one_mulVec, zero_add]
  mul_one T := by
    ext1
    · exact mul_one T.rot
    · change T.trans + T.rot.1 *ᵥ 0 = T.trans
      simp only [Matrix.mulVec_zero, add_zero]
  inv_mul_cancel T := by
    ext1
    · exact inv_mul_cancel T.rot
    · have hinv : (T.rot⁻¹).1 * T.rot.1 = 1 := congrArg Subtype.val (inv_mul_cancel T.rot)
      have hmul : T.rot.1 * T.rot.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp T.rot.2.1
      have hcoe : (T.rot⁻¹).1 = T.rot.1ᵀ := by
        calc
          (T.rot⁻¹).1 = (T.rot⁻¹).1 * (T.rot.1 * T.rot.1ᵀ) := by rw [hmul, Matrix.mul_one]
          _ = ((T.rot⁻¹).1 * T.rot.1) * T.rot.1ᵀ := (Matrix.mul_assoc _ _ _).symm
          _ = T.rot.1ᵀ := by rw [hinv, Matrix.one_mul]
      change -(T.rot.1ᵀ *ᵥ T.trans) + (T.rot⁻¹).1 *ᵥ T.trans = 0
      simp only [hcoe, neg_add_cancel]

/-- Definitional expansion of the identity element `1 : Group3`. -/
theorem one_def : (1 : Group3) = ⟨1, 0⟩ := rfl

/-- Definitional expansion of group multiplication on `Group3`. -/
theorem mul_def (T₁ T₂ : Group3) :
    T₁ * T₂ = ⟨T₁.rot * T₂.rot, T₁.trans + T₁.rot.1 *ᵥ T₂.trans⟩ := rfl

/-- Definitional expansion of group inversion on `Group3`. -/
theorem inv_def (T : Group3) :
    T⁻¹ = ⟨T.rot⁻¹, -(T.rot.1ᵀ *ᵥ T.trans)⟩ := rfl

/-- Rotation component of `1 : Group3`. -/
@[simp, grind =]
theorem one_rot : (1 : Group3).rot = 1 := rfl

/-- Translation component of `1 : Group3`. -/
@[simp, grind =]
theorem one_trans : (1 : Group3).trans = 0 := rfl

/-- Rotation component of `T₁ * T₂`. -/
@[simp, grind =]
theorem mul_rot (T₁ T₂ : Group3) : (T₁ * T₂).rot = T₁.rot * T₂.rot := rfl

/-- Translation component of `T₁ * T₂`. -/
@[simp, grind =]
theorem mul_trans (T₁ T₂ : Group3) :
    (T₁ * T₂).trans = T₁.trans + T₁.rot.1 *ᵥ T₂.trans := rfl

/-- Rotation component of `T⁻¹`. -/
@[simp, grind =]
theorem inv_rot (T : Group3) : (T⁻¹).rot = T.rot⁻¹ := rfl

/-- Translation component of `T⁻¹`. -/
@[simp, grind =]
theorem inv_trans (T : Group3) : (T⁻¹).trans = -(T.rot.1ᵀ *ᵥ T.trans) := rfl

/-- Underlying `3 × 3` matrix of `T⁻¹.rot` is the transpose `T.rot.1ᵀ`. -/
@[grind =]
theorem rot_inv_coe (T : Group3) :
    (T⁻¹.rot : Matrix (Fin 3) (Fin 3) ℝ) = T.rot.1ᵀ :=
  val_inv_specialOrthogonal T.rot

/-- Rigid-body action of `Group3` on points in `ℝ³` (`T • x = T.trans + T.rot.1 *ᵥ x`). -/
instance : MulAction Group3 (Fin 3 → ℝ) where
  smul T x := T.trans + T.rot.1 *ᵥ x
  one_smul x := by
    change (1 : Group3).trans + (1 : Group3).rot.1 *ᵥ x = x
    simp
  mul_smul T₁ T₂ x := by
    change (T₁ * T₂).trans + (T₁ * T₂).rot.1 *ᵥ x =
      T₁.trans + T₁.rot.1 *ᵥ (T₂.trans + T₂.rot.1 *ᵥ x)
    simp only [mul_trans, mul_rot, Submonoid.coe_mul, Matrix.mulVec_add, ← Matrix.mulVec_mulVec,
      add_assoc]

/-- Action formula `T • x = T.trans + T.rot.1 *ᵥ x`. -/
@[grind =]
theorem smul_def (T : Group3) (x : Fin 3 → ℝ) :
    T • x = T.trans + T.rot.1 *ᵥ x := rfl

/-- Relative displacement under a rigid motion: `T • x - T • y = T.rot.1 *ᵥ (x - y)`. -/
@[grind =]
theorem smul_sub (T : Group3) (x y : Fin 3 → ℝ) :
    T • x - T • y = T.rot.1 *ᵥ (x - y) := by
  simp only [smul_def, add_sub_add_left_eq_sub, Matrix.mulVec_sub]

/-- **Euclidean inner-product invariance**: every `T : Group3` preserves Euclidean inner
products of point differences `(T • x₁ - T • y₁) ⬝ᵥ (T • x₂ - T • y₂) = (x₁ - y₁) ⬝ᵥ (x₂ - y₂)`. -/
theorem dotProduct_sub_smul (T : Group3) (x₁ y₁ x₂ y₂ : Fin 3 → ℝ) :
    (T • x₁ - T • y₁) ⬝ᵥ (T • x₂ - T • y₂) = (x₁ - y₁) ⬝ᵥ (x₂ - y₂) := by
  rw [smul_sub, smul_sub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, specialOrthogonal_transpose_mul, Matrix.one_mulVec]

/-- Squared Euclidean distance invariance under `Group3`. -/
theorem dotProduct_sub_smul_self (T : Group3) (x y : Fin 3 → ℝ) :
    (T • x - T • y) ⬝ᵥ (T • x - T • y) = (x - y) ⬝ᵥ (x - y) :=
  dotProduct_sub_smul T x y x y

/-! ### 2. Homogeneous `4 × 4` matrix representation -/

private lemma sum_fin_four (f : Fin 4 → ℝ) :
    (∑ k : Fin 4, f k) = (∑ k : Fin 3, f k.castSucc) + f (Fin.last 3) :=
  Fin.sum_univ_castSucc f

/-- Homogeneous `4 × 4` real matrix representation of `T : Group3`:
top-left `3 × 3` rotation block `T.rot.1`, top-right `3 × 1` translation column `T.trans`,
and bottom row `(0, 0, 0, 1)`. -/
@[expose]
def toHomMatrix (T : Group3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.val < 3 then
      if hj : j.val < 3 then T.rot.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else T.trans ⟨i.val, hi⟩
    else
      if j.val < 3 then 0 else 1

/-- Definitional expansion of `PaperLib.SpecialEuclidean.toHomMatrix`. -/
theorem toHomMatrix_def (T : Group3) :
    toHomMatrix T =
      Matrix.of fun i j ↦
        if hi : i.val < 3 then
          if hj : j.val < 3 then T.rot.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else T.trans ⟨i.val, hi⟩
        else
          if j.val < 3 then 0 else 1 := rfl

/-- Entrywise formula for `PaperLib.SpecialEuclidean.toHomMatrix T`. -/
@[simp]
theorem toHomMatrix_apply (T : Group3) (i j : Fin 4) :
    toHomMatrix T i j =
      if hi : i.val < 3 then
        if hj : j.val < 3 then T.rot.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else T.trans ⟨i.val, hi⟩
      else
        if j.val < 3 then 0 else 1 := rfl

/-- Top-left `3 × 3` block entry of `toHomMatrix T`. -/
@[grind =]
theorem toHomMatrix_castSucc_castSucc (T : Group3) (i j : Fin 3) :
    toHomMatrix T i.castSucc j.castSucc = T.rot.1 i j := by
  simp [i.isLt, j.isLt]

/-- Top-right `3 × 1` column entry of `toHomMatrix T`. -/
@[grind =]
theorem toHomMatrix_castSucc_last (T : Group3) (i : Fin 3) :
    toHomMatrix T i.castSucc (Fin.last 3) = T.trans i := by
  simp [i.isLt]

/-- Bottom-left `1 × 3` row entry of `toHomMatrix T`. -/
@[grind =]
theorem toHomMatrix_last_castSucc (T : Group3) (j : Fin 3) :
    toHomMatrix T (Fin.last 3) j.castSucc = 0 := by
  simp [j.isLt]

/-- Bottom-right entry of `toHomMatrix T`. -/
@[grind =]
theorem toHomMatrix_last_last (T : Group3) :
    toHomMatrix T (Fin.last 3) (Fin.last 3) = 1 := by
  simp

/-- Homogeneous matrix of the identity `1 : Group3` is `1`. -/
@[simp]
theorem toHomMatrix_one : toHomMatrix 1 = 1 := by
  ext i j
  by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
  · simp [hi, hj, Matrix.one_apply, Fin.ext_iff]
  · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    simp [hi, hj, hij]
  · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [hi, hj, hij]
  · have hi3 : i.val = 3 := by omega
    have hj3 : j.val = 3 := by omega
    have hij : i = j := Fin.ext (hi3.trans hj3.symm)
    subst hij
    simp [hj]

/-- Homogeneous matrix of a product `T₁ * T₂` is the matrix product. -/
theorem toHomMatrix_mul (T₁ T₂ : Group3) :
    toHomMatrix (T₁ * T₂) = toHomMatrix T₁ * toHomMatrix T₂ := by
  ext i j
  rw [Matrix.mul_apply, sum_fin_four]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp [j'.isLt]
  · simp [i'.isLt, Matrix.mulVec, dotProduct, add_comm]
  · simp [i'.isLt, j'.isLt, Matrix.mul_apply]

/-- Group-to-ring monoid homomorphism `Group3 →* Matrix (Fin 4) (Fin 4) ℝ` sending `T` to its
`4 × 4` homogeneous transformation matrix. -/
@[expose]
def toHomMatrixHom : Group3 →* Matrix (Fin 4) (Fin 4) ℝ where
  toFun := toHomMatrix
  map_one' := toHomMatrix_one
  map_mul' := toHomMatrix_mul

/-- Definitional expansion of `PaperLib.SpecialEuclidean.toHomMatrixHom`. -/
theorem toHomMatrixHom_def : (toHomMatrixHom : Group3 → Matrix (Fin 4) (Fin 4) ℝ) = toHomMatrix :=
  rfl

/-- Evaluation of `PaperLib.SpecialEuclidean.toHomMatrixHom`. -/
@[simp, grind =]
theorem toHomMatrixHom_apply (T : Group3) : toHomMatrixHom T = toHomMatrix T := rfl

/-- Homogeneous matrix of `T⁻¹` is the matrix inverse `(toHomMatrix T)⁻¹`. -/
theorem toHomMatrix_inv (T : Group3) : toHomMatrix T⁻¹ = (toHomMatrix T)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← toHomMatrix_mul, mul_inv_cancel, toHomMatrix_one]

/-- Injectivity of the homogeneous matrix representation `PaperLib.SpecialEuclidean.toHomMatrix`. -/
theorem toHomMatrix_injective : Function.Injective toHomMatrix := by
  intro T₁ T₂ h
  ext i j
  · have hij := congrFun (congrFun h i.castSucc) j.castSucc
    simpa [i.isLt, j.isLt] using hij
  · have hi := congrFun (congrFun h i.castSucc) (Fin.last 3)
    simpa [i.isLt] using hi

/-- Every homogeneous transformation matrix `toHomMatrix T` has determinant `1`. -/
theorem det_toHomMatrix (T : Group3) : (toHomMatrix T).det = 1 := by
  rw [Matrix.det_succ_row (toHomMatrix T) (Fin.last 3), Fin.sum_univ_castSucc]
  have hsum : (∑ j : Fin 3,
      (-1 : ℝ) ^ ((Fin.last 3 : Fin 4).val + j.castSucc.val) *
        toHomMatrix T (Fin.last 3) j.castSucc *
        ((toHomMatrix T).submatrix (Fin.last 3).succAbove j.castSucc.succAbove).det) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [j.isLt]
  have hsub :
      (toHomMatrix T).submatrix (Fin.last 3).succAbove (Fin.last 3).succAbove = T.rot.1 := by
    ext i j
    rw [Matrix.submatrix_apply, Fin.succAbove_last]
    exact toHomMatrix_castSucc_castSucc T i j
  have hdet : T.rot.1.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp T.rot.2).2
  rw [hsum, zero_add, toHomMatrix_last_last, hsub, hdet]
  norm_num

/-- Homogeneous point action: `toHomMatrix T *ᵥ Fin.snoc x 1 = Fin.snoc (T • x) 1`. -/
theorem toHomMatrix_mulVec_snoc (T : Group3) (x : Fin 3 → ℝ) :
    toHomMatrix T *ᵥ Fin.snoc x 1 = Fin.snoc (T • x) 1 := by
  ext i
  rw [Matrix.mulVec, dotProduct, sum_fin_four]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · simp only [toHomMatrix_last_castSucc, toHomMatrix_last_last, zero_mul, Finset.sum_const_zero,
      Fin.snoc_last, mul_one, zero_add]
  · simp only [toHomMatrix_castSucc_castSucc, toHomMatrix_castSucc_last, Fin.snoc_castSucc,
      Fin.snoc_last, mul_one, smul_def, Pi.add_apply, Matrix.mulVec, dotProduct, add_comm]

/-! ### 3. Lie algebra of twists `se(3)` (`Twist3`) -/

/-- Element of the Lie algebra `se(3)` (a spatial or body twist), carrying a translational
velocity component `linear : Fin 3 → ℝ` first and an angular velocity component
`angular : Fin 3 → ℝ` second. -/
@[ext]
structure Twist3 where
  /-- Linear (translational) velocity component in `ℝ³`. -/
  linear : Fin 3 → ℝ
  /-- Angular (rotational) velocity component in `ℝ³`. -/
  angular : Fin 3 → ℝ

/-- Additive commutative group structure on `PaperLib.SpecialEuclidean.Twist3`. -/
instance : AddCommGroup Twist3 where
  zero := ⟨0, 0⟩
  add ξ₁ ξ₂ := ⟨ξ₁.linear + ξ₂.linear, ξ₁.angular + ξ₂.angular⟩
  neg ξ := ⟨-ξ.linear, -ξ.angular⟩
  sub ξ₁ ξ₂ := ⟨ξ₁.linear - ξ₂.linear, ξ₁.angular - ξ₂.angular⟩
  nsmul n ξ := ⟨n • ξ.linear, n • ξ.angular⟩
  zsmul z ξ := ⟨z • ξ.linear, z • ξ.angular⟩
  zero_add ξ := by ext <;> exact zero_add _
  add_zero ξ := by ext <;> exact add_zero _
  add_assoc ξ₁ ξ₂ ξ₃ := by ext <;> exact add_assoc _ _ _
  add_comm ξ₁ ξ₂ := by ext <;> exact add_comm _ _
  neg_add_cancel ξ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg ξ₁ ξ₂ := by ext <;> exact sub_eq_add_neg _ _
  nsmul_zero ξ := by ext <;> exact zero_smul ℕ _
  nsmul_succ n ξ := by ext <;> exact succ_nsmul _ _
  zsmul_zero' ξ := by ext <;> exact zero_smul ℤ _
  zsmul_succ' n ξ := by ext1 <;> exact natCast_zsmul _ _
  zsmul_neg' n ξ := by
    ext1
    · exact SubNegMonoid.zsmul_neg' n ξ.linear
    · exact SubNegMonoid.zsmul_neg' n ξ.angular

/-- Linear component of `0 : Twist3`. -/
@[simp, grind =]
theorem zero_linear : (0 : Twist3).linear = 0 := rfl

/-- Angular component of `0 : Twist3`. -/
@[simp, grind =]
theorem zero_angular : (0 : Twist3).angular = 0 := rfl

/-- Linear component of `ξ₁ + ξ₂`. -/
@[simp, grind =]
theorem add_linear (ξ₁ ξ₂ : Twist3) : (ξ₁ + ξ₂).linear = ξ₁.linear + ξ₂.linear := rfl

/-- Angular component of `ξ₁ + ξ₂`. -/
@[simp, grind =]
theorem add_angular (ξ₁ ξ₂ : Twist3) : (ξ₁ + ξ₂).angular = ξ₁.angular + ξ₂.angular := rfl

/-- Linear component of `-ξ`. -/
@[simp, grind =]
theorem neg_linear (ξ : Twist3) : (-ξ).linear = -ξ.linear := rfl

/-- Angular component of `-ξ`. -/
@[simp, grind =]
theorem neg_angular (ξ : Twist3) : (-ξ).angular = -ξ.angular := rfl

/-- Linear component of `ξ₁ - ξ₂`. -/
@[simp, grind =]
theorem sub_linear (ξ₁ ξ₂ : Twist3) : (ξ₁ - ξ₂).linear = ξ₁.linear - ξ₂.linear := rfl

/-- Angular component of `ξ₁ - ξ₂`. -/
@[simp, grind =]
theorem sub_angular (ξ₁ ξ₂ : Twist3) : (ξ₁ - ξ₂).angular = ξ₁.angular - ξ₂.angular := rfl

/-- Real vector space structure on `PaperLib.SpecialEuclidean.Twist3`. -/
instance : Module ℝ Twist3 where
  smul c ξ := ⟨c • ξ.linear, c • ξ.angular⟩
  one_smul ξ := by ext <;> exact one_smul ℝ _
  mul_smul a b ξ := by ext <;> exact mul_smul a b _
  smul_zero a := by ext <;> exact smul_zero a
  smul_add a ξ₁ ξ₂ := by ext <;> exact smul_add a _ _
  add_smul a b ξ := by ext <;> exact add_smul a b _
  zero_smul ξ := by ext <;> exact zero_smul ℝ _

/-- Linear component of `c • ξ`. -/
@[simp, grind =]
theorem smul_linear (c : ℝ) (ξ : Twist3) : (c • ξ).linear = c • ξ.linear := rfl

/-- Angular component of `c • ξ`. -/
@[simp, grind =]
theorem smul_angular (c : ℝ) (ξ : Twist3) : (c • ξ).angular = c • ξ.angular := rfl

namespace Twist3

/-- Canonical `ℝ`-linear isomorphism `Twist3 ≃ₗ[ℝ] (Fin 6 → ℝ)` packing `linear` into
coordinates `0..2` and `angular` into coordinates `3..5`. -/
@[expose]
def toVecEquiv : Twist3 ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun ξ := ![ξ.linear 0, ξ.linear 1, ξ.linear 2, ξ.angular 0, ξ.angular 1, ξ.angular 2]
  invFun w := ⟨![w 0, w 1, w 2], ![w 3, w 4, w 5]⟩
  left_inv ξ := by ext i <;> fin_cases i <;> rfl
  right_inv w := by ext i; fin_cases i <;> rfl
  map_add' ξ₁ ξ₂ := by ext i; fin_cases i <;> rfl
  map_smul' c ξ := by ext i; fin_cases i <;> rfl

/-- Definitional expansion of `Twist3.toVecEquiv`. -/
theorem toVecEquiv_def (ξ : Twist3) :
    toVecEquiv ξ = ![ξ.linear 0, ξ.linear 1, ξ.linear 2, ξ.angular 0, ξ.angular 1, ξ.angular 2] :=
  rfl

/-- Inverse coordinate map `Twist3.toVecEquiv.symm`. -/
@[simp, grind =]
theorem toVecEquiv_symm_apply (w : Fin 6 → ℝ) :
    toVecEquiv.symm w = ⟨![w 0, w 1, w 2], ![w 3, w 4, w 5]⟩ := rfl

/-- `ℝ`-linear hat map `Twist3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ` embedding twists as `4 × 4`
infinitesimal rigid-motion matrices with top-left block `ξ.angular^`, top-right column `ξ.linear`,
and zero bottom row. -/
@[expose]
def hat : Twist3 →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun ξ := Matrix.of fun i j ↦
    if hi : i.val < 3 then
      if hj : j.val < 3 then TauCeti.crossProductMatrix ℝ ξ.angular ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else ξ.linear ⟨i.val, hi⟩
    else 0
  map_add' ξ₁ ξ₂ := by
    ext i j
    by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3 <;> simp [hi, hj]
  map_smul' c ξ := by
    ext i j
    by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3 <;> simp [hi, hj]

/-- Definitional expansion of `Twist3.hat`. -/
theorem hat_def (ξ : Twist3) :
    hat ξ =
      Matrix.of fun i j ↦
        if hi : i.val < 3 then
          if hj : j.val < 3 then TauCeti.crossProductMatrix ℝ ξ.angular ⟨i.val, hi⟩ ⟨j.val, hj⟩
          else ξ.linear ⟨i.val, hi⟩
        else 0 := rfl

/-- Entrywise formula for `Twist3.hat ξ`. -/
@[simp]
theorem hat_apply (ξ : Twist3) (i j : Fin 4) :
    hat ξ i j =
      if hi : i.val < 3 then
        if hj : j.val < 3 then TauCeti.crossProductMatrix ℝ ξ.angular ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else ξ.linear ⟨i.val, hi⟩
      else 0 := rfl

/-- Top-left `3 × 3` block entry of `Twist3.hat ξ`. -/
@[grind =]
theorem hat_castSucc_castSucc (ξ : Twist3) (i j : Fin 3) :
    hat ξ i.castSucc j.castSucc = TauCeti.crossProductMatrix ℝ ξ.angular i j := by
  simp [i.isLt, j.isLt]

/-- Top-right `3 × 1` column entry of `Twist3.hat ξ`. -/
@[grind =]
theorem hat_castSucc_last (ξ : Twist3) (i : Fin 3) :
    hat ξ i.castSucc (Fin.last 3) = ξ.linear i := by
  simp [i.isLt]

/-- Bottom-left `1 × 3` row entry of `Twist3.hat ξ`. -/
@[grind =]
theorem hat_last_castSucc (ξ : Twist3) (j : Fin 3) :
    hat ξ (Fin.last 3) j.castSucc = 0 := by
  simp

/-- Bottom-right entry of `Twist3.hat ξ`. -/
@[grind =]
theorem hat_last_last (ξ : Twist3) :
    hat ξ (Fin.last 3) (Fin.last 3) = 0 := by
  simp

/-- Homogeneous velocity action of `Twist3.hat ξ`:
`ξ.hat *ᵥ Fin.snoc x 1 = Fin.snoc (ξ.angular ⨯₃ x + ξ.linear) 0`. -/
theorem hat_mulVec_snoc (ξ : Twist3) (x : Fin 3 → ℝ) :
    hat ξ *ᵥ Fin.snoc x 1 = Fin.snoc (ξ.angular ⨯₃ x + ξ.linear) 0 := by
  ext i
  rw [Matrix.mulVec, dotProduct, sum_fin_four]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · simp only [hat_last_castSucc, hat_last_last, zero_mul, Finset.sum_const_zero,
      Fin.snoc_last, add_zero]
  · simp only [hat_castSucc_castSucc, hat_castSucc_last, Fin.snoc_castSucc, Fin.snoc_last,
      mul_one, ← TauCeti.crossProductMatrix_mulVec]
    rfl

/-- `ℝ`-linear vee map `Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] Twist3` extracting the top-right column
as `linear` and the axial vector of the top-left `3 × 3` block as `angular`. -/
@[expose]
def vee : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] Twist3 where
  toFun M := ⟨![M 0 3, M 1 3, M 2 3], ![-M 1 2, M 0 2, -M 0 1]⟩
  map_add' M₁ M₂ := by ext i <;> fin_cases i <;> simp <;> ring
  map_smul' c M := by ext i <;> fin_cases i <;> simp

/-- Definitional expansion of `Twist3.vee`. -/
theorem vee_def (M : Matrix (Fin 4) (Fin 4) ℝ) :
    vee M = ⟨![M 0 3, M 1 3, M 2 3], ![-M 1 2, M 0 2, -M 0 1]⟩ := rfl

/-- Linear component of `Twist3.vee M`. -/
@[simp, grind =]
theorem vee_linear (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (vee M).linear = ![M 0 3, M 1 3, M 2 3] := rfl

/-- Angular component of `Twist3.vee M`. -/
@[simp, grind =]
theorem vee_angular (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (vee M).angular = ![-M 1 2, M 0 2, -M 0 1] := rfl

/-- `Twist3.vee` is a left inverse to `Twist3.hat`. -/
@[simp, grind =]
theorem vee_hat (ξ : Twist3) : vee (hat ξ) = ξ := by
  ext1
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp [TauCeti.crossProductMatrix_apply]

/-- Injectivity of `Twist3.hat`. -/
theorem hat_injective : Function.Injective hat :=
  Function.LeftInverse.injective vee_hat

/-- Lie bracket on `Twist3`:
`⁅ξ₁, ξ₂⁆ = ⟨ξ₁.angular ⨯₃ ξ₂.linear - ξ₂.angular ⨯₃ ξ₁.linear, ξ₁.angular ⨯₃ ξ₂.angular⟩`. -/
instance : Bracket Twist3 Twist3 where
  bracket ξ₁ ξ₂ :=
    ⟨ξ₁.angular ⨯₃ ξ₂.linear - ξ₂.angular ⨯₃ ξ₁.linear, ξ₁.angular ⨯₃ ξ₂.angular⟩

/-- Definitional expansion of the Lie bracket on `Twist3`. -/
theorem lie_def (ξ₁ ξ₂ : Twist3) :
    ⁅ξ₁, ξ₂⁆ = ⟨ξ₁.angular ⨯₃ ξ₂.linear - ξ₂.angular ⨯₃ ξ₁.linear, ξ₁.angular ⨯₃ ξ₂.angular⟩ :=
  rfl

/-- Linear component of the Lie bracket `⁅ξ₁, ξ₂⁆`. -/
@[simp, grind =]
theorem lie_linear (ξ₁ ξ₂ : Twist3) :
    ⁅ξ₁, ξ₂⁆.linear = ξ₁.angular ⨯₃ ξ₂.linear - ξ₂.angular ⨯₃ ξ₁.linear := rfl

/-- Angular component of the Lie bracket `⁅ξ₁, ξ₂⁆`. -/
@[simp, grind =]
theorem lie_angular (ξ₁ ξ₂ : Twist3) :
    ⁅ξ₁, ξ₂⁆.angular = ξ₁.angular ⨯₃ ξ₂.angular := rfl

/-- **Lie bracket commutator compatibility**: `Twist3.hat` intertwines `⁅ξ₁, ξ₂⁆` with the
matrix commutator `hat ξ₁ * hat ξ₂ - hat ξ₂ * hat ξ₁`. -/
theorem hat_lie (ξ₁ ξ₂ : Twist3) :
    hat ⁅ξ₁, ξ₂⁆ = hat ξ₁ * hat ξ₂ - hat ξ₂ * hat ξ₁ := by
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sum_fin_four, sum_fin_four]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp
  · simp [i'.isLt, ← TauCeti.crossProductMatrix_mulVec, Matrix.mulVec, dotProduct]
  · simp [i'.isLt, j'.isLt, TauCeti.crossProductMatrix_cross, Matrix.mul_apply]

/-- `LieRing` structure on `PaperLib.SpecialEuclidean.Twist3`. -/
instance : LieRing Twist3 where
  add_lie x y z := hat_injective <| by
    simp only [map_add, hat_lie, add_mul, mul_add]; abel
  lie_add x y z := hat_injective <| by
    simp only [map_add, hat_lie, add_mul, mul_add]; abel
  lie_self x := hat_injective <| by
    simp only [hat_lie, sub_self, map_zero]
  leibniz_lie x y z := hat_injective <| by
    simp only [map_add, hat_lie]
    noncomm_ring

/-- `LieAlgebra ℝ` structure on `PaperLib.SpecialEuclidean.Twist3`. -/
instance : LieAlgebra ℝ Twist3 where
  lie_smul t x y := hat_injective <| by
    simp only [map_smul, hat_lie, Matrix.mul_smul, Matrix.smul_mul]
    exact (_root_.smul_sub t (hat x * hat y) (hat y * hat x)).symm

end Twist3

/-! ### 4. Adjoint representation `Ad_T` of `SE(3)` on `se(3)` -/

/-- Adjoint action `Ad_T` of `T : Group3` on `Twist3` as an `ℝ`-linear automorphism:
`ξ ↦ ⟨T.rot.1 *ᵥ ξ.linear + T.trans ⨯₃ (T.rot.1 *ᵥ ξ.angular), T.rot.1 *ᵥ ξ.angular⟩`. -/
@[expose]
def adjointEquiv (T : Group3) : Twist3 ≃ₗ[ℝ] Twist3 where
  toFun ξ := ⟨T.rot.1 *ᵥ ξ.linear + T.trans ⨯₃ (T.rot.1 *ᵥ ξ.angular), T.rot.1 *ᵥ ξ.angular⟩
  invFun ξ := ⟨T.rot.1ᵀ *ᵥ (ξ.linear - T.trans ⨯₃ ξ.angular), T.rot.1ᵀ *ᵥ ξ.angular⟩
  left_inv ξ := by
    ext1
    · simp [Matrix.mulVec_mulVec, specialOrthogonal_transpose_mul]
    · simp [Matrix.mulVec_mulVec, specialOrthogonal_transpose_mul]
  right_inv ξ := by
    ext1
    · simp [Matrix.mulVec_mulVec, specialOrthogonal_mul_transpose]
    · simp [Matrix.mulVec_mulVec, specialOrthogonal_mul_transpose]
  map_add' ξ₁ ξ₂ := by
    ext1
    · simp [Matrix.mulVec_add, map_add]; abel
    · simp [Matrix.mulVec_add]
  map_smul' c ξ := by
    ext1
    · simp [Matrix.mulVec_smul, smul_add]
    · simp [Matrix.mulVec_smul]

/-- Definitional expansion of `PaperLib.SpecialEuclidean.adjointEquiv`. -/
theorem adjointEquiv_def (T : Group3) (ξ : Twist3) :
    adjointEquiv T ξ =
      ⟨T.rot.1 *ᵥ ξ.linear + T.trans ⨯₃ (T.rot.1 *ᵥ ξ.angular), T.rot.1 *ᵥ ξ.angular⟩ := rfl

/-- Linear component of `adjointEquiv T ξ`. -/
@[simp, grind =]
theorem adjointEquiv_linear (T : Group3) (ξ : Twist3) :
    (adjointEquiv T ξ).linear = T.rot.1 *ᵥ ξ.linear + T.trans ⨯₃ (T.rot.1 *ᵥ ξ.angular) := rfl

/-- Angular component of `adjointEquiv T ξ`. -/
@[simp, grind =]
theorem adjointEquiv_angular (T : Group3) (ξ : Twist3) :
    (adjointEquiv T ξ).angular = T.rot.1 *ᵥ ξ.angular := rfl

/-- Linear component of `(adjointEquiv T).symm ξ`. -/
@[simp, grind =]
theorem adjointEquiv_symm_linear (T : Group3) (ξ : Twist3) :
    ((adjointEquiv T).symm ξ).linear = T.rot.1ᵀ *ᵥ (ξ.linear - T.trans ⨯₃ ξ.angular) := rfl

/-- Angular component of `(adjointEquiv T).symm ξ`. -/
@[simp, grind =]
theorem adjointEquiv_symm_angular (T : Group3) (ξ : Twist3) :
    ((adjointEquiv T).symm ξ).angular = T.rot.1ᵀ *ᵥ ξ.angular := rfl

/-- **Homogeneous conjugation identity**:
`toHomMatrix T * ξ.hat * (toHomMatrix T)⁻¹ = (adjointEquiv T ξ).hat`. -/
theorem toHomMatrix_mul_hat_mul_inv (T : Group3) (ξ : Twist3) :
    toHomMatrix T * ξ.hat * (toHomMatrix T)⁻¹ = (adjointEquiv T ξ).hat := by
  rw [← toHomMatrix_inv]
  have hconj := Dynamics.crossProductMatrix_conj_of_mem_specialOrthogonalGroup T.rot.2 ξ.angular
  have hcol :
      -(T.rot.1 * TauCeti.crossProductMatrix ℝ ξ.angular * T.rot.1ᵀ) *ᵥ T.trans +
        T.rot.1 *ᵥ ξ.linear =
      T.rot.1 *ᵥ ξ.linear + T.trans ⨯₃ (T.rot.1 *ᵥ ξ.angular) := by
    rw [hconj, Matrix.neg_mulVec, TauCeti.crossProductMatrix_mulVec,
      ← cross_anticomm T.trans (T.rot.1 *ᵥ ξ.angular), neg_neg, add_comm]
  ext i j
  simp_rw [Matrix.mul_apply, sum_fin_four]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp [j'.isLt]
  · simp only [i'.isLt, ↓reduceDIte, toHomMatrix_apply, Twist3.hat_apply, Fin.val_castSucc,
      Fin.is_lt, Fin.val_last, lt_self_iff_false, ite_false, mul_zero, add_zero, mul_one,
      inv_trans, Fin.eta]
    have hs1 : (∑ x : Fin 3,
        (∑ y : Fin 3, T.rot.1 i' y * TauCeti.crossProductMatrix ℝ ξ.angular y x) *
          (-(T.rot.1ᵀ *ᵥ T.trans)) x) =
        (-(T.rot.1 * TauCeti.crossProductMatrix ℝ ξ.angular * T.rot.1ᵀ) *ᵥ T.trans) i' := by
      simp only [← Matrix.mul_apply]
      change ((T.rot.1 * TauCeti.crossProductMatrix ℝ ξ.angular) *ᵥ (-(T.rot.1ᵀ *ᵥ T.trans))) i' = _
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.neg_mulVec]
    have hs2 : (∑ x : Fin 3, T.rot.1 i' x * ξ.linear x) = (T.rot.1 *ᵥ ξ.linear) i' := rfl
    rw [hs1, hs2, ← Pi.add_apply, hcol]
    rfl
  · simp only [i'.isLt, j'.isLt, ↓reduceDIte, toHomMatrix_apply, Twist3.hat_apply,
      Fin.val_castSucc, Fin.is_lt, Fin.val_last, lt_self_iff_false, ite_true, mul_zero,
      add_zero, rot_inv_coe, Fin.eta]
    have hval : (∑ x : Fin 3,
        (∑ y : Fin 3, T.rot.1 i' y * TauCeti.crossProductMatrix ℝ ξ.angular y x) *
          T.rot.1ᵀ x j') =
        (T.rot.1 * TauCeti.crossProductMatrix ℝ ξ.angular * T.rot.1ᵀ) i' j' := by
      simp only [← Matrix.mul_apply]
    rw [hval, hconj]
    rfl

/-- Adjoint action of the identity `1 : Group3` is the identity on `Twist3`. -/
@[simp, grind =]
theorem adjointEquiv_one (ξ : Twist3) : adjointEquiv 1 ξ = ξ := by
  ext <;> simp

/-- Multiplicativity of the adjoint action:
`adjointEquiv (T₁ * T₂) ξ = adjointEquiv T₁ (adjointEquiv T₂ ξ)`. -/
theorem adjointEquiv_mul (T₁ T₂ : Group3) (ξ : Twist3) :
    adjointEquiv (T₁ * T₂) ξ = adjointEquiv T₁ (adjointEquiv T₂ ξ) := by
  apply Twist3.hat_injective
  rw [← toHomMatrix_mul_hat_mul_inv, ← toHomMatrix_mul_hat_mul_inv, ← toHomMatrix_mul_hat_mul_inv,
    toHomMatrix_mul, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]

/-- Inverse of `adjointEquiv T` equals `adjointEquiv T⁻¹`. -/
@[simp, grind =]
theorem adjointEquiv_symm_eq (T : Group3) : (adjointEquiv T).symm = adjointEquiv T⁻¹ := by
  apply LinearEquiv.ext
  intro ξ
  have hcross := Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup
    (Dynamics.transpose_mem_specialOrthogonalGroup T.rot.2) T.trans ξ.angular
  ext1
  · simp only [adjointEquiv_symm_linear, adjointEquiv_linear, inv_rot, val_inv_specialOrthogonal,
      inv_trans]
    rw [Matrix.mulVec_sub, ← hcross, LinearMap.map_neg₂, ← sub_eq_add_neg]
  · simp [adjointEquiv_symm_angular]

/-- `adjointEquiv T` preserves the Lie bracket on `Twist3`. -/
theorem adjointEquiv_lie (T : Group3) (ξ₁ ξ₂ : Twist3) :
    adjointEquiv T ⁅ξ₁, ξ₂⁆ = ⁅adjointEquiv T ξ₁, adjointEquiv T ξ₂⁆ := by
  apply Twist3.hat_injective
  rw [Twist3.hat_lie, ← toHomMatrix_mul_hat_mul_inv, ← toHomMatrix_mul_hat_mul_inv,
    ← toHomMatrix_mul_hat_mul_inv, Twist3.hat_lie]
  have hinv : (toHomMatrix T)⁻¹ * toHomMatrix T = 1 := by
    rw [← toHomMatrix_inv, ← toHomMatrix_mul, inv_mul_cancel, toHomMatrix_one]
  calc
    toHomMatrix T * (ξ₁.hat * ξ₂.hat - ξ₂.hat * ξ₁.hat) * (toHomMatrix T)⁻¹
        = toHomMatrix T * ξ₁.hat * ((toHomMatrix T)⁻¹ * toHomMatrix T) * ξ₂.hat *
            (toHomMatrix T)⁻¹ -
          toHomMatrix T * ξ₂.hat * ((toHomMatrix T)⁻¹ * toHomMatrix T) * ξ₁.hat *
            (toHomMatrix T)⁻¹ := by
      rw [hinv]; noncomm_ring
    _ = (toHomMatrix T * ξ₁.hat * (toHomMatrix T)⁻¹) *
            (toHomMatrix T * ξ₂.hat * (toHomMatrix T)⁻¹) -
          (toHomMatrix T * ξ₂.hat * (toHomMatrix T)⁻¹) *
            (toHomMatrix T * ξ₁.hat * (toHomMatrix T)⁻¹) := by
      simp only [Matrix.mul_assoc]

/-- Adjoint representation homomorphism `Group3 →* (Twist3 →ₗ[ℝ] Twist3)`. -/
@[expose]
def adjointHom : Group3 →* (Twist3 →ₗ[ℝ] Twist3) where
  toFun T := (adjointEquiv T).toLinearMap
  map_one' := LinearMap.ext adjointEquiv_one
  map_mul' T₁ T₂ := LinearMap.ext (adjointEquiv_mul T₁ T₂)

/-- Definitional expansion of `PaperLib.SpecialEuclidean.adjointHom`. -/
theorem adjointHom_def (T : Group3) :
    adjointHom T = (adjointEquiv T).toLinearMap := rfl

/-- Evaluation of `PaperLib.SpecialEuclidean.adjointHom`. -/
@[simp, grind =]
theorem adjointHom_apply (T : Group3) (ξ : Twist3) :
    adjointHom T ξ = adjointEquiv T ξ := rfl

/-! ### 5. Unit-quaternion representation of `SE(3)` -/

/-- Construct an element of `PaperLib.SpecialEuclidean.Group3` from a unit quaternion
`q : unitary ℍ[ℝ]` and a translation vector `p : Fin 3 → ℝ` via `Quaternion.toSO3Hom`. -/
@[expose]
def ofUnitaryQuaternion (q : unitary ℍ[ℝ]) (p : Fin 3 → ℝ) : Group3 :=
  ⟨Quaternion.toSO3Hom q, p⟩

/-- Definitional expansion of `PaperLib.SpecialEuclidean.ofUnitaryQuaternion`. -/
theorem ofUnitaryQuaternion_def (q : unitary ℍ[ℝ]) (p : Fin 3 → ℝ) :
    ofUnitaryQuaternion q p = ⟨Quaternion.toSO3Hom q, p⟩ := rfl

/-- Rotation component of `ofUnitaryQuaternion q p`. -/
@[simp, grind =]
theorem ofUnitaryQuaternion_rot (q : unitary ℍ[ℝ]) (p : Fin 3 → ℝ) :
    (ofUnitaryQuaternion q p).rot = Quaternion.toSO3Hom q := rfl

/-- Translation component of `ofUnitaryQuaternion q p`. -/
@[simp, grind =]
theorem ofUnitaryQuaternion_trans (q : unitary ℍ[ℝ]) (p : Fin 3 → ℝ) :
    (ofUnitaryQuaternion q p).trans = p := rfl

/-- Composition of two unit-quaternion rigid motions in `Group3`. -/
theorem ofUnitaryQuaternion_mul (q₁ q₂ : unitary ℍ[ℝ]) (p₁ p₂ : Fin 3 → ℝ) :
    ofUnitaryQuaternion q₁ p₁ * ofUnitaryQuaternion q₂ p₂ =
      ofUnitaryQuaternion (q₁ * q₂) (p₁ + Quaternion.rotMatrix q₁.1 *ᵥ p₂) := by
  ext
  · simp [map_mul]
  · simp [Quaternion.toSO3Hom_val]

/-- Antipodal invariance of `PaperLib.SpecialEuclidean.ofUnitaryQuaternion`:
`ofUnitaryQuaternion (-q) p = ofUnitaryQuaternion q p`. -/
@[simp, grind =]
theorem ofUnitaryQuaternion_neg (q : unitary ℍ[ℝ]) (p : Fin 3 → ℝ) :
    ofUnitaryQuaternion (-q) p = ofUnitaryQuaternion q p := by
  ext
  · simp [Quaternion.toSO3Hom_val, Unitary.coe_neg]
  · rfl

/-- Exact two-to-one fiber characterization of `PaperLib.SpecialEuclidean.ofUnitaryQuaternion`. -/
theorem ofUnitaryQuaternion_eq_iff (q₁ q₂ : unitary ℍ[ℝ]) (p₁ p₂ : Fin 3 → ℝ) :
    ofUnitaryQuaternion q₁ p₁ = ofUnitaryQuaternion q₂ p₂ ↔
      (q₁ = q₂ ∨ q₁ = -q₂) ∧ p₁ = p₂ := by
  rw [ofUnitaryQuaternion_def, ofUnitaryQuaternion_def, Group3.ext_iff,
    Quaternion.toSO3Hom_eq_iff]

/-! ### 6. Positive and negative algebraic witnesses -/

/-- Positive screw composition and rigid action witness: composing two `180°` half-turn screw
motions about the `x`- and `y`-axes with translations `(1, 0, 0)` and `(0, 2, 0)` yields a
`180°` screw motion about the `z`-axis with translation `(1, -2, 0)`, acting on `(1, 1, 1)` to
produce `(0, -3, 1)` while preserving squared Euclidean distance to the origin. -/
private theorem screw_composition_witness :
    let q₁ : unitary ℍ[ℝ] := ⟨⟨0, 1, 0, 0⟩, by
      rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_def']; norm_num⟩
    let q₂ : unitary ℍ[ℝ] := ⟨⟨0, 0, 1, 0⟩, by
      rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_def']; norm_num⟩
    let T₁ := ofUnitaryQuaternion q₁ ![1, 0, 0]
    let T₂ := ofUnitaryQuaternion q₂ ![0, 2, 0]
    (T₁ * T₂).trans = ![1, -2, 0] ∧
      (T₁ * T₂) • (![1, 1, 1] : Fin 3 → ℝ) = ![0, -3, 1] ∧
      ((T₁ * T₂) • (![1, 1, 1] : Fin 3 → ℝ) - (T₁ * T₂) • (0 : Fin 3 → ℝ)) ⬝ᵥ
        ((T₁ * T₂) • (![1, 1, 1] : Fin 3 → ℝ) - (T₁ * T₂) • (0 : Fin 3 → ℝ)) = 3 := by
  intro q₁ q₂ T₁ T₂
  have hq₁ : q₁.1 = ⟨0, 1, 0, 0⟩ := rfl
  have hq₂ : q₂.1 = ⟨0, 0, 1, 0⟩ := rfl
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp [T₁, T₂, hq₁, Quaternion.toSO3Hom_val, Quaternion.rotMatrix_def,
        Matrix.vecHead, Matrix.vecTail]
  · ext i
    fin_cases i
    · simp [T₁, T₂, hq₁, hq₂, smul_def, Quaternion.toSO3Hom_val, Quaternion.rotMatrix_def,
        Matrix.vecHead, Matrix.vecTail]
    · simp [T₁, T₂, hq₁, hq₂, smul_def, Quaternion.toSO3Hom_val, Quaternion.rotMatrix_def,
        Matrix.vecHead, Matrix.vecTail]
      norm_num
    · simp [T₁, T₂, hq₁, hq₂, smul_def, Quaternion.toSO3Hom_val, Quaternion.rotMatrix_def,
        Matrix.vecHead, Matrix.vecTail]
  · rw [dotProduct_sub_smul_self]
    simp only [dotProduct, Fin.sum_univ_three]
    norm_num

/-- Non-commutativity witness in `Group3`: `T₁ * T₂ ≠ T₂ * T₁`. -/
private theorem group3_noncomm_witness :
    let q₁ : unitary ℍ[ℝ] := ⟨⟨0, 1, 0, 0⟩, by
      rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_def']; norm_num⟩
    let q₂ : unitary ℍ[ℝ] := ⟨⟨0, 0, 1, 0⟩, by
      rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_def']; norm_num⟩
    let T₁ := ofUnitaryQuaternion q₁ ![1, 0, 0]
    let T₂ := ofUnitaryQuaternion q₂ ![0, 2, 0]
    T₁ * T₂ ≠ T₂ * T₁ := by
  intro q₁ q₂ T₁ T₂ h
  have hq₁ : q₁.1 = ⟨0, 1, 0, 0⟩ := rfl
  have hq₂ : q₂.1 = ⟨0, 0, 1, 0⟩ := rfl
  have ht := congrFun (congrArg Group3.trans h) 0
  simp [T₁, T₂, hq₁, hq₂, Quaternion.toSO3Hom_val, Quaternion.rotMatrix_def,
    Matrix.vecHead, Matrix.vecTail] at ht
  norm_num at ht

/-- Non-commutativity witness in the Lie algebra `Twist3`: for `ξ₁ = ⟨![1, 0, 0], ![1, 0, 0]⟩`
and `ξ₂ = ⟨![0, 1, 0], ![0, 1, 0]⟩`, `⁅ξ₁, ξ₂⁆ = ⟨![0, 0, 2], ![0, 0, 1]⟩ ≠ ⁅ξ₂, ξ₁⁆`. -/
private theorem twist3_lie_noncomm_witness :
    let ξ₁ : Twist3 := ⟨![1, 0, 0], ![1, 0, 0]⟩
    let ξ₂ : Twist3 := ⟨![0, 1, 0], ![0, 1, 0]⟩
    ⁅ξ₁, ξ₂⁆ = ⟨![0, 0, 2], ![0, 0, 1]⟩ ∧ ⁅ξ₁, ξ₂⁆ ≠ ⁅ξ₂, ξ₁⁆ := by
  intro ξ₁ ξ₂
  have h12 : ⁅ξ₁, ξ₂⁆ = ⟨![0, 0, 2], ![0, 0, 1]⟩ := by
    ext1
    · ext i
      fin_cases i
      · simp [ξ₁, ξ₂]
      · simp [ξ₁, ξ₂]
      · simp [ξ₁, ξ₂]; norm_num
    · ext i; fin_cases i <;> simp [ξ₁, ξ₂]
  refine ⟨h12, fun h ↦ ?_⟩
  have h2 := congrFun (congrArg Twist3.angular h) 2
  rw [h12] at h2
  simp [ξ₁, ξ₂] at h2
  norm_num at h2

/-- Double-cover collision witness: `-q ≠ q`, yet both map to the same element of `Group3` under
`ofUnitaryQuaternion`. -/
private theorem ofUnitaryQuaternion_double_cover_witness :
    let q : unitary ℍ[ℝ] := ⟨⟨0, 1, 0, 0⟩, by
      rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_def']; norm_num⟩
    (-q ≠ q) ∧ ofUnitaryQuaternion (-q) ![1, 2, 3] = ofUnitaryQuaternion q ![1, 2, 3] := by
  intro q
  have hq : q.1 = ⟨0, 1, 0, 0⟩ := rfl
  refine ⟨fun h ↦ ?_, ofUnitaryQuaternion_neg q ![1, 2, 3]⟩
  have him := congrArg (fun u : unitary ℍ[ℝ] ↦ u.1.imI) h
  simp [Unitary.coe_neg, hq] at him
  norm_num at him

end PaperLib.SpecialEuclidean
