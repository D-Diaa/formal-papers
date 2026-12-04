module

public import PaperLib.Analysis.Fourier.FourierBessel
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SurfaceMeasure
public import PaperLib.Geometry.Integral.GeodesicXRayTransform.FourierSlice

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# ZYZ Euler Angles, 3D Fourier Slice Theorem, and Degree-1 Wigner Rotation Law

Develops active ZYZ Euler-angle rotations in $SO(3)$, the three-dimensional physics-normalized
Fourier transform and equatorial X-ray slice theorem, $SO(3)$-invariance and spherical-coordinate
integration of the surface inner product on $\mathbb{S}^2$, and the exact degree-$1$ Wigner
small-$d$ matrix and Cartesian spherical-harmonic rotation law.

## Main declarations

* **ZYZ Euler rotations in $SO(3)$** (`namespace Matrix.SpecialOrthogonalGroup`):
  `rotZ`, `rotY`, `eulerZYZ`, `rotZ_zero`, `rotZ_add`, `rotZ_inv`, `rotY_zero`, `rotY_add`,
  `rotY_inv`, `eulerZYZ_zero`, `eulerZYZ_inv`, `coe_actSphere_eulerZYZ_northPole`,
  `continuous_rotZ`, `continuous_rotY`, `continuous_eulerZYZ`,
  `rotZ_mul_rotY_ne_rotY_mul_rotZ`.
* **3D Fourier slice and Parseval theorems** (`namespace MeasureTheory`):
  `equatorialEmbed`, `fourierPhys3D`, `xrayProjZ`,
  `fourierPhys3D_comp_linearIsometryEquiv`, `fourierPhys3D_eq_two_pi_rpow_mul_bochnerFourier`,
  `integral_star_mul_fourierPhys3D_eq`, `integral_norm_sq_fourierPhys3D_eq`,
  `integrable_xrayProjZ`, `fourierPhys2D_xrayProjZ`,
  `fourierPhys2D_xrayProjZ_comp_so3_inv`, `toLinearIsometryEquiv_rotZ_equatorialEmbed`.
* **$\mathbb{S}^2$ surface inner product and degree-1 Wigner rotation law**
  (`namespace SphericalHarmonic`):
  `measurePreserving_actSphere_toSphere`, `integral_actSphere_toSphere`,
  `integral_toSphere_fin_three_mul_star_eq_sphericalInner`, `wignerSmallDOne`,
  `wignerSmallDOne_def`, `wignerSmallDOne_neg_one_neg_one`, `wignerSmallDOne_neg_one_zero`,
  `wignerSmallDOne_neg_one_one`, `wignerSmallDOne_zero_neg_one`, `wignerSmallDOne_zero_zero`,
  `wignerSmallDOne_zero_one`, `wignerSmallDOne_one_neg_one`, `wignerSmallDOne_one_zero`,
  `wignerSmallDOne_one_one`, `wignerSmallDOne_eq_zero_of_one_lt_abs_left`,
  `wignerSmallDOne_eq_zero_of_one_lt_abs_right`, `wignerSmallDOne_neg_swap`, `cartSphHarmOne`,
  `cartSphHarmOne_def`, `cartSphHarmOne_one`, `cartSphHarmOne_zero`, `cartSphHarmOne_neg_one`,
  `cartSphHarmOne_eq_zero_of_one_lt_abs`, `continuous_cartSphHarmOne`,
  `cartSphHarmOne_sphereParam_colatitude`, `integral_cartSphHarmOne_toSphere`,
  `cartSphHarmOne_toLinearIsometryEquiv_eulerZYZ_inv`, `integral_cartSphHarmOne_comp_eulerZYZ_inv`.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ComplexConjugate InnerProductSpace Matrix Real

/-! ### Section 1: ZYZ Euler rotations in SO(3) -/

namespace Matrix.SpecialOrthogonalGroup

/-- Rotation $R_z(\alpha) \in SO(3)$ about the third coordinate axis by angle $\alpha$. -/
def rotZ (α : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  stabilizerEmb (by norm_num : 2 ≤ 3) (so2Rotation α)

/-- Definitional characterization of `rotZ`. -/
theorem rotZ_def (α : ℝ) :
    rotZ α = stabilizerEmb (by norm_num : 2 ≤ 3) (so2Rotation α) := by rfl

/-- Explicit $3 \times 3$ matrix of `rotZ α`. -/
theorem coe_rotZ (α : ℝ) :
    (rotZ α : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![Real.cos α, -Real.sin α, 0],
        ![Real.sin α, Real.cos α, 0],
        ![0, 0, 1]] := by
  ext i j
  rw [rotZ_def, stabilizerEmb_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `rotZ 0 = 1` in $SO(3)$. -/
@[simp, grind =]
theorem rotZ_zero : rotZ 0 = 1 := by
  rw [rotZ_def, so2Rotation_zero, map_one]

/-- Angle addition law `rotZ (α₁ + α₂) = rotZ α₁ * rotZ α₂`. -/
theorem rotZ_add (α₁ α₂ : ℝ) : rotZ (α₁ + α₂) = rotZ α₁ * rotZ α₂ := by
  rw [rotZ_def, rotZ_def, rotZ_def, so2Rotation_add, map_mul]

/-- Inverse of `rotZ α` is `rotZ (-α)`. -/
@[grind =]
theorem rotZ_inv (α : ℝ) : (rotZ α)⁻¹ = rotZ (-α) := by
  rw [rotZ_def, rotZ_def, ← map_inv, ← so2Rotation_neg]

/-- Continuity of `α ↦ rotZ α`. -/
@[continuity, fun_prop]
theorem continuous_rotZ : Continuous rotZ := by
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  simp only [Function.comp_apply, coe_rotZ]
  fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop

/-- Rotation $R_y(\beta) \in SO(3)$ about the second coordinate axis by angle $\beta$. -/
def rotY (β : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of ![![Real.cos β, 0, Real.sin β],
    ![0, 1, 0],
    ![-Real.sin β, 0, Real.cos β]], by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp <;>
        linarith [Real.cos_sq_add_sin_sq β]
    · rw [Matrix.det_fin_three]
      simp
      linear_combination Real.cos_sq_add_sin_sq β⟩

/-- Explicit $3 \times 3$ matrix of `rotY β`. -/
theorem coe_rotY (β : ℝ) :
    (rotY β : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![Real.cos β, 0, Real.sin β],
        ![0, 1, 0],
        ![-Real.sin β, 0, Real.cos β]] := by
  rfl

/-- `rotY 0 = 1` in $SO(3)$. -/
@[simp, grind =]
theorem rotY_zero : rotY 0 = 1 := by
  ext i j
  rw [coe_rotY]
  fin_cases i <;> fin_cases j <;> simp

/-- Angle addition law `rotY (β₁ + β₂) = rotY β₁ * rotY β₂`. -/
theorem rotY_add (β₁ β₂ : ℝ) : rotY (β₁ + β₂) = rotY β₁ * rotY β₂ := by
  ext i j
  rw [coe_rotY, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, coe_rotY, coe_rotY]
  fin_cases i <;> fin_cases j <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Inverse of `rotY β` is `rotY (-β)`. -/
@[grind =]
theorem rotY_inv (β : ℝ) : (rotY β)⁻¹ = rotY (-β) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← rotY_add, add_neg_cancel, rotY_zero]

/-- Continuity of `β ↦ rotY β`. -/
@[continuity, fun_prop]
theorem continuous_rotY : Continuous rotY := by
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  simp only [Function.comp_apply, coe_rotY]
  fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop

/-- Active ZYZ Euler rotation $R(\alpha, \beta, \gamma) = R_z(\alpha) R_y(\beta) R_z(\gamma) \in
SO(3)$. -/
def eulerZYZ (α β γ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rotZ α * rotY β * rotZ γ

/-- Definitional unfolding of `eulerZYZ`. -/
theorem eulerZYZ_def (α β γ : ℝ) :
    eulerZYZ α β γ = rotZ α * rotY β * rotZ γ := by rfl

/-- `eulerZYZ 0 0 0 = 1`. -/
@[simp, grind =]
theorem eulerZYZ_zero : eulerZYZ 0 0 0 = 1 := by
  simp [eulerZYZ_def]

/-- Reversed-order Euler inversion: `R(α, β, γ)⁻¹ = R(-γ, -β, -α)`. -/
@[grind =]
theorem eulerZYZ_inv (α β γ : ℝ) :
    (eulerZYZ α β γ)⁻¹ = eulerZYZ (-γ) (-β) (-α) := by
  rw [eulerZYZ_def, eulerZYZ_def]
  rw [mul_assoc (rotZ α) (rotY β) (rotZ γ)]
  have h1 : (rotZ α * (rotY β * rotZ γ))⁻¹ = (rotY β * rotZ γ)⁻¹ * (rotZ α)⁻¹ := by
    exact _root_.mul_inv_rev (rotZ α) (rotY β * rotZ γ)
  have h2 : (rotY β * rotZ γ)⁻¹ = (rotZ γ)⁻¹ * (rotY β)⁻¹ := by
    exact _root_.mul_inv_rev (rotY β) (rotZ γ)
  rw [h1, h2, rotZ_inv, rotY_inv, rotZ_inv]

/-- Continuity of `(α, β, γ) ↦ eulerZYZ α β γ`. -/
@[continuity, fun_prop]
theorem continuous_eulerZYZ :
    Continuous fun p : ℝ × ℝ × ℝ ↦ eulerZYZ p.1 p.2.1 p.2.2 := by
  simp only [eulerZYZ_def]
  exact ((continuous_rotZ.comp continuous_fst).mul
    (continuous_rotY.comp (continuous_fst.comp continuous_snd))).mul
    (continuous_rotZ.comp (continuous_snd.comp continuous_snd))

/-- Coordinate action of `rotZ ω` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem toLinearIsometryEquiv_rotZ_apply (ω : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    toLinearIsometryEquiv (rotZ ω) x =
      WithLp.toLp 2 ![Real.cos ω * x 0 - Real.sin ω * x 1,
        Real.sin ω * x 0 + Real.cos ω * x 1, x 2] := by
  ext i
  rw [toLinearIsometryEquiv_apply_ofLp, Fin.sum_univ_three, coe_rotZ]
  fin_cases i <;> simp; ring

/-- Coordinate action of `rotY β` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem toLinearIsometryEquiv_rotY_apply (β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    toLinearIsometryEquiv (rotY β) x =
      WithLp.toLp 2 ![Real.cos β * x 0 + Real.sin β * x 2, x 1,
        -Real.sin β * x 0 + Real.cos β * x 2] := by
  ext i
  rw [toLinearIsometryEquiv_apply_ofLp, Fin.sum_univ_three, coe_rotY]
  fin_cases i <;> simp

/-- North-pole orbit under ZYZ Euler rotations:
`R(α, β, γ) e₃ = (sin β cos α, sin β sin α, cos β)`, independent of `γ`. -/
theorem coe_actSphere_eulerZYZ_northPole (α β γ : ℝ) :
    (actSphere (eulerZYZ α β γ) (northPole 3) : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![Real.sin β * Real.cos α, Real.sin β * Real.sin α, Real.cos β] := by
  rw [coe_actSphere, eulerZYZ_def, map_mul, map_mul]
  change toLinearIsometryEquiv (rotZ α)
      (toLinearIsometryEquiv (rotY β)
        (toLinearIsometryEquiv (rotZ γ) (northPole 3 : EuclideanSpace ℝ (Fin 3)))) = _
  have h1 : toLinearIsometryEquiv (rotZ γ) (northPole 3 : EuclideanSpace ℝ (Fin 3)) =
      (northPole 3 : EuclideanSpace ℝ (Fin 3)) := by
    rw [toLinearIsometryEquiv_rotZ_apply]
    ext i
    fin_cases i <;> simp
  rw [h1]
  have h2 : toLinearIsometryEquiv (rotY β) (northPole 3 : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![Real.sin β, 0, Real.cos β] := by
    rw [toLinearIsometryEquiv_rotY_apply]
    ext i
    fin_cases i <;> simp
  rw [h2, toLinearIsometryEquiv_rotZ_apply]
  ext i
  fin_cases i <;> simp <;> ring

/-- Non-commutativity of elementary axis rotations in $SO(3)$:
`rotZ (π / 2) * rotY (π / 2) ≠ rotY (π / 2) * rotZ (π / 2)`. -/
theorem rotZ_mul_rotY_ne_rotY_mul_rotZ :
    rotZ (π / 2) * rotY (π / 2) ≠ rotY (π / 2) * rotZ (π / 2) := by
  intro h
  have hent := congrArg (fun g : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
    (g : Matrix (Fin 3) (Fin 3) ℝ) 0 2) h
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_three, Fin.sum_univ_three, coe_rotZ, coe_rotY] at hent
  norm_num [Matrix.of_apply] at hent

end Matrix.SpecialOrthogonalGroup

/-! ### Section 2: Equatorial embedding and 3D Fourier slice theorem -/

namespace MeasureTheory

/-- Isometric equatorial embedding `(y₁, y₂) ↦ (y₁, y₂, 0)` from `ℝ²` into `ℝ³`. -/
def equatorialEmbed : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearMap :=
    { toFun := fun y ↦ WithLp.toLp 2 ![y 0, y 1, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    simp

/-- Entrywise evaluation of `equatorialEmbed`. -/
@[simp, grind =]
theorem equatorialEmbed_apply (y : EuclideanSpace ℝ (Fin 2)) :
    equatorialEmbed y = WithLp.toLp 2 ![y 0, y 1, 0] := by rfl

/-- Continuity of `equatorialEmbed`. -/
@[continuity, fun_prop]
theorem continuous_equatorialEmbed : Continuous equatorialEmbed :=
  equatorialEmbed.continuous

/-- Inner product with `equatorialEmbed` drops the third coordinate. -/
theorem inner_equatorialEmbed_add_smul_northPole (y ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ⟪equatorialEmbed y + t • (Matrix.SpecialOrthogonalGroup.northPole 3 :
      EuclideanSpace ℝ (Fin 3)), equatorialEmbed ξ⟫_ℝ = ⟪y, ξ⟫_ℝ := by
  rw [inner_add_left, real_inner_smul_left,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, dotProduct,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [Matrix.SpecialOrthogonalGroup.coe_northPole_apply]

/-- Equatorial $SO(2)$ intertwining: `R_z(γ) (equatorialEmbed y) = equatorialEmbed (R_2(γ) y)`. -/
theorem toLinearIsometryEquiv_rotZ_equatorialEmbed (γ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
        (Matrix.SpecialOrthogonalGroup.rotZ γ) (equatorialEmbed y) =
      equatorialEmbed (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
        (Matrix.SpecialOrthogonalGroup.so2Rotation γ) y) := by
  rw [Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_rotZ_apply]
  ext i
  fin_cases i
  · change (WithLp.toLp 2 ![Real.cos γ * (equatorialEmbed y) 0 -
        Real.sin γ * (equatorialEmbed y) 1,
        Real.sin γ * (equatorialEmbed y) 0 + Real.cos γ * (equatorialEmbed y) 1,
        (equatorialEmbed y) 2]).ofLp 0 =
      (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
        (Matrix.SpecialOrthogonalGroup.so2Rotation γ) y).ofLp 0
    rw [Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply_ofLp, Fin.sum_univ_two,
      Matrix.SpecialOrthogonalGroup.coe_so2Rotation]
    simp; ring
  · change (WithLp.toLp 2 ![Real.cos γ * (equatorialEmbed y) 0 -
        Real.sin γ * (equatorialEmbed y) 1,
        Real.sin γ * (equatorialEmbed y) 0 + Real.cos γ * (equatorialEmbed y) 1,
        (equatorialEmbed y) 2]).ofLp 1 =
      (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
        (Matrix.SpecialOrthogonalGroup.so2Rotation γ) y).ofLp 1
    rw [Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply_ofLp, Fin.sum_univ_two,
      Matrix.SpecialOrthogonalGroup.coe_so2Rotation]
    simp
  · simp

/-- Physics-normalized 3D Fourier transform:
`fourierPhys3D F ξ = ∫ x : ℝ³, exp (-i ⟪x, ξ⟫) * F x`. -/
def fourierPhys3D (F : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin 3), Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * F x

/-- Definitional expansion of `fourierPhys3D`. -/
theorem fourierPhys3D_def (F : EuclideanSpace ℝ (Fin 3) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    fourierPhys3D F ξ =
      ∫ x : EuclideanSpace ℝ (Fin 3), Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * F x := by rfl

/-- Orthogonal equivariance of `fourierPhys3D`:
`fourierPhys3D (F ∘ U) ξ = fourierPhys3D F (U ξ)`. -/
theorem fourierPhys3D_comp_linearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (F : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    fourierPhys3D (F ∘ U) ξ = fourierPhys3D F (U ξ) := by
  rw [fourierPhys3D_def, fourierPhys3D_def]
  let g : EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun z ↦ Complex.exp (-Complex.I * (⟪z, U ξ⟫_ℝ : ℂ)) * F z
  have hrew : (fun x : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * (F ∘ U) x) = g ∘ U := by
    ext x
    simp only [g, Function.comp_apply, U.inner_map_map]
  rw [hrew]
  exact U.measurePreserving.integral_comp U.toHomeomorph.toMeasurableEquiv.measurableEmbedding g

/-- Exact scaling relation between `fourierPhys3D` and the unitary `bochnerFourier`:
`fourierPhys3D F ξ = (2π)^(3/2) * bochnerFourier F ξ`. -/
theorem fourierPhys3D_eq_two_pi_rpow_mul_bochnerFourier
    (F : EuclideanSpace ℝ (Fin 3) → ℂ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    fourierPhys3D F ξ = ((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) * bochnerFourier F ξ := by
  rw [fourierPhys3D_def, bochnerFourier_def]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpow : (2 * Real.pi) ^ ((3 : ℝ) / 2) * (2 * Real.pi) ^ (-(3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hpos, show (3 : ℝ) / 2 + -(3 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  rw [hfin, Nat.cast_ofNat, Complex.real_smul]
  have hmul : (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hpow, Complex.ofReal_one]
  calc
    ∫ x : EuclideanSpace ℝ (Fin 3), Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * F x
      = ((((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
          (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ)) *
          ∫ x : EuclideanSpace ℝ (Fin 3),
            Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * F x := by rw [hmul, one_mul]
    _ = (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
          ((((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
            ∫ x : EuclideanSpace ℝ (Fin 3),
              Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • F x) := by
          rw [mul_assoc]
          congr 2
          congr 1 with x
          rw [smul_eq_mul]
          congr 2; ring

/-- **3D Parseval inner-product identity** for `fourierPhys3D` on `L¹(ℝ³) ∩ L²(ℝ³)`. -/
theorem integral_star_mul_fourierPhys3D_eq {F G : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hF : Integrable F volume) (hF₂ : MemLp F 2 volume)
    (hG : Integrable G volume) (hG₂ : MemLp G 2 volume) :
    ∫ ξ : EuclideanSpace ℝ (Fin 3), star (fourierPhys3D F ξ) * fourierPhys3D G ξ =
      (2 * (Real.pi : ℂ)) ^ 3 * ∫ x : EuclideanSpace ℝ (Fin 3), star (F x) * G x := by
  have hpar := hF.integral_inner_bochnerFourier_eq hF₂ hG hG₂
  have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hsq : ((2 * Real.pi) ^ ((3 : ℝ) / 2)) ^ 2 = (2 * Real.pi) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
    norm_num
  have hlhs : (∫ ξ : EuclideanSpace ℝ (Fin 3), star (fourierPhys3D F ξ) * fourierPhys3D G ξ) =
      (2 * (Real.pi : ℂ)) ^ 3 *
        ∫ ξ : EuclideanSpace ℝ (Fin 3), ⟪bochnerFourier F ξ, bochnerFourier G ξ⟫_ℂ := by
    rw [← integral_const_mul]
    congr 1 with ξ
    rw [fourierPhys3D_eq_two_pi_rpow_mul_bochnerFourier,
      fourierPhys3D_eq_two_pi_rpow_mul_bochnerFourier, RCLike.inner_apply, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    have hcoeff : (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
        (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) = (2 * (Real.pi : ℂ)) ^ 3 := by
      rw [← Complex.ofReal_mul, ← sq, hsq]
      push_cast; rfl
    calc (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * (starRingEnd ℂ) (bochnerFourier F ξ) *
          ((((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * bochnerFourier G ξ)
        = ((((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
            (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) *
            (bochnerFourier G ξ * (starRingEnd ℂ) (bochnerFourier F ξ)) := by ring
      _ = (2 * (Real.pi : ℂ)) ^ 3 *
            (bochnerFourier G ξ * (starRingEnd ℂ) (bochnerFourier F ξ)) := by rw [hcoeff]
  rw [hlhs, hpar]
  congr 1
  congr 1 with x
  rw [RCLike.inner_apply, Complex.star_def]
  ring

/-- **3D Plancherel norm identity** for `fourierPhys3D` on `L¹(ℝ³) ∩ L²(ℝ³)`. -/
theorem integral_norm_sq_fourierPhys3D_eq {F : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hF : Integrable F volume) (hF₂ : MemLp F 2 volume) :
    ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖fourierPhys3D F ξ‖ ^ 2 =
      (2 * Real.pi) ^ 3 * ∫ x : EuclideanSpace ℝ (Fin 3), ‖F x‖ ^ 2 := by
  have hpl := hF.integral_norm_sq_bochnerFourier_eq hF₂
  have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hsq : ((2 * Real.pi) ^ ((3 : ℝ) / 2)) ^ 2 = (2 * Real.pi) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
    norm_num
  have hlhs : (∫ ξ : EuclideanSpace ℝ (Fin 3), ‖fourierPhys3D F ξ‖ ^ 2) =
      (2 * Real.pi) ^ 3 * ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖bochnerFourier F ξ‖ ^ 2 := by
    rw [← integral_const_mul]
    congr 1 with ξ
    rw [fourierPhys3D_eq_two_pi_rpow_mul_bochnerFourier, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), hsq]
  rw [hlhs, hpl]

/-- Vertical X-ray projection along `e₃`:
`xrayProjZ F y = ∫ t : ℝ, F (equatorialEmbed y + t • e₃)`. -/
def xrayProjZ (F : EuclideanSpace ℝ (Fin 3) → ℂ) (y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ t : ℝ, F (equatorialEmbed y + t • (Matrix.SpecialOrthogonalGroup.northPole 3 :
    EuclideanSpace ℝ (Fin 3)))

/-- Definitional expansion of `xrayProjZ`. -/
theorem xrayProjZ_def (F : EuclideanSpace ℝ (Fin 3) → ℂ) (y : EuclideanSpace ℝ (Fin 2)) :
    xrayProjZ F y =
      ∫ t : ℝ, F (equatorialEmbed y + t • (Matrix.SpecialOrthogonalGroup.northPole 3 :
        EuclideanSpace ℝ (Fin 3))) := by rfl

private noncomputable def equatorialEquivOrth :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ]
      (ℝ ∙ (Matrix.SpecialOrthogonalGroup.northPole 3 : EuclideanSpace ℝ (Fin 3)))ᗮ :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        { toFun := fun y ↦ ⟨equatorialEmbed y, by
            rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
              EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
            simp [Matrix.SpecialOrthogonalGroup.coe_northPole_apply]⟩
          map_add' := fun x y ↦ Subtype.ext (equatorialEmbed.map_add x y)
          map_smul' := fun c x ↦ Subtype.ext (equatorialEmbed.map_smul c x) }
      norm_map' := fun x ↦ equatorialEmbed.norm_map x }
    fun z ↦ ⟨WithLp.toLp 2 ![(z : EuclideanSpace ℝ (Fin 3)) 0,
        (z : EuclideanSpace ℝ (Fin 3)) 1], Subtype.ext <| by
      have hz2 : (z : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
        have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.2
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h
        simpa [Matrix.SpecialOrthogonalGroup.coe_northPole_apply] using h
      ext i
      fin_cases i <;> simp [hz2]⟩

private lemma xrayProjZ_eq_parallelXRayProj (F : EuclideanSpace ℝ (Fin 3) → ℂ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    xrayProjZ F y =
      PaperLib.Geometry.Integral.GeodesicXRayTransform.parallelXRayProj
        (Matrix.SpecialOrthogonalGroup.northPole 3 : EuclideanSpace ℝ (Fin 3)) F
        (equatorialEquivOrth y) := by
  rw [xrayProjZ_def, PaperLib.Geometry.Integral.GeodesicXRayTransform.parallelXRayProj_apply]
  rfl

/-- Fubini integrability of `xrayProjZ F` on `ℝ²` whenever `F ∈ L¹(ℝ³)`. -/
theorem integrable_xrayProjZ {F : EuclideanSpace ℝ (Fin 3) → ℂ} (hF : Integrable F volume) :
    Integrable (xrayProjZ F) volume := by
  have he₃ : ‖(Matrix.SpecialOrthogonalGroup.northPole 3 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simp
  have hp :=
    PaperLib.Geometry.Integral.GeodesicXRayTransform.integrable_parallelXRayProj he₃ hF
  have hcomp : xrayProjZ F =
      PaperLib.Geometry.Integral.GeodesicXRayTransform.parallelXRayProj
        (Matrix.SpecialOrthogonalGroup.northPole 3 : EuclideanSpace ℝ (Fin 3)) F ∘
        equatorialEquivOrth :=
    funext (xrayProjZ_eq_parallelXRayProj F)
  rw [hcomp]
  exact equatorialEquivOrth.measurePreserving.integrable_comp_emb
    equatorialEquivOrth.toHomeomorph.measurableEmbedding |>.mpr hp

/-- **3D equatorial Fourier slice theorem**:
`fourierPhys2D (xrayProjZ F) ξ = fourierPhys3D F (equatorialEmbed ξ)`. -/
theorem fourierPhys2D_xrayProjZ {F : EuclideanSpace ℝ (Fin 3) → ℂ} (hF : Integrable F volume)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierPhys2D (xrayProjZ F) ξ = fourierPhys3D F (equatorialEmbed ξ) := by
  let e₃ : EuclideanSpace ℝ (Fin 3) := Matrix.SpecialOrthogonalGroup.northPole 3
  have he₃ : ‖e₃‖ = 1 := by simp [e₃]
  let g : EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun x ↦ Complex.exp (-Complex.I * (⟪x, equatorialEmbed ξ⟫_ℝ : ℂ)) * F x
  have hg : Integrable g volume := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (-Complex.I * (⟪x, equatorialEmbed ξ⟫_ℝ : ℂ)) := by fun_prop
    refine Integrable.bdd_mul (c := 1) hF hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [show -Complex.I * (⟪x, equatorialEmbed ξ⟫_ℝ : ℂ) =
        ((-⟪x, equatorialEmbed ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hpar := PaperLib.Geometry.Integral.GeodesicXRayTransform.integral_parallelXRayProj he₃ hg
  have hmp : MeasurePreserving equatorialEquivOrth volume volume :=
    equatorialEquivOrth.measurePreserving
  have htr :
      (∫ z : (ℝ ∙ e₃)ᗮ,
        PaperLib.Geometry.Integral.GeodesicXRayTransform.parallelXRayProj e₃ g z) =
      ∫ y : EuclideanSpace ℝ (Fin 2),
        PaperLib.Geometry.Integral.GeodesicXRayTransform.parallelXRayProj
          e₃ g (equatorialEquivOrth y) := by
    simpa only [Function.comp_apply] using
      (hmp.integral_comp equatorialEquivOrth.toHomeomorph.measurableEmbedding
        (PaperLib.Geometry.Integral.GeodesicXRayTransform.parallelXRayProj e₃ g)).symm
  rw [fourierPhys2D_def, fourierPhys3D_def]
  change _ = ∫ x : EuclideanSpace ℝ (Fin 3), g x
  rw [← hpar, htr]
  congr 1 with y
  rw [PaperLib.Geometry.Integral.GeodesicXRayTransform.parallelXRayProj_apply]
  have heq : (fun t : ℝ ↦ g ((equatorialEquivOrth y : EuclideanSpace ℝ (Fin 3)) + t • e₃)) =
      fun t : ℝ ↦ Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) *
        F (equatorialEmbed y + t • e₃) := by
    ext t
    simp only [g]
    have hcoe : (equatorialEquivOrth y : EuclideanSpace ℝ (Fin 3)) = equatorialEmbed y := rfl
    rw [hcoe, inner_equatorialEmbed_add_smul_northPole]
  rw [heq, integral_const_mul, xrayProjZ_def]

/-- **Rotated 3D Fourier slice theorem**: for `R ∈ SO(3)` and `F ∈ L¹(ℝ³)`,
`fourierPhys2D (xrayProjZ (x ↦ F (R⁻¹ x))) ξ = fourierPhys3D F (R⁻¹ (equatorialEmbed ξ))`. -/
theorem fourierPhys2D_xrayProjZ_comp_so3_inv
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {F : EuclideanSpace ℝ (Fin 3) → ℂ} (hF : Integrable F volume)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierPhys2D (xrayProjZ (fun x ↦ F (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
        R⁻¹ x))) ξ =
      fourierPhys3D F (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv R⁻¹
        (equatorialEmbed ξ)) := by
  let U := Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv R⁻¹
  have hFU : Integrable (F ∘ U) volume :=
    U.measurePreserving.integrable_comp_emb U.toHomeomorph.measurableEmbedding |>.mpr hF
  change fourierPhys2D (xrayProjZ (F ∘ U)) ξ = fourierPhys3D F (U (equatorialEmbed ξ))
  rw [fourierPhys2D_xrayProjZ hFU ξ, fourierPhys3D_comp_linearIsometryEquiv]

end MeasureTheory

/-! ### Section 3: Spherical surface inner product and degree-1 Wigner rotation law -/

namespace SphericalHarmonic

open PaperLib.SphericalHarmonic

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Any `R ∈ SO(3)` preserves the canonical surface measure `volume.toSphere` on `𝕊²`. -/
theorem measurePreserving_actSphere_toSphere
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    MeasurePreserving (Matrix.SpecialOrthogonalGroup.actSphere R)
      (volume : Measure E3).toSphere (volume : Measure E3).toSphere where
  measurable := (Matrix.SpecialOrthogonalGroup.continuous_actSphere_right R).measurable
  map_eq := by
    let e := Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv R
    have heq : Matrix.SpecialOrthogonalGroup.actSphere R =
        Subtype.map e (fun x hx ↦ by simpa using hx) :=
      funext fun η ↦ Subtype.ext (Matrix.SpecialOrthogonalGroup.coe_actSphere R η)
    rw [heq, e.map_toSphere, e.measurePreserving.map_eq]

private def actSphereHomeomorph (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : S2 ≃ₜ S2 where
  toFun := Matrix.SpecialOrthogonalGroup.actSphere R
  invFun := Matrix.SpecialOrthogonalGroup.actSphere R⁻¹
  left_inv := Matrix.SpecialOrthogonalGroup.actSphere_inv_actSphere R
  right_inv := Matrix.SpecialOrthogonalGroup.actSphere_actSphere_inv R
  continuous_toFun := Matrix.SpecialOrthogonalGroup.continuous_actSphere_right R
  continuous_invFun := Matrix.SpecialOrthogonalGroup.continuous_actSphere_right R⁻¹

/-- $SO(3)$-invariance of the surface integral on `𝕊²`. -/
theorem integral_actSphere_toSphere {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : S2 → F) :
    ∫ η : S2, h (Matrix.SpecialOrthogonalGroup.actSphere R η) ∂(volume : Measure E3).toSphere =
      ∫ η : S2, h η ∂(volume : Measure E3).toSphere :=
  (measurePreserving_actSphere_toSphere R).integral_comp
    (actSphereHomeomorph R).measurableEmbedding h

/-- Bridge between the complex `𝕊²` surface-measure inner product and `sphericalInner` in
colatitude `ψ = π / 2 - φ`. -/
theorem integral_toSphere_fin_three_mul_star_eq_sphericalInner {f g : E3 → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ x : S2, f (x : E3) * star (g (x : E3)) ∂(volume : Measure E3).toSphere =
      sphericalInner (fun θ ψ ↦ f (sphereParam θ (π / 2 - ψ)))
        (fun θ ψ ↦ g (sphereParam θ (π / 2 - ψ))) := by
  have hint : Integrable (fun x : S2 ↦ f (x : E3) * star (g (x : E3)))
      (volume : Measure E3).toSphere :=
    ((hf.comp continuous_subtype_val).mul
      (hg.comp continuous_subtype_val).star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_toSphere_fin_three hint, sphericalInner_def]
  have hazim (φ : ℝ) :
      ∫ θ in (-π)..π, f (sphereParam θ φ) * star (g (sphereParam θ φ)) =
        ∫ θ in (0 : ℝ)..(2 * π), f (sphereParam θ φ) * star (g (sphereParam θ φ)) := by
    have hper : Function.Periodic
        (fun θ ↦ f (sphereParam θ φ) * star (g (sphereParam θ φ))) (2 * π) :=
      fun θ ↦ by
        dsimp only
        rw [show sphereParam (θ + 2 * π) φ = sphereParam θ φ by
          ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]]
    simpa [show -π + 2 * π = π by ring, zero_add] using hper.intervalIntegral_add_eq (-π) 0
  simp_rw [coe_sphereParamSphere, hazim, Complex.real_smul]
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π)
    (fun φ : ℝ ↦ (Real.cos φ : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * π), f (sphereParam θ φ) * star (g (sphereParam θ φ)))
    (π / 2)
  rw [sub_zero, show π / 2 - π = -π / 2 by ring] at hsub
  rw [← hsub]
  exact intervalIntegral.integral_congr fun ψ _ ↦ by
    rw [Real.cos_pi_div_two_sub, mul_comm]

/-- Degree-$1$ Wigner small-$d$ matrix entry $d^1_{m_1, m_2}(\beta)$ for $m_1, m_2 \in \mathbb{Z}$,
supported on $\{-1, 0, 1\} \times \{-1, 0, 1\}$. -/
def wignerSmallDOne (m₁ m₂ : ℤ) (β : ℝ) : ℝ :=
  if m₁ = -1 then
    if m₂ = -1 then (1 + Real.cos β) / 2
    else if m₂ = 0 then Real.sin β / Real.sqrt 2
    else if m₂ = 1 then (1 - Real.cos β) / 2
    else 0
  else if m₁ = 0 then
    if m₂ = -1 then -(Real.sin β / Real.sqrt 2)
    else if m₂ = 0 then Real.cos β
    else if m₂ = 1 then Real.sin β / Real.sqrt 2
    else 0
  else if m₁ = 1 then
    if m₂ = -1 then (1 - Real.cos β) / 2
    else if m₂ = 0 then -(Real.sin β / Real.sqrt 2)
    else if m₂ = 1 then (1 + Real.cos β) / 2
    else 0
  else 0

/-- Definitional unfolding of `wignerSmallDOne`. -/
theorem wignerSmallDOne_def (m₁ m₂ : ℤ) (β : ℝ) :
    wignerSmallDOne m₁ m₂ β =
      if m₁ = -1 then
        if m₂ = -1 then (1 + Real.cos β) / 2
        else if m₂ = 0 then Real.sin β / Real.sqrt 2
        else if m₂ = 1 then (1 - Real.cos β) / 2
        else 0
      else if m₁ = 0 then
        if m₂ = -1 then -(Real.sin β / Real.sqrt 2)
        else if m₂ = 0 then Real.cos β
        else if m₂ = 1 then Real.sin β / Real.sqrt 2
        else 0
      else if m₁ = 1 then
        if m₂ = -1 then (1 - Real.cos β) / 2
        else if m₂ = 0 then -(Real.sin β / Real.sqrt 2)
        else if m₂ = 1 then (1 + Real.cos β) / 2
        else 0
      else 0 := by rfl

/-- Evaluation `wignerSmallDOne (-1) (-1) β = (1 + cos β) / 2`. -/
theorem wignerSmallDOne_neg_one_neg_one (β : ℝ) :
    wignerSmallDOne (-1) (-1) β = (1 + Real.cos β) / 2 := by
  simp [wignerSmallDOne_def]

/-- Evaluation `wignerSmallDOne (-1) 0 β = sin β / √2`. -/
theorem wignerSmallDOne_neg_one_zero (β : ℝ) :
    wignerSmallDOne (-1) 0 β = Real.sin β / Real.sqrt 2 := by
  simp [wignerSmallDOne_def]

/-- Evaluation `wignerSmallDOne (-1) 1 β = (1 - cos β) / 2`. -/
theorem wignerSmallDOne_neg_one_one (β : ℝ) :
    wignerSmallDOne (-1) 1 β = (1 - Real.cos β) / 2 := by
  simp [wignerSmallDOne_def]

/-- Evaluation `wignerSmallDOne 0 (-1) β = -(sin β / √2)`. -/
theorem wignerSmallDOne_zero_neg_one (β : ℝ) :
    wignerSmallDOne 0 (-1) β = -(Real.sin β / Real.sqrt 2) := by
  simp [wignerSmallDOne_def]

/-- Evaluation `wignerSmallDOne 0 0 β = cos β`. -/
theorem wignerSmallDOne_zero_zero (β : ℝ) :
    wignerSmallDOne 0 0 β = Real.cos β := by
  simp [wignerSmallDOne_def]

/-- Evaluation `wignerSmallDOne 0 1 β = sin β / √2`. -/
theorem wignerSmallDOne_zero_one (β : ℝ) :
    wignerSmallDOne 0 1 β = Real.sin β / Real.sqrt 2 := by
  simp [wignerSmallDOne_def]

/-- Evaluation `wignerSmallDOne 1 (-1) β = (1 - cos β) / 2`. -/
theorem wignerSmallDOne_one_neg_one (β : ℝ) :
    wignerSmallDOne 1 (-1) β = (1 - Real.cos β) / 2 := by
  simp [wignerSmallDOne_def]

/-- Evaluation `wignerSmallDOne 1 0 β = -(sin β / √2)`. -/
theorem wignerSmallDOne_one_zero (β : ℝ) :
    wignerSmallDOne 1 0 β = -(Real.sin β / Real.sqrt 2) := by
  simp [wignerSmallDOne_def]

/-- Evaluation `wignerSmallDOne 1 1 β = (1 + cos β) / 2`. -/
theorem wignerSmallDOne_one_one (β : ℝ) :
    wignerSmallDOne 1 1 β = (1 + Real.cos β) / 2 := by
  simp [wignerSmallDOne_def]

/-- `wignerSmallDOne m₁ m₂ β` vanishes when `|m₁| > 1`. -/
@[simp, grind =]
theorem wignerSmallDOne_eq_zero_of_one_lt_abs_left {m₁ : ℤ} (hm : 1 < |m₁|) (m₂ : ℤ)
    (β : ℝ) : wignerSmallDOne m₁ m₂ β = 0 := by
  have hm1 : m₁ ≠ 1 := by intro h; subst h; simp at hm
  have hm0 : m₁ ≠ 0 := by intro h; subst h; simp at hm
  have hm_neg1 : m₁ ≠ -1 := by intro h; subst h; simp at hm
  simp [wignerSmallDOne_def, hm1, hm0, hm_neg1]

/-- `wignerSmallDOne m₁ m₂ β` vanishes when `|m₂| > 1`. -/
@[simp, grind =]
theorem wignerSmallDOne_eq_zero_of_one_lt_abs_right (m₁ : ℤ) {m₂ : ℤ} (hm : 1 < |m₂|)
    (β : ℝ) : wignerSmallDOne m₁ m₂ β = 0 := by
  have hm1 : m₂ ≠ 1 := by intro h; subst h; simp at hm
  have hm0 : m₂ ≠ 0 := by intro h; subst h; simp at hm
  have hm_neg1 : m₂ ≠ -1 := by intro h; subst h; simp at hm
  simp [wignerSmallDOne_def, hm1, hm0, hm_neg1]

/-- Transpose-inversion symmetry of `wignerSmallDOne`: `d¹_{m₂, m₁}(-β) = d¹_{m₁, m₂}(β)`. -/
theorem wignerSmallDOne_neg_swap (m₁ m₂ : ℤ) (β : ℝ) :
    wignerSmallDOne m₂ m₁ (-β) = wignerSmallDOne m₁ m₂ β := by
  by_cases hm1 : m₁ = -1 ∨ m₁ = 0 ∨ m₁ = 1
  · by_cases hm2 : m₂ = -1 ∨ m₂ = 0 ∨ m₂ = 1
    · rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl <;>
        simp [wignerSmallDOne, Real.cos_neg, Real.sin_neg] <;> ring
    · have hk1 : m₂ ≠ -1 := fun h ↦ hm2 (Or.inl h)
      have hk2 : m₂ ≠ 0 := fun h ↦ hm2 (Or.inr (Or.inl h))
      have hk3 : m₂ ≠ 1 := fun h ↦ hm2 (Or.inr (Or.inr h))
      rcases hm1 with rfl | rfl | rfl <;> simp [wignerSmallDOne, hk1, hk2, hk3]
  · have h1 : m₁ ≠ -1 := fun h ↦ hm1 (Or.inl h)
    have h2 : m₁ ≠ 0 := fun h ↦ hm1 (Or.inr (Or.inl h))
    have h3 : m₁ ≠ 1 := fun h ↦ hm1 (Or.inr (Or.inr h))
    simp [wignerSmallDOne, h1, h2, h3]

/-- Degree-$1$ Cartesian spherical harmonics $Y_{1,\mathrm{cart}}^m(x)$ on $\mathbb{R}^3$. -/
def cartSphHarmOne (m : ℤ) (x : E3) : ℂ :=
  if m = 1 then -((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) * ((x 0 : ℂ) + Complex.I * (x 1 : ℂ))
  else if m = 0 then ((Real.sqrt (3 / (4 * π)) : ℝ) : ℂ) * (x 2 : ℂ)
  else if m = -1 then ((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) * ((x 0 : ℂ) - Complex.I * (x 1 : ℂ))
  else 0

/-- Definitional unfolding of `cartSphHarmOne`. -/
theorem cartSphHarmOne_def (m : ℤ) (x : E3) :
    cartSphHarmOne m x =
      if m = 1 then -((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) * ((x 0 : ℂ) + Complex.I * (x 1 : ℂ))
      else if m = 0 then ((Real.sqrt (3 / (4 * π)) : ℝ) : ℂ) * (x 2 : ℂ)
      else if m = -1 then
        ((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) * ((x 0 : ℂ) - Complex.I * (x 1 : ℂ))
      else 0 := by rfl

/-- Evaluation of `cartSphHarmOne 1 x`. -/
theorem cartSphHarmOne_one (x : E3) :
    cartSphHarmOne 1 x =
      -((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) * ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) := by
  simp [cartSphHarmOne_def]

/-- Evaluation of `cartSphHarmOne 0 x`. -/
theorem cartSphHarmOne_zero (x : E3) :
    cartSphHarmOne 0 x = ((Real.sqrt (3 / (4 * π)) : ℝ) : ℂ) * (x 2 : ℂ) := by
  simp [cartSphHarmOne_def]

/-- Evaluation of `cartSphHarmOne (-1) x`. -/
theorem cartSphHarmOne_neg_one (x : E3) :
    cartSphHarmOne (-1) x =
      ((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) * ((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) := by
  simp [cartSphHarmOne_def]

/-- `cartSphHarmOne m` vanishes when `|m| > 1`. -/
@[simp, grind =]
theorem cartSphHarmOne_eq_zero_of_one_lt_abs {m : ℤ} (hm : 1 < |m|) (x : E3) :
    cartSphHarmOne m x = 0 := by
  have hm1 : m ≠ 1 := by intro h; subst h; simp at hm
  have hm0 : m ≠ 0 := by intro h; subst h; simp at hm
  have hm_neg1 : m ≠ -1 := by intro h; subst h; simp at hm
  simp [cartSphHarmOne, hm1, hm0, hm_neg1]

/-- Continuity of `cartSphHarmOne m` on $\mathbb{R}^3$. -/
@[continuity, fun_prop]
theorem continuous_cartSphHarmOne (m : ℤ) : Continuous (cartSphHarmOne m) := by
  have hc (i : Fin 3) : Continuous fun x : E3 ↦ (x i : ℂ) :=
    Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i)
  by_cases hm : m = -1 ∨ m = 0 ∨ m = 1
  · rcases hm with rfl | rfl | rfl
    · have hfn : cartSphHarmOne (-1) = fun x : E3 ↦
          ((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) * ((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) :=
        funext fun x ↦ by simp [cartSphHarmOne]
      rw [hfn]
      exact continuous_const.mul ((hc 0).sub (continuous_const.mul (hc 1)))
    · have hfn : cartSphHarmOne 0 = fun x : E3 ↦
          ((Real.sqrt (3 / (4 * π)) : ℝ) : ℂ) * (x 2 : ℂ) :=
        funext fun x ↦ by simp [cartSphHarmOne]
      rw [hfn]
      exact continuous_const.mul (hc 2)
    · have hfn : cartSphHarmOne 1 = fun x : E3 ↦
          -((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) * ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) :=
        funext fun x ↦ by simp [cartSphHarmOne]
      rw [hfn]
      exact continuous_const.mul ((hc 0).add (continuous_const.mul (hc 1)))
  · have hm' : 1 < |m| := by
      rw [← not_le]
      intro hle
      rw [abs_le] at hle
      exact hm (by omega)
    have hfn : cartSphHarmOne m = fun _ : E3 ↦ (0 : ℂ) :=
      funext fun x ↦ cartSphHarmOne_eq_zero_of_one_lt_abs hm' x
    rw [hfn]
    exact continuous_const

private lemma normFactor_one_one : normFactor 1 1 = Real.sqrt (3 / (8 * π)) := by
  rw [normFactor_of_abs_le (by norm_num)]
  norm_num [Nat.factorial]
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h8, h4]
  ring

private lemma normFactor_one_neg_one : normFactor 1 (-1) = Real.sqrt (3 / (2 * π)) := by
  rw [normFactor_of_abs_le (by norm_num)]
  norm_num [Nat.factorial]
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [h6, h4]
  field_simp [hsq2]
  exact Real.sq_sqrt (by norm_num)

private lemma one_sub_cos_sq_rpow_half_eq_sin_Icc {ψ : ℝ} (hψ : ψ ∈ Set.Icc 0 π) :
    (1 - Real.cos ψ ^ 2) ^ (1 / 2 : ℝ) = Real.sin ψ := by
  rw [show 1 - Real.cos ψ ^ 2 = Real.sin ψ ^ 2 by linarith [Real.sin_sq_add_cos_sq ψ],
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hψ)]

/-- Exact identification of `cartSphHarmOne m` on `sphereParam θ (π / 2 - ψ)` with the
Condon–Shortley spherical harmonic `sphericalHarmonic 1 m θ ψ` for `ψ ∈ [0, π]`. -/
theorem cartSphHarmOne_sphereParam_colatitude (m : ℤ) (θ : ℝ) {ψ : ℝ}
    (hψ : ψ ∈ Set.Icc 0 π) :
    cartSphHarmOne m (sphereParam θ (π / 2 - ψ)) = sphericalHarmonic 1 m θ ψ := by
  by_cases hm : m = -1 ∨ m = 0 ∨ m = 1
  · rcases hm with rfl | rfl | rfl
    · rw [sphericalHarmonic_def, normFactor_one_neg_one, Real.assocLegendre_one_neg_one,
        one_sub_cos_sq_rpow_half_eq_sin_Icc hψ, sphereParam_colatitude]
      have h12 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsqrt : Real.sqrt (3 / (2 * π)) * (1 / 2 : ℝ) = Real.sqrt (3 / (8 * π)) := by
        rw [h12, ← Real.sqrt_mul (by positivity)]
        congr 1; ring
      have hmul_assoc : Real.sqrt (3 / (2 * π)) * (1 / 2 * Real.sin ψ) =
          Real.sqrt (3 / (8 * π)) * Real.sin ψ := by
        rw [← mul_assoc, hsqrt]
      rw [hmul_assoc]
      simp only [cartSphHarmOne, Int.reduceNeg, ↓reduceIte,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_one]
      rw [show Complex.I * (-1 : ℂ) * (θ : ℂ) = (((-θ : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    · rw [sphericalHarmonic_zero_right, sphereParam_colatitude]
      simp only [cartSphHarmOne, zero_ne_one, ↓reduceIte, Nat.cast_one, Polynomial.legendre_one,
        Polynomial.eval_X, Fin.isValue, Matrix.cons_val_two]
      norm_num
    · rw [sphericalHarmonic_def, normFactor_one_one, Real.assocLegendre_one_one,
        one_sub_cos_sq_rpow_half_eq_sin_Icc hψ, sphereParam_colatitude]
      simp only [cartSphHarmOne, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_one, mul_one]
      rw [show Complex.I * (θ : ℂ) = ((θ : ℂ)) * Complex.I by ring, Complex.exp_ofReal_mul_I]
      push_cast; ring
  · have hm_abs : 1 < |m| := by
      rw [← not_le]
      intro hle
      rw [abs_le] at hle
      exact hm (by omega)
    rw [cartSphHarmOne_eq_zero_of_one_lt_abs hm_abs]
    have hltgt : m < -1 ∨ 1 < m := by
      have : ¬(-1 ≤ m ∧ m ≤ 1) := fun h ↦ hm (by omega)
      omega
    rcases hltgt with hm_neg | hm_pos
    · have hm1 : m < -((1 : ℕ) : ℤ) := by omega
      exact (sphericalHarmonic_eq_zero_of_lt hm1 θ ψ).symm
    · have hm2 : ((1 : ℕ) : ℤ) < m := by omega
      exact (sphericalHarmonic_eq_zero_of_gt hm2 θ ψ).symm

/-- $L^2(\mathbb{S}^2, \sigma)$ orthonormality of the degree-$1$ Cartesian spherical harmonics for
`|m₁|, |m₂| ≤ 1`. -/
theorem integral_cartSphHarmOne_toSphere {m₁ m₂ : ℤ} (hm₁ : |m₁| ≤ 1) (hm₂ : |m₂| ≤ 1) :
    ∫ η : S2, cartSphHarmOne m₁ (η : E3) * star (cartSphHarmOne m₂ (η : E3))
        ∂(volume : Measure E3).toSphere =
      if m₁ = m₂ then 1 else 0 := by
  rw [integral_toSphere_fin_three_mul_star_eq_sphericalInner (continuous_cartSphHarmOne m₁)
    (continuous_cartSphHarmOne m₂)]
  have hcongr : sphericalInner (fun θ ψ ↦ cartSphHarmOne m₁ (sphereParam θ (π / 2 - ψ)))
        (fun θ ψ ↦ cartSphHarmOne m₂ (sphereParam θ (π / 2 - ψ))) =
      sphericalInner (sphericalHarmonic 1 m₁) (sphericalHarmonic 1 m₂) := by
    rw [sphericalInner_def, sphericalInner_def]
    refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hφ
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [cartSphHarmOne_sphereParam_colatitude m₁ θ hφ,
      cartSphHarmOne_sphereParam_colatitude m₂ θ hφ]
  rw [hcongr, sphericalInner_sphericalHarmonic (by exact_mod_cast hm₁) (by exact_mod_cast hm₂)]
  simp

private lemma cartSphHarmOne_rotZ_inv (ω : ℝ) {m : ℤ} (hm : |m| ≤ 1) (x : E3) :
    cartSphHarmOne m (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
        (Matrix.SpecialOrthogonalGroup.rotZ (-ω)) x) =
      Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ)) * cartSphHarmOne m x := by
  rw [Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_rotZ_apply, Real.cos_neg, Real.sin_neg]
  rw [abs_le] at hm
  have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rcases hcases with rfl | rfl | rfl
  · have h_lhs : cartSphHarmOne (-1) (WithLp.toLp 2 ![Real.cos ω * x 0 - -Real.sin ω * x 1,
        -Real.sin ω * x 0 + Real.cos ω * x 1, x 2]) =
        ((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) *
          (((Real.cos ω * x 0 - -Real.sin ω * x 1 : ℝ) : ℂ) -
            Complex.I * ((-Real.sin ω * x 0 + Real.cos ω * x 1 : ℝ) : ℂ)) := by
      simp [cartSphHarmOne]
    have h_rhs : cartSphHarmOne (-1) x =
        ((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) * ((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) := by
      simp [cartSphHarmOne]
    rw [h_lhs, h_rhs, show -Complex.I * ((-1 : ℤ) : ℂ) * (ω : ℂ) = ((ω : ℂ)) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination ((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) * (Real.sin ω : ℂ) *
      (x 1 : ℂ) * hI
  · simp only [cartSphHarmOne, zero_ne_one, ↓reduceIte, Fin.isValue,
      Matrix.cons_val_two, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
    simp
  · have h_lhs : cartSphHarmOne 1 (WithLp.toLp 2 ![Real.cos ω * x 0 - -Real.sin ω * x 1,
        -Real.sin ω * x 0 + Real.cos ω * x 1, x 2]) =
        -((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) *
          (((Real.cos ω * x 0 - -Real.sin ω * x 1 : ℝ) : ℂ) +
            Complex.I * ((-Real.sin ω * x 0 + Real.cos ω * x 1 : ℝ) : ℂ)) := by
      simp [cartSphHarmOne]
    have h_rhs : cartSphHarmOne 1 x =
        -((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) * ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) := by
      simp [cartSphHarmOne]
    rw [h_lhs, h_rhs, show -Complex.I * ((1 : ℤ) : ℂ) * (ω : ℂ) = ((-ω : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination -((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) * (Real.sin ω : ℂ) *
      (x 1 : ℂ) * hI

private lemma sqrt_three_div_four_pi_eq :
    Real.sqrt (3 / (4 * π)) = Real.sqrt 2 * Real.sqrt (3 / (8 * π)) := by
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1; ring

private lemma sqrt_three_div_four_pi_complex :
    ((Real.sqrt (3 / (4 * π)) : ℝ) : ℂ) =
      (Real.sqrt 2 : ℂ) * ((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) := by
  rw [sqrt_three_div_four_pi_eq, Complex.ofReal_mul]

private lemma cartSphHarmOne_rotY_inv (β : ℝ) {m₂ : ℤ} (hm₂ : |m₂| ≤ 1) (x : E3) :
    cartSphHarmOne m₂ (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
        (Matrix.SpecialOrthogonalGroup.rotY (-β)) x) =
      ∑ m₁ ∈ ({-1, 0, 1} : Finset ℤ),
        (wignerSmallDOne m₁ m₂ β : ℂ) * cartSphHarmOne m₁ x := by
  rw [Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_rotY_apply, Real.cos_neg, Real.sin_neg]
  have hsum : ∀ f : ℤ → ℂ,
      (∑ m₁ ∈ ({-1, 0, 1} : Finset ℤ), f m₁) = f (-1) + f 0 + f 1 := fun f ↦ by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hsum]
  have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2inv : (2 : ℂ) / (Real.sqrt 2 : ℂ) = Real.sqrt 2 := by
    rw [← hsq2, mul_div_cancel_right₀ _ hrt2]
  have hdiv_rt2 : ((Real.sin β : ℂ) / (Real.sqrt 2 : ℂ)) * (Real.sqrt 2 : ℂ) = (Real.sin β : ℂ) :=
    div_mul_cancel₀ _ hrt2
  rw [abs_le] at hm₂
  have hcases : m₂ = -1 ∨ m₂ = 0 ∨ m₂ = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · have h_lhs : cartSphHarmOne (-1) (WithLp.toLp 2 ![Real.cos β * x 0 + -Real.sin β * x 2,
        x 1, -(-Real.sin β) * x 0 + Real.cos β * x 2]) =
        ((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) *
          (((Real.cos β * x 0 + -Real.sin β * x 2 : ℝ) : ℂ) - Complex.I * (x 1 : ℂ)) := by
      simp [cartSphHarmOne]
    have hm1 : (wignerSmallDOne (-1) (-1) β : ℂ) * cartSphHarmOne (-1) x =
        (((1 + Real.cos β) / 2 : ℝ) : ℂ) * (((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) *
          ((x 0 : ℂ) - Complex.I * (x 1 : ℂ))) := by
      simp [cartSphHarmOne, wignerSmallDOne]
    have h0 : (wignerSmallDOne 0 (-1) β : ℂ) * cartSphHarmOne 0 x =
        -((Real.sin β : ℂ)) * ((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) * (x 2 : ℂ) := by
      have h0val : (wignerSmallDOne 0 (-1) β : ℂ) = -((Real.sin β : ℂ) / (Real.sqrt 2 : ℂ)) := by
        simp [wignerSmallDOne]
      have hc0 : cartSphHarmOne 0 x =
          (Real.sqrt 2 : ℂ) * ((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) * (x 2 : ℂ) := by
        simp only [cartSphHarmOne, zero_ne_one, ↓reduceIte]
        rw [sqrt_three_div_four_pi_complex]
      rw [h0val, hc0]
      linear_combination -((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) * (x 2 : ℂ) * hdiv_rt2
    have h1 : (wignerSmallDOne 1 (-1) β : ℂ) * cartSphHarmOne 1 x =
        (((1 - Real.cos β) / 2 : ℝ) : ℂ) * (-((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) *
          ((x 0 : ℂ) + Complex.I * (x 1 : ℂ))) := by
      simp [cartSphHarmOne, wignerSmallDOne]
    rw [h_lhs, hm1, h0, h1]
    push_cast; ring
  · have h_lhs : cartSphHarmOne 0 (WithLp.toLp 2 ![Real.cos β * x 0 + -Real.sin β * x 2,
        x 1, -(-Real.sin β) * x 0 + Real.cos β * x 2]) =
        (Real.sqrt 2 : ℂ) * ((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) *
          ((Real.sin β : ℂ) * (x 0 : ℂ) + (Real.cos β : ℂ) * (x 2 : ℂ)) := by
      simp only [cartSphHarmOne, zero_ne_one, ↓reduceIte]
      rw [sqrt_three_div_four_pi_complex]
      have h2 : ((WithLp.toLp 2 ![Real.cos β * x 0 + -Real.sin β * x 2,
          x 1, -(-Real.sin β) * x 0 + Real.cos β * x 2] : E3) 2 : ℂ) =
          (Real.sin β : ℂ) * (x 0 : ℂ) + (Real.cos β : ℂ) * (x 2 : ℂ) := by
        have h2r : (WithLp.toLp 2 ![Real.cos β * x 0 + -Real.sin β * x 2,
            x 1, -(-Real.sin β) * x 0 + Real.cos β * x 2] : E3) 2 =
            Real.sin β * x 0 + Real.cos β * x 2 := by
          simp
        rw [h2r]; push_cast; ring
      rw [h2]
    have hm1 : (wignerSmallDOne (-1) 0 β : ℂ) * cartSphHarmOne (-1) x =
        ((Real.sin β : ℂ) / (Real.sqrt 2 : ℂ)) * (((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) *
          ((x 0 : ℂ) - Complex.I * (x 1 : ℂ))) := by
      simp [cartSphHarmOne, wignerSmallDOne]
    have h0 : (wignerSmallDOne 0 0 β : ℂ) * cartSphHarmOne 0 x =
        (Real.cos β : ℂ) * ((Real.sqrt 2 : ℂ) * ((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) *
          (x 2 : ℂ)) := by
      have hw0 : (wignerSmallDOne 0 0 β : ℂ) = (Real.cos β : ℂ) := by
        simp [wignerSmallDOne]
      have hc0 : cartSphHarmOne 0 x =
          (Real.sqrt 2 : ℂ) * ((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) * (x 2 : ℂ) := by
        simp only [cartSphHarmOne, zero_ne_one, ↓reduceIte]
        rw [sqrt_three_div_four_pi_complex]
      rw [hw0, hc0]
    have h1 : (wignerSmallDOne 1 0 β : ℂ) * cartSphHarmOne 1 x =
        -((Real.sin β : ℂ) / (Real.sqrt 2 : ℂ)) * (-((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) *
          ((x 0 : ℂ) + Complex.I * (x 1 : ℂ))) := by
      simp [cartSphHarmOne, wignerSmallDOne]
    rw [h_lhs, hm1, h0, h1]
    have hdiff : ((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) *
        ((Real.sin β : ℂ) / (Real.sqrt 2 : ℂ) * ((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) +
          (Real.sin β : ℂ) / (Real.sqrt 2 : ℂ) * ((x 0 : ℂ) + Complex.I * (x 1 : ℂ))) =
        ((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) * (Real.sin β : ℂ) *
          (x 0 : ℂ) := by
      linear_combination ((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) * (Real.sin β : ℂ) * (x 0 : ℂ) *
        h2inv
    linear_combination -hdiff
  · have h_lhs : cartSphHarmOne 1 (WithLp.toLp 2 ![Real.cos β * x 0 + -Real.sin β * x 2,
        x 1, -(-Real.sin β) * x 0 + Real.cos β * x 2]) =
        -((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) *
          (((Real.cos β * x 0 + -Real.sin β * x 2 : ℝ) : ℂ) + Complex.I * (x 1 : ℂ)) := by
      simp [cartSphHarmOne]
    have hm1 : (wignerSmallDOne (-1) 1 β : ℂ) * cartSphHarmOne (-1) x =
        (((1 - Real.cos β) / 2 : ℝ) : ℂ) * (((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) *
          ((x 0 : ℂ) - Complex.I * (x 1 : ℂ))) := by
      simp [cartSphHarmOne, wignerSmallDOne]
    have h0 : (wignerSmallDOne 0 1 β : ℂ) * cartSphHarmOne 0 x =
        (Real.sin β : ℂ) * ((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) * (x 2 : ℂ) := by
      have hw0 : (wignerSmallDOne 0 1 β : ℂ) = (Real.sin β : ℂ) / (Real.sqrt 2 : ℂ) := by
        simp [wignerSmallDOne]
      have hc0 : cartSphHarmOne 0 x =
          (Real.sqrt 2 : ℂ) * ((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) * (x 2 : ℂ) := by
        simp only [cartSphHarmOne, zero_ne_one, ↓reduceIte]
        rw [sqrt_three_div_four_pi_complex]
      rw [hw0, hc0]
      linear_combination ((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) * (x 2 : ℂ) * hdiv_rt2
    have h1 : (wignerSmallDOne 1 1 β : ℂ) * cartSphHarmOne 1 x =
        (((1 + Real.cos β) / 2 : ℝ) : ℂ) * (-((Real.sqrt (3 / (8 * π)) : ℝ) : ℂ) *
          ((x 0 : ℂ) + Complex.I * (x 1 : ℂ))) := by
      simp [cartSphHarmOne, wignerSmallDOne]
    rw [h_lhs, hm1, h0, h1]
    push_cast; ring

/-- **Exact ZYZ degree-1 Wigner rotation law**: for all Euler angles `(α, β, γ)`, all `x ∈ ℝ³`,
and `|m₂| ≤ 1`,
`Y_{1,\mathrm{cart}}^{m₂}(R(α, β, γ)⁻¹ x) = ∑_{m₁=-1}^1 e^{-i m₁ α} d¹_{m₁, m₂}(β) e^{-i m₂ γ}
Y_{1,\mathrm{cart}}^{m₁}(x)`. -/
theorem cartSphHarmOne_toLinearIsometryEquiv_eulerZYZ_inv (α β γ : ℝ)
    {m₂ : ℤ} (hm₂ : |m₂| ≤ 1) (x : E3) :
    cartSphHarmOne m₂ (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
        (Matrix.SpecialOrthogonalGroup.eulerZYZ α β γ)⁻¹ x) =
      ∑ m₁ ∈ ({-1, 0, 1} : Finset ℤ),
        Complex.exp (-Complex.I * (m₁ : ℂ) * (α : ℂ)) *
          (wignerSmallDOne m₁ m₂ β : ℂ) *
          Complex.exp (-Complex.I * (m₂ : ℂ) * (γ : ℂ)) *
          cartSphHarmOne m₁ x := by
  rw [Matrix.SpecialOrthogonalGroup.eulerZYZ_inv,
    Matrix.SpecialOrthogonalGroup.eulerZYZ_def, map_mul, map_mul]
  change cartSphHarmOne m₂
      (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
        (Matrix.SpecialOrthogonalGroup.rotZ (-γ))
        (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
          (Matrix.SpecialOrthogonalGroup.rotY (-β))
          (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
            (Matrix.SpecialOrthogonalGroup.rotZ (-α)) x))) = _
  rw [cartSphHarmOne_rotZ_inv γ hm₂, cartSphHarmOne_rotY_inv β hm₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
  have hm₁' : |m₁| ≤ 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁
    rcases hm₁ with rfl | rfl | rfl <;> norm_num
  rw [cartSphHarmOne_rotZ_inv α hm₁' x]
  ring

/-- **Rotated degree-1 spherical-harmonic coefficient law**: for continuous `F : ℝ³ → ℂ` and
`G(η) = F(R(α, β, γ)⁻¹ η)` on `𝕊²`, the degree-1 shell coefficients transform via
`g₁^{m₁} = ∑_{m₂=-1}^1 e^{-i m₁ α} d¹_{m₁, m₂}(β) e^{-i m₂ γ} f₁^{m₂}`. -/
theorem integral_cartSphHarmOne_comp_eulerZYZ_inv (α β γ : ℝ) {F : E3 → ℂ}
    (hF : Continuous F) {m₁ : ℤ} (hm₁ : |m₁| ≤ 1) :
    ∫ η : S2, F (Matrix.SpecialOrthogonalGroup.actSphere
        (Matrix.SpecialOrthogonalGroup.eulerZYZ α β γ)⁻¹ η : E3) *
        star (cartSphHarmOne m₁ (η : E3)) ∂(volume : Measure E3).toSphere =
      ∑ m₂ ∈ ({-1, 0, 1} : Finset ℤ),
        Complex.exp (-Complex.I * (m₁ : ℂ) * (α : ℂ)) *
          (wignerSmallDOne m₁ m₂ β : ℂ) *
          Complex.exp (-Complex.I * (m₂ : ℂ) * (γ : ℂ)) *
          ∫ η : S2, F (η : E3) * star (cartSphHarmOne m₂ (η : E3))
            ∂(volume : Measure E3).toSphere := by
  let R := Matrix.SpecialOrthogonalGroup.eulerZYZ α β γ
  have hch : (∫ η : S2, F (Matrix.SpecialOrthogonalGroup.actSphere R⁻¹ η : E3) *
        star (cartSphHarmOne m₁ (η : E3)) ∂(volume : Measure E3).toSphere) =
      ∫ ζ : S2, F (ζ : E3) * star (cartSphHarmOne m₁
        (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv R (ζ : E3)))
        ∂(volume : Measure E3).toSphere := by
    have hact := integral_actSphere_toSphere R
      (fun η : S2 ↦ F (Matrix.SpecialOrthogonalGroup.actSphere R⁻¹ η : E3) *
        star (cartSphHarmOne m₁ (η : E3)))
    rw [← hact]
    congr 1 with ζ
    simp [Matrix.SpecialOrthogonalGroup.actSphere_inv_actSphere]
  rw [hch]
  have hR_eq : R = (Matrix.SpecialOrthogonalGroup.eulerZYZ (-γ) (-β) (-α))⁻¹ := by
    simp [R, Matrix.SpecialOrthogonalGroup.eulerZYZ_inv]
  have hrot (ζ : S2) :
      star (cartSphHarmOne m₁ (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv R (ζ : E3))) =
        ∑ m₂ ∈ ({-1, 0, 1} : Finset ℤ),
          Complex.exp (-Complex.I * (m₁ : ℂ) * (α : ℂ)) *
            (wignerSmallDOne m₁ m₂ β : ℂ) *
            Complex.exp (-Complex.I * (m₂ : ℂ) * (γ : ℂ)) *
            star (cartSphHarmOne m₂ (ζ : E3)) := by
    conv_lhs =>
      rw [hR_eq, cartSphHarmOne_toLinearIsometryEquiv_eulerZYZ_inv (-γ) (-β) (-α) hm₁ (ζ : E3)]
    rw [star_sum]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    simp only [star_mul', Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal,
      wignerSmallDOne_neg_swap]
    have hconj1 : (starRingEnd ℂ) (-Complex.I * (m₂ : ℂ) * ((-γ : ℝ) : ℂ)) =
        -Complex.I * (m₂ : ℂ) * (γ : ℂ) := by
      simp only [map_mul, map_neg, Complex.conj_I, map_intCast, Complex.conj_ofReal,
        Complex.ofReal_neg]
      ring
    have hconj2 : (starRingEnd ℂ) (-Complex.I * (m₁ : ℂ) * ((-α : ℝ) : ℂ)) =
        -Complex.I * (m₁ : ℂ) * (α : ℂ) := by
      simp only [map_mul, map_neg, Complex.conj_I, map_intCast, Complex.conj_ofReal,
        Complex.ofReal_neg]
      ring
    rw [hconj1, hconj2]
    ring
  have hsum_fn : (fun ζ : S2 ↦ F (ζ : E3) * star (cartSphHarmOne m₁
        (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv R (ζ : E3)))) =
      fun ζ : S2 ↦ ∑ m₂ ∈ ({-1, 0, 1} : Finset ℤ),
        Complex.exp (-Complex.I * (m₁ : ℂ) * (α : ℂ)) *
          (wignerSmallDOne m₁ m₂ β : ℂ) *
          Complex.exp (-Complex.I * (m₂ : ℂ) * (γ : ℂ)) *
          (F (ζ : E3) * star (cartSphHarmOne m₂ (ζ : E3))) := by
    ext ζ
    rw [hrot ζ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    ring
  have hint_m : ∀ m₂ ∈ ({-1, 0, 1} : Finset ℤ),
      Integrable (fun ζ : S2 ↦
        Complex.exp (-Complex.I * (m₁ : ℂ) * (α : ℂ)) *
          (wignerSmallDOne m₁ m₂ β : ℂ) *
          Complex.exp (-Complex.I * (m₂ : ℂ) * (γ : ℂ)) *
          (F (ζ : E3) * star (cartSphHarmOne m₂ (ζ : E3))))
        (volume : Measure E3).toSphere := fun m₂ _ ↦ by
    have hcont : Continuous (fun ζ : S2 ↦
        Complex.exp (-Complex.I * (m₁ : ℂ) * (α : ℂ)) *
          (wignerSmallDOne m₁ m₂ β : ℂ) *
          Complex.exp (-Complex.I * (m₂ : ℂ) * (γ : ℂ)) *
          (F (ζ : E3) * star (cartSphHarmOne m₂ (ζ : E3)))) :=
      continuous_const.mul ((hF.comp continuous_subtype_val).mul
        ((continuous_cartSphHarmOne m₂).comp continuous_subtype_val).star)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hsum_fn, integral_finsetSum _ hint_m]
  refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
  rw [integral_const_mul]

end SphericalHarmonic
