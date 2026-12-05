module

public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Axisymmetric Cylindrical Coordinates, Euler Equations, and Poloidal Stream-Swirl Flows

Cylindrical coordinates $(\rho, \varphi, z)$ and the orthonormal cylindrical frame
$(e_\rho, e_\varphi, e_z)$ on `IncompressibleNavierStokes.Vec3` (`EuclideanSpace ℝ (Fin 3)`),
exact coordinate formulas for the gradient, pointwise divergence, and directional convection of
axisymmetric scalar and vector fields off the symmetry axis $\{\rho = 0\}$, the exact equivalence
between the 3D steady incompressible Euler equations and the axisymmetric cylindrical Euler system,
and the automatic pressure-orthogonality, incompressibility, azimuthal conservation, and
Grad–Shafranov operator for poloidal stream-swirl velocity fields.

## Main declarations

* `cylRadius`, `cylZ`, `cylCoords`, `cylBasisRho`, `cylBasisPhi`, `cylBasisZ`: cylindrical
  coordinates and the orthonormal frame off the $z$-axis (`cylRadius x ≠ 0`).
* `partialRho`, `partialZ`, `axisymmetricScalarField`, `axisymmetricVecField`: meridional
  partial derivatives and axisymmetric scalar/vector fields on `Vec3`.
* `gradient_axisymmetricScalarField`, `pointwiseDiv_axisymmetricVecField`,
  `directionalConvection_axisymmetricVecField`: exact off-axis cylindrical formulas for
  $\nabla p$, $\mathrm{div}\,u$, and $(u \cdot \nabla) u$.
* `IsAxisymmetricEulerMomentumAt`, `IsAxisymmetricDivergenceFreeAt`,
  `directionalConvection_eq_neg_gradient_iff_axisymmetric`,
  `pointwiseDiv_eq_zero_iff_axisymmetric`: exact `iff` equivalences between the Cartesian 3D
  steady Euler equations and the cylindrical axisymmetric Euler system.
* `poloidalURho`, `poloidalUPhi`, `poloidalUZ`, `axisymmetricPoloidalSwirlVelocity`,
  `inner_axisymmetricPoloidalSwirlVelocity_gradient_eq_zero`,
  `pointwiseDiv_axisymmetricPoloidalSwirlVelocity_eq_zero`,
  `azimuthalConvection_poloidal_eq_zero_of_comp`, `gradShafranovOp`: poloidal stream-swirl
  velocity fields and the Grad–Shafranov elliptic operator.
-/

@[expose] public section
noncomputable section
namespace TauCeti.PDE

open EuclideanSpace IncompressibleNavierStokes InnerProductSpace PaperLib.PDE
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### 1. Cylindrical coordinates and the orthonormal frame on `Vec3` -/

/-- Cylindrical radius $\rho(x) = \sqrt{x_0^2 + x_1^2}$ on `Vec3`. -/
def cylRadius (x : Vec3) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

theorem cylRadius_def (x : Vec3) : cylRadius x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := rfl

/-- Axial coordinate $z(x) = x_2$ on `Vec3`. -/
def cylZ (x : Vec3) : ℝ := x 2

@[simp, grind =]
theorem cylZ_apply (x : Vec3) : cylZ x = x 2 := rfl

/-- Meridional coordinates $(\rho(x), z(x)) \in \mathbb{R}^2$ on `Vec3`. -/
def cylCoords (x : Vec3) : ℝ × ℝ := (cylRadius x, x 2)

@[simp, grind =]
theorem cylCoords_apply (x : Vec3) : cylCoords x = (cylRadius x, x 2) := rfl

theorem cylRadius_nonneg (x : Vec3) : 0 ≤ cylRadius x := Real.sqrt_nonneg _

theorem cylRadius_sq (x : Vec3) : cylRadius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem cylRadius_pos_iff (x : Vec3) : 0 < cylRadius x ↔ x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  rw [cylRadius, Real.sqrt_pos]
  constructor
  · intro h; by_contra h0; push Not at h0; rw [h0.1, h0.2] at h; norm_num at h
  · rintro (h | h) <;> positivity

theorem cylRadius_ne_zero_iff (x : Vec3) : cylRadius x ≠ 0 ↔ 0 < cylRadius x :=
  ⟨fun h ↦ (cylRadius_nonneg x).lt_of_ne' h, ne_of_gt⟩

/-- Radial unit vector $e_\rho(x) = (x_0/\rho, x_1/\rho, 0)$ in `Vec3`. -/
def cylBasisRho (x : Vec3) : Vec3 :=
  WithLp.toLp 2 ![x 0 / cylRadius x, x 1 / cylRadius x, 0]

/-- Azimuthal unit vector $e_\varphi(x) = (-x_1/\rho, x_0/\rho, 0)$ in `Vec3`. -/
def cylBasisPhi (x : Vec3) : Vec3 :=
  WithLp.toLp 2 ![-x 1 / cylRadius x, x 0 / cylRadius x, 0]

/-- Axial unit vector $e_z = (0, 0, 1)$ in `Vec3`. -/
def cylBasisZ : Vec3 := WithLp.toLp 2 ![0, 0, 1]

@[simp, grind =] theorem cylBasisRho_zero (x : Vec3) : cylBasisRho x 0 = x 0 / cylRadius x := rfl

@[simp, grind =] theorem cylBasisRho_one (x : Vec3) : cylBasisRho x 1 = x 1 / cylRadius x := rfl

@[simp, grind =] theorem cylBasisRho_two (x : Vec3) : cylBasisRho x 2 = 0 := rfl

@[simp, grind =] theorem cylBasisPhi_zero (x : Vec3) : cylBasisPhi x 0 = -x 1 / cylRadius x := rfl

@[simp, grind =] theorem cylBasisPhi_one (x : Vec3) : cylBasisPhi x 1 = x 0 / cylRadius x := rfl

@[simp, grind =] theorem cylBasisPhi_two (x : Vec3) : cylBasisPhi x 2 = 0 := rfl

@[simp, grind =] theorem cylBasisZ_zero : cylBasisZ 0 = 0 := rfl

@[simp, grind =] theorem cylBasisZ_one : cylBasisZ 1 = 0 := rfl

@[simp, grind =] theorem cylBasisZ_two : cylBasisZ 2 = 1 := rfl

private lemma inner_vec3_eq (u v : Vec3) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

theorem inner_cylBasisRho_self {x : Vec3} (hρ : cylRadius x ≠ 0) :
    ⟪cylBasisRho x, cylBasisRho x⟫ = 1 := by
  rw [inner_vec3_eq]; simp only [cylBasisRho_zero, cylBasisRho_one, cylBasisRho_two]
  have hsq := cylRadius_sq x; field_simp [hρ]; linarith

theorem inner_cylBasisPhi_self {x : Vec3} (hρ : cylRadius x ≠ 0) :
    ⟪cylBasisPhi x, cylBasisPhi x⟫ = 1 := by
  rw [inner_vec3_eq]; simp only [cylBasisPhi_zero, cylBasisPhi_one, cylBasisPhi_two]
  have hsq := cylRadius_sq x; field_simp [hρ]; linarith

theorem inner_cylBasisZ_self : ⟪cylBasisZ, cylBasisZ⟫ = 1 := by
  rw [inner_vec3_eq]; simp

theorem norm_cylBasisRho {x : Vec3} (hρ : cylRadius x ≠ 0) : ‖cylBasisRho x‖ = 1 := by
  rw [← sq_eq_one_iff.mpr (Or.inl rfl)]
  have h := real_inner_self_eq_norm_sq (cylBasisRho x)
  rw [inner_cylBasisRho_self hρ] at h
  nlinarith [norm_nonneg (cylBasisRho x)]

theorem norm_cylBasisPhi {x : Vec3} (hρ : cylRadius x ≠ 0) : ‖cylBasisPhi x‖ = 1 := by
  have h := real_inner_self_eq_norm_sq (cylBasisPhi x)
  rw [inner_cylBasisPhi_self hρ] at h
  nlinarith [norm_nonneg (cylBasisPhi x)]

@[simp]
theorem norm_cylBasisZ : ‖cylBasisZ‖ = 1 := by
  have h := real_inner_self_eq_norm_sq cylBasisZ
  rw [inner_cylBasisZ_self] at h
  nlinarith [norm_nonneg cylBasisZ]

theorem inner_cylBasisRho_phi (x : Vec3) : ⟪cylBasisRho x, cylBasisPhi x⟫ = 0 := by
  rw [inner_vec3_eq]; simp; ring

theorem inner_cylBasisRho_z (x : Vec3) : ⟪cylBasisRho x, cylBasisZ⟫ = 0 := by
  rw [inner_vec3_eq]; simp

theorem inner_cylBasisPhi_z (x : Vec3) : ⟪cylBasisPhi x, cylBasisZ⟫ = 0 := by
  rw [inner_vec3_eq]; simp

private def vec3Proj (i : Fin 3) : Vec3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma vec3Proj_apply (i : Fin 3) (x : Vec3) : vec3Proj i x = x i := rfl

private lemma inner_cylBasisPhi_rho (x : Vec3) : ⟪cylBasisPhi x, cylBasisRho x⟫ = 0 := by
  rw [real_inner_comm, inner_cylBasisRho_phi]

private lemma inner_cylBasisZ_rho (x : Vec3) : ⟪cylBasisZ, cylBasisRho x⟫ = 0 := by
  rw [real_inner_comm, inner_cylBasisRho_z]

private lemma inner_cylBasisZ_phi (x : Vec3) : ⟪cylBasisZ, cylBasisPhi x⟫ = 0 := by
  rw [real_inner_comm, inner_cylBasisPhi_z]

/-- Smoothness of `cylRadius` off the symmetry axis. -/
theorem contDiffAt_cylRadius {x : Vec3} (hρ : cylRadius x ≠ 0) :
    ContDiffAt ℝ ∞ cylRadius x := by
  have hpos : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
    intro h0; exact hρ (by rw [cylRadius, h0, Real.sqrt_zero])
  have h0 : ContDiff ℝ ∞ (fun y : Vec3 ↦ y 0) := (vec3Proj 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun y : Vec3 ↦ y 1) := (vec3Proj 1).contDiff
  exact (Real.contDiffAt_sqrt hpos).comp x ((h0.pow 2).add (h1.pow 2)).contDiffAt

/-- Smoothness of `cylCoords` off the symmetry axis. -/
theorem contDiffAt_cylCoords {x : Vec3} (hρ : cylRadius x ≠ 0) :
    ContDiffAt ℝ ∞ cylCoords x :=
  (contDiffAt_cylRadius hρ).prodMk (vec3Proj 2).contDiff.contDiffAt

/-- Fréchet derivative of `cylRadius` off the symmetry axis:
$D\rho(x)(v) = \langle e_\rho(x), v \rangle$. -/
theorem hasFDerivAt_cylRadius {x : Vec3} (hρ : cylRadius x ≠ 0) :
    HasFDerivAt cylRadius (innerSL ℝ (cylBasisRho x)) x := by
  have hρ_pos : 0 < cylRadius x := (cylRadius_ne_zero_iff x).mp hρ
  have hpos : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by linarith [cylRadius_sq x, sq_pos_of_pos hρ_pos]
  have hp0 : HasFDerivAt (fun y : Vec3 ↦ y 0) (vec3Proj 0) x := (vec3Proj 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : Vec3 ↦ y 1) (vec3Proj 1) x := (vec3Proj 1).hasFDerivAt
  have hsum : HasFDerivAt (fun y : Vec3 ↦ y 0 ^ 2 + y 1 ^ 2)
      ((2 * x 0) • vec3Proj 0 + (2 * x 1) • vec3Proj 1) x := by
    have h0 : HasFDerivAt (fun y : Vec3 ↦ y 0 ^ 2) ((2 * x 0) • vec3Proj 0) x := by
      simpa [Function.comp_def, pow_one, mul_comm] using
        (hasDerivAt_pow 2 (x 0)).comp_hasFDerivAt x hp0
    have h1 : HasFDerivAt (fun y : Vec3 ↦ y 1 ^ 2) ((2 * x 1) • vec3Proj 1) x := by
      simpa [Function.comp_def, pow_one, mul_comm] using
        (hasDerivAt_pow 2 (x 1)).comp_hasFDerivAt x hp1
    exact h0.add h1
  have hsqrt : HasFDerivAt cylRadius
      ((1 / (2 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2))) •
        ((2 * x 0) • vec3Proj 0 + (2 * x 1) • vec3Proj 1)) x :=
    (Real.hasDerivAt_sqrt hpos).comp_hasFDerivAt x hsum
  convert hsqrt using 1
  apply ContinuousLinearMap.ext; intro v
  simp only [innerSL_apply_apply, inner_vec3_eq, cylBasisRho_zero, cylBasisRho_one,
    cylBasisRho_two, smul_apply, add_apply, vec3Proj_apply, smul_eq_mul, cylRadius_def]
  field_simp [show Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≠ 0 from hρ]; ring

/-- Fréchet derivative of `cylBasisRho` off the symmetry axis:
$D e_\rho(x)(v) = \rho(x)^{-1} \langle e_\varphi(x), v \rangle e_\varphi(x)$. -/
theorem hasFDerivAt_cylBasisRho {x : Vec3} (hρ : cylRadius x ≠ 0) :
    HasFDerivAt cylBasisRho
      ((cylRadius x)⁻¹ • (innerSL ℝ (cylBasisPhi x)).smulRight (cylBasisPhi x)) x := by
  have hρ_fd := hasFDerivAt_cylRadius hρ
  have hinv : HasFDerivAt (fun y ↦ (cylRadius y)⁻¹)
      (-(cylRadius x ^ 2)⁻¹ • innerSL ℝ (cylBasisRho x)) x :=
    (hasDerivAt_inv hρ).comp_hasFDerivAt x hρ_fd
  have hc0 := (vec3Proj 0).hasFDerivAt.mul hinv
  have hc1 := (vec3Proj 1).hasFDerivAt.mul hinv
  have hc2 : HasFDerivAt (fun _ : Vec3 ↦ (0 : ℝ)) 0 x := hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x
  let e := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : HasFDerivAt (fun y : Vec3 ↦ (cylBasisRho y).ofLp)
      (ContinuousLinearMap.pi fun i ↦
        (vec3Proj i).comp ((cylRadius x)⁻¹ • (innerSL ℝ (cylBasisPhi x)).smulRight (cylBasisPhi x)))
      x := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · convert hc0 using 1
      · ext y; simp [cylBasisRho_zero, div_eq_mul_inv, vec3Proj_apply]
      · apply ContinuousLinearMap.ext; intro v
        simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          add_apply, vec3Proj_apply, innerSL_apply_apply, inner_vec3_eq, PiLp.smul_apply,
          smul_eq_mul, Fin.zero_eta, cylBasisPhi_zero, cylBasisPhi_one, cylBasisPhi_two,
          cylBasisRho_zero, cylBasisRho_one, cylBasisRho_two]
        have hsq := cylRadius_sq x; field_simp [hρ]; rw [hsq]; ring
    · convert hc1 using 1
      · ext y; simp [cylBasisRho_one, div_eq_mul_inv, vec3Proj_apply]
      · apply ContinuousLinearMap.ext; intro v
        simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          add_apply, vec3Proj_apply, innerSL_apply_apply, inner_vec3_eq, PiLp.smul_apply,
          smul_eq_mul, Fin.mk_one, cylBasisPhi_zero, cylBasisPhi_one, cylBasisPhi_two,
          cylBasisRho_zero, cylBasisRho_one, cylBasisRho_two]
        have hsq := cylRadius_sq x; field_simp [hρ]; rw [hsq]; ring
    · convert hc2 using 1
      · ext y; exact cylBasisRho_two y
      · apply ContinuousLinearMap.ext; intro v; simp [vec3Proj_apply, cylBasisPhi_two]
  convert e.hasFDerivAt.comp x hpi using 1
  · ext y i; rfl
  · apply ContinuousLinearMap.ext; intro v; ext i; simp [e, vec3Proj_apply]

/-- Fréchet derivative of `cylBasisPhi` off the symmetry axis:
$D e_\varphi(x)(v) = -\rho(x)^{-1} \langle e_\varphi(x), v \rangle e_\rho(x)$. -/
theorem hasFDerivAt_cylBasisPhi {x : Vec3} (hρ : cylRadius x ≠ 0) :
    HasFDerivAt cylBasisPhi
      (-((cylRadius x)⁻¹ • (innerSL ℝ (cylBasisPhi x)).smulRight (cylBasisRho x))) x := by
  have hρ_fd := hasFDerivAt_cylRadius hρ
  have hinv : HasFDerivAt (fun y ↦ (cylRadius y)⁻¹)
      (-(cylRadius x ^ 2)⁻¹ • innerSL ℝ (cylBasisRho x)) x :=
    (hasDerivAt_inv hρ).comp_hasFDerivAt x hρ_fd
  have hc0 := (vec3Proj 1).hasFDerivAt.neg.mul hinv
  have hc1 := (vec3Proj 0).hasFDerivAt.mul hinv
  have hc2 : HasFDerivAt (fun _ : Vec3 ↦ (0 : ℝ)) 0 x := hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x
  let e := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : HasFDerivAt (fun y : Vec3 ↦ (cylBasisPhi y).ofLp)
      (ContinuousLinearMap.pi fun i ↦ (vec3Proj i).comp
        (-((cylRadius x)⁻¹ • (innerSL ℝ (cylBasisPhi x)).smulRight (cylBasisRho x)))) x := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · convert hc0 using 1
      · ext y; simp [cylBasisPhi_zero, div_eq_mul_inv, vec3Proj_apply]
      · apply ContinuousLinearMap.ext; intro v
        simp only [ContinuousLinearMap.comp_apply, neg_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, add_apply, vec3Proj_apply, Pi.neg_apply,
          PiLp.neg_apply, PiLp.smul_apply, innerSL_apply_apply, inner_vec3_eq, smul_eq_mul,
          Fin.zero_eta, cylBasisPhi_zero, cylBasisPhi_one, cylBasisPhi_two,
          cylBasisRho_zero, cylBasisRho_one, cylBasisRho_two]
        have hsq := cylRadius_sq x; field_simp [hρ]; rw [hsq]; ring
    · convert hc1 using 1
      · ext y; simp [cylBasisPhi_one, div_eq_mul_inv, vec3Proj_apply]
      · apply ContinuousLinearMap.ext; intro v
        simp only [ContinuousLinearMap.comp_apply, neg_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, add_apply, vec3Proj_apply,
          PiLp.neg_apply, PiLp.smul_apply, innerSL_apply_apply, inner_vec3_eq, smul_eq_mul,
          Fin.mk_one, cylBasisPhi_zero, cylBasisPhi_one, cylBasisPhi_two,
          cylBasisRho_zero, cylBasisRho_one, cylBasisRho_two]
        have hsq := cylRadius_sq x; field_simp [hρ]; rw [hsq]; ring
    · convert hc2 using 1
      · ext y; exact cylBasisPhi_two y
      · apply ContinuousLinearMap.ext; intro v; simp [vec3Proj_apply, cylBasisRho_two]
  convert e.hasFDerivAt.comp x hpi using 1
  · ext y i; rfl
  · apply ContinuousLinearMap.ext; intro v; ext i; simp [e, vec3Proj_apply]

/-- Smoothness of `cylBasisRho` off the symmetry axis. -/
theorem contDiffAt_cylBasisRho {x : Vec3} (hρ : cylRadius x ≠ 0) :
    ContDiffAt ℝ ∞ cylBasisRho x := by
  have hρ_cd := contDiffAt_cylRadius hρ
  have hpi : ContDiffAt ℝ ∞ (fun y : Vec3 ↦ ![y 0 / cylRadius y, y 1 / cylRadius y, (0 : ℝ)]) x :=
    contDiffAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact (vec3Proj 0).contDiff.contDiffAt.div hρ_cd hρ
      · exact (vec3Proj 1).contDiff.contDiffAt.div hρ_cd hρ
      · exact contDiffAt_const
  exact ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.contDiffAt).comp
    x hpi

/-- Smoothness of `cylBasisPhi` off the symmetry axis. -/
theorem contDiffAt_cylBasisPhi {x : Vec3} (hρ : cylRadius x ≠ 0) :
    ContDiffAt ℝ ∞ cylBasisPhi x := by
  have hρ_cd := contDiffAt_cylRadius hρ
  have hpi : ContDiffAt ℝ ∞ (fun y : Vec3 ↦ ![-y 1 / cylRadius y, y 0 / cylRadius y, (0 : ℝ)]) x :=
    contDiffAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact (vec3Proj 1).contDiff.contDiffAt.neg.div hρ_cd hρ
      · exact (vec3Proj 0).contDiff.contDiffAt.div hρ_cd hρ
      · exact contDiffAt_const
  exact ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.contDiffAt).comp
    x hpi

/-! ### 2. Axisymmetric scalar and vector fields and differential operators -/

/-- Radial meridional partial derivative $\partial_\rho f(\rho, z)$ of $f : \mathbb{R}^2 \to
\mathbb{R}$. -/
def partialRho (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := deriv (fun r ↦ f (r, q.2)) q.1

/-- Axial meridional partial derivative $\partial_z f(\rho, z)$ of $f : \mathbb{R}^2 \to
\mathbb{R}$. -/
def partialZ (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := deriv (fun z ↦ f (q.1, z)) q.2

theorem partialRho_def (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialRho f q = deriv (fun r ↦ f (r, q.2)) q.1 := rfl

theorem partialZ_def (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialZ f q = deriv (fun z ↦ f (q.1, z)) q.2 := rfl

/-- Axisymmetric scalar field $x \mapsto f(\rho(x), z(x))$ on `Vec3`. -/
def axisymmetricScalarField (f : ℝ × ℝ → ℝ) (x : Vec3) : ℝ := f (cylCoords x)

@[simp, grind =]
theorem axisymmetricScalarField_apply (f : ℝ × ℝ → ℝ) (x : Vec3) :
    axisymmetricScalarField f x = f (cylRadius x, x 2) := rfl

/-- Axisymmetric vector field
$u(x) = u_\rho(\rho, z)\,e_\rho + u_\varphi(\rho, z)\,e_\varphi + u_z(\rho, z)\,e_z$ on `Vec3`. -/
def axisymmetricVecField (uρ uφ uz : ℝ × ℝ → ℝ) (x : Vec3) : Vec3 :=
  uρ (cylCoords x) • cylBasisRho x + uφ (cylCoords x) • cylBasisPhi x +
    uz (cylCoords x) • cylBasisZ

theorem axisymmetricVecField_def (uρ uφ uz : ℝ × ℝ → ℝ) (x : Vec3) :
    axisymmetricVecField uρ uφ uz x =
      uρ (cylCoords x) • cylBasisRho x + uφ (cylCoords x) • cylBasisPhi x +
        uz (cylCoords x) • cylBasisZ := rfl

theorem inner_axisymmetricVecField_cylBasisRho {uρ uφ uz : ℝ × ℝ → ℝ} {x : Vec3}
    (hρ : cylRadius x ≠ 0) :
    ⟪axisymmetricVecField uρ uφ uz x, cylBasisRho x⟫ = uρ (cylCoords x) := by
  simp only [axisymmetricVecField_def, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    inner_cylBasisRho_self hρ, inner_cylBasisPhi_rho, inner_cylBasisZ_rho, mul_one, mul_zero,
    add_zero]

theorem inner_axisymmetricVecField_cylBasisPhi {uρ uφ uz : ℝ × ℝ → ℝ} {x : Vec3}
    (hρ : cylRadius x ≠ 0) :
    ⟪axisymmetricVecField uρ uφ uz x, cylBasisPhi x⟫ = uφ (cylCoords x) := by
  simp only [axisymmetricVecField_def, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    inner_cylBasisRho_phi, inner_cylBasisPhi_self hρ, inner_cylBasisZ_phi, mul_one, mul_zero,
    zero_add, add_zero]

theorem inner_axisymmetricVecField_cylBasisZ {uρ uφ uz : ℝ × ℝ → ℝ} {x : Vec3} :
    ⟪axisymmetricVecField uρ uφ uz x, cylBasisZ⟫ = uz (cylCoords x) := by
  simp only [axisymmetricVecField_def, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    inner_cylBasisRho_z, inner_cylBasisPhi_z, inner_cylBasisZ_self, mul_one, mul_zero, zero_add]

/-- Euclidean norm squared of an axisymmetric vector field off the axis:
$\|u(x)\|^2 = u_\rho(\rho, z)^2 + u_\varphi(\rho, z)^2 + u_z(\rho, z)^2$. -/
theorem norm_sq_axisymmetricVecField {uρ uφ uz : ℝ × ℝ → ℝ} {x : Vec3} (hρ : cylRadius x ≠ 0) :
    ‖axisymmetricVecField uρ uφ uz x‖ ^ 2 =
      uρ (cylCoords x) ^ 2 + uφ (cylCoords x) ^ 2 + uz (cylCoords x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, axisymmetricVecField_def]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, inner_cylBasisRho_self hρ, inner_cylBasisPhi_self hρ,
    inner_cylBasisZ_self, inner_cylBasisRho_phi, inner_cylBasisPhi_rho, inner_cylBasisRho_z,
    inner_cylBasisZ_rho, inner_cylBasisPhi_z, inner_cylBasisZ_phi]
  ring

/-- Inner product of two axisymmetric vector fields off the axis. -/
theorem inner_axisymmetricVecField {uρ uφ uz vρ vφ vz : ℝ × ℝ → ℝ} {x : Vec3}
    (hρ : cylRadius x ≠ 0) :
    ⟪axisymmetricVecField uρ uφ uz x, axisymmetricVecField vρ vφ vz x⟫ =
      uρ (cylCoords x) * vρ (cylCoords x) + uφ (cylCoords x) * vφ (cylCoords x) +
        uz (cylCoords x) * vz (cylCoords x) := by
  simp only [axisymmetricVecField_def, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, inner_cylBasisRho_self hρ, inner_cylBasisPhi_self hρ,
    inner_cylBasisZ_self, inner_cylBasisRho_phi, inner_cylBasisPhi_rho, inner_cylBasisRho_z,
    inner_cylBasisZ_rho, inner_cylBasisPhi_z, inner_cylBasisZ_phi]
  ring

/-- Two axisymmetric vectors at the same off-axis point are equal iff their cylindrical components
agree. -/
theorem axisymmetricVecField_eq_iff {uρ uφ uz vρ vφ vz : ℝ × ℝ → ℝ} {x : Vec3}
    (hρ : cylRadius x ≠ 0) :
    axisymmetricVecField uρ uφ uz x = axisymmetricVecField vρ vφ vz x ↔
      uρ (cylCoords x) = vρ (cylCoords x) ∧ uφ (cylCoords x) = vφ (cylCoords x) ∧
        uz (cylCoords x) = vz (cylCoords x) := by
  constructor
  · intro heq
    refine ⟨?_, ?_, ?_⟩
    · rw [← inner_axisymmetricVecField_cylBasisRho (uρ := uρ) (uφ := uφ) (uz := uz) hρ, heq,
        inner_axisymmetricVecField_cylBasisRho hρ]
    · rw [← inner_axisymmetricVecField_cylBasisPhi (uρ := uρ) (uφ := uφ) (uz := uz) hρ, heq,
        inner_axisymmetricVecField_cylBasisPhi hρ]
    · rw [← inner_axisymmetricVecField_cylBasisZ (uρ := uρ) (uφ := uφ) (uz := uz), heq,
        inner_axisymmetricVecField_cylBasisZ]
  · rintro ⟨h1, h2, h3⟩; simp only [axisymmetricVecField_def, h1, h2, h3]

private lemma fderiv_pair_apply {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f q) (u v : ℝ) :
    fderiv ℝ f q (u, v) = u * partialRho f q + v * partialZ f q := by
  have huv : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have h1 : HasDerivAt (fun r ↦ f (r, q.2)) (fderiv ℝ f q (1, 0)) q.1 := by
    simpa [Function.comp_def] using
      (hf.hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left q.1 q.2)).hasDerivAt
  have h2 : HasDerivAt (fun z ↦ f (q.1, z)) (fderiv ℝ f q (0, 1)) q.2 := by
    simpa [Function.comp_def] using
      (hf.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).hasDerivAt
  rw [huv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, partialRho_def, partialZ_def,
    h1.deriv, h2.deriv]

/-- Fréchet derivative of an axisymmetric scalar field off the symmetry axis:
$D(f \circ (\rho, z))(x)(v) = \partial_\rho f\,\langle e_\rho, v \rangle +
\partial_z f\,\langle e_z, v \rangle$. -/
theorem hasFDerivAt_axisymmetricScalarField {f : ℝ × ℝ → ℝ} {x : Vec3}
    (hρ : cylRadius x ≠ 0) (hf : DifferentiableAt ℝ f (cylCoords x)) :
    HasFDerivAt (axisymmetricScalarField f)
      (innerSL ℝ (partialRho f (cylCoords x) • cylBasisRho x +
        partialZ f (cylCoords x) • cylBasisZ)) x := by
  have hcyl : HasFDerivAt cylCoords ((innerSL ℝ (cylBasisRho x)).prod (vec3Proj 2)) x :=
    (hasFDerivAt_cylRadius hρ).prodMk (vec3Proj 2).hasFDerivAt
  have hcomp : HasFDerivAt (axisymmetricScalarField f)
      ((fderiv ℝ f (cylCoords x)).comp ((innerSL ℝ (cylBasisRho x)).prod (vec3Proj 2))) x :=
    hf.hasFDerivAt.comp x hcyl
  convert hcomp using 1
  apply ContinuousLinearMap.ext; intro v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    innerSL_apply_apply, vec3Proj_apply, inner_add_left, inner_smul_left,
    RCLike.conj_to_real]
  rw [fderiv_pair_apply hf, show ⟪cylBasisZ, v⟫ = v 2 by rw [inner_vec3_eq]; simp]
  ring

/-- Gradient of an axisymmetric scalar field off the symmetry axis:
$\nabla(f \circ (\rho, z))(x) = \partial_\rho f(\rho, z)\,e_\rho(x) +
\partial_z f(\rho, z)\,e_z$. -/
theorem gradient_axisymmetricScalarField {f : ℝ × ℝ → ℝ} {x : Vec3}
    (hρ : cylRadius x ≠ 0) (hf : DifferentiableAt ℝ f (cylCoords x)) :
    ∇ (axisymmetricScalarField f) x =
      partialRho f (cylCoords x) • cylBasisRho x + partialZ f (cylCoords x) • cylBasisZ := by
  have hfd := (hasFDerivAt_axisymmetricScalarField hρ hf).fderiv
  rw [gradient, hfd]
  exact (InnerProductSpace.toDual ℝ Vec3).symm_apply_apply _

/-- Differentiability of an axisymmetric vector field off the symmetry axis. -/
theorem differentiableAt_axisymmetricVecField {uρ uφ uz : ℝ × ℝ → ℝ} {x : Vec3}
    (hρ : cylRadius x ≠ 0)
    (huρ : DifferentiableAt ℝ uρ (cylCoords x))
    (huφ : DifferentiableAt ℝ uφ (cylCoords x))
    (huz : DifferentiableAt ℝ uz (cylCoords x)) :
    DifferentiableAt ℝ (axisymmetricVecField uρ uφ uz) x :=
  (((hasFDerivAt_axisymmetricScalarField hρ huρ).differentiableAt.smul
    (hasFDerivAt_cylBasisRho hρ).differentiableAt).add
    ((hasFDerivAt_axisymmetricScalarField hρ huφ).differentiableAt.smul
      (hasFDerivAt_cylBasisPhi hρ).differentiableAt)).add
    ((hasFDerivAt_axisymmetricScalarField hρ huz).differentiableAt.smul (differentiableAt_const _))

/-- Smoothness of an axisymmetric vector field off the symmetry axis. -/
theorem contDiffAt_axisymmetricVecField {uρ uφ uz : ℝ × ℝ → ℝ} {x : Vec3}
    (hρ : cylRadius x ≠ 0)
    (huρ : ContDiffAt ℝ ∞ uρ (cylCoords x))
    (huφ : ContDiffAt ℝ ∞ uφ (cylCoords x))
    (huz : ContDiffAt ℝ ∞ uz (cylCoords x)) :
    ContDiffAt ℝ ∞ (axisymmetricVecField uρ uφ uz) x :=
  (((huρ.comp x (contDiffAt_cylCoords hρ)).smul (contDiffAt_cylBasisRho hρ)).add
    ((huφ.comp x (contDiffAt_cylCoords hρ)).smul (contDiffAt_cylBasisPhi hρ))).add
    ((huz.comp x (contDiffAt_cylCoords hρ)).smul contDiffAt_const)

/-- Fréchet derivative of an axisymmetric vector field applied to an arbitrary vector `v : Vec3`
off the symmetry axis. -/
theorem fderiv_axisymmetricVecField_apply {uρ uφ uz : ℝ × ℝ → ℝ} {x : Vec3}
    (hρ : cylRadius x ≠ 0)
    (huρ : DifferentiableAt ℝ uρ (cylCoords x))
    (huφ : DifferentiableAt ℝ uφ (cylCoords x))
    (huz : DifferentiableAt ℝ uz (cylCoords x)) (v : Vec3) :
    fderiv ℝ (axisymmetricVecField uρ uφ uz) x v =
      (partialRho uρ (cylCoords x) * ⟪cylBasisRho x, v⟫ +
        partialZ uρ (cylCoords x) * ⟪cylBasisZ, v⟫ -
        uφ (cylCoords x) / cylRadius x * ⟪cylBasisPhi x, v⟫) • cylBasisRho x +
      (partialRho uφ (cylCoords x) * ⟪cylBasisRho x, v⟫ +
        partialZ uφ (cylCoords x) * ⟪cylBasisZ, v⟫ +
        uρ (cylCoords x) / cylRadius x * ⟪cylBasisPhi x, v⟫) • cylBasisPhi x +
      (partialRho uz (cylCoords x) * ⟪cylBasisRho x, v⟫ +
        partialZ uz (cylCoords x) * ⟪cylBasisZ, v⟫) • cylBasisZ := by
  have h1 := (hasFDerivAt_axisymmetricScalarField hρ huρ).smul (hasFDerivAt_cylBasisRho hρ)
  have h2 := (hasFDerivAt_axisymmetricScalarField hρ huφ).smul (hasFDerivAt_cylBasisPhi hρ)
  have h3 := (hasFDerivAt_axisymmetricScalarField hρ huz).smul (hasFDerivAt_const cylBasisZ x)
  have hfd : fderiv ℝ (axisymmetricVecField uρ uφ uz) x = _ := ((h1.add h2).add h3).fderiv
  rw [hfd]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
    innerSL_apply_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    axisymmetricScalarField_apply, cylCoords_apply, smul_neg, smul_zero, zero_add]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Pointwise divergence of an axisymmetric vector field off the symmetry axis:
$\mathrm{div}\,u(x) = \partial_\rho u_\rho + \rho^{-1} u_\rho + \partial_z u_z$. -/
theorem pointwiseDiv_axisymmetricVecField {uρ uφ uz : ℝ × ℝ → ℝ} {x : Vec3}
    (hρ : cylRadius x ≠ 0)
    (huρ : DifferentiableAt ℝ uρ (cylCoords x))
    (huφ : DifferentiableAt ℝ uφ (cylCoords x))
    (huz : DifferentiableAt ℝ uz (cylCoords x)) :
    pointwiseDiv (axisymmetricVecField uρ uφ uz) x =
      partialRho uρ (cylCoords x) + uρ (cylCoords x) / cylRadius x +
        partialZ uz (cylCoords x) := by
  rw [pointwiseDiv_apply]
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace, Fin.sum_univ_three]
  have hdiag (i : Fin 3) :
      LinearMap.toMatrix b.toBasis b.toBasis
          (fderiv ℝ (axisymmetricVecField uρ uφ uz) x).toLinearMap i i =
        fderiv ℝ (axisymmetricVecField uρ uφ uz) x (b i) i := by
    simp [LinearMap.toMatrix_apply, b]
  simp only [Matrix.diag_apply, hdiag, fderiv_axisymmetricVecField_apply hρ huρ huφ huz]
  have hb00 : b 0 0 = 1 := by simp [b, EuclideanSpace.basisFun_apply]
  have hb01 : b 0 1 = 0 := by simp [b, EuclideanSpace.basisFun_apply]
  have hb02 : b 0 2 = 0 := by simp [b, EuclideanSpace.basisFun_apply]
  have hb10 : b 1 0 = 0 := by simp [b, EuclideanSpace.basisFun_apply]
  have hb11 : b 1 1 = 1 := by simp [b, EuclideanSpace.basisFun_apply]
  have hb12 : b 1 2 = 0 := by simp [b, EuclideanSpace.basisFun_apply]
  have hb20 : b 2 0 = 0 := by simp [b, EuclideanSpace.basisFun_apply]
  have hb21 : b 2 1 = 0 := by simp [b, EuclideanSpace.basisFun_apply]
  have hb22 : b 2 2 = 1 := by simp [b, EuclideanSpace.basisFun_apply]
  simp only [inner_vec3_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    hb00, hb01, hb02, hb10, hb11, hb12, hb20, hb21, hb22,
    cylBasisRho_zero, cylBasisRho_one, cylBasisRho_two,
    cylBasisPhi_zero, cylBasisPhi_one, cylBasisPhi_two,
    cylBasisZ_zero, cylBasisZ_one, cylBasisZ_two]
  have hsq := cylRadius_sq x
  field_simp [hρ]
  linear_combination (partialRho uρ (cylCoords x) * cylRadius x + uρ (cylCoords x)) * (-hsq)

/-- Directional convection $(u \cdot \nabla) u$ of an axisymmetric vector field off the axis:
$(u \cdot \nabla) u = (u_\rho \partial_\rho u_\rho + u_z \partial_z u_\rho
- \rho^{-1} u_\varphi^2) e_\rho
+ (u_\rho \partial_\rho u_\varphi + u_z \partial_z u_\varphi + \rho^{-1} u_\rho u_\varphi) e_\varphi
+ (u_\rho \partial_\rho u_z + u_z \partial_z u_z) e_z$. -/
theorem directionalConvection_axisymmetricVecField {uρ uφ uz : ℝ × ℝ → ℝ} {x : Vec3}
    (hρ : cylRadius x ≠ 0)
    (huρ : DifferentiableAt ℝ uρ (cylCoords x))
    (huφ : DifferentiableAt ℝ uφ (cylCoords x))
    (huz : DifferentiableAt ℝ uz (cylCoords x)) :
    directionalConvection (axisymmetricVecField uρ uφ uz) (axisymmetricVecField uρ uφ uz) x =
      (uρ (cylCoords x) * partialRho uρ (cylCoords x) +
        uz (cylCoords x) * partialZ uρ (cylCoords x) -
        uφ (cylCoords x) ^ 2 / cylRadius x) • cylBasisRho x +
      (uρ (cylCoords x) * partialRho uφ (cylCoords x) +
        uz (cylCoords x) * partialZ uφ (cylCoords x) +
        uρ (cylCoords x) * uφ (cylCoords x) / cylRadius x) • cylBasisPhi x +
      (uρ (cylCoords x) * partialRho uz (cylCoords x) +
        uz (cylCoords x) * partialZ uz (cylCoords x)) • cylBasisZ := by
  rw [directionalConvection_apply, fderiv_axisymmetricVecField_apply hρ huρ huφ huz]
  have hr : ⟪cylBasisRho x, axisymmetricVecField uρ uφ uz x⟫ = uρ (cylCoords x) := by
    rw [real_inner_comm, inner_axisymmetricVecField_cylBasisRho hρ]
  have hp : ⟪cylBasisPhi x, axisymmetricVecField uρ uφ uz x⟫ = uφ (cylCoords x) := by
    rw [real_inner_comm, inner_axisymmetricVecField_cylBasisPhi hρ]
  have hz : ⟪cylBasisZ, axisymmetricVecField uρ uφ uz x⟫ = uz (cylCoords x) := by
    rw [real_inner_comm, inner_axisymmetricVecField_cylBasisZ]
  rw [hr, hp, hz]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · congr 1; ring
  · congr 1; ring
  · congr 1; ring

/-! ### 3. Exact equivalence with the cylindrical axisymmetric Euler system -/

/-- The cylindrical axisymmetric Euler momentum equations at a meridional point $q = (\rho, z)$:
$$u_\rho \partial_\rho u_\rho + u_z \partial_z u_\rho - \frac{u_\varphi^2}{\rho} + \partial_\rho p
  = 0, \quad
  u_\rho \partial_\rho u_\varphi + u_z \partial_z u_\varphi + \frac{u_\rho u_\varphi}{\rho} = 0,
  \quad
  u_\rho \partial_\rho u_z + u_z \partial_z u_z + \partial_z p = 0.$$ -/
def IsAxisymmetricEulerMomentumAt (uρ uφ uz p : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Prop :=
  uρ q * partialRho uρ q + uz q * partialZ uρ q - uφ q ^ 2 / q.1 + partialRho p q = 0 ∧
  uρ q * partialRho uφ q + uz q * partialZ uφ q + uρ q * uφ q / q.1 = 0 ∧
  uρ q * partialRho uz q + uz q * partialZ uz q + partialZ p q = 0

@[simp, grind =]
theorem isAxisymmetricEulerMomentumAt_iff (uρ uφ uz p : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    IsAxisymmetricEulerMomentumAt uρ uφ uz p q ↔
      uρ q * partialRho uρ q + uz q * partialZ uρ q - uφ q ^ 2 / q.1 + partialRho p q = 0 ∧
      uρ q * partialRho uφ q + uz q * partialZ uφ q + uρ q * uφ q / q.1 = 0 ∧
      uρ q * partialRho uz q + uz q * partialZ uz q + partialZ p q = 0 := Iff.rfl

/-- The cylindrical axisymmetric divergence-free equation at a meridional point $q = (\rho, z)$:
$\partial_\rho u_\rho + \rho^{-1} u_\rho + \partial_z u_z = 0$. -/
def IsAxisymmetricDivergenceFreeAt (uρ uz : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Prop :=
  partialRho uρ q + uρ q / q.1 + partialZ uz q = 0

@[simp, grind =]
theorem isAxisymmetricDivergenceFreeAt_iff (uρ uz : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    IsAxisymmetricDivergenceFreeAt uρ uz q ↔
      partialRho uρ q + uρ q / q.1 + partialZ uz q = 0 := Iff.rfl

/-- **Exact equivalence for divergence-freeness**: an axisymmetric vector field is pointwise
divergence-free at an off-axis point $x$ if and only if
$\partial_\rho u_\rho + \rho^{-1} u_\rho + \partial_z u_z = 0$ at $(\rho(x), z(x))$. -/
theorem pointwiseDiv_eq_zero_iff_axisymmetric {uρ uφ uz : ℝ × ℝ → ℝ} {x : Vec3}
    (hρ : cylRadius x ≠ 0)
    (huρ : DifferentiableAt ℝ uρ (cylCoords x))
    (huφ : DifferentiableAt ℝ uφ (cylCoords x))
    (huz : DifferentiableAt ℝ uz (cylCoords x)) :
    pointwiseDiv (axisymmetricVecField uρ uφ uz) x = 0 ↔
      IsAxisymmetricDivergenceFreeAt uρ uz (cylCoords x) := by
  rw [pointwiseDiv_axisymmetricVecField hρ huρ huφ huz, isAxisymmetricDivergenceFreeAt_iff]; rfl

/-- **Exact equivalence for steady Euler momentum**: an axisymmetric pair $(u, p)$ satisfies the 3D
steady Euler momentum equation $(u \cdot \nabla) u = -\nabla p$ at an off-axis point $x$ if and
only if its meridional components satisfy the cylindrical axisymmetric Euler momentum system at
$(\rho(x), z(x))$. -/
theorem directionalConvection_eq_neg_gradient_iff_axisymmetric
    {uρ uφ uz p : ℝ × ℝ → ℝ} {x : Vec3} (hρ : cylRadius x ≠ 0)
    (huρ : DifferentiableAt ℝ uρ (cylCoords x))
    (huφ : DifferentiableAt ℝ uφ (cylCoords x))
    (huz : DifferentiableAt ℝ uz (cylCoords x))
    (hp : DifferentiableAt ℝ p (cylCoords x)) :
    directionalConvection (axisymmetricVecField uρ uφ uz) (axisymmetricVecField uρ uφ uz) x =
      -∇ (axisymmetricScalarField p) x ↔
      IsAxisymmetricEulerMomentumAt uρ uφ uz p (cylCoords x) := by
  rw [directionalConvection_axisymmetricVecField hρ huρ huφ huz,
    gradient_axisymmetricScalarField hρ hp]
  have hneg : -(partialRho p (cylCoords x) • cylBasisRho x +
      partialZ p (cylCoords x) • cylBasisZ) =
      axisymmetricVecField (fun q ↦ -partialRho p q) (fun _ ↦ 0) (fun q ↦ -partialZ p q) x := by
    simp only [axisymmetricVecField_def, zero_smul, add_zero, neg_smul, neg_add]
  have hlhs :
      (uρ (cylCoords x) * partialRho uρ (cylCoords x) +
        uz (cylCoords x) * partialZ uρ (cylCoords x) -
        uφ (cylCoords x) ^ 2 / cylRadius x) • cylBasisRho x +
      (uρ (cylCoords x) * partialRho uφ (cylCoords x) +
        uz (cylCoords x) * partialZ uφ (cylCoords x) +
        uρ (cylCoords x) * uφ (cylCoords x) / cylRadius x) • cylBasisPhi x +
      (uρ (cylCoords x) * partialRho uz (cylCoords x) +
        uz (cylCoords x) * partialZ uz (cylCoords x)) • cylBasisZ =
      axisymmetricVecField
        (fun q ↦ uρ q * partialRho uρ q + uz q * partialZ uρ q - uφ q ^ 2 / q.1)
        (fun q ↦ uρ q * partialRho uφ q + uz q * partialZ uφ q + uρ q * uφ q / q.1)
        (fun q ↦ uρ q * partialRho uz q + uz q * partialZ uz q) x := rfl
  rw [hneg, hlhs, axisymmetricVecField_eq_iff hρ, isAxisymmetricEulerMomentumAt_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, h2, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, h2, by linarith⟩

/-! ### 4. Poloidal stream-swirl fields and the Grad–Shafranov operator -/

/-- Radial component $u_\rho = -\rho^{-1} \partial_z \psi$ of a poloidal stream field. -/
def poloidalURho (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := -(partialZ ψ q) / q.1

/-- Azimuthal component $u_\varphi = \rho^{-1} b$ of a swirl profile $b(\rho, z)$. -/
def poloidalUPhi (b : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := b q / q.1

/-- Axial component $u_z = \rho^{-1} \partial_\rho \psi$ of a poloidal stream field. -/
def poloidalUZ (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := partialRho ψ q / q.1

/-- Axisymmetric poloidal stream-swirl velocity field
$u = (-\rho^{-1}\partial_z \psi)\,e_\rho + (\rho^{-1} b)\,e_\varphi +
(\rho^{-1}\partial_\rho \psi)\,e_z$ on `Vec3`. -/
def axisymmetricPoloidalSwirlVelocity (ψ b : ℝ × ℝ → ℝ) : Vec3 → Vec3 :=
  axisymmetricVecField (poloidalURho ψ) (poloidalUPhi b) (poloidalUZ ψ)

theorem poloidalURho_def (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    poloidalURho ψ q = -(partialZ ψ q) / q.1 := rfl

theorem poloidalUPhi_def (b : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    poloidalUPhi b q = b q / q.1 := rfl

theorem poloidalUZ_def (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    poloidalUZ ψ q = partialRho ψ q / q.1 := rfl

theorem axisymmetricPoloidalSwirlVelocity_def (ψ b : ℝ × ℝ → ℝ) (x : Vec3) :
    axisymmetricPoloidalSwirlVelocity ψ b x =
      axisymmetricVecField (poloidalURho ψ) (poloidalUPhi b) (poloidalUZ ψ) x := rfl

/-- Automatic tangency to level sets of the stream function $\psi$:
$\langle u(x), \nabla(\psi \circ (\rho, z))(x) \rangle = 0$ off the axis. -/
theorem inner_axisymmetricPoloidalSwirlVelocity_gradient_eq_zero
    {ψ b : ℝ × ℝ → ℝ} {x : Vec3} (hρ : cylRadius x ≠ 0)
    (hψ : DifferentiableAt ℝ ψ (cylCoords x)) :
    ⟪axisymmetricPoloidalSwirlVelocity ψ b x, ∇ (axisymmetricScalarField ψ) x⟫ = 0 := by
  rw [axisymmetricPoloidalSwirlVelocity_def, gradient_axisymmetricScalarField hρ hψ]
  have hgrad : partialRho ψ (cylCoords x) • cylBasisRho x +
      partialZ ψ (cylCoords x) • cylBasisZ =
      axisymmetricVecField (partialRho ψ) (fun _ ↦ 0) (partialZ ψ) x := by
    simp [axisymmetricVecField_def]
  rw [hgrad, inner_axisymmetricVecField hρ, poloidalURho_def, poloidalUZ_def]
  dsimp only [cylCoords_apply]; ring

/-- Automatic divergence-freeness of a $C^2$ poloidal stream-swirl field off the symmetry axis
via Clairaut symmetry of mixed partial derivatives. -/
theorem isAxisymmetricDivergenceFreeAt_poloidal {ψ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hq1 : q.1 ≠ 0) (hψ : ContDiffAt ℝ 2 ψ q) :
    IsAxisymmetricDivergenceFreeAt (poloidalURho ψ) (poloidalUZ ψ) q := by
  have hψ_fderiv : ContDiffAt ℝ 1 (fderiv ℝ ψ) q := hψ.fderiv_right (m := 1) (by norm_num)
  have hψ_fderiv_diff : DifferentiableAt ℝ (fderiv ℝ ψ) q :=
    hψ_fderiv.differentiableAt one_ne_zero
  have hd_z : HasDerivAt (fun r ↦ partialZ ψ (r, q.2))
      (fderiv ℝ (fderiv ℝ ψ) q (1, 0) (0, 1)) q.1 := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp q
      hψ_fderiv_diff.hasFDerivAt).comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)
    refine h1.hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [(show ContinuousAt (fun r : ℝ ↦ (r, q.2)) q.1 by fun_prop).eventually
      (hψ.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞))] with r hr
    have hdiff := hr.differentiableAt (by norm_num)
    simpa [partialZ_def, Function.comp_def] using
      (hdiff.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) r q.2)).hasDerivAt.deriv
  have hd_r : HasDerivAt (fun z ↦ partialRho ψ (q.1, z))
      (fderiv ℝ (fderiv ℝ ψ) q (0, 1) (1, 0)) q.2 := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp q
      hψ_fderiv_diff.hasFDerivAt).comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
    refine h1.hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [(show ContinuousAt (fun z : ℝ ↦ (q.1, z)) q.2 by fun_prop).eventually
      (hψ.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞))] with z hz
    have hdiff := hz.differentiableAt (by norm_num)
    simpa [partialRho_def, Function.comp_def] using
      (hdiff.hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 z)).hasDerivAt.deriv
  have hduρ : HasDerivAt (fun r ↦ poloidalURho ψ (r, q.2))
      ((-(fderiv ℝ (fderiv ℝ ψ) q (1, 0) (0, 1)) * q.1 - (-(partialZ ψ q)) * 1) / q.1 ^ 2) q.1 :=
    hd_z.fun_neg.fun_div (hasDerivAt_id q.1) hq1
  have hduz : HasDerivAt (fun z ↦ poloidalUZ ψ (q.1, z))
      (fderiv ℝ (fderiv ℝ ψ) q (0, 1) (1, 0) / q.1) q.2 :=
    hd_r.div_const q.1
  have hsymm : fderiv ℝ (fderiv ℝ ψ) q (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ ψ) q (0, 1) (1, 0) :=
    hψ.isSymmSndFDerivAt (by norm_num) (1, 0) (0, 1)
  rw [isAxisymmetricDivergenceFreeAt_iff, partialRho_def, partialZ_def, hduρ.deriv, hduz.deriv,
    poloidalURho_def, hsymm]
  field_simp [hq1]; ring

/-- Pointwise divergence of a $C^2$ poloidal stream-swirl velocity field vanishes off the axis. -/
theorem pointwiseDiv_axisymmetricPoloidalSwirlVelocity_eq_zero {ψ b : ℝ × ℝ → ℝ} {x : Vec3}
    (hρ : cylRadius x ≠ 0) (hψ : ContDiffAt ℝ 2 ψ (cylCoords x))
    (hb : DifferentiableAt ℝ b (cylCoords x)) :
    pointwiseDiv (axisymmetricPoloidalSwirlVelocity ψ b) x = 0 := by
  have hψ_fderiv : DifferentiableAt ℝ (fderiv ℝ ψ) (cylCoords x) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdiff_pRho : DifferentiableAt ℝ (partialRho ψ) (cylCoords x) := by
    refine (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).differentiableAt).comp _
      hψ_fderiv).congr_of_eventuallyEq ?_
    filter_upwards [hψ.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with w hw
    have hd := hw.differentiableAt (by norm_num)
    simpa [partialRho_def, Function.comp_def] using
      (hd.hasFDerivAt.comp w.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) w.1 w.2)).hasDerivAt.deriv
  have hdiff_pZ : DifferentiableAt ℝ (partialZ ψ) (cylCoords x) := by
    refine (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).differentiableAt).comp _
      hψ_fderiv).congr_of_eventuallyEq ?_
    filter_upwards [hψ.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with w hw
    have hd := hw.differentiableAt (by norm_num)
    simpa [partialZ_def, Function.comp_def] using
      (hd.hasFDerivAt.comp w.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2)).hasDerivAt.deriv
  have hinv_fst : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1⁻¹) (cylCoords x) :=
    ((hasDerivAt_inv (show (cylCoords x).1 ≠ 0 from hρ)).differentiableAt).comp
      (cylCoords x) (differentiableAt_fst (𝕜 := ℝ))
  have huρ : DifferentiableAt ℝ (poloidalURho ψ) (cylCoords x) := by
    convert hdiff_pZ.neg.mul hinv_fst using 1; ext q; simp [poloidalURho_def, div_eq_mul_inv]
  have huφ : DifferentiableAt ℝ (poloidalUPhi b) (cylCoords x) := by
    convert hb.mul hinv_fst using 1; ext q; simp [poloidalUPhi_def, div_eq_mul_inv]
  have huz : DifferentiableAt ℝ (poloidalUZ ψ) (cylCoords x) := by
    convert hdiff_pRho.mul hinv_fst using 1; ext q; simp [poloidalUZ_def, div_eq_mul_inv]
  change pointwiseDiv (axisymmetricVecField (poloidalURho ψ) (poloidalUPhi b) (poloidalUZ ψ)) x = 0
  rw [pointwiseDiv_eq_zero_iff_axisymmetric hρ huρ huφ huz]
  exact isAxisymmetricDivergenceFreeAt_poloidal hρ hψ

/-- **Azimuthal conservation for swirl functions of the stream function**: if $b(\rho, z) =
B(\psi(\rho, z))$ with $B$ differentiable at $\psi(q)$, then the azimuthal Euler equation
$u_\rho \partial_\rho u_\varphi + u_z \partial_z u_\varphi + \rho^{-1} u_\rho u_\varphi = 0$
holds identically at $q$ ($q.1 \neq 0$). -/
theorem azimuthalConvection_poloidal_eq_zero_of_comp {ψ : ℝ × ℝ → ℝ} {B : ℝ → ℝ} {q : ℝ × ℝ}
    (hq1 : q.1 ≠ 0) (hψ : DifferentiableAt ℝ ψ q) (hB : DifferentiableAt ℝ B (ψ q)) :
    poloidalURho ψ q * partialRho (poloidalUPhi (B ∘ ψ)) q +
      poloidalUZ ψ q * partialZ (poloidalUPhi (B ∘ ψ)) q +
      poloidalURho ψ q * poloidalUPhi (B ∘ ψ) q / q.1 = 0 := by
  have hψr : HasDerivAt (fun r ↦ ψ (r, q.2)) (partialRho ψ q) q.1 := by
    have h := (hψ.hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)).hasDerivAt
    rwa [← h.deriv] at h
  have hψz : HasDerivAt (fun z ↦ ψ (q.1, z)) (partialZ ψ q) q.2 := by
    have h := (hψ.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).hasDerivAt
    rwa [← h.deriv] at h
  have hBr : HasDerivAt (fun r ↦ (B ∘ ψ) (r, q.2)) (deriv B (ψ q) * partialRho ψ q) q.1 :=
    hB.hasDerivAt.comp q.1 hψr
  have hBz : HasDerivAt (fun z ↦ (B ∘ ψ) (q.1, z)) (deriv B (ψ q) * partialZ ψ q) q.2 :=
    hB.hasDerivAt.comp q.2 hψz
  have huφr : HasDerivAt (fun r ↦ poloidalUPhi (B ∘ ψ) (r, q.2))
      ((deriv B (ψ q) * partialRho ψ q * q.1 - B (ψ q) * 1) / q.1 ^ 2) q.1 :=
    hBr.fun_div (hasDerivAt_id q.1) hq1
  have huφz : HasDerivAt (fun z ↦ poloidalUPhi (B ∘ ψ) (q.1, z))
      (deriv B (ψ q) * partialZ ψ q / q.1) q.2 :=
    hBz.div_const q.1
  rw [partialRho_def, partialZ_def, huφr.deriv, huφz.deriv,
    poloidalURho_def, poloidalUPhi_def, poloidalUZ_def]
  simp only [Function.comp_apply]
  field_simp [hq1]; ring

/-- The Grad–Shafranov elliptic differential operator
$\Delta^* \psi(\rho, z) = \partial_{\rho\rho} \psi(\rho, z) + \partial_{zz} \psi(\rho, z) -
\rho^{-1} \partial_\rho \psi(\rho, z)$ in meridional coordinates. -/
def gradShafranovOp (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  partialRho (partialRho ψ) q + partialZ (partialZ ψ) q - partialRho ψ q / q.1

theorem gradShafranovOp_def (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    gradShafranovOp ψ q =
      partialRho (partialRho ψ) q + partialZ (partialZ ψ) q - partialRho ψ q / q.1 := rfl

/-! ### 5. Nontrivial positive and negative witnesses -/

/-- **Positive witness (solid-body / pure swirl vortex)**: $u_\rho = 0$,
$u_\varphi(\rho, z) = \rho$, $u_z = 0$ with centrifugal pressure $p(\rho, z) = \frac{1}{2} \rho^2$
satisfies both the cylindrical axisymmetric Euler momentum system and divergence-freeness at every
off-axis point. -/
theorem isAxisymmetricEuler_solidBodySwirl {x : Vec3} (hρ : cylRadius x ≠ 0) :
    directionalConvection
      (axisymmetricVecField (fun _ ↦ 0) Prod.fst (fun _ ↦ 0))
      (axisymmetricVecField (fun _ ↦ 0) Prod.fst (fun _ ↦ 0)) x =
        -∇ (axisymmetricScalarField (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * q.1 ^ 2)) x ∧
    pointwiseDiv (axisymmetricVecField (fun _ ↦ 0) Prod.fst (fun _ ↦ 0)) x = 0 := by
  have h1 : DifferentiableAt ℝ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (cylCoords x) := differentiableAt_const 0
  have h2 : DifferentiableAt ℝ (Prod.fst : ℝ × ℝ → ℝ) (cylCoords x) := differentiableAt_fst
  have hp : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * q.1 ^ 2) (cylCoords x) := by
    fun_prop
  rw [directionalConvection_eq_neg_gradient_iff_axisymmetric hρ h1 h2 h1 hp,
    pointwiseDiv_eq_zero_iff_axisymmetric hρ h1 h2 h1]
  have hdp_r : partialRho (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * q.1 ^ 2) (cylCoords x) =
      cylRadius x := by
    have hd : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) (cylRadius x) (cylRadius x) := by
      convert ((hasDerivAt_pow 2 (cylRadius x)).const_mul (1 / 2 : ℝ)) using 1; ring
    exact hd.deriv
  have hdp_z : partialZ (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * q.1 ^ 2) (cylCoords x) = 0 :=
    (hasDerivAt_const (x 2) ((1 / 2 : ℝ) * cylRadius x ^ 2)).deriv
  have hd0_r : partialRho (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (cylCoords x) = 0 := by simp [partialRho_def]
  have hd0_z : partialZ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (cylCoords x) = 0 := by simp [partialZ_def]
  rw [isAxisymmetricEulerMomentumAt_iff, isAxisymmetricDivergenceFreeAt_iff, hdp_r, hdp_z,
    hd0_r, hd0_z]
  refine ⟨⟨?_, by ring, by ring⟩, by ring⟩
  dsimp only [cylCoords_apply]; field_simp [hρ]; ring

/-- **Negative witness**: the purely radial dilation $u_\rho(\rho, z) = \rho$, $u_\varphi = u_z = 0$
has divergence $2 \neq 0$ at every off-axis point and is therefore not axisymmetric
divergence-free. -/
theorem not_isAxisymmetricDivergenceFreeAt_radialDilation {q : ℝ × ℝ} (hq1 : q.1 ≠ 0) :
    ¬ IsAxisymmetricDivergenceFreeAt Prod.fst (fun _ ↦ 0) q := by
  rw [isAxisymmetricDivergenceFreeAt_iff]
  have h1 : partialRho (Prod.fst : ℝ × ℝ → ℝ) q = 1 := by simp [partialRho_def]
  have h2 : partialZ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) q = 0 := by simp [partialZ_def]
  rw [h1, h2, div_self hq1]; norm_num

end TauCeti.PDE
