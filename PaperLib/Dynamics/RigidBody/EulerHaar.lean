module

public import PaperLib.Dynamics.RigidBody.EulerAngles
public import PaperLib.MeasureTheory.Group.SpecialOrthogonal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Trigonometric.UnitInterval
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Z-Y-Z Euler Angles and Haar Measure Uniformity on $\mathbb{S}^2$ and $\mathrm{SO}(3)$

Domain-agnostic $Z$–$Y$–$Z$ Euler-angle parametrization of $\mathrm{SO}(3)$, spherical
area-preserving parametrization of $\mathbb{S}^2$, and exact Haar-uniformity pushforward theorems
for $\mathrm{SO}(2)$ and $\mathrm{SO}(3)$:

1. **Proper $Z$–$Y$–$Z$ Euler angles (`Dynamics`)**:
   `Dynamics.eulerZYZ` ($R_z(\varphi) R_y(\theta) R_z(\alpha)$), $\mathrm{SO}(3)$ membership,
   continuity, conjugation equivalence with $Z$–$X$–$Z$ Euler angles via
   $R_z(\pi/2) R_x(\theta) R_z(-\pi/2) = R_y(\theta)$, action on $e_2 = (0, 0, 1)^\top$, and
   global $\mathrm{SO}(3)$ surjectivity `Dynamics.exists_eulerZYZ_eq`.
2. **Spherical parametrization pushforward (`Matrix.SpecialOrthogonalGroup`)**:
   `Matrix.SpecialOrthogonalGroup.sphereParamZYZ` sending $(\varphi, p) \mapsto
   (\sin(\arccos p)\cos\varphi, \sin(\arccos p)\sin\varphi, \cos(\arccos p))$ on $\mathbb{S}^2$,
   and the exact surface-measure pushforward `map_sphereParamZYZ_uniformMeasure` identifying the
   product of `Uniform(0, 2\pi)` and `Uniform(-1, 1)` with `uniformSphereMeasure` via the 3D
   cone-volume formula and Jacobian change of variables.
3. **$\mathrm{SO}(2)$ and $\mathrm{SO}(3)$ Haar uniformity (`Matrix.SpecialOrthogonalGroup`)**:
   `map_so2Rotation_uniformMeasure` pushing `Uniform(0, 2\pi)` to `haarProbMeasure 2`, the
   $\mathrm{SO}(3)$-valued Euler map `eulerZYZSO`, quotient disintegration identifying the
   pushforward of `Uniform(0, 2\pi) \otimes Uniform(-1, 1) \otimes Uniform(0, 2\pi)` with
   `haarProbMeasure 3` (`map_eulerZYZSO_uniformMeasure`), standard $[0, 1]^3$ uniform sampling
   (`map_eulerZYZSO_uniformUnitCube`), and iterated Haar integration
   (`integral_haarProbMeasure_fin_three`).
4. **Random-variable law wrappers (`ProbabilityTheory`)**:
   `ProbabilityTheory.HasLaw.sphereParamZYZ_of_indep`,
   `ProbabilityTheory.HasLaw.eulerZYZSO_of_indep`,
   `ProbabilityTheory.HasLaw.eulerZYZSO_of_indep_unit`, and
   `ProbabilityTheory.HasLaw.actSphere_northPole_of_haarProbMeasure`.
5. **Non-vacuity and sharpness witnesses (`Matrix.SpecialOrthogonalGroup`)**:
   explicit angle witness for `Dynamics.eulerZYZ_mulVec_e2`, north-pole marginal uniformity
   `map_actSphere_northPole_haarProbMeasure`, and quantitative non-uniformity of naive uniform
   sampling $\theta \sim \mathrm{Uniform}(0, \pi)$ via $\mathbb{E}[R_{22}^2] = \frac{1}{2} \neq
   \frac{1}{3} = \mathbb{E}_{\mathrm{Haar}}[R_{22}^2]$.

## Main declarations

- **Z-Y-Z Euler angles**: `Dynamics.eulerZYZ`, `Dynamics.eulerZYZ_def`, `Dynamics.eulerZYZ_apply`,
  `Dynamics.eulerZYZ_zero`, `Dynamics.continuous_rotMatY`, `Dynamics.continuous_rotMatZ`,
  `Dynamics.continuous_eulerZYZ`, `Dynamics.eulerZYZ_mem_specialOrthogonalGroup`,
  `Dynamics.rotMatZ_pi_div_two_mul_rotMatX_mul_rotMatZ_neg`, `Dynamics.eulerZYZ_eq_eulerZXZ`,
  `Dynamics.eulerZYZ_mulVec_e2`, `Dynamics.exists_eulerZYZ_eq`.
- **Spherical pushforward**: `Matrix.SpecialOrthogonalGroup.sphereParamZYZ`,
  `Matrix.SpecialOrthogonalGroup.sphereParamZYZ_def`,
  `Matrix.SpecialOrthogonalGroup.coe_sphereParamZYZ`,
  `Matrix.SpecialOrthogonalGroup.coe_sphereParamZYZ_apply`,
  `Matrix.SpecialOrthogonalGroup.coe_sphereParamZYZ_of_mem_Icc`,
  `Matrix.SpecialOrthogonalGroup.continuous_sphereParamZYZ`,
  `Matrix.SpecialOrthogonalGroup.map_sphereParamZYZ_uniformMeasure`.
- **$\mathrm{SO}(2)$ and $\mathrm{SO}(3)$ Haar uniformity**:
  `Matrix.SpecialOrthogonalGroup.map_so2Rotation_uniformMeasure`,
  `Matrix.SpecialOrthogonalGroup.stabilizerEmb_so2Rotation`,
  `Matrix.SpecialOrthogonalGroup.eulerZYZSO`,
  `Matrix.SpecialOrthogonalGroup.eulerZYZSO_def`,
  `Matrix.SpecialOrthogonalGroup.coe_eulerZYZSO`,
  `Matrix.SpecialOrthogonalGroup.continuous_eulerZYZSO`,
  `Matrix.SpecialOrthogonalGroup.measurable_eulerZYZSO`,
  `Matrix.SpecialOrthogonalGroup.map_eulerZYZSO_uniformMeasure`,
  `Matrix.SpecialOrthogonalGroup.map_eulerZYZSO_uniformUnitCube`,
  `Matrix.SpecialOrthogonalGroup.integral_haarProbMeasure_fin_three`.
- **Random-variable laws & witnesses**: `ProbabilityTheory.HasLaw.sphereParamZYZ_of_indep`,
  `ProbabilityTheory.HasLaw.eulerZYZSO_of_indep`,
  `ProbabilityTheory.HasLaw.eulerZYZSO_of_indep_unit`,
  `ProbabilityTheory.HasLaw.actSphere_northPole_of_haarProbMeasure`,
  `Matrix.SpecialOrthogonalGroup.eulerZYZ_mulVec_e2_witness`,
  `Matrix.SpecialOrthogonalGroup.map_actSphere_northPole_haarProbMeasure`,
  `Matrix.SpecialOrthogonalGroup.integral_sq_entry_two_two_haarProbMeasure`,
  `Matrix.SpecialOrthogonalGroup.integral_sq_entry_two_two_naiveEuler`,
  `Matrix.SpecialOrthogonalGroup.map_naiveEulerZYZ_ne_haarProbMeasure`.
-/

@[expose] public section

noncomputable section

namespace Dynamics

open Matrix
open scoped Matrix

/-! ### 1. Proper $Z$–$Y$–$Z$ Euler Angles -/

section EulerZYZ

/-- Continuity of the elementary rotation matrix `Dynamics.rotMatY`. -/
@[continuity, fun_prop]
theorem continuous_rotMatY : Continuous rotMatY := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [rotMatY_apply]
  · exact Real.continuous_cos
  · exact continuous_const
  · exact Real.continuous_sin
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact Real.continuous_sin.neg
  · exact continuous_const
  · exact Real.continuous_cos

/-- Continuity of the elementary rotation matrix `Dynamics.rotMatZ`. -/
@[continuity, fun_prop]
theorem continuous_rotMatZ : Continuous rotMatZ := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [rotMatZ_apply]
  · exact Real.continuous_cos
  · exact Real.continuous_sin.neg
  · exact continuous_const
  · exact Real.continuous_sin
  · exact Real.continuous_cos
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

/-- Proper $Z$–$Y$–$Z$ Euler-angle rotation matrix
`rotMatZ φ * rotMatY θ * rotMatZ α`. -/
def eulerZYZ (φ θ α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotMatZ φ * rotMatY θ * rotMatZ α

/-- Definitional expansion of `Dynamics.eulerZYZ`. -/
theorem eulerZYZ_def (φ θ α : ℝ) :
    eulerZYZ φ θ α = rotMatZ φ * rotMatY θ * rotMatZ α := rfl

/-- Entry `(i, j)` of `Dynamics.eulerZYZ φ θ α`. -/
@[simp, grind =]
theorem eulerZYZ_apply (φ θ α : ℝ) (i j : Fin 3) :
    eulerZYZ φ θ α i j = (rotMatZ φ * rotMatY θ * rotMatZ α) i j := rfl

/-- Zero Z-Y-Z Euler angles yield the identity matrix. -/
@[simp]
theorem eulerZYZ_zero : eulerZYZ 0 0 0 = 1 := by
  simp [eulerZYZ_def]

/-- Continuity of `eulerZYZ` in arbitrary continuous angle functions. -/
@[continuity, fun_prop]
theorem continuous_eulerZYZ {X : Type*} [TopologicalSpace X] {φ θ α : X → ℝ}
    (hφ : Continuous φ) (hθ : Continuous θ) (hα : Continuous α) :
    Continuous fun x ↦ eulerZYZ (φ x) (θ x) (α x) := by
  change Continuous fun x ↦ rotMatZ (φ x) * rotMatY (θ x) * rotMatZ (α x)
  exact ((continuous_rotMatZ.comp hφ).matrix_mul (continuous_rotMatY.comp hθ)).matrix_mul
    (continuous_rotMatZ.comp hα)

/-- Every $Z$–$Y$–$Z$ Euler-angle matrix lies in `SO(3)`. -/
theorem eulerZYZ_mem_specialOrthogonalGroup (φ θ α : ℝ) :
    eulerZYZ φ θ α ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (rotMatZ_mem_specialOrthogonalGroup φ)
      (rotMatY_mem_specialOrthogonalGroup θ))
    (rotMatZ_mem_specialOrthogonalGroup α)

/-- Conjugating `rotMatX θ` by `rotMatZ (π / 2)` yields `rotMatY θ`. -/
theorem rotMatZ_pi_div_two_mul_rotMatX_mul_rotMatZ_neg (θ : ℝ) :
    rotMatZ (Real.pi / 2) * rotMatX θ * rotMatZ (-(Real.pi / 2)) = rotMatY θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Equivalence between proper $Z$–$Y$–$Z$ and $Z$–$X$–$Z$ Euler angles:
`eulerZYZ φ θ α = eulerZXZ (φ + π / 2) θ (α - π / 2)`. -/
theorem eulerZYZ_eq_eulerZXZ (φ θ α : ℝ) :
    eulerZYZ φ θ α = eulerZXZ (φ + Real.pi / 2) θ (α - Real.pi / 2) := by
  calc
    eulerZYZ φ θ α = rotMatZ φ * rotMatY θ * rotMatZ α := rfl
    _ = rotMatZ φ * (rotMatZ (Real.pi / 2) * rotMatX θ * rotMatZ (-(Real.pi / 2))) *
          rotMatZ α := by
      rw [rotMatZ_pi_div_two_mul_rotMatX_mul_rotMatZ_neg]
    _ = (rotMatZ φ * rotMatZ (Real.pi / 2)) * rotMatX θ *
          (rotMatZ (-(Real.pi / 2)) * rotMatZ α) := by
      simp only [Matrix.mul_assoc]
    _ = eulerZXZ (φ + Real.pi / 2) θ (α - Real.pi / 2) := by
      rw [eulerZXZ_def, rotMatZ_add, sub_eq_add_neg, add_comm α (-(Real.pi / 2)), rotMatZ_add]

/-- Action of `rotMatZ φ * rotMatY θ` on the basis vector `![0, 0, 1]`. -/
theorem rotMatZ_mul_rotMatY_mulVec_e2 (φ θ : ℝ) :
    (rotMatZ φ * rotMatY θ) *ᵥ ![0, 0, 1] =
      ![Real.cos φ * Real.sin θ, Real.sin φ * Real.sin θ, Real.cos θ] := by
  ext i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, rotMatZ_apply,
      rotMatY_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;>
    ring

/-- Action of `eulerZYZ φ θ α` on the basis vector `![0, 0, 1]`:
`eulerZYZ φ θ α *ᵥ ![0, 0, 1] = ![cos φ * sin θ, sin φ * sin θ, cos θ]`. -/
theorem eulerZYZ_mulVec_e2 (φ θ α : ℝ) :
    eulerZYZ φ θ α *ᵥ ![0, 0, 1] =
      ![Real.cos φ * Real.sin θ, Real.sin φ * Real.sin θ, Real.cos θ] := by
  have hz : rotMatZ α *ᵥ ![0, 0, 1] = ![0, 0, 1] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [eulerZYZ_def, ← Matrix.mulVec_mulVec, hz, rotMatZ_mul_rotMatY_mulVec_e2]

/-- Entry `(0, 2)` of `eulerZYZ φ θ α`. -/
theorem eulerZYZ_zero_two (φ θ α : ℝ) : eulerZYZ φ θ α 0 2 = Real.cos φ * Real.sin θ := by
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
    congrFun (eulerZYZ_mulVec_e2 φ θ α) 0

/-- Entry `(1, 2)` of `eulerZYZ φ θ α`. -/
theorem eulerZYZ_one_two (φ θ α : ℝ) : eulerZYZ φ θ α 1 2 = Real.sin φ * Real.sin θ := by
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
    congrFun (eulerZYZ_mulVec_e2 φ θ α) 1

/-- Entry `(2, 2)` of `eulerZYZ φ θ α`. -/
theorem eulerZYZ_two_two (φ θ α : ℝ) : eulerZYZ φ θ α 2 2 = Real.cos θ := by
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
    congrFun (eulerZYZ_mulVec_e2 φ θ α) 2

/-- **Global surjectivity of Z-Y-Z Euler angles onto `SO(3)`**: every matrix
`R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ` admits angles `(φ, θ, α)` with `0 ≤ θ ≤ π`
and `eulerZYZ φ θ α = R`. -/
theorem exists_eulerZYZ_eq {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ φ θ α : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi ∧ eulerZYZ φ θ α = R := by
  obtain ⟨φ', θ, α', hθ0, hθpi, h⟩ := exists_eulerZXZ_eq hR
  refine ⟨φ' - Real.pi / 2, θ, α' + Real.pi / 2, hθ0, hθpi, ?_⟩
  rw [eulerZYZ_eq_eulerZXZ]
  simpa [sub_add_cancel, add_sub_cancel_right] using h

end EulerZYZ

end Dynamics

namespace Matrix.SpecialOrthogonalGroup

open scoped InnerProductSpace ENNReal Matrix Pointwise
open MeasureTheory Metric Set

/-! ### 2. Spherical Parametrization and Surface-Measure Pushforward -/

section SphereParametrization

/-- Spherical Z-Y-Z parametrization of the unit sphere $\mathbb{S}^2 \subset \mathbb{R}^3$,
mapping `(φ, p)` to `(sin(arccos p) cos φ, sin(arccos p) sin φ, cos(arccos p))`. -/
def sphereParamZYZ (q : ℝ × ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2
      ![Real.sin (Real.arccos q.2) * Real.cos q.1,
        Real.sin (Real.arccos q.2) * Real.sin q.1,
        Real.cos (Real.arccos q.2)], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Real.sqrt_eq_one]
    have h1 : Real.cos q.1 ^ 2 + Real.sin q.1 ^ 2 = 1 := Real.cos_sq_add_sin_sq q.1
    have h2 : Real.sin (Real.arccos q.2) ^ 2 + Real.cos (Real.arccos q.2) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (Real.arccos q.2)
    linear_combination (Real.sin (Real.arccos q.2) ^ 2) * h1 + h2⟩

/-- Definitional expansion of `sphereParamZYZ`. -/
theorem sphereParamZYZ_def (q : ℝ × ℝ) :
    sphereParamZYZ q =
      ⟨WithLp.toLp 2
          ![Real.sin (Real.arccos q.2) * Real.cos q.1,
            Real.sin (Real.arccos q.2) * Real.sin q.1,
            Real.cos (Real.arccos q.2)],
        (sphereParamZYZ q).2⟩ := rfl

/-- Embedded Euclidean vector of `sphereParamZYZ q`. -/
theorem coe_sphereParamZYZ (q : ℝ × ℝ) :
    (sphereParamZYZ q : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2
        ![Real.sin (Real.arccos q.2) * Real.cos q.1,
          Real.sin (Real.arccos q.2) * Real.sin q.1,
          Real.cos (Real.arccos q.2)] := rfl

/-- Coordinatewise formula for `sphereParamZYZ q`. -/
@[simp, grind =]
theorem coe_sphereParamZYZ_apply (q : ℝ × ℝ) (i : Fin 3) :
    (sphereParamZYZ q : EuclideanSpace ℝ (Fin 3)).ofLp i =
      ![Real.sin (Real.arccos q.2) * Real.cos q.1,
        Real.sin (Real.arccos q.2) * Real.sin q.1,
        Real.cos (Real.arccos q.2)] i := rfl

/-- Explicit radical form of `sphereParamZYZ q` for `q.2 ∈ [-1, 1]`. -/
theorem coe_sphereParamZYZ_of_mem_Icc {q : ℝ × ℝ} (hq : q.2 ∈ Set.Icc (-1) 1) :
    (sphereParamZYZ q : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2
        ![Real.sqrt (1 - q.2 ^ 2) * Real.cos q.1,
          Real.sqrt (1 - q.2 ^ 2) * Real.sin q.1,
          q.2] := by
  rw [coe_sphereParamZYZ, Real.sin_arccos q.2, Real.cos_arccos hq.1 hq.2]

/-- Continuity of `sphereParamZYZ`. -/
@[continuity, fun_prop]
theorem continuous_sphereParamZYZ : Continuous sphereParamZYZ := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  fin_cases i
  · exact (Real.continuous_sin.comp (Real.continuous_arccos.comp continuous_snd)).mul
      (Real.continuous_cos.comp continuous_fst)
  · exact (Real.continuous_sin.comp (Real.continuous_arccos.comp continuous_snd)).mul
      (Real.continuous_sin.comp continuous_fst)
  · exact Real.continuous_cos.comp (Real.continuous_arccos.comp continuous_snd)

private def sphericalConeMap (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * Real.sqrt (1 - x 2 ^ 2) * Real.cos (x 1),
    x 0 * Real.sqrt (1 - x 2 ^ 2) * Real.sin (x 1),
    x 0 * x 2]

private def sphericalConeJacobianMatrix (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let ρ := Real.sqrt (1 - x 2 ^ 2)
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ρ * Real.cos (x 1)
    | 0, 1 => -x 0 * ρ * Real.sin (x 1)
    | 0, 2 => x 0 * (-x 2 / ρ) * Real.cos (x 1)
    | 1, 0 => ρ * Real.sin (x 1)
    | 1, 1 => x 0 * ρ * Real.cos (x 1)
    | 1, 2 => x 0 * (-x 2 / ρ) * Real.sin (x 1)
    | 2, 0 => x 2
    | 2, 1 => 0
    | 2, 2 => x 0

private lemma hasFDerivAt_sphericalConeMap {x : Fin 3 → ℝ} (hx2 : -1 < x 2 ∧ x 2 < 1) :
    HasFDerivAt sphericalConeMap
      (Matrix.toLin' (sphericalConeJacobianMatrix x)).toContinuousLinearMap x := by
  have hpos : 0 < 1 - x 2 ^ 2 := by nlinarith
  have hne : 1 - x 2 ^ 2 ≠ 0 := hpos.ne'
  have hρne : Real.sqrt (1 - x 2 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 2
  have hp0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1) p1 x := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2) p2 x := p2.hasFDerivAt
  have hsqrt : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.sqrt (1 - y 2 ^ 2))
      ((-x 2 / Real.sqrt (1 - x 2 ^ 2)) • p2) x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x 2)) (x 2) := by
      simpa using ((hasDerivAt_id (x 2)).pow 2).const_sub (1 : ℝ)
    have hcomp := (hsub.sqrt hne).comp_hasFDerivAt x hp2
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, div_eq_inv_mul]
    ring
  have hcos : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.cos (y 1))
      ((-Real.sin (x 1)) • p1) x := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x hp1
  have hsin : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.sin (y 1))
      ((Real.cos (x 1)) • p1) x := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x hp1
  refine hasFDerivAt_pi'' fun i ↦ ?_
  fin_cases i
  · refine (((hp0.mul hsqrt).mul hcos).congr_fderiv ?_)
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, sphericalConeJacobianMatrix, Matrix.of_apply, Fin.isValue,
      add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, p0, p1, p2]
    ring
  · refine (((hp0.mul hsqrt).mul hsin).congr_fderiv ?_)
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, sphericalConeJacobianMatrix, Matrix.of_apply, Fin.isValue,
      add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, p0, p1, p2]
    ring
  · refine ((hp0.mul hp2).congr_fderiv ?_)
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, sphericalConeJacobianMatrix, Matrix.of_apply, Fin.isValue,
      add_apply, smul_apply, smul_eq_mul, p0, p2]
    ring

private lemma det_sphericalConeJacobianMatrix {x : Fin 3 → ℝ} (hx2 : -1 < x 2 ∧ x 2 < 1) :
    (Matrix.toLin' (sphericalConeJacobianMatrix x)).toContinuousLinearMap.det = x 0 ^ 2 := by
  have hpos : 0 < 1 - x 2 ^ 2 := by nlinarith
  have hρne : Real.sqrt (1 - x 2 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  set ρ := Real.sqrt (1 - x 2 ^ 2)
  have hρsq : ρ ^ 2 = 1 - x 2 ^ 2 := Real.sq_sqrt hpos.le
  rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin',
    Matrix.det_fin_three]
  simp only [sphericalConeJacobianMatrix, Matrix.of_apply, Fin.isValue]
  have ht4 : -x 0 * ρ * Real.sin (x 1) * (x 0 * (-x 2 / ρ) * Real.sin (x 1)) * x 2 =
      x 0 ^ 2 * x 2 ^ 2 * Real.sin (x 1) ^ 2 := by
    field_simp [hρne]
  have ht6 : x 0 * (-x 2 / ρ) * Real.cos (x 1) * (x 0 * ρ * Real.cos (x 1)) * x 2 =
      -(x 0 ^ 2 * x 2 ^ 2 * Real.cos (x 1) ^ 2) := by
    field_simp [hρne]
  change ρ * Real.cos (x 1) * (x 0 * ρ * Real.cos (x 1)) * x 0 -
      ρ * Real.cos (x 1) * (x 0 * (-x 2 / ρ) * Real.sin (x 1)) * 0 -
      -x 0 * ρ * Real.sin (x 1) * (ρ * Real.sin (x 1)) * x 0 +
      -x 0 * ρ * Real.sin (x 1) * (x 0 * (-x 2 / ρ) * Real.sin (x 1)) * x 2 +
      x 0 * (-x 2 / ρ) * Real.cos (x 1) * (ρ * Real.sin (x 1)) * 0 -
      x 0 * (-x 2 / ρ) * Real.cos (x 1) * (x 0 * ρ * Real.cos (x 1)) * x 2 = x 0 ^ 2
  rw [ht4, ht6]
  simp only [mul_zero, sub_zero, add_zero]
  linear_combination (x 0 ^ 2 * (ρ ^ 2 + x 2 ^ 2)) * Real.cos_sq_add_sin_sq (x 1) +
    x 0 ^ 2 * hρsq

private lemma injOn_sphericalConeMap :
    Set.InjOn sphericalConeMap
      {x : Fin 3 → ℝ | 0 < x 0 ∧ x 1 ∈ Set.Ioo 0 (2 * Real.pi) ∧ x 2 ∈ Set.Ioo (-1) 1} := by
  intro x hx y hy hxy
  have hxnorm : sphericalConeMap x 0 ^ 2 + sphericalConeMap x 1 ^ 2 +
      sphericalConeMap x 2 ^ 2 = x 0 ^ 2 := by
    simp only [sphericalConeMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hρ : Real.sqrt (1 - x 2 ^ 2) ^ 2 = 1 - x 2 ^ 2 :=
      Real.sq_sqrt (by nlinarith [hx.2.2.1, hx.2.2.2])
    linear_combination (x 0 ^ 2 * (1 - x 2 ^ 2)) * Real.cos_sq_add_sin_sq (x 1) +
      (x 0 ^ 2 * (Real.cos (x 1) ^ 2 + Real.sin (x 1) ^ 2)) * hρ
  have hynorm : sphericalConeMap y 0 ^ 2 + sphericalConeMap y 1 ^ 2 +
      sphericalConeMap y 2 ^ 2 = y 0 ^ 2 := by
    simp only [sphericalConeMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hρ : Real.sqrt (1 - y 2 ^ 2) ^ 2 = 1 - y 2 ^ 2 :=
      Real.sq_sqrt (by nlinarith [hy.2.2.1, hy.2.2.2])
    linear_combination (y 0 ^ 2 * (1 - y 2 ^ 2)) * Real.cos_sq_add_sin_sq (y 1) +
      (y 0 ^ 2 * (Real.cos (y 1) ^ 2 + Real.sin (y 1) ^ 2)) * hρ
  have h0sq : x 0 ^ 2 = y 0 ^ 2 := by
    rw [← hxnorm, ← hynorm, hxy]
  have hx0 : x 0 = y 0 := by
    nlinarith [hx.1, hy.1]
  have hx2 : x 2 = y 2 := by
    have h2 : sphericalConeMap x 2 = sphericalConeMap y 2 := congrFun hxy 2
    simp only [sphericalConeMap, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
    exact mul_left_cancel₀ hx.1.ne' (by rwa [← hx0] at h2)
  have hx1 : x 1 = y 1 := by
    have hρpos : 0 < x 0 * Real.sqrt (1 - x 2 ^ 2) :=
      mul_pos hx.1 (Real.sqrt_pos.mpr (by nlinarith [hx.2.2.1, hx.2.2.2]))
    have h0' : sphericalConeMap x 0 = sphericalConeMap y 0 := congrFun hxy 0
    have h1' : sphericalConeMap x 1 = sphericalConeMap y 1 := congrFun hxy 1
    simp only [sphericalConeMap, Matrix.cons_val_zero, Matrix.cons_val_one, ← hx0, ← hx2] at h0' h1'
    have hcos : Real.cos (x 1) = Real.cos (y 1) :=
      mul_left_cancel₀ hρpos.ne' (by linear_combination h0')
    have hsin : Real.sin (x 1) = Real.sin (y 1) :=
      mul_left_cancel₀ hρpos.ne' (by linear_combination h1')
    have hangle : (x 1 : Real.Angle) = (y 1 : Real.Angle) := Real.Angle.cos_sin_inj hcos hsin
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (⟨hx.2.1.1.le, by linarith [hx.2.1.2]⟩ : x 1 ∈ Set.Ico 0 (0 + 2 * Real.pi))
      (⟨hy.2.1.1.le, by linarith [hy.2.1.2]⟩ : y 1 ∈ Set.Ico 0 (0 + 2 * Real.pi))).mp hangle
  ext i
  fin_cases i
  · exact hx0
  · exact hx1
  · exact hx2

private lemma toSphere_volume_fin_three_univ :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

/-- **Surface-measure pushforward of spherical Z-Y-Z parametrization**: pushing forward
`Uniform(0, 2π) ⊗ Uniform(-1, 1)` under `sphereParamZYZ` gives `uniformSphereMeasure` on
$\mathbb{S}^2 \subset \mathbb{R}^3$. -/
theorem map_sphereParamZYZ_uniformMeasure :
    ((TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)).prod
        (TauCeti.Probability.uniformMeasure (-1) 1)).map sphereParamZYZ =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hm11 : (-1 : ℝ) < 1 := by norm_num
  have hmeas_param : Measurable sphereParamZYZ := continuous_sphereParamZYZ.measurable
  refine Measure.ext fun s hs ↦ ?_
  let U : Set (ℝ × ℝ) := Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioo (-1) 1
  let A : Set (ℝ × ℝ) := U ∩ sphereParamZYZ ⁻¹' s
  have hU : MeasurableSet U := measurableSet_Ioo.prod measurableSet_Ioo
  have hA : MeasurableSet A := hU.inter (hs.preimage hmeas_param)
  have hprod_eq :
      ((TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)).prod
          (TauCeti.Probability.uniformMeasure (-1) 1)) (sphereParamZYZ ⁻¹' s) =
        (ENNReal.ofReal (4 * Real.pi))⁻¹ * (volume : Measure (ℝ × ℝ)) A := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, TauCeti.Probability.uniformMeasure_eq_smul,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_restrict,
      ← Measure.volume_eq_prod]
    simp only [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply (hs.preimage hmeas_param),
      sub_zero, sub_neg_eq_add, one_add_one_eq_two]
    rw [← ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul (by positivity), show 2 * Real.pi * 2 = 4 * Real.pi by ring,
      Set.inter_comm _ U]
  rw [Measure.map_apply hmeas_param hs, hprod_eq,
    TauCeti.Probability.uniformSphereMeasure_def, _root_.smul_apply, smul_eq_mul,
    toSphere_volume_fin_three_univ, Measure.toSphere_apply' _ hs, finrank_euclideanSpace_fin]
  congr 1
  let S : Set (Fin 3 → ℝ) := TauCeti.finThreeArrow ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ A)
  have hS : MeasurableSet S :=
    (measurableSet_Ioo.prod hA).preimage TauCeti.finThreeArrow.measurable
  have hS_sub : S ⊆
      {x : Fin 3 → ℝ | 0 < x 0 ∧ x 1 ∈ Set.Ioo 0 (2 * Real.pi) ∧ x 2 ∈ Set.Ioo (-1) 1} := by
    intro x hx
    simp only [S, Set.mem_preimage, TauCeti.finThreeArrow_apply, Set.mem_prod, Set.mem_Ioo,
      A, Set.mem_inter_iff, U] at hx
    exact ⟨hx.1.1, hx.2.1.1, hx.2.1.2⟩
  have hderiv : ∀ x ∈ S, HasFDerivWithinAt sphericalConeMap
      (Matrix.toLin' (sphericalConeJacobianMatrix x)).toContinuousLinearMap S x := fun x hx ↦
    (hasFDerivAt_sphericalConeMap (hS_sub hx).2.2).hasFDerivWithinAt
  have hjac : (∫⁻ x in S, ENNReal.ofReal
        |(Matrix.toLin' (sphericalConeJacobianMatrix x)).toContinuousLinearMap.det| ∂volume) =
      (volume : Measure (Fin 3 → ℝ)) (sphericalConeMap '' S) :=
    lintegral_abs_det_fderiv_eq_addHaar_image volume hS hderiv (injOn_sphericalConeMap.mono hS_sub)
  have hjac_val : (∫⁻ x in S, ENNReal.ofReal
        |(Matrix.toLin' (sphericalConeJacobianMatrix x)).toContinuousLinearMap.det| ∂volume) =
      (3 : ℝ≥0∞)⁻¹ * (volume : Measure (ℝ × ℝ)) A := by
    have hcongr : Set.EqOn
        (fun x ↦ ENNReal.ofReal
          |(Matrix.toLin' (sphericalConeJacobianMatrix x)).toContinuousLinearMap.det|)
        (fun x ↦ ENNReal.ofReal (x 0 ^ 2)) S := fun x hx ↦ by
      dsimp only
      rw [det_sphericalConeJacobianMatrix (hS_sub hx).2.2, abs_of_nonneg (sq_nonneg _)]
    rw [setLIntegral_congr_fun hS hcongr]
    have hmp := TauCeti.measurePreserving_finThreeArrow (volume : Measure ℝ)
    have hvol : (volume : Measure (Fin 3 → ℝ)) = Measure.pi fun _ : Fin 3 ↦ volume := rfl
    have hpre := hmp.setLIntegral_comp_preimage_emb TauCeti.finThreeArrow.measurableEmbedding
      (fun y : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (y.1 ^ 2)) (Set.Ioo (0 : ℝ) 1 ×ˢ A)
    rw [hvol, show S = TauCeti.finThreeArrow ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ A) from rfl,
      show (fun x : Fin 3 → ℝ ↦ ENNReal.ofReal (x 0 ^ 2)) =
        fun a ↦ ENNReal.ofReal ((TauCeti.finThreeArrow a).1 ^ 2) from
          funext fun a ↦ by simp [TauCeti.finThreeArrow_apply], hpre]
    have hprod_vol : ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) =
        (volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ)) := by
      rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
    have hmul_one : (fun y : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (y.1 ^ 2)) =
        fun y : ℝ × ℝ × ℝ ↦
          ENNReal.ofReal (y.1 ^ 2) * (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞)) y.2 := by
      ext y; simp
    rw [hprod_vol, hmul_one, ← Measure.prod_restrict,
      lintegral_prod_mul (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ 2))
        (g := fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞)) (by fun_prop) aemeasurable_const,
      TauCeti.lintegral_ofReal_pow_Ioo 2 zero_le_one, setLIntegral_one]
    congr 1
    rw [show (1 : ℝ) ^ (2 + 1) / ((2 : ℕ) + 1) = (3 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have himg_meas : MeasurableSet (sphericalConeMap '' S) :=
    measurable_image_of_fderivWithin hS hderiv (injOn_sphericalConeMap.mono hS_sub)
  let E_cone : Set (EuclideanSpace ℝ (Fin 3)) := Set.Ioo (0 : ℝ) 1 • ((↑) '' s)
  let N_sub : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
  let N : Set (EuclideanSpace ℝ (Fin 3)) := (N_sub : Set (EuclideanSpace ℝ (Fin 3)))
  have hN_zero : (volume : Measure (EuclideanSpace ℝ (Fin 3))) N = 0 := by
    refine Measure.addHaar_submodule volume N_sub fun htop ↦ ?_
    have h1 : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) (EuclideanSpace.single 1 (1 : ℝ)) = 0 :=
      (Submodule.eq_top_iff'.mp htop (EuclideanSpace.single 1 1))
    simp at h1
  have htoLp_img : WithLp.toLp 2 '' (sphericalConeMap '' S) =
      WithLp.ofLp ⁻¹' (sphericalConeMap '' S) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨y.ofLp, hy, WithLp.toLp_ofLp 2 y⟩
  have hvol_toLp : (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 '' (sphericalConeMap '' S)) =
      (volume : Measure (Fin 3 → ℝ)) (sphericalConeMap '' S) := by
    rw [htoLp_img,
      (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage himg_meas.nullMeasurableSet]
  have hcone_sub1 : WithLp.toLp 2 '' (sphericalConeMap '' S) ⊆ E_cone := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    simp only [S, Set.mem_preimage, TauCeti.finThreeArrow_apply, Set.mem_prod, A,
      Set.mem_inter_iff, U] at hx
    refine Set.mem_smul.mpr ⟨x 0, hx.1, (sphereParamZYZ (x 1, x 2) : EuclideanSpace ℝ (Fin 3)),
      ⟨sphereParamZYZ (x 1, x 2), hx.2.2, rfl⟩, ?_⟩
    have hx2_Icc : x 2 ∈ Set.Icc (-1) 1 := Set.Ioo_subset_Icc_self hx.2.1.2
    rw [coe_sphereParamZYZ_of_mem_Icc hx2_Icc]
    ext i
    fin_cases i <;> simp [sphericalConeMap, mul_assoc]
  have hcone_sub2 : E_cone ⊆ (WithLp.toLp 2 '' (sphericalConeMap '' S)) ∪ N := by
    rintro y hy
    rcases Set.mem_smul.mp hy with ⟨r, hr, _, ⟨η, hηs, rfl⟩, rfl⟩
    by_cases hy1 : (r • (η : EuclideanSpace ℝ (Fin 3))).ofLp 1 = 0
    · exact Or.inr hy1
    · left
      have hη1_ne : (η : EuclideanSpace ℝ (Fin 3)).ofLp 1 ≠ 0 := fun h ↦ by
        apply hy1
        simp [h]
      have hη_sq : (η : EuclideanSpace ℝ (Fin 3)).ofLp 0 ^ 2 +
          (η : EuclideanSpace ℝ (Fin 3)).ofLp 1 ^ 2 +
          (η : EuclideanSpace ℝ (Fin 3)).ofLp 2 ^ 2 = 1 := by
        have hnorm := norm_eq_of_mem_sphere η
        rw [EuclideanSpace.norm_eq] at hnorm
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Real.sqrt_eq_one] at hnorm
        exact hnorm
      let p : ℝ := (η : EuclideanSpace ℝ (Fin 3)).ofLp 2
      have hp_lt : 0 < 1 - p ^ 2 := by
        have h01 : 0 < (η : EuclideanSpace ℝ (Fin 3)).ofLp 0 ^ 2 +
            (η : EuclideanSpace ℝ (Fin 3)).ofLp 1 ^ 2 := by positivity
        dsimp [p]
        linarith
      let ρ : ℝ := Real.sqrt (1 - p ^ 2)
      have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hp_lt
      have hp_Ioo : p ∈ Set.Ioo (-1) 1 := by
        have hsq : p ^ 2 < 1 := by linarith
        exact ⟨by nlinarith, by nlinarith⟩
      have hunit : ((η : EuclideanSpace ℝ (Fin 3)).ofLp 0 / ρ) ^ 2 +
          ((η : EuclideanSpace ℝ (Fin 3)).ofLp 1 / ρ) ^ 2 = 1 := by
        have hρsq : ρ ^ 2 = 1 - p ^ 2 := Real.sq_sqrt hp_lt.le
        field_simp [hρ_pos.ne']
        dsimp [p] at hρsq
        linarith
      obtain ⟨t, hcost, hsint⟩ := TauCeti.exists_cos_sin_two_pi_mul_eq hunit
      have ht0 : t ≠ 0 := fun h ↦ by
        rw [h, Set.Icc.coe_zero, mul_zero, Real.sin_zero] at hsint
        exact hη1_ne ((div_eq_zero_iff.mp hsint.symm).resolve_right hρ_pos.ne')
      have ht1 : t ≠ 1 := fun h ↦ by
        rw [h, Set.Icc.coe_one, mul_one, Real.sin_two_pi] at hsint
        exact hη1_ne ((div_eq_zero_iff.mp hsint.symm).resolve_right hρ_pos.ne')
      have ht_pos : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h ↦ ht0 (Subtype.ext h.symm)
      have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h ↦ ht1 (Subtype.ext h)
      let φ : ℝ := 2 * Real.pi * t
      have hφ_Ioo : φ ∈ Set.Ioo 0 (2 * Real.pi) :=
        ⟨mul_pos h2pi ht_pos, mul_lt_of_lt_one_right h2pi ht_lt⟩
      have hparam_eq : sphereParamZYZ (φ, p) = η := by
        apply Subtype.ext
        rw [coe_sphereParamZYZ_of_mem_Icc (Set.Ioo_subset_Icc_self hp_Ioo)]
        apply WithLp.ofLp_injective 2
        ext i
        fin_cases i
        · dsimp [sphericalConeMap, ρ]
          rw [WithLp.ofLp_toLp]
          change ρ * Real.cos φ = (η : EuclideanSpace ℝ (Fin 3)).ofLp 0
          rw [hcost, mul_div_cancel₀ _ hρ_pos.ne']
        · dsimp [sphericalConeMap, ρ]
          rw [WithLp.ofLp_toLp]
          change ρ * Real.sin φ = (η : EuclideanSpace ℝ (Fin 3)).ofLp 1
          rw [hsint, mul_div_cancel₀ _ hρ_pos.ne']
        · rfl
      refine ⟨sphericalConeMap ![r, φ, p], ⟨![r, φ, p], ?_, rfl⟩, ?_⟩
      · simp only [S, Set.mem_preimage, TauCeti.finThreeArrow_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          Set.mem_prod, hr, A, Set.mem_inter_iff, U, hφ_Ioo, hp_Ioo, and_self, hparam_eq, hηs]
      · apply WithLp.ofLp_injective 2
        ext i
        fin_cases i
        · simp only [sphericalConeMap, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons]
          change r * ρ * Real.cos φ = r * (η : EuclideanSpace ℝ (Fin 3)).ofLp 0
          rw [mul_assoc, hcost, mul_div_cancel₀ _ hρ_pos.ne']
        · simp only [sphericalConeMap, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons]
          change r * ρ * Real.sin φ = r * (η : EuclideanSpace ℝ (Fin 3)).ofLp 1
          rw [mul_assoc, hsint, mul_div_cancel₀ _ hρ_pos.ne']
        · rfl
  have hE_vol : volume E_cone = volume (WithLp.toLp 2 '' (sphericalConeMap '' S)) := by
    refine le_antisymm ?_ (measure_mono hcone_sub1)
    calc
      volume E_cone ≤ volume ((WithLp.toLp 2 '' (sphericalConeMap '' S)) ∪ N) :=
        measure_mono hcone_sub2
      _ ≤ volume (WithLp.toLp 2 '' (sphericalConeMap '' S)) + volume N := measure_union_le _ _
      _ = volume (WithLp.toLp 2 '' (sphericalConeMap '' S)) := by rw [hN_zero, add_zero]
  rw [hE_vol, hvol_toLp, ← hjac, hjac_val]
  have h3 : ((3 : ℕ) : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by simp)
  rw [← mul_assoc, h3, one_mul]

end SphereParametrization

/-! ### 3. $SO(2)$ and $SO(3)$ Haar Uniformity -/

section HaarUniformity

/-- Pushing forward `Uniform(0, 2π)` under `so2Rotation` yields `haarProbMeasure 2`. -/
theorem map_so2Rotation_uniformMeasure :
    (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)).map so2Rotation = haarProbMeasure 2 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hprobU : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure h2pi
  have hmeas : Measurable so2Rotation := continuous_so2Rotation.measurable
  refine Measure.ext fun s hs ↦ ?_
  let f : Matrix.specialOrthogonalGroup (Fin 2) ℝ → ℝ := s.indicator 1
  have hLHS : ∫ g, f g ∂((TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)).map so2Rotation) =
      ((TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)).map so2Rotation).real s :=
    integral_indicator_one hs
  have hRHS : ∫ g, f g ∂haarProbMeasure 2 = (haarProbMeasure 2).real s :=
    integral_indicator_one hs
  have hmap : ∫ g, f g ∂((TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)).map so2Rotation) =
      ∫ γ, f (so2Rotation γ) ∂TauCeti.Probability.uniformMeasure 0 (2 * Real.pi) :=
    integral_map hmeas.aemeasurable
      ((stronglyMeasurable_const.indicator hs).aestronglyMeasurable)
  have heq_real :
      ((TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)).map so2Rotation).real s =
        (haarProbMeasure 2).real s := by
    rw [← hLHS, hmap, TauCeti.Probability.integral_uniformMeasure h2pi.le, sub_zero,
      ← integral_haarProbMeasure_fin_two f, hRHS]
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp heq_real

/-- The upper-left $SO(2) \hookrightarrow SO(3)$ embedding of `so2Rotation α` is `rotMatZ α`. -/
theorem stabilizerEmb_so2Rotation (α : ℝ) :
    stabilizerEmb (by omega : 2 ≤ 3) (so2Rotation α) =
      ⟨Dynamics.rotMatZ α, Dynamics.rotMatZ_mem_specialOrthogonalGroup α⟩ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stabilizerEmb_apply, so2Rotation_apply_zero_zero, so2Rotation_apply_zero_one,
      so2Rotation_apply_one_zero, so2Rotation_apply_one_one, Dynamics.rotMatZ_apply]

/-- The $Z$–$Y$–$Z$ Euler-angle parametrization into `SO(3)` taking `(φ, p, α)` to
`eulerZYZ φ (arccos p) α`. -/
def eulerZYZSO (φ p α : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Dynamics.eulerZYZ φ (Real.arccos p) α, Dynamics.eulerZYZ_mem_specialOrthogonalGroup _ _ _⟩

/-- Definitional characterization of `eulerZYZSO`. -/
theorem eulerZYZSO_def (φ p α : ℝ) :
    eulerZYZSO φ p α =
      ⟨Dynamics.eulerZYZ φ (Real.arccos p) α,
        Dynamics.eulerZYZ_mem_specialOrthogonalGroup _ _ _⟩ := rfl

/-- Underlying $3 \times 3$ matrix of `eulerZYZSO φ p α`. -/
@[simp, grind =]
theorem coe_eulerZYZSO (φ p α : ℝ) :
    (eulerZYZSO φ p α : Matrix (Fin 3) (Fin 3) ℝ) = Dynamics.eulerZYZ φ (Real.arccos p) α := rfl

/-- Continuity of `eulerZYZSO` in arbitrary continuous parameter maps. -/
@[continuity, fun_prop]
theorem continuous_eulerZYZSO {X : Type*} [TopologicalSpace X] {φ p α : X → ℝ}
    (hφ : Continuous φ) (hp : Continuous p) (hα : Continuous α) :
    Continuous fun x ↦ eulerZYZSO (φ x) (p x) (α x) :=
  Continuous.subtype_mk
    (Dynamics.continuous_eulerZYZ hφ (Real.continuous_arccos.comp hp) hα) _

/-- Measurability of `eulerZYZSO` in arbitrary measurable parameter maps. -/
@[fun_prop]
theorem measurable_eulerZYZSO {X : Type*} [MeasurableSpace X] {φ p α : X → ℝ}
    (hφ : Measurable φ) (hp : Measurable p) (hα : Measurable α) :
    Measurable fun x ↦ eulerZYZSO (φ x) (p x) (α x) := by
  have hZ1 : Measurable fun x ↦ Dynamics.rotMatZ (φ x) :=
    Dynamics.continuous_rotMatZ.measurable.comp hφ
  have hY : Measurable fun x ↦ Dynamics.rotMatY (Real.arccos (p x)) :=
    (Dynamics.continuous_rotMatY.comp Real.continuous_arccos).measurable.comp hp
  have hZ2 : Measurable fun x ↦ Dynamics.rotMatZ (α x) :=
    Dynamics.continuous_rotMatZ.measurable.comp hα
  have hprod : Measurable fun x ↦ Dynamics.eulerZYZ (φ x) (Real.arccos (p x)) (α x) := by
    change Measurable fun x ↦ Dynamics.rotMatZ (φ x) * Dynamics.rotMatY (Real.arccos (p x)) *
      Dynamics.rotMatZ (α x)
    exact (continuous_mul.measurable.comp
      ((continuous_mul.measurable.comp (hZ1.prodMk hY)).prodMk hZ2))
  simp_rw [eulerZYZSO_def]
  exact hprod.subtype_mk

private def eulerZYZCosetRep (q : ℝ × ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Dynamics.rotMatZ q.1 * Dynamics.rotMatY (Real.arccos q.2),
    Submonoid.mul_mem _ (Dynamics.rotMatZ_mem_specialOrthogonalGroup _)
      (Dynamics.rotMatY_mem_specialOrthogonalGroup _)⟩

private lemma eulerZYZSO_eq_cosetRep_mul (φ p α : ℝ) :
    eulerZYZSO φ p α =
      eulerZYZCosetRep (φ, p) * stabilizerEmb (by omega : 2 ≤ 3) (so2Rotation α) := by
  apply Subtype.ext
  rw [coe_eulerZYZSO, Dynamics.eulerZYZ_def, Submonoid.coe_mul, stabilizerEmb_so2Rotation]
  rfl

private lemma actSphere_eulerZYZCosetRep_northPole (q : ℝ × ℝ) :
    actSphere (eulerZYZCosetRep q) (northPole 3) = sphereParamZYZ q := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  rw [coe_actSphere_northPole, WithLp.ofLp_toLp, coe_sphereParamZYZ, WithLp.ofLp_toLp]
  have hcol :
      (eulerZYZCosetRep q : Matrix (Fin 3) (Fin 3) ℝ).col ⟨3 - 1, by decide⟩ =
        (Dynamics.rotMatZ q.1 * Dynamics.rotMatY (Real.arccos q.2)) *ᵥ ![0, 0, 1] := by
    ext i
    simp [eulerZYZCosetRep, Matrix.col_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hcol, Dynamics.rotMatZ_mul_rotMatY_mulVec_e2]
  ext i
  fin_cases i <;> simp [mul_comm]

/-- **Main Haar Pushforward Theorem for $Z$–$Y$–$Z$ Euler angles on `SO(3)`**:
pushing forward `Uniform(0, 2π) ⊗ Uniform(-1, 1) ⊗ Uniform(0, 2π)` under
`(φ, p, α) ↦ eulerZYZSO φ p α` gives `haarProbMeasure 3`. -/
theorem map_eulerZYZSO_uniformMeasure :
    (((TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)).prod
        (TauCeti.Probability.uniformMeasure (-1) 1)).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))).map
      (fun x : (ℝ × ℝ) × ℝ ↦ eulerZYZSO x.1.1 x.1.2 x.2) = haarProbMeasure 3 := by
  let u2pi := TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)
  let um11 := TauCeti.Probability.uniformMeasure (-1) 1
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hm11 : (-1 : ℝ) < 1 := by norm_num
  have hprob1 : IsProbabilityMeasure u2pi :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure h2pi
  have hprob2 : IsProbabilityMeasure um11 :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hm11
  have hmeasΦ : Measurable fun x : (ℝ × ℝ) × ℝ ↦ eulerZYZSO x.1.1 x.1.2 x.2 := by fun_prop
  refine Measure.ext fun s hs ↦ ?_
  let f : Matrix.specialOrthogonalGroup (Fin 3) ℝ → ℝ := s.indicator 1
  have hf_int : Integrable f (haarProbMeasure 3) := (integrable_const (1 : ℝ)).indicator hs
  have hf_meas : StronglyMeasurable f := stronglyMeasurable_const.indicator hs
  have hhaar : ∫ g, f g ∂haarProbMeasure 3 =
      ∫ x : (ℝ × ℝ) × ℝ, f (eulerZYZSO x.1.1 x.1.2 x.2) ∂((u2pi.prod um11).prod u2pi) := by
    rw [integral_haarProbMeasure_eq_sphere_stabilizer (by omega : 2 ≤ 3) hf_int,
      ← map_sphereParamZYZ_uniformMeasure]
    have hinner_meas : StronglyMeasurable fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ∫ h, f (sphereSection 3 (by omega) η * stabilizerEmb (Nat.sub_le 3 1) h)
          ∂haarProbMeasure 2 := by
      have hm : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
            Matrix.specialOrthogonalGroup (Fin 2) ℝ ↦
          f (sphereSection 3 (by omega) p.1 * stabilizerEmb (Nat.sub_le 3 1) p.2) := by
        refine hf_meas.measurable.comp ?_
        exact ((measurable_sphereSection 3 (by omega)).comp measurable_fst).mul
          ((measurable_stabilizerEmb (Nat.sub_le 3 1)).comp measurable_snd)
      exact hm.stronglyMeasurable.integral_prod_right'
    rw [integral_map continuous_sphereParamZYZ.measurable.aemeasurable
      hinner_meas.aestronglyMeasurable]
    have hswap : ∀ q : ℝ × ℝ,
        (∫ h, f (sphereSection 3 (by omega) (sphereParamZYZ q) *
            stabilizerEmb (Nat.sub_le 3 1) h) ∂haarProbMeasure 2) =
          ∫ α, f (eulerZYZSO q.1 q.2 α) ∂u2pi := fun q ↦ by
      rw [integral_stabilizer_eq_of_actSphere_eq (d := 3) (g₂ := eulerZYZCosetRep q)
          (by rw [actSphere_sphereSection_northPole, actSphere_eulerZYZCosetRep_northPole]),
        ← map_so2Rotation_uniformMeasure]
      have hinner2 : StronglyMeasurable fun h : Matrix.specialOrthogonalGroup (Fin 2) ℝ ↦
          f (eulerZYZCosetRep q * stabilizerEmb (Nat.sub_le 3 1) h) :=
        hf_meas.measurable.comp
          (measurable_const.mul (measurable_stabilizerEmb (Nat.sub_le 3 1))) |>.stronglyMeasurable
      rw [integral_map continuous_so2Rotation.measurable.aemeasurable hinner2.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun α ↦ ?_)
      dsimp only
      rw [eulerZYZSO_eq_cosetRep_mul]
    simp_rw [hswap]
    have hprod_int : Integrable (fun x : (ℝ × ℝ) × ℝ ↦ f (eulerZYZSO x.1.1 x.1.2 x.2))
        ((u2pi.prod um11).prod u2pi) :=
      ((integrable_const (1 : ℝ)).indicator (hs.preimage hmeasΦ))
    exact (integral_prod (fun x : (ℝ × ℝ) × ℝ ↦ f (eulerZYZSO x.1.1 x.1.2 x.2)) hprod_int).symm
  have hLHS : ∫ g, f g ∂(((u2pi.prod um11).prod u2pi).map
      fun x : (ℝ × ℝ) × ℝ ↦ eulerZYZSO x.1.1 x.1.2 x.2) =
      (((u2pi.prod um11).prod u2pi).map
        fun x : (ℝ × ℝ) × ℝ ↦ eulerZYZSO x.1.1 x.1.2 x.2).real s :=
    integral_indicator_one hs
  have hRHS : ∫ g, f g ∂haarProbMeasure 3 = (haarProbMeasure 3).real s :=
    integral_indicator_one hs
  have heq_real :
      (((u2pi.prod um11).prod u2pi).map
          fun x : (ℝ × ℝ) × ℝ ↦ eulerZYZSO x.1.1 x.1.2 x.2).real s =
        (haarProbMeasure 3).real s := by
    rw [← hLHS, integral_map hmeasΦ.aemeasurable hf_meas.aestronglyMeasurable, ← hhaar, hRHS]
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp heq_real

/-- **Standard $[0, 1]^3$ Haar sampling theorem for `SO(3)`**: pushing forward the product of
three independent `Uniform(0, 1)` variables under
`u ↦ eulerZYZSO (2 * π * u.1) (2 * u.2.1 - 1) (2 * π * u.2.2)` gives `haarProbMeasure 3`. -/
theorem map_eulerZYZSO_uniformUnitCube :
    ((TauCeti.Probability.uniformMeasure 0 1).prod
        ((TauCeti.Probability.uniformMeasure 0 1).prod
          (TauCeti.Probability.uniformMeasure 0 1))).map
      (fun u : ℝ × ℝ × ℝ ↦
        eulerZYZSO (2 * Real.pi * u.1) (2 * u.2.1 - 1) (2 * Real.pi * u.2.2)) =
      haarProbMeasure 3 := by
  let u01 := TauCeti.Probability.uniformMeasure 0 1
  let f1 : ℝ → ℝ := fun t ↦ 2 * Real.pi * t
  let f2 : ℝ → ℝ := fun t ↦ 2 * t - 1
  have hf1 : u01.map f1 = TauCeti.Probability.uniformMeasure 0 (2 * Real.pi) := by
    convert TauCeti.Probability.map_uniformMeasure_affine Real.two_pi_pos using 2
    ext t; simp [f1]
  have hf2 : u01.map f2 = TauCeti.Probability.uniformMeasure (-1) 1 := by
    convert TauCeti.Probability.map_uniformMeasure_affine (by norm_num : (-1 : ℝ) < 1) using 2
    ext t; simp [f2]; ring
  have hm1 : Measurable f1 := (continuous_const.mul continuous_id).measurable
  have hm2 : Measurable f2 := ((continuous_const.mul continuous_id).sub continuous_const).measurable
  have hmap3 : ((u01.prod u01).prod u01).map (Prod.map (Prod.map f1 f2) f1) =
      ((TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)).prod
        (TauCeti.Probability.uniformMeasure (-1) 1)).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) := by
    rw [← Measure.map_prod_map _ _ (hm1.prodMap hm2) hm1,
      ← Measure.map_prod_map _ _ hm1 hm2, hf1, hf2]
  have hmeas_zyz : Measurable fun x : (ℝ × ℝ) × ℝ ↦ eulerZYZSO x.1.1 x.1.2 x.2 := by fun_prop
  have hmeas_unit : Measurable fun u : ℝ × ℝ × ℝ ↦
      eulerZYZSO (2 * Real.pi * u.1) (2 * u.2.1 - 1) (2 * Real.pi * u.2.2) := by fun_prop
  rw [← Measure.prodAssoc_prod, Measure.map_map hmeas_unit MeasurableEquiv.prodAssoc.measurable,
    ← map_eulerZYZSO_uniformMeasure, ← hmap3,
    Measure.map_map hmeas_zyz ((hm1.prodMap hm2).prodMap hm1)]
  rfl

/-- Marginal uniformity of the north-pole column under `haarProbMeasure 3`: pushing
`haarProbMeasure 3` forward under `R ↦ actSphere R (northPole 3)` gives
`uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))`. -/
theorem map_actSphere_northPole_haarProbMeasure :
    (haarProbMeasure 3).map
        (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ actSphere R (northPole 3)) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  have hmeas_zyz : Measurable fun x : (ℝ × ℝ) × ℝ ↦ eulerZYZSO x.1.1 x.1.2 x.2 := by fun_prop
  rw [← map_eulerZYZSO_uniformMeasure,
    Measure.map_map (continuous_actSphere_left (northPole 3)).measurable hmeas_zyz]
  have hcomp :
      ((fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ actSphere R (northPole 3)) ∘
        fun x : (ℝ × ℝ) × ℝ ↦ eulerZYZSO x.1.1 x.1.2 x.2) =
        sphereParamZYZ ∘ Prod.fst := by
    ext1 ⟨⟨φ, p⟩, α⟩
    change actSphere (eulerZYZSO φ p α) (northPole 3) = sphereParamZYZ (φ, p)
    rw [eulerZYZSO_eq_cosetRep_mul, actSphere_mul,
      stabilizerEmb_actSphere_northPole (by omega : 2 < 3),
      actSphere_eulerZYZCosetRep_northPole]
  have hprob1 : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  have hprob2 : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  rw [hcomp, ← Measure.map_map continuous_sphereParamZYZ.measurable measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul, map_sphereParamZYZ_uniformMeasure]

/-- **Iterated Haar integration formula on `SO(3)`** in $Z$–$Y$–$Z$ Euler-angle coordinates. -/
theorem integral_haarProbMeasure_fin_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Matrix.specialOrthogonalGroup (Fin 3) ℝ → E}
    (hf : Integrable f (haarProbMeasure 3)) :
    ∫ g, f g ∂haarProbMeasure 3 =
      (8 * Real.pi ^ 2)⁻¹ •
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ p in (-1 : ℝ)..1,
            ∫ α in (0 : ℝ)..(2 * Real.pi),
              f (eulerZYZSO φ p α) := by
  let u2pi := TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)
  let um11 := TauCeti.Probability.uniformMeasure (-1) 1
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hm11 : (-1 : ℝ) < 1 := by norm_num
  have hprob1 : IsProbabilityMeasure u2pi :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure h2pi
  have hprob2 : IsProbabilityMeasure um11 :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hm11
  have hmeasΦ : Measurable fun x : (ℝ × ℝ) × ℝ ↦ eulerZYZSO x.1.1 x.1.2 x.2 := by fun_prop
  have hf_map : Integrable f (((u2pi.prod um11).prod u2pi).map
      fun x : (ℝ × ℝ) × ℝ ↦ eulerZYZSO x.1.1 x.1.2 x.2) := by
    rwa [map_eulerZYZSO_uniformMeasure]
  rw [← map_eulerZYZSO_uniformMeasure, integral_map hmeasΦ.aemeasurable hf_map.1]
  have hint_prod : Integrable (fun x : (ℝ × ℝ) × ℝ ↦ f (eulerZYZSO x.1.1 x.1.2 x.2))
      ((u2pi.prod um11).prod u2pi) :=
    (integrable_map_measure hf_map.1 hmeasΦ.aemeasurable).mp hf_map
  rw [integral_prod _ hint_prod, integral_prod _ hint_prod.integral_prod_left]
  dsimp only [u2pi, um11]
  simp_rw [TauCeti.Probability.integral_uniformMeasure h2pi.le,
    TauCeti.Probability.integral_uniformMeasure hm11.le, sub_zero, sub_neg_eq_add,
    one_add_one_eq_two, intervalIntegral.integral_smul, smul_smul]
  congr 1
  field_simp
  ring

end HaarUniformity

end Matrix.SpecialOrthogonalGroup

namespace ProbabilityTheory

open MeasureTheory Matrix.SpecialOrthogonalGroup TauCeti.Probability

/-! ### 4. Random-Variable Law Corollaries (`HasLaw`) -/

section RandomVariables

/-- If `Φ ~ Uniform(0, 2π)` and `Z ~ Uniform(-1, 1)` are independent, then
`sphereParamZYZ (Φ, Z)` is uniformly distributed on $\mathbb{S}^2$. -/
theorem HasLaw.sphereParamZYZ_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ Z : Ω → ℝ}
    (hΦ : HasLaw Φ (uniformMeasure 0 (2 * Real.pi)) P)
    (hZ : HasLaw Z (uniformMeasure (-1) 1) P)
    (hInd : IndepFun Φ Z P) :
    HasLaw (fun ω ↦ sphereParamZYZ (Φ ω, Z ω))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) P := by
  have hprob1 : IsProbabilityMeasure (uniformMeasure 0 (2 * Real.pi)) :=
    isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  have hP : IsProbabilityMeasure P := hΦ.isProbabilityMeasure
  have hpair := hInd.hasLaw_prod hΦ hZ
  have hmap : HasLaw sphereParamZYZ (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))
      ((uniformMeasure 0 (2 * Real.pi)).prod (uniformMeasure (-1) 1)) :=
    ⟨continuous_sphereParamZYZ.measurable.aemeasurable, map_sphereParamZYZ_uniformMeasure⟩
  exact hmap.fun_comp hpair

/-- If `Φ ~ Uniform(0, 2π)`, `Z ~ Uniform(-1, 1)`, and `A ~ Uniform(0, 2π)` are jointly
independent, then `eulerZYZSO Φ Z A` is Haar-distributed on `SO(3)`. -/
theorem HasLaw.eulerZYZSO_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ Z A : Ω → ℝ}
    (hΦ : HasLaw Φ (uniformMeasure 0 (2 * Real.pi)) P)
    (hZ : HasLaw Z (uniformMeasure (-1) 1) P)
    (hA : HasLaw A (uniformMeasure 0 (2 * Real.pi)) P)
    (hInd : iIndepFun ![Φ, Z, A] P) :
    HasLaw (fun ω ↦ eulerZYZSO (Φ ω) (Z ω) (A ω)) (haarProbMeasure 3) P := by
  have _ : IsProbabilityMeasure (uniformMeasure 0 (2 * Real.pi)) :=
    isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  have _ : IsProbabilityMeasure P := hΦ.isProbabilityMeasure
  have h01 : Φ ⟂ᵢ[P] Z := hInd.indepFun (by decide : (0 : Fin 3) ≠ 1)
  have hΦZ : HasLaw (fun ω ↦ (Φ ω, Z ω))
      ((uniformMeasure 0 (2 * Real.pi)).prod (uniformMeasure (-1) 1)) P :=
    h01.hasLaw_prod hΦ hZ
  have hf_meas : ∀ i : Fin 3, AEMeasurable (![Φ, Z, A] i) P := fun i ↦ by
    fin_cases i
    · exact hΦ.aemeasurable
    · exact hZ.aemeasurable
    · exact hA.aemeasurable
  have hpair_A : (fun ω ↦ (Φ ω, Z ω)) ⟂ᵢ[P] A :=
    hInd.indepFun_prodMk₀ hf_meas 0 1 2 (by decide) (by decide)
  have htriple : HasLaw (fun ω ↦ ((Φ ω, Z ω), A ω))
      (((uniformMeasure 0 (2 * Real.pi)).prod (uniformMeasure (-1) 1)).prod
        (uniformMeasure 0 (2 * Real.pi))) P :=
    hpair_A.hasLaw_prod hΦZ hA
  have hmeas : Measurable fun x : (ℝ × ℝ) × ℝ ↦ eulerZYZSO x.1.1 x.1.2 x.2 :=
    measurable_eulerZYZSO (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst) measurable_snd
  have hlaw : HasLaw (fun x : (ℝ × ℝ) × ℝ ↦ eulerZYZSO x.1.1 x.1.2 x.2) (haarProbMeasure 3)
      (((uniformMeasure 0 (2 * Real.pi)).prod (uniformMeasure (-1) 1)).prod
        (uniformMeasure 0 (2 * Real.pi))) :=
    ⟨hmeas.aemeasurable, map_eulerZYZSO_uniformMeasure⟩
  have hcomp := hlaw.fun_comp htriple
  exact hcomp

/-- If `U₁, U₂, U₃ ~ Uniform(0, 1)` are jointly independent, then
`eulerZYZSO (2 * π * U₁) (2 * U₂ - 1) (2 * π * U₃)` is Haar-distributed on `SO(3)`. -/
theorem HasLaw.eulerZYZSO_of_indep_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U₁ U₂ U₃ : Ω → ℝ}
    (h1 : HasLaw U₁ (uniformMeasure 0 1) P)
    (h2 : HasLaw U₂ (uniformMeasure 0 1) P)
    (h3 : HasLaw U₃ (uniformMeasure 0 1) P)
    (hInd : iIndepFun ![U₁, U₂, U₃] P) :
    HasLaw (fun ω ↦ eulerZYZSO (2 * Real.pi * U₁ ω) (2 * U₂ ω - 1) (2 * Real.pi * U₃ ω))
      (haarProbMeasure 3) P := by
  have hm1 : Measurable (fun t : ℝ ↦ 2 * Real.pi * t) :=
    (continuous_const.mul continuous_id).measurable
  have hm2 : Measurable (fun t : ℝ ↦ 2 * t - 1) :=
    ((continuous_const.mul continuous_id).sub continuous_const).measurable
  have hΦ : HasLaw (fun ω ↦ 2 * Real.pi * U₁ ω) (uniformMeasure 0 (2 * Real.pi)) P :=
    HasLaw.comp ⟨hm1.aemeasurable, by
      convert map_uniformMeasure_affine Real.two_pi_pos using 2
      ext t; ring⟩ h1
  have hZ : HasLaw (fun ω ↦ 2 * U₂ ω - 1) (uniformMeasure (-1) 1) P :=
    HasLaw.comp ⟨hm2.aemeasurable, by
      convert map_uniformMeasure_affine (by norm_num : (-1 : ℝ) < 1) using 2
      ext t; ring⟩ h2
  have hA : HasLaw (fun ω ↦ 2 * Real.pi * U₃ ω) (uniformMeasure 0 (2 * Real.pi)) P :=
    HasLaw.comp ⟨hm1.aemeasurable, by
      convert map_uniformMeasure_affine Real.two_pi_pos using 2
      ext t; ring⟩ h3
  have hg : ∀ i : Fin 3, Measurable
      (![(fun t ↦ 2 * Real.pi * t), (fun t ↦ 2 * t - 1), (fun t ↦ 2 * Real.pi * t)] i) :=
    fun i ↦ by
      fin_cases i
      · exact hm1
      · exact hm2
      · exact hm1
  have hInd' : iIndepFun
      ![(fun ω ↦ 2 * Real.pi * U₁ ω), (fun ω ↦ 2 * U₂ ω - 1), (fun ω ↦ 2 * Real.pi * U₃ ω)] P := by
    have hc := hInd.comp _ hg
    convert hc using 1
    ext i ω
    fin_cases i <;> rfl
  exact hΦ.eulerZYZSO_of_indep hZ hA hInd'

/-- If `R` is Haar-distributed on `SO(3)`, then `R • northPole 3` is uniformly distributed on
$\mathbb{S}^2$. -/
theorem HasLaw.actSphere_northPole_of_haarProbMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {R : Ω → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hR : HasLaw R (haarProbMeasure 3) P) :
    HasLaw (fun ω ↦ actSphere (R ω) (northPole 3))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) P :=
  (HasLaw.mk (continuous_actSphere_left (northPole 3)).measurable.aemeasurable
    map_actSphere_northPole_haarProbMeasure).fun_comp hR

end RandomVariables

end ProbabilityTheory

namespace Matrix.SpecialOrthogonalGroup

open MeasureTheory
open scoped ENNReal

/-! ### 5. Non-Vacuity and Non-Uniformity Sharpness Witnesses -/

section Witnesses

/-- Positive computation and non-identity witness for `Dynamics.eulerZYZ_mulVec_e2` at angles
`(π / 6, π / 3, π / 4)`. -/
theorem eulerZYZ_mulVec_e2_witness :
    Dynamics.eulerZYZ (Real.pi / 6) (Real.pi / 3) (Real.pi / 4) ∈
        Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      Dynamics.eulerZYZ (Real.pi / 6) (Real.pi / 3) (Real.pi / 4) *ᵥ ![0, 0, 1] =
        ![3 / 4, Real.sqrt 3 / 4, 1 / 2] ∧
      Dynamics.eulerZYZ (Real.pi / 6) (Real.pi / 3) (Real.pi / 4) ≠ 1 := by
  refine ⟨Dynamics.eulerZYZ_mem_specialOrthogonalGroup _ _ _, ?_, fun h ↦ ?_⟩
  · rw [Dynamics.eulerZYZ_mulVec_e2, Real.cos_pi_div_six, Real.sin_pi_div_six,
      Real.sin_pi_div_three, Real.cos_pi_div_three]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by norm_num)]
      norm_num
    · change 1 / 2 * (Real.sqrt 3 / 2) = Real.sqrt 3 / 4
      ring
    · change (1 / 2 : ℝ) = 1 / 2
      rfl
  · have h22 := congrFun₂ h 2 2
    rw [Dynamics.eulerZYZ_two_two, Real.cos_pi_div_three, Matrix.one_apply_eq] at h22
    norm_num at h22

/-- Under `haarProbMeasure 3`, the second moment of the `(2, 2)` matrix entry is `1 / 3`. -/
theorem integral_sq_entry_two_two_haarProbMeasure :
    ∫ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ((R : Matrix (Fin 3) (Fin 3) ℝ) 2 2) ^ 2 ∂haarProbMeasure 3 = 1 / 3 := by
  have hmeas : Measurable (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
      ((R : Matrix (Fin 3) (Fin 3) ℝ) 2 2) ^ 2) :=
    ((continuous_subtype_val.matrix_elem 2 2).pow 2).measurable
  have hint : Integrable
      (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
        ((R : Matrix (Fin 3) (Fin 3) ℝ) 2 2) ^ 2)
      (haarProbMeasure 3) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun R ↦ ?_)
    have hcol : (R : Matrix (Fin 3) (Fin 3) ℝ) 0 2 ^ 2 +
        (R : Matrix (Fin 3) (Fin 3) ℝ) 1 2 ^ 2 +
        (R : Matrix (Fin 3) (Fin 3) ℝ) 2 2 ^ 2 = 1 := by
      have h := congrFun₂ ((Matrix.mem_orthogonalGroup_iff' _ _).mp R.2.1) 2 2
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.one_apply_eq, sq] using h
    have hsq : ((R : Matrix (Fin 3) (Fin 3) ℝ) 2 2) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg ((R : Matrix (Fin 3) (Fin 3) ℝ) 0 2),
        sq_nonneg ((R : Matrix (Fin 3) (Fin 3) ℝ) 1 2)]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hsq
  rw [integral_haarProbMeasure_fin_three hint]
  have hinner : ∀ φ p α : ℝ, p ∈ Set.Icc (-1) 1 →
      ((eulerZYZSO φ p α : Matrix (Fin 3) (Fin 3) ℝ) 2 2) ^ 2 = p ^ 2 := fun φ p α hp ↦ by
    rw [coe_eulerZYZSO, Dynamics.eulerZYZ_two_two, Real.cos_arccos hp.1 hp.2]
  have hα : ∀ φ p : ℝ, p ∈ Set.Icc (-1) 1 →
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        ((eulerZYZSO φ p α : Matrix (Fin 3) (Fin 3) ℝ) 2 2) ^ 2 =
        (2 * Real.pi) * p ^ 2 := fun φ p hp ↦ by
    rw [intervalIntegral.integral_congr (fun α _ ↦ hinner φ p α hp)]
    simp [mul_comm]
  have hp_int : ∀ φ : ℝ,
      ∫ p in (-1 : ℝ)..1,
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((eulerZYZSO φ p α : Matrix (Fin 3) (Fin 3) ℝ) 2 2) ^ 2 =
        (2 * Real.pi) * (2 / 3) := fun φ ↦ by
    rw [intervalIntegral.integral_congr (fun p hp ↦ hα φ p (by
      rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hp))]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  rw [intervalIntegral.integral_congr (fun φ _ ↦ hp_int φ)]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

/-- Naive uniform Euler-angle sampling `(φ, θ, α) ~ U(0, 2π) × U(0, π) × U(0, 2π)` yields
second moment `1 / 2` for `R 2 2`, strictly larger than the Haar value `1 / 3`. -/
theorem integral_sq_entry_two_two_naiveEuler :
    ∫ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ((R : Matrix (Fin 3) (Fin 3) ℝ) 2 2) ^ 2 ∂
        (((TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)).prod
            (TauCeti.Probability.uniformMeasure 0 Real.pi)).prod
            (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))).map
          (fun x : (ℝ × ℝ) × ℝ ↦
            (⟨Dynamics.eulerZYZ x.1.1 x.1.2 x.2,
              Dynamics.eulerZYZ_mem_specialOrthogonalGroup _ _ _⟩ :
              Matrix.specialOrthogonalGroup (Fin 3) ℝ)) =
      1 / 2 := by
  let u2pi := TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)
  let upi := TauCeti.Probability.uniformMeasure 0 Real.pi
  have hprob1 : IsProbabilityMeasure u2pi :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  have hprob2 : IsProbabilityMeasure upi :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.pi_pos
  let naiveMap : (ℝ × ℝ) × ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun x ↦
    ⟨Dynamics.eulerZYZ x.1.1 x.1.2 x.2, Dynamics.eulerZYZ_mem_specialOrthogonalGroup _ _ _⟩
  have hmeas_naive : Measurable naiveMap := by
    refine (Continuous.subtype_mk ?_ _).measurable
    exact Dynamics.continuous_eulerZYZ continuous_fst.fst continuous_fst.snd continuous_snd
  have hmeas_entry : Measurable (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
      ((R : Matrix (Fin 3) (Fin 3) ℝ) 2 2) ^ 2) :=
    ((continuous_subtype_val.matrix_elem 2 2).pow 2).measurable
  rw [integral_map hmeas_naive.aemeasurable hmeas_entry.aestronglyMeasurable]
  have hsimp : ∀ x : (ℝ × ℝ) × ℝ,
      ((naiveMap x : Matrix (Fin 3) (Fin 3) ℝ) 2 2) ^ 2 = Real.cos x.1.2 ^ 2 := fun x ↦ by
    change Dynamics.eulerZYZ x.1.1 x.1.2 x.2 2 2 ^ 2 = Real.cos x.1.2 ^ 2
    rw [Dynamics.eulerZYZ_two_two]
  simp_rw [hsimp]
  have hint : Integrable (fun x : (ℝ × ℝ) × ℝ ↦ Real.cos x.1.2 ^ 2)
      ((u2pi.prod upi).prod u2pi) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact Real.cos_sq_le_one x.1.2
  rw [integral_prod _ hint, integral_prod _ hint.integral_prod_left]
  simp only [integral_const, probReal_univ, one_smul]
  dsimp only [upi]
  rw [TauCeti.Probability.integral_uniformMeasure Real.pi_pos.le, sub_zero, integral_cos_sq]
  simp only [Real.cos_pi, Real.sin_pi, mul_zero, Real.cos_zero, Real.sin_zero, sub_self,
    zero_add, sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

/-- **Sharpness counterexample**: naive independent uniform sampling of proper Euler angles
`φ ~ U(0, 2π)`, `θ ~ U(0, π)`, `α ~ U(0, 2π)` does **not** produce Haar measure on `SO(3)`,
since its second moment of `R 2 2` is `1 / 2 ≠ 1 / 3`. -/
theorem map_naiveEulerZYZ_ne_haarProbMeasure :
    (((TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)).prod
        (TauCeti.Probability.uniformMeasure 0 Real.pi)).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))).map
      (fun x : (ℝ × ℝ) × ℝ ↦
        (⟨Dynamics.eulerZYZ x.1.1 x.1.2 x.2,
          Dynamics.eulerZYZ_mem_specialOrthogonalGroup _ _ _⟩ :
          Matrix.specialOrthogonalGroup (Fin 3) ℝ)) ≠
      haarProbMeasure 3 := by
  intro h
  have h1 := integral_sq_entry_two_two_naiveEuler
  have h2 := integral_sq_entry_two_two_haarProbMeasure
  rw [h, h2] at h1
  norm_num at h1

end Witnesses

end Matrix.SpecialOrthogonalGroup
