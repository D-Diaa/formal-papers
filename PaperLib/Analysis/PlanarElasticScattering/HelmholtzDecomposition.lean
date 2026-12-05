module

public import PaperLib.Analysis.PlanarElasticScattering.LameOperator.Constitutive
public import PaperLib.Analysis.PlanarElasticScattering.LameOperator.Differential
public import PaperLib.Analysis.PlanarElasticScattering.LameOperator.Symbol

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Planar Helmholtz–Lamé–Clebsch Potential Decomposition and Monochromatic Plane Waves

Scalar-potential duality, Hodge–Laplace identities, dispersion hierarchy, complete
Helmholtz–Lamé–Clebsch equivalence, and monochromatic longitudinal and shear plane-wave modes on
`EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `Elasticity.planarRotGrad`, `Elasticity.planarCurl`, `Elasticity.helmholtzClebschField`,
  `Elasticity.pWaveSpeed`, `Elasticity.pWaveNumber`, `Elasticity.sWaveSpeed`,
  `Elasticity.sWaveNumber`: potentials, speeds, and wavenumbers.
- `Elasticity.planarVecLaplacian_eq_grad_div_sub_rotGrad_curl`,
  `Elasticity.lameNavierOp_eq_grad_div_sub_rotGrad_curl`,
  `Elasticity.pWaveNumber_lt_sWaveNumber_iff`: Hodge–Laplace and dispersion hierarchy.
- `Elasticity.compressionalPotential`, `Elasticity.shearPotential`,
  `Elasticity.kupradzeNavierOp_helmholtzClebschField`,
  `Elasticity.kupradzeNavierOp_helmholtzClebschField_eq_zero_on`,
  `Elasticity.eq_helmholtzClebschField_potentials_on`,
  `Elasticity.helmholtz_compressionalPotential_on`, `Elasticity.helmholtz_shearPotential_on`,
  `Elasticity.eq_potentials_of_helmholtzClebschField_on`: complete planar Helmholtz–Lamé–Clebsch
  operator intertwining, converse decomposition, and potential uniqueness on open sets.
- `Elasticity.realToComplexVec`, `Elasticity.longitudinalPlaneWave`, `Elasticity.shearPlaneWave`,
  `Elasticity.kupradzeNavierOp_longitudinalPlaneWave`,
  `Elasticity.kupradzeNavierOp_shearPlaneWave`,
  `Elasticity.conormalTraction_longitudinalPlaneWave`,
  `Elasticity.conormalTraction_shearPlaneWave`: monochromatic plane waves and exact tractions.
-/

@[expose] public section

namespace Elasticity

open Filter InnerProductSpace
open scoped ContDiff Topology

/-! ### Rotated Gradient, Scalar Curl, Helmholtz–Clebsch Synthesis, and Elastic Wavenumbers -/

section PotentialsAndDispersion

/-- Rotated planar gradient `∇^⊥ ψ(x) = (∂_1 ψ(x), -∂_0 ψ(x))` of a scalar stream potential `ψ`. -/
noncomputable def planarRotGrad (psi : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  planarVecMk (planarPartial 1 psi x) (-planarPartial 0 psi x)

/-- Definitional unfolding of `planarRotGrad`. -/
lemma planarRotGrad_def (psi : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotGrad psi x = planarVecMk (planarPartial 1 psi x) (-planarPartial 0 psi x) := rfl

/-- Zeroth coordinate of the rotated planar gradient `planarRotGrad psi x`. -/
@[simp, grind =] lemma planarRotGrad_zero_apply (psi : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : planarRotGrad psi x 0 = planarPartial 1 psi x := rfl

/-- First coordinate of the rotated planar gradient `planarRotGrad psi x`. -/
@[simp, grind =] lemma planarRotGrad_one_apply (psi : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : planarRotGrad psi x 1 = -planarPartial 0 psi x := rfl

/-- The rotated planar gradient of a constant function vanishes. -/
@[simp] lemma planarRotGrad_const (c : ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotGrad (fun _ ↦ c) x = 0 := euclideanFinTwo_ext (by simp) (by simp)

/-- The rotated planar gradient of the zero function vanishes. -/
@[simp, grind =] lemma planarRotGrad_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotGrad (0 : EuclideanSpace ℝ (Fin 2) → ℂ) x = 0 :=
  euclideanFinTwo_ext (by simp) (by simp)

/-- Functions agreeing in a neighborhood of `x` have the same rotated planar gradient at `x`. -/
lemma planarRotGrad_congr_nhds {psi₁ psi₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (h : psi₁ =ᶠ[𝓝 x] psi₂) :
    planarRotGrad psi₁ x = planarRotGrad psi₂ x := by
  rw [planarRotGrad_def, planarRotGrad_def, planarPartial_congr_nhds 1 h,
    planarPartial_congr_nhds 0 h]

/-- Negation commutes with `planarRotGrad`. -/
@[simp] lemma planarRotGrad_neg (psi : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : planarRotGrad (fun y ↦ -psi y) x = -planarRotGrad psi x :=
  euclideanFinTwo_ext (by simp) (by simp)

/-- Constant scalar multiplication commutes with `planarRotGrad`. -/
@[simp] lemma planarRotGrad_const_mul (c : ℂ) (psi : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotGrad (fun y ↦ c * psi y) x = c • planarRotGrad psi x :=
  euclideanFinTwo_ext (by simp) (by simp [mul_neg])

/-- Additivity of `planarRotGrad` for functions differentiable at `x`. -/
lemma planarRotGrad_add {psi₁ psi₂ : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (h₁ : DifferentiableAt ℝ psi₁ x) (h₂ : DifferentiableAt ℝ psi₂ x) :
    planarRotGrad (fun y ↦ psi₁ y + psi₂ y) x = planarRotGrad psi₁ x + planarRotGrad psi₂ x :=
  euclideanFinTwo_ext (by simp [planarPartial_add 1 h₁ h₂])
    (by simp [planarPartial_add 0 h₁ h₂]; ring)

/-- Subtractivity of `planarRotGrad` for functions differentiable at `x`. -/
lemma planarRotGrad_sub {psi₁ psi₂ : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (h₁ : DifferentiableAt ℝ psi₁ x) (h₂ : DifferentiableAt ℝ psi₂ x) :
    planarRotGrad (fun y ↦ psi₁ y - psi₂ y) x = planarRotGrad psi₁ x - planarRotGrad psi₂ x :=
  euclideanFinTwo_ext (by simp [planarPartial_sub 1 h₁ h₂])
    (by simp [planarPartial_sub 0 h₁ h₂]; ring)

/-- Functions agreeing in a neighborhood of `x` have the same planar gradient at `x`. -/
lemma planarGrad_congr_nhds {phi₁ phi₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (h : phi₁ =ᶠ[𝓝 x] phi₂) :
    planarGrad phi₁ x = planarGrad phi₂ x := by
  rw [planarGrad_def, planarGrad_def, planarPartial_congr_nhds 0 h, planarPartial_congr_nhds 1 h]

/-- The planar gradient of the zero function vanishes. -/
@[simp, grind =] lemma planarGrad_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarGrad (0 : EuclideanSpace ℝ (Fin 2) → ℂ) x = 0 := euclideanFinTwo_ext (by simp) (by simp)

/-- Constant scalar multiplication commutes with `planarGrad`. -/
@[simp] lemma planarGrad_const_mul (c : ℂ) (phi : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : planarGrad (fun y ↦ c * phi y) x = c • planarGrad phi x :=
  euclideanFinTwo_ext (by simp) (by simp)

/-- Additivity of `planarGrad` for functions differentiable at `x`. -/
lemma planarGrad_add {phi₁ phi₂ : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (h₁ : DifferentiableAt ℝ phi₁ x) (h₂ : DifferentiableAt ℝ phi₂ x) :
    planarGrad (fun y ↦ phi₁ y + phi₂ y) x = planarGrad phi₁ x + planarGrad phi₂ x :=
  euclideanFinTwo_ext (by simp [planarPartial_add 0 h₁ h₂]) (by simp [planarPartial_add 1 h₁ h₂])

/-- Planar scalar curl `curl_2 u(x) = ∂_0 u_1(x) - ∂_1 u_0(x) ∈ ℂ` of a displacement field `u`. -/
noncomputable def planarCurl (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  planarPartial 0 (fun y ↦ u y 1) x - planarPartial 1 (fun y ↦ u y 0) x

/-- Definitional unfolding of `planarCurl`. -/
lemma planarCurl_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarCurl u x = planarPartial 0 (fun y ↦ u y 1) x - planarPartial 1 (fun y ↦ u y 0) x := rfl

/-- The planar scalar curl of a constant displacement field vanishes. -/
@[simp] lemma planarCurl_const (v : EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    planarCurl (fun _ ↦ v) x = 0 := by simp [planarCurl_def]

/-- The planar scalar curl of the zero displacement field vanishes. -/
@[simp, grind =] lemma planarCurl_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarCurl (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) x = 0 := by
  simp [planarCurl_def]

/-- Fields agreeing in a neighborhood of `x` have the same planar scalar curl at `x`. -/
lemma planarCurl_congr_nhds {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (h : u₁ =ᶠ[𝓝 x] u₂) : planarCurl u₁ x = planarCurl u₂ x := by
  rw [planarCurl_def, planarCurl_def,
    planarPartial_congr_nhds 0 (h.mono fun _ hy ↦ congr_arg (fun w ↦ w 1) hy),
    planarPartial_congr_nhds 1 (h.mono fun _ hy ↦ congr_arg (fun w ↦ w 0) hy)]

/-- Negation commutes with `planarCurl`. -/
@[simp] lemma planarCurl_neg (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : planarCurl (fun y ↦ -u y) x = -planarCurl u x := by
  rw [planarCurl_def, planarCurl_def]; simp; ring

/-- Constant scalar multiplication commutes with `planarCurl`. -/
@[simp] lemma planarCurl_const_smul (c : ℂ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    planarCurl (fun y ↦ c • u y) x = c * planarCurl u x := by
  rw [planarCurl_def, planarCurl_def]
  simp only [PiLp.smul_apply, smul_eq_mul, planarPartial_const_mul]; ring

/-- Additivity of `planarCurl` for displacement fields differentiable at `x`. -/
lemma planarCurl_add {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (h₁ : DifferentiableAt ℝ u₁ x) (h₂ : DifferentiableAt ℝ u₂ x) :
    planarCurl (fun y ↦ u₁ y + u₂ y) x = planarCurl u₁ x + planarCurl u₂ x := by
  rw [planarCurl_def, planarCurl_def, planarCurl_def]
  simp only [PiLp.add_apply, planarPartial_add 0 (h₁.coord 1) (h₂.coord 1),
    planarPartial_add 1 (h₁.coord 0) (h₂.coord 0)]; ring

/-- Subtractivity of `planarCurl` for displacement fields differentiable at `x`. -/
lemma planarCurl_sub {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (h₁ : DifferentiableAt ℝ u₁ x) (h₂ : DifferentiableAt ℝ u₂ x) :
    planarCurl (fun y ↦ u₁ y - u₂ y) x = planarCurl u₁ x - planarCurl u₂ x := by
  rw [planarCurl_def, planarCurl_def, planarCurl_def]
  simp only [PiLp.sub_apply, planarPartial_sub 0 (h₁.coord 1) (h₂.coord 1),
    planarPartial_sub 1 (h₁.coord 0) (h₂.coord 0)]; ring

/-- Fields agreeing in a neighborhood of `x` have the same planar divergence at `x`. -/
lemma planarDiv_congr_nhds {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (h : u₁ =ᶠ[𝓝 x] u₂) : planarDiv u₁ x = planarDiv u₂ x := by
  rw [planarDiv_def, planarDiv_def,
    planarPartial_congr_nhds 0 (h.mono fun _ hy ↦ congr_arg (fun w ↦ w 0) hy),
    planarPartial_congr_nhds 1 (h.mono fun _ hy ↦ congr_arg (fun w ↦ w 1) hy)]

/-- Planar Helmholtz–Clebsch displacement synthesis `U(φ, ψ)(x) = ∇φ(x) + ∇^⊥ ψ(x)`. -/
noncomputable def helmholtzClebschField (phi psi : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  planarGrad phi x + planarRotGrad psi x

/-- Definitional unfolding of `helmholtzClebschField`. -/
lemma helmholtzClebschField_def (phi psi : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzClebschField phi psi x = planarGrad phi x + planarRotGrad psi x := rfl

/-- Zeroth coordinate of `helmholtzClebschField phi psi x`. -/
@[simp, grind =] lemma helmholtzClebschField_zero_apply (phi psi : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzClebschField phi psi x 0 = planarPartial 0 phi x + planarPartial 1 psi x := rfl

/-- First coordinate of `helmholtzClebschField phi psi x`. -/
@[simp, grind =] lemma helmholtzClebschField_one_apply (phi psi : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzClebschField phi psi x 1 = planarPartial 1 phi x - planarPartial 0 psi x := by
  simp [helmholtzClebschField_def, sub_eq_add_neg]

/-- Setting the shear potential `ψ = 0` reduces `helmholtzClebschField` to `planarGrad`. -/
@[simp, grind =] lemma helmholtzClebschField_zero_right (phi : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzClebschField phi 0 x = planarGrad phi x := by simp [helmholtzClebschField_def]

/-- Setting the compressional potential `φ = 0` reduces `helmholtzClebschField` to
`planarRotGrad`. -/
@[simp, grind =] lemma helmholtzClebschField_zero_left (psi : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzClebschField 0 psi x = planarRotGrad psi x := by simp [helmholtzClebschField_def]

/-- Compressional (`P`-wave) phase speed `c_p = √((λ + 2 μ) / ρ)`. -/
noncomputable def pWaveSpeed (lam mu rho : ℝ) : ℝ := Real.sqrt ((lam + 2 * mu) / rho)

/-- Definitional unfolding of `pWaveSpeed`. -/
lemma pWaveSpeed_def (lam mu rho : ℝ) :
    pWaveSpeed lam mu rho = Real.sqrt ((lam + 2 * mu) / rho) := rfl

/-- Compressional (`P`-wave) wavenumber `k_p = ω √(ρ / (λ + 2 μ))`. -/
noncomputable def pWaveNumber (lam mu rho omega : ℝ) : ℝ :=
  omega * Real.sqrt (rho / (lam + 2 * mu))

/-- Definitional unfolding of `pWaveNumber`. -/
lemma pWaveNumber_def (lam mu rho omega : ℝ) :
    pWaveNumber lam mu rho omega = omega * Real.sqrt (rho / (lam + 2 * mu)) := rfl

/-- Shear (`SV`-wave) phase speed `c_s = √(μ / ρ)`. -/
noncomputable def sWaveSpeed (mu rho : ℝ) : ℝ := Real.sqrt (mu / rho)

/-- Definitional unfolding of `sWaveSpeed`. -/
lemma sWaveSpeed_def (mu rho : ℝ) : sWaveSpeed mu rho = Real.sqrt (mu / rho) := rfl

/-- Shear (`SV`-wave) wavenumber `k_s = ω √(ρ / μ)`. -/
noncomputable def sWaveNumber (mu rho omega : ℝ) : ℝ := omega * Real.sqrt (rho / mu)

/-- Definitional unfolding of `sWaveNumber`. -/
lemma sWaveNumber_def (mu rho omega : ℝ) :
    sWaveNumber mu rho omega = omega * Real.sqrt (rho / mu) := rfl

/-- Strict positivity `0 < pWaveSpeed lam mu rho` when `0 < ρ` and `0 < λ + 2 μ`. -/
theorem pWaveSpeed_pos {lam mu rho : ℝ} (hrho : 0 < rho) (hp : 0 < lam + 2 * mu) :
    0 < pWaveSpeed lam mu rho := Real.sqrt_pos.mpr (div_pos hp hrho)

/-- Strict positivity `0 < sWaveSpeed mu rho` when `0 < ρ` and `0 < μ`. -/
theorem sWaveSpeed_pos {mu rho : ℝ} (hrho : 0 < rho) (hmu : 0 < mu) :
    0 < sWaveSpeed mu rho := Real.sqrt_pos.mpr (div_pos hmu hrho)

/-- Strict positivity `0 < pWaveNumber lam mu rho omega` when `0 < ρ`, `0 < ω`, `0 < λ + 2 μ`. -/
theorem pWaveNumber_pos {lam mu rho omega : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hp : 0 < lam + 2 * mu) : 0 < pWaveNumber lam mu rho omega :=
  mul_pos homega (Real.sqrt_pos.mpr (div_pos hrho hp))

/-- Strict positivity `0 < sWaveNumber mu rho omega` when `0 < ρ`, `0 < ω`, and `0 < μ`. -/
theorem sWaveNumber_pos {mu rho omega : ℝ} (hrho : 0 < rho) (homega : 0 < omega) (hmu : 0 < mu) :
    0 < sWaveNumber mu rho omega := mul_pos homega (Real.sqrt_pos.mpr (div_pos hrho hmu))

/-- Exact kinematic dispersion relation `k_p = ω / c_p` for `0 ≤ ρ` and `0 ≤ λ + 2 μ`. -/
theorem pWaveNumber_eq_div_pWaveSpeed {lam mu rho : ℝ} (hrho : 0 ≤ rho) (hp : 0 ≤ lam + 2 * mu)
    (omega : ℝ) : pWaveNumber lam mu rho omega = omega / pWaveSpeed lam mu rho := by
  rw [pWaveNumber_def, pWaveSpeed_def, Real.sqrt_div hrho, Real.sqrt_div hp, div_div_eq_mul_div,
    mul_div_assoc]

/-- Exact kinematic dispersion relation `k_s = ω / c_s` for `0 ≤ ρ` and `0 ≤ μ`. -/
theorem sWaveNumber_eq_div_sWaveSpeed {mu rho : ℝ} (hrho : 0 ≤ rho) (hmu : 0 ≤ mu) (omega : ℝ) :
    sWaveNumber mu rho omega = omega / sWaveSpeed mu rho := by
  rw [sWaveNumber_def, sWaveSpeed_def, Real.sqrt_div hrho, Real.sqrt_div hmu, div_div_eq_mul_div,
    mul_div_assoc]

/-- Squared compressional wave speed `c_p^2 = (λ + 2 μ) / ρ` when `0 ≤ ρ` and `0 ≤ λ + 2 μ`. -/
theorem pWaveSpeed_sq {lam mu rho : ℝ} (hrho : 0 ≤ rho) (hp : 0 ≤ lam + 2 * mu) :
    (pWaveSpeed lam mu rho) ^ 2 = (lam + 2 * mu) / rho := Real.sq_sqrt (div_nonneg hp hrho)

/-- Squared shear wave speed `c_s^2 = μ / ρ` when `0 ≤ ρ` and `0 ≤ μ`. -/
theorem sWaveSpeed_sq {mu rho : ℝ} (hrho : 0 ≤ rho) (hmu : 0 ≤ mu) :
    (sWaveSpeed mu rho) ^ 2 = mu / rho := Real.sq_sqrt (div_nonneg hmu hrho)

/-- Longitudinal dispersion identity `(λ + 2 μ) k_p^2 = ρ ω^2` for `0 ≤ ρ`, `0 < λ + 2 μ`. -/
theorem mul_pWaveNumber_sq {lam mu rho : ℝ} (hrho : 0 ≤ rho) (hp : 0 < lam + 2 * mu) (omega : ℝ) :
    (lam + 2 * mu) * (pWaveNumber lam mu rho omega) ^ 2 = rho * omega ^ 2 := by
  rw [pWaveNumber_def, mul_pow, Real.sq_sqrt (div_nonneg hrho hp.le)]; field_simp [hp.ne']

/-- Shear elastodynamic dispersion identity `μ k_s^2 = ρ ω^2` for `0 ≤ ρ` and `0 < μ`. -/
theorem mul_sWaveNumber_sq {mu rho : ℝ} (hrho : 0 ≤ rho) (hmu : 0 < mu) (omega : ℝ) :
    mu * (sWaveNumber mu rho omega) ^ 2 = rho * omega ^ 2 := by
  rw [sWaveNumber_def, mul_pow, Real.sq_sqrt (div_nonneg hrho hmu.le)]; field_simp [hmu.ne']

end PotentialsAndDispersion

/-! ### Planar Vector-Calculus, Hodge–Laplace, and Speed Hierarchy Identities -/

section VectorIdentitiesAndHierarchy

private lemma contDiffAt_two_planarPartial_of_three {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 3 f x) (j : Fin 2) :
    ContDiffAt ℝ 2 (planarPartial j f) x := by
  rw [show planarPartial j f = (ContinuousLinearMap.apply ℝ ℂ (planarBasis j)) ∘ fderiv ℝ f from
    funext (planarPartial_def j f)]
  exact (ContinuousLinearMap.apply ℝ ℂ (planarBasis j)).contDiff.contDiffAt.comp x
    (hf.fderiv_right (m := 2) (by norm_num))

private lemma contDiffAt_planarVecMk {n : ℕ∞ω} {g₀ g₁ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (h₀ : ContDiffAt ℝ n g₀ x) (h₁ : ContDiffAt ℝ n g₁ x) :
    ContDiffAt ℝ n (fun y ↦ planarVecMk (g₀ y) (g₁ y)) x := by
  rw [show (fun y ↦ planarVecMk (g₀ y) (g₁ y)) =
    fun y ↦ g₀ y • planarVecMk 1 0 + g₁ y • planarVecMk 0 1 by ext y i; fin_cases i <;> simp]
  exact (h₀.smul contDiffAt_const).add (h₁.smul contDiffAt_const)

/-- Pointwise curl-of-gradient annihilation `curl_2 (∇φ)(x) = 0` for `φ` that is `C^2` at `x`. -/
theorem planarCurl_planarGrad {phi : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hphi : ContDiffAt ℝ 2 phi x) :
    planarCurl (planarGrad phi) x = 0 := by
  rw [planarCurl_def]; simp only [planarGrad_apply]; exact sub_eq_zero.mpr hphi.planarPartial_comm

/-- Global `C^n` (`2 ≤ n`) annihilation `curl_2 (∇φ)(x) = 0`. -/
theorem planarCurl_planarGrad_of_contDiff {n : ℕ∞ω} {phi : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hphi : ContDiff ℝ n phi) (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin 2)) :
    planarCurl (planarGrad phi) x = 0 := planarCurl_planarGrad (hphi.contDiffAt.of_le hn)

/-- Open-domain `C^n` (`2 ≤ n`) annihilation `curl_2 (∇φ)(x) = 0` on `Ω`. -/
theorem planarCurl_planarGrad_of_contDiffOn {n : ℕ∞ω} {phi : EuclideanSpace ℝ (Fin 2) → ℂ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hphi : ContDiffOn ℝ n phi Ω) (hΩ : IsOpen Ω)
    (hn : 2 ≤ n) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    planarCurl (planarGrad phi) x = 0 :=
  planarCurl_planarGrad ((hphi.contDiffAt (hΩ.mem_nhds hx)).of_le hn)

/-- Pointwise annihilation `div (∇^⊥ ψ)(x) = 0` for `ψ` that is `C^2` at `x`. -/
theorem planarDiv_planarRotGrad {psi : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hpsi : ContDiffAt ℝ 2 psi x) :
    planarDiv (planarRotGrad psi) x = 0 := by
  rw [planarDiv_def]
  simp only [planarRotGrad_zero_apply, planarRotGrad_one_apply, planarPartial_neg]
  rw [hpsi.planarPartial_comm, add_neg_cancel]

/-- Global `C^n` (`2 ≤ n`) annihilation `div (∇^⊥ ψ)(x) = 0`. -/
theorem planarDiv_planarRotGrad_of_contDiff {n : ℕ∞ω} {psi : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hpsi : ContDiff ℝ n psi) (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiv (planarRotGrad psi) x = 0 := planarDiv_planarRotGrad (hpsi.contDiffAt.of_le hn)

/-- Open-domain `C^n` (`2 ≤ n`) annihilation `div (∇^⊥ ψ)(x) = 0` on `Ω`. -/
theorem planarDiv_planarRotGrad_of_contDiffOn {n : ℕ∞ω} {psi : EuclideanSpace ℝ (Fin 2) → ℂ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hpsi : ContDiffOn ℝ n psi Ω) (hΩ : IsOpen Ω)
    (hn : 2 ≤ n) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    planarDiv (planarRotGrad psi) x = 0 :=
  planarDiv_planarRotGrad ((hpsi.contDiffAt (hΩ.mem_nhds hx)).of_le hn)

/-- Pointwise divergence-of-gradient identity `div (∇φ)(x) = Δφ(x)`. -/
@[simp, grind =] theorem planarDiv_planarGrad (phi : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiv (planarGrad phi) x = planarScalarLaplacian phi x := by
  rw [planarDiv_def, planarScalarLaplacian_def]; simp only [planarGrad_apply]

/-- Pointwise curl-of-rotated-gradient identity `curl_2 (∇^⊥ ψ)(x) = -Δψ(x)`. -/
@[simp, grind =] theorem planarCurl_planarRotGrad (psi : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarCurl (planarRotGrad psi) x = -planarScalarLaplacian psi x := by
  rw [planarCurl_def, planarScalarLaplacian_def]
  simp only [planarRotGrad_zero_apply, planarRotGrad_one_apply, planarPartial_neg]; ring

/-- Pointwise divergence `div U(φ, ψ)(x) = Δφ(x)` when `φ` and `ψ` are `C^2` at `x`. -/
theorem planarDiv_helmholtzClebschField {phi psi : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hphi : ContDiffAt ℝ 2 phi x) (hpsi : ContDiffAt ℝ 2 psi x) :
    planarDiv (helmholtzClebschField phi psi) x = planarScalarLaplacian phi x := by
  rw [planarDiv_def]
  simp only [helmholtzClebschField_zero_apply, helmholtzClebschField_one_apply]
  rw [planarPartial_add 0 (hphi.differentiableAt_planarPartial 0)
    (hpsi.differentiableAt_planarPartial 1),
    planarPartial_sub 1 (hphi.differentiableAt_planarPartial 1)
      (hpsi.differentiableAt_planarPartial 0),
    hpsi.planarPartial_comm, planarScalarLaplacian_def]; ring

/-- Global `C^n` (`2 ≤ n`) divergence identity `div U(φ, ψ)(x) = Δφ(x)`. -/
theorem planarDiv_helmholtzClebschField_of_contDiff {n : ℕ∞ω}
    {phi psi : EuclideanSpace ℝ (Fin 2) → ℂ} (hphi : ContDiff ℝ n phi) (hpsi : ContDiff ℝ n psi)
    (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiv (helmholtzClebschField phi psi) x = planarScalarLaplacian phi x :=
  planarDiv_helmholtzClebschField (hphi.contDiffAt.of_le hn) (hpsi.contDiffAt.of_le hn)

/-- Open-domain `C^n` (`2 ≤ n`) divergence identity `div U(φ, ψ)(x) = Δφ(x)` on `Ω`. -/
theorem planarDiv_helmholtzClebschField_of_contDiffOn {n : ℕ∞ω}
    {phi psi : EuclideanSpace ℝ (Fin 2) → ℂ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hphi : ContDiffOn ℝ n phi Ω) (hpsi : ContDiffOn ℝ n psi Ω) (hΩ : IsOpen Ω) (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    planarDiv (helmholtzClebschField phi psi) x = planarScalarLaplacian phi x :=
  planarDiv_helmholtzClebschField ((hphi.contDiffAt (hΩ.mem_nhds hx)).of_le hn)
    ((hpsi.contDiffAt (hΩ.mem_nhds hx)).of_le hn)

/-- Pointwise scalar curl `curl_2 U(φ, ψ)(x) = -Δψ(x)` when `φ` and `ψ` are `C^2` at `x`. -/
theorem planarCurl_helmholtzClebschField {phi psi : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hphi : ContDiffAt ℝ 2 phi x) (hpsi : ContDiffAt ℝ 2 psi x) :
    planarCurl (helmholtzClebschField phi psi) x = -planarScalarLaplacian psi x := by
  rw [planarCurl_def]
  simp only [helmholtzClebschField_zero_apply, helmholtzClebschField_one_apply]
  rw [planarPartial_sub 0 (hphi.differentiableAt_planarPartial 1)
    (hpsi.differentiableAt_planarPartial 0),
    planarPartial_add 1 (hphi.differentiableAt_planarPartial 0)
      (hpsi.differentiableAt_planarPartial 1),
    hphi.planarPartial_comm, planarScalarLaplacian_def]; ring

/-- Global `C^n` (`2 ≤ n`) scalar-curl identity `curl_2 U(φ, ψ)(x) = -Δψ(x)`. -/
theorem planarCurl_helmholtzClebschField_of_contDiff {n : ℕ∞ω}
    {phi psi : EuclideanSpace ℝ (Fin 2) → ℂ} (hphi : ContDiff ℝ n phi) (hpsi : ContDiff ℝ n psi)
    (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin 2)) :
    planarCurl (helmholtzClebschField phi psi) x = -planarScalarLaplacian psi x :=
  planarCurl_helmholtzClebschField (hphi.contDiffAt.of_le hn) (hpsi.contDiffAt.of_le hn)

/-- Open-domain `C^n` (`2 ≤ n`) scalar-curl identity `curl_2 U(φ, ψ)(x) = -Δψ(x)` on `Ω`. -/
theorem planarCurl_helmholtzClebschField_of_contDiffOn {n : ℕ∞ω}
    {phi psi : EuclideanSpace ℝ (Fin 2) → ℂ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hphi : ContDiffOn ℝ n phi Ω) (hpsi : ContDiffOn ℝ n psi Ω) (hΩ : IsOpen Ω) (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    planarCurl (helmholtzClebschField phi psi) x = -planarScalarLaplacian psi x :=
  planarCurl_helmholtzClebschField ((hphi.contDiffAt (hΩ.mem_nhds hx)).of_le hn)
    ((hpsi.contDiffAt (hΩ.mem_nhds hx)).of_le hn)

/-- Planar Hodge–Laplace identity `Δv(x) = ∇(div v)(x) - ∇^⊥(curl_2 v)(x)` at a `C^2` point. -/
theorem planarVecLaplacian_eq_grad_div_sub_rotGrad_curl
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hv : ContDiffAt ℝ 2 v x) :
    planarVecLaplacian v x = planarGrad (planarDiv v) x - planarRotGrad (planarCurl v) x := by
  have hv0 : ContDiffAt ℝ 2 (fun y ↦ v y 0) x := hv.coord 0
  have hv1 : ContDiffAt ℝ 2 (fun y ↦ v y 1) x := hv.coord 1
  apply euclideanFinTwo_ext <;>
    (simp only [planarVecLaplacian_apply, PiLp.sub_apply, planarGrad_apply,
       planarRotGrad_zero_apply, planarRotGrad_one_apply, planarScalarLaplacian_def,
       funext (planarDiv_def v), funext (planarCurl_def v)];
     rw [planarPartial_add _ (hv0.differentiableAt_planarPartial 0)
       (hv1.differentiableAt_planarPartial 1),
       planarPartial_sub _ (hv1.differentiableAt_planarPartial 0)
         (hv0.differentiableAt_planarPartial 1)])
  · linear_combination -hv1.planarPartial_comm
  · linear_combination hv0.planarPartial_comm

/-- Global `C^n` (`2 ≤ n`) planar Hodge–Laplace identity `Δv = ∇(div v) - ∇^⊥(curl_2 v)`. -/
theorem planarVecLaplacian_eq_grad_div_sub_rotGrad_curl_of_contDiff {n : ℕ∞ω}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} (hv : ContDiff ℝ n v) (hn : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarVecLaplacian v x = planarGrad (planarDiv v) x - planarRotGrad (planarCurl v) x :=
  planarVecLaplacian_eq_grad_div_sub_rotGrad_curl (hv.contDiffAt.of_le hn)

/-- Curl–divergence form `L_{λ,μ} v(x) = (λ + 2 μ) ∇(div v)(x) - μ ∇^⊥(curl_2 v)(x)` (`C^2`). -/
theorem lameNavierOp_eq_grad_div_sub_rotGrad_curl (lam mu : ℝ)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hv : ContDiffAt ℝ 2 v x) :
    lameNavierOp lam mu v x =
      ((lam + 2 * mu : ℝ) : ℂ) • planarGrad (planarDiv v) x -
        (mu : ℂ) • planarRotGrad (planarCurl v) x := by
  rw [lameNavierOp_def, planarVecLaplacian_eq_grad_div_sub_rotGrad_curl hv]
  apply euclideanFinTwo_ext <;> simp <;> ring

/-- Global `C^n` (`2 ≤ n`) curl–divergence form of `lameNavierOp`. -/
theorem lameNavierOp_eq_grad_div_sub_rotGrad_curl_of_contDiff (lam mu : ℝ) {n : ℕ∞ω}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} (hv : ContDiff ℝ n v) (hn : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lameNavierOp lam mu v x =
      ((lam + 2 * mu : ℝ) : ℂ) • planarGrad (planarDiv v) x -
        (mu : ℂ) • planarRotGrad (planarCurl v) x :=
  lameNavierOp_eq_grad_div_sub_rotGrad_curl lam mu (hv.contDiffAt.of_le hn)

/-- Open-domain `C^n` (`2 ≤ n`) curl–divergence form of `lameNavierOp` on `Ω`. -/
theorem lameNavierOp_eq_grad_div_sub_rotGrad_curl_of_contDiffOn (lam mu : ℝ) {n : ℕ∞ω}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hv : ContDiffOn ℝ n v Ω) (hΩ : IsOpen Ω) (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    lameNavierOp lam mu v x =
      ((lam + 2 * mu : ℝ) : ℂ) • planarGrad (planarDiv v) x -
        (mu : ℂ) • planarRotGrad (planarCurl v) x :=
  lameNavierOp_eq_grad_div_sub_rotGrad_curl lam mu ((hv.contDiffAt (hΩ.mem_nhds hx)).of_le hn)

/-- Wave-speed ordering `c_s < c_p` in the planar energy-coercive regime (`0 < μ`, `0 < λ + μ`). -/
theorem sWaveSpeed_lt_pWaveSpeed {lam mu rho : ℝ} (hrho : 0 < rho)
    (hcoerc : IsPlanarEnergyCoercive lam mu) : sWaveSpeed mu rho < pWaveSpeed lam mu rho := by
  rw [sWaveSpeed_def, pWaveSpeed_def]
  exact Real.sqrt_lt_sqrt (div_nonneg hcoerc.1.le hrho.le)
    (div_lt_div_of_pos_right (by linarith [hcoerc.2]) hrho)

/-- Wavenumber ordering `k_p < k_s` in the planar energy-coercive regime (`0 < μ`, `0 < λ + μ`). -/
theorem pWaveNumber_lt_sWaveNumber {lam mu rho omega : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hcoerc : IsPlanarEnergyCoercive lam mu) :
    pWaveNumber lam mu rho omega < sWaveNumber mu rho omega := by
  have hp : 0 < lam + 2 * mu := by linarith [hcoerc.1, hcoerc.2]
  rw [pWaveNumber_def, sWaveNumber_def, mul_lt_mul_iff_right₀ homega]
  exact Real.sqrt_lt_sqrt (div_nonneg hrho.le hp.le)
    (div_lt_div_of_pos_left hrho hcoerc.1 (by linarith [hcoerc.2]))

/-- Sharp **iff** `k_p < k_s ↔ IsPlanarEnergyCoercive lam mu` under strong ellipticity. -/
theorem pWaveNumber_lt_sWaveNumber_iff {lam mu rho omega : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) :
    pWaveNumber lam mu rho omega < sWaveNumber mu rho omega ↔ IsPlanarEnergyCoercive lam mu := by
  rw [pWaveNumber_def, sWaveNumber_def, mul_lt_mul_iff_right₀ homega, isPlanarEnergyCoercive_iff,
    Real.sqrt_lt_sqrt_iff (div_nonneg hrho.le hell.2.le), div_lt_div_iff₀ hell.2 hell.1]
  exact ⟨fun h ↦ ⟨hell.1, by linarith [lt_of_mul_lt_mul_left h hrho.le]⟩,
    fun ⟨_, hbulk⟩ ↦ mul_lt_mul_of_pos_left (by linarith) hrho⟩

/-- Exact squared-wavenumber ratio `k_s^2 / k_p^2 = (λ + 2 μ) / μ`. -/
theorem sWaveNumber_sq_div_pWaveNumber_sq {lam mu rho omega : ℝ} (hrho : 0 < rho)
    (homega : omega ≠ 0) (hell : IsPlanarStronglyElliptic lam mu) :
    (sWaveNumber mu rho omega) ^ 2 / (pWaveNumber lam mu rho omega) ^ 2 = (lam + 2 * mu) / mu := by
  have hkp := mul_pWaveNumber_sq hrho.le hell.2 omega
  have hks := mul_sWaveNumber_sq hrho.le hell.1 omega
  have hkp_ne : (pWaveNumber lam mu rho omega) ^ 2 ≠ 0 := fun h0 ↦
    mul_ne_zero hrho.ne' (pow_ne_zero 2 homega) (by rw [h0, mul_zero] at hkp; exact hkp.symm)
  rw [div_eq_div_iff hkp_ne hell.1.ne']; linear_combination hks - hkp

/-- Exact squared-speed ratio `c_p^2 / c_s^2 = (λ + 2 μ) / μ`. -/
theorem pWaveSpeed_sq_div_sWaveSpeed_sq {lam mu rho : ℝ} (hrho : 0 < rho)
    (hell : IsPlanarStronglyElliptic lam mu) :
    (pWaveSpeed lam mu rho) ^ 2 / (sWaveSpeed mu rho) ^ 2 = (lam + 2 * mu) / mu := by
  rw [pWaveSpeed_sq hrho.le hell.2.le, sWaveSpeed_sq hrho.le hell.1.le]
  field_simp [hrho.ne', hell.1.ne']

/-- Strict ratio inequality `1 < k_s^2 / k_p^2` under `IsPlanarEnergyCoercive lam mu`. -/
theorem one_lt_sWaveNumber_sq_div_pWaveNumber_sq {lam mu rho omega : ℝ} (hrho : 0 < rho)
    (homega : 0 < omega) (hcoerc : IsPlanarEnergyCoercive lam mu) :
    1 < (sWaveNumber mu rho omega) ^ 2 / (pWaveNumber lam mu rho omega) ^ 2 := by
  rw [sWaveNumber_sq_div_pWaveNumber_sq hrho homega.ne' hcoerc.isPlanarStronglyElliptic,
    one_lt_div hcoerc.1]; linarith [hcoerc.2]

end VectorIdentitiesAndHierarchy

/-! ### Complete Planar Helmholtz–Lamé–Clebsch Potential Equivalence -/

section HelmholtzLameEquivalence

/-- Canonical recovered compressional (`P`-wave) scalar potential `φ_u(x) = -k_p^{-2} div u(x)`. -/
noncomputable def compressionalPotential (lam mu rho omega : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  -(((pWaveNumber lam mu rho omega) ^ 2 : ℝ) : ℂ)⁻¹ * planarDiv u x

/-- Definitional unfolding of `compressionalPotential`. -/
lemma compressionalPotential_def (lam mu rho omega : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    compressionalPotential lam mu rho omega u x =
      -(((pWaveNumber lam mu rho omega) ^ 2 : ℝ) : ℂ)⁻¹ * planarDiv u x := rfl

/-- Canonical recovered shear (`SV`-wave) stream potential `ψ_u(x) = k_s^{-2} curl_2 u(x)`. -/
noncomputable def shearPotential (mu rho omega : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (((sWaveNumber mu rho omega) ^ 2 : ℝ) : ℂ)⁻¹ * planarCurl u x

/-- Definitional unfolding of `shearPotential`. -/
lemma shearPotential_def (mu rho omega : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    shearPotential mu rho omega u x =
      (((sWaveNumber mu rho omega) ^ 2 : ℝ) : ℂ)⁻¹ * planarCurl u x := rfl

private lemma differentiableAt_planarScalarLaplacian_of_three {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 3 f x) :
    DifferentiableAt ℝ (planarScalarLaplacian f) x := by
  rw [funext (planarScalarLaplacian_def f)]
  exact ((contDiffAt_two_planarPartial_of_three hf 0).differentiableAt_planarPartial 0).add
    ((contDiffAt_two_planarPartial_of_three hf 1).differentiableAt_planarPartial 1)

/-- Pointwise Helmholtz–Lamé–Clebsch intertwining (`C^3` at `x`, `0 ≤ ρ`, strongly elliptic):
`K_{λ,μ,ρ,ω}(U(φ, ψ))(x) = (λ + 2 μ) ∇(Δφ + k_p^2 φ)(x) + μ ∇^⊥(Δψ + k_s^2 ψ)(x)`. -/
theorem kupradzeNavierOp_helmholtzClebschField {lam mu rho : ℝ} (omega : ℝ)
    {phi psi : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hrho : 0 ≤ rho) (hell : IsPlanarStronglyElliptic lam mu)
    (hphi : ContDiffAt ℝ 3 phi x) (hpsi : ContDiffAt ℝ 3 psi x) :
    kupradzeNavierOp lam mu rho omega (helmholtzClebschField phi psi) x =
      ((lam + 2 * mu : ℝ) : ℂ) •
        planarGrad (fun y ↦
          planarScalarLaplacian phi y + (((pWaveNumber lam mu rho omega) ^ 2 : ℝ) : ℂ) * phi y) x +
      (mu : ℂ) •
        planarRotGrad (fun y ↦
          planarScalarLaplacian psi y + (((sWaveNumber mu rho omega) ^ 2 : ℝ) : ℂ) * psi y) x := by
  have hu2 : ContDiffAt ℝ 2 (helmholtzClebschField phi psi) x := by
    rw [funext (helmholtzClebschField_def phi psi)]
    exact (contDiffAt_planarVecMk (contDiffAt_two_planarPartial_of_three hphi 0)
      (contDiffAt_two_planarPartial_of_three hphi 1)).add
      (contDiffAt_planarVecMk (contDiffAt_two_planarPartial_of_three hpsi 1)
        (contDiffAt_two_planarPartial_of_three hpsi 0).neg)
  have h2_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 phi y ∧ ContDiffAt ℝ 2 psi y :=
    ((hphi.eventually (by simp)).and (hpsi.eventually (by simp))).mono fun _ ⟨h₁, h₂⟩ ↦
      ⟨h₁.of_le (by norm_num), h₂.of_le (by norm_num)⟩
  have hd_phi : DifferentiableAt ℝ phi x := (hphi.of_le (by norm_num)).differentiableAt one_ne_zero
  have hd_psi : DifferentiableAt ℝ psi x := (hpsi.of_le (by norm_num)).differentiableAt one_ne_zero
  have hkp : ((lam : ℂ) + 2 * (mu : ℂ)) * (pWaveNumber lam mu rho omega : ℂ) ^ 2 =
      (rho : ℂ) * (omega : ℂ) ^ 2 := by
    simpa using congr_arg Complex.ofReal (mul_pWaveNumber_sq hrho hell.2 omega)
  have hks : (mu : ℂ) * (sWaveNumber mu rho omega : ℂ) ^ 2 = (rho : ℂ) * (omega : ℂ) ^ 2 := by
    simpa using congr_arg Complex.ofReal (mul_sWaveNumber_sq hrho hell.1 omega)
  rw [kupradzeNavierOp_def, lameNavierOp_eq_grad_div_sub_rotGrad_curl lam mu hu2,
    planarGrad_congr_nhds (h2_ev.mono fun _ ⟨h₁, h₂⟩ ↦ planarDiv_helmholtzClebschField h₁ h₂),
    planarRotGrad_congr_nhds (h2_ev.mono fun _ ⟨h₁, h₂⟩ ↦ planarCurl_helmholtzClebschField h₁ h₂),
    planarRotGrad_neg, helmholtzClebschField_def,
    planarGrad_add (differentiableAt_planarScalarLaplacian_of_three hphi) (hd_phi.const_mul _),
    planarRotGrad_add (differentiableAt_planarScalarLaplacian_of_three hpsi) (hd_psi.const_mul _),
    planarGrad_const_mul, planarRotGrad_const_mul]
  apply euclideanFinTwo_ext <;>
    (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, planarGrad_apply,
       planarRotGrad_zero_apply, planarRotGrad_one_apply, smul_eq_mul, Complex.ofReal_add,
       Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow])
  · linear_combination -planarPartial 0 phi x * hkp - planarPartial 1 psi x * hks
  · linear_combination -planarPartial 1 phi x * hkp + planarPartial 0 psi x * hks

/-- Forward Helmholtz-to-Lamé synthesis on an open set `Ω`: if `φ, ψ` are `C^3` on `Ω` and satisfy
`Δφ + k_p^2 φ = 0` and `Δψ + k_s^2 ψ = 0` on `Ω`, then `kupradzeNavierOp ... U(φ, ψ) = 0` on `Ω`. -/
theorem kupradzeNavierOp_helmholtzClebschField_eq_zero_on {lam mu rho : ℝ} (omega : ℝ)
    {phi psi : EuclideanSpace ℝ (Fin 2) → ℂ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hrho : 0 ≤ rho) (hell : IsPlanarStronglyElliptic lam mu) (hΩ : IsOpen Ω)
    (hphi : ContDiffOn ℝ 3 phi Ω) (hpsi : ContDiffOn ℝ 3 psi Ω)
    (hhelm_phi : ∀ x ∈ Ω,
      planarScalarLaplacian phi x + (((pWaveNumber lam mu rho omega) ^ 2 : ℝ) : ℂ) * phi x = 0)
    (hhelm_psi : ∀ x ∈ Ω,
      planarScalarLaplacian psi x + (((sWaveNumber mu rho omega) ^ 2 : ℝ) : ℂ) * psi x = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    kupradzeNavierOp lam mu rho omega (helmholtzClebschField phi psi) x = 0 := by
  have hmem : Ω ∈ 𝓝 x := hΩ.mem_nhds hx
  rw [kupradzeNavierOp_helmholtzClebschField omega hrho hell (hphi.contDiffAt hmem)
    (hpsi.contDiffAt hmem),
    planarGrad_congr_nhds (Filter.eventuallyEq_of_mem hmem fun y hy ↦ hhelm_phi y hy),
    planarRotGrad_congr_nhds (Filter.eventuallyEq_of_mem hmem fun y hy ↦ hhelm_psi y hy),
    show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℂ)) = 0 from rfl,
    planarGrad_zero, planarRotGrad_zero, smul_zero, smul_zero, add_zero]

/-- Divergence recovery `div U(φ, ψ)(x) = -k_p^2 φ(x)` on an open set `Ω`. -/
theorem planarDiv_helmholtzClebschField_eq_neg_sq_mul_on {lam mu rho omega : ℝ}
    {phi psi : EuclideanSpace ℝ (Fin 2) → ℂ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) (hphi : ContDiffOn ℝ 2 phi Ω) (hpsi : ContDiffOn ℝ 2 psi Ω)
    (hhelm_phi : ∀ x ∈ Ω,
      planarScalarLaplacian phi x + (((pWaveNumber lam mu rho omega) ^ 2 : ℝ) : ℂ) * phi x = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    planarDiv (helmholtzClebschField phi psi) x =
      -(((pWaveNumber lam mu rho omega) ^ 2 : ℝ) : ℂ) * phi x := by
  rw [planarDiv_helmholtzClebschField_of_contDiffOn hphi hpsi hΩ le_rfl hx]
  linear_combination hhelm_phi x hx

/-- Scalar-curl recovery `curl_2 U(φ, ψ)(x) = k_s^2 ψ(x)` on an open set `Ω`. -/
theorem planarCurl_helmholtzClebschField_eq_sq_mul_on {mu rho omega : ℝ}
    {phi psi : EuclideanSpace ℝ (Fin 2) → ℂ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) (hphi : ContDiffOn ℝ 2 phi Ω) (hpsi : ContDiffOn ℝ 2 psi Ω)
    (hhelm_psi : ∀ x ∈ Ω,
      planarScalarLaplacian psi x + (((sWaveNumber mu rho omega) ^ 2 : ℝ) : ℂ) * psi x = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    planarCurl (helmholtzClebschField phi psi) x =
      (((sWaveNumber mu rho omega) ^ 2 : ℝ) : ℂ) * psi x := by
  rw [planarCurl_helmholtzClebschField_of_contDiffOn hphi hpsi hΩ le_rfl hx]
  linear_combination -(hhelm_psi x hx)

/-- Pointwise converse synthesis: if `u` is `C^2` at `x` and `kupradzeNavierOp ... u x = 0`
(`0 < ρ`, `0 < ω`, `IsPlanarStronglyElliptic lam mu`), then `u(x) = ∇φ_u(x) + ∇^⊥ ψ_u(x)`. -/
theorem eq_helmholtzClebschField_potentials_at {lam mu rho omega : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hrho : 0 < rho) (homega : 0 < omega) (hell : IsPlanarStronglyElliptic lam mu)
    (hu : ContDiffAt ℝ 2 u x) (hkupr : kupradzeNavierOp lam mu rho omega u x = 0) :
    u x = helmholtzClebschField (compressionalPotential lam mu rho omega u)
      (shearPotential mu rho omega u) x := by
  have hro_ne : ((rho * omega ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos hrho (sq_pos_of_pos homega)).ne'
  have hkp_ne : (((pWaveNumber lam mu rho omega) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (pWaveNumber_pos hrho homega hell.2)).ne'
  have hks_ne : (((sWaveNumber mu rho omega) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (sWaveNumber_pos hrho homega hell.1)).ne'
  have hkp : ((lam + 2 * mu : ℝ) : ℂ) =
      ((rho * omega ^ 2 : ℝ) : ℂ) * (((pWaveNumber lam mu rho omega) ^ 2 : ℝ) : ℂ)⁻¹ := by
    have hm : ((lam + 2 * mu : ℝ) : ℂ) * (((pWaveNumber lam mu rho omega) ^ 2 : ℝ) : ℂ) =
        ((rho * omega ^ 2 : ℝ) : ℂ) := by exact_mod_cast mul_pWaveNumber_sq hrho.le hell.2 omega
    rw [← hm, mul_assoc, mul_inv_cancel₀ hkp_ne, mul_one]
  have hks : (mu : ℂ) =
      ((rho * omega ^ 2 : ℝ) : ℂ) * (((sWaveNumber mu rho omega) ^ 2 : ℝ) : ℂ)⁻¹ := by
    have hm : (mu : ℂ) * (((sWaveNumber mu rho omega) ^ 2 : ℝ) : ℂ) =
        ((rho * omega ^ 2 : ℝ) : ℂ) := by exact_mod_cast mul_sWaveNumber_sq hrho.le hell.1 omega
    rw [← hm, mul_assoc, mul_inv_cancel₀ hks_ne, mul_one]
  rw [helmholtzClebschField_def, funext (compressionalPotential_def lam mu rho omega u),
    funext (shearPotential_def mu rho omega u), planarGrad_const_mul, planarRotGrad_const_mul]
  rw [kupradzeNavierOp_def, lameNavierOp_eq_grad_div_sub_rotGrad_curl lam mu hu] at hkupr
  apply euclideanFinTwo_ext <;>
    [have h := congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hkupr;
     have h := congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hkupr] <;>
    (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
       hkp, hks] at h ⊢;
     exact mul_left_cancel₀ hro_ne (by linear_combination h))

/-- Open-domain converse Helmholtz–Clebsch decomposition: every `C^n` (`2 ≤ n`) solution of
`kupradzeNavierOp lam mu rho omega u = 0` on `Ω` equals `U(φ_u, ψ_u)` on `Ω`. -/
theorem eq_helmholtzClebschField_potentials_on {n : ℕ∞ω} {lam mu rho omega : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hrho : 0 < rho) (homega : 0 < omega) (hell : IsPlanarStronglyElliptic lam mu)
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ n u Ω) (hn : 2 ≤ n)
    (hkupr : ∀ x ∈ Ω, kupradzeNavierOp lam mu rho omega u x = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    u x = helmholtzClebschField (compressionalPotential lam mu rho omega u)
      (shearPotential mu rho omega u) x :=
  eq_helmholtzClebschField_potentials_at hrho homega hell
    ((hu.contDiffAt (hΩ.mem_nhds hx)).of_le hn) (hkupr x hx)

private lemma contDiffAt_two_potentials_of_three (lam mu rho omega : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 3 u x) :
    ContDiffAt ℝ 2 (compressionalPotential lam mu rho omega u) x ∧
      ContDiffAt ℝ 2 (shearPotential mu rho omega u) x := by
  have hdiv : ContDiffAt ℝ 2 (planarDiv u) x := by
    rw [funext (planarDiv_def u)]
    exact (contDiffAt_two_planarPartial_of_three (hu.coord 0) 0).add
      (contDiffAt_two_planarPartial_of_three (hu.coord 1) 1)
  have hcurl : ContDiffAt ℝ 2 (planarCurl u) x := by
    rw [funext (planarCurl_def u)]
    exact (contDiffAt_two_planarPartial_of_three (hu.coord 1) 0).sub
      (contDiffAt_two_planarPartial_of_three (hu.coord 0) 1)
  exact ⟨by rw [funext (compressionalPotential_def lam mu rho omega u)];
            exact contDiffAt_const.mul hdiv,
    by rw [funext (shearPotential_def mu rho omega u)]; exact contDiffAt_const.mul hcurl⟩

/-- Converse compressional Helmholtz equation `Δφ_u + k_p^2 φ_u = 0` on `Ω` for `C^3` solutions. -/
theorem helmholtz_compressionalPotential_on {lam mu rho omega : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hrho : 0 < rho) (homega : 0 < omega) (hell : IsPlanarStronglyElliptic lam mu)
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 3 u Ω)
    (hkupr : ∀ x ∈ Ω, kupradzeNavierOp lam mu rho omega u x = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    planarScalarLaplacian (compressionalPotential lam mu rho omega u) x +
      (((pWaveNumber lam mu rho omega) ^ 2 : ℝ) : ℂ) *
        compressionalPotential lam mu rho omega u x = 0 := by
  have hmem : Ω ∈ 𝓝 x := hΩ.mem_nhds hx
  obtain ⟨hphi2, hpsi2⟩ := contDiffAt_two_potentials_of_three lam mu rho omega (hu.contDiffAt hmem)
  have hu_ev : u =ᶠ[𝓝 x] helmholtzClebschField (compressionalPotential lam mu rho omega u)
      (shearPotential mu rho omega u) :=
    Filter.eventuallyEq_of_mem hmem fun y hy ↦
      eq_helmholtzClebschField_potentials_on hrho homega hell hΩ hu (by norm_num) hkupr hy
  have hkp_ne : (((pWaveNumber lam mu rho omega) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (pWaveNumber_pos hrho homega hell.2)).ne'
  rw [← planarDiv_helmholtzClebschField hphi2 hpsi2, ← planarDiv_congr_nhds hu_ev,
    compressionalPotential_def]; field_simp [hkp_ne]; ring

/-- Converse shear Helmholtz equation `Δψ_u + k_s^2 ψ_u = 0` on `Ω` for `C^3` solutions. -/
theorem helmholtz_shearPotential_on {lam mu rho omega : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hrho : 0 < rho) (homega : 0 < omega) (hell : IsPlanarStronglyElliptic lam mu)
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 3 u Ω)
    (hkupr : ∀ x ∈ Ω, kupradzeNavierOp lam mu rho omega u x = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    planarScalarLaplacian (shearPotential mu rho omega u) x +
      (((sWaveNumber mu rho omega) ^ 2 : ℝ) : ℂ) * shearPotential mu rho omega u x = 0 := by
  have hmem : Ω ∈ 𝓝 x := hΩ.mem_nhds hx
  obtain ⟨hphi2, hpsi2⟩ := contDiffAt_two_potentials_of_three lam mu rho omega (hu.contDiffAt hmem)
  have hu_ev : u =ᶠ[𝓝 x] helmholtzClebschField (compressionalPotential lam mu rho omega u)
      (shearPotential mu rho omega u) :=
    Filter.eventuallyEq_of_mem hmem fun y hy ↦
      eq_helmholtzClebschField_potentials_on hrho homega hell hΩ hu (by norm_num) hkupr hy
  have hcurl_eq : planarCurl u x = -planarScalarLaplacian (shearPotential mu rho omega u) x := by
    rw [planarCurl_congr_nhds hu_ev, planarCurl_helmholtzClebschField hphi2 hpsi2]
  have hks_ne : (((sWaveNumber mu rho omega) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (sWaveNumber_pos hrho homega hell.1)).ne'
  rw [show planarScalarLaplacian (shearPotential mu rho omega u) x = -planarCurl u x by
    linear_combination hcurl_eq, shearPotential_def]; field_simp [hks_ne]; ring

/-- Uniqueness of Helmholtz–Clebsch scalar potentials on an open set `Ω`: any `C^2` Helmholtz pair
`(φ, ψ)` synthesizing `u` on `Ω` coincides with `(compressionalPotential u, shearPotential u)`. -/
theorem eq_potentials_of_helmholtzClebschField_on {lam mu rho omega : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {phi psi : EuclideanSpace ℝ (Fin 2) → ℂ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hrho : 0 < rho) (homega : 0 < omega) (hell : IsPlanarStronglyElliptic lam mu)
    (hΩ : IsOpen Ω) (hphi : ContDiffOn ℝ 2 phi Ω) (hpsi : ContDiffOn ℝ 2 psi Ω)
    (hhelm_phi : ∀ x ∈ Ω,
      planarScalarLaplacian phi x + (((pWaveNumber lam mu rho omega) ^ 2 : ℝ) : ℂ) * phi x = 0)
    (hhelm_psi : ∀ x ∈ Ω,
      planarScalarLaplacian psi x + (((sWaveNumber mu rho omega) ^ 2 : ℝ) : ℂ) * psi x = 0)
    (hrep : ∀ x ∈ Ω, helmholtzClebschField phi psi x = u x)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    phi x = compressionalPotential lam mu rho omega u x ∧
      psi x = shearPotential mu rho omega u x := by
  have hrep_ev : helmholtzClebschField phi psi =ᶠ[𝓝 x] u :=
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) fun y hy ↦ hrep y hy
  have hdiv : planarDiv u x = -(((pWaveNumber lam mu rho omega) ^ 2 : ℝ) : ℂ) * phi x := by
    rw [← planarDiv_congr_nhds hrep_ev]
    exact planarDiv_helmholtzClebschField_eq_neg_sq_mul_on hΩ hphi hpsi hhelm_phi hx
  have hcurl : planarCurl u x = (((sWaveNumber mu rho omega) ^ 2 : ℝ) : ℂ) * psi x := by
    rw [← planarCurl_congr_nhds hrep_ev]
    exact planarCurl_helmholtzClebschField_eq_sq_mul_on hΩ hphi hpsi hhelm_psi hx
  have hkp_ne : (((pWaveNumber lam mu rho omega) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (pWaveNumber_pos hrho homega hell.2)).ne'
  have hks_ne : (((sWaveNumber mu rho omega) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (sWaveNumber_pos hrho homega hell.1)).ne'
  exact ⟨by rw [compressionalPotential_def, hdiv]; field_simp [hkp_ne],
    by rw [shearPotential_def, hcurl]; field_simp [hks_ne]⟩

end HelmholtzLameEquivalence

/-! ### Monochromatic Longitudinal and Shear Plane Waves and Exact Boundary Tractions -/

section PlaneWaves

/-- Real-to-complex coordinate embedding `d ↦ (d_0, d_1)` into `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def realToComplexVec (d : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  planarVecMk (d 0 : ℂ) (d 1 : ℂ)

/-- Definitional unfolding of `realToComplexVec`. -/
lemma realToComplexVec_def (d : EuclideanSpace ℝ (Fin 2)) :
    realToComplexVec d = planarVecMk (d 0 : ℂ) (d 1 : ℂ) := rfl

/-- Coordinate evaluation of `realToComplexVec d`. -/
@[simp, grind =] lemma realToComplexVec_apply (d : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    realToComplexVec d i = (d i : ℂ) := by fin_cases i <;> rfl

/-- The real-to-complex embedding maps `0` to `0`. -/
@[simp, grind =] lemma realToComplexVec_zero : realToComplexVec 0 = 0 :=
  euclideanFinTwo_ext (by simp) (by simp)

/-- Additivity of `realToComplexVec`. -/
@[simp, grind =] lemma realToComplexVec_add (d₁ d₂ : EuclideanSpace ℝ (Fin 2)) :
    realToComplexVec (d₁ + d₂) = realToComplexVec d₁ + realToComplexVec d₂ :=
  euclideanFinTwo_ext (by simp) (by simp)

/-- Real scalar homogeneity of `realToComplexVec`. -/
@[simp, grind =] lemma realToComplexVec_smul (c : ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    realToComplexVec (c • d) = (c : ℂ) • realToComplexVec d :=
  euclideanFinTwo_ext (by simp) (by simp)

/-- The real-to-complex embedding preserves the Euclidean norm. -/
@[simp, grind =] lemma norm_realToComplexVec (d : EuclideanSpace ℝ (Fin 2)) :
    ‖realToComplexVec d‖ = ‖d‖ := by
  have hsq : ‖realToComplexVec d‖ ^ 2 = ‖d‖ ^ 2 := by
    rw [realToComplexVec_def, norm_sq_planarVecMk, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]; simp
  nlinarith [hsq, norm_nonneg (realToComplexVec d), norm_nonneg d]

/-- Longitudinal plane wave `u^p(x; d) = exp(i k_p ⟪d, x⟫_ℝ) • realToComplexVec d`. -/
noncomputable def longitudinalPlaneWave (lam mu rho omega : ℝ)
    (d x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  Complex.exp (Complex.I * (pWaveNumber lam mu rho omega : ℂ) * (⟪d, x⟫_ℝ : ℂ)) •
    realToComplexVec d

/-- Definitional unfolding of `longitudinalPlaneWave`. -/
lemma longitudinalPlaneWave_def (lam mu rho omega : ℝ) (d x : EuclideanSpace ℝ (Fin 2)) :
    longitudinalPlaneWave lam mu rho omega d x =
      Complex.exp (Complex.I * (pWaveNumber lam mu rho omega : ℂ) * (⟪d, x⟫_ℝ : ℂ)) •
        realToComplexVec d := rfl

/-- Coordinate evaluation of `longitudinalPlaneWave`. -/
@[simp, grind =] lemma longitudinalPlaneWave_apply (lam mu rho omega : ℝ)
    (d x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    longitudinalPlaneWave lam mu rho omega d x i =
      Complex.exp (Complex.I * (pWaveNumber lam mu rho omega : ℂ) * (⟪d, x⟫_ℝ : ℂ)) *
        (d i : ℂ) := by simp [longitudinalPlaneWave_def]

/-- Shear plane wave `u^s(x; d) = exp(i k_s ⟪d, x⟫_ℝ) • realToComplexVec (orthogVec d)`. -/
noncomputable def shearPlaneWave (mu rho omega : ℝ)
    (d x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  Complex.exp (Complex.I * (sWaveNumber mu rho omega : ℂ) * (⟪d, x⟫_ℝ : ℂ)) •
    realToComplexVec (orthogVec d)

/-- Definitional unfolding of `shearPlaneWave`. -/
lemma shearPlaneWave_def (mu rho omega : ℝ) (d x : EuclideanSpace ℝ (Fin 2)) :
    shearPlaneWave mu rho omega d x =
      Complex.exp (Complex.I * (sWaveNumber mu rho omega : ℂ) * (⟪d, x⟫_ℝ : ℂ)) •
        realToComplexVec (orthogVec d) := rfl

/-- Coordinate evaluation of `shearPlaneWave`. -/
@[simp, grind =] lemma shearPlaneWave_apply (mu rho omega : ℝ)
    (d x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    shearPlaneWave mu rho omega d x i =
      Complex.exp (Complex.I * (sWaveNumber mu rho omega : ℂ) * (⟪d, x⟫_ℝ : ℂ)) *
        (orthogVec d i : ℂ) := by simp [shearPlaneWave_def]

private noncomputable def planeWavePhase (k : ℝ) (d x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (⟪d, x⟫_ℝ : ℂ))

private noncomputable def genericPlaneWave (k : ℝ) (d : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  planeWavePhase k d x • p

private lemma contDiff_genericPlaneWave (k : ℝ) (d : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℂ (Fin 2)) : ContDiff ℝ ∞ (genericPlaneWave k d p) :=
  (Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (innerSL ℝ d).contDiff))).smul
    contDiff_const

private lemma planarPartial_planeWavePhase (k : ℝ) (d x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    planarPartial j (planeWavePhase k d) x =
      Complex.I * (k : ℂ) * (d j : ℂ) * planeWavePhase k d x := by
  have h2 : HasFDerivAt (planeWavePhase k d) (planeWavePhase k d x • ((Complex.I * (k : ℂ)) •
      (Complex.ofRealCLM.comp (innerSL ℝ d)))) x :=
    ((Complex.ofRealCLM.hasFDerivAt.comp x (innerSL ℝ d).hasFDerivAt).const_mul _).cexp
  rw [h2.planarPartial j]
  have hdj : ⟪d, planarBasis j⟫_ℝ = d j := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases j <;> simp
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, hdj, smul_eq_mul]; ring

private lemma planarPartial_genericPlaneWave_coord (k : ℝ) (d : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    planarPartial j (fun y ↦ genericPlaneWave k d p y i) x =
      Complex.I * (k : ℂ) * (d j : ℂ) * p i * planeWavePhase k d x := by
  rw [show (fun y ↦ genericPlaneWave k d p y i) = fun y ↦ p i * planeWavePhase k d y by
    ext y; simp [genericPlaneWave, mul_comm], planarPartial_const_mul, planarPartial_planeWavePhase]
  ring

private lemma planarDiv_genericPlaneWave (k : ℝ) (d : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiv (genericPlaneWave k d p) x =
      Complex.I * (k : ℂ) * ((d 0 : ℂ) * p 0 + (d 1 : ℂ) * p 1) * planeWavePhase k d x := by
  rw [planarDiv_def, planarPartial_genericPlaneWave_coord, planarPartial_genericPlaneWave_coord]
  ring

private lemma planarCurl_genericPlaneWave (k : ℝ) (d : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    planarCurl (genericPlaneWave k d p) x =
      Complex.I * (k : ℂ) * ((d 0 : ℂ) * p 1 - (d 1 : ℂ) * p 0) * planeWavePhase k d x := by
  rw [planarCurl_def, planarPartial_genericPlaneWave_coord, planarPartial_genericPlaneWave_coord]
  ring

private lemma lameNavierOp_genericPlaneWave (lam mu k : ℝ) (d : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    lameNavierOp lam mu (genericPlaneWave k d p) x =
      (-(k : ℂ) ^ 2 * planeWavePhase k d x) • kelvinChristoffelAction lam mu d p := by
  have hnorm : ‖d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hlap : ∀ i : Fin 2, planarScalarLaplacian (fun y ↦ genericPlaneWave k d p y i) x =
      -(k : ℂ) ^ 2 * (((d 0 : ℂ) ^ 2 + (d 1 : ℂ) ^ 2) * p i) * planeWavePhase k d x := fun i ↦ by
    have hd : ∀ j : Fin 2, planarPartial j (fun y ↦ genericPlaneWave k d p y i) =
        fun y ↦ (Complex.I * (k : ℂ) * (d j : ℂ) * p i) * planeWavePhase k d y := fun j ↦
      funext fun y ↦ planarPartial_genericPlaneWave_coord k d p y i j
    rw [planarScalarLaplacian_def, hd 0, hd 1, planarPartial_const_mul, planarPartial_const_mul,
      planarPartial_planeWavePhase, planarPartial_planeWavePhase]
    ring_nf; rw [Complex.I_sq]; ring
  apply euclideanFinTwo_ext <;>
    (simp only [lameNavierOp_apply, hlap, funext (planarDiv_genericPlaneWave k d p),
      planarPartial_const_mul, planarPartial_planeWavePhase, PiLp.smul_apply,
      kelvinChristoffelAction_apply, Fin.sum_univ_two, kelvinChristoffelSymbol_apply, ↓reduceIte,
      (by decide : ¬((0 : Fin 2) = 1)), (by decide : ¬((1 : Fin 2) = 0)), hnorm, smul_eq_mul];
     push_cast; ring_nf; rw [Complex.I_sq]; ring)

private lemma conormalTraction_genericPlaneWave (lam mu k : ℝ)
    (d nu : EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    conormalTraction lam mu (genericPlaneWave k d p) nu x i =
      Complex.I * (k : ℂ) * planeWavePhase k d x *
        ((lam : ℂ) * ((d 0 : ℂ) * p 0 + (d 1 : ℂ) * p 1) * (nu i : ℂ) +
          (mu : ℂ) * ∑ j : Fin 2, ((d j : ℂ) * p i + (d i : ℂ) * p j) * (nu j : ℂ)) := by
  rw [conormalTraction_apply_eq_div_add_strain, planarDiv_genericPlaneWave, Fin.sum_univ_two,
    Fin.sum_univ_two, planarPartial_genericPlaneWave_coord, planarPartial_genericPlaneWave_coord,
    planarPartial_genericPlaneWave_coord, planarPartial_genericPlaneWave_coord]; ring

private lemma complex_dot_self_eq_one_of_norm_eq_one {d : EuclideanSpace ℝ (Fin 2)}
    (hd : ‖d‖ = 1) : (d 0 : ℂ) * (d 0 : ℂ) + (d 1 : ℂ) * (d 1 : ℂ) = 1 := by
  have hsq := EuclideanSpace.real_norm_sq_eq d
  rw [hd, one_pow, Fin.sum_univ_two] at hsq
  exact_mod_cast (by linarith : d 0 * d 0 + d 1 * d 1 = 1)

private lemma ofReal_inner_fin_two (u v : EuclideanSpace ℝ (Fin 2)) :
    (⟪u, v⟫_ℝ : ℂ) = (u 0 : ℂ) * (v 0 : ℂ) + (u 1 : ℂ) * (v 1 : ℂ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- The monochromatic longitudinal plane wave is `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_longitudinalPlaneWave (lam mu rho omega : ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ (longitudinalPlaneWave lam mu rho omega d) :=
  contDiff_genericPlaneWave (pWaveNumber lam mu rho omega) d (realToComplexVec d)

/-- The monochromatic shear plane wave is `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_shearPlaneWave (mu rho omega : ℝ) (d : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ (shearPlaneWave mu rho omega d) :=
  contDiff_genericPlaneWave (sWaveNumber mu rho omega) d (realToComplexVec (orthogVec d))

/-- Monochromatic longitudinal plane waves (`‖d‖ = 1`) solve `K_{λ,μ,ρ,ω} u^p = 0`. -/
theorem kupradzeNavierOp_longitudinalPlaneWave {lam mu rho : ℝ} (omega : ℝ)
    {d : EuclideanSpace ℝ (Fin 2)} (hrho : 0 ≤ rho) (hp : 0 < lam + 2 * mu) (hd : ‖d‖ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    kupradzeNavierOp lam mu rho omega (longitudinalPlaneWave lam mu rho omega d) x = 0 := by
  have hcast : (pWaveNumber lam mu rho omega : ℂ) ^ 2 * ((lam + 2 * mu : ℝ) : ℂ) =
      ((rho * omega ^ 2 : ℝ) : ℂ) := by
    simpa [mul_comm] using congr_arg Complex.ofReal (mul_pWaveNumber_sq hrho hp omega)
  rw [kupradzeNavierOp_def, show longitudinalPlaneWave lam mu rho omega d =
      genericPlaneWave (pWaveNumber lam mu rho omega) d (realToComplexVec d) from rfl,
    lameNavierOp_genericPlaneWave, realToComplexVec_def, kelvinChristoffelAction_self, hd, one_pow,
    mul_one, genericPlaneWave, smul_smul, smul_smul, ← add_smul,
    show -(pWaveNumber lam mu rho omega : ℂ) ^ 2 *
        planeWavePhase (pWaveNumber lam mu rho omega) d x * ((lam + 2 * mu : ℝ) : ℂ) +
        ((rho * omega ^ 2 : ℝ) : ℂ) * planeWavePhase (pWaveNumber lam mu rho omega) d x = 0 by
      linear_combination -planeWavePhase (pWaveNumber lam mu rho omega) d x * hcast,
    zero_smul]

/-- Monochromatic shear plane waves (`‖d‖ = 1`) solve `K_{λ,μ,ρ,ω} u^s = 0`. -/
theorem kupradzeNavierOp_shearPlaneWave (lam : ℝ) {mu rho : ℝ} (omega : ℝ)
    {d : EuclideanSpace ℝ (Fin 2)} (hrho : 0 ≤ rho) (hmu : 0 < mu) (hd : ‖d‖ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    kupradzeNavierOp lam mu rho omega (shearPlaneWave mu rho omega d) x = 0 := by
  have hcast : (sWaveNumber mu rho omega : ℂ) ^ 2 * (mu : ℂ) = ((rho * omega ^ 2 : ℝ) : ℂ) := by
    simpa [mul_comm] using congr_arg Complex.ofReal (mul_sWaveNumber_sq hrho hmu omega)
  rw [kupradzeNavierOp_def, show shearPlaneWave mu rho omega d =
      genericPlaneWave (sWaveNumber mu rho omega) d (realToComplexVec (orthogVec d)) from rfl,
    lameNavierOp_genericPlaneWave, realToComplexVec_def, kelvinChristoffelAction_orthogVec, hd,
    one_pow, mul_one, genericPlaneWave, smul_smul, smul_smul, ← add_smul,
    show -(sWaveNumber mu rho omega : ℂ) ^ 2 *
        planeWavePhase (sWaveNumber mu rho omega) d x * (mu : ℂ) +
        ((rho * omega ^ 2 : ℝ) : ℂ) * planeWavePhase (sWaveNumber mu rho omega) d x = 0 by
      linear_combination -planeWavePhase (sWaveNumber mu rho omega) d x * hcast,
    zero_smul]

/-- Longitudinal plane waves are irrotational: `curl_2 u^p(x; d) = 0` unconditionally. -/
@[simp, grind =] theorem planarCurl_longitudinalPlaneWave (lam mu rho omega : ℝ)
    (d x : EuclideanSpace ℝ (Fin 2)) :
    planarCurl (longitudinalPlaneWave lam mu rho omega d) x = 0 := by
  rw [show longitudinalPlaneWave lam mu rho omega d =
      genericPlaneWave (pWaveNumber lam mu rho omega) d (realToComplexVec d) from rfl,
    planarCurl_genericPlaneWave, realToComplexVec_apply, realToComplexVec_apply]; ring

/-- Exact divergence `div u^p(x; d) = i k_p exp(i k_p ⟪d, x⟫_ℝ)` for `‖d‖ = 1`. -/
theorem planarDiv_longitudinalPlaneWave (lam mu rho omega : ℝ)
    {d : EuclideanSpace ℝ (Fin 2)} (hd : ‖d‖ = 1) (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiv (longitudinalPlaneWave lam mu rho omega d) x =
      Complex.I * (pWaveNumber lam mu rho omega : ℂ) *
        Complex.exp (Complex.I * (pWaveNumber lam mu rho omega : ℂ) * (⟪d, x⟫_ℝ : ℂ)) := by
  rw [show longitudinalPlaneWave lam mu rho omega d =
      genericPlaneWave (pWaveNumber lam mu rho omega) d (realToComplexVec d) from rfl,
    planarDiv_genericPlaneWave, realToComplexVec_apply, realToComplexVec_apply,
    complex_dot_self_eq_one_of_norm_eq_one hd, mul_one, planeWavePhase]

/-- Shear plane waves are solenoidal (equivoluminal): `div u^s(x; d) = 0` unconditionally. -/
@[simp, grind =] theorem planarDiv_shearPlaneWave (mu rho omega : ℝ)
    (d x : EuclideanSpace ℝ (Fin 2)) : planarDiv (shearPlaneWave mu rho omega d) x = 0 := by
  rw [show shearPlaneWave mu rho omega d =
      genericPlaneWave (sWaveNumber mu rho omega) d (realToComplexVec (orthogVec d)) from rfl,
    planarDiv_genericPlaneWave, realToComplexVec_apply, realToComplexVec_apply,
    orthogVec_zero_apply, orthogVec_one_apply, Complex.ofReal_neg]; ring

/-- Exact scalar curl `curl_2 u^s(x; d) = i k_s exp(i k_s ⟪d, x⟫_ℝ)` for `‖d‖ = 1`. -/
theorem planarCurl_shearPlaneWave (mu rho omega : ℝ)
    {d : EuclideanSpace ℝ (Fin 2)} (hd : ‖d‖ = 1) (x : EuclideanSpace ℝ (Fin 2)) :
    planarCurl (shearPlaneWave mu rho omega d) x =
      Complex.I * (sWaveNumber mu rho omega : ℂ) *
        Complex.exp (Complex.I * (sWaveNumber mu rho omega : ℂ) * (⟪d, x⟫_ℝ : ℂ)) := by
  rw [show shearPlaneWave mu rho omega d =
      genericPlaneWave (sWaveNumber mu rho omega) d (realToComplexVec (orthogVec d)) from rfl,
    planarCurl_genericPlaneWave, realToComplexVec_apply, realToComplexVec_apply,
    orthogVec_zero_apply, orthogVec_one_apply, Complex.ofReal_neg,
    show (d 0 : ℂ) * (d 0 : ℂ) - (d 1 : ℂ) * -(d 1 : ℂ) = 1 by
      linear_combination complex_dot_self_eq_one_of_norm_eq_one hd,
    mul_one, planeWavePhase]

/-- Conormal traction `T_{λ,μ}(u^p, ν)(x) = i k_p e^{i k_p ⟪d, x⟫} (λ ν + 2 μ ⟪d, ν⟫ d)`. -/
theorem conormalTraction_longitudinalPlaneWave (lam mu rho omega : ℝ)
    {d : EuclideanSpace ℝ (Fin 2)} (hd : ‖d‖ = 1) (nu x : EuclideanSpace ℝ (Fin 2)) :
    conormalTraction lam mu (longitudinalPlaneWave lam mu rho omega d) nu x =
      (Complex.I * (pWaveNumber lam mu rho omega : ℂ) *
        Complex.exp (Complex.I * (pWaveNumber lam mu rho omega : ℂ) * (⟪d, x⟫_ℝ : ℂ))) •
          ((lam : ℂ) • realToComplexVec nu +
            ((2 * mu * ⟪d, nu⟫_ℝ : ℝ) : ℂ) • realToComplexVec d) := by
  apply euclideanFinTwo_ext <;>
    (rw [show longitudinalPlaneWave lam mu rho omega d =
         genericPlaneWave (pWaveNumber lam mu rho omega) d (realToComplexVec d) from rfl,
       conormalTraction_genericPlaneWave, Fin.sum_univ_two];
     simp only [realToComplexVec_apply, complex_dot_self_eq_one_of_norm_eq_one hd, mul_one,
       PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
       ofReal_inner_fin_two, planeWavePhase];
     ring)

/-- Conormal traction `T_{λ,μ}(u^s, ν)(x) = i μ k_s e^{i k_s ⟪d, x⟫} (⟪d, ν⟫ d^⊥ + ⟪d^⊥, ν⟫ d)`. -/
theorem conormalTraction_shearPlaneWave (lam mu rho omega : ℝ)
    (d nu x : EuclideanSpace ℝ (Fin 2)) :
    conormalTraction lam mu (shearPlaneWave mu rho omega d) nu x =
      (Complex.I * (mu : ℂ) * (sWaveNumber mu rho omega : ℂ) *
        Complex.exp (Complex.I * (sWaveNumber mu rho omega : ℂ) * (⟪d, x⟫_ℝ : ℂ))) •
          ((⟪d, nu⟫_ℝ : ℂ) • realToComplexVec (orthogVec d) +
            (⟪orthogVec d, nu⟫_ℝ : ℂ) • realToComplexVec d) := by
  apply euclideanFinTwo_ext <;>
    (rw [show shearPlaneWave mu rho omega d =
         genericPlaneWave (sWaveNumber mu rho omega) d (realToComplexVec (orthogVec d)) from rfl,
       conormalTraction_genericPlaneWave, Fin.sum_univ_two];
     simp only [realToComplexVec_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
       ofReal_inner_fin_two, orthogVec_zero_apply, orthogVec_one_apply, Complex.ofReal_neg,
       planeWavePhase];
     ring)

end PlaneWaves

end Elasticity
