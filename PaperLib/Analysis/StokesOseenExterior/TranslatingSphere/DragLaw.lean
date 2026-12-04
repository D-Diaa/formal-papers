module

public import PaperLib.Analysis.StokesOseenExterior.Stokeslet.Fundamental
public import PaperLib.Analysis.StokesOseenExterior.Stokeslet.Operators
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Stokes' Translating Sphere, Newtonian Cauchy Stress, and Drag Law

This module formalizes the Newtonian Cauchy stress operator and Stokes' 1851 three-dimensional
stationary exterior creeping flow past a translating sphere of radius $a > 0$:

1. **Newtonian Cauchy stress operator** (`TauCeti.PDE.cauchyStress`): the symmetric stress operator
   $\mathcal{T}_\nu(u, p)(x) = -p(x)\,\mathrm{id}_E + \nu (D u(x) + D u(x)^*)$ on a
   finite-dimensional real inner product space $E$.
2. **Stokes' 1851 translating-sphere flow** (`TauCeti.PDE.stokesSphereVel`,
   `TauCeti.PDE.stokesSpherePress`): exact velocity and pressure fields on $\mathbb{R}^3$, their
   Stokeslet-plus-irrotational-dipole superposition, homogeneous classical Stokes PDE satisfaction
   on $\mathbb{R}^3 \setminus \{0\}$, no-slip vanishing on $\|x\| = a$, far-field convergence to
   $U$, constant normal traction $\frac{3 \nu}{2 a} U$ across $\|x\| = a$, and Stokes'
   $6 \pi \nu a U$ drag law over $S^2$.

## Main declarations

* `TauCeti.PDE.cauchyStress`, `TauCeti.PDE.inner_cauchyStress_eq`: Newtonian Cauchy stress operator
  and its pointwise self-adjointness.
* `TauCeti.PDE.stokesSphereVel`, `TauCeti.PDE.stokesSpherePress`: Stokes' translating-sphere
  velocity and pressure fields on $\mathbb{R}^3$.
* `TauCeti.PDE.stokesSphereVel_eq_superposition`,
  `TauCeti.PDE.stokesSpherePress_eq_neg_stokesletPress`,
  `TauCeti.PDE.isHomogeneousStokesOn_stokesSphere`,
  `TauCeti.PDE.stokesSphereVel_eq_zero_of_norm_eq`,
  `TauCeti.PDE.tendsto_stokesSphereVel_cocompact`,
  `TauCeti.PDE.tendsto_stokesSpherePress_cocompact`: Stokeslet-dipole superposition, homogeneous
  Stokes PDE satisfaction, no-slip boundary vanishing, and far-field asymptotics.
* `TauCeti.PDE.cauchyStress_stokesSphere_normal`,
  `TauCeti.PDE.integral_sphere_cauchyStress_stokesSphere`: constant sphere traction
  $\frac{3 \nu}{2 a} U$ and Stokes' $6 \pi \nu a U$ drag law.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### Newtonian Cauchy stress operator -/

section CauchyStress

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Newtonian Cauchy stress operator $\mathcal{T}_\nu(u, p)(x) =
-p(x)\,\mathrm{id}_E + \nu (D u(x) + D u(x)^*) \in \mathcal{L}(E, E)$ of a velocity field
$u : E \to E$ and pressure field $p : E \to \mathbb{R}$ with viscosity $\nu \in \mathbb{R}$. -/
def cauchyStress (ν : ℝ) (u : E → E) (p : E → ℝ) (x : E) : E →L[ℝ] E :=
  -(p x • ContinuousLinearMap.id ℝ E) + ν • (fderiv ℝ u x + (fderiv ℝ u x).adjoint)

/-- Definitional unfolding of the Newtonian Cauchy stress operator `cauchyStress`. -/
theorem cauchyStress_def (ν : ℝ) (u : E → E) (p : E → ℝ) (x : E) :
    cauchyStress ν u p x =
      -(p x • ContinuousLinearMap.id ℝ E) + ν • (fderiv ℝ u x + (fderiv ℝ u x).adjoint) := by
  rw [cauchyStress]

/-- Action of the Newtonian Cauchy stress operator `cauchyStress ν u p x` on a vector $v \in E$. -/
@[simp, grind =]
theorem cauchyStress_apply (ν : ℝ) (u : E → E) (p : E → ℝ) (x v : E) :
    cauchyStress ν u p x v = -(p x • v) + ν • (fderiv ℝ u x v + (fderiv ℝ u x).adjoint v) := by
  rw [cauchyStress_def]; simp

/-- Symmetry (self-adjointness) of the Newtonian Cauchy stress operator:
$\langle \mathcal{T}_\nu(u, p)(x)(v), w \rangle =
\langle v, \mathcal{T}_\nu(u, p)(x)(w) \rangle$. -/
theorem inner_cauchyStress_eq (ν : ℝ) (u : E → E) (p : E → ℝ) (x v w : E) :
    ⟪cauchyStress ν u p x v, w⟫_ℝ = ⟪v, cauchyStress ν u p x w⟫_ℝ := by
  simp only [cauchyStress_apply, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  ring

/-- For constant velocity $v_0$ and constant pressure $c_0$, the Newtonian Cauchy stress reduces to
purely isotropic hydrostatic compression $-c_0\,\mathrm{id}_E$. -/
theorem cauchyStress_const (ν : ℝ) (v₀ : E) (c₀ : ℝ) (x : E) :
    cauchyStress ν (fun _ : E ↦ v₀) (fun _ : E ↦ c₀) x = -(c₀ • ContinuousLinearMap.id ℝ E) := by
  ext v; simp

/-- For zero velocity and zero pressure, the Newtonian Cauchy stress vanishes identically. -/
theorem cauchyStress_zero (ν : ℝ) (x : E) : cauchyStress ν (0 : E → E) (0 : E → ℝ) x = 0 :=
  (cauchyStress_const ν 0 0 x).trans (by simp)

end CauchyStress

/-! ### Stokes' translating-sphere velocity and pressure fields -/

section StokesSphereDefs

/-- Stokes' translating-sphere velocity field $u^{\mathrm{sph}}_{a, U}(x)$ on $\mathbb{R}^3$ (taking
value $0$ at the origin), representing stationary creeping flow with far-field velocity $U$ past a
no-slip sphere of radius $a$. -/
def stokesSphereVel (a : ℝ) (U x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if x = 0 then 0
  else (1 - 3 * a / (4 * ‖x‖) - a ^ 3 / (4 * ‖x‖ ^ 3)) • U -
    ((3 * a / (4 * ‖x‖ ^ 3)) * (1 - a ^ 2 / ‖x‖ ^ 2) * ⟪x, U⟫_ℝ) • x

/-- Definitional unfolding of Stokes' translating-sphere velocity field `stokesSphereVel`. -/
theorem stokesSphereVel_def (a : ℝ) (U x : EuclideanSpace ℝ (Fin 3)) :
    stokesSphereVel a U x =
      if x = 0 then 0
      else (1 - 3 * a / (4 * ‖x‖) - a ^ 3 / (4 * ‖x‖ ^ 3)) • U -
        ((3 * a / (4 * ‖x‖ ^ 3)) * (1 - a ^ 2 / ‖x‖ ^ 2) * ⟪x, U⟫_ℝ) • x := by
  rw [stokesSphereVel]

/-- Stokes' translating-sphere velocity field evaluates to `0` at the origin. -/
@[simp, grind =]
theorem stokesSphereVel_zero_right (a : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    stokesSphereVel a U 0 = 0 := by simp [stokesSphereVel_def]

/-- Away from the origin, `stokesSphereVel` equals Stokes' explicit exterior velocity formula. -/
theorem stokesSphereVel_of_ne_zero (a : ℝ) (U : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    stokesSphereVel a U x =
      (1 - 3 * a / (4 * ‖x‖) - a ^ 3 / (4 * ‖x‖ ^ 3)) • U -
        ((3 * a / (4 * ‖x‖ ^ 3)) * (1 - a ^ 2 / ‖x‖ ^ 2) * ⟪x, U⟫_ℝ) • x := by
  rw [stokesSphereVel_def]; simp [hx]

/-- Stokes' translating-sphere velocity field vanishes at zero far-field velocity $U = 0$. -/
@[simp, grind =]
theorem stokesSphereVel_zero_vel (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    stokesSphereVel a 0 x = 0 := by
  by_cases hx : x = 0 <;> simp [stokesSphereVel_def, hx]

/-- Linearity of `stokesSphereVel` in the far-field velocity $U$ (addition). -/
theorem stokesSphereVel_add_vel (a : ℝ) (U₁ U₂ x : EuclideanSpace ℝ (Fin 3)) :
    stokesSphereVel a (U₁ + U₂) x = stokesSphereVel a U₁ x + stokesSphereVel a U₂ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simp only [stokesSphereVel_of_ne_zero _ _ hx, inner_add_right, smul_add, mul_add, add_smul]
    abel

/-- Linearity of `stokesSphereVel` in the far-field velocity $U$ (scalar multiplication). -/
theorem stokesSphereVel_smul_vel (a c : ℝ) (U x : EuclideanSpace ℝ (Fin 3)) :
    stokesSphereVel a (c • U) x = c • stokesSphereVel a U x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [stokesSphereVel_of_ne_zero _ _ hx, stokesSphereVel_of_ne_zero _ _ hx, real_inner_smul_right]
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Stokes' translating-sphere pressure field
$p^{\mathrm{sph}}_{a, \nu, U}(x) = -\frac{3 \nu a}{2 \|x\|^3} \langle x, U \rangle$ on
$\mathbb{R}^3$ (taking value $0$ at the origin). -/
def stokesSpherePress (a ν : ℝ) (U x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(3 * ν * a / (2 * ‖x‖ ^ 3)) * ⟪x, U⟫_ℝ

/-- Definitional unfolding of Stokes' translating-sphere pressure field `stokesSpherePress`. -/
theorem stokesSpherePress_def (a ν : ℝ) (U x : EuclideanSpace ℝ (Fin 3)) :
    stokesSpherePress a ν U x = -(3 * ν * a / (2 * ‖x‖ ^ 3)) * ⟪x, U⟫_ℝ := by
  rw [stokesSpherePress]

/-- Stokes' translating-sphere pressure field evaluates to `0` at the origin. -/
@[simp, grind =]
theorem stokesSpherePress_zero_right (a ν : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    stokesSpherePress a ν U 0 = 0 := by simp [stokesSpherePress_def]

/-- Stokes' translating-sphere pressure field vanishes at zero far-field velocity $U = 0$. -/
@[simp, grind =]
theorem stokesSpherePress_zero_vel (a ν : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    stokesSpherePress a ν 0 x = 0 := by simp [stokesSpherePress_def]

/-- Linearity of `stokesSpherePress` in the far-field velocity $U$ (addition). -/
theorem stokesSpherePress_add_vel (a ν : ℝ) (U₁ U₂ x : EuclideanSpace ℝ (Fin 3)) :
    stokesSpherePress a ν (U₁ + U₂) x =
      stokesSpherePress a ν U₁ x + stokesSpherePress a ν U₂ x := by
  simp only [stokesSpherePress_def, inner_add_right]; ring

/-- Linearity of `stokesSpherePress` in the far-field velocity $U$ (scalar multiplication). -/
theorem stokesSpherePress_smul_vel (a ν c : ℝ) (U x : EuclideanSpace ℝ (Fin 3)) :
    stokesSpherePress a ν (c • U) x = c * stokesSpherePress a ν U x := by
  simp only [stokesSpherePress_def, real_inner_smul_right]; ring

end StokesSphereDefs

/-! ### Smoothness, Stokeslet-dipole superposition, PDE, traction, and Stokes' drag law -/

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

section StokesSphereProperties

/-- Stokes' translating-sphere velocity field is $C^\infty$ on $\mathbb{R}^3 \setminus \{0\}$. -/
theorem contDiffOn_stokesSphereVel (a : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    ContDiffOn ℝ ∞ (stokesSphereVel a U) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine ContDiffOn.congr (f := fun y : Vec3 ↦
      (1 - 3 * a / (4 * ‖y‖) - a ^ 3 / (4 * ‖y‖ ^ 3)) • U -
        ((3 * a / (4 * ‖y‖ ^ 3)) * (1 - a ^ 2 / ‖y‖ ^ 2) * ⟪y, U⟫_ℝ) • y) ?_
    fun x hx ↦ stokesSphereVel_of_ne_zero a U (mem_compl_singleton_iff.mp hx)
  intro x hx
  have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp hx
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  have hn : ContDiffAt ℝ ∞ (fun y : Vec3 ↦ ‖y‖) x := contDiffAt_norm ℝ hx0
  have hc1 := (((contDiffAt_const (c := (1 : ℝ))).sub
    ((contDiffAt_const (c := 3 * a)).div ((contDiffAt_const (c := (4 : ℝ))).mul hn)
      (by positivity))).sub
    ((contDiffAt_const (c := a ^ 3)).div ((contDiffAt_const (c := (4 : ℝ))).mul (hn.pow 3))
      (by positivity))).smul (contDiffAt_const (c := U))
  have hc2 := ((((contDiffAt_const (c := 3 * a)).div
      ((contDiffAt_const (c := (4 : ℝ))).mul (hn.pow 3)) (by positivity)).mul
    ((contDiffAt_const (c := (1 : ℝ))).sub
      ((contDiffAt_const (c := a ^ 2)).div (hn.pow 2) (pow_ne_zero 2 hxn)))).mul
    (contDiffAt_id.inner ℝ (contDiffAt_const (c := U)))).smul contDiffAt_id
  exact (hc1.sub hc2).contDiffWithinAt

/-- Stokes' translating-sphere pressure field is $C^\infty$ on $\mathbb{R}^3 \setminus \{0\}$. -/
theorem contDiffOn_stokesSpherePress (a ν : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    ContDiffOn ℝ ∞ (stokesSpherePress a ν U) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro x hx
  have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp hx
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  rw [funext (stokesSpherePress_def a ν U)]
  exact ((((contDiffAt_const (c := 3 * ν * a)).div
    ((contDiffAt_const (c := (2 : ℝ))).mul ((contDiffAt_norm ℝ hx0).pow 3))
    (by positivity)).neg).mul (contDiffAt_id.inner ℝ (contDiffAt_const (c := U)))).contDiffWithinAt

/-- **Stokeslet-plus-irrotational-dipole superposition.** For $\nu > 0$ and $x \ne 0$, Stokes'
sphere velocity decomposes as $u^{\mathrm{sph}}_{a, U}(x) =
U - \mathcal{U}^{\mathrm{St}}_{3, \nu}(6 \pi \nu a U)(x) -
\frac{a^3}{4} \nabla(\langle \cdot, U \rangle / \|\cdot\|^3)(x)$. -/
theorem stokesSphereVel_eq_superposition (a : ℝ) {ν : ℝ} (hν : 0 < ν)
    (U : EuclideanSpace ℝ (Fin 3)) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    stokesSphereVel a U x =
      U - stokesletVel 3 ν ((6 * Real.pi * ν * a) • U) x -
        (a ^ 3 / 4) • ∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪y, U⟫_ℝ / ‖y‖ ^ 3) x := by
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hν0 : ν ≠ 0 := hν.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hfun : (fun y : Vec3 ↦ ⟪y, U⟫_ℝ / ‖y‖ ^ 3) = fun y ↦ 1 * (‖y‖ ^ (-3 : ℝ) * ⟪y, U⟫_ℝ) :=
    funext fun y ↦ by rw [one_mul, Real.rpow_neg (norm_nonneg y), Real.rpow_ofNat, div_eq_inv_mul]
  have hgrad := (hasGradientAt_dipole (-3 : ℝ) 1 U hx).gradient
  rw [← hfun, one_smul, show (-3 : ℝ) - 2 = -5 by norm_num] at hgrad
  rw [stokesSphereVel_of_ne_zero a U hx, stokesletVel_smul_force, stokesletVel_three, hgrad,
    Real.rpow_neg (norm_nonneg x), Real.rpow_ofNat, Real.rpow_neg (norm_nonneg x),
    Real.rpow_ofNat]
  ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring

/-- Stokes' translating-sphere pressure equals minus the three-dimensional Stokeslet dipole
pressure of the drag force $6 \pi \nu a U$. -/
theorem stokesSpherePress_eq_neg_stokesletPress (a ν : ℝ) (U x : EuclideanSpace ℝ (Fin 3)) :
    stokesSpherePress a ν U x = -stokesletPress 3 ((6 * Real.pi * ν * a) • U) x := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [stokesSpherePress_def, stokesletPress_smul_force, stokesletPress_three,
    Real.rpow_neg (norm_nonneg x), Real.rpow_ofNat]
  field_simp; ring

/-- **Homogeneous Stokes PDE satisfaction for Stokes' translating sphere.** For $\nu > 0$,
$(u^{\mathrm{sph}}_{a, U}, p^{\mathrm{sph}}_{a, \nu, U})$ solves the homogeneous classical Stokes
system on $\mathbb{R}^3 \setminus \{0\}$. -/
theorem isHomogeneousStokesOn_stokesSphere (a : ℝ) {ν : ℝ} (hν : 0 < ν)
    (U : EuclideanSpace ℝ (Fin 3)) :
    IsHomogeneousStokesOn ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ν
      (stokesSphereVel a U) (stokesSpherePress a ν U) := by
  let Ω : Set Vec3 := {0}ᶜ
  have hΩ : IsOpen Ω := isOpen_compl_singleton
  have hc := isHomogeneousStokesOn_iff.mp (isHomogeneousStokesOn_const Ω ν U 0)
  have hst := isHomogeneousStokesOn_iff.mp
    (isHomogeneousStokesOn_stokeslet (by decide : 3 ≤ 3) hν ((6 * Real.pi * ν * a) • U))
  have hhar : HarmonicOnNhd (fun y : Vec3 ↦ ⟪y, U⟫_ℝ / ‖y‖ ^ 3) Ω := fun x hx ↦ by
    have hfun : (fun y : Vec3 ↦ ⟪y, U⟫_ℝ / ‖y‖ ^ 3) =
        fun y ↦ ⟪U, y⟫_ℝ * ‖y‖ ^ (-(Module.finrank ℝ Vec3 : ℝ)) := funext fun y ↦ by
      rw [finrank_euclideanSpace_fin, Nat.cast_ofNat, Real.rpow_neg (norm_nonneg y),
        Real.rpow_ofNat, real_inner_comm, div_eq_mul_inv]
    rw [hfun]
    exact TauCeti.harmonicAt_inner_mul_norm_rpow_neg_finrank U (mem_compl_singleton_iff.mp hx)
  have hdip := (isHomogeneousStokesOn_iff.mp
    (isHomogeneousStokesOn_gradient_of_harmonicOnNhd ν hhar)).smul hΩ (a ^ 3 / 4)
  have hsup := (hc.sub hΩ hst).sub hΩ hdip
  simp only [smul_zero, sub_zero] at hsup
  have hp_eq : (fun _ : Vec3 ↦ (0 : ℝ)) - stokesletPress 3 ((6 * Real.pi * ν * a) • U) =
      stokesSpherePress a ν U := funext fun x ↦ by simp [stokesSpherePress_eq_neg_stokesletPress]
  rw [hp_eq] at hsup
  rw [isHomogeneousStokesOn_iff, isClassicalStokesSolutionOn_iff]
  refine ⟨(contDiffOn_stokesSphereVel a U).of_le (by simp), hsup.differentiableOn_press,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hev : stokesSphereVel a U =ᶠ[𝓝 x] _ := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ω, hΩ.mem_nhds hx, fun y hy ↦
        stokesSphereVel_eq_superposition a hν U (mem_compl_singleton_iff.mp hy)⟩
    rw [pointwiseDiv_def, hev.fderiv_eq, ← pointwiseDiv_def]
    exact hsup.pointwiseDiv_eq_zero hx
  · have hev : stokesSphereVel a U =ᶠ[𝓝 x] _ := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ω, hΩ.mem_nhds hx, fun y hy ↦
        stokesSphereVel_eq_superposition a hν U (mem_compl_singleton_iff.mp hy)⟩
    rw [stokesResidual_def, (laplacian_congr_nhds hev).eq_of_nhds, ← stokesResidual_def]
    exact hsup.stokesResidual_eq hx

/-- Away from the origin, Stokes' translating-sphere velocity field is divergence-free. -/
theorem pointwiseDiv_stokesSphereVel (a : ℝ) (U : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    pointwiseDiv (stokesSphereVel a U) x = 0 :=
  (isHomogeneousStokesOn_iff.mp
    (isHomogeneousStokesOn_stokesSphere a zero_lt_one U)).pointwiseDiv_eq_zero
      (mem_compl_singleton_iff.mpr hx)

/-- For $\nu > 0$ and $x \ne 0$, the pointwise Stokes momentum residual of Stokes' translating
sphere vanishes. -/
theorem stokesResidual_stokesSphere (a : ℝ) {ν : ℝ} (hν : 0 < ν)
    (U : EuclideanSpace ℝ (Fin 3)) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    stokesResidual ν (stokesSphereVel a U) (stokesSpherePress a ν U) x = 0 :=
  (isHomogeneousStokesOn_iff.mp
    (isHomogeneousStokesOn_stokesSphere a hν U)).stokesResidual_eq (mem_compl_singleton_iff.mpr hx)

/-- **No-slip boundary condition.** On the sphere $\|x\| = a$ ($a > 0$), Stokes' translating-sphere
velocity vanishes identically. -/
theorem stokesSphereVel_eq_zero_of_norm_eq {a : ℝ} (ha : 0 < a)
    (U : EuclideanSpace ℝ (Fin 3)) {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = a) :
    stokesSphereVel a U x = 0 := by
  have ha0 : a ≠ 0 := ha.ne'
  rw [stokesSphereVel_of_ne_zero a U (norm_pos_iff.mp (hx ▸ ha)), hx,
    show 1 - 3 * a / (4 * a) - a ^ 3 / (4 * a ^ 3) = 0 by field_simp; ring,
    show 1 - a ^ 2 / a ^ 2 = 0 by field_simp; ring]
  simp

/-- **Far-field velocity convergence.** As $\|x\| \to \infty$,
$u^{\mathrm{sph}}_{a, U}(x) \to U$. -/
theorem tendsto_stokesSphereVel_cocompact (a : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (stokesSphereVel a U) (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 U) := by
  have hst := tendsto_stokesletVel_cocompact (by decide : 3 ≤ 3) zero_lt_one
    ((6 * Real.pi * 1 * a) • U)
  have hdip : Tendsto (fun x : Vec3 ↦ (a ^ 3 / 4) • ∇ (fun y : Vec3 ↦ ⟪y, U⟫_ℝ / ‖y‖ ^ 3) x)
      (cocompact Vec3) (𝓝 0) := by
    have hfun : (fun y : Vec3 ↦ ⟪y, U⟫_ℝ / ‖y‖ ^ 3) = fun y ↦ 1 * (‖y‖ ^ (-3 : ℝ) * ⟪y, U⟫_ℝ) :=
      funext fun y ↦ by rw [one_mul, Real.rpow_neg (norm_nonneg y), Real.rpow_ofNat, div_eq_inv_mul]
    have hbd := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp
      (tendsto_norm_cocompact_atTop (E := Vec3))).const_mul (|a ^ 3 / 4| * (4 * ‖U‖))
    rw [mul_zero] at hbd
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx
    rw [hfun, (hasGradientAt_dipole (-3 : ℝ) 1 U (norm_pos_iff.mp hx)).gradient, one_smul,
      show (-3 : ℝ) - 2 = -5 by norm_num, norm_smul, Real.norm_eq_abs]
    have hsplit : ‖x‖ ^ (-5 : ℝ) * ‖x‖ * ‖x‖ = ‖x‖ ^ (-3 : ℝ) := by
      rw [← Real.rpow_add_one hx.ne', ← Real.rpow_add_one hx.ne']; congr 1; norm_num
    have h1 : ‖‖x‖ ^ (-3 : ℝ) • U‖ = ‖x‖ ^ (-3 : ℝ) * ‖U‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
    have h2 : ‖((-3 : ℝ) * ‖x‖ ^ (-5 : ℝ) * ⟪x, U⟫_ℝ) • x‖ ≤ 3 * ‖x‖ ^ (-3 : ℝ) * ‖U‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < 3),
        abs_of_pos (Real.rpow_pos_of_pos hx (-5 : ℝ))]
      calc 3 * ‖x‖ ^ (-5 : ℝ) * |⟪x, U⟫_ℝ| * ‖x‖
          ≤ 3 * ‖x‖ ^ (-5 : ℝ) * (‖x‖ * ‖U‖) * ‖x‖ := by gcongr; exact abs_real_inner_le_norm x U
        _ = 3 * ‖x‖ ^ (-3 : ℝ) * ‖U‖ := by rw [← hsplit]; ring
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1.le h2))
      (abs_nonneg _)).trans_eq (by dsimp only [Function.comp_apply]; ring)
  have hcomb := (tendsto_const_nhds (x := U).sub hst).sub hdip
  simp only [sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx
  exact (stokesSphereVel_eq_superposition a zero_lt_one U (norm_pos_iff.mp hx)).symm

/-- **Far-field pressure decay.** As $\|x\| \to \infty$, $p^{\mathrm{sph}}_{a, \nu, U}(x) \to 0$. -/
theorem tendsto_stokesSpherePress_cocompact (a ν : ℝ) (U : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (stokesSpherePress a ν U) (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
  rw [funext (stokesSpherePress_eq_neg_stokesletPress a ν U), ← neg_zero]
  exact (tendsto_stokesletPress_cocompact (by decide : 2 ≤ 3) ((6 * Real.pi * ν * a) • U)).neg

private lemma fderiv_stokesSphereVel_of_norm_eq {a : ℝ} (ha : 0 < a)
    (U : Vec3) {x : Vec3} (hx : ‖x‖ = a) (v : Vec3) :
    fderiv ℝ (stokesSphereVel a U) x v =
      ((3 / (2 * a ^ 2)) * ⟪x, v⟫_ℝ) • U - ((3 / (2 * a ^ 4)) * ⟪x, v⟫_ℝ * ⟪x, U⟫_ℝ) • x := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hx ▸ ha)
  have ha0 : a ≠ 0 := ha.ne'
  let f : Vec3 → ℝ := fun y ↦ 1 - (3 * a / 4) * ‖y‖ ^ (-1 : ℝ) - (a ^ 3 / 4) * ‖y‖ ^ (-3 : ℝ)
  let h : Vec3 → ℝ := fun y ↦ (3 * a / 4) * ‖y‖ ^ (-3 : ℝ) - (3 * a ^ 3 / 4) * ‖y‖ ^ (-5 : ℝ)
  have hev : stokesSphereVel a U =ᶠ[𝓝 x] fun y ↦ f y • U - (h y * ⟪y, U⟫_ℝ) • y := by
    filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
    have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    rw [stokesSphereVel_of_ne_zero a U hy]; dsimp only [f, h]
    rw [Real.rpow_neg_one, Real.rpow_neg (norm_nonneg y), Real.rpow_ofNat,
      Real.rpow_neg (norm_nonneg y), Real.rpow_ofNat]
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp
  have hdf : HasFDerivAt f
      (((3 * a / 4) * ‖x‖ ^ (-3 : ℝ) + (3 * a ^ 3 / 4) * ‖x‖ ^ (-5 : ℝ)) • innerSL ℝ x) x := by
    refine (((hasFDerivAt_const (1 : ℝ) x).sub
      ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-1 : ℝ) hx0).const_mul (3 * a / 4))).sub
      ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-3 : ℝ) hx0).const_mul (a ^ 3 / 4))).congr_fderiv ?_
    ext w; simp only [sub_apply, zero_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      show (-1 : ℝ) - 2 = -3 by norm_num, show (-3 : ℝ) - 2 = -5 by norm_num]; ring
  have hdh : HasFDerivAt h
      ((-(9 * a / 4) * ‖x‖ ^ (-5 : ℝ) + (15 * a ^ 3 / 4) * ‖x‖ ^ (-7 : ℝ)) • innerSL ℝ x) x := by
    refine (((TauCeti.hasFDerivAt_norm_rpow_of_ne (-3 : ℝ) hx0).const_mul (3 * a / 4)).sub
      ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-5 : ℝ) hx0).const_mul
        (3 * a ^ 3 / 4))).congr_fderiv ?_
    ext w; simp only [sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      show (-3 : ℝ) - 2 = -5 by norm_num, show (-5 : ℝ) - 2 = -7 by norm_num]; ring
  have hd_in : HasFDerivAt (fun y : Vec3 ↦ ⟪y, U⟫_ℝ) (innerSL ℝ U) x :=
    ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_const U x)).congr_fderiv
      (by ext w; simp [real_inner_comm])
  rw [(((hdf.smul_const U).sub ((hdh.mul hd_in).smul (hasFDerivAt_id x))).congr_of_eventuallyEq
    hev).fderiv]
  have ha3 : a ^ (-3 : ℝ) = (a ^ 3)⁻¹ := by rw [Real.rpow_neg ha.le, Real.rpow_ofNat]
  have ha5 : a ^ (-5 : ℝ) = (a ^ 5)⁻¹ := by rw [Real.rpow_neg ha.le, Real.rpow_ofNat]
  have ha7 : a ^ (-7 : ℝ) = (a ^ 7)⁻¹ := by rw [Real.rpow_neg ha.le, Real.rpow_ofNat]
  have hhx : h x = 0 := by dsimp [h]; rw [hx, ha3, ha5]; field_simp; ring
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
    Pi.mul_apply, id_eq, smul_eq_mul, hhx, zero_mul, zero_smul, zero_add]
  rw [hx, ha3, ha5, ha7]
  ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring

/-- **Constant sphere boundary traction.** At every point $x$ on the sphere $\|x\| = a$ ($a > 0$)
with outward unit normal $n = a^{-1} x$, the Newtonian Cauchy traction of Stokes' sphere flow
equals the constant vector $\frac{3 \nu}{2 a} U$. -/
theorem cauchyStress_stokesSphere_normal {a : ℝ} (ha : 0 < a) (ν : ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = a) :
    cauchyStress ν (stokesSphereVel a U) (stokesSpherePress a ν U) x (a⁻¹ • x) =
      (3 * ν / (2 * a)) • U := by
  have ha0 : a ≠ 0 := ha.ne'
  have hxx : ⟪x, x⟫_ℝ = a ^ 2 := by rw [real_inner_self_eq_norm_sq, hx]
  have hadj : (fderiv ℝ (stokesSphereVel a U) x).adjoint (a⁻¹ • x) = 0 := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left,
      fderiv_stokesSphereVel_of_norm_eq ha U hx v, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hxx]
    field_simp; ring
  have hdir : fderiv ℝ (stokesSphereVel a U) x (a⁻¹ • x) =
      (3 / (2 * a)) • U - ((3 / (2 * a ^ 3)) * ⟪x, U⟫_ℝ) • x := by
    rw [fderiv_stokesSphereVel_of_norm_eq ha U hx (a⁻¹ • x), real_inner_smul_right, hxx]
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp
  have hpress : -(stokesSpherePress a ν U x • (a⁻¹ • x)) =
      ((3 * ν / (2 * a ^ 3)) * ⟪x, U⟫_ℝ) • x := by
    rw [stokesSpherePress_def, hx, smul_smul, ← neg_smul]
    exact congrArg (· • x) (by field_simp)
  rw [cauchyStress_apply, hadj, add_zero, hdir, hpress]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma sphere_three_real_univ :
    (volume : Measure Vec3).toSphere.real Set.univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, ← unitSphereArea_def,
    unitSphereArea_three]

/-- **Stokes' $6 \pi \nu a U$ drag law.** Integrating the Newtonian Cauchy traction of Stokes'
sphere solution over the sphere of radius $a > 0$ yields total hydrodynamic drag $6 \pi \nu a U$. -/
theorem integral_sphere_cauchyStress_stokesSphere {a : ℝ} (ha : 0 < a) (ν : ℝ)
    (U : EuclideanSpace ℝ (Fin 3)) :
    a ^ 2 • (∫ (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      cauchyStress ν (stokesSphereVel a U) (stokesSpherePress a ν U)
        (a • (z : EuclideanSpace ℝ (Fin 3))) (z : EuclideanSpace ℝ (Fin 3))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
      (6 * Real.pi * ν * a) • U := by
  have ha0 : a ≠ 0 := ha.ne'
  have hpt : ∀ z : Metric.sphere (0 : Vec3) 1,
      cauchyStress ν (stokesSphereVel a U) (stokesSpherePress a ν U) (a • (z : Vec3)) (z : Vec3) =
        (3 * ν / (2 * a)) • U := fun z ↦ by
    have hnorm : ‖a • (z : Vec3)‖ = a := by
      rw [norm_smul, norm_eq_of_mem_sphere z, mul_one, Real.norm_of_nonneg ha.le]
    simpa only [inv_smul_smul₀ ha0 (z : Vec3)] using cauchyStress_stokesSphere_normal ha ν U hnorm
  simp_rw [hpt]
  rw [integral_const, sphere_three_real_univ, smul_smul, smul_smul]
  exact congrArg (· • U) (by field_simp; ring)

end StokesSphereProperties

end TauCeti.PDE

end
