/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.OseenKernel.Oseenlet
public import PaperLib.Analysis.StokesOseenExterior.PlanarOseen.Oseenlet
public import PaperLib.Analysis.StokesOseenExterior.Stokeslet.Fundamental
public import PaperLib.Analysis.StokesOseenExterior.Stokeslet.Operators

import PaperLib.Analysis.StokesOseenExterior.PlanarOseen.Asymptotics
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Oseenlet–Stokeslet Bridges and Lamb's Two-Dimensional Oseen Cylinder

This module completes the Oseen kernel theory by bridging the three- and two-dimensional Oseenlets
with the homogeneous classical Oseen solution predicate and Stokeslet velocity tensors, then
develops Lamb's 1911 Oseen–dipole superposition for uniform viscous flow past a circular cylinder
of radius $a > 0$ in $\mathbb{R}^2$ together with its sub-critical Reynolds regime, far-field
asymptotics, uniform small-Reynolds-number no-slip boundary cancellation, and positive logarithmic
drag asymptotic.

## Main declarations

* `PDE.isHomogeneousOseenOn_oseenletVel3`, `PDE.tendsto_oseenletVel3_zero_drift_stokesletVel`:
  classical homogeneous Oseen PDE satisfaction for
  $(\mathcal{U}^{\mathrm{Os}}_{3, \nu, U}(F), \mathcal{P}^{\mathrm{St}}_3(F))$ on
  $\mathbb{R}^3 \setminus \{0\}$ and zero-drift convergence to
  $\mathcal{U}^{\mathrm{St}}_{3, \nu}(F)$.
* `PDE.oseenletVel2_zero_force`, `PDE.oseenletVel2_add_force`, `PDE.oseenletVel2_smul_force`,
  `PDE.stokesletPress_two`, `PDE.isHomogeneousOseenOn_oseenletVel2`,
  `PDE.tendsto_oseenletVel2_lamb_matching_planarStokesletVel`,
  `PDE.tendsto_sSup_sphere_oseenletVel2_lamb_matching_planarStokesletVel`: linearity in the point
  force, explicit planar Stokeslet dipole pressure, classical homogeneous Oseen PDE satisfaction for
  $(\mathcal{U}^{\mathrm{Os}}_{2, \nu, U}(F), \mathcal{P}^{\mathrm{St}}_2(F))$ on
  $\mathbb{R}^2 \setminus \{0\}$, and Lamb's pointwise and uniform spherical inner matching limits
  against $\mathcal{U}^{\mathrm{St}}_{2, \nu}(F)$.
* `PDE.lambOseenDenom`, `PDE.lambOseenDrag`, `PDE.lambCylinderVel`, `PDE.lambCylinderPress`: Lamb's
  logarithmic denominator $\frac{1}{2} - \gamma - \log(\|U\| a / (4 \nu))$, drag vector
  $F^{\mathrm{Lamb}}_{a, \nu, U}$, and Oseen–dipole cylinder velocity and pressure fields on
  $\mathbb{R}^2$ (together with their `_def`, `_eq_kappa`, `_zero_*`, and `_of_ne_zero` APIs).
* `PDE.lambOseenDenom_pos_iff`, `PDE.lambOseenDenom_smul_unit_pos_iff`: sharp sub-critical
  Reynolds characterization $\frac{1}{2} - \gamma - \log(\kappa a / 2) > 0 \iff
  \|U\| < \frac{4 \nu}{a} e^{\frac{1}{2} - \gamma}$.
* `PDE.contDiffOn_lambCylinderVel`, `PDE.contDiffOn_lambCylinderPress`,
  `PDE.pointwiseDiv_lambCylinderVel`, `PDE.oseenResidual_lambCylinder`,
  `PDE.isHomogeneousOseenOn_lambCylinder`, `PDE.isHomogeneousOseenOn_lambCylinder_smul_unit`:
  $C^\infty$ regularity and classical homogeneous Oseen PDE satisfaction on
  $\mathbb{R}^2 \setminus \{0\}$.
* `PDE.tendsto_lambCylinderVel_cocompact`, `PDE.tendsto_lambCylinderPress_cocompact`: far-field
  convergence $u^{\mathrm{cyl}}_{a, \nu, U}(x) \to U$ and $p^{\mathrm{cyl}}_{a, \nu, U}(x) \to 0$
  as $\|x\| \to +\infty$.
* `PDE.tendsto_sSup_sphere_lambCylinderVel_div_nhdsGT_zero`,
  `PDE.tendsto_div_sSup_sphere_lambCylinderVel_nhdsGT_zero`: uniform small-Reynolds-number no-slip
  boundary cancellation $\sup_{\|x\| = a} \|u^{\mathrm{cyl}}_{a, \nu, U \hat{e}}(x)\| / U \to 0$ as
  $U \to 0^+$.
* `PDE.lambOseenDrag_inner_pos`, `PDE.tendsto_lambOseenDrag_asymptotic`: strict positivity of the
  drag projection in the sub-critical regime and exact logarithmic drag law
  $\frac{\log(4 \nu / (U a))}{4 \pi \nu U} \langle F^{\mathrm{Lamb}}_{a, \nu, U \hat{e}}, \hat{e}
  \rangle \to 1$ as $U \to 0^+$.
-/

public section

noncomputable section

namespace PDE

open Filter InnerProductSpace Laplacian Metric Set TauCeti.PDE Topology
open scoped ContDiff Gradient Pointwise RealInnerProductSpace

/-! ### Three- and two-dimensional Oseenlet–Stokeslet bridges -/

section OseenletBridges

/-- **Homogeneous classical Oseen PDE satisfaction for the 3D Oseenlet.** For $\nu > 0$,
$U \in \mathbb{R}^3 \setminus \{0\}$, and any point force $F \in \mathbb{R}^3$, the pair
$(\mathcal{U}^{\mathrm{Os}}_{3, \nu, U}(F), \mathcal{P}^{\mathrm{St}}_3(F))$ solves the
homogeneous classical Oseen system on $\mathbb{R}^3 \setminus \{0\}$. -/
theorem isHomogeneousOseenOn_oseenletVel3 {ν : ℝ} (hν : 0 < ν)
    {U : EuclideanSpace ℝ (Fin 3)} (hU : U ≠ 0) (F : EuclideanSpace ℝ (Fin 3)) :
    IsHomogeneousOseenOn ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ν U
      (oseenletVel3 ν U F) (stokesletPress 3 F) := by
  rw [isHomogeneousOseenOn_iff, isClassicalOseenSolutionOn_iff]
  refine ⟨(contDiffOn_oseenletVel3 ν U F).of_le (by simp),
    (contDiffOn_stokesletPress 3 F).differentiableOn (by simp),
    fun x hx ↦ pointwiseDiv_oseenletVel3 hν hU F (mem_compl_singleton_iff.mp hx),
    fun x hx ↦ ?_⟩
  have hpress : stokesletPress 3 F =
      fun y : EuclideanSpace ℝ (Fin 3) ↦ (4 * Real.pi)⁻¹ * (‖y‖ ^ (-3 : ℝ) * ⟪y, F⟫_ℝ) :=
    funext (stokesletPress_three F)
  rw [oseenResidual_def, hpress, Pi.zero_apply]
  exact oseenletVel3_momentum hν hU F (mem_compl_singleton_iff.mp hx)

/-- **Zero-drift convergence of the 3D Oseenlet to the 3D Stokeslet.** At every
$x \in \mathbb{R}^3 \setminus \{0\}$ with $\nu > 0$, $\mathcal{U}^{\mathrm{Os}}_{3, \nu, U}(F)(x)$
converges as $U \to 0$ ($U \ne 0$) to $\mathcal{U}^{\mathrm{St}}_{3, \nu}(F)(x)$. -/
theorem tendsto_oseenletVel3_zero_drift_stokesletVel {ν : ℝ} (hν : 0 < ν)
    (F : EuclideanSpace ℝ (Fin 3)) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    Tendsto (fun U : EuclideanSpace ℝ (Fin 3) ↦ oseenletVel3 ν U F x) (𝓝[≠] 0)
      (𝓝 (stokesletVel 3 ν F x)) := by
  rw [stokesletVel_three]
  exact tendsto_oseenletVel3_zero_drift hν F hx

/-- At zero point force $F = 0$, the two-dimensional Oseenlet velocity field vanishes
identically. -/
@[simp, grind =]
theorem oseenletVel2_zero_force (ν : ℝ) (U x : EuclideanSpace ℝ (Fin 2)) :
    oseenletVel2 ν U 0 x = 0 := by
  rw [oseenletVel2_def]
  split_ifs <;> simp

/-- Additivity of the two-dimensional Oseenlet velocity field in the point force $F$. -/
theorem oseenletVel2_add_force (ν : ℝ) (U F₁ F₂ x : EuclideanSpace ℝ (Fin 2)) :
    oseenletVel2 ν U (F₁ + F₂) x = oseenletVel2 ν U F₁ x + oseenletVel2 ν U F₂ x := by
  rw [oseenletVel2_def, oseenletVel2_def, oseenletVel2_def]
  split_ifs with hx
  · simp
  · simp only [inner_add_right, add_smul, mul_add, smul_add, sub_eq_add_neg, neg_add]
    abel

/-- Scalar homogeneity of the two-dimensional Oseenlet velocity field in the point force $F$:
$\mathcal{U}^{\mathrm{Os}}_{2, \nu, U}(c F)(x) = c \, \mathcal{U}^{\mathrm{Os}}_{2, \nu,
U}(F)(x)$. -/
theorem oseenletVel2_smul_force (ν c : ℝ) (U F x : EuclideanSpace ℝ (Fin 2)) :
    oseenletVel2 ν U (c • F) x = c • oseenletVel2 ν U F x := by
  rw [oseenletVel2_def, oseenletVel2_def]
  split_ifs with hx
  · simp
  · ext i
    simp only [real_inner_smul_right, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- Explicit two-dimensional Stokeslet dipole pressure formula
$\mathcal{P}^{\mathrm{St}}_2(F)(x) = \frac{\langle x, F \rangle}{2 \pi \|x\|^2}$. -/
theorem stokesletPress_two (F x : EuclideanSpace ℝ (Fin 2)) :
    stokesletPress 2 F x = (2 * Real.pi)⁻¹ * (‖x‖ ^ (-2 : ℝ) * ⟪x, F⟫_ℝ) := by
  rw [stokesletPress_def, unitSphereArea_two]
  norm_num

/-- **Homogeneous classical Oseen PDE satisfaction for the 2D Oseenlet.** For $\nu > 0$,
$U \in \mathbb{R}^2 \setminus \{0\}$, and any point force $F \in \mathbb{R}^2$, the pair
$(\mathcal{U}^{\mathrm{Os}}_{2, \nu, U}(F), \mathcal{P}^{\mathrm{St}}_2(F))$ solves the
homogeneous classical Oseen system on $\mathbb{R}^2 \setminus \{0\}$. -/
theorem isHomogeneousOseenOn_oseenletVel2 {ν : ℝ} (hν : 0 < ν)
    {U : EuclideanSpace ℝ (Fin 2)} (hU : U ≠ 0) (F : EuclideanSpace ℝ (Fin 2)) :
    IsHomogeneousOseenOn ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) ν U
      (oseenletVel2 ν U F) (stokesletPress 2 F) := by
  rw [isHomogeneousOseenOn_iff, isClassicalOseenSolutionOn_iff]
  refine ⟨(contDiffOn_oseenletVel2 hν hU F).of_le (by simp),
    (contDiffOn_stokesletPress 2 F).differentiableOn (by simp),
    fun x hx ↦ pointwiseDiv_oseenletVel2 hν hU F (mem_compl_singleton_iff.mp hx),
    fun x hx ↦ ?_⟩
  have hpress : stokesletPress 2 F =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 * Real.pi)⁻¹ * (‖y‖ ^ (-2 : ℝ) * ⟪y, F⟫_ℝ) :=
    funext (stokesletPress_two F)
  rw [oseenResidual_def, hpress, Pi.zero_apply]
  exact oseenletVel2_momentum hν hU F (mem_compl_singleton_iff.mp hx)

/-- **Lamb's small-Reynolds-number inner matching limit against `planarStokesletVel`.** For
$\nu > 0$, $\|\hat{e}\| = 1$, $F \in \mathbb{R}^2$, and $x \in \mathbb{R}^2 \setminus \{0\}$,
subtracting $\frac{1}{4 \pi \nu}((\log\frac{4 \nu}{U} - \gamma - 1) F + \langle \hat{e}, F \rangle
\hat{e})$ from $\mathcal{U}^{\mathrm{Os}}_{2, \nu, U \hat{e}}(F)(x)$ converges as $U \to 0^+$ to
$\mathcal{U}^{\mathrm{St}}_{2, \nu}(F)(x)$. -/
theorem tendsto_oseenletVel2_lamb_matching_planarStokesletVel {ν : ℝ} (hν : 0 < ν)
    {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) (F : EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    Tendsto (fun U : ℝ ↦
        oseenletVel2 ν (U • e) F x -
          (4 * Real.pi * ν)⁻¹ •
            ((Real.log (4 * ν / U) - Real.eulerMascheroniConstant - 1) • F + ⟪e, F⟫_ℝ • e))
      (𝓝[>] 0) (𝓝 (planarStokesletVel ν F x)) := by
  rw [planarStokesletVel_def]
  exact tendsto_oseenletVel2_lamb_matching hν he F hx

/-- **Uniform spherical Lamb matching limit against `planarStokesletVel`.** For $\nu > 0$,
$a > 0$, $\|\hat{e}\| = 1$, and $F \in \mathbb{R}^2$, the supremum over $\|x\| = a$ of the norm
of the difference between $\mathcal{U}^{\mathrm{Os}}_{2, \nu, U \hat{e}}(F)(x) -
\frac{1}{4 \pi \nu}((\log\frac{4 \nu}{U} - \gamma - 1) F + \langle \hat{e}, F \rangle \hat{e})$
and $\mathcal{U}^{\mathrm{St}}_{2, \nu}(F)(x)$ tends to $0$ as $U \to 0^+$. -/
theorem tendsto_sSup_sphere_oseenletVel2_lamb_matching_planarStokesletVel {ν a : ℝ}
    (hν : 0 < ν) (ha : 0 < a) {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1)
    (F : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun U : ℝ ↦
        sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦
          ‖oseenletVel2 ν (U • e) F x -
            (4 * Real.pi * ν)⁻¹ •
              ((Real.log (4 * ν / U) - Real.eulerMascheroniConstant - 1) • F + ⟪e, F⟫_ℝ • e) -
            planarStokesletVel ν F x‖) ''
          Metric.sphere 0 a))
      (𝓝[>] 0) (𝓝 0) := by
  simpa only [planarStokesletVel_def] using
    tendsto_sSup_sphere_oseenletVel2_lamb_matching hν ha he F

end OseenletBridges

/-! ### Lamb's Oseen drag vector and cylinder velocity and pressure fields -/

section LambDefinitions

/-- Lamb's logarithmic denominator
$\frac{1}{2} - \gamma - \log\left(\frac{\|U\| a}{4 \nu}\right)$ for a circular cylinder of radius
$a$ in a uniform planar stream $U \in \mathbb{R}^2$ at kinematic viscosity $\nu$. -/
def lambOseenDenom (a ν : ℝ) (U : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / 2 - Real.eulerMascheroniConstant - Real.log (‖U‖ * a / (4 * ν))

/-- Definitional unfolding of Lamb's logarithmic denominator `lambOseenDenom`. -/
theorem lambOseenDenom_def (a ν : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    lambOseenDenom a ν U =
      1 / 2 - Real.eulerMascheroniConstant - Real.log (‖U‖ * a / (4 * ν)) := by rfl

/-- Lamb's logarithmic denominator written in terms of the Oseen wave number
$\kappa = \frac{\|U\|}{2 \nu}$:
$\frac{1}{2} - \gamma - \log\left(\frac{\kappa a}{2}\right)$. -/
theorem lambOseenDenom_eq_kappa (a ν : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    lambOseenDenom a ν U =
      1 / 2 - Real.eulerMascheroniConstant - Real.log ((‖U‖ / (2 * ν)) * a / 2) := by
  rw [lambOseenDenom_def]
  exact congrArg (fun t ↦ 1 / 2 - Real.eulerMascheroniConstant - Real.log t) (by ring)

/-- Lamb's Oseen drag vector per unit span
$F^{\mathrm{Lamb}}_{a, \nu, U} = \frac{4 \pi \nu}{\frac{1}{2} - \gamma - \log(\|U\| a / (4 \nu))}
U$ on $\mathbb{R}^2$. -/
def lambOseenDrag (a ν : ℝ) (U : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (4 * Real.pi * ν / lambOseenDenom a ν U) • U

/-- Definitional unfolding of Lamb's Oseen drag vector `lambOseenDrag`. -/
theorem lambOseenDrag_def (a ν : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    lambOseenDrag a ν U = (4 * Real.pi * ν / lambOseenDenom a ν U) • U := by rfl

/-- At zero stream velocity $U = 0$, Lamb's Oseen drag vector vanishes. -/
@[simp, grind =]
theorem lambOseenDrag_zero_vel (a ν : ℝ) :
    lambOseenDrag a ν (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  simp [lambOseenDrag_def]

/-- Lamb's two-dimensional Oseen cylinder velocity field $u^{\mathrm{cyl}}_{a, \nu, U}(x)$ on
$\mathbb{R}^2$ (taking value $0$ at the origin), superposing the uniform stream $U$, the negated
two-dimensional Oseenlet for $F^{\mathrm{Lamb}}_{a, \nu, U}$, and the irrotational potential
dipole. -/
def lambCylinderVel (a ν : ℝ) (U x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if x = 0 then 0 else
    U - oseenletVel2 ν U (lambOseenDrag a ν U) x -
      (a ^ 2 / (8 * Real.pi * ν)) •
        ((‖x‖ ^ 2)⁻¹ • lambOseenDrag a ν U -
          (2 * ⟪x, lambOseenDrag a ν U⟫_ℝ / ‖x‖ ^ 4) • x)

/-- Definitional unfolding of Lamb's cylinder velocity field `lambCylinderVel`. -/
theorem lambCylinderVel_def (a ν : ℝ) (U x : EuclideanSpace ℝ (Fin 2)) :
    lambCylinderVel a ν U x =
      if x = 0 then 0 else
        U - oseenletVel2 ν U (lambOseenDrag a ν U) x -
          (a ^ 2 / (8 * Real.pi * ν)) •
            ((‖x‖ ^ 2)⁻¹ • lambOseenDrag a ν U -
              (2 * ⟪x, lambOseenDrag a ν U⟫_ℝ / ‖x‖ ^ 4) • x) := by rfl

/-- Lamb's cylinder velocity field evaluates to `0` at the origin. -/
@[simp, grind =]
theorem lambCylinderVel_zero_right (a ν : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    lambCylinderVel a ν U 0 = 0 := by
  simp [lambCylinderVel_def]

/-- Away from the origin, `lambCylinderVel` equals the Oseen–dipole superposition formula. -/
theorem lambCylinderVel_of_ne_zero (a ν : ℝ) (U : EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    lambCylinderVel a ν U x =
      U - oseenletVel2 ν U (lambOseenDrag a ν U) x -
        (a ^ 2 / (8 * Real.pi * ν)) •
          ((‖x‖ ^ 2)⁻¹ • lambOseenDrag a ν U -
            (2 * ⟪x, lambOseenDrag a ν U⟫_ℝ / ‖x‖ ^ 4) • x) := by
  simp [lambCylinderVel_def, hx]

/-- Lamb's two-dimensional Oseen cylinder pressure field $p^{\mathrm{cyl}}_{a, \nu, U}(x)$ on
$\mathbb{R}^2$ (taking value $0$ at the origin), combining the negated planar Stokeslet pressure
and the convective Bernoulli dipole pressure. -/
def lambCylinderPress (a ν : ℝ) (U x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -stokesletPress 2 (lambOseenDrag a ν U) x +
    (a ^ 2 / (8 * Real.pi * ν)) *
      ⟪U, (‖x‖ ^ 2)⁻¹ • lambOseenDrag a ν U -
        (2 * ⟪x, lambOseenDrag a ν U⟫_ℝ / ‖x‖ ^ 4) • x⟫_ℝ

/-- Definitional unfolding of Lamb's cylinder pressure field `lambCylinderPress`. -/
theorem lambCylinderPress_def (a ν : ℝ) (U x : EuclideanSpace ℝ (Fin 2)) :
    lambCylinderPress a ν U x =
      -stokesletPress 2 (lambOseenDrag a ν U) x +
        (a ^ 2 / (8 * Real.pi * ν)) *
          ⟪U, (‖x‖ ^ 2)⁻¹ • lambOseenDrag a ν U -
            (2 * ⟪x, lambOseenDrag a ν U⟫_ℝ / ‖x‖ ^ 4) • x⟫_ℝ := by rfl

/-- Lamb's cylinder pressure field evaluates to `0` at the origin. -/
@[simp, grind =]
theorem lambCylinderPress_zero_right (a ν : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    lambCylinderPress a ν U 0 = 0 := by
  simp [lambCylinderPress_def]

end LambDefinitions

/-! ### Sub-critical Reynolds regime, potential dipole Oseen PDE, and cylinder theorems -/

section LambCylinderTheory

/-- **Sub-critical Reynolds regime characterization.** For $a > 0$, $\nu > 0$, and
$U \in \mathbb{R}^2 \setminus \{0\}$, Lamb's logarithmic denominator is strictly positive if and
only if $\|U\| < \frac{4 \nu}{a} e^{\frac{1}{2} - \gamma}$. -/
theorem lambOseenDenom_pos_iff {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν)
    {U : EuclideanSpace ℝ (Fin 2)} (hU : U ≠ 0) :
    0 < lambOseenDenom a ν U ↔
      ‖U‖ < (4 * ν / a) * Real.exp (1 / 2 - Real.eulerMascheroniConstant) := by
  have hUnorm : 0 < ‖U‖ := norm_pos_iff.mpr hU
  have harg : 0 < ‖U‖ * a / (4 * ν) := by positivity
  have h4ν : (0 : ℝ) < 4 * ν := by positivity
  rw [lambOseenDenom_def, sub_pos, Real.log_lt_iff_lt_exp harg, div_lt_iff₀ h4ν]
  constructor <;> intro h
  · rw [← lt_div_iff₀ ha] at h
    refine h.trans_eq ?_
    field_simp [ha.ne']
  · rw [← lt_div_iff₀ ha]
    refine lt_of_lt_of_eq h ?_
    field_simp [ha.ne']

/-- **Directional sub-critical Reynolds regime characterization.** For $a > 0$, $\nu > 0$,
$\|\hat{e}\| = 1$, and $U > 0$, Lamb's logarithmic denominator at $U \hat{e}$ is strictly positive
if and only if $U < \frac{4 \nu}{a} e^{\frac{1}{2} - \gamma}$. -/
theorem lambOseenDenom_smul_unit_pos_iff {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν)
    {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) {U : ℝ} (hU : 0 < U) :
    0 < lambOseenDenom a ν (U • e) ↔
      U < (4 * ν / a) * Real.exp (1 / 2 - Real.eulerMascheroniConstant) := by
  have hUe_ne : U • e ≠ 0 := smul_ne_zero hU.ne' (norm_ne_zero_iff.mp (he.trans_ne one_ne_zero))
  have hUe_norm : ‖U • e‖ = U := by rw [norm_smul, Real.norm_of_nonneg hU.le, he, mul_one]
  rw [lambOseenDenom_pos_iff ha hν hUe_ne, hUe_norm]

private lemma isHomogeneousOseenOn_congr {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ν : ℝ} {U : E} {u₁ u₂ : E → E} {p₁ p₂ : E → ℝ}
    (hu : Set.EqOn u₁ u₂ Ω) (hp : Set.EqOn p₁ p₂ Ω)
    (h : IsHomogeneousOseenOn Ω ν U u₁ p₁) :
    IsHomogeneousOseenOn Ω ν U u₂ p₂ := by
  rw [isHomogeneousOseenOn_iff, isClassicalOseenSolutionOn_iff] at h ⊢
  refine ⟨h.1.congr hu.symm, h.2.1.congr hp.symm, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hev_u : u₂ =ᶠ[𝓝 x] u₁ := Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) hu.symm
    rw [pointwiseDiv_apply, hev_u.fderiv_eq, ← pointwiseDiv_apply, h.2.2.1 x hx]
  · have hev_u : u₂ =ᶠ[𝓝 x] u₁ := Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) hu.symm
    have hev_p : p₂ =ᶠ[𝓝 x] p₁ := Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) hp.symm
    rw [oseenResidual_def, (laplacian_congr_nhds hev_u).eq_of_nhds, hev_u.fderiv_eq,
      show ∇ p₂ x = ∇ p₁ x by simp only [gradient, hev_p.fderiv_eq],
      ← oseenResidual_def, h.2.2.2 x hx]

private def planarDipoleCore (F x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (‖x‖ ^ 2)⁻¹ • F - (2 * ⟪x, F⟫_ℝ / ‖x‖ ^ 4) • x

private lemma contDiffOn_planarDipoleCore (F : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ ∞ (planarDipoleCore F) ({0}ᶜ) := by
  intro x hx
  have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp hx
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  have hnorm : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) x := contDiffAt_norm ℝ hx0
  have ht1 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2)⁻¹ • F) x :=
    ((hnorm.pow 2).inv (pow_ne_zero 2 hxnorm)).smul contDiffAt_const
  have ht2 : ContDiffAt ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 * ⟪y, F⟫_ℝ / ‖y‖ ^ 4) • y) x :=
    (((contDiffAt_const.mul (contDiffAt_id.inner ℝ contDiffAt_const)).div
      (hnorm.pow 4) (pow_ne_zero 4 hxnorm)).smul contDiffAt_id)
  exact (ht1.sub ht2).contDiffWithinAt

private lemma isHomogeneousOseenOn_planarDipole (c ν : ℝ)
    (U F : EuclideanSpace ℝ (Fin 2)) :
    IsHomogeneousOseenOn ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) ν U
      (fun x ↦ -(c • planarDipoleCore F x))
      (fun x ↦ c * ⟪U, planarDipoleCore F x⟫_ℝ) := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 1 * (‖y‖ ^ (-2 : ℝ) * ⟪y, F⟫_ℝ)
  have hφ_eq : φ = fun y ↦ ⟪F, y⟫_ℝ * ‖y‖ ^ (-2 : ℝ) := funext fun y ↦ by
    simp [φ, mul_comm, real_inner_comm]
  have hhar : HarmonicOnNhd φ ({0}ᶜ) := fun x hx ↦ by
    rw [hφ_eq]
    simpa [finrank_euclideanSpace, Fintype.card_fin] using
      TauCeti.harmonicAt_inner_mul_norm_rpow_neg_finrank F (mem_compl_singleton_iff.mp hx)
  have hgrad : ∀ x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))), ∇ φ x = planarDipoleCore F x := by
    intro x hx
    have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hr2 : ‖x‖ ^ (-2 : ℝ) = (‖x‖ ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
    have hr4 : ‖x‖ ^ (-2 - 2 : ℝ) = (‖x‖ ^ 4)⁻¹ := by
      rw [show (-2 - 2 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le,
        Real.rpow_natCast]
    rw [(hasGradientAt_dipole (-2) 1 F hx0).gradient, one_smul, hr2, hr4]
    simp only [planarDipoleCore, sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  have hbase := isHomogeneousOseenOn_gradient_of_harmonicOnNhd ν U hhar
  have hsmul : IsHomogeneousOseenOn ({0}ᶜ) ν U
      ((-c) • ∇ φ) ((-c) • fun y ↦ -⟪U, ∇ φ y⟫_ℝ) := by
    rw [isHomogeneousOseenOn_iff] at hbase ⊢
    simpa only [smul_zero] using hbase.smul isOpen_compl_singleton (-c)
  refine isHomogeneousOseenOn_congr isOpen_compl_singleton (fun x hx ↦ ?_) (fun x hx ↦ ?_) hsmul
  · simp [Pi.smul_apply, hgrad x hx, neg_smul]
  · change (-c) * -⟪U, ∇ φ x⟫_ℝ = c * ⟪U, planarDipoleCore F x⟫_ℝ
    rw [hgrad x hx]
    ring

/-- Away from the origin, Lamb's Oseen cylinder velocity field is $C^\infty$-smooth for $\nu > 0$
and $U \ne 0$. -/
theorem contDiffOn_lambCylinderVel (a : ℝ) {ν : ℝ} (hν : 0 < ν)
    {U : EuclideanSpace ℝ (Fin 2)} (hU : U ≠ 0) :
    ContDiffOn ℝ ∞ (lambCylinderVel a ν U) ({0}ᶜ) := by
  set F := lambOseenDrag a ν U
  have hmain : ContDiffOn ℝ ∞ (fun x ↦
      U - oseenletVel2 ν U F x - (a ^ 2 / (8 * Real.pi * ν)) • planarDipoleCore F x) ({0}ᶜ) :=
    (contDiffOn_const.sub (contDiffOn_oseenletVel2 hν hU F)).sub
      ((contDiffOn_planarDipoleCore F).const_smul (a ^ 2 / (8 * Real.pi * ν)))
  exact hmain.congr fun x hx ↦ lambCylinderVel_of_ne_zero a ν U (mem_compl_singleton_iff.mp hx)

/-- Away from the origin, Lamb's Oseen cylinder pressure field is $C^\infty$-smooth. -/
theorem contDiffOn_lambCylinderPress (a ν : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ ∞ (lambCylinderPress a ν U) ({0}ᶜ) := by
  set F := lambOseenDrag a ν U
  have hp1 : ContDiffOn ℝ ∞ (fun x ↦ -stokesletPress 2 F x) ({0}ᶜ) :=
    (contDiffOn_stokesletPress 2 F).neg
  have hp2 : ContDiffOn ℝ ∞
      (fun x ↦ (a ^ 2 / (8 * Real.pi * ν)) * ⟪U, planarDipoleCore F x⟫_ℝ) ({0}ᶜ) :=
    contDiffOn_const.mul (contDiffOn_const.inner ℝ (contDiffOn_planarDipoleCore F))
  exact hp1.add hp2

/-- **Homogeneous classical Oseen PDE satisfaction for Lamb's Oseen cylinder.** For every $a \in
\mathbb{R}$, $\nu > 0$, and $U \in \mathbb{R}^2 \setminus \{0\}$, the pair
$(u^{\mathrm{cyl}}_{a, \nu, U}, p^{\mathrm{cyl}}_{a, \nu, U})$ solves the homogeneous classical
Oseen system on $\mathbb{R}^2 \setminus \{0\}$. -/
theorem isHomogeneousOseenOn_lambCylinder (a : ℝ) {ν : ℝ} (hν : 0 < ν)
    {U : EuclideanSpace ℝ (Fin 2)} (hU : U ≠ 0) :
    IsHomogeneousOseenOn ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) ν U
      (lambCylinderVel a ν U) (lambCylinderPress a ν U) := by
  set F := lambOseenDrag a ν U
  set c := a ^ 2 / (8 * Real.pi * ν)
  have h1 : IsClassicalOseenSolutionOn ({0}ᶜ) ν U 0 (fun _ ↦ U) (fun _ ↦ (0 : ℝ)) :=
    (isHomogeneousOseenOn_iff).mp (isHomogeneousOseenOn_const ({0}ᶜ) ν U U 0)
  have h2 : IsClassicalOseenSolutionOn ({0}ᶜ) ν U 0
      (oseenletVel2 ν U F) (stokesletPress 2 F) :=
    (isHomogeneousOseenOn_iff).mp (isHomogeneousOseenOn_oseenletVel2 hν hU F)
  have h3 : IsClassicalOseenSolutionOn ({0}ᶜ) ν U 0
      (fun x ↦ -(c • planarDipoleCore F x)) (fun x ↦ c * ⟪U, planarDipoleCore F x⟫_ℝ) :=
    (isHomogeneousOseenOn_iff).mp (isHomogeneousOseenOn_planarDipole c ν U F)
  have hcomb : IsHomogeneousOseenOn ({0}ᶜ) ν U
      (((fun _ ↦ U) - oseenletVel2 ν U F) + fun x ↦ -(c • planarDipoleCore F x))
      (((fun _ ↦ (0 : ℝ)) - stokesletPress 2 F) + fun x ↦ c * ⟪U, planarDipoleCore F x⟫_ℝ) := by
    rw [isHomogeneousOseenOn_iff]
    simpa only [sub_zero, add_zero] using
      (h1.sub isOpen_compl_singleton h2).add isOpen_compl_singleton h3
  refine isHomogeneousOseenOn_congr isOpen_compl_singleton (fun x hx ↦ ?_) (fun x _ ↦ ?_) hcomb
  · rw [lambCylinderVel_of_ne_zero a ν U (mem_compl_singleton_iff.mp hx)]
    simp only [Pi.add_apply, Pi.sub_apply, planarDipoleCore, F, c]
    abel
  · simp only [Pi.add_apply, Pi.sub_apply, zero_sub, lambCylinderPress_def, planarDipoleCore, F, c]

/-- Directional specialization of `isHomogeneousOseenOn_lambCylinder` along a unit stream
direction $\hat{e} \in S^1$ with speed $U > 0$. -/
theorem isHomogeneousOseenOn_lambCylinder_smul_unit (a : ℝ) {ν U : ℝ} (hν : 0 < ν) (hU : 0 < U)
    {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) :
    IsHomogeneousOseenOn ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) ν (U • e)
      (lambCylinderVel a ν (U • e)) (lambCylinderPress a ν (U • e)) :=
  isHomogeneousOseenOn_lambCylinder a hν
    (smul_ne_zero hU.ne' (norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)))

/-- Away from the origin, Lamb's Oseen cylinder velocity field is divergence-free for $\nu > 0$
and $U \ne 0$. -/
theorem pointwiseDiv_lambCylinderVel (a : ℝ) {ν : ℝ} (hν : 0 < ν)
    {U x : EuclideanSpace ℝ (Fin 2)} (hU : U ≠ 0) (hx : x ≠ 0) :
    pointwiseDiv (lambCylinderVel a ν U) x = 0 :=
  ((isHomogeneousOseenOn_iff.mp (isHomogeneousOseenOn_lambCylinder a hν hU)).pointwiseDiv_eq_zero
    (mem_compl_singleton_iff.mpr hx))

/-- Away from the origin, the Oseen momentum residual of Lamb's Oseen cylinder flow vanishes for
$\nu > 0$ and $U \ne 0$. -/
theorem oseenResidual_lambCylinder (a : ℝ) {ν : ℝ} (hν : 0 < ν)
    {U x : EuclideanSpace ℝ (Fin 2)} (hU : U ≠ 0) (hx : x ≠ 0) :
    oseenResidual ν U (lambCylinderVel a ν U) (lambCylinderPress a ν U) x = 0 :=
  ((isHomogeneousOseenOn_iff.mp (isHomogeneousOseenOn_lambCylinder a hν hU)).oseenResidual_eq
    (mem_compl_singleton_iff.mpr hx))

private lemma tendsto_planarDipoleCore_cocompact (F : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (planarDipoleCore F) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
  have hmaj : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ (3 * ‖F‖) * (‖x‖ ^ 2)⁻¹)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
    have hsq : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
        (cocompact (EuclideanSpace ℝ (Fin 2))) atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cocompact_atTop
    simpa using (tendsto_inv_atTop_zero.comp hsq).const_mul (3 * ‖F‖)
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx_pos
  have ht1 : ‖(‖x‖ ^ 2)⁻¹ • F‖ = (‖x‖ ^ 2)⁻¹ * ‖F‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have ht2 : ‖(2 * ⟪x, F⟫_ℝ / ‖x‖ ^ 4) • x‖ ≤ 2 * (‖x‖ ^ 2)⁻¹ * ‖F‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos two_pos,
      abs_of_pos (pow_pos hx_pos 4)]
    calc 2 * |⟪x, F⟫_ℝ| / ‖x‖ ^ 4 * ‖x‖
        ≤ 2 * (‖x‖ * ‖F‖) / ‖x‖ ^ 4 * ‖x‖ := by gcongr; exact abs_real_inner_le_norm x F
      _ = 2 * (‖x‖ ^ 2)⁻¹ * ‖F‖ := by field_simp [hx_pos.ne']
  calc ‖planarDipoleCore F x‖
      ≤ ‖(‖x‖ ^ 2)⁻¹ • F‖ + ‖(2 * ⟪x, F⟫_ℝ / ‖x‖ ^ 4) • x‖ := norm_sub_le _ _
    _ ≤ (‖x‖ ^ 2)⁻¹ * ‖F‖ + 2 * (‖x‖ ^ 2)⁻¹ * ‖F‖ := add_le_add (le_of_eq ht1) ht2
    _ = (3 * ‖F‖) * (‖x‖ ^ 2)⁻¹ := by ring

/-- **Far-field velocity convergence of Lamb's Oseen cylinder.** For $\nu > 0$ and $U \ne 0$,
$u^{\mathrm{cyl}}_{a, \nu, U}(x) \to U$ as $\|x\| \to +\infty$. -/
theorem tendsto_lambCylinderVel_cocompact (a : ℝ) {ν : ℝ} (hν : 0 < ν)
    {U : EuclideanSpace ℝ (Fin 2)} (hU : U ≠ 0) :
    Tendsto (lambCylinderVel a ν U) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 U) := by
  set F := lambOseenDrag a ν U
  have h1 := tendsto_oseenletVel2_cocompact hν hU F
  have h2 : Tendsto (fun x ↦ (a ^ 2 / (8 * Real.pi * ν)) • planarDipoleCore F x)
      (cocompact _) (𝓝 0) := by
    have hm := (tendsto_planarDipoleCore_cocompact F).const_smul (a ^ 2 / (8 * Real.pi * ν))
    rwa [smul_zero] at hm
  have hcomb : Tendsto
      (fun x ↦ U - oseenletVel2 ν U F x - (a ^ 2 / (8 * Real.pi * ν)) • planarDipoleCore F x)
      (cocompact _) (𝓝 U) := by
    simpa using (tendsto_const_nhds.sub h1).sub h2
  refine hcomb.congr' ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx
  exact (lambCylinderVel_of_ne_zero a ν U (norm_pos_iff.mp hx)).symm

/-- **Far-field pressure decay of Lamb's Oseen cylinder.** For every $a, \nu \in \mathbb{R}$ and
$U \in \mathbb{R}^2$, $p^{\mathrm{cyl}}_{a, \nu, U}(x) \to 0$ as $\|x\| \to +\infty$. -/
theorem tendsto_lambCylinderPress_cocompact (a ν : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (lambCylinderPress a ν U) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
  set F := lambOseenDrag a ν U
  have h1 : Tendsto (fun x ↦ -stokesletPress 2 F x) (cocompact _) (𝓝 0) := by
    simpa using (tendsto_stokesletPress_cocompact (by norm_num) F).neg
  have h2 : Tendsto (fun x ↦ (a ^ 2 / (8 * Real.pi * ν)) * ⟪U, planarDipoleCore F x⟫_ℝ)
      (cocompact _) (𝓝 0) := by
    have hin : Tendsto (fun x ↦ ⟪U, planarDipoleCore F x⟫_ℝ) (cocompact _) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := U)).inner (tendsto_planarDipoleCore_cocompact F)
    simpa using hin.const_mul (a ^ 2 / (8 * Real.pi * ν))
  have hsum : Tendsto
      (fun x ↦ -stokesletPress 2 F x +
        (a ^ 2 / (8 * Real.pi * ν)) * ⟪U, planarDipoleCore F x⟫_ℝ)
      (cocompact _) (𝓝 0) := by
    simpa using h1.add h2
  exact hsum.congr fun x ↦ by rw [lambCylinderPress_def]; rfl

private lemma lambCylinderVel_sphere_decomp {a ν U : ℝ} (ha : 0 < a) (hν : 0 < ν) (hU : 0 < U)
    {e x : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) (hx : x ∈ Metric.sphere 0 a)
    (hden : lambOseenDenom a ν (U • e) ≠ 0) :
    lambCylinderVel a ν (U • e) x =
      (-(4 * Real.pi * ν * U / lambOseenDenom a ν (U • e))) •
        (oseenletVel2 ν (U • e) e x -
          (4 * Real.pi * ν)⁻¹ •
            ((Real.log (4 * ν / U) - Real.eulerMascheroniConstant - 1) • e + ⟪e, e⟫_ℝ • e) -
          planarStokesletVel ν e x) := by
  have hx_norm : ‖x‖ = a := by simpa using hx
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (hx_norm.trans_ne ha.ne')
  have hUe_norm : ‖U • e‖ = U := by rw [norm_smul, Real.norm_of_nonneg hU.le, he, mul_one]
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  set D := lambOseenDenom a ν (U • e)
  set c := 4 * Real.pi * ν * U / D
  have hF_eq : lambOseenDrag a ν (U • e) = c • e := by
    have hc_mul : 4 * Real.pi * ν / D * U = c := div_mul_eq_mul_div _ _ _
    rw [lambOseenDrag_def, smul_smul, hc_mul]
  have hD_eq :
      1 / 2 + Real.log (4 * ν / U) - Real.eulerMascheroniConstant - Real.log a = D := by
    have hdiv_eq : U * a / (4 * ν) = a / (4 * ν / U) := by
      field_simp [hU.ne', hν.ne']
    rw [show D = lambOseenDenom a ν (U • e) from rfl, lambOseenDenom_def, hUe_norm, hdiv_eq,
      Real.log_div ha.ne' (by positivity)]
    ring
  have hr2 : a ^ (-2 : ℝ) = (a ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_natCast]
  rw [lambCylinderVel_of_ne_zero a ν (U • e) hx_ne, hF_eq, oseenletVel2_smul_force,
    planarStokesletVel_def, hx_norm, hee, hr2, real_inner_smul_right]
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hcD : c * D = 4 * Real.pi * ν * U := div_mul_cancel₀ _ hden
  have hc_term : c * (4 * Real.pi * ν)⁻¹ *
      (Real.log (4 * ν / U) - Real.eulerMascheroniConstant - 1 + 1 - Real.log a + 1 / 2) = U := by
    have hlin : Real.log (4 * ν / U) - Real.eulerMascheroniConstant - 1 + 1 - Real.log a +
        1 / 2 = D := by linarith [hD_eq]
    rw [hlin, mul_right_comm c, hcD]
    field_simp [hν.ne', Real.pi_ne_zero]
  have hgoal :
      U * e i - c * (oseenletVel2 ν (U • e) e x) i -
          a ^ 2 / (8 * Real.pi * ν) *
            ((a ^ 2)⁻¹ * (c * e i) - 2 * (c * ⟪x, e⟫_ℝ) / a ^ 4 * x i) =
        -c *
          ((oseenletVel2 ν (U • e) e x) i -
              (4 * Real.pi * ν)⁻¹ *
                ((Real.log (4 * ν / U) - Real.eulerMascheroniConstant - 1) * e i + 1 * e i) -
            (4 * Real.pi * ν)⁻¹ * (-Real.log a * e i + (a ^ 2)⁻¹ * ⟪x, e⟫_ℝ * x i)) := by
    have h1 : a ^ 2 / (8 * Real.pi * ν) * ((a ^ 2)⁻¹ * (c * e i)) =
        c * (4 * Real.pi * ν)⁻¹ * (1 / 2) * e i := by
      field_simp [ha.ne', hν.ne', Real.pi_ne_zero]
      ring
    have h2 : a ^ 2 / (8 * Real.pi * ν) * (2 * (c * ⟪x, e⟫_ℝ) / a ^ 4 * x i) =
        c * (4 * Real.pi * ν)⁻¹ * ((a ^ 2)⁻¹ * ⟪x, e⟫_ℝ * x i) := by
      field_simp [ha.ne', hν.ne', Real.pi_ne_zero]
      ring
    have hUei : U * e i =
        c * (4 * Real.pi * ν)⁻¹ *
          (Real.log (4 * ν / U) - Real.eulerMascheroniConstant - 1 + 1 - Real.log a + 1 / 2) *
          e i := by rw [hc_term]
    rw [hUei, mul_sub (a ^ 2 / (8 * Real.pi * ν)), h1, h2]
    ring
  exact hgoal

private lemma tendsto_log_four_nu_div_mul_atTop {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν) :
    Tendsto (fun U : ℝ ↦ Real.log (4 * ν / (U * a))) (𝓝[>] 0) atTop := by
  have hmul : Tendsto (fun U : ℝ ↦ U * a) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hc : Continuous (fun U : ℝ ↦ U * a) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun U (hU : 0 < U) ↦ mul_pos hU ha⟩
  have hinv : Tendsto (fun U : ℝ ↦ (U * a)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hmul
  have hdiv : Tendsto (fun U : ℝ ↦ 4 * ν * (U * a)⁻¹) (𝓝[>] 0) atTop :=
    hinv.const_mul_atTop (by positivity)
  simpa only [Function.comp_def, div_eq_mul_inv] using Real.tendsto_log_atTop.comp hdiv

private lemma tendsto_lambOseenDenom_smul_unit_atTop {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν)
    {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) :
    Tendsto (fun U : ℝ ↦ lambOseenDenom a ν (U • e)) (𝓝[>] 0) atTop := by
  have hlim : Tendsto (fun U : ℝ ↦
      Real.log (4 * ν / (U * a)) + (1 / 2 - Real.eulerMascheroniConstant)) (𝓝[>] 0) atTop :=
    (tendsto_log_four_nu_div_mul_atTop ha hν).atTop_add tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with U (hU : 0 < U)
  have hUe_norm : ‖U • e‖ = U := by rw [norm_smul, Real.norm_of_nonneg hU.le, he, mul_one]
  rw [lambOseenDenom_def, hUe_norm,
    show U * a / (4 * ν) = (4 * ν / (U * a))⁻¹ by field_simp [hU.ne', ha.ne', hν.ne'],
    Real.log_inv]
  ring

/-- **Uniform small-Reynolds-number no-slip boundary cancellation (pointwise-divided form).**
For $a > 0$, $\nu > 0$, and $\|\hat{e}\| = 1$,
$\lim_{U \to 0^+} \sup_{\|x\| = a} \frac{\|u^{\mathrm{cyl}}_{a, \nu, U \hat{e}}(x)\|}{U} = 0$. -/
theorem tendsto_sSup_sphere_lambCylinderVel_div_nhdsGT_zero {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν)
    {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) :
    Tendsto (fun U : ℝ ↦
        sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦
          ‖lambCylinderVel a ν (U • e) x‖ / U) '' Metric.sphere 0 a))
      (𝓝[>] 0) (𝓝 0) := by
  let errF : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun U x ↦
    ‖oseenletVel2 ν (U • e) e x -
      (4 * Real.pi * ν)⁻¹ •
        ((Real.log (4 * ν / U) - Real.eulerMascheroniConstant - 1) • e + ⟪e, e⟫_ℝ • e) -
      planarStokesletVel ν e x‖
  have herr : Tendsto (fun U : ℝ ↦ sSup (errF U '' Metric.sphere 0 a)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_sSup_sphere_oseenletVel2_lamb_matching_planarStokesletVel hν ha he e
  have hden_top := tendsto_lambOseenDenom_smul_unit_atTop ha hν he
  have hcoef : Tendsto (fun U : ℝ ↦ 4 * Real.pi * ν / lambOseenDenom a ν (U • e))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp hden_top).const_mul (4 * Real.pi * ν)
  have hprod : Tendsto (fun U : ℝ ↦
      (4 * Real.pi * ν / lambOseenDenom a ν (U • e)) * sSup (errF U '' Metric.sphere 0 a))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hcoef.mul herr
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hden_top.eventually_gt_atTop 0] with U (hU : 0 < U) hden_pos
  set k := 4 * Real.pi * ν / lambOseenDenom a ν (U • e)
  have hk_pos : 0 < k := div_pos (by positivity) hden_pos
  have himg : ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖lambCylinderVel a ν (U • e) x‖ / U) ''
      Metric.sphere 0 a) = k • (errF U '' Metric.sphere 0 a) := by
    ext y
    simp only [mem_image, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨errF U x, ⟨x, hx, rfl⟩, ?_⟩
      rw [lambCylinderVel_sphere_decomp ha hν hU he hx hden_pos.ne', norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos (div_pos (by positivity) hden_pos)]
      dsimp [k, errF]
      field_simp [hU.ne', hden_pos.ne']
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [lambCylinderVel_sphere_decomp ha hν hU he hx hden_pos.ne', norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos (div_pos (by positivity) hden_pos)]
      dsimp [k, errF]
      field_simp [hU.ne', hden_pos.ne']
  rw [himg, Real.sSup_smul_of_nonneg hk_pos.le, smul_eq_mul]

/-- **Uniform small-Reynolds-number no-slip boundary cancellation (supremum-divided form).**
For $a > 0$, $\nu > 0$, and $\|\hat{e}\| = 1$,
$\lim_{U \to 0^+} \frac{\sup_{\|x\| = a} \|u^{\mathrm{cyl}}_{a, \nu, U \hat{e}}(x)\|}{U} = 0$. -/
theorem tendsto_div_sSup_sphere_lambCylinderVel_nhdsGT_zero {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν)
    {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) :
    Tendsto (fun U : ℝ ↦
        (sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦
          ‖lambCylinderVel a ν (U • e) x‖) '' Metric.sphere 0 a)) / U)
      (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_sSup_sphere_lambCylinderVel_div_nhdsGT_zero ha hν he).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with U (hU : 0 < U)
  have himg : ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖lambCylinderVel a ν (U • e) x‖ / U) ''
      Metric.sphere 0 a) =
      U⁻¹ • ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖lambCylinderVel a ν (U • e) x‖) ''
        Metric.sphere 0 a) := by
    ext y
    simp only [mem_image, Set.mem_smul_set, smul_eq_mul, div_eq_inv_mul]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨‖lambCylinderVel a ν (U • e) x‖, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [himg, Real.sSup_smul_of_nonneg (inv_nonneg.mpr hU.le), smul_eq_mul, div_eq_inv_mul]

/-- **Strict positivity of Lamb's Oseen drag in the sub-critical Reynolds regime.** For $a > 0$,
$\nu > 0$, $\|\hat{e}\| = 1$, and $0 < U < \frac{4 \nu}{a} e^{\frac{1}{2} - \gamma}$, the
streamwise projection $\langle F^{\mathrm{Lamb}}_{a, \nu, U \hat{e}}, \hat{e} \rangle$ is strictly
positive. -/
theorem lambOseenDrag_inner_pos {a ν U : ℝ} (ha : 0 < a) (hν : 0 < ν)
    {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) (hU : 0 < U)
    (hsub : U < (4 * ν / a) * Real.exp (1 / 2 - Real.eulerMascheroniConstant)) :
    0 < ⟪lambOseenDrag a ν (U • e), e⟫_ℝ := by
  have hden : 0 < lambOseenDenom a ν (U • e) :=
    (lambOseenDenom_smul_unit_pos_iff ha hν he hU).mpr hsub
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [lambOseenDrag_def, real_inner_smul_left, real_inner_smul_left, hee, mul_one]
  positivity

/-- **Lamb's logarithmic drag asymptotic.** For $a > 0$, $\nu > 0$, and $\|\hat{e}\| = 1$,
$\lim_{U \to 0^+} \frac{\log(4 \nu / (U a))}{4 \pi \nu U} \langle F^{\mathrm{Lamb}}_{a, \nu,
U \hat{e}}, \hat{e} \rangle = 1$. -/
theorem tendsto_lambOseenDrag_asymptotic {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν)
    {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) :
    Tendsto (fun U : ℝ ↦
        (Real.log (4 * ν / (U * a)) / (4 * Real.pi * ν * U)) *
          ⟪lambOseenDrag a ν (U • e), e⟫_ℝ)
      (𝓝[>] 0) (𝓝 1) := by
  let L : ℝ → ℝ := fun U ↦ Real.log (4 * ν / (U * a))
  have hL_top : Tendsto L (𝓝[>] 0) atTop := tendsto_log_four_nu_div_mul_atTop ha hν
  have hrem_zero : Tendsto (fun U : ℝ ↦ (1 / 2 - Real.eulerMascheroniConstant) / L U)
      (𝓝[>] 0) (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp hL_top).const_mul (1 / 2 - Real.eulerMascheroniConstant)
  have hinv_one : Tendsto (fun U : ℝ ↦ (1 + (1 / 2 - Real.eulerMascheroniConstant) / L U)⁻¹)
      (𝓝[>] 0) (𝓝 1) := by
    have hadd : Tendsto (fun U : ℝ ↦ 1 + (1 / 2 - Real.eulerMascheroniConstant) / L U)
        (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.add hrem_zero
    simpa using hadd.inv₀ one_ne_zero
  refine hinv_one.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hL_top.eventually_gt_atTop 0] with U (hU : 0 < U) hLU_pos
  have hUe_norm : ‖U • e‖ = U := by rw [norm_smul, Real.norm_of_nonneg hU.le, he, mul_one]
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hden_eq : lambOseenDenom a ν (U • e) = L U + (1 / 2 - Real.eulerMascheroniConstant) := by
    rw [lambOseenDenom_def, hUe_norm,
      show U * a / (4 * ν) = (4 * ν / (U * a))⁻¹ by field_simp [hU.ne', ha.ne', hν.ne'],
      Real.log_inv]
    dsimp [L]
    ring
  rw [lambOseenDrag_def, real_inner_smul_left, real_inner_smul_left, hee, mul_one, hden_eq]
  have hden_fac : L U + (1 / 2 - Real.eulerMascheroniConstant) =
      L U * (1 + (1 / 2 - Real.eulerMascheroniConstant) / L U) := by
    field_simp [hLU_pos.ne']
  change (1 + (1 / 2 - Real.eulerMascheroniConstant) / L U)⁻¹ =
    L U / (4 * Real.pi * ν * U) *
      (4 * Real.pi * ν / (L U + (1 / 2 - Real.eulerMascheroniConstant)) * U)
  rw [hden_fac]
  set q := 1 + (1 / 2 - Real.eulerMascheroniConstant) / L U
  have hpos : 4 * Real.pi * ν * U * L U ≠ 0 := by positivity
  calc q⁻¹ = (4 * Real.pi * ν * U * L U * 1) / (4 * Real.pi * ν * U * L U * q) := by
        rw [mul_div_mul_left _ _ hpos, one_div]
    _ = L U / (4 * Real.pi * ν * U) * (4 * Real.pi * ν / (L U * q) * U) := by
        rw [mul_one, div_mul_eq_mul_div (4 * Real.pi * ν), div_mul_div_comm]
        exact congrArg₂ (· / ·) (mul_comm _ _) (mul_assoc _ _ _)

end LambCylinderTheory

end PDE

end
