module

public import PaperLib.Analysis.PDE.KineticGalileanCylinder
public import PaperLib.Analysis.PDE.LogOscillationWronskian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Critical Kinetic Trajectories, Almost-Exponential Maps, and Kinetic Mollification

This module develops the geometric control and regularization theory of kinetic trajectories on
$\mathbb{R} \times E \times E$ tangent to the distribution spanned by the free-transport vector
field $X_0 = \partial_t + v \cdot \nabla_x$ and the velocity directions $\nabla_v$.

## Main declarations

* `KineticGeometry.IsKineticTrajectoryBetween`, `KineticGeometry.hasDerivAt_comp_kineticCurve`:
  admissible endpoint-connecting kinetic curves satisfying Newton's constraint
  $\dot{\gamma}_x(r) = \dot{\gamma}_t(r) \gamma_v(r)$ and the directional chain rule along
  $X_0$ and $\nabla_v$.
* `KineticGeometry.transportSubflow`, `KineticGeometry.velocitySubflow`,
  `KineticGeometry.kineticScaledCurve`, `KineticGeometry.piecewise_subflow_eq_kineticScaledCurve`:
  pure transport and pure velocity subflows and the three-step concatenation formula reaching any
  anisotropically scaled target $(t + r m_0, x + r^{3/2} m_1, v + r^{1/2} m_2)$.
* `KineticGeometry.criticalTrajectory`, `KineticGeometry.connectingControlParams`,
  `KineticGeometry.isKineticTrajectoryBetween_criticalTrajectory`,
  `KineticGeometry.connectingControlParams_norm_le`, `KineticGeometry.criticalTrajectory_bounds`:
  the endpoint-connecting critical kinetic trajectory $\gamma(r; z_0, z_1)$ built from the
  logarithmic-oscillation Wronskian matrices $\mathcal{A}_{t_1 - t_0}(r)$ and
  $\mathcal{B}_{t_1 - t_0}(r)$ and its quantitative $r^{-1/2}$, $r^{1/2}$, and $r^{3/2}$ estimates.
* `KineticGeometry.almostExpMap`, `KineticGeometry.almostExpMap_kinetic_relation`,
  `KineticGeometry.almostExpMap_bounds`, `KineticGeometry.volume_image_almostExpMap`: the
  open-ended kinetic almost exponential map $\gamma^{\mathbf{m}}(r; z)$ with exact $r^{1 + 2n}$
  Lebesgue volume scaling on $\mathbb{R} \times \mathbb{R}^n \times \mathbb{R}^n$.
* `KineticGeometry.kineticMollify`, `KineticGeometry.kineticMollify_const`,
  `KineticGeometry.kineticMollify_zero_time`, `KineticGeometry.abs_kineticMollify_le`: the local
  kinetic mollification operator $S_r^\chi(f)$ along `almostExpMap`.

## References

* E. Lanconelli and D. Morbidelli, *On the Poincaré inequality for vector fields*, Ark. Mat. 38
  (2000), 327--342.
* A. Pascucci and S. Polidoro, *On the Harnack inequality for a class of hypoelliptic evolution
  equations*, Trans. Amer. Math. Soc. 356 (2004), 4383--4394.
* J. Guerand and C. Mouhot, *Quantitative De Giorgi methods in kinetic theory*, J. Éc. polytech.
  Math. 9 (2022), 1159--1181.
* L. Niebel and R. Zacher, *On a kinetic Poincaré inequality and beyond*, J. Funct. Anal. 289
  (2025), 110899.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Matrix NNReal Pointwise Topology

namespace KineticGeometry

universe u

/-! ### 1. Kinetic Trajectories, Chain Rule, and Elementary Subflows -/

section Subflows

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Endpoint-connecting kinetic trajectory $\gamma : \mathbb{R} \to \mathbb{R} \times E \times E$
between $z_0$ and $z_1$: continuous on $[0, 1]$, differentiable on $(0, 1)$, connecting
$\gamma(0) = z_0$ to $\gamma(1) = z_1$, and satisfying Newton's relation
$\dot{\gamma}_x(r) = \dot{\gamma}_t(r) \cdot \gamma_v(r)$ for all $r \in (0, 1)$. -/
def IsKineticTrajectoryBetween (z₀ z₁ : ℝ × E × E) (γ : ℝ → ℝ × E × E) : Prop :=
  ContinuousOn γ (Set.Icc 0 1) ∧
    DifferentiableOn ℝ γ (Set.Ioo 0 1) ∧
    γ 0 = z₀ ∧
    γ 1 = z₁ ∧
    ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fun s ↦ (γ s).2.1) r = deriv (fun s ↦ (γ s).1) r • (γ r).2.2

/-- Definitional unfolding of `IsKineticTrajectoryBetween`. -/
theorem isKineticTrajectoryBetween_iff (z₀ z₁ : ℝ × E × E) (γ : ℝ → ℝ × E × E) :
    IsKineticTrajectoryBetween z₀ z₁ γ ↔
      ContinuousOn γ (Set.Icc 0 1) ∧
        DifferentiableOn ℝ γ (Set.Ioo 0 1) ∧
        γ 0 = z₀ ∧
        γ 1 = z₁ ∧
        ∀ r ∈ Set.Ioo (0 : ℝ) 1,
          deriv (fun s ↦ (γ s).2.1) r = deriv (fun s ↦ (γ s).1) r • (γ r).2.2 := (Iff.rfl)

/-- **Directional chain rule along a kinetic curve**: if $\gamma$ has derivative
$(d_t, d_t \cdot \gamma_v(r), d_v)$ at $r$ and $f$ is Fréchet differentiable at $\gamma(r)$, then
$\frac{\mathrm{d}}{\mathrm{d}r} f(\gamma(r)) = d_t (X_0 f)(\gamma(r)) + (d_v \cdot \nabla_v
f)(\gamma(r))$. -/
theorem hasDerivAt_comp_kineticCurve {γ : ℝ → ℝ × E × E} {f : ℝ × E × E → ℝ} {r dt : ℝ} {dv : E}
    (hγ : HasDerivAt γ (dt, dt • (γ r).2.2, dv) r) (hf : DifferentiableAt ℝ f (γ r)) :
    HasDerivAt (f ∘ γ) (dt * kineticTransportOp f (γ r) + velDirectionalOp dv f (γ r)) r := by
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt r hγ
  rw [kineticTransportOp_eq_fderiv hf, velDirectionalOp_eq_fderiv dv hf]
  convert hcomp using 1
  have hlin : ((dt : ℝ), dt • (γ r).2.2, dv) =
      dt • ((1 : ℝ), (γ r).2.2, (0 : E)) + ((0 : ℝ), (0 : E), dv) := by
    ext <;> simp
  rw [hlin, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, smul_eq_mul]

/-- Pure free-transport subflow $\Phi_{X_0}(r, (t, x, v), m_0) = (t + r m_0, x + r m_0 v, v)$. -/
def transportSubflow (r : ℝ) (z : ℝ × E × E) (m₀ : ℝ) : ℝ × E × E :=
  (z.1 + r * m₀, z.2.1 + (r * m₀) • z.2.2, z.2.2)

/-- Definitional unfolding of `transportSubflow`. -/
theorem transportSubflow_def (r : ℝ) (z : ℝ × E × E) (m₀ : ℝ) :
    transportSubflow r z m₀ = (z.1 + r * m₀, z.2.1 + (r * m₀) • z.2.2, z.2.2) := (rfl)

/-- Pure velocity subflow $\Phi_{\nabla_v}(r, (t, x, v), m_2) = (t, x, v + r^{1/2} m_2)$. -/
def velocitySubflow (r : ℝ) (z : ℝ × E × E) (m₂ : E) : ℝ × E × E :=
  (z.1, z.2.1, z.2.2 + (r ^ ((1 : ℝ) / 2)) • m₂)

/-- Definitional unfolding of `velocitySubflow`. -/
theorem velocitySubflow_def (r : ℝ) (z : ℝ × E × E) (m₂ : E) :
    velocitySubflow r z m₂ = (z.1, z.2.1, z.2.2 + (r ^ ((1 : ℝ) / 2)) • m₂) := (rfl)

/-- Anisotropically scaled curve $(t + r m_0, x + r^{3/2} m_1, v + r^{1/2} m_2)$. -/
def kineticScaledCurve (m₀ : ℝ) (m₁ m₂ : E) (r : ℝ) (z : ℝ × E × E) : ℝ × E × E :=
  (z.1 + r * m₀, z.2.1 + (r ^ ((3 : ℝ) / 2)) • m₁, z.2.2 + (r ^ ((1 : ℝ) / 2)) • m₂)

/-- Definitional unfolding of `kineticScaledCurve`. -/
theorem kineticScaledCurve_def (m₀ : ℝ) (m₁ m₂ : E) (r : ℝ) (z : ℝ × E × E) :
    kineticScaledCurve m₀ m₁ m₂ r z =
      (z.1 + r * m₀, z.2.1 + (r ^ ((3 : ℝ) / 2)) • m₁, z.2.2 + (r ^ ((1 : ℝ) / 2)) • m₂) := (rfl)

/-- **Three-piece subflow concatenation identity**: alternating $\Phi_{\nabla_v}$, $\Phi_{X_0}$,
and $\Phi_{\nabla_v}$ at step $r / 3$ with explicit control vectors $\omega_1, \omega_2, \omega_3$
reaches $(t + r m_0, x + r^{3/2} m_1, v + r^{1/2} m_2)$ for every $r > 0$ and $m_0 \neq 0$. -/
theorem piecewise_subflow_eq_kineticScaledCurve {r m₀ : ℝ} (hr : 0 < r) (hm₀ : m₀ ≠ 0)
    (m₁ m₂ : E) (z : ℝ × E × E) :
    let ω₁ : E := Real.sqrt 3 • (m₀⁻¹ • m₁ - (r ^ (-(1 : ℝ) / 2)) • z.2.2)
    let ω₂ : ℝ := 3 * m₀
    let ω₃ : E := Real.sqrt 3 • (m₂ - m₀⁻¹ • m₁ + (r ^ (-(1 : ℝ) / 2)) • z.2.2)
    velocitySubflow (r / 3) (transportSubflow (r / 3) (velocitySubflow (r / 3) z ω₁) ω₂) ω₃ =
      kineticScaledCurve m₀ m₁ m₂ r z := by
  dsimp only [velocitySubflow, transportSubflow, kineticScaledCurve]
  have hs3 : (r / 3) ^ ((1 : ℝ) / 2) * Real.sqrt 3 = r ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have hr_inv : r ^ ((1 : ℝ) / 2) * r ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hr]
    norm_num
  have hr_32 : r * r ^ ((1 : ℝ) / 2) = r ^ ((3 : ℝ) / 2) := by
    calc r * r ^ ((1 : ℝ) / 2)
        = r ^ (1 : ℝ) * r ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
      _ = r ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_add hr]; norm_num
  have hv1 : z.2.2 + ((r / 3) ^ ((1 : ℝ) / 2)) •
      (Real.sqrt 3 • (m₀⁻¹ • m₁ - (r ^ (-(1 : ℝ) / 2)) • z.2.2)) =
      (r ^ ((1 : ℝ) / 2) * m₀⁻¹) • m₁ := by
    rw [smul_smul, hs3, smul_sub, smul_smul, smul_smul, hr_inv, one_smul]
    abel
  ext <;> dsimp only
  · ring
  · rw [hv1, smul_smul]
    congr 2
    calc r / 3 * (3 * m₀) * (r ^ ((1 : ℝ) / 2) * m₀⁻¹)
        = (m₀ * m₀⁻¹) * (r * r ^ ((1 : ℝ) / 2)) := by ring
      _ = r ^ ((3 : ℝ) / 2) := by rw [mul_inv_cancel₀ hm₀, one_mul, hr_32]
  · rw [hv1, smul_smul ((r / 3) ^ ((1 : ℝ) / 2)), hs3, smul_add, smul_sub,
      smul_smul (r ^ ((1 : ℝ) / 2)) m₀⁻¹, smul_smul (r ^ ((1 : ℝ) / 2)), hr_inv, one_smul]
    abel

end Subflows

/-! ### 2. Critical Connecting Trajectory, Almost-Exponential Map, and Kinetic Mollification -/

section TrajectoriesAndMollifier

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Critical kinetic trajectory $\gamma(r; z_0, z_1) = (t_0 + (t_1 - t_0) r,
\mathcal{A}_{t_1 - t_0}(r)(x_1, v_1) + \mathcal{B}_{t_1 - t_0}(r)(x_0, v_0))$ connecting
$z_0 = (t_0, x_0, v_0)$ to $z_1 = (t_1, x_1, v_1)$ when $t_0 \neq t_1$. -/
def criticalTrajectory (z₀ z₁ : ℝ × E × E) (r : ℝ) : ℝ × E × E :=
  let δ := z₁.1 - z₀.1
  let xv := act2x2 (connectMatrixA2x2 δ r) z₁.2 + act2x2 (connectMatrixB2x2 δ r) z₀.2
  (z₀.1 + δ * r, xv.1, xv.2)

/-- Definitional unfolding of `criticalTrajectory`. -/
theorem criticalTrajectory_def (z₀ z₁ : ℝ × E × E) (r : ℝ) :
    criticalTrajectory z₀ z₁ r =
      (z₀.1 + (z₁.1 - z₀.1) * r,
        (act2x2 (connectMatrixA2x2 (z₁.1 - z₀.1) r) z₁.2 +
          act2x2 (connectMatrixB2x2 (z₁.1 - z₀.1) r) z₀.2).1,
        (act2x2 (connectMatrixA2x2 (z₁.1 - z₀.1) r) z₁.2 +
          act2x2 (connectMatrixB2x2 (z₁.1 - z₀.1) r) z₀.2).2) := (rfl)

/-- Control parameter pair $(m_1, m_2) = \mathcal{W}(1)^{-1} \mathcal{D}_{t_1 - t_0}^{-1}((x_1,
v_1) - \mathcal{E}_{t_1 - t_0}(1)(x_0, v_0))$ realizing `criticalTrajectory`. -/
def connectingControlParams (z₀ z₁ : ℝ × E × E) : E × E :=
  act2x2 (wronskianInv2x2 1 * scale2x2 (z₁.1 - z₀.1)⁻¹)
    (z₁.2 - act2x2 (drift2x2 (z₁.1 - z₀.1) 1) z₀.2)

/-- Definitional unfolding of `connectingControlParams`. -/
theorem connectingControlParams_def (z₀ z₁ : ℝ × E × E) :
    connectingControlParams z₀ z₁ =
      act2x2 (wronskianInv2x2 1 * scale2x2 (z₁.1 - z₀.1)⁻¹)
        (z₁.2 - act2x2 (drift2x2 (z₁.1 - z₀.1) 1) z₀.2) := (rfl)

/-- Norm bound $\|m_1\| + \|m_2\| \le \frac{5}{2} |t_1 - t_0|^{-1} \|x_1 - x_0 - (t_1 - t_0) v_0\|
+ \|v_1 - v_0\|$ on the endpoint-connecting control parameters. -/
theorem connectingControlParams_norm_le (z₀ z₁ : ℝ × E × E) :
    ‖(connectingControlParams z₀ z₁).1‖ + ‖(connectingControlParams z₀ z₁).2‖ ≤
      (5 / 2 : ℝ) * |z₁.1 - z₀.1|⁻¹ * ‖z₁.2.1 - z₀.2.1 - (z₁.1 - z₀.1) • z₀.2.2‖ +
        ‖z₁.2.2 - z₀.2.2‖ := by
  set δ := z₁.1 - z₀.1
  set dx := z₁.2.1 - z₀.2.1 - δ • z₀.2.2
  set dv := z₁.2.2 - z₀.2.2
  have hprod : wronskianInv2x2 1 * scale2x2 δ⁻¹ = mat2 δ⁻¹ 0 (-(3 / 2 : ℝ) * δ⁻¹) 1 := by
    rw [wronskianInv2x2_def, scale2x2_def, mat2_mul]
    simp only [derivLogOscSin_one, logOscSin_one, derivLogOscCos_one, logOscCos_one]
    ext i j
    have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp
  have hdr : z₁.2 - act2x2 (drift2x2 δ 1) z₀.2 = (dx, dv) := by
    ext
    · simp [drift2x2_def, act2x2_def, dx, sub_sub]
    · simp [drift2x2_def, act2x2_def, dv]
  have hm : connectingControlParams z₀ z₁ = (δ⁻¹ • dx, (-(3 / 2 : ℝ) * δ⁻¹) • dx + dv) := by
    rw [connectingControlParams_def, hprod, hdr]
    ext <;> simp [act2x2_def]
  rw [hm]
  have h1 : ‖δ⁻¹ • dx‖ = |δ|⁻¹ * ‖dx‖ := by simp [norm_smul]
  have h2 : ‖(-(3 / 2 : ℝ) * δ⁻¹) • dx + dv‖ ≤ (3 / 2 : ℝ) * |δ|⁻¹ * ‖dx‖ + ‖dv‖ := by
    calc ‖(-(3 / 2 : ℝ) * δ⁻¹) • dx + dv‖
        ≤ ‖(-(3 / 2 : ℝ) * δ⁻¹) • dx‖ + ‖dv‖ := norm_add_le _ _
      _ = (3 / 2 : ℝ) * |δ|⁻¹ * ‖dx‖ + ‖dv‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_inv,
            abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), mul_assoc]
  linarith

/-- Explicit Newton-ansatz decomposition of `criticalTrajectory` in terms of
`connectingControlParams`. -/
theorem criticalTrajectory_eq_newton_ansatz (z₀ z₁ : ℝ × E × E) (r : ℝ) :
    let δ := z₁.1 - z₀.1
    let m := connectingControlParams z₀ z₁
    criticalTrajectory z₀ z₁ r =
      (z₀.1 + δ * r,
        z₀.2.1 + (δ * r) • z₀.2.2 + (δ * logOscCos r) • m.1 + (δ * logOscSin r) • m.2,
        z₀.2.2 + derivLogOscCos r • m.1 + derivLogOscSin r • m.2) := by
  dsimp only [criticalTrajectory, connectingControlParams]
  set δ := z₁.1 - z₀.1
  have hAB : act2x2 (connectMatrixA2x2 δ r) z₁.2 + act2x2 (connectMatrixB2x2 δ r) z₀.2 =
      act2x2 (drift2x2 δ r) z₀.2 +
        act2x2 (scale2x2 δ * wronskian2x2 r)
          (act2x2 (wronskianInv2x2 1 * scale2x2 δ⁻¹)
            (z₁.2 - act2x2 (drift2x2 δ 1) z₀.2)) := by
    have hmulA : connectMatrixA2x2 δ r =
        (scale2x2 δ * wronskian2x2 r) * (wronskianInv2x2 1 * scale2x2 δ⁻¹) := by
      rw [connectMatrixA2x2_def, mul_assoc]
    have hlin_sub := (act2x2LinearMap E (connectMatrixA2x2 δ r)).map_sub z₁.2
      (act2x2 (drift2x2 δ 1) z₀.2)
    simp only [act2x2LinearMap_apply] at hlin_sub
    rw [← act2x2_mul (scale2x2 δ * wronskian2x2 r), ← hmulA, connectMatrixB2x2_def, act2x2_sub,
      act2x2_mul, hlin_sub]
    abel
  rw [hAB]
  set m := act2x2 (wronskianInv2x2 1 * scale2x2 δ⁻¹) (z₁.2 - act2x2 (drift2x2 δ 1) z₀.2)
  have hsw : scale2x2 δ * wronskian2x2 r =
      mat2 (δ * logOscCos r) (δ * logOscSin r) (derivLogOscCos r) (derivLogOscSin r) := by
    rw [scale2x2_def, wronskian2x2_def, mat2_mul]
    ext i j
    have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp
  rw [hsw]
  ext <;> simp [drift2x2_def, act2x2_def, add_assoc]

/-- **Critical connecting trajectory**: for any $z_0, z_1 \in \mathbb{R} \times E \times E$ with
$t_0 \neq t_1$, `criticalTrajectory z₀ z₁` is an endpoint-connecting kinetic trajectory between
$z_0$ and $z_1$. -/
theorem isKineticTrajectoryBetween_criticalTrajectory {z₀ z₁ : ℝ × E × E} (ht : z₀.1 ≠ z₁.1) :
    IsKineticTrajectoryBetween z₀ z₁ (criticalTrajectory z₀ z₁) := by
  have hδ : z₁.1 - z₀.1 ≠ 0 := sub_ne_zero.mpr ht.symm
  set δ := z₁.1 - z₀.1
  set m := connectingControlParams z₀ z₁
  have hform : ∀ r, criticalTrajectory z₀ z₁ r =
      (z₀.1 + δ * r,
        z₀.2.1 + (δ * r) • z₀.2.2 + (δ * logOscCos r) • m.1 + (δ * logOscSin r) • m.2,
        z₀.2.2 + derivLogOscCos r • m.1 + derivLogOscSin r • m.2) :=
    criticalTrajectory_eq_newton_ansatz z₀ z₁
  have hIcc : Set.Icc (0 : ℝ) 1 ⊆ Set.Ici 0 := fun _ hr ↦ hr.1
  have hderiv_pos : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (criticalTrajectory z₀ z₁)
        (δ, δ • (z₀.2.2 + derivLogOscCos r • m.1 + derivLogOscSin r • m.2),
          secondDerivLogOscCos r • m.1 + secondDerivLogOscSin r • m.2) r := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have ht_d : HasDerivAt (fun s : ℝ ↦ z₀.1 + δ * s) δ r := by
      simpa using (hasDerivAt_id r).const_mul δ |>.const_add z₀.1
    have hx_d : HasDerivAt
        (fun s : ℝ ↦ z₀.2.1 + (δ * s) • z₀.2.2 + (δ * logOscCos s) • m.1 +
          (δ * logOscSin s) • m.2)
        (δ • (z₀.2.2 + derivLogOscCos r • m.1 + derivLogOscSin r • m.2)) r := by
      have hx1 : HasDerivAt (fun s : ℝ ↦ z₀.2.1 + (δ * s) • z₀.2.2) (δ • z₀.2.2) r := by
        simpa using (((hasDerivAt_id r).const_mul δ).smul_const z₀.2.2).const_add z₀.2.1
      have hx2 : HasDerivAt (fun s : ℝ ↦ (δ * logOscCos s) • m.1)
          ((δ * derivLogOscCos r) • m.1) r :=
        ((hasDerivAt_logOscCos hr0).const_mul δ).smul_const m.1
      have hx3 : HasDerivAt (fun s : ℝ ↦ (δ * logOscSin s) • m.2)
          ((δ * derivLogOscSin r) • m.2) r :=
        ((hasDerivAt_logOscSin hr0).const_mul δ).smul_const m.2
      convert (hx1.add hx2).add hx3 using 1
      simp [smul_add, mul_smul]
    have hv_d : HasDerivAt
        (fun s : ℝ ↦ z₀.2.2 + derivLogOscCos s • m.1 + derivLogOscSin s • m.2)
        (secondDerivLogOscCos r • m.1 + secondDerivLogOscSin r • m.2) r := by
      have hv1 : HasDerivAt (fun s : ℝ ↦ z₀.2.2 + derivLogOscCos s • m.1)
          (secondDerivLogOscCos r • m.1) r := by
        simpa using ((hasDerivAt_derivLogOscCos hr0).smul_const m.1).const_add z₀.2.2
      have hv2 : HasDerivAt (fun s : ℝ ↦ derivLogOscSin s • m.2)
          (secondDerivLogOscSin r • m.2) r :=
        (hasDerivAt_derivLogOscSin hr0).smul_const m.2
      exact hv1.add hv2
    have hfull := HasDerivAt.prodMk ht_d (HasDerivAt.prodMk hx_d hv_d)
    simpa [funext hform] using hfull
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [funext hform]
    have hc_t : ContinuousOn (fun s : ℝ ↦ z₀.1 + δ * s) (Set.Icc 0 1) :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    have hc_x : ContinuousOn
        (fun s : ℝ ↦ z₀.2.1 + (δ * s) • z₀.2.2 + (δ * logOscCos s) • m.1 +
          (δ * logOscSin s) • m.2) (Set.Icc 0 1) :=
      (((continuousOn_const.add
        ((continuousOn_const.mul continuousOn_id).smul continuousOn_const)).add
        ((continuousOn_const.mul (continuousOn_logOscCos.mono hIcc)).smul continuousOn_const)).add
        ((continuousOn_const.mul (continuousOn_logOscSin.mono hIcc)).smul continuousOn_const))
    have hc_v : ContinuousOn
        (fun s : ℝ ↦ z₀.2.2 + derivLogOscCos s • m.1 + derivLogOscSin s • m.2) (Set.Icc 0 1) :=
      ((continuousOn_const.add
        ((continuousOn_derivLogOscCos.mono hIcc).smul continuousOn_const)).add
        ((continuousOn_derivLogOscSin.mono hIcc).smul continuousOn_const))
    exact hc_t.prodMk (hc_x.prodMk hc_v)
  · intro r hr
    exact (hderiv_pos r hr).differentiableAt.differentiableWithinAt
  · simp [criticalTrajectory]
  · simp [criticalTrajectory, connectMatrixA2x2_one hδ, connectMatrixB2x2_one hδ, δ]
  · intro r hr
    have hd := hderiv_pos r hr
    have hdt : HasDerivAt (fun s ↦ (criticalTrajectory z₀ z₁ s).1) δ r :=
      (ContinuousLinearMap.fst ℝ ℝ (E × E)).hasFDerivAt.comp_hasDerivAt r hd
    have hdx : HasDerivAt (fun s ↦ (criticalTrajectory z₀ z₁ s).2.1)
        (δ • (z₀.2.2 + derivLogOscCos r • m.1 + derivLogOscSin r • m.2)) r :=
      ((ContinuousLinearMap.fst ℝ E E).comp
        (ContinuousLinearMap.snd ℝ ℝ (E × E))).hasFDerivAt.comp_hasDerivAt r hd
    rw [hdx.deriv, hdt.deriv, hform r]

/-- **Quantitative critical-trajectory estimates**: for $r > 0$, the velocity forcing, velocity
deviation, and sheared spatial deviation of `criticalTrajectory z₀ z₁` satisfy explicit
$r^{-1/2}$, $r^{1/2}$, and $r^{3/2}$ bounds in terms of `connectingControlParams z₀ z₁`. -/
theorem criticalTrajectory_bounds (z₀ z₁ : ℝ × E × E) {r : ℝ} (hr : 0 < r) :
    let m := connectingControlParams z₀ z₁
    let δ := z₁.1 - z₀.1
    ‖secondDerivLogOscCos r • m.1 + secondDerivLogOscSin r • m.2‖ ≤
        (9 / 4 : ℝ) * (‖m.1‖ + ‖m.2‖) * r ^ (-(1 : ℝ) / 2) ∧
      ‖(criticalTrajectory z₀ z₁ r).2.2 - z₀.2.2‖ ≤
        (5 / 2 : ℝ) * (‖m.1‖ + ‖m.2‖) * r ^ ((1 : ℝ) / 2) ∧
      ‖(criticalTrajectory z₀ z₁ r).2.1 - z₀.2.1 - (δ * r) • z₀.2.2‖ ≤
        |δ| * (‖m.1‖ + ‖m.2‖) * r ^ ((3 : ℝ) / 2) := by
  set m := connectingControlParams z₀ z₁
  set δ := z₁.1 - z₀.1
  have hform := criticalTrajectory_eq_newton_ansatz z₀ z₁ r
  refine ⟨?_, ?_, ?_⟩
  · calc ‖secondDerivLogOscCos r • m.1 + secondDerivLogOscSin r • m.2‖
        ≤ ‖secondDerivLogOscCos r • m.1‖ + ‖secondDerivLogOscSin r • m.2‖ := norm_add_le _ _
      _ = |secondDerivLogOscCos r| * ‖m.1‖ + |secondDerivLogOscSin r| * ‖m.2‖ := by
          simp [norm_smul]
      _ ≤ (9 / 4 : ℝ) * r ^ (-(1 : ℝ) / 2) * ‖m.1‖ +
            (9 / 4 : ℝ) * r ^ (-(1 : ℝ) / 2) * ‖m.2‖ := by
          gcongr
          · exact abs_secondDerivLogOscCos_le hr
          · exact abs_secondDerivLogOscSin_le hr
      _ = (9 / 4 : ℝ) * (‖m.1‖ + ‖m.2‖) * r ^ (-(1 : ℝ) / 2) := by ring
  · rw [hform]
    have hsub : z₀.2.2 + derivLogOscCos r • m.1 + derivLogOscSin r • m.2 - z₀.2.2 =
        derivLogOscCos r • m.1 + derivLogOscSin r • m.2 := by abel
    rw [hsub]
    calc ‖derivLogOscCos r • m.1 + derivLogOscSin r • m.2‖
        ≤ ‖derivLogOscCos r • m.1‖ + ‖derivLogOscSin r • m.2‖ := norm_add_le _ _
      _ = |derivLogOscCos r| * ‖m.1‖ + |derivLogOscSin r| * ‖m.2‖ := by simp [norm_smul]
      _ ≤ (5 / 2 : ℝ) * r ^ ((1 : ℝ) / 2) * ‖m.1‖ +
            (5 / 2 : ℝ) * r ^ ((1 : ℝ) / 2) * ‖m.2‖ := by
          gcongr
          · exact abs_derivLogOscCos_le hr.le
          · exact abs_derivLogOscSin_le hr.le
      _ = (5 / 2 : ℝ) * (‖m.1‖ + ‖m.2‖) * r ^ ((1 : ℝ) / 2) := by ring
  · rw [hform]
    have hsub : z₀.2.1 + (δ * r) • z₀.2.2 + (δ * logOscCos r) • m.1 +
        (δ * logOscSin r) • m.2 - z₀.2.1 - (δ * r) • z₀.2.2 =
        (δ * logOscCos r) • m.1 + (δ * logOscSin r) • m.2 := by abel
    rw [hsub]
    calc ‖(δ * logOscCos r) • m.1 + (δ * logOscSin r) • m.2‖
        ≤ ‖(δ * logOscCos r) • m.1‖ + ‖(δ * logOscSin r) • m.2‖ := norm_add_le _ _
      _ = |δ| * |logOscCos r| * ‖m.1‖ + |δ| * |logOscSin r| * ‖m.2‖ := by
          simp [norm_smul, mul_assoc]
      _ ≤ |δ| * r ^ ((3 : ℝ) / 2) * ‖m.1‖ + |δ| * r ^ ((3 : ℝ) / 2) * ‖m.2‖ := by
          gcongr
          · exact abs_logOscCos_le hr.le
          · exact abs_logOscSin_le hr.le
      _ = |δ| * (‖m.1‖ + ‖m.2‖) * r ^ ((3 : ℝ) / 2) := by ring

/-- Open-ended kinetic almost exponential map
$\gamma^{(m_0, m_1, m_2)}(r; (t, x, v)) = (t + m_0 r,
\mathcal{E}_{m_0}(r)(x, v) + \mathcal{D}_{m_0} \mathcal{W}(r) \mathcal{D}_{m_0}^{-1}(m_1, m_2))$.
-/
def almostExpMap (m₀ : ℝ) (m₁ m₂ : E) (r : ℝ) (z : ℝ × E × E) : ℝ × E × E :=
  let xv := act2x2 (drift2x2 m₀ r) z.2 + act2x2 (expMatrix2x2 m₀ r) (m₁, m₂)
  (z.1 + m₀ * r, xv.1, xv.2)

/-- Definitional unfolding of `almostExpMap`. -/
theorem almostExpMap_def (m₀ : ℝ) (m₁ m₂ : E) (r : ℝ) (z : ℝ × E × E) :
    almostExpMap m₀ m₁ m₂ r z =
      (z.1 + m₀ * r,
        (act2x2 (drift2x2 m₀ r) z.2 + act2x2 (expMatrix2x2 m₀ r) (m₁, m₂)).1,
        (act2x2 (drift2x2 m₀ r) z.2 + act2x2 (expMatrix2x2 m₀ r) (m₁, m₂)).2) := (rfl)

@[simp] theorem almostExpMap_zero_time (m₀ : ℝ) (m₁ m₂ : E) (z : ℝ × E × E) :
    almostExpMap m₀ m₁ m₂ 0 z = z := by
  have hw0 : wronskian2x2 0 = 0 := by simp [wronskian2x2_def]
  ext <;> simp [almostExpMap, drift2x2_def, expMatrix2x2_def, hw0, act2x2_def]

/-- Explicit coordinate expansion of `almostExpMap` for $m_0 \neq 0$. -/
theorem almostExpMap_coords {m₀ : ℝ} (hm₀ : m₀ ≠ 0) (m₁ m₂ : E) (r : ℝ) (z : ℝ × E × E) :
    almostExpMap m₀ m₁ m₂ r z =
      (z.1 + m₀ * r,
        z.2.1 + (m₀ * r) • z.2.2 + logOscCos r • m₁ + (m₀ * logOscSin r) • m₂,
        z.2.2 + (m₀⁻¹ * derivLogOscCos r) • m₁ + derivLogOscSin r • m₂) := by
  have hexp : expMatrix2x2 m₀ r =
      mat2 (logOscCos r) (m₀ * logOscSin r) (m₀⁻¹ * derivLogOscCos r) (derivLogOscSin r) := by
    rw [expMatrix2x2_def, scale2x2_def, wronskian2x2_def, scale2x2_def, mat2_mul, mat2_mul]
    have h00 : (m₀ * logOscCos r + 0 * derivLogOscCos r) * m₀⁻¹ +
        (m₀ * logOscSin r + 0 * derivLogOscSin r) * 0 = logOscCos r := by
      field_simp [hm₀]
      ring
    have h01 : (m₀ * logOscCos r + 0 * derivLogOscCos r) * 0 +
        (m₀ * logOscSin r + 0 * derivLogOscSin r) * 1 = m₀ * logOscSin r := by ring
    have h10 : (0 * logOscCos r + 1 * derivLogOscCos r) * m₀⁻¹ +
        (0 * logOscSin r + 1 * derivLogOscSin r) * 0 = m₀⁻¹ * derivLogOscCos r := by ring
    have h11 : (0 * logOscCos r + 1 * derivLogOscCos r) * 0 +
        (0 * logOscSin r + 1 * derivLogOscSin r) * 1 = derivLogOscSin r := by ring
    rw [h00, h01, h10, h11]
  ext <;> simp [almostExpMap, drift2x2_def, hexp, act2x2_def, add_assoc]

/-- **Kinetic relation for the almost-exponential map**: `almostExpMap` is an open-ended kinetic
trajectory satisfying $\dot{\gamma}_t^{\mathbf{m}}(r) = m_0$ and
$\dot{\gamma}_x^{\mathbf{m}}(r) = m_0 \cdot \gamma_v^{\mathbf{m}}(r)$ for all $r > 0$ and
$m_0 \neq 0$. -/
theorem almostExpMap_kinetic_relation {m₀ r : ℝ} (hm₀ : m₀ ≠ 0) (hr : 0 < r) (m₁ m₂ : E)
    (z : ℝ × E × E) :
    HasDerivAt (fun s ↦ almostExpMap m₀ m₁ m₂ s z)
      (m₀, m₀ • (almostExpMap m₀ m₁ m₂ r z).2.2,
        (m₀⁻¹ * secondDerivLogOscCos r) • m₁ + secondDerivLogOscSin r • m₂) r := by
  have hform : (fun s ↦ almostExpMap m₀ m₁ m₂ s z) = fun s ↦
      (z.1 + m₀ * s,
        z.2.1 + (m₀ * s) • z.2.2 + logOscCos s • m₁ + (m₀ * logOscSin s) • m₂,
        z.2.2 + (m₀⁻¹ * derivLogOscCos s) • m₁ + derivLogOscSin s • m₂) := by
    funext s
    exact almostExpMap_coords hm₀ m₁ m₂ s z
  have ht_d : HasDerivAt (fun s : ℝ ↦ z.1 + m₀ * s) m₀ r := by
    simpa using ((hasDerivAt_id r).const_mul m₀).const_add z.1
  have hx_d : HasDerivAt
      (fun s : ℝ ↦ z.2.1 + (m₀ * s) • z.2.2 + logOscCos s • m₁ + (m₀ * logOscSin s) • m₂)
      (m₀ • (z.2.2 + (m₀⁻¹ * derivLogOscCos r) • m₁ + derivLogOscSin r • m₂)) r := by
    have hx1 : HasDerivAt (fun s : ℝ ↦ z.2.1 + (m₀ * s) • z.2.2) (m₀ • z.2.2) r := by
      simpa using (((hasDerivAt_id r).const_mul m₀).smul_const z.2.2).const_add z.2.1
    have hx2 : HasDerivAt (fun s : ℝ ↦ logOscCos s • m₁) (derivLogOscCos r • m₁) r :=
      (hasDerivAt_logOscCos hr).smul_const m₁
    have hx3 : HasDerivAt (fun s : ℝ ↦ (m₀ * logOscSin s) • m₂)
        ((m₀ * derivLogOscSin r) • m₂) r :=
      ((hasDerivAt_logOscSin hr).const_mul m₀).smul_const m₂
    convert (hx1.add hx2).add hx3 using 1
    simp [smul_add, smul_smul, mul_inv_cancel_left₀ hm₀]
  have hv_d : HasDerivAt
      (fun s : ℝ ↦ z.2.2 + (m₀⁻¹ * derivLogOscCos s) • m₁ + derivLogOscSin s • m₂)
      ((m₀⁻¹ * secondDerivLogOscCos r) • m₁ + secondDerivLogOscSin r • m₂) r := by
    have hv1 : HasDerivAt (fun s : ℝ ↦ z.2.2 + (m₀⁻¹ * derivLogOscCos s) • m₁)
        ((m₀⁻¹ * secondDerivLogOscCos r) • m₁) r := by
      simpa using (((hasDerivAt_derivLogOscCos hr).const_mul m₀⁻¹).smul_const m₁).const_add z.2.2
    have hv2 : HasDerivAt (fun s : ℝ ↦ derivLogOscSin s • m₂)
        (secondDerivLogOscSin r • m₂) r :=
      (hasDerivAt_derivLogOscSin hr).smul_const m₂
    exact hv1.add hv2
  rw [almostExpMap_coords hm₀ m₁ m₂ r z]
  simpa [hform] using HasDerivAt.prodMk ht_d (HasDerivAt.prodMk hx_d hv_d)

/-- **Quantitative almost-exponential bounds**: $r^{-1/2}$, $r^{1/2}$, and $r^{3/2}$ displacement
and velocity-forcing bounds for `almostExpMap` for all $r > 0$ and $m_0 \neq 0$. -/
theorem almostExpMap_bounds {m₀ r : ℝ} (hm₀ : m₀ ≠ 0) (hr : 0 < r) (m₁ m₂ : E)
    (z : ℝ × E × E) :
    ‖(m₀⁻¹ * secondDerivLogOscCos r) • m₁ + secondDerivLogOscSin r • m₂‖ ≤
        (9 / 4 : ℝ) * (‖m₁‖ / |m₀| + ‖m₂‖) * r ^ (-(1 : ℝ) / 2) ∧
      ‖(almostExpMap m₀ m₁ m₂ r z).2.2 - z.2.2‖ ≤
        (5 / 2 : ℝ) * (‖m₁‖ / |m₀| + ‖m₂‖) * r ^ ((1 : ℝ) / 2) ∧
      ‖(almostExpMap m₀ m₁ m₂ r z).2.1 - z.2.1 - (m₀ * r) • z.2.2‖ ≤
        (‖m₁‖ + |m₀| * ‖m₂‖) * r ^ ((3 : ℝ) / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · calc ‖(m₀⁻¹ * secondDerivLogOscCos r) • m₁ + secondDerivLogOscSin r • m₂‖
        ≤ ‖(m₀⁻¹ * secondDerivLogOscCos r) • m₁‖ + ‖secondDerivLogOscSin r • m₂‖ :=
          norm_add_le _ _
      _ = |m₀|⁻¹ * |secondDerivLogOscCos r| * ‖m₁‖ + |secondDerivLogOscSin r| * ‖m₂‖ := by
          simp [norm_smul, mul_assoc]
      _ ≤ |m₀|⁻¹ * ((9 / 4 : ℝ) * r ^ (-(1 : ℝ) / 2)) * ‖m₁‖ +
            ((9 / 4 : ℝ) * r ^ (-(1 : ℝ) / 2)) * ‖m₂‖ := by
          gcongr
          · exact abs_secondDerivLogOscCos_le hr
          · exact abs_secondDerivLogOscSin_le hr
      _ = (9 / 4 : ℝ) * (‖m₁‖ / |m₀| + ‖m₂‖) * r ^ (-(1 : ℝ) / 2) := by
          rw [div_eq_mul_inv]
          ring
  · rw [almostExpMap_coords hm₀ m₁ m₂ r z]
    have hsub : z.2.2 + (m₀⁻¹ * derivLogOscCos r) • m₁ + derivLogOscSin r • m₂ - z.2.2 =
        (m₀⁻¹ * derivLogOscCos r) • m₁ + derivLogOscSin r • m₂ := by abel
    rw [hsub]
    calc ‖(m₀⁻¹ * derivLogOscCos r) • m₁ + derivLogOscSin r • m₂‖
        ≤ ‖(m₀⁻¹ * derivLogOscCos r) • m₁‖ + ‖derivLogOscSin r • m₂‖ := norm_add_le _ _
      _ = |m₀|⁻¹ * |derivLogOscCos r| * ‖m₁‖ + |derivLogOscSin r| * ‖m₂‖ := by
          simp [norm_smul, mul_assoc]
      _ ≤ |m₀|⁻¹ * ((5 / 2 : ℝ) * r ^ ((1 : ℝ) / 2)) * ‖m₁‖ +
            ((5 / 2 : ℝ) * r ^ ((1 : ℝ) / 2)) * ‖m₂‖ := by
          gcongr
          · exact abs_derivLogOscCos_le hr.le
          · exact abs_derivLogOscSin_le hr.le
      _ = (5 / 2 : ℝ) * (‖m₁‖ / |m₀| + ‖m₂‖) * r ^ ((1 : ℝ) / 2) := by
          rw [div_eq_mul_inv]
          ring
  · rw [almostExpMap_coords hm₀ m₁ m₂ r z]
    have hsub : z.2.1 + (m₀ * r) • z.2.2 + logOscCos r • m₁ + (m₀ * logOscSin r) • m₂ -
        z.2.1 - (m₀ * r) • z.2.2 = logOscCos r • m₁ + (m₀ * logOscSin r) • m₂ := by abel
    rw [hsub]
    calc ‖logOscCos r • m₁ + (m₀ * logOscSin r) • m₂‖
        ≤ ‖logOscCos r • m₁‖ + ‖(m₀ * logOscSin r) • m₂‖ := norm_add_le _ _
      _ = |logOscCos r| * ‖m₁‖ + |m₀| * |logOscSin r| * ‖m₂‖ := by
          simp [norm_smul, mul_assoc]
      _ ≤ r ^ ((3 : ℝ) / 2) * ‖m₁‖ + |m₀| * r ^ ((3 : ℝ) / 2) * ‖m₂‖ := by
          gcongr
          · exact abs_logOscCos_le hr.le
          · exact abs_logOscSin_le hr.le
      _ = (‖m₁‖ + |m₀| * ‖m₂‖) * r ^ ((3 : ℝ) / 2) := by ring

/-- Local kinetic mollification operator
$[S_r^\chi(f)](z) = \left(\int_{E \times E} \chi(m_1, m_2) \, \mathrm{d}(m_1, m_2)\right)^{-1}
\int_{E \times E} f(\gamma^{(m_0, m_1, m_2)}(r; z)) \chi(m_1, m_2) \, \mathrm{d}(m_1, m_2)$. -/
def kineticMollify [MeasureSpace E] (m₀ : ℝ) (χ : E × E → ℝ) (r : ℝ)
    (f : ℝ × E × E → ℝ) (z : ℝ × E × E) : ℝ :=
  (∫ m : E × E, χ m)⁻¹ * ∫ m : E × E, f (almostExpMap m₀ m.1 m.2 r z) * χ m

/-- Definitional unfolding of `kineticMollify`. -/
theorem kineticMollify_def [MeasureSpace E] (m₀ : ℝ) (χ : E × E → ℝ) (r : ℝ)
    (f : ℝ × E × E → ℝ) (z : ℝ × E × E) :
    kineticMollify m₀ χ r f z =
      (∫ m : E × E, χ m)⁻¹ * ∫ m : E × E, f (almostExpMap m₀ m.1 m.2 r z) * χ m := (rfl)

/-- Reproduction of constants $S_r^\chi(c) = c$ whenever $\int \chi \neq 0$. -/
theorem kineticMollify_const [MeasureSpace E] (m₀ : ℝ) {χ : E × E → ℝ}
    (hχ : ∫ m : E × E, χ m ≠ 0) (r c : ℝ) (z : ℝ × E × E) :
    kineticMollify m₀ χ r (fun _ ↦ c) z = c := by
  rw [kineticMollify_def, MeasureTheory.integral_const_mul]
  field_simp [hχ]

/-- Identity at zero artificial time $S_0^\chi(f)(z) = f(z)$ whenever $\int \chi \neq 0$. -/
theorem kineticMollify_zero_time [MeasureSpace E] (m₀ : ℝ) {χ : E × E → ℝ}
    (hχ : ∫ m : E × E, χ m ≠ 0) (f : ℝ × E × E → ℝ) (z : ℝ × E × E) :
    kineticMollify m₀ χ 0 f z = f z := by
  simp only [kineticMollify_def, almostExpMap_zero_time]
  rw [MeasureTheory.integral_const_mul]
  field_simp [hχ]

/-- Pointwise $L^\infty$ contraction $|S_r^\chi(f)(z)| \le B$ for nonnegative integrable kernels
$\chi \ge 0$ with $\int \chi > 0$. -/
theorem abs_kineticMollify_le [MeasureSpace E] (m₀ : ℝ) {χ : E × E → ℝ}
    (hχ_int : Integrable χ) (hχ_nonneg : ∀ m, 0 ≤ χ m) (hχ_pos : 0 < ∫ m : E × E, χ m)
    (r : ℝ) {f : ℝ × E × E → ℝ} {B : ℝ} (hB : ∀ w, |f w| ≤ B) (z : ℝ × E × E)
    (hf_meas : AEStronglyMeasurable (fun m : E × E ↦ f (almostExpMap m₀ m.1 m.2 r z)) volume) :
    |kineticMollify m₀ χ r f z| ≤ B := by
  have hint_prod : Integrable (fun m : E × E ↦ f (almostExpMap m₀ m.1 m.2 r z) * χ m) := by
    refine (hχ_int.const_mul B).mono' (hf_meas.mul hχ_int.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_nonneg m)]
    exact mul_le_mul_of_nonneg_right (hB _) (hχ_nonneg m)
  rw [kineticMollify_def, abs_mul, abs_inv, abs_of_pos hχ_pos]
  have hnorm_int : |∫ m : E × E, f (almostExpMap m₀ m.1 m.2 r z) * χ m| ≤
      ∫ m : E × E, ‖f (almostExpMap m₀ m.1 m.2 r z) * χ m‖ := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun m : E × E ↦ f (almostExpMap m₀ m.1 m.2 r z) * χ m)
  calc (∫ m : E × E, χ m)⁻¹ * |∫ m : E × E, f (almostExpMap m₀ m.1 m.2 r z) * χ m|
      ≤ (∫ m : E × E, χ m)⁻¹ * ∫ m : E × E, ‖f (almostExpMap m₀ m.1 m.2 r z) * χ m‖ :=
        mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr hχ_pos.le)
    _ ≤ (∫ m : E × E, χ m)⁻¹ * ∫ m : E × E, B * χ m := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hχ_pos.le)
        refine MeasureTheory.integral_mono hint_prod.norm (hχ_int.const_mul B) fun m ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_nonneg m)]
        exact mul_le_mul_of_nonneg_right (hB _) (hχ_nonneg m)
    _ = B := by
        rw [MeasureTheory.integral_const_mul]
        field_simp [hχ_pos.ne']

end TrajectoriesAndMollifier

section EuclideanAlmostExpVolume

private lemma det_act2x2LinearMap_euclidean (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearMap.det (act2x2LinearMap (EuclideanSpace ℝ (Fin n)) M) = Matrix.det M ^ n := by
  let b := Module.Basis.prod (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b (act2x2LinearMap (EuclideanSpace ℝ (Fin n)) M) =
      blockLift2x2 n M := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [b, LinearMap.toMatrix_apply, act2x2LinearMap_apply, act2x2_def, blockLift2x2_def,
        EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, Matrix.one_apply]
  rw [← LinearMap.det_toMatrix b, hmat, det_blockLift2x2]

private def almostExpInverse {n : ℕ} (r : ℝ) (z w : KineticPhaseSpace n) :
    KineticPhaseSpace n :=
  let m₀ := (w.1 - z.1) * r⁻¹
  let mv := act2x2 (expMatrixInv2x2 m₀ r) (w.2 - act2x2 (drift2x2 m₀ r) z.2)
  (m₀, mv.1, mv.2)

private lemma continuous_act2x2_euclidean {n : ℕ} {α : Type*} [TopologicalSpace α]
    {F : α → Matrix (Fin 2) (Fin 2) ℝ}
    {g : α → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (h00 : Continuous fun a ↦ F a 0 0) (h01 : Continuous fun a ↦ F a 0 1)
    (h10 : Continuous fun a ↦ F a 1 0) (h11 : Continuous fun a ↦ F a 1 1)
    (hg : Continuous g) :
    Continuous fun a ↦ act2x2 (F a) (g a) := by
  have heq : (fun a ↦ act2x2 (F a) (g a)) =
      fun a ↦ (F a 0 0 • (g a).1 + F a 0 1 • (g a).2,
        F a 1 0 • (g a).1 + F a 1 1 • (g a).2) :=
    funext fun a ↦ act2x2_def (F a) (g a)
  rw [heq]
  exact ((h00.smul (continuous_fst.comp hg)).add (h01.smul (continuous_snd.comp hg))).prodMk
    ((h10.smul (continuous_fst.comp hg)).add (h11.smul (continuous_snd.comp hg)))

/-- **Homogeneous volume scaling of the almost-exponential map**:
$|\{\gamma^{\mathbf{m}}(r; z) : \mathbf{m} \in M\}| = r^{1 + 2n} |M|$ for every $r > 0$,
basepoint $z \in \mathbb{R} \times \mathbb{R}^n \times \mathbb{R}^n$, and measurable subset
$M \subseteq \mathbb{R} \times \mathbb{R}^n \times \mathbb{R}^n$. -/
theorem volume_image_almostExpMap {n : ℕ} {r : ℝ} (hr : 0 < r) (z : KineticPhaseSpace n)
    {M : Set (KineticPhaseSpace n)} (hM : MeasurableSet M) :
    volume ((fun m : KineticPhaseSpace n ↦ almostExpMap m.1 m.2.1 m.2.2 r z) '' M) =
      ENNReal.ofReal (r ^ (1 + 2 * n)) * volume M := by
  have hEE : (volume : Measure
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure volume volume
  let Φ : KineticPhaseSpace n → KineticPhaseSpace n :=
    fun m ↦ almostExpMap m.1 m.2.1 m.2.2 r z
  let Ψ : KineticPhaseSpace n → KineticPhaseSpace n := almostExpInverse r z
  have hΨ_meas : Measurable Ψ := by
    have hm₀ : Continuous fun w : KineticPhaseSpace n ↦ (w.1 - z.1) * r⁻¹ :=
      (continuous_fst.sub continuous_const).mul continuous_const
    have h_inv_entries : ∀ i j : Fin 2,
        Measurable fun w : KineticPhaseSpace n ↦ expMatrixInv2x2 ((w.1 - z.1) * r⁻¹) r i j := by
      intro i j
      have hi : i = 0 ∨ i = 1 := by omega
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        simp only [expMatrixInv2x2_def, scale2x2_def, wronskianInv2x2_def, mat2_mul, mat2_00,
          mat2_01, mat2_10, mat2_11, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]
      · exact (hm₀.measurable.mul measurable_const).mul hm₀.measurable.inv
      · exact hm₀.measurable.mul measurable_const
      · exact measurable_const.mul hm₀.measurable.inv
      · exact measurable_const
    have hd_cont : Continuous fun w : KineticPhaseSpace n ↦
        w.2 - act2x2 (drift2x2 ((w.1 - z.1) * r⁻¹) r) z.2 := by
      refine continuous_snd.sub ?_
      refine continuous_act2x2_euclidean ?_ ?_ ?_ ?_ continuous_const
      · simp only [drift2x2_def, mat2_00]; exact continuous_const
      · simp only [drift2x2_def, mat2_01]; exact hm₀.mul continuous_const
      · simp only [drift2x2_def, mat2_10]; exact continuous_const
      · simp only [drift2x2_def, mat2_11]; exact continuous_const
    have hΨ_eq : Ψ = fun w : KineticPhaseSpace n ↦
        let m₀ := (w.1 - z.1) * r⁻¹
        let d := w.2 - act2x2 (drift2x2 m₀ r) z.2
        (m₀, expMatrixInv2x2 m₀ r 0 0 • d.1 + expMatrixInv2x2 m₀ r 0 1 • d.2,
          expMatrixInv2x2 m₀ r 1 0 • d.1 + expMatrixInv2x2 m₀ r 1 1 • d.2) := by
      funext w
      simp only [Ψ, almostExpInverse, act2x2_def]
    rw [hΨ_eq]
    refine hm₀.measurable.prodMk ?_
    refine (((h_inv_entries 0 0).smul (continuous_fst.comp hd_cont).measurable).add
      ((h_inv_entries 0 1).smul (continuous_snd.comp hd_cont).measurable)).prodMk
      (((h_inv_entries 1 0).smul (continuous_fst.comp hd_cont).measurable).add
        ((h_inv_entries 1 1).smul (continuous_snd.comp hd_cont).measurable))
  let U_out : Set (KineticPhaseSpace n) := {w | w.1 ≠ z.1}
  have hU_out_open : IsOpen U_out := isOpen_ne.preimage continuous_fst
  have hnull_slice : ∀ c : ℝ, volume ({w : KineticPhaseSpace n | w.1 = c}) = 0 := by
    intro c
    have heq : {w : KineticPhaseSpace n | w.1 = c} = ({c} : Set ℝ) ×ˢ Set.univ := by
      ext w
      simp
    rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have himg_eq : Φ '' M ∩ U_out = U_out ∩ Ψ ⁻¹' (M ∩ {m | m.1 ≠ 0}) := by
    ext w
    constructor
    · rintro ⟨⟨m, hmM, rfl⟩, hwU⟩
      have hm0 : m.1 ≠ 0 := by
        intro h0
        apply hwU
        simp [Φ, almostExpMap, h0]
      refine ⟨hwU, ?_⟩
      have hleft : Ψ (Φ m) = m := by
        dsimp only [Ψ, Φ, almostExpInverse, almostExpMap]
        have ht : (z.1 + m.1 * r - z.1) * r⁻¹ = m.1 := by
          field_simp [hr.ne']
          ring
        have hmv : act2x2 (expMatrixInv2x2 m.1 r)
            (act2x2 (drift2x2 m.1 r) z.2 + act2x2 (expMatrix2x2 m.1 r) m.2 -
              act2x2 (drift2x2 m.1 r) z.2) = m.2 := by
          rw [add_sub_cancel_left, ← act2x2_mul, expMatrixInv2x2_mul hm0 hr, act2x2_one]
        rw [ht]
        have hpair : ((act2x2 (drift2x2 m.1 r) z.2 + act2x2 (expMatrix2x2 m.1 r) m.2).1,
            (act2x2 (drift2x2 m.1 r) z.2 + act2x2 (expMatrix2x2 m.1 r) m.2).2) =
            act2x2 (drift2x2 m.1 r) z.2 + act2x2 (expMatrix2x2 m.1 r) m.2 := rfl
        rw [hpair, hmv]
      change Ψ (Φ m) ∈ M ∩ {m | m.1 ≠ 0}
      rw [hleft]
      exact ⟨hmM, hm0⟩
    · rintro ⟨hwU, hwM, hΨ0⟩
      refine ⟨⟨Ψ w, hwM, ?_⟩, hwU⟩
      dsimp only [Ψ, Φ, almostExpInverse, almostExpMap]
      set m₀ := (w.1 - z.1) * r⁻¹
      have hm₀_ne : m₀ ≠ 0 := hΨ0
      have ht : z.1 + m₀ * r = w.1 := by
        dsimp only [m₀]
        field_simp [hr.ne']
        ring
      have hmv : act2x2 (drift2x2 m₀ r) z.2 +
          act2x2 (expMatrix2x2 m₀ r)
            (act2x2 (expMatrixInv2x2 m₀ r) (w.2 - act2x2 (drift2x2 m₀ r) z.2)) = w.2 := by
        rw [← act2x2_mul, expMatrix2x2_mul_inv hm₀_ne hr, act2x2_one, add_sub_cancel]
      rw [ht]
      have hpair : ((act2x2 (expMatrixInv2x2 m₀ r) (w.2 - act2x2 (drift2x2 m₀ r) z.2)).1,
          (act2x2 (expMatrixInv2x2 m₀ r) (w.2 - act2x2 (drift2x2 m₀ r) z.2)).2) =
          act2x2 (expMatrixInv2x2 m₀ r) (w.2 - act2x2 (drift2x2 m₀ r) z.2) := rfl
      rw [hpair, hmv]
  have hm_inter : MeasurableSet (Φ '' M ∩ U_out) := by
    rw [himg_eq]
    exact hU_out_open.measurableSet.inter
      (hΨ_meas (hM.inter ((isOpen_ne.preimage continuous_fst).measurableSet)))
  have hvol_split : volume (Φ '' M) = volume (Φ '' M ∩ U_out) := by
    have hunion : Φ '' M = (Φ '' M ∩ U_out) ∪ (Φ '' M ∩ {w | w.1 = z.1}) := by
      ext w
      by_cases hw : w.1 = z.1 <;> simp [U_out, hw]
    have hnull_rem : volume (Φ '' M ∩ {w | w.1 = z.1}) = 0 :=
      measure_mono_null Set.inter_subset_right (hnull_slice z.1)
    have hle1 : volume (Φ '' M) ≤ volume (Φ '' M ∩ U_out) :=
      calc volume (Φ '' M)
          = volume ((Φ '' M ∩ U_out) ∪ (Φ '' M ∩ {w | w.1 = z.1})) := congrArg volume hunion
        _ ≤ volume (Φ '' M ∩ U_out) + volume (Φ '' M ∩ {w | w.1 = z.1}) := measure_union_le _ _
        _ = volume (Φ '' M ∩ U_out) := by simp [hnull_rem]
    exact le_antisymm hle1 (measure_mono Set.inter_subset_left)
  rw [hvol_split, Measure.volume_eq_prod, Measure.prod_apply hm_inter]
  have hslice_ae : ∀ᵐ t' : ℝ ∂volume,
      volume ((Prod.mk t') ⁻¹' (Φ '' M ∩ U_out)) =
        ENNReal.ofReal (r ^ (2 * n)) *
          volume ((Prod.mk ((t' - z.1) * r⁻¹)) ⁻¹' M) := by
    have hne_ae : ∀ᵐ t' : ℝ ∂volume, t' ≠ z.1 := by
      rw [ae_iff]
      simp
    filter_upwards [hne_ae] with t' ht'
    set m₀ := (t' - z.1) * r⁻¹
    have hm₀ : m₀ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ht') (inv_ne_zero hr.ne')
    let L_aff : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ]
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      (act2x2LinearMap (EuclideanSpace ℝ (Fin n)) (expMatrix2x2 m₀ r)).toAffineMap +
        AffineMap.const ℝ _ (act2x2 (drift2x2 m₀ r) z.2)
    have hlin : L_aff.linear = act2x2LinearMap (EuclideanSpace ℝ (Fin n)) (expMatrix2x2 m₀ r) := by
      simp [L_aff]
    have hL_apply : ∀ mv, L_aff mv =
        act2x2 (expMatrix2x2 m₀ r) mv + act2x2 (drift2x2 m₀ r) z.2 := by
      intro mv
      change act2x2LinearMap (EuclideanSpace ℝ (Fin n)) (expMatrix2x2 m₀ r) mv +
        act2x2 (drift2x2 m₀ r) z.2 = _
      rw [act2x2LinearMap_apply]
    have hslice_set : (Prod.mk t') ⁻¹' (Φ '' M ∩ U_out) = L_aff '' ((Prod.mk m₀) ⁻¹' M) := by
      ext xv
      rw [himg_eq]
      constructor
      · intro h
        rcases h with ⟨_, hmM, _⟩
        refine ⟨(Ψ (t', xv)).2, hmM, ?_⟩
        rw [hL_apply]
        dsimp only [Ψ, almostExpInverse]
        have hpair : ((act2x2 (expMatrixInv2x2 m₀ r) (xv - act2x2 (drift2x2 m₀ r) z.2)).1,
            (act2x2 (expMatrixInv2x2 m₀ r) (xv - act2x2 (drift2x2 m₀ r) z.2)).2) =
            act2x2 (expMatrixInv2x2 m₀ r) (xv - act2x2 (drift2x2 m₀ r) z.2) := rfl
        rw [hpair, ← act2x2_mul, expMatrix2x2_mul_inv hm₀ hr, act2x2_one, sub_add_cancel]
      · rintro ⟨mv, hmv, rfl⟩
        refine ⟨ht', ?_, hm₀⟩
        have hΨ_inv : Ψ (t', L_aff mv) = (m₀, mv) := by
          rw [hL_apply]
          dsimp only [Ψ, almostExpInverse]
          have hsub : act2x2 (expMatrix2x2 m₀ r) mv + act2x2 (drift2x2 m₀ r) z.2 -
              act2x2 (drift2x2 m₀ r) z.2 = act2x2 (expMatrix2x2 m₀ r) mv :=
            add_sub_cancel_right _ _
          rw [hsub]
          have hpair : ((act2x2 (expMatrixInv2x2 m₀ r) (act2x2 (expMatrix2x2 m₀ r) mv)).1,
              (act2x2 (expMatrixInv2x2 m₀ r) (act2x2 (expMatrix2x2 m₀ r) mv)).2) =
              act2x2 (expMatrixInv2x2 m₀ r) (act2x2 (expMatrix2x2 m₀ r) mv) := rfl
          rw [hpair, ← act2x2_mul, expMatrixInv2x2_mul hm₀ hr, act2x2_one]
        change Ψ (t', L_aff mv) ∈ M
        rw [hΨ_inv]
        exact hmv
    have hdet : LinearMap.det L_aff.linear = r ^ (2 * n) := by
      rw [hlin, det_act2x2LinearMap_euclidean, ← det_blockLift2x2, det_expMatrixBlock n hm₀ hr.le]
    rw [hslice_set, @Measure.addHaar_image_affineMap _ _ _ _ _ _ volume hEE L_aff, hdet,
      abs_of_nonneg (pow_nonneg hr.le _)]
  rw [lintegral_congr_ae hslice_ae]
  have hm_slice : Measurable fun s : ℝ ↦ volume ((Prod.mk s) ⁻¹' M) :=
    measurable_measure_prodMk_left hM
  have hm_comp : Measurable fun a : ℝ ↦ volume ((Prod.mk ((a - z.1) * r⁻¹)) ⁻¹' M) :=
    hm_slice.comp ((measurable_sub_const z.1).mul_const r⁻¹)
  rw [lintegral_const_mul _ hm_comp]
  have h1d : (∫⁻ t' : ℝ, volume ((Prod.mk ((t' - z.1) * r⁻¹)) ⁻¹' M)) =
      ENNReal.ofReal r * ∫⁻ s : ℝ, volume ((Prod.mk s) ⁻¹' M) := by
    have hshift : (∫⁻ t' : ℝ, volume ((Prod.mk ((t' - z.1) * r⁻¹)) ⁻¹' M)) =
        ∫⁻ u : ℝ, volume ((Prod.mk (r⁻¹ • u)) ⁻¹' M) := by
      have hmp := measurePreserving_sub_right (volume : Measure ℝ) z.1
      simpa [smul_eq_mul, mul_comm] using
        hmp.lintegral_comp (hm_slice.comp (measurable_mul_const r⁻¹))
    rw [hshift]
    have hmap := Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero hr.ne')
    have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    rw [← lintegral_map hm_slice (measurable_const_smul r⁻¹), hmap, hfin, pow_one, inv_inv,
      abs_of_pos hr, lintegral_smul_measure, smul_eq_mul]
  have hpow_eq : r ^ (2 * n) * r = r ^ (1 + 2 * n) := by rw [← pow_succ, add_comm]
  rw [h1d, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le _), hpow_eq,
    Measure.volume_eq_prod, Measure.prod_apply hM]

end EuclideanAlmostExpVolume

end KineticGeometry
