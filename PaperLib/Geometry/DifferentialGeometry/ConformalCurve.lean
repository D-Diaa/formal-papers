module

public import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Arc-Length Differentiation and Conformal Invariants of Space Curves

This module defines differentiation with respect to arc length for functions along parametrized
curves in real inner product spaces and develops the Euclidean differential-geometric formulation
of the conformal invariants of space curves in `EuclideanSpace ℝ (Fin 3)` ($\mathbb{R}^3$):

1. **Arc-length derivative**: `InnerProductGeometry.curveArcDeriv` defines
   $D_s f(t) = \|\gamma'(t)\|^{-1} f'(t)$ along a curve $\gamma : \mathbb{R} \to E$, together
   with constant, unit-speed, congruence, rigid-motion, and positive-dilation transformation
   rules.
2. **Conformal invariants of space curves**: we define the conformal arc-length density
   `InnerProductGeometry.conformalArcLengthDensity` ($\nu_\gamma$), conformal arc-length factor
   `InnerProductGeometry.conformalArcLengthFactor` ($\sqrt{\nu_\gamma}$), conformal length
   `InnerProductGeometry.conformalLength`, conformal curvature
   `InnerProductGeometry.conformalCurvature` ($Q_\gamma$), and conformal torsion
   `InnerProductGeometry.conformalTorsion` ($T_\gamma$).
3. **Proper rigid-motion and dilation invariance**: $\nu_\gamma$, conformal length, $Q_\gamma$,
   and $T_\gamma$ are invariant under orientation-preserving Euclidean rigid motions
   $x \mapsto \rho(x) + c$ ($\det \rho = 1$), while positive dilations $x \mapsto a x$ ($a > 0$)
   scale $\kappa_\gamma$ and $\tau_\gamma$ by $a^{-1}$, scale $\nu_\gamma$ by $a^{-2}$, and leave
   conformal length, $Q_\gamma$, and $T_\gamma$ invariant.
4. **Degeneracy and circular helices**: curves of constant curvature and vanishing torsion have
   vanishing conformal arc-length density and conformal length, and the circular helix
   `InnerProductGeometry.circularHelix` yields closed-form evaluations of $\nu_\gamma$,
   conformal length, $Q_\gamma$, and $T_\gamma$.

## Main declarations

- `InnerProductGeometry.curveArcDeriv`: arc-length derivative of a function along a curve.
- `InnerProductGeometry.conformalArcLengthDensity`,
  `InnerProductGeometry.conformalArcLengthFactor`, `InnerProductGeometry.conformalLength`,
  `InnerProductGeometry.conformalCurvature`, `InnerProductGeometry.conformalTorsion`: conformal
  invariants of space curves in $\mathbb{R}^3$.
- `InnerProductGeometry.conformalArcLengthDensity_rigidMotion_of_det_one`,
  `InnerProductGeometry.conformalLength_rigidMotion_of_det_one`,
  `InnerProductGeometry.conformalCurvature_rigidMotion_of_det_one`,
  `InnerProductGeometry.conformalTorsion_rigidMotion_of_det_one`: proper rigid-motion
  invariance.
- `InnerProductGeometry.frenetCurvature_smul`, `InnerProductGeometry.frenetTorsion_smul`,
  `InnerProductGeometry.conformalArcLengthDensity_smul`,
  `InnerProductGeometry.conformalLength_smul`, `InnerProductGeometry.conformalCurvature_smul`,
  `InnerProductGeometry.conformalTorsion_smul`: positive dilation scaling and invariance.
- `InnerProductGeometry.conformalArcLengthDensity_eq_zero_of_const_curvature_zero_torsion`,
  `InnerProductGeometry.conformalLength_eq_zero_of_const_curvature_zero_torsion`,
  `InnerProductGeometry.conformalArcLengthDensity_circularHelix`,
  `InnerProductGeometry.conformalLength_circularHelix`,
  `InnerProductGeometry.conformalCurvature_circularHelix`,
  `InnerProductGeometry.conformalTorsion_circularHelix`: degeneracy and circular helix formulas.

## Source correspondence

- `\label{sec:conformal-curve}`: `InnerProductGeometry.curveArcDeriv`,
  `InnerProductGeometry.conformalArcLengthDensity`,
  `InnerProductGeometry.conformalArcLengthFactor`, `InnerProductGeometry.conformalLength`,
  `InnerProductGeometry.conformalCurvature`, `InnerProductGeometry.conformalTorsion`
- `\label{def:conformal-curve-arc-deriv}`: `InnerProductGeometry.curveArcDeriv`,
  `InnerProductGeometry.curveArcDeriv_def`
- `\label{prop:conformal-curve-arc-deriv-props}`:
  `InnerProductGeometry.curveArcDeriv_const`, `InnerProductGeometry.curveArcDeriv_const_curve`,
  `InnerProductGeometry.curveArcDeriv_of_unitSpeed`,
  `InnerProductGeometry.curveArcDeriv_congr_of_eventuallyEq`,
  `InnerProductGeometry.curveArcDeriv_rigidMotion`, `InnerProductGeometry.curveArcDeriv_smul`,
  `InnerProductGeometry.curveArcDeriv_smul_fun`, `InnerProductGeometry.curveArcDeriv_const_mul`,
  `InnerProductGeometry.curveArcDeriv_const_on_Ioo`
- `\label{def:conformal-curve-invariants}`:
  `InnerProductGeometry.conformalArcLengthDensity`,
  `InnerProductGeometry.conformalArcLengthDensity_def`,
  `InnerProductGeometry.conformalArcLengthFactor`,
  `InnerProductGeometry.conformalArcLengthFactor_def`,
  `InnerProductGeometry.conformalLength`, `InnerProductGeometry.conformalLength_def`,
  `InnerProductGeometry.conformalCurvature`, `InnerProductGeometry.conformalCurvature_def`,
  `InnerProductGeometry.conformalTorsion`, `InnerProductGeometry.conformalTorsion_def`
- `\label{prop:conformal-curve-invariants-basic}`:
  `InnerProductGeometry.conformalArcLengthDensity_const`,
  `InnerProductGeometry.conformalArcLengthDensity_nonneg`,
  `InnerProductGeometry.conformalArcLengthDensity_eq_zero_iff`,
  `InnerProductGeometry.conformalArcLengthFactor_const`,
  `InnerProductGeometry.conformalArcLengthFactor_nonneg`,
  `InnerProductGeometry.conformalLength_const`,
  `InnerProductGeometry.conformalLength_nonneg`,
  `InnerProductGeometry.conformalCurvature_const`,
  `InnerProductGeometry.conformalTorsion_const`
- `\label{thm:conformal-curve-rigid-motion}`:
  `InnerProductGeometry.conformalArcLengthDensity_rigidMotion_of_det_one`,
  `InnerProductGeometry.conformalArcLengthFactor_rigidMotion_of_det_one`,
  `InnerProductGeometry.conformalLength_rigidMotion_of_det_one`,
  `InnerProductGeometry.conformalCurvature_rigidMotion_of_det_one`,
  `InnerProductGeometry.conformalTorsion_rigidMotion_of_det_one`
- `\label{thm:conformal-curve-dilation}`:
  `InnerProductGeometry.frenetCurvature_smul`,
  `InnerProductGeometry.frenetTorsion_smul`,
  `InnerProductGeometry.conformalArcLengthDensity_smul`,
  `InnerProductGeometry.conformalArcLengthFactor_smul`,
  `InnerProductGeometry.conformalLength_smul`,
  `InnerProductGeometry.conformalCurvature_smul`,
  `InnerProductGeometry.conformalTorsion_smul`
- `\label{prop:conformal-curve-degeneracy-helix}`:
  `InnerProductGeometry.conformalArcLengthDensity_eq_zero_of_const_curvature_zero_torsion`,
  `InnerProductGeometry.conformalLength_eq_zero_of_const_curvature_zero_torsion`,
  `InnerProductGeometry.conformalArcLengthDensity_circularHelix`,
  `InnerProductGeometry.conformalArcLengthDensity_circularHelix_zero`,
  `InnerProductGeometry.conformalArcLengthFactor_circularHelix`,
  `InnerProductGeometry.conformalLength_circularHelix`,
  `InnerProductGeometry.conformalLength_circularHelix_zero`,
  `InnerProductGeometry.conformalCurvature_circularHelix`,
  `InnerProductGeometry.conformalTorsion_circularHelix`
-/

public section

open Filter MeasureTheory Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace InnerProductGeometry

private lemma deriv_const_smul_uncond {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) (f : ℝ → F) (t : ℝ) :
    deriv (fun s ↦ c • f s) t = c • deriv f t := by
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hf : DifferentiableAt ℝ f t
    · exact (hf.hasDerivAt.const_smul c).deriv
    · have hnot : ¬ DifferentiableAt ℝ (fun s ↦ c • f s) t := by
        intro h
        apply hf
        have heq : f = fun s ↦ c⁻¹ • (c • f s) := funext fun s ↦ (inv_smul_smul₀ hc (f s)).symm
        rw [heq]
        exact h.const_smul c⁻¹
      simp [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnot]

private lemma ae_mem_Ioo_of_uIoc {a b : ℝ} :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc a b → t ∈ Ioo (min a b) (max a b) := by
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ max a b := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with t ht_ne ht_mem
  exact ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht_ne⟩

section ArcLengthDerivative

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The arc-length derivative $D_s f(t) = \|\gamma'(t)\|^{-1} f'(t)$ of a function
$f : \mathbb{R} \to F$ along a curve $\gamma : \mathbb{R} \to E$ at parameter $t \in \mathbb{R}$
(equal to $0$ when $\gamma'(t) = 0$ or $f$ is not differentiable at $t$). -/
noncomputable def curveArcDeriv (f : ℝ → F) (γ : ℝ → E) (t : ℝ) : F :=
  ‖deriv γ t‖⁻¹ • deriv f t

/-- Definitional unfolding of `InnerProductGeometry.curveArcDeriv`. -/
lemma curveArcDeriv_def (f : ℝ → F) (γ : ℝ → E) (t : ℝ) :
    curveArcDeriv f γ t = ‖deriv γ t‖⁻¹ • deriv f t := by rfl

/-- The arc-length derivative of a constant function vanishes at every parameter. -/
@[simp]
theorem curveArcDeriv_const (y : F) (γ : ℝ → E) (t : ℝ) :
    curveArcDeriv (fun _ ↦ y) γ t = 0 := by simp [curveArcDeriv_def]

/-- The arc-length derivative along a constant curve vanishes at every parameter. -/
@[simp]
theorem curveArcDeriv_const_curve (f : ℝ → F) (x : E) (t : ℝ) :
    curveArcDeriv f (fun _ ↦ x) t = 0 := by simp [curveArcDeriv_def]

/-- Along a curve with unit speed at $t$ ($\|\gamma'(t)\| = 1$), the arc-length derivative agrees
with the ordinary derivative $f'(t)$. -/
theorem curveArcDeriv_of_unitSpeed {f : ℝ → F} {γ : ℝ → E} {t : ℝ} (hunit : ‖deriv γ t‖ = 1) :
    curveArcDeriv f γ t = deriv f t := by rw [curveArcDeriv_def, hunit, inv_one, one_smul]

/-- If $f_1 = f_2$ and $\gamma_1 = \gamma_2$ on a neighborhood of $t$, then their arc-length
derivatives at $t$ agree. -/
theorem curveArcDeriv_congr_of_eventuallyEq {f₁ f₂ : ℝ → F} {γ₁ γ₂ : ℝ → E} {t : ℝ}
    (hf : f₁ =ᶠ[nhds t] f₂) (hγ : γ₁ =ᶠ[nhds t] γ₂) :
    curveArcDeriv f₁ γ₁ t = curveArcDeriv f₂ γ₂ t := by
  rw [curveArcDeriv_def, curveArcDeriv_def, hf.deriv_eq, hγ.deriv_eq]

/-- Scaling the differentiated function by $c \in \mathbb{R}$ scales its arc-length derivative
by $c$. -/
theorem curveArcDeriv_smul_fun (c : ℝ) (f : ℝ → F) (γ : ℝ → E) (t : ℝ) :
    curveArcDeriv (fun s ↦ c • f s) γ t = c • curveArcDeriv f γ t := by
  rw [curveArcDeriv_def, curveArcDeriv_def, deriv_const_smul_uncond, smul_comm]

/-- Scaling a real-valued function by $c \in \mathbb{R}$ scales its arc-length derivative by
$c$. -/
theorem curveArcDeriv_const_mul (c : ℝ) (f : ℝ → ℝ) (γ : ℝ → E) (t : ℝ) :
    curveArcDeriv (fun s ↦ c * f s) γ t = c * curveArcDeriv f γ t :=
  curveArcDeriv_smul_fun c f γ t

/-- Ambient rigid motions $x \mapsto Q(x) + b$ (with $Q : E \to_{\mathrm{li}} E'$ a linear
isometry) preserve the arc-length derivative of any function $f : \mathbb{R} \to F$ at every
point where $\gamma$ is differentiable. -/
theorem curveArcDeriv_rigidMotion {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    {f : ℝ → F} {γ : ℝ → E} {t : ℝ} (Q : E →ₗᵢ[ℝ] E') (b : E')
    (hγ : DifferentiableAt ℝ γ t) :
    curveArcDeriv f (fun s ↦ Q (γ s) + b) t = curveArcDeriv f γ t := by
  have hd : deriv (fun s ↦ Q (γ s) + b) t = Q (deriv γ t) :=
    ((Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).add_const b).deriv
  rw [curveArcDeriv_def, curveArcDeriv_def, hd, Q.norm_map]

/-- Positive ambient dilations $x \mapsto c \cdot x$ ($c > 0$) scale the arc-length derivative of
any function $f : \mathbb{R} \to F$ by $c^{-1}$ at every point where $\gamma$ is differentiable.
-/
theorem curveArcDeriv_smul {f : ℝ → F} {γ : ℝ → E} {c t : ℝ} (hc : 0 < c)
    (hγ : DifferentiableAt ℝ γ t) :
    curveArcDeriv f (fun s ↦ c • γ s) t = c⁻¹ • curveArcDeriv f γ t := by
  have hd : deriv (fun s ↦ c • γ s) t = c • deriv γ t := (hγ.hasDerivAt.const_smul c).deriv
  rw [curveArcDeriv_def, curveArcDeriv_def, hd, norm_smul, Real.norm_of_nonneg hc.le,
    _root_.mul_inv_rev, mul_comm ‖deriv γ t‖⁻¹ c⁻¹, smul_smul]

/-- If $f$ is constant on an open interval $(a, b)$ containing $t$, then its arc-length derivative
along any curve $\gamma$ vanishes at $t$. -/
theorem curveArcDeriv_const_on_Ioo {f : ℝ → F} {γ : ℝ → E} {a b t : ℝ} {y : F}
    (ht : t ∈ Ioo a b) (hf : ∀ s ∈ Ioo a b, f s = y) : curveArcDeriv f γ t = 0 := by
  have hev : f =ᶠ[nhds t] fun _ ↦ y := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hf
  rw [curveArcDeriv_congr_of_eventuallyEq hev EventuallyEq.rfl, curveArcDeriv_const]

end ArcLengthDerivative

section ConformalInvariants

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The conformal arc-length density
$\nu_\gamma(t) = \sqrt{(D_s \kappa_\gamma(t))^2 + \kappa_\gamma(t)^2 \tau_\gamma(t)^2}$
of a space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ at parameter $t \in \mathbb{R}$. -/
noncomputable def conformalArcLengthDensity (γ : ℝ → ℝ³) (t : ℝ) : ℝ :=
  √(curveArcDeriv (frenetCurvature γ) γ t ^ 2 +
    frenetCurvature γ t ^ 2 * frenetTorsion γ t ^ 2)

/-- Definitional unfolding of `InnerProductGeometry.conformalArcLengthDensity`. -/
lemma conformalArcLengthDensity_def (γ : ℝ → ℝ³) (t : ℝ) :
    conformalArcLengthDensity γ t =
      √(curveArcDeriv (frenetCurvature γ) γ t ^ 2 +
        frenetCurvature γ t ^ 2 * frenetTorsion γ t ^ 2) := by rfl

/-- The conformal arc-length density of a constant space curve vanishes everywhere. -/
@[simp]
theorem conformalArcLengthDensity_const (x : ℝ³) (t : ℝ) :
    conformalArcLengthDensity (fun _ ↦ x) t = 0 := by simp [conformalArcLengthDensity_def]

/-- The conformal arc-length density $\nu_\gamma(t)$ is everywhere nonnegative. -/
theorem conformalArcLengthDensity_nonneg (γ : ℝ → ℝ³) (t : ℝ) :
    0 ≤ conformalArcLengthDensity γ t := by
  rw [conformalArcLengthDensity_def]; exact Real.sqrt_nonneg _

/-- The conformal arc-length density $\nu_\gamma(t)$ vanishes if and only if
$D_s \kappa_\gamma(t) = 0$ and either $\kappa_\gamma(t) = 0$ or $\tau_\gamma(t) = 0$. -/
theorem conformalArcLengthDensity_eq_zero_iff {γ : ℝ → ℝ³} {t : ℝ} :
    conformalArcLengthDensity γ t = 0 ↔
      curveArcDeriv (frenetCurvature γ) γ t = 0 ∧
        (frenetCurvature γ t = 0 ∨ frenetTorsion γ t = 0) := by
  rw [conformalArcLengthDensity_def, Real.sqrt_eq_zero (by positivity)]
  have h1 : 0 ≤ curveArcDeriv (frenetCurvature γ) γ t ^ 2 := sq_nonneg _
  have h2 : 0 ≤ frenetCurvature γ t ^ 2 * frenetTorsion γ t ^ 2 := by positivity
  rw [add_eq_zero_iff_of_nonneg h1 h2, sq_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff,
    sq_eq_zero_iff]

/-- The conformal arc-length integrand factor $\sqrt{\nu_\gamma(t)}$ of a space curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$. -/
noncomputable def conformalArcLengthFactor (γ : ℝ → ℝ³) (t : ℝ) : ℝ :=
  √(conformalArcLengthDensity γ t)

/-- Definitional unfolding of `InnerProductGeometry.conformalArcLengthFactor`. -/
lemma conformalArcLengthFactor_def (γ : ℝ → ℝ³) (t : ℝ) :
    conformalArcLengthFactor γ t = √(conformalArcLengthDensity γ t) := by rfl

/-- The conformal arc-length factor of a constant space curve vanishes everywhere. -/
@[simp]
theorem conformalArcLengthFactor_const (x : ℝ³) (t : ℝ) :
    conformalArcLengthFactor (fun _ ↦ x) t = 0 := by simp [conformalArcLengthFactor_def]

/-- The conformal arc-length factor $\sqrt{\nu_\gamma(t)}$ is everywhere nonnegative. -/
theorem conformalArcLengthFactor_nonneg (γ : ℝ → ℝ³) (t : ℝ) :
    0 ≤ conformalArcLengthFactor γ t := by
  rw [conformalArcLengthFactor_def]; exact Real.sqrt_nonneg _

/-- The conformal length $\int_a^b \sqrt{\nu_\gamma(t)} \, \|\gamma'(t)\| \, dt$ of a space
curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ on $[a, b]$. -/
noncomputable def conformalLength (γ : ℝ → ℝ³) (a b : ℝ) : ℝ :=
  ∫ t in a..b, conformalArcLengthFactor γ t * ‖deriv γ t‖

/-- Definitional unfolding of `InnerProductGeometry.conformalLength`. -/
lemma conformalLength_def (γ : ℝ → ℝ³) (a b : ℝ) :
    conformalLength γ a b = ∫ t in a..b, conformalArcLengthFactor γ t * ‖deriv γ t‖ := by rfl

/-- The conformal length of a constant space curve vanishes on every interval. -/
@[simp]
theorem conformalLength_const (x : ℝ³) (a b : ℝ) :
    conformalLength (fun _ ↦ x) a b = 0 := by simp [conformalLength_def]

/-- For $a \le b$, the conformal length of any space curve on $[a, b]$ is nonnegative. -/
theorem conformalLength_nonneg (γ : ℝ → ℝ³) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ conformalLength γ a b := by
  rw [conformalLength_def]
  exact intervalIntegral.integral_nonneg hab fun t _ ↦
    mul_nonneg (conformalArcLengthFactor_nonneg γ t) (norm_nonneg _)

/-- The conformal curvature $Q_\gamma(t)$ of a space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$:
$$Q_\gamma = \frac{4(D_s^2 \nu_\gamma - \kappa_\gamma^2 \nu_\gamma)\nu_\gamma -
5(D_s \nu_\gamma)^2}{8 \nu_\gamma^3}.$$ -/
noncomputable def conformalCurvature (γ : ℝ → ℝ³) (t : ℝ) : ℝ :=
  (4 * (curveArcDeriv (curveArcDeriv (conformalArcLengthDensity γ) γ) γ t -
      frenetCurvature γ t ^ 2 * conformalArcLengthDensity γ t) *
    conformalArcLengthDensity γ t -
    5 * curveArcDeriv (conformalArcLengthDensity γ) γ t ^ 2) /
  (8 * conformalArcLengthDensity γ t ^ 3)

/-- Definitional unfolding of `InnerProductGeometry.conformalCurvature`. -/
lemma conformalCurvature_def (γ : ℝ → ℝ³) (t : ℝ) :
    conformalCurvature γ t =
      (4 * (curveArcDeriv (curveArcDeriv (conformalArcLengthDensity γ) γ) γ t -
          frenetCurvature γ t ^ 2 * conformalArcLengthDensity γ t) *
        conformalArcLengthDensity γ t -
        5 * curveArcDeriv (conformalArcLengthDensity γ) γ t ^ 2) /
      (8 * conformalArcLengthDensity γ t ^ 3) := by rfl

/-- The conformal curvature of a constant space curve vanishes everywhere. -/
@[simp]
theorem conformalCurvature_const (x : ℝ³) (t : ℝ) :
    conformalCurvature (fun _ ↦ x) t = 0 := by simp [conformalCurvature_def]

/-- The conformal torsion $T_\gamma(t)$ of a space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$:
$$T_\gamma = \frac{2(D_s\kappa_\gamma)^2\tau_\gamma + \kappa_\gamma^2 \tau_\gamma^3 +
\kappa_\gamma (D_s\kappa_\gamma)(D_s\tau_\gamma) -
\kappa_\gamma (D_s^2 \kappa_\gamma)\tau_\gamma}{\nu_\gamma^{5/2}}.$$ -/
noncomputable def conformalTorsion (γ : ℝ → ℝ³) (t : ℝ) : ℝ :=
  (2 * curveArcDeriv (frenetCurvature γ) γ t ^ 2 * frenetTorsion γ t +
    frenetCurvature γ t ^ 2 * frenetTorsion γ t ^ 3 +
    frenetCurvature γ t * curveArcDeriv (frenetCurvature γ) γ t *
      curveArcDeriv (frenetTorsion γ) γ t -
    frenetCurvature γ t * curveArcDeriv (curveArcDeriv (frenetCurvature γ) γ) γ t *
      frenetTorsion γ t) /
  conformalArcLengthDensity γ t ^ ((5 : ℝ) / 2)

/-- Definitional unfolding of `InnerProductGeometry.conformalTorsion`. -/
lemma conformalTorsion_def (γ : ℝ → ℝ³) (t : ℝ) :
    conformalTorsion γ t =
      (2 * curveArcDeriv (frenetCurvature γ) γ t ^ 2 * frenetTorsion γ t +
        frenetCurvature γ t ^ 2 * frenetTorsion γ t ^ 3 +
        frenetCurvature γ t * curveArcDeriv (frenetCurvature γ) γ t *
          curveArcDeriv (frenetTorsion γ) γ t -
        frenetCurvature γ t * curveArcDeriv (curveArcDeriv (frenetCurvature γ) γ) γ t *
          frenetTorsion γ t) /
      conformalArcLengthDensity γ t ^ ((5 : ℝ) / 2) := by rfl

/-- The conformal torsion of a constant space curve vanishes everywhere. -/
@[simp]
theorem conformalTorsion_const (x : ℝ³) (t : ℝ) :
    conformalTorsion (fun _ ↦ x) t = 0 := by simp [conformalTorsion_def]

/-! ### Proper Rigid-Motion Invariance -/

private lemma deriv_rigidMotion_at {γ : ℝ → ℝ³} {t : ℝ} (ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (c : ℝ³)
    (hγ : DifferentiableAt ℝ γ t) :
    deriv (fun s ↦ ρ (γ s) + c) t = ρ (deriv γ t) :=
  ((ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).add_const c).deriv

private lemma curveArcDeriv_rigidMotion_of_eventuallyEq {f₁ f₂ : ℝ → ℝ} {γ : ℝ → ℝ³} {t : ℝ}
    (ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (c : ℝ³) (hf : f₁ =ᶠ[nhds t] f₂) (hγ : DifferentiableAt ℝ γ t) :
    curveArcDeriv f₁ (fun s ↦ ρ (γ s) + c) t = curveArcDeriv f₂ γ t := by
  rw [curveArcDeriv_def, curveArcDeriv_def, hf.deriv_eq, deriv_rigidMotion_at ρ c hγ, ρ.norm_map]

private lemma frenetCurvature_rigidMotion_nhds {γ : ℝ → ℝ³} {t : ℝ} (ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (c : ℝ³)
    (hγ : ContDiffAt ℝ 2 γ t) :
    frenetCurvature (fun s ↦ ρ (γ s) + c) =ᶠ[nhds t] frenetCurvature γ := by
  filter_upwards [hγ.eventually (by simp)] with s hs
  exact frenetCurvature_rigidMotion ρ.toLinearIsometry c hs

private lemma frenetTorsion_rigidMotion_of_det_one_uncond {γ : ℝ → ℝ³} {t : ℝ}
    {ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³} (hdet : ρ.toLinearMap.det = 1) (c : ℝ³)
    (hγ : ContDiffAt ℝ 3 γ t) :
    frenetTorsion (fun s ↦ ρ (γ s) + c) t = frenetTorsion γ t := by
  by_cases hreg : deriv γ t = 0
  · have hd : deriv (fun s ↦ ρ (γ s) + c) t = 0 := by
      rw [deriv_rigidMotion_at ρ c (hγ.differentiableAt (by norm_num)), hreg, map_zero]
    simp [frenetTorsion_def, hreg, hd]
  · by_cases hacc : curveNormalAccel γ t = 0
    · have hN := principalNormal_rigidMotion ρ.toLinearIsometry c (hγ.of_le (by norm_num))
      have hN0 : principalNormal γ t = 0 := by simp [principalNormal_def, hacc]
      change principalNormal (fun s ↦ ρ (γ s) + c) t = ρ (principalNormal γ t) at hN
      rw [hN0, map_zero] at hN
      simp [frenetTorsion_def, hN, hN0]
    · exact frenetTorsion_rigidMotion_of_det_one hdet c hγ hreg hacc

private lemma frenetTorsion_rigidMotion_nhds {γ : ℝ → ℝ³} {t : ℝ} {ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³}
    (hdet : ρ.toLinearMap.det = 1) (c : ℝ³) (hγ : ContDiffAt ℝ 3 γ t) :
    frenetTorsion (fun s ↦ ρ (γ s) + c) =ᶠ[nhds t] frenetTorsion γ := by
  filter_upwards [hγ.eventually (by simp)] with s hs
  exact frenetTorsion_rigidMotion_of_det_one_uncond hdet c hs

private lemma curveArcDeriv_frenetCurvature_rigidMotion_nhds {γ : ℝ → ℝ³} {t : ℝ}
    (ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (c : ℝ³) (hγ : ContDiffAt ℝ 3 γ t) :
    curveArcDeriv (frenetCurvature (fun s ↦ ρ (γ s) + c)) (fun s ↦ ρ (γ s) + c)
      =ᶠ[nhds t] curveArcDeriv (frenetCurvature γ) γ := by
  filter_upwards [hγ.eventually (by simp)] with s hs
  exact curveArcDeriv_rigidMotion_of_eventuallyEq ρ c
    (frenetCurvature_rigidMotion_nhds ρ c (hs.of_le (by norm_num)))
    (hs.differentiableAt (by norm_num))

/-- Orientation-preserving Euclidean rigid motions $x \mapsto \rho(x) + c$ ($\det \rho = 1$)
preserve the conformal arc-length density $\nu_\gamma(t)$ at every $C^3$ point $t$. -/
theorem conformalArcLengthDensity_rigidMotion_of_det_one {γ : ℝ → ℝ³} {t : ℝ}
    {ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³} (hdet : ρ.toLinearMap.det = 1) (c : ℝ³)
    (hγ : ContDiffAt ℝ 3 γ t) :
    conformalArcLengthDensity (fun s ↦ ρ (γ s) + c) t = conformalArcLengthDensity γ t := by
  have hκ := frenetCurvature_rigidMotion ρ.toLinearIsometry c (hγ.of_le (by norm_num))
  have hτ := frenetTorsion_rigidMotion_of_det_one_uncond hdet c hγ
  have hκ' := (curveArcDeriv_frenetCurvature_rigidMotion_nhds ρ c hγ).self_of_nhds
  change frenetCurvature (fun s ↦ ρ (γ s) + c) t = frenetCurvature γ t at hκ
  rw [conformalArcLengthDensity_def, conformalArcLengthDensity_def, hκ', hκ, hτ]

private lemma conformalArcLengthDensity_rigidMotion_nhds {γ : ℝ → ℝ³} {t : ℝ}
    {ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³} (hdet : ρ.toLinearMap.det = 1) (c : ℝ³)
    (hγ : ContDiffAt ℝ 3 γ t) :
    conformalArcLengthDensity (fun s ↦ ρ (γ s) + c) =ᶠ[nhds t] conformalArcLengthDensity γ := by
  filter_upwards [hγ.eventually (by simp)] with s hs
  exact conformalArcLengthDensity_rigidMotion_of_det_one hdet c hs

/-- Orientation-preserving Euclidean rigid motions $x \mapsto \rho(x) + c$ ($\det \rho = 1$)
preserve the conformal arc-length factor $\sqrt{\nu_\gamma(t)}$ at every $C^3$ point $t$. -/
theorem conformalArcLengthFactor_rigidMotion_of_det_one {γ : ℝ → ℝ³} {t : ℝ}
    {ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³} (hdet : ρ.toLinearMap.det = 1) (c : ℝ³)
    (hγ : ContDiffAt ℝ 3 γ t) :
    conformalArcLengthFactor (fun s ↦ ρ (γ s) + c) t = conformalArcLengthFactor γ t := by
  rw [conformalArcLengthFactor_def, conformalArcLengthFactor_def,
    conformalArcLengthDensity_rigidMotion_of_det_one hdet c hγ]

/-- Orientation-preserving Euclidean rigid motions $x \mapsto \rho(x) + c$ ($\det \rho = 1$)
preserve the conformal length of any curve that is $C^3$ on $[a, b]$ (`Set.uIcc a b`). -/
theorem conformalLength_rigidMotion_of_det_one {γ : ℝ → ℝ³} {a b : ℝ}
    {ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³} (hdet : ρ.toLinearMap.det = 1) (c : ℝ³)
    (hγ : ContDiffOn ℝ 3 γ (Set.uIcc a b)) :
    conformalLength (fun s ↦ ρ (γ s) + c) a b = conformalLength γ a b := by
  rw [conformalLength_def, conformalLength_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_of_uIoc] with t ht_imp ht_uIoc
  have ht := ht_imp ht_uIoc
  have hγt : ContDiffAt ℝ 3 γ t := hγ.contDiffAt (Icc_mem_nhds ht.1 ht.2)
  rw [conformalArcLengthFactor_rigidMotion_of_det_one hdet c hγt,
    deriv_rigidMotion_at ρ c (hγt.differentiableAt (by norm_num)), ρ.norm_map]

/-- Orientation-preserving Euclidean rigid motions $x \mapsto \rho(x) + c$ ($\det \rho = 1$)
preserve the conformal curvature $Q_\gamma(t)$ at every $C^3$ point $t$. -/
theorem conformalCurvature_rigidMotion_of_det_one {γ : ℝ → ℝ³} {t : ℝ}
    {ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³} (hdet : ρ.toLinearMap.det = 1) (c : ℝ³)
    (hγ : ContDiffAt ℝ 3 γ t) :
    conformalCurvature (fun s ↦ ρ (γ s) + c) t = conformalCurvature γ t := by
  have hν_ev := conformalArcLengthDensity_rigidMotion_nhds hdet c hγ
  have hκ := frenetCurvature_rigidMotion ρ.toLinearIsometry c (hγ.of_le (by norm_num))
  change frenetCurvature (fun s ↦ ρ (γ s) + c) t = frenetCurvature γ t at hκ
  have hν'_ev :
      curveArcDeriv (conformalArcLengthDensity (fun s ↦ ρ (γ s) + c)) (fun s ↦ ρ (γ s) + c)
        =ᶠ[nhds t] curveArcDeriv (conformalArcLengthDensity γ) γ := by
    filter_upwards [hγ.eventually (by simp), hν_ev.eventually_nhds] with s hs hνs
    exact curveArcDeriv_rigidMotion_of_eventuallyEq ρ c hνs (hs.differentiableAt (by norm_num))
  have hν'' :
      curveArcDeriv
          (curveArcDeriv (conformalArcLengthDensity (fun s ↦ ρ (γ s) + c))
            (fun s ↦ ρ (γ s) + c))
          (fun s ↦ ρ (γ s) + c) t =
        curveArcDeriv (curveArcDeriv (conformalArcLengthDensity γ) γ) γ t :=
    curveArcDeriv_rigidMotion_of_eventuallyEq ρ c hν'_ev (hγ.differentiableAt (by norm_num))
  rw [conformalCurvature_def, conformalCurvature_def, hν'', hν'_ev.self_of_nhds,
    hν_ev.self_of_nhds, hκ]

/-- Orientation-preserving Euclidean rigid motions $x \mapsto \rho(x) + c$ ($\det \rho = 1$)
preserve the conformal torsion $T_\gamma(t)$ at every $C^3$ point $t$. -/
theorem conformalTorsion_rigidMotion_of_det_one {γ : ℝ → ℝ³} {t : ℝ}
    {ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³} (hdet : ρ.toLinearMap.det = 1) (c : ℝ³)
    (hγ : ContDiffAt ℝ 3 γ t) :
    conformalTorsion (fun s ↦ ρ (γ s) + c) t = conformalTorsion γ t := by
  have hκ := frenetCurvature_rigidMotion ρ.toLinearIsometry c (hγ.of_le (by norm_num))
  change frenetCurvature (fun s ↦ ρ (γ s) + c) t = frenetCurvature γ t at hκ
  have hτ_ev := frenetTorsion_rigidMotion_nhds hdet c hγ
  have hκ'_ev := curveArcDeriv_frenetCurvature_rigidMotion_nhds ρ c hγ
  have hγd := hγ.differentiableAt (by norm_num)
  have hκ'' := curveArcDeriv_rigidMotion_of_eventuallyEq ρ c hκ'_ev hγd
  have hτ' := curveArcDeriv_rigidMotion_of_eventuallyEq ρ c hτ_ev hγd
  rw [conformalTorsion_def, conformalTorsion_def, hκ, hτ_ev.self_of_nhds, hκ'_ev.self_of_nhds,
    hκ'', hτ', conformalArcLengthDensity_rigidMotion_of_det_one hdet c hγ]

/-! ### Positive Dilation Scaling and Invariance -/

private lemma deriv_smul_eq {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {γ : ℝ → E'} {a t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    deriv (fun s ↦ a • γ s) t = a • deriv γ t :=
  (hγ.hasDerivAt.const_smul a).deriv

private lemma deriv2_smul_eq {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {γ : ℝ → E'} {a t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) :
    deriv (deriv (fun s ↦ a • γ s)) t = a • deriv (deriv γ) t := by
  have hev : deriv (fun s ↦ a • γ s) =ᶠ[nhds t] fun s ↦ a • deriv γ s := by
    filter_upwards [hγ.eventually (by simp)] with s hs
    exact deriv_smul_eq (hs.differentiableAt (by norm_num))
  rw [hev.deriv_eq, deriv_const_smul_uncond]

private lemma deriv3_smul_eq {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {γ : ℝ → E'} {a t : ℝ} (hγ : ContDiffAt ℝ 3 γ t) :
    deriv (deriv (deriv (fun s ↦ a • γ s))) t = a • deriv (deriv (deriv γ)) t := by
  have hev : deriv (deriv (fun s ↦ a • γ s)) =ᶠ[nhds t] fun s ↦ a • deriv (deriv γ) s := by
    filter_upwards [hγ.eventually (by simp)] with s hs
    exact deriv2_smul_eq (hs.of_le (by norm_num))
  rw [hev.deriv_eq, deriv_const_smul_uncond]

private lemma curveNormalAccel_smul {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    {γ : ℝ → E'} {a t : ℝ} (ha : 0 < a) (hγ : ContDiffAt ℝ 2 γ t) :
    curveNormalAccel (fun s ↦ a • γ s) t = a • curveNormalAccel γ t := by
  have h1 : deriv (fun s ↦ a • γ s) t = a • deriv γ t :=
    deriv_smul_eq (hγ.differentiableAt (by norm_num))
  have h2 : deriv (deriv (fun s ↦ a • γ s)) t = a • deriv (deriv γ) t := deriv2_smul_eq hγ
  rw [curveNormalAccel_def, curveNormalAccel_def, h1, h2, smul_sub]
  congr 1
  by_cases hreg : deriv γ t = 0
  · simp [hreg]
  · have hn0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
    rw [norm_smul, Real.norm_of_nonneg ha.le, real_inner_smul_left, real_inner_smul_right,
      smul_smul, smul_smul, smul_smul]
    have hcoeff :
        ((a * ‖deriv γ t‖) ^ 2)⁻¹ * (a * (a * ⟪deriv (deriv γ) t, deriv γ t⟫)) * a =
          a * (‖deriv γ t‖ ^ 2)⁻¹ * ⟪deriv (deriv γ) t, deriv γ t⟫ := by
      field_simp [ha.ne', hn0]
    rw [hcoeff, smul_smul]

/-- Positive ambient dilations $x \mapsto a \cdot x$ ($a > 0$) scale the Frenet curvature of a
$C^2$ curve in any real inner product space by $a^{-1}$. -/
theorem frenetCurvature_smul {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    {γ : ℝ → E'} {a t : ℝ} (ha : 0 < a) (hγ : ContDiffAt ℝ 2 γ t) :
    frenetCurvature (fun s ↦ a • γ s) t = a⁻¹ * frenetCurvature γ t := by
  rw [frenetCurvature_def, frenetCurvature_def,
    deriv_smul_eq (hγ.differentiableAt (by norm_num)), curveNormalAccel_smul ha hγ,
    norm_smul, norm_smul, Real.norm_of_nonneg ha.le]
  by_cases hreg : deriv γ t = 0
  · simp [hreg]
  · have hn0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
    field_simp [ha.ne', hn0]

/-- Positive ambient dilations $x \mapsto a \cdot x$ ($a > 0$) scale the Frenet torsion of a $C^3$
space curve by $a^{-1}$. -/
theorem frenetTorsion_smul {γ : ℝ → ℝ³} {a t : ℝ} (ha : 0 < a) (hγ : ContDiffAt ℝ 3 γ t) :
    frenetTorsion (fun s ↦ a • γ s) t = a⁻¹ * frenetTorsion γ t := by
  have h1 : deriv (fun s ↦ a • γ s) t = a • deriv γ t :=
    deriv_smul_eq (hγ.differentiableAt (by norm_num))
  have hna : curveNormalAccel (fun s ↦ a • γ s) t = a • curveNormalAccel γ t :=
    curveNormalAccel_smul ha (hγ.of_le (by norm_num))
  by_cases hreg : deriv γ t = 0
  · simp [frenetTorsion_def, h1, hreg]
  · by_cases hacc : curveNormalAccel γ t = 0
    · have hN0 : principalNormal γ t = 0 := by simp [principalNormal_def, hacc]
      have hNa0 : principalNormal (fun s ↦ a • γ s) t = 0 := by
        simp [principalNormal_def, hna, hacc]
      simp [frenetTorsion_def, hN0, hNa0]
    · have hγa : ContDiffAt ℝ 3 (fun s ↦ a • γ s) t := (contDiffAt_const (c := a)).smul hγ
      have hreg_a : deriv (fun s ↦ a • γ s) t ≠ 0 := by rw [h1]; exact smul_ne_zero ha.ne' hreg
      have hacc_a : curveNormalAccel (fun s ↦ a • γ s) t ≠ 0 := by
        rw [hna]; exact smul_ne_zero ha.ne' hacc
      rw [frenetTorsion_eq_inner_crossProduct_div hγa hreg_a hacc_a,
        frenetTorsion_eq_inner_crossProduct_div hγ hreg hacc, h1,
        deriv2_smul_eq (hγ.of_le (by norm_num)), deriv3_smul_eq hγ,
        ofLp_smul, ofLp_smul, LinearMap.map_smul₂, map_smul, toLp_smul, toLp_smul, smul_smul,
        real_inner_smul_left, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hW0 : toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv γ) t)) ≠ 0 :=
        (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
      have hnW : ‖toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv γ) t))‖ ≠ 0 :=
        norm_ne_zero_iff.mpr hW0
      field_simp [ha.ne', hnW]

private lemma frenetCurvature_smul_nhds {γ : ℝ → ℝ³} {a t : ℝ} (ha : 0 < a)
    (hγ : ContDiffAt ℝ 2 γ t) :
    frenetCurvature (fun s ↦ a • γ s) =ᶠ[nhds t] fun s ↦ a⁻¹ * frenetCurvature γ s := by
  filter_upwards [hγ.eventually (by simp)] with s hs
  exact frenetCurvature_smul ha hs

private lemma frenetTorsion_smul_nhds {γ : ℝ → ℝ³} {a t : ℝ} (ha : 0 < a)
    (hγ : ContDiffAt ℝ 3 γ t) :
    frenetTorsion (fun s ↦ a • γ s) =ᶠ[nhds t] fun s ↦ a⁻¹ * frenetTorsion γ s := by
  filter_upwards [hγ.eventually (by simp)] with s hs
  exact frenetTorsion_smul ha hs

private lemma curveArcDeriv_smul_of_eventuallyEq {f₁ f₂ : ℝ → ℝ} {γ : ℝ → ℝ³} {a c t : ℝ}
    (ha : 0 < a) (hf : f₁ =ᶠ[nhds t] fun s ↦ c * f₂ s) (hγ : DifferentiableAt ℝ γ t) :
    curveArcDeriv f₁ (fun s ↦ a • γ s) t = (a⁻¹ * c) * curveArcDeriv f₂ γ t := by
  rw [curveArcDeriv_congr_of_eventuallyEq hf EventuallyEq.rfl, curveArcDeriv_smul ha hγ,
    curveArcDeriv_const_mul c f₂ γ t, smul_eq_mul, ← mul_assoc]

private lemma curveArcDeriv_frenetCurvature_smul_nhds {γ : ℝ → ℝ³} {a t : ℝ} (ha : 0 < a)
    (hγ : ContDiffAt ℝ 3 γ t) :
    curveArcDeriv (frenetCurvature (fun s ↦ a • γ s)) (fun s ↦ a • γ s) =ᶠ[nhds t]
      fun s ↦ a⁻¹ ^ 2 * curveArcDeriv (frenetCurvature γ) γ s := by
  filter_upwards [hγ.eventually (by simp)] with s hs
  rw [curveArcDeriv_smul_of_eventuallyEq ha
    (frenetCurvature_smul_nhds ha (hs.of_le (by norm_num)))
    (hs.differentiableAt (by norm_num)), pow_two]

/-- Positive ambient dilations $x \mapsto a \cdot x$ ($a > 0$) scale the conformal arc-length
density $\nu_\gamma(t)$ of a $C^3$ space curve by $a^{-2}$. -/
theorem conformalArcLengthDensity_smul {γ : ℝ → ℝ³} {a t : ℝ} (ha : 0 < a)
    (hγ : ContDiffAt ℝ 3 γ t) :
    conformalArcLengthDensity (fun s ↦ a • γ s) t = a⁻¹ ^ 2 * conformalArcLengthDensity γ t := by
  have hκ := frenetCurvature_smul ha (hγ.of_le (by norm_num))
  have hτ := frenetTorsion_smul ha hγ
  have hκ' := (curveArcDeriv_frenetCurvature_smul_nhds ha hγ).self_of_nhds
  rw [conformalArcLengthDensity_def, conformalArcLengthDensity_def, hκ', hκ, hτ]
  have hfac :
      (a⁻¹ ^ 2 * curveArcDeriv (frenetCurvature γ) γ t) ^ 2 +
        (a⁻¹ * frenetCurvature γ t) ^ 2 * (a⁻¹ * frenetTorsion γ t) ^ 2 =
      (a⁻¹ ^ 2) ^ 2 * (curveArcDeriv (frenetCurvature γ) γ t ^ 2 +
        frenetCurvature γ t ^ 2 * frenetTorsion γ t ^ 2) := by ring
  rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

private lemma conformalArcLengthDensity_smul_nhds {γ : ℝ → ℝ³} {a t : ℝ} (ha : 0 < a)
    (hγ : ContDiffAt ℝ 3 γ t) :
    conformalArcLengthDensity (fun s ↦ a • γ s) =ᶠ[nhds t]
      fun s ↦ a⁻¹ ^ 2 * conformalArcLengthDensity γ s := by
  filter_upwards [hγ.eventually (by simp)] with s hs
  exact conformalArcLengthDensity_smul ha hs

/-- Positive ambient dilations $x \mapsto a \cdot x$ ($a > 0$) scale the conformal arc-length
factor $\sqrt{\nu_\gamma(t)}$ of a $C^3$ space curve by $a^{-1}$. -/
theorem conformalArcLengthFactor_smul {γ : ℝ → ℝ³} {a t : ℝ} (ha : 0 < a)
    (hγ : ContDiffAt ℝ 3 γ t) :
    conformalArcLengthFactor (fun s ↦ a • γ s) t = a⁻¹ * conformalArcLengthFactor γ t := by
  rw [conformalArcLengthFactor_def, conformalArcLengthFactor_def,
    conformalArcLengthDensity_smul ha hγ, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (inv_pos.mpr ha).le]

/-- Positive ambient dilations $x \mapsto a \cdot x$ ($a > 0$) preserve the conformal length of
any curve that is $C^3$ on $[b_1, b_2]$ (`Set.uIcc b₁ b₂`). -/
theorem conformalLength_smul {γ : ℝ → ℝ³} {a b₁ b₂ : ℝ} (ha : 0 < a)
    (hγ : ContDiffOn ℝ 3 γ (Set.uIcc b₁ b₂)) :
    conformalLength (fun s ↦ a • γ s) b₁ b₂ = conformalLength γ b₁ b₂ := by
  rw [conformalLength_def, conformalLength_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_of_uIoc] with t ht_imp ht_uIoc
  have ht := ht_imp ht_uIoc
  have hγt : ContDiffAt ℝ 3 γ t := hγ.contDiffAt (Icc_mem_nhds ht.1 ht.2)
  rw [conformalArcLengthFactor_smul ha hγt, deriv_smul_eq (hγt.differentiableAt (by norm_num)),
    norm_smul, Real.norm_of_nonneg ha.le]
  field_simp [ha.ne']

/-- Positive ambient dilations $x \mapsto a \cdot x$ ($a > 0$) preserve the conformal curvature
$Q_\gamma(t)$ of any $C^3$ space curve. -/
theorem conformalCurvature_smul {γ : ℝ → ℝ³} {a t : ℝ} (ha : 0 < a)
    (hγ : ContDiffAt ℝ 3 γ t) :
    conformalCurvature (fun s ↦ a • γ s) t = conformalCurvature γ t := by
  have hν_ev := conformalArcLengthDensity_smul_nhds ha hγ
  have hκ := frenetCurvature_smul ha (hγ.of_le (by norm_num))
  have hν'_ev :
      curveArcDeriv (conformalArcLengthDensity (fun s ↦ a • γ s)) (fun s ↦ a • γ s) =ᶠ[nhds t]
        fun s ↦ a⁻¹ ^ 3 * curveArcDeriv (conformalArcLengthDensity γ) γ s := by
    filter_upwards [hγ.eventually (by simp), hν_ev.eventually_nhds] with s hs hνs
    rw [curveArcDeriv_smul_of_eventuallyEq ha hνs (hs.differentiableAt (by norm_num)),
      show a⁻¹ * a⁻¹ ^ 2 = a⁻¹ ^ 3 by ring]
  have hν'' :
      curveArcDeriv
          (curveArcDeriv (conformalArcLengthDensity (fun s ↦ a • γ s)) (fun s ↦ a • γ s))
          (fun s ↦ a • γ s) t =
        a⁻¹ ^ 4 * curveArcDeriv (curveArcDeriv (conformalArcLengthDensity γ) γ) γ t := by
    rw [curveArcDeriv_smul_of_eventuallyEq ha hν'_ev (hγ.differentiableAt (by norm_num)),
      show a⁻¹ * a⁻¹ ^ 3 = a⁻¹ ^ 4 by ring]
  rw [conformalCurvature_def, conformalCurvature_def, hν'', hν'_ev.self_of_nhds,
    hν_ev.self_of_nhds, hκ]
  have hnum :
      4 * (a⁻¹ ^ 4 * curveArcDeriv (curveArcDeriv (conformalArcLengthDensity γ) γ) γ t -
          (a⁻¹ * frenetCurvature γ t) ^ 2 * (a⁻¹ ^ 2 * conformalArcLengthDensity γ t)) *
        (a⁻¹ ^ 2 * conformalArcLengthDensity γ t) -
        5 * (a⁻¹ ^ 3 * curveArcDeriv (conformalArcLengthDensity γ) γ t) ^ 2 =
      a⁻¹ ^ 6 *
        (4 * (curveArcDeriv (curveArcDeriv (conformalArcLengthDensity γ) γ) γ t -
            frenetCurvature γ t ^ 2 * conformalArcLengthDensity γ t) *
          conformalArcLengthDensity γ t -
          5 * curveArcDeriv (conformalArcLengthDensity γ) γ t ^ 2) := by
    ring
  have hden :
      8 * (a⁻¹ ^ 2 * conformalArcLengthDensity γ t) ^ 3 =
        a⁻¹ ^ 6 * (8 * conformalArcLengthDensity γ t ^ 3) := by
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 6 (inv_ne_zero ha.ne'))]

/-- Positive ambient dilations $x \mapsto a \cdot x$ ($a > 0$) preserve the conformal torsion
$T_\gamma(t)$ of any $C^3$ space curve. -/
theorem conformalTorsion_smul {γ : ℝ → ℝ³} {a t : ℝ} (ha : 0 < a)
    (hγ : ContDiffAt ℝ 3 γ t) :
    conformalTorsion (fun s ↦ a • γ s) t = conformalTorsion γ t := by
  have hκ := frenetCurvature_smul ha (hγ.of_le (by norm_num))
  have hτ_ev := frenetTorsion_smul_nhds ha hγ
  have hκ'_ev := curveArcDeriv_frenetCurvature_smul_nhds ha hγ
  have hγd := hγ.differentiableAt (by norm_num)
  have hκ'' :
      curveArcDeriv
          (curveArcDeriv (frenetCurvature (fun s ↦ a • γ s)) (fun s ↦ a • γ s))
          (fun s ↦ a • γ s) t =
        a⁻¹ ^ 3 * curveArcDeriv (curveArcDeriv (frenetCurvature γ) γ) γ t := by
    rw [curveArcDeriv_smul_of_eventuallyEq ha hκ'_ev hγd, show a⁻¹ * a⁻¹ ^ 2 = a⁻¹ ^ 3 by ring]
  have hτ' :
      curveArcDeriv (frenetTorsion (fun s ↦ a • γ s)) (fun s ↦ a • γ s) t =
        a⁻¹ ^ 2 * curveArcDeriv (frenetTorsion γ) γ t := by
    rw [curveArcDeriv_smul_of_eventuallyEq ha hτ_ev hγd, pow_two]
  rw [conformalTorsion_def, conformalTorsion_def, hκ, hτ_ev.self_of_nhds, hκ'_ev.self_of_nhds,
    hκ'', hτ', conformalArcLengthDensity_smul ha hγ]
  have hnum :
      2 * (a⁻¹ ^ 2 * curveArcDeriv (frenetCurvature γ) γ t) ^ 2 * (a⁻¹ * frenetTorsion γ t) +
        (a⁻¹ * frenetCurvature γ t) ^ 2 * (a⁻¹ * frenetTorsion γ t) ^ 3 +
        (a⁻¹ * frenetCurvature γ t) * (a⁻¹ ^ 2 * curveArcDeriv (frenetCurvature γ) γ t) *
          (a⁻¹ ^ 2 * curveArcDeriv (frenetTorsion γ) γ t) -
        (a⁻¹ * frenetCurvature γ t) *
          (a⁻¹ ^ 3 * curveArcDeriv (curveArcDeriv (frenetCurvature γ) γ) γ t) *
          (a⁻¹ * frenetTorsion γ t) =
      a⁻¹ ^ 5 *
        (2 * curveArcDeriv (frenetCurvature γ) γ t ^ 2 * frenetTorsion γ t +
          frenetCurvature γ t ^ 2 * frenetTorsion γ t ^ 3 +
          frenetCurvature γ t * curveArcDeriv (frenetCurvature γ) γ t *
            curveArcDeriv (frenetTorsion γ) γ t -
          frenetCurvature γ t * curveArcDeriv (curveArcDeriv (frenetCurvature γ) γ) γ t *
            frenetTorsion γ t) := by
    ring
  have ha_inv_sq : 0 ≤ a⁻¹ ^ 2 := by positivity
  have hden :
      (a⁻¹ ^ 2 * conformalArcLengthDensity γ t) ^ ((5 : ℝ) / 2) =
        a⁻¹ ^ 5 * conformalArcLengthDensity γ t ^ ((5 : ℝ) / 2) := by
    rw [Real.mul_rpow ha_inv_sq (conformalArcLengthDensity_nonneg γ t),
      ← Real.rpow_natCast a⁻¹ 2, ← Real.rpow_mul (inv_pos.mpr ha).le]
    norm_num
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 5 (inv_ne_zero ha.ne'))]

/-! ### Constant-Curvature Zero-Torsion Degeneracy and Circular Helices -/

/-- If $\gamma$ has constant Frenet curvature on $(a, b)$ and vanishing torsion at $t \in (a, b)$,
then its conformal arc-length density vanishes at $t$. -/
theorem conformalArcLengthDensity_eq_zero_of_const_curvature_zero_torsion {γ : ℝ → ℝ³}
    {a b κ₀ t : ℝ} (ht : t ∈ Ioo a b) (hκ : ∀ s ∈ Ioo a b, frenetCurvature γ s = κ₀)
    (hτ : frenetTorsion γ t = 0) :
    conformalArcLengthDensity γ t = 0 := by
  rw [conformalArcLengthDensity_eq_zero_iff]
  exact ⟨curveArcDeriv_const_on_Ioo ht hκ, Or.inr hτ⟩

/-- If $\gamma$ has constant Frenet curvature and vanishing torsion on $(a, b)$, then its
conformal length vanishes on every subinterval $[c, d] \subseteq (a, b)$
(`Set.uIcc c d ⊆ Ioo a b`). -/
theorem conformalLength_eq_zero_of_const_curvature_zero_torsion {γ : ℝ → ℝ³}
    {a b c d κ₀ : ℝ} (hcd : Set.uIcc c d ⊆ Ioo a b)
    (hκ : ∀ s ∈ Ioo a b, frenetCurvature γ s = κ₀)
    (hτ : ∀ s ∈ Ioo a b, frenetTorsion γ s = 0) :
    conformalLength γ c d = 0 := by
  rw [conformalLength_def, ← intervalIntegral.integral_zero (a := c) (b := d)]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
  have hmem : t ∈ Ioo a b := hcd (Set.uIoc_subset_uIcc ht)
  have hν : conformalArcLengthDensity γ t = 0 :=
    conformalArcLengthDensity_eq_zero_of_const_curvature_zero_torsion hmem hκ (hτ t hmem)
  simp [conformalArcLengthFactor_def, hν]

private lemma curveArcDeriv_of_forall_eq {f : ℝ → ℝ} {γ : ℝ → ℝ³} {c t : ℝ} (hf : ∀ s, f s = c) :
    curveArcDeriv f γ t = 0 := by
  rw [funext hf, curveArcDeriv_const]

private lemma norm_deriv_circularHelix_eq (r h t : ℝ) :
    ‖deriv (circularHelix r h) t‖ = √(r ^ 2 + h ^ 2) := by
  have hd_has :
      HasDerivAt (circularHelix r h) (toLp 2 ![-r * Real.sin t, r * Real.cos t, h]) t := by
    rw [funext (circularHelix_def r h), ← hasDerivWithinAt_univ,
      hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
    intro i
    have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
        ContinuousLinearMap.toSpanSingleton ℝ
          (toLp 2 ![-r * Real.sin t, r * Real.cos t, h] : ℝ³) =
        ContinuousLinearMap.toSpanSingleton ℝ
          ((![-r * Real.sin t, r * Real.cos t, h] : Fin 3 → ℝ) i) := by ext; simp
    rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
    fin_cases i
    · simpa using (Real.hasDerivAt_cos t).const_mul r
    · simpa using (Real.hasDerivAt_sin t).const_mul r
    · simpa using (hasDerivAt_id' t).const_mul h
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by positivity), hd_has.deriv, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.norm_eq_abs, sq_abs]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t

/-- For $r > 0$, the conformal arc-length density of the circular helix `circularHelix r h` is
the constant $r |h| / (r^2 + h^2)^2$. -/
@[simp, grind =]
theorem conformalArcLengthDensity_circularHelix {r : ℝ} (hr : 0 < r) (h t : ℝ) :
    conformalArcLengthDensity (circularHelix r h) t = r * |h| / (r ^ 2 + h ^ 2) ^ 2 := by
  have hκ' : curveArcDeriv (frenetCurvature (circularHelix r h)) (circularHelix r h) t = 0 :=
    curveArcDeriv_of_forall_eq (frenetCurvature_circularHelix hr h)
  rw [conformalArcLengthDensity_def, hκ', frenetCurvature_circularHelix hr,
    frenetTorsion_circularHelix hr]
  have hs_pos : 0 < r ^ 2 + h ^ 2 := by positivity
  have hsq :
      0 ^ 2 + (r / (r ^ 2 + h ^ 2)) ^ 2 * (h / (r ^ 2 + h ^ 2)) ^ 2 =
        (r * |h| / (r ^ 2 + h ^ 2) ^ 2) ^ 2 := by
    field_simp [hs_pos.ne']
    rw [sq_abs]
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- For $r > 0$ and pitch $h = 0$ (a planar circle), the conformal arc-length density of
`circularHelix r 0` vanishes everywhere. -/
theorem conformalArcLengthDensity_circularHelix_zero {r : ℝ} (hr : 0 < r) (t : ℝ) :
    conformalArcLengthDensity (circularHelix r 0) t = 0 := by
  simp [conformalArcLengthDensity_circularHelix hr]

/-- For $r > 0$, the conformal arc-length factor of `circularHelix r h` is the constant
$\sqrt{r |h|} / (r^2 + h^2)$. -/
@[simp, grind =]
theorem conformalArcLengthFactor_circularHelix {r : ℝ} (hr : 0 < r) (h t : ℝ) :
    conformalArcLengthFactor (circularHelix r h) t = √(r * |h|) / (r ^ 2 + h ^ 2) := by
  rw [conformalArcLengthFactor_def, conformalArcLengthDensity_circularHelix hr,
    Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]

/-- For $r > 0$, the conformal length of `circularHelix r h` on $[a, b]$ equals
$(b - a) \sqrt{r |h|} / \sqrt{r^2 + h^2}$. -/
theorem conformalLength_circularHelix {r : ℝ} (hr : 0 < r) (h a b : ℝ) :
    conformalLength (circularHelix r h) a b = (b - a) * (√(r * |h|) / √(r ^ 2 + h ^ 2)) := by
  rw [conformalLength_def]
  have hconst : ∀ t, conformalArcLengthFactor (circularHelix r h) t *
      ‖deriv (circularHelix r h) t‖ = √(r * |h|) / √(r ^ 2 + h ^ 2) := fun t ↦ by
    rw [conformalArcLengthFactor_circularHelix hr, norm_deriv_circularHelix_eq]
    have hs_pos : 0 < r ^ 2 + h ^ 2 := by positivity
    have hsqrt_ne : √(r ^ 2 + h ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    have hsq : √(r ^ 2 + h ^ 2) ^ 2 = r ^ 2 + h ^ 2 := Real.sq_sqrt hs_pos.le
    field_simp [hs_pos.ne', hsqrt_ne]
    rw [hsq]
  simp_rw [hconst, intervalIntegral.integral_const, smul_eq_mul]

/-- For $r > 0$ and pitch $h = 0$ (a planar circle), the conformal length of `circularHelix r 0`
vanishes on every interval. -/
@[simp]
theorem conformalLength_circularHelix_zero {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    conformalLength (circularHelix r 0) a b = 0 := by
  simp [conformalLength_circularHelix hr]

/-- For $r > 0$ and $h \ne 0$, the conformal curvature of `circularHelix r h` is the negative
constant $-r / (2 |h|)$. -/
@[simp, grind =]
theorem conformalCurvature_circularHelix {r : ℝ} (hr : 0 < r) {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    conformalCurvature (circularHelix r h) t = -r / (2 * |h|) := by
  have hν' :
      curveArcDeriv (conformalArcLengthDensity (circularHelix r h)) (circularHelix r h) t = 0 :=
    curveArcDeriv_of_forall_eq (conformalArcLengthDensity_circularHelix hr h)
  have hν'' :
      curveArcDeriv
        (curveArcDeriv (conformalArcLengthDensity (circularHelix r h)) (circularHelix r h))
        (circularHelix r h) t = 0 :=
    curveArcDeriv_of_forall_eq fun _ ↦
      curveArcDeriv_of_forall_eq (conformalArcLengthDensity_circularHelix hr h)
  rw [conformalCurvature_def, hν'', hν', conformalArcLengthDensity_circularHelix hr,
    frenetCurvature_circularHelix hr]
  have hs_pos : 0 < r ^ 2 + h ^ 2 := by positivity
  have habs_ne : |h| ≠ 0 := abs_ne_zero.mpr hh
  field_simp [hr.ne', habs_ne, hs_pos.ne']
  ring

/-- For $r > 0$ and $h \ne 0$, the conformal torsion of `circularHelix r h` is the constant
$h / \sqrt{r |h|}$. -/
@[simp, grind =]
theorem conformalTorsion_circularHelix {r : ℝ} (hr : 0 < r) {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    conformalTorsion (circularHelix r h) t = h / √(r * |h|) := by
  have hκ' : curveArcDeriv (frenetCurvature (circularHelix r h)) (circularHelix r h) t = 0 :=
    curveArcDeriv_of_forall_eq (frenetCurvature_circularHelix hr h)
  have hκ'' :
      curveArcDeriv (curveArcDeriv (frenetCurvature (circularHelix r h)) (circularHelix r h))
        (circularHelix r h) t = 0 :=
    curveArcDeriv_of_forall_eq fun _ ↦
      curveArcDeriv_of_forall_eq (frenetCurvature_circularHelix hr h)
  have hτ' : curveArcDeriv (frenetTorsion (circularHelix r h)) (circularHelix r h) t = 0 :=
    curveArcDeriv_of_forall_eq (frenetTorsion_circularHelix hr h)
  rw [conformalTorsion_def, hκ', hκ'', hτ', frenetCurvature_circularHelix hr,
    frenetTorsion_circularHelix hr, conformalArcLengthDensity_circularHelix hr]
  have hs_pos : 0 < r ^ 2 + h ^ 2 := by positivity
  have hrh_pos : 0 < r * |h| := mul_pos hr (abs_pos.mpr hh)
  have hden :
      (r * |h| / (r ^ 2 + h ^ 2) ^ 2) ^ ((5 : ℝ) / 2) =
        r ^ 2 * h ^ 2 * √(r * |h|) / (r ^ 2 + h ^ 2) ^ 5 := by
    rw [Real.div_rpow hrh_pos.le (by positivity),
      ← Real.rpow_natCast (r ^ 2 + h ^ 2) 2, ← Real.rpow_mul hs_pos.le,
      show ((2 : ℕ) : ℝ) * ((5 : ℝ) / 2) = (5 : ℕ) by norm_num, Real.rpow_natCast,
      show ((5 : ℝ) / 2) = (2 : ℕ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add hrh_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow, mul_pow, sq_abs]
  have hsqrt_ne : √(r * |h|) ≠ 0 := (Real.sqrt_pos.mpr hrh_pos).ne'
  rw [hden]
  field_simp [hr.ne', hh, hs_pos.ne', hsqrt_ne]
  ring

end ConformalInvariants

end InnerProductGeometry
