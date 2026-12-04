module

public import PaperLib.Analysis.CompressibleNavierStokes.BregmanEntropy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Rankine–Hugoniot Curves and Viscous Shock Phase Integral

This module develops the one-dimensional Lagrangian compressive $1$-shock curve, Lax
characteristic speed inequalities, and the autonomous viscous $1$-shock ODE vector field and
separation-of-variables phase integral $\Phi$ for barotropic compressible Navier–Stokes equations
with polytropic pressure $p_\gamma(v) = v^{-\gamma}$ and degenerate viscosity
$b_{\gamma,\alpha}(v) = \gamma v^{-\alpha}$, establishing smoothness, strict antitonicity,
endpoint divergence, and surjectivity of $\Phi : (v_+, v_-) \to \mathbb{R}$.

## Main declarations

- `lagrangianSoundSpeed`, `lagrangianShockSpeed1`, `lagrangianShockVelocity1`,
  `IsOnLagrangianShockCurve1`, `rankineHugoniot_mass_jump1`, `rankineHugoniot_momentum_jump1`,
  `neg_lagrangianSoundSpeed_lt_lagrangianShockSpeed1`,
  `lagrangianShockSpeed1_lt_neg_lagrangianSoundSpeed`
- `viscousShockVectorField`, `contDiffOn_viscousShockVectorField`, `viscousShockVectorField_neg`,
  `shockEndpointRateLeft`, `shockEndpointRateRight`, `neg_viscousShockVectorField_le_left`,
  `neg_viscousShockVectorField_le_right`, `intervalIntegrable_inv_neg_viscousShockVectorField`
- `viscousShockPhase`, `viscousShockPhase_midpoint`, `hasStrictDerivAt_viscousShockPhase`,
  `contDiffOn_viscousShockPhase`, `strictAntiOn_viscousShockPhase`,
  `tendsto_viscousShockPhase_left`, `tendsto_viscousShockPhase_right`, `surjOn_viscousShockPhase`
-/

@[expose] public section

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

section RankineHugoniotShockCurve

/-- Lagrangian acoustic sound speed $c_\gamma(v) = \sqrt{\gamma v^{-\gamma - 1}}$. -/
noncomputable def lagrangianSoundSpeed (γ v : ℝ) : ℝ :=
  Real.sqrt (γ * v ^ (-γ - 1))

/-- Pointwise evaluation $c_\gamma(v) = \sqrt{\gamma v^{-\gamma - 1}}$ of
`lagrangianSoundSpeed`. -/
@[simp, grind =]
theorem lagrangianSoundSpeed_apply (γ v : ℝ) :
    lagrangianSoundSpeed γ v = Real.sqrt (γ * v ^ (-γ - 1)) := rfl

/-- Strict positivity $c_\gamma(v) > 0$ of the Lagrangian sound speed for $\gamma > 0, v > 0$. -/
theorem lagrangianSoundSpeed_pos {γ v : ℝ} (hγ : 0 < γ) (hv : 0 < v) :
    0 < lagrangianSoundSpeed γ v :=
  Real.sqrt_pos.mpr (mul_pos hγ (Real.rpow_pos_of_pos hv _))

/-- Lagrangian $1$-shock propagation speed
$\sigma_1(\gamma, v_-, v_+) = -\sqrt{(p_\gamma(v_+) - p_\gamma(v_-)) / (v_- - v_+)}$. -/
noncomputable def lagrangianShockSpeed1 (γ v_minus v_plus : ℝ) : ℝ :=
  -Real.sqrt ((polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus))

/-- Pointwise evaluation of the Lagrangian $1$-shock speed `lagrangianShockSpeed1`. -/
@[simp, grind =]
theorem lagrangianShockSpeed1_apply (γ v_minus v_plus : ℝ) :
    lagrangianShockSpeed1 γ v_minus v_plus = -Real.sqrt
      ((polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus)) := rfl

private lemma secant_slope_polytropicPressure_pos {γ v_minus v_plus : ℝ} (hγ : 0 < γ)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) :
    0 < (polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus) :=
  div_pos (sub_pos.mpr (strictAntiOn_polytropicPressure hγ hvp (hvp.trans hvm) hvm))
    (sub_pos.mpr hvm)

/-- Strict negativity $\sigma_1(\gamma, v_-, v_+) < 0$ for $\gamma > 0$ and $0 < v_+ < v_-$. -/
theorem lagrangianShockSpeed1_neg {γ v_minus v_plus : ℝ} (hγ : 0 < γ) (hvp : 0 < v_plus)
    (hvm : v_plus < v_minus) : lagrangianShockSpeed1 γ v_minus v_plus < 0 := by
  rw [lagrangianShockSpeed1_apply]
  exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (secant_slope_polytropicPressure_pos hγ hvp hvm))

/-- Squared $1$-shock speed identity
$\sigma_1(\gamma, v_-, v_+)^2 = (p_\gamma(v_+) - p_\gamma(v_-)) / (v_- - v_+)$ for $\gamma > 0$
and $0 < v_+ < v_-$. -/
theorem lagrangianShockSpeed1_sq {γ v_minus v_plus : ℝ} (hγ : 0 < γ) (hvp : 0 < v_plus)
    (hvm : v_plus < v_minus) :
    lagrangianShockSpeed1 γ v_minus v_plus ^ 2 =
      (polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus) := by
  rw [lagrangianShockSpeed1_apply, neg_sq,
    Real.sq_sqrt (secant_slope_polytropicPressure_pos hγ hvp hvm).le]

/-- Rankine–Hugoniot $1$-shock downstream velocity
$u_{1,+}(\gamma, v_-, u_-, v_+) = u_- - \sigma_1(\gamma, v_-, v_+)(v_+ - v_-)$. -/
noncomputable def lagrangianShockVelocity1 (γ v_minus u_minus v_plus : ℝ) : ℝ :=
  u_minus - lagrangianShockSpeed1 γ v_minus v_plus * (v_plus - v_minus)

/-- Pointwise evaluation of the Rankine–Hugoniot $1$-shock velocity `lagrangianShockVelocity1`. -/
@[simp, grind =]
theorem lagrangianShockVelocity1_apply (γ v_minus u_minus v_plus : ℝ) :
    lagrangianShockVelocity1 γ v_minus u_minus v_plus =
      u_minus - lagrangianShockSpeed1 γ v_minus v_plus * (v_plus - v_minus) := rfl

/-- First Rankine–Hugoniot jump relation (conservation of mass) along the $1$-shock curve:
$-\sigma_1 (v_+ - v_-) - (u_+ - u_-) = 0$. -/
theorem rankineHugoniot_mass_jump1 (γ v_minus u_minus v_plus : ℝ) :
    -lagrangianShockSpeed1 γ v_minus v_plus * (v_plus - v_minus) -
      (lagrangianShockVelocity1 γ v_minus u_minus v_plus - u_minus) = 0 := by
  rw [lagrangianShockVelocity1_apply]; ring

/-- Second Rankine–Hugoniot jump relation (balance of momentum) along the $1$-shock curve for
$\gamma > 0$ and $0 < v_+ < v_-$:
$-\sigma_1 (u_+ - u_-) + p_\gamma(v_+) - p_\gamma(v_-) = 0$. -/
theorem rankineHugoniot_momentum_jump1 {γ v_minus v_plus : ℝ} (hγ : 0 < γ) (hvp : 0 < v_plus)
    (hvm : v_plus < v_minus) (u_minus : ℝ) :
    -lagrangianShockSpeed1 γ v_minus v_plus *
        (lagrangianShockVelocity1 γ v_minus u_minus v_plus - u_minus) +
      polytropicPressure γ v_plus - polytropicPressure γ v_minus = 0 := by
  have hsq : -lagrangianShockSpeed1 γ v_minus v_plus *
      (lagrangianShockVelocity1 γ v_minus u_minus v_plus - u_minus) =
      -(lagrangianShockSpeed1 γ v_minus v_plus ^ 2 * (v_minus - v_plus)) := by
    rw [lagrangianShockVelocity1_apply]; ring
  rw [hsq, lagrangianShockSpeed1_sq hγ hvp hvm, div_mul_cancel₀ _ (sub_pos.mpr hvm).ne']
  ring

/-- Left Lax $1$-shock characteristic inequality: for $\gamma > 0$ and $0 < v_+ < v_-$,
$-c_\gamma(v_+) < \sigma_1(\gamma, v_-, v_+)$. -/
theorem neg_lagrangianSoundSpeed_lt_lagrangianShockSpeed1 {γ v_minus v_plus : ℝ} (hγ : 0 < γ)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) :
    -lagrangianSoundSpeed γ v_plus < lagrangianShockSpeed1 γ v_minus v_plus := by
  rw [lagrangianSoundSpeed_apply, lagrangianShockSpeed1_apply]
  exact neg_lt_neg (Real.sqrt_lt_sqrt (secant_slope_polytropicPressure_pos hγ hvp hvm).le
    (polytropicPressure_secant_slope_lt_deriv hγ hvp hvm))

/-- Right Lax $1$-shock characteristic inequality: for $\gamma > 0$ and $0 < v_+ < v_-$,
$\sigma_1(\gamma, v_-, v_+) < -c_\gamma(v_-)$. -/
theorem lagrangianShockSpeed1_lt_neg_lagrangianSoundSpeed {γ v_minus v_plus : ℝ} (hγ : 0 < γ)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) :
    lagrangianShockSpeed1 γ v_minus v_plus < -lagrangianSoundSpeed γ v_minus := by
  rw [lagrangianSoundSpeed_apply, lagrangianShockSpeed1_apply]
  refine neg_lt_neg (Real.sqrt_lt_sqrt ?_ (polytropicPressure_deriv_lt_secant_slope hγ hvp hvm))
  exact mul_nonneg hγ.le (Real.rpow_pos_of_pos (hvp.trans hvm) _).le

/-- Membership predicate for the compressive Lagrangian $1$-shock curve:
$\gamma > 1$, $0 < v_+ < v_-$, and $u_+ = u_{1,+}(\gamma, v_-, u_-, v_+)$. -/
def IsOnLagrangianShockCurve1 (γ v_minus u_minus v_plus u_plus : ℝ) : Prop :=
  1 < γ ∧ 0 < v_plus ∧ v_plus < v_minus ∧
    u_plus = lagrangianShockVelocity1 γ v_minus u_minus v_plus

/-- Definitional equality for `IsOnLagrangianShockCurve1`. -/
theorem isOnLagrangianShockCurve1_def (γ v_minus u_minus v_plus u_plus : ℝ) :
    IsOnLagrangianShockCurve1 γ v_minus u_minus v_plus u_plus = (1 < γ ∧ 0 < v_plus ∧
      v_plus < v_minus ∧ u_plus = lagrangianShockVelocity1 γ v_minus u_minus v_plus) := rfl

/-- Logical equivalence unfolding `IsOnLagrangianShockCurve1` into $\gamma > 1$,
$0 < v_+ < v_-$, and the Rankine–Hugoniot velocity relation. -/
@[simp, grind =]
theorem isOnLagrangianShockCurve1_iff (γ v_minus u_minus v_plus u_plus : ℝ) :
    IsOnLagrangianShockCurve1 γ v_minus u_minus v_plus u_plus ↔
      1 < γ ∧ 0 < v_plus ∧ v_plus < v_minus ∧
        u_plus = lagrangianShockVelocity1 γ v_minus u_minus v_plus := Iff.rfl

private lemma lagrangianShockSpeed1_two_two_one :
    lagrangianShockSpeed1 2 2 1 = -Real.sqrt 3 / 2 := by
  rw [lagrangianShockSpeed1_apply, polytropicPressure_apply, polytropicPressure_apply]
  have hval : ((1 : ℝ) ^ (-2 : ℝ) - (2 : ℝ) ^ (-2 : ℝ)) / (2 - 1) = 3 / 4 := by norm_num
  rw [hval, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), neg_div]

/-- Explicit positive witness on the compressive $1$-shock curve at $\gamma = 2$,
$(v_-, u_-) = (2, 0)$, and $(v_+, u_+) = (1, -\sqrt{3}/2)$. -/
theorem isOnLagrangianShockCurve1_two_two_zero_one :
    IsOnLagrangianShockCurve1 2 2 0 1 (-Real.sqrt 3 / 2) := by
  rw [isOnLagrangianShockCurve1_iff, lagrangianShockVelocity1_apply,
    lagrangianShockSpeed1_two_two_one]
  exact ⟨by norm_num, by norm_num, by norm_num, by ring⟩

/-- Non-membership on the compressive $1$-shock curve whenever $v_- \le v_+$. -/
theorem not_isOnLagrangianShockCurve1_of_le {γ v_minus u_minus v_plus u_plus : ℝ}
    (hle : v_minus ≤ v_plus) :
    ¬ IsOnLagrangianShockCurve1 γ v_minus u_minus v_plus u_plus := by
  rw [isOnLagrangianShockCurve1_iff]
  rintro ⟨_, _, hlt, _⟩; linarith

/-- Explicit velocity-mismatch negative witness: $(2, 0, 1, 0)$ does not lie on the compressive
$1$-shock curve at $\gamma = 2$. -/
theorem not_isOnLagrangianShockCurve1_two_two_zero_one_zero :
    ¬ IsOnLagrangianShockCurve1 2 2 0 1 0 := by
  rw [isOnLagrangianShockCurve1_iff, lagrangianShockVelocity1_apply,
    lagrangianShockSpeed1_two_two_one]
  rintro ⟨_, _, _, heq⟩
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

end RankineHugoniotShockCurve

section ViscousShockPhase

/-- Autonomous viscous $1$-shock ODE vector field
$G(v) = \frac{v^{\alpha + 1}}{(-\sigma_1)\gamma}
\bigl(\sigma_1^2 (v - v_-) + p_\gamma(v) - p_\gamma(v_-)\bigr)$. -/
noncomputable def viscousShockVectorField (γ α v_minus v_plus v : ℝ) : ℝ :=
  (v ^ (α + 1) / (-lagrangianShockSpeed1 γ v_minus v_plus * γ)) *
    (lagrangianShockSpeed1 γ v_minus v_plus ^ 2 * (v - v_minus) +
      polytropicPressure γ v - polytropicPressure γ v_minus)

/-- Pointwise evaluation of the autonomous viscous $1$-shock ODE vector field
`viscousShockVectorField`. -/
@[simp, grind =]
theorem viscousShockVectorField_apply (γ α v_minus v_plus v : ℝ) :
    viscousShockVectorField γ α v_minus v_plus v = (v ^ (α + 1) /
      (-lagrangianShockSpeed1 γ v_minus v_plus * γ)) * (lagrangianShockSpeed1 γ v_minus v_plus ^ 2 *
        (v - v_minus) + polytropicPressure γ v - polytropicPressure γ v_minus) := rfl

/-- Smoothness $G \in C^n((0, \infty))$ of `viscousShockVectorField` on $(0, \infty)$ for every
regularity order $n \in \mathbb{N} \cup \{\infty, \omega\}$. -/
theorem contDiffOn_viscousShockVectorField (γ α v_minus v_plus : ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (viscousShockVectorField γ α v_minus v_plus) (Ioi 0) := by
  have hpow : ContDiffOn ℝ n (fun v : ℝ ↦ v ^ (α + 1)) (Ioi 0) :=
    contDiffOn_rpow_of_pos contDiffOn_id (fun _ hv ↦ hv) (α + 1)
  have hdef : ContDiffOn ℝ n
      (fun v ↦ lagrangianShockSpeed1 γ v_minus v_plus ^ 2 * (v - v_minus) +
        polytropicPressure γ v - polytropicPressure γ v_minus) (Ioi 0) :=
    ((contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)).add
      (contDiffOn_polytropicPressure γ)).sub contDiffOn_const
  exact (hpow.div_const _).mul hdef

/-- Strict negativity $G(v) < 0$ of `viscousShockVectorField` across $(v_+, v_-)$ when
$\gamma > 0$ and $0 < v_+ < v < v_-$. -/
theorem viscousShockVectorField_neg {γ α v_minus v_plus v : ℝ} (hγ : 0 < γ) (hvp : 0 < v_plus)
    (hv : v ∈ Ioo v_plus v_minus) :
    viscousShockVectorField γ α v_minus v_plus v < 0 := by
  have hvm : v_plus < v_minus := hv.1.trans hv.2
  have hσ_pos : 0 < -lagrangianShockSpeed1 γ v_minus v_plus :=
    neg_pos.mpr (lagrangianShockSpeed1_neg hγ hvp hvm)
  have hpref : 0 < v ^ (α + 1) / (-lagrangianShockSpeed1 γ v_minus v_plus * γ) :=
    div_pos (Real.rpow_pos_of_pos (hvp.trans hv.1) _) (mul_pos hσ_pos hγ)
  rw [viscousShockVectorField_apply, lagrangianShockSpeed1_sq hγ hvp hvm]
  exact mul_neg_of_pos_of_neg hpref (polytropicPressure_secant_defect_neg hγ hvp hv)

/-- Separation-of-variables phase integral
$\Phi(v) = \int_{(v_- + v_+)/2}^v \frac{ds}{G(s)}$. -/
noncomputable def viscousShockPhase (γ α v_minus v_plus v : ℝ) : ℝ :=
  ∫ s in (v_minus + v_plus) / 2..v, (viscousShockVectorField γ α v_minus v_plus s)⁻¹

/-- Pointwise evaluation of the separation-of-variables phase integral `viscousShockPhase`. -/
@[simp, grind =]
theorem viscousShockPhase_apply (γ α v_minus v_plus v : ℝ) :
    viscousShockPhase γ α v_minus v_plus v =
      ∫ s in (v_minus + v_plus) / 2..v, (viscousShockVectorField γ α v_minus v_plus s)⁻¹ := rfl

/-- Midpoint normalization $\Phi((v_- + v_+)/2) = 0$ of `viscousShockPhase`. -/
theorem viscousShockPhase_midpoint (γ α v_minus v_plus : ℝ) :
    viscousShockPhase γ α v_minus v_plus ((v_minus + v_plus) / 2) = 0 := by simp

private lemma midpoint_mem_Ioo {v_minus v_plus : ℝ} (hvm : v_plus < v_minus) :
    (v_minus + v_plus) / 2 ∈ Ioo v_plus v_minus := ⟨by linarith, by linarith⟩

private lemma contDiffOn_inv_viscousShockVectorField {γ v_plus : ℝ} (α v_minus : ℝ)
    (hγ : 0 < γ) (hvp : 0 < v_plus) {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun s ↦ (viscousShockVectorField γ α v_minus v_plus s)⁻¹)
      (Ioo v_plus v_minus) :=
  ((contDiffOn_viscousShockVectorField γ α v_minus v_plus).mono
    (fun _ (hs : _ ∈ Ioo v_plus v_minus) ↦ hvp.trans hs.1)).inv
    fun _ hs ↦ (viscousShockVectorField_neg hγ hvp hs).ne

/-- Interval integrability of $(-G(s))^{-1}$ on any closed subinterval $[a, b] \subset (v_+, v_-)$
when $\gamma > 0$ and $0 < v_+ < a \le b < v_-$. -/
theorem intervalIntegrable_inv_neg_viscousShockVectorField {γ v_minus v_plus a b : ℝ} (α : ℝ)
    (hγ : 0 < γ) (hvp : 0 < v_plus) (hab : a ≤ b) (ha : v_plus < a) (hb : b < v_minus) :
    IntervalIntegrable
      (fun s ↦ (-viscousShockVectorField γ α v_minus v_plus s)⁻¹) volume a b := by
  have hc := (contDiffOn_inv_viscousShockVectorField α v_minus hγ hvp (n := 0)).continuousOn.neg
  have hsub : uIcc a b ⊆ Ioo v_plus v_minus := by
    rw [uIcc_of_le hab]
    exact fun s hs ↦ ⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 hb⟩
  exact ((hc.mono hsub).congr fun s _ ↦ inv_neg).intervalIntegrable

/-- Strict derivative $\Phi'(v) = G(v)^{-1}$ of `viscousShockPhase` at every $v \in (v_+, v_-)$
when $\gamma > 0$ and $v_+ > 0$. -/
theorem hasStrictDerivAt_viscousShockPhase {γ α v_minus v_plus v : ℝ} (hγ : 0 < γ)
    (hvp : 0 < v_plus) (hv : v ∈ Ioo v_plus v_minus) :
    HasStrictDerivAt (viscousShockPhase γ α v_minus v_plus)
      (viscousShockVectorField γ α v_minus v_plus v)⁻¹ v := by
  have hcont := (contDiffOn_inv_viscousShockVectorField α v_minus hγ hvp (n := 0)).continuousOn
  have hsub := (convex_Ioo v_plus v_minus).ordConnected.uIcc_subset
    (midpoint_mem_Ioo (hv.1.trans hv.2)) hv
  have hca := hcont.continuousAt (Ioo_mem_nhds hv.1 hv.2)
  have hsm : StronglyMeasurableAtFilter
      (fun s ↦ (viscousShockVectorField γ α v_minus v_plus s)⁻¹) (𝓝 v) :=
    nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds hv.1 hv.2) ▸
      hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioo v
  exact intervalIntegral.integral_hasStrictDerivAt_right
    (hcont.mono hsub).intervalIntegrable hsm hca

/-- Pointwise derivative `HasDerivAt` of `viscousShockPhase` on $(v_+, v_-)$. -/
theorem hasDerivAt_viscousShockPhase {γ α v_minus v_plus v : ℝ} (hγ : 0 < γ) (hvp : 0 < v_plus)
    (hv : v ∈ Ioo v_plus v_minus) : HasDerivAt (viscousShockPhase γ α v_minus v_plus)
      (viscousShockVectorField γ α v_minus v_plus v)⁻¹ v :=
  (hasStrictDerivAt_viscousShockPhase hγ hvp hv).hasDerivAt

/-- Pointwise `deriv` formula $\Phi'(v) = G(v)^{-1}$ on $(v_+, v_-)$. -/
theorem deriv_viscousShockPhase {γ α v_minus v_plus v : ℝ} (hγ : 0 < γ) (hvp : 0 < v_plus)
    (hv : v ∈ Ioo v_plus v_minus) : deriv (viscousShockPhase γ α v_minus v_plus) v =
      (viscousShockVectorField γ α v_minus v_plus v)⁻¹ :=
  (hasDerivAt_viscousShockPhase hγ hvp hv).deriv

/-- Smoothness $\Phi \in C^\infty((v_+, v_-))$ of `viscousShockPhase` on $(v_+, v_-)$. -/
theorem contDiffOn_viscousShockPhase {γ v_plus : ℝ} (α v_minus : ℝ) (hγ : 0 < γ)
    (hvp : 0 < v_plus) :
    ContDiffOn ℝ ∞ (viscousShockPhase γ α v_minus v_plus) (Ioo v_plus v_minus) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    exact contDiffOn_zero.mpr fun v hv ↦
      (hasDerivAt_viscousShockPhase hγ hvp hv).continuousAt.continuousWithinAt
  | succ n _ =>
    rw [Nat.cast_add_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun v hv ↦
        (hasDerivAt_viscousShockPhase hγ hvp hv).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    exact (contDiffOn_inv_viscousShockVectorField α v_minus hγ hvp (n := n)).congr
      fun v hv ↦ deriv_viscousShockPhase hγ hvp hv

/-- Strict antitonicity of `viscousShockPhase` on $(v_+, v_-)$ for $\gamma > 0$ and $v_+ > 0$. -/
theorem strictAntiOn_viscousShockPhase {γ v_plus : ℝ} (α v_minus : ℝ) (hγ : 0 < γ)
    (hvp : 0 < v_plus) :
    StrictAntiOn (viscousShockPhase γ α v_minus v_plus) (Ioo v_plus v_minus) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo v_plus v_minus)
    (contDiffOn_viscousShockPhase α v_minus hγ hvp).continuousOn ?_
  rw [interior_Ioo]; intro v hv; rw [deriv_viscousShockPhase hγ hvp hv]
  exact inv_lt_zero.mpr (viscousShockVectorField_neg hγ hvp hv)

private lemma integral_inv_sub_left {a b v_minus : ℝ} (hab : a ≤ b) (hb : b < v_minus) :
    (∫ s in a..b, (v_minus - s)⁻¹) = Real.log ((v_minus - a) / (v_minus - b)) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x ↦ x⁻¹) v_minus,
    integral_inv_of_pos (sub_pos.mpr hb) (sub_pos.mpr (lt_of_le_of_lt hab hb))]

private lemma integral_inv_sub_right {v_plus a b : ℝ} (ha : v_plus < a) (hab : a ≤ b) :
    (∫ s in a..b, (s - v_plus)⁻¹) = Real.log ((b - v_plus) / (a - v_plus)) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x ↦ x⁻¹) v_plus,
    integral_inv_of_pos (sub_pos.mpr ha) (sub_pos.mpr (lt_of_lt_of_le ha hab))]

private lemma intervalIntegrable_const_mul_inv_sub_left {a b v_minus : ℝ} (c : ℝ) (hab : a ≤ b)
    (hb : b < v_minus) : IntervalIntegrable (fun s ↦ c * (v_minus - s)⁻¹) volume a b := by
  refine ((ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) ?_).const_mul c
    ).intervalIntegrable
  rw [uIcc_of_le hab]; exact fun s hs ↦ (sub_pos.mpr (lt_of_le_of_lt hs.2 hb)).ne'

private lemma intervalIntegrable_const_mul_inv_sub_right {v_plus a b : ℝ} (c : ℝ) (ha : v_plus < a)
    (hab : a ≤ b) : IntervalIntegrable (fun s ↦ c * (s - v_plus)⁻¹) volume a b := by
  refine ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_).const_mul c
    ).intervalIntegrable
  rw [uIcc_of_le hab]; exact fun s hs ↦ (sub_pos.mpr (lt_of_lt_of_le ha hs.1)).ne'

/-- Upstream linear upper-bound rate
$C_-(\gamma, \alpha, v_-, v_+) = v_-^{\alpha + 1} \sigma_1^2 / ((-\sigma_1)\gamma)$ controlling
$-G(s) \le C_- (v_- - s)$ near the left end state $v_-$. -/
noncomputable def shockEndpointRateLeft (γ α v_minus v_plus : ℝ) : ℝ :=
  v_minus ^ (α + 1) * lagrangianShockSpeed1 γ v_minus v_plus ^ 2 /
    (-lagrangianShockSpeed1 γ v_minus v_plus * γ)

/-- Pointwise evaluation of the upstream linear upper-bound rate `shockEndpointRateLeft`. -/
@[simp, grind =]
theorem shockEndpointRateLeft_apply (γ α v_minus v_plus : ℝ) :
    shockEndpointRateLeft γ α v_minus v_plus =
      v_minus ^ (α + 1) * lagrangianShockSpeed1 γ v_minus v_plus ^ 2 /
        (-lagrangianShockSpeed1 γ v_minus v_plus * γ) := rfl

/-- Downstream linear upper-bound rate
$C_+(\gamma, \alpha, v_-, v_+) = v_-^{\alpha + 1} (\gamma v_+^{-\gamma - 1}) / ((-\sigma_1)\gamma)$
controlling $-G(s) \le C_+ (s - v_+)$ near the right end state $v_+$. -/
noncomputable def shockEndpointRateRight (γ α v_minus v_plus : ℝ) : ℝ :=
  v_minus ^ (α + 1) * (γ * v_plus ^ (-γ - 1)) / (-lagrangianShockSpeed1 γ v_minus v_plus * γ)

/-- Pointwise evaluation of the downstream linear upper-bound rate `shockEndpointRateRight`. -/
@[simp, grind =]
theorem shockEndpointRateRight_apply (γ α v_minus v_plus : ℝ) :
    shockEndpointRateRight γ α v_minus v_plus =
      v_minus ^ (α + 1) * (γ * v_plus ^ (-γ - 1)) /
        (-lagrangianShockSpeed1 γ v_minus v_plus * γ) := rfl

/-- Strict positivity $C_- > 0$ of `shockEndpointRateLeft` for $\gamma > 0$ and
$0 < v_+ < v_-$. -/
theorem shockEndpointRateLeft_pos {γ v_minus v_plus : ℝ} (α : ℝ) (hγ : 0 < γ)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) :
    0 < shockEndpointRateLeft γ α v_minus v_plus := by
  have hσ_sq : 0 < lagrangianShockSpeed1 γ v_minus v_plus ^ 2 := by
    rw [lagrangianShockSpeed1_sq hγ hvp hvm]
    exact secant_slope_polytropicPressure_pos hγ hvp hvm
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (hvp.trans hvm) _) hσ_sq)
    (mul_pos (neg_pos.mpr (lagrangianShockSpeed1_neg hγ hvp hvm)) hγ)

/-- Strict positivity $C_+ > 0$ of `shockEndpointRateRight` for $\gamma > 0$ and
$0 < v_+ < v_-$. -/
theorem shockEndpointRateRight_pos {γ v_minus v_plus : ℝ} (α : ℝ) (hγ : 0 < γ)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) :
    0 < shockEndpointRateRight γ α v_minus v_plus :=
  div_pos (mul_pos (Real.rpow_pos_of_pos (hvp.trans hvm) _)
    (mul_pos hγ (Real.rpow_pos_of_pos hvp _)))
    (mul_pos (neg_pos.mpr (lagrangianShockSpeed1_neg hγ hvp hvm)) hγ)

/-- Upstream linear upper bound $-G(s) \le C_- (v_- - s)$ for $s \in (v_+, v_-)$ when
$\gamma > 0$, $\alpha > 0$, and $v_+ > 0$. -/
theorem neg_viscousShockVectorField_le_left {γ α v_minus v_plus s : ℝ} (hγ : 0 < γ)
    (hα : 0 < α) (hvp : 0 < v_plus) (hs : s ∈ Ioo v_plus v_minus) :
    -viscousShockVectorField γ α v_minus v_plus s ≤
      shockEndpointRateLeft γ α v_minus v_plus * (v_minus - s) := by
  have hvm : v_plus < v_minus := hs.1.trans hs.2
  have hs_pos : 0 < s := hvp.trans hs.1
  have hden_pos : 0 < -lagrangianShockSpeed1 γ v_minus v_plus * γ :=
    mul_pos (neg_pos.mpr (lagrangianShockSpeed1_neg hγ hvp hvm)) hγ
  have hp_lt := strictAntiOn_polytropicPressure hγ hs_pos (hs_pos.trans hs.2) hs.2
  have hdef_le : -(lagrangianShockSpeed1 γ v_minus v_plus ^ 2 * (s - v_minus) +
      polytropicPressure γ s - polytropicPressure γ v_minus) ≤
      lagrangianShockSpeed1 γ v_minus v_plus ^ 2 * (v_minus - s) := by linarith
  have hdef_pos : 0 < -(lagrangianShockSpeed1 γ v_minus v_plus ^ 2 * (s - v_minus) +
      polytropicPressure γ s - polytropicPressure γ v_minus) := by
    rw [lagrangianShockSpeed1_sq hγ hvp hvm]
    exact neg_pos.mpr (polytropicPressure_secant_defect_neg hγ hvp hs)
  have hpow_le := Real.rpow_le_rpow hs_pos.le hs.2.le (by linarith : 0 ≤ α + 1)
  rw [viscousShockVectorField_apply, ← mul_neg, shockEndpointRateLeft_apply, mul_div_right_comm,
    mul_assoc]
  exact mul_le_mul (div_le_div_of_nonneg_right hpow_le hden_pos.le) hdef_le hdef_pos.le
    (div_nonneg (Real.rpow_pos_of_pos (hs_pos.trans hs.2) _).le hden_pos.le)

/-- Downstream linear upper bound $-G(s) \le C_+ (s - v_+)$ for $s \in (v_+, v_-)$ when
$\gamma > 0$, $\alpha > 0$, and $v_+ > 0$. -/
theorem neg_viscousShockVectorField_le_right {γ α v_minus v_plus s : ℝ} (hγ : 0 < γ)
    (hα : 0 < α) (hvp : 0 < v_plus) (hs : s ∈ Ioo v_plus v_minus) :
    -viscousShockVectorField γ α v_minus v_plus s ≤
      shockEndpointRateRight γ α v_minus v_plus * (s - v_plus) := by
  have hvm : v_plus < v_minus := hs.1.trans hs.2
  have hs_pos : 0 < s := hvp.trans hs.1
  have hden_pos : 0 < -lagrangianShockSpeed1 γ v_minus v_plus * γ :=
    mul_pos (neg_pos.mpr (lagrangianShockSpeed1_neg hγ hvp hvm)) hγ
  have hσ_sq_pos : 0 < lagrangianShockSpeed1 γ v_minus v_plus ^ 2 := by
    rw [lagrangianShockSpeed1_sq hγ hvp hvm]
    exact secant_slope_polytropicPressure_pos hγ hvp hvm
  have hlips := abs_polytropicPressure_sub_le_of_ge hγ hvp le_rfl hs.1.le
  rw [abs_sub_comm v_plus s, abs_of_pos (sub_pos.mpr hs.1)] at hlips
  have hdef_le : -(lagrangianShockSpeed1 γ v_minus v_plus ^ 2 * (s - v_minus) +
      polytropicPressure γ s - polytropicPressure γ v_minus) ≤
      γ * v_plus ^ (-γ - 1) * (s - v_plus) := by
    rw [lagrangianShockSpeed1_sq hγ hvp hvm, polytropicPressure_secant_defect_eq_right γ hvm.ne s,
      ← lagrangianShockSpeed1_sq hγ hvp hvm]
    linarith [le_abs_self (polytropicPressure γ v_plus - polytropicPressure γ s),
      mul_pos hσ_sq_pos (sub_pos.mpr hs.1)]
  have hdef_pos : 0 < -(lagrangianShockSpeed1 γ v_minus v_plus ^ 2 * (s - v_minus) +
      polytropicPressure γ s - polytropicPressure γ v_minus) := by
    rw [lagrangianShockSpeed1_sq hγ hvp hvm]
    exact neg_pos.mpr (polytropicPressure_secant_defect_neg hγ hvp hs)
  have hpow_le := Real.rpow_le_rpow hs_pos.le hs.2.le (by linarith : 0 ≤ α + 1)
  rw [viscousShockVectorField_apply, ← mul_neg, shockEndpointRateRight_apply, mul_div_right_comm,
    mul_assoc]
  exact mul_le_mul (div_le_div_of_nonneg_right hpow_le hden_pos.le) hdef_le hdef_pos.le
    (div_nonneg (Real.rpow_pos_of_pos (hs_pos.trans hs.2) _).le hden_pos.le)

private lemma viscousShockPhase_le_log_left {γ α v_minus v_plus v : ℝ} (hγ : 0 < γ)
    (hα : 0 < α) (hvp : 0 < v_plus) (hvm : v_plus < v_minus)
    (hv : v ∈ Ico ((v_minus + v_plus) / 2) v_minus) :
    viscousShockPhase γ α v_minus v_plus v ≤
      -(shockEndpointRateLeft γ α v_minus v_plus)⁻¹ *
        Real.log ((v_minus - (v_minus + v_plus) / 2) / (v_minus - v)) := by
  let v_mid := (v_minus + v_plus) / 2
  have hmid := midpoint_mem_Ioo hvm
  have hint_lhs : IntervalIntegrable
      (fun s ↦ (viscousShockVectorField γ α v_minus v_plus s)⁻¹) volume v_mid v :=
    ((contDiffOn_inv_viscousShockVectorField α v_minus hγ hvp (n := 0)).continuousOn.mono
      (by rw [uIcc_of_le hv.1]; exact fun s hs ↦
        ⟨lt_of_lt_of_le hmid.1 hs.1, lt_of_le_of_lt hs.2 hv.2⟩)).intervalIntegrable
  have hint_rhs := intervalIntegrable_const_mul_inv_sub_left
    (-(shockEndpointRateLeft γ α v_minus v_plus)⁻¹) hv.1 hv.2
  rw [viscousShockPhase_apply, ← integral_inv_sub_left hv.1 hv.2,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hv.1 hint_lhs hint_rhs fun s hs ↦ ?_
  have hs_Ioo : s ∈ Ioo v_plus v_minus := ⟨lt_of_lt_of_le hmid.1 hs.1, lt_of_le_of_lt hs.2 hv.2⟩
  have hinv := inv_anti₀ (neg_pos.mpr (viscousShockVectorField_neg hγ hvp hs_Ioo))
    (neg_viscousShockVectorField_le_left hγ hα hvp hs_Ioo)
  rw [show (viscousShockVectorField γ α v_minus v_plus s)⁻¹ =
      -(-viscousShockVectorField γ α v_minus v_plus s)⁻¹ by rw [inv_neg, neg_neg],
    neg_mul, ← mul_inv]
  exact neg_le_neg hinv

private lemma log_le_viscousShockPhase_right {γ α v_minus v_plus v : ℝ} (hγ : 0 < γ)
    (hα : 0 < α) (hvp : 0 < v_plus) (hvm : v_plus < v_minus)
    (hv : v ∈ Ioc v_plus ((v_minus + v_plus) / 2)) :
    (shockEndpointRateRight γ α v_minus v_plus)⁻¹ *
      Real.log (((v_minus + v_plus) / 2 - v_plus) / (v - v_plus)) ≤
      viscousShockPhase γ α v_minus v_plus v := by
  let v_mid := (v_minus + v_plus) / 2
  have hmid := midpoint_mem_Ioo hvm
  have hint_g := intervalIntegrable_inv_neg_viscousShockVectorField α hγ hvp hv.2 hv.1 hmid.2
  have hint_lhs := intervalIntegrable_const_mul_inv_sub_right
    (shockEndpointRateRight γ α v_minus v_plus)⁻¹ hv.1 hv.2
  have hsymm : viscousShockPhase γ α v_minus v_plus v =
      ∫ s in v..v_mid, (-viscousShockVectorField γ α v_minus v_plus s)⁻¹ := by
    rw [viscousShockPhase_apply, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ inv_neg.symm
  rw [hsymm, ← integral_inv_sub_right hv.1 hv.2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hv.2 hint_lhs hint_g fun s hs ↦ ?_
  have hs_Ioo : s ∈ Ioo v_plus v_minus := ⟨lt_of_lt_of_le hv.1 hs.1, lt_of_le_of_lt hs.2 hmid.2⟩
  rw [← mul_inv]
  exact inv_anti₀ (neg_pos.mpr (viscousShockVectorField_neg hγ hvp hs_Ioo))
    (neg_viscousShockVectorField_le_right hγ hα hvp hs_Ioo)

private lemma le_inv_mul_log_div_iff {c d₀ d y : ℝ} (hc : 0 < c) (hd₀ : 0 < d₀) (hd : 0 < d) :
    y ≤ c⁻¹ * Real.log (d₀ / d) ↔ d ≤ d₀ * Real.exp (-c * y) := by
  rw [← mul_le_mul_iff_right₀ hc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul,
    Real.le_log_iff_exp_le (div_pos hd₀ hd), le_div_iff₀ hd, mul_comm (Real.exp _),
    ← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, neg_mul]

/-- Upstream endpoint divergence $\lim_{v \uparrow v_-} \Phi(v) = -\infty$ for $\gamma > 0$,
$\alpha > 0$, and $0 < v_+ < v_-$. -/
theorem tendsto_viscousShockPhase_left {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) :
    Tendsto (viscousShockPhase γ α v_minus v_plus) (𝓝[<] v_minus) atBot := by
  let v_mid := (v_minus + v_plus) / 2
  let c := shockEndpointRateLeft γ α v_minus v_plus
  have hc : 0 < c := shockEndpointRateLeft_pos α hγ hvp hvm
  have hd₀ : 0 < v_minus - v_mid := sub_pos.mpr (midpoint_mem_Ioo hvm).2
  rw [tendsto_atBot]
  intro B
  let δ := min (v_minus - v_mid) ((v_minus - v_mid) * Real.exp (-c * (-B)))
  have hδ_pos : 0 < δ := lt_min hd₀ (mul_pos hd₀ (Real.exp_pos _))
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self v_minus hδ_pos)] with v hv
  have hv_mem : v ∈ Ico v_mid v_minus :=
    ⟨by linarith [min_le_left (v_minus - v_mid) ((v_minus - v_mid) * Real.exp (-c * (-B))), hv.1],
      hv.2⟩
  have hphi := viscousShockPhase_le_log_left hγ hα hvp hvm hv_mem
  have hlog := (le_inv_mul_log_div_iff (d₀ := v_minus - v_mid) (y := -B) hc hd₀
    (sub_pos.mpr hv.2)).mpr
    (by linarith [min_le_right (v_minus - v_mid) ((v_minus - v_mid) * Real.exp (-c * (-B))), hv.1])
  dsimp only [c, v_mid] at hlog; linarith

/-- Downstream endpoint divergence $\lim_{v \downarrow v_+} \Phi(v) = +\infty$ for $\gamma > 0$,
$\alpha > 0$, and $0 < v_+ < v_-$. -/
theorem tendsto_viscousShockPhase_right {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) :
    Tendsto (viscousShockPhase γ α v_minus v_plus) (𝓝[>] v_plus) atTop := by
  let v_mid := (v_minus + v_plus) / 2
  let c := shockEndpointRateRight γ α v_minus v_plus
  have hc : 0 < c := shockEndpointRateRight_pos α hγ hvp hvm
  have hd₀ : 0 < v_mid - v_plus := sub_pos.mpr (midpoint_mem_Ioo hvm).1
  rw [tendsto_atTop]
  intro B
  let δ := min (v_mid - v_plus) ((v_mid - v_plus) * Real.exp (-c * B))
  have hδ_pos : 0 < δ := lt_min hd₀ (mul_pos hd₀ (Real.exp_pos _))
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right v_plus hδ_pos)] with v hv
  have hv_mem : v ∈ Ioc v_plus v_mid :=
    ⟨hv.1, by linarith [min_le_left (v_mid - v_plus) ((v_mid - v_plus) * Real.exp (-c * B)), hv.2]⟩
  have hphi := log_le_viscousShockPhase_right hγ hα hvp hvm hv_mem
  have hlog := (le_inv_mul_log_div_iff (d₀ := v_mid - v_plus) (y := B) hc hd₀
    (sub_pos.mpr hv.1)).mpr
    (by linarith [min_le_right (v_mid - v_plus) ((v_mid - v_plus) * Real.exp (-c * B)), hv.2])
  dsimp only [c, v_mid] at hlog; linarith

/-- Surjectivity $\Phi((v_+, v_-)) = \mathbb{R}$ of `viscousShockPhase` onto $\mathbb{R}$ for
$\gamma > 0$, $\alpha > 0$, and $0 < v_+ < v_-$. -/
theorem surjOn_viscousShockPhase {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) :
    SurjOn (viscousShockPhase γ α v_minus v_plus) (Ioo v_plus v_minus) univ := by
  intro ξ _
  obtain ⟨a, ha_Ioo, ha_ge⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (midpoint_mem_Ioo hvm).1)
    ).and ((tendsto_atTop.mp (tendsto_viscousShockPhase_right hγ hα hvp hvm)) (ξ + 1))).exists
  obtain ⟨b, hb_Ioo, hb_le⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (midpoint_mem_Ioo hvm).2)
    ).and ((tendsto_atBot.mp (tendsto_viscousShockPhase_left hγ hα hvp hvm)) (ξ - 1))).exists
  have hcont : ContinuousOn (viscousShockPhase γ α v_minus v_plus) (Icc a b) :=
    (contDiffOn_viscousShockPhase α v_minus hγ hvp).continuousOn.mono
      fun s hs ↦ ⟨lt_of_lt_of_le ha_Ioo.1 hs.1, lt_of_le_of_lt hs.2 hb_Ioo.2⟩
  have hivt : ξ ∈ viscousShockPhase γ α v_minus v_plus '' Ioo a b :=
    intermediate_value_Ioo' (ha_Ioo.2.trans hb_Ioo.1).le hcont ⟨by linarith, by linarith⟩
  obtain ⟨v, hv_ab, hv_eq⟩ := hivt
  exact ⟨v, ⟨ha_Ioo.1.trans hv_ab.1, hv_ab.2.trans hb_Ioo.2⟩, hv_eq⟩

end ViscousShockPhase

end CompressibleNavierStokes
