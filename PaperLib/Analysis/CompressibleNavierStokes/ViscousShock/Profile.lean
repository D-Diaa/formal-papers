module

public import PaperLib.Analysis.CompressibleNavierStokes.ViscousShock.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Smooth Viscous Shock Profiles and Rankine–Hugoniot ODEs

This module constructs the midpoint-normalized viscous $1$-shock specific volume and fluid velocity
profiles $V = \Phi^{-1} : \mathbb{R} \to (v_+, v_-)$ and
$U(\xi) = u_- - \sigma_1(V(\xi) - v_-)$ by inverting the separation-of-variables phase integral
`viscousShockPhase`, and establishes their strict two-sided bounds, strict antitonicity,
continuity, first derivatives, $C^\infty(\mathbb{R})$ smoothness, and exact first- and second-order
Rankine–Hugoniot travelling-wave ODEs.

## Main declarations

- `viscousShockVolume`, `viscousShockVolume_def`, `viscousShockVelocity`,
  `viscousShockVelocity_apply`, `viscousShockVolume_mem_Ioo`,
  `viscousShockPhase_viscousShockVolume`, `viscousShockVolume_viscousShockPhase`,
  `viscousShockVolume_zero`
- `strictAnti_viscousShockVolume`, `strictAnti_viscousShockVelocity`,
  `continuous_viscousShockVolume`, `hasStrictDerivAt_viscousShockVolume`,
  `hasDerivAt_viscousShockVolume`, `deriv_viscousShockVolume`, `deriv_viscousShockVolume_neg`,
  `hasDerivAt_viscousShockVelocity`, `deriv_viscousShockVelocity`,
  `deriv_viscousShockVelocity_neg`
- `contDiff_viscousShockVolume`, `contDiff_viscousShockVelocity`,
  `viscousShockVolume_rankineHugoniot_ode`, `viscousShockFlux_eq`, `viscousShock_momentum_ode`
-/

@[expose] public section

namespace CompressibleNavierStokes

open Set Filter Topology
open scoped ContDiff

section ViscousShockProfile

/-- Midpoint-normalized viscous $1$-shock specific volume profile $V = \Phi^{-1} : \mathbb{R} \to
(v_+, v_-)$ (defaulting to $(v_- + v_+)/2$ outside the compressive parameter regime). -/
noncomputable def viscousShockVolume (γ α v_minus v_plus ξ : ℝ) : ℝ := by
  classical
  exact if h : ∃ v ∈ Ioo v_plus v_minus, viscousShockPhase γ α v_minus v_plus v = ξ then
    h.choose
  else
    (v_minus + v_plus) / 2

/-- Definitional characterization of `viscousShockVolume`. -/
theorem viscousShockVolume_def (γ α v_minus v_plus ξ : ℝ) :
    viscousShockVolume γ α v_minus v_plus ξ = by
      classical
      exact if h : ∃ v ∈ Ioo v_plus v_minus, viscousShockPhase γ α v_minus v_plus v = ξ then
        h.choose
      else
        (v_minus + v_plus) / 2 := rfl

/-- Midpoint-normalized viscous $1$-shock fluid velocity profile
$U(\xi) = u_- - \sigma_1(\gamma, v_-, v_+)(V(\xi) - v_-)$. -/
noncomputable def viscousShockVelocity (γ α v_minus u_minus v_plus ξ : ℝ) : ℝ :=
  u_minus - lagrangianShockSpeed1 γ v_minus v_plus *
    (viscousShockVolume γ α v_minus v_plus ξ - v_minus)

/-- Pointwise evaluation of the viscous $1$-shock fluid velocity profile `viscousShockVelocity`. -/
@[simp, grind =]
theorem viscousShockVelocity_apply (γ α v_minus u_minus v_plus ξ : ℝ) :
    viscousShockVelocity γ α v_minus u_minus v_plus ξ = u_minus -
      lagrangianShockSpeed1 γ v_minus v_plus *
        (viscousShockVolume γ α v_minus v_plus ξ - v_minus) := rfl

private lemma viscousShockVolume_spec {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (ξ : ℝ) :
    viscousShockVolume γ α v_minus v_plus ξ ∈ Ioo v_plus v_minus ∧
      viscousShockPhase γ α v_minus v_plus (viscousShockVolume γ α v_minus v_plus ξ) = ξ := by
  classical
  have hex : ∃ v ∈ Ioo v_plus v_minus, viscousShockPhase γ α v_minus v_plus v = ξ :=
    surjOn_viscousShockPhase hγ hα hvp hvm (mem_univ ξ)
  have hd : viscousShockVolume γ α v_minus v_plus ξ = hex.choose := by
    rw [viscousShockVolume_def, dite_eq_left_of_eq_true (eq_true hex)]
  rw [hd]; exact hex.choose_spec

/-- Strict two-sided specific-volume bounds $v_+ < V(\xi) < v_-$ for all $\xi \in \mathbb{R}$. -/
theorem viscousShockVolume_mem_Ioo {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (ξ : ℝ) :
    viscousShockVolume γ α v_minus v_plus ξ ∈ Ioo v_plus v_minus :=
  (viscousShockVolume_spec hγ hα hvp hvm ξ).1

/-- Right-inverse identity $\Phi(V(\xi)) = \xi$ for all $\xi \in \mathbb{R}$. -/
theorem viscousShockPhase_viscousShockVolume {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (ξ : ℝ) :
    viscousShockPhase γ α v_minus v_plus (viscousShockVolume γ α v_minus v_plus ξ) = ξ :=
  (viscousShockVolume_spec hγ hα hvp hvm ξ).2

/-- Left-inverse identity $V(\Phi(v)) = v$ for every $v \in (v_+, v_-)$. -/
theorem viscousShockVolume_viscousShockPhase {γ α v_minus v_plus v : ℝ} (hγ : 0 < γ)
    (hα : 0 < α) (hvp : 0 < v_plus) (hv : v ∈ Ioo v_plus v_minus) :
    viscousShockVolume γ α v_minus v_plus (viscousShockPhase γ α v_minus v_plus v) = v := by
  have hvm : v_plus < v_minus := hv.1.trans hv.2
  exact (strictAntiOn_viscousShockPhase α v_minus hγ hvp).injOn
    (viscousShockVolume_mem_Ioo hγ hα hvp hvm _) hv
    (viscousShockPhase_viscousShockVolume hγ hα hvp hvm _)

/-- Midpoint normalization $V(0) = (v_- + v_+)/2$ of `viscousShockVolume`. -/
theorem viscousShockVolume_zero {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) :
    viscousShockVolume γ α v_minus v_plus 0 = (v_minus + v_plus) / 2 := by
  have hmid : (v_minus + v_plus) / 2 ∈ Ioo v_plus v_minus := ⟨by linarith, by linarith⟩
  simpa [viscousShockPhase_midpoint] using viscousShockVolume_viscousShockPhase hγ hα hvp hmid

/-- Strict antitonicity of the viscous $1$-shock volume profile $V$ on $\mathbb{R}$. -/
theorem strictAnti_viscousShockVolume {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) :
    StrictAnti (viscousShockVolume γ α v_minus v_plus) := by
  intro ξ₁ ξ₂ hlt
  by_contra hnot
  have hanti := (strictAntiOn_viscousShockPhase α v_minus hγ hvp).antitoneOn
    (viscousShockVolume_mem_Ioo hγ hα hvp hvm ξ₁)
    (viscousShockVolume_mem_Ioo hγ hα hvp hvm ξ₂) (le_of_not_gt hnot)
  rw [viscousShockPhase_viscousShockVolume hγ hα hvp hvm ξ₁,
    viscousShockPhase_viscousShockVolume hγ hα hvp hvm ξ₂] at hanti
  linarith

/-- Strict antitonicity of the viscous $1$-shock velocity profile $U$ on $\mathbb{R}$. -/
theorem strictAnti_viscousShockVelocity {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (u_minus : ℝ) :
    StrictAnti (viscousShockVelocity γ α v_minus u_minus v_plus) := by
  intro ξ₁ ξ₂ hlt
  have hσ_pos := neg_pos.mpr (lagrangianShockSpeed1_neg hγ hvp hvm)
  have hV := strictAnti_viscousShockVolume hγ hα hvp hvm hlt
  simp only [viscousShockVelocity_apply]; nlinarith

/-- Continuity of the viscous $1$-shock volume profile $V$ on $\mathbb{R}$. -/
theorem continuous_viscousShockVolume {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) :
    Continuous (viscousShockVolume γ α v_minus v_plus) := by
  let negV : ℝ → ℝ := fun ξ ↦ -viscousShockVolume γ α v_minus v_plus ξ
  have hmono : StrictMonoOn negV univ := fun _ _ _ _ hlt ↦
    neg_lt_neg (strictAnti_viscousShockVolume hγ hα hvp hvm hlt)
  have himg : negV '' univ = Ioo (-v_minus) (-v_plus) := by
    ext y; constructor
    · rintro ⟨ξ, _, rfl⟩
      have hmem := viscousShockVolume_mem_Ioo hγ hα hvp hvm ξ
      exact ⟨neg_lt_neg hmem.2, neg_lt_neg hmem.1⟩
    · intro hy
      have hmy : -y ∈ Ioo v_plus v_minus := ⟨lt_neg.mp hy.2, neg_lt.mp hy.1⟩
      exact ⟨viscousShockPhase γ α v_minus v_plus (-y), mem_univ _,
        by simp only [negV, viscousShockVolume_viscousShockPhase hγ hα hvp hmy, neg_neg]⟩
  have hc_neg : Continuous negV := continuous_iff_continuousAt.mpr fun ξ ↦ by
    refine hmono.continuousAt_of_image_mem_nhds univ_mem ?_
    rw [himg]
    have hmem := viscousShockVolume_mem_Ioo hγ hα hvp hvm ξ
    exact Ioo_mem_nhds (neg_lt_neg hmem.2) (neg_lt_neg hmem.1)
  have heq : viscousShockVolume γ α v_minus v_plus = fun ξ ↦ -negV ξ := by ext ξ; simp [negV]
  rw [heq]; exact hc_neg.neg

/-- Strict derivative $V'(\xi) = G(V(\xi))$ of `viscousShockVolume` at $\xi \in \mathbb{R}$. -/
theorem hasStrictDerivAt_viscousShockVolume {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (ξ : ℝ) :
    HasStrictDerivAt (viscousShockVolume γ α v_minus v_plus)
      (viscousShockVectorField γ α v_minus v_plus (viscousShockVolume γ α v_minus v_plus ξ)) ξ := by
  have hmem := viscousShockVolume_mem_Ioo hγ hα hvp hvm ξ
  have hinv := (hasStrictDerivAt_viscousShockPhase hγ hvp hmem).of_local_left_inverse
    (continuous_viscousShockVolume hγ hα hvp hvm).continuousAt
    (inv_ne_zero (viscousShockVectorField_neg hγ hvp hmem).ne)
    (Eventually.of_forall (viscousShockPhase_viscousShockVolume hγ hα hvp hvm))
  rwa [inv_inv] at hinv

/-- Pointwise derivative $V'(\xi) = G(V(\xi))$ of `viscousShockVolume`. -/
theorem hasDerivAt_viscousShockVolume {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (ξ : ℝ) :
    HasDerivAt (viscousShockVolume γ α v_minus v_plus)
      (viscousShockVectorField γ α v_minus v_plus (viscousShockVolume γ α v_minus v_plus ξ)) ξ :=
  (hasStrictDerivAt_viscousShockVolume hγ hα hvp hvm ξ).hasDerivAt

/-- Pointwise `deriv` formula $V'(\xi) = G(V(\xi))$ for `viscousShockVolume`. -/
theorem deriv_viscousShockVolume {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (ξ : ℝ) : deriv
      (viscousShockVolume γ α v_minus v_plus) ξ =
      viscousShockVectorField γ α v_minus v_plus (viscousShockVolume γ α v_minus v_plus ξ) :=
  (hasDerivAt_viscousShockVolume hγ hα hvp hvm ξ).deriv

/-- Strict negativity $V'(\xi) < 0$ of `deriv (viscousShockVolume ...)`. -/
theorem deriv_viscousShockVolume_neg {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (ξ : ℝ) :
    deriv (viscousShockVolume γ α v_minus v_plus) ξ < 0 :=
  deriv_viscousShockVolume hγ hα hvp hvm ξ ▸
    viscousShockVectorField_neg hγ hvp (viscousShockVolume_mem_Ioo hγ hα hvp hvm ξ)

/-- Pointwise derivative $U'(\xi) = -\sigma_1 V'(\xi)$ of `viscousShockVelocity`. -/
theorem hasDerivAt_viscousShockVelocity {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (u_minus ξ : ℝ) :
    HasDerivAt (viscousShockVelocity γ α v_minus u_minus v_plus)
      (-lagrangianShockSpeed1 γ v_minus v_plus *
        deriv (viscousShockVolume γ α v_minus v_plus) ξ) ξ := by
  rw [deriv_viscousShockVolume hγ hα hvp hvm ξ]
  exact ((((hasDerivAt_viscousShockVolume hγ hα hvp hvm ξ).sub_const v_minus).const_mul
    (lagrangianShockSpeed1 γ v_minus v_plus)).const_sub u_minus).congr_deriv (by ring)

/-- Pointwise `deriv` formula $U'(\xi) = -\sigma_1 V'(\xi)$ for `viscousShockVelocity`. -/
theorem deriv_viscousShockVelocity {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (u_minus ξ : ℝ) :
    deriv (viscousShockVelocity γ α v_minus u_minus v_plus) ξ =
      -lagrangianShockSpeed1 γ v_minus v_plus *
        deriv (viscousShockVolume γ α v_minus v_plus) ξ :=
  (hasDerivAt_viscousShockVelocity hγ hα hvp hvm u_minus ξ).deriv

/-- Strict negativity $U'(\xi) < 0$ of `deriv (viscousShockVelocity ...)`. -/
theorem deriv_viscousShockVelocity_neg {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (u_minus ξ : ℝ) :
    deriv (viscousShockVelocity γ α v_minus u_minus v_plus) ξ < 0 := by
  rw [deriv_viscousShockVelocity hγ hα hvp hvm u_minus ξ]
  exact mul_neg_of_pos_of_neg (neg_pos.mpr (lagrangianShockSpeed1_neg hγ hvp hvm))
    (deriv_viscousShockVolume_neg hγ hα hvp hvm ξ)

/-- Smoothness $V \in C^\infty(\mathbb{R})$ of the viscous $1$-shock volume profile. -/
theorem contDiff_viscousShockVolume {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) :
    ContDiff ℝ ∞ (viscousShockVolume γ α v_minus v_plus) := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr (continuous_viscousShockVolume hγ hα hvp hvm)
  | succ n ih =>
    rw [Nat.cast_add_one, contDiff_succ_iff_deriv]
    refine ⟨fun ξ ↦ (hasDerivAt_viscousShockVolume hγ hα hvp hvm ξ).differentiableAt,
      fun h ↦ by simp at h, ?_⟩
    have hdeq : deriv (viscousShockVolume γ α v_minus v_plus) =
        (viscousShockVectorField γ α v_minus v_plus) ∘ (viscousShockVolume γ α v_minus v_plus) :=
      funext (deriv_viscousShockVolume hγ hα hvp hvm)
    rw [hdeq]
    exact (contDiffOn_viscousShockVectorField γ α v_minus v_plus).comp_contDiff ih
      fun ξ ↦ hvp.trans (viscousShockVolume_mem_Ioo hγ hα hvp hvm ξ).1

/-- Smoothness $U \in C^\infty(\mathbb{R})$ of the viscous $1$-shock velocity profile. -/
theorem contDiff_viscousShockVelocity {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (u_minus : ℝ) :
    ContDiff ℝ ∞ (viscousShockVelocity γ α v_minus u_minus v_plus) :=
  contDiff_const.sub
    (contDiff_const.mul ((contDiff_viscousShockVolume hγ hα hvp hvm).sub contDiff_const))

/-- Exact autonomous Rankine–Hugoniot profile ODE satisfied by $V$:
$-\sigma_1 \frac{b_{\gamma,\alpha}(V(\xi))}{V(\xi)} V'(\xi) =
\sigma_1^2 (V(\xi) - v_-) + p_\gamma(V(\xi)) - p_\gamma(v_-)$. -/
theorem viscousShockVolume_rankineHugoniot_ode {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (ξ : ℝ) :
    -lagrangianShockSpeed1 γ v_minus v_plus *
        (polytropicViscosity γ α (viscousShockVolume γ α v_minus v_plus ξ) /
          viscousShockVolume γ α v_minus v_plus ξ) *
        deriv (viscousShockVolume γ α v_minus v_plus) ξ =
      lagrangianShockSpeed1 γ v_minus v_plus ^ 2 *
        (viscousShockVolume γ α v_minus v_plus ξ - v_minus) +
      polytropicPressure γ (viscousShockVolume γ α v_minus v_plus ξ) -
      polytropicPressure γ v_minus := by
  let Vξ := viscousShockVolume γ α v_minus v_plus ξ
  have hV_pos : 0 < Vξ := hvp.trans (viscousShockVolume_mem_Ioo hγ hα hvp hvm ξ).1
  have hσ_ne := (neg_pos.mpr (lagrangianShockSpeed1_neg hγ hvp hvm)).ne'
  have hpow_inv : Vξ ^ (-α - 1) * Vξ ^ (α + 1) = 1 := by
    rw [← Real.rpow_add hV_pos, show -α - 1 + (α + 1) = 0 by ring, Real.rpow_zero]
  rw [deriv_viscousShockVolume hγ hα hvp hvm ξ, polytropicViscosity_div_self γ α hV_pos,
    viscousShockVectorField_apply]
  change -lagrangianShockSpeed1 γ v_minus v_plus * (γ * Vξ ^ (-α - 1)) *
      ((Vξ ^ (α + 1) / (-lagrangianShockSpeed1 γ v_minus v_plus * γ)) *
        (lagrangianShockSpeed1 γ v_minus v_plus ^ 2 * (Vξ - v_minus) +
          polytropicPressure γ Vξ - polytropicPressure γ v_minus)) = _
  have hmul_eq : -lagrangianShockSpeed1 γ v_minus v_plus * (γ * Vξ ^ (-α - 1)) *
      (Vξ ^ (α + 1) / (-lagrangianShockSpeed1 γ v_minus v_plus * γ)) = 1 := by
    calc
      -lagrangianShockSpeed1 γ v_minus v_plus * (γ * Vξ ^ (-α - 1)) *
          (Vξ ^ (α + 1) / (-lagrangianShockSpeed1 γ v_minus v_plus * γ))
        = ((-lagrangianShockSpeed1 γ v_minus v_plus * γ) /
            (-lagrangianShockSpeed1 γ v_minus v_plus * γ)) *
          (Vξ ^ (-α - 1) * Vξ ^ (α + 1)) := by ring
      _ = 1 := by rw [div_self (mul_ne_zero hσ_ne hγ.ne'), hpow_inv, mul_one]
  rw [← mul_assoc, hmul_eq, one_mul]

/-- Integrated momentum flux identity
$\frac{b_{\gamma,\alpha}(V(\eta))}{V(\eta)} U'(\eta) =
\sigma_1^2 (V(\eta) - v_-) + p_\gamma(V(\eta)) - p_\gamma(v_-)$ for the viscous $1$-shock
profile. -/
theorem viscousShockFlux_eq {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (u_minus : ℝ) :
    (fun η ↦ (polytropicViscosity γ α (viscousShockVolume γ α v_minus v_plus η) /
        viscousShockVolume γ α v_minus v_plus η) *
      deriv (viscousShockVelocity γ α v_minus u_minus v_plus) η) =
    fun η ↦ lagrangianShockSpeed1 γ v_minus v_plus ^ 2 *
        (viscousShockVolume γ α v_minus v_plus η - v_minus) +
      polytropicPressure γ (viscousShockVolume γ α v_minus v_plus η) -
      polytropicPressure γ v_minus := by
  ext η
  rw [deriv_viscousShockVelocity hγ hα hvp hvm u_minus η,
    ← viscousShockVolume_rankineHugoniot_ode hγ hα hvp hvm η]
  ring

/-- Second-order travelling-wave momentum ODE satisfied by $(V, U)$:
$-\sigma_1 U'(\xi) + (p_\gamma \circ V)'(\xi) =
\bigl(\frac{b_{\gamma,\alpha}(V)}{V} U'\bigr)'(\xi)$. -/
theorem viscousShock_momentum_ode {γ α v_minus v_plus : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) (u_minus ξ : ℝ) :
    -lagrangianShockSpeed1 γ v_minus v_plus *
        deriv (viscousShockVelocity γ α v_minus u_minus v_plus) ξ +
      deriv (fun η ↦ polytropicPressure γ (viscousShockVolume γ α v_minus v_plus η)) ξ =
    deriv (fun η ↦
      (polytropicViscosity γ α (viscousShockVolume γ α v_minus v_plus η) /
        viscousShockVolume γ α v_minus v_plus η) *
      deriv (viscousShockVelocity γ α v_minus u_minus v_plus) η) ξ := by
  rw [viscousShockFlux_eq hγ hα hvp hvm u_minus]
  have hV_pos : 0 < viscousShockVolume γ α v_minus v_plus ξ :=
    hvp.trans (viscousShockVolume_mem_Ioo hγ hα hvp hvm ξ).1
  have hdV := hasDerivAt_viscousShockVolume hγ hα hvp hvm ξ
  have hdpV : HasDerivAt (fun η ↦ polytropicPressure γ (viscousShockVolume γ α v_minus v_plus η))
      (deriv (fun η ↦ polytropicPressure γ (viscousShockVolume γ α v_minus v_plus η)) ξ) ξ :=
    ((hasDerivAt_polytropicPressure γ hV_pos).comp ξ hdV).differentiableAt.hasDerivAt
  have hdlin : HasDerivAt
      (fun η ↦ lagrangianShockSpeed1 γ v_minus v_plus ^ 2 *
        (viscousShockVolume γ α v_minus v_plus η - v_minus))
      (lagrangianShockSpeed1 γ v_minus v_plus ^ 2 *
        deriv (viscousShockVolume γ α v_minus v_plus) ξ) ξ := by
    rw [deriv_viscousShockVolume hγ hα hvp hvm ξ]
    exact (hdV.sub_const v_minus).const_mul _
  have htot : HasDerivAt
      (fun η ↦ lagrangianShockSpeed1 γ v_minus v_plus ^ 2 *
          (viscousShockVolume γ α v_minus v_plus η - v_minus) +
        polytropicPressure γ (viscousShockVolume γ α v_minus v_plus η) -
        polytropicPressure γ v_minus)
      (lagrangianShockSpeed1 γ v_minus v_plus ^ 2 *
          deriv (viscousShockVolume γ α v_minus v_plus) ξ +
        deriv (fun η ↦ polytropicPressure γ (viscousShockVolume γ α v_minus v_plus η)) ξ) ξ :=
    (hdlin.add hdpV).sub_const (polytropicPressure γ v_minus)
  rw [htot.deriv, deriv_viscousShockVelocity hγ hα hvp hvm u_minus ξ]
  ring

end ViscousShockProfile

end CompressibleNavierStokes
