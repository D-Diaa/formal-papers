module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.NumberTheory.ModularForms.Derivative
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.NumberTheory.ModularForms.FaberPolynomial
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# The Fricke--Klein Hypergeometric Identity for Modular Forms

This module establishes the classical Fricke--Klein differential equation and hypergeometric
representation of the fourth root of the Eisenstein series $E_4$:
$$
  {}_2F_1\!\left(\frac{1}{12}, \frac{5}{12}; 1; \frac{1728}{j(\tau)}\right)
    = E_4(\tau)^{1/4},
  \qquad
  {}_2F_1\!\left(\frac{1}{12}, \frac{5}{12}; 1; \frac{1728}{j(\tau)}\right)^4
    = E_4(\tau)
$$
for all $\tau \in \mathbb{H}$ with sufficiently large $\mathrm{Im}\,\tau$, together with the
corresponding formal $q$-expansion identity in $\mathbb{C}\llbracket q\rrbracket$.

The proof avoids local inversion of the $j$-map: both
$H(\tau) = {}_2F_1(\tfrac{1}{12}, \tfrac{5}{12}; 1; 1728/j(\tau))$ and any local holomorphic
fourth root $u(\tau)$ of $E_4(\tau)$ satisfy the same regular-singular second-order linear
differential equation
$$
  D\!\left(\frac{E_4}{E_6} D f\right)
    = \frac{1728}{j} \cdot \frac{E_4^2}{E_6}
        \left(\frac{1}{2}\frac{E_4}{E_6} D f + \frac{5}{144} f\right)
$$
in the normalized derivative $D = \frac{1}{2\pi i}\frac{d}{d\tau} = q\frac{d}{dq}$.
In the $q$-coordinate around $q = 0$, the difference $W(q)$ between the cusp functions of $H$
and $E_4^{1/4}$ is analytic at $0$ with $W(0) = 0$ and satisfies the same linear ODE, forcing
its analytic order at $0$ to be $\infty$ and hence $W \equiv 0$ on a disc around $q = 0$.

## Main declarations

* `ModularForm.frickeKleinODE_eq_mul_gaussODE`: exact change of variables $t = 1728/y$ between
  the Fricke--Klein ODE in $y$ and Gauss's hypergeometric ODE with $(a, b, c) = (1/12, 5/12, 1)$.
* `ModularForm.ordinaryHypergeometric_frickeKleinODE`: $y \mapsto {}_2F_1(1/12, 5/12; 1; 1728/y)$
  solves the Fricke--Klein ODE for $y \neq 0$ and $\|1728/y\| < 1$.
* `ModularForm.frickeKlein_theta_ode_of_pow_four_eq_E₄` and
  `ModularForm.frickeKlein_theta_ode_ordinaryHypergeometric`: both local holomorphic fourth roots
  of $E_4$ and $\tau \mapsto {}_2F_1(1/12, 5/12; 1; 1728/j(\tau))$ satisfy the $D$-coordinate
  Fricke--Klein ODE.
* `ModularForm.exists_im_gt_ordinaryHypergeometric_eq_E₄_cpow`: existence of $Y_0 \in \mathbb{R}$
  above which $j(\tau) \neq 0$, $\|1728/j(\tau)\| < 1$,
  ${}_2F_1(1/12, 5/12; 1; 1728/j(\tau)) = E_4(\tau)^{1/4}$, and its fourth power equals $E_4(\tau)$.
* `ModularForm.qExpansion_ordinaryHypergeometric_fricke_pow_four`,
  `ModularForm.qExpansion_ordinaryHypergeometric_fricke_coeff_zero`,
  `ModularForm.qExpansion_ordinaryHypergeometric_fricke_coeff_one`: formal $q$-expansion
  identity and leading coefficients $1 + 60 q + \cdots$.
-/

public section

noncomputable section

open Complex Derivative EisensteinSeries Filter Function Topology UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm

namespace ModularForm

local notation "𝕢" => Function.Periodic.qParam
local notation "j" => TauCeti.ModularForm.j

/-! ### Change of variables `t = 1728 / y` in the Fricke--Klein ODE -/

/-- Exact change-of-variables identity `t = 1728 / y` relating the Fricke--Klein differential
operator in `y` to Gauss's hypergeometric differential operator with parameters `(1/12, 5/12, 1)`
in `t = 1728 / y`. -/
theorem frickeKleinODE_eq_mul_gaussODE {g : ℂ → ℂ} {y : ℂ} (hy : y ≠ 0)
    (hg1 : DifferentiableAt ℂ g (1728 / y)) (hg2 : DifferentiableAt ℂ (deriv g) (1728 / y))
    (hg_nhd : ∀ᶠ t in 𝓝 (1728 / y), DifferentiableAt ℂ g t) :
    y ^ 2 * (y - 1728) * deriv (deriv (fun z ↦ g (1728 / z))) y +
      y * (y - 864) * deriv (fun z ↦ g (1728 / z)) y - 60 * g (1728 / y) =
      1728 * ((1728 / y) * (1 - 1728 / y) * deriv (deriv g) (1728 / y) +
        (1 - (3 / 2 : ℂ) * (1728 / y)) * deriv g (1728 / y) -
        (5 / 144 : ℂ) * g (1728 / y)) := by
  let φ : ℂ → ℂ := fun z ↦ (1728 : ℂ) / z
  have hφ_deriv (z : ℂ) (hz : z ≠ 0) : HasDerivAt φ (-1728 / z ^ 2) z := by
    have h := (hasDerivAt_const z (1728 : ℂ)).fun_div (hasDerivAt_id z) hz
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring
  have h1_at (z : ℂ) (hz : z ≠ 0) (hgz : DifferentiableAt ℂ g (φ z)) :
      HasDerivAt (fun w ↦ g (φ w)) (deriv g (φ z) * (-1728 / z ^ 2)) z :=
    hgz.hasDerivAt.comp z (hφ_deriv z hz)
  have hd1 : deriv (fun z ↦ g (1728 / z)) y = deriv g (1728 / y) * (-1728 / y ^ 2) :=
    (h1_at y hy hg1).deriv
  have hd1_nhd : deriv (fun z ↦ g (1728 / z)) =ᶠ[𝓝 y]
      fun z ↦ deriv g (φ z) * (-1728 / z ^ 2) := by
    have hcont : ContinuousAt φ y := (hφ_deriv y hy).continuousAt
    filter_upwards [isOpen_ne.mem_nhds hy, hcont.eventually hg_nhd] with z hz hgz
    exact (h1_at z hz hgz).deriv
  have hfactor_deriv : HasDerivAt (fun z : ℂ ↦ (-1728 : ℂ) / z ^ 2) (3456 / y ^ 3) y := by
    have hsq : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    have hdiv := (hasDerivAt_const y (-1728 : ℂ)).fun_div hsq (pow_ne_zero 2 hy)
    refine hdiv.congr_deriv ?_
    field_simp [hy]
    ring
  have hd2_has : HasDerivAt (fun z ↦ deriv g (φ z) * (-1728 / z ^ 2))
      ((deriv (deriv g) (φ y) * (-1728 / y ^ 2)) * (-1728 / y ^ 2) +
        deriv g (φ y) * (3456 / y ^ 3)) y :=
    (hg2.hasDerivAt.comp y (hφ_deriv y hy)).mul hfactor_deriv
  have hd2 : deriv (deriv (fun z ↦ g (1728 / z))) y =
      deriv (deriv g) (1728 / y) * (-1728 / y ^ 2) ^ 2 + deriv g (1728 / y) * (3456 / y ^ 3) := by
    rw [hd1_nhd.deriv_eq, hd2_has.deriv]
    dsimp only [φ]
    ring
  rw [hd1, hd2]
  field_simp [hy]
  ring

private lemma one_add_nat_ne_zero (n : ℕ) : (1 : ℂ) + (n : ℂ) ≠ 0 := by
  have h : ((1 + n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simpa using h

/-- Concrete witness: ${}_2F_1(1/12, 5/12; 1; 0) = 1$. -/
theorem ordinaryHypergeometric_fricke_zero :
    ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1 (0 : ℂ) = 1 :=
  ordinaryHypergeometric_zero (1 / 12 : ℂ) (5 / 12) 1

/-- Concrete witness: the first derivative of ${}_2F_1(1/12, 5/12; 1; t)$ at $t = 0$ is
$5/144$ (giving $1728 \cdot (5/144) = 60$ for the linear $q$-coefficient). -/
theorem deriv_ordinaryHypergeometric_fricke_zero :
    deriv (ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1) (0 : ℂ) = 5 / 144 := by
  rw [deriv_ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) one_add_nat_ne_zero (by simp),
    ordinaryHypergeometric_zero]
  norm_num

/-- The Fricke--Klein hypergeometric function $y \mapsto {}_2F_1(1/12, 5/12; 1; 1728/y)$ satisfies
the Fricke--Klein differential equation whenever $y \neq 0$ and $\|1728/y\| < 1$. -/
theorem ordinaryHypergeometric_frickeKleinODE {y : ℂ} (hy0 : y ≠ 0) (hy : ‖(1728 : ℂ) / y‖ < 1) :
    y ^ 2 * (y - 1728) *
        deriv (deriv (fun z ↦ ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1 (1728 / z))) y +
      y * (y - 864) *
        deriv (fun z ↦ ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1 (1728 / z)) y -
      60 * ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1 (1728 / y) = 0 := by
  let g : ℂ → ℂ := ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1
  have hmem : (1728 : ℂ) / y ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hy
  have hga : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1) :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (1 / 12 : ℂ) (5 / 12) 1
  have hg1 : DifferentiableAt ℂ g (1728 / y) := (hga _ hmem).differentiableAt
  have hg2 : DifferentiableAt ℂ (deriv g) (1728 / y) := (hga _ hmem).deriv.differentiableAt
  have hg_nhd : ∀ᶠ t in 𝓝 ((1728 : ℂ) / y), DifferentiableAt ℂ g t := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with t ht
    exact (hga t ht).differentiableAt
  rw [frickeKleinODE_eq_mul_gaussODE hy0 hg1 hg2 hg_nhd]
  have hode := ordinaryHypergeometric_ode (1 / 12 : ℂ) (5 / 12) one_add_nat_ne_zero hy
  have h1 : (1 / 12 : ℂ) + 5 / 12 + 1 = 3 / 2 := by norm_num
  have h2 : (1 / 12 : ℂ) * (5 / 12) = 5 / 144 := by norm_num
  rw [h1, h2] at hode
  rw [show (1728 / y) * (1 - 1728 / y) * deriv (deriv g) (1728 / y) +
      (1 - (3 / 2 : ℂ) * (1728 / y)) * deriv g (1728 / y) -
      (5 / 144 : ℂ) * g (1728 / y) = 0 from hode, mul_zero]

/-! ### The Fricke--Klein `D`-coordinate ODE on the upper half-plane -/

/-- Algebraic identity `1728 / j τ = 1 - E₆ τ ^ 2 / E₄ τ ^ 3` whenever `E₄ τ ≠ 0`. -/
private lemma one_sub_E₆_sq_div_E₄_cube {τ : ℍ} (hE₄ : E₄ τ ≠ 0) :
    (1728 : ℂ) / j τ = 1 - E₆ τ ^ 2 / E₄ τ ^ 3 := by
  have hj0 : j τ ≠ 0 := by rwa [ne_eq, TauCeti.ModularForm.j_eq_zero_iff]
  have hΔ : (1728 : ℂ) * discriminant τ = E₄ τ ^ 3 - E₆ τ ^ 2 := by
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  rw [TauCeti.ModularForm.j_apply]
  field_simp [discriminant_ne_zero τ, hE₄]
  linear_combination hΔ

private lemma normalizedDerivOfComplex_eq_of_eventuallyEq {f g : ℍ → ℂ} {τ : ℍ}
    (hfg : f =ᶠ[𝓝 τ] g) : D f τ = D g τ := by
  obtain ⟨U, hU_fg, hU_open, hτU⟩ := eventually_nhds_iff.mp hfg
  have hcomp : f ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)] g ∘ ofComplex := by
    have hV_open : IsOpen ((↑) '' U : Set ℂ) :=
      UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU_open
    have hτV : (τ : ℂ) ∈ ((↑) '' U : Set ℂ) := ⟨τ, hτU, rfl⟩
    filter_upwards [hV_open.mem_nhds hτV] with w hw
    rcases hw with ⟨z, hzU, rfl⟩
    simp only [Function.comp_apply, ofComplex_apply]
    exact hU_fg z hzU
  simp only [normalizedDerivOfComplex, hcomp.deriv_eq]

private lemma hasDerivAt_comp_ofComplex_of_mdifferentiableAt {f : ℍ → ℂ} {τ : ℍ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f τ) :
    HasDerivAt (f ∘ ofComplex) (2 * Real.pi * Complex.I * D f τ) (τ : ℂ) := by
  have hd : DifferentiableAt ℂ (f ∘ ofComplex) (τ : ℂ) :=
    UpperHalfPlane.mdifferentiableAt_iff.mp hf
  refine hd.hasDerivAt.congr_deriv ?_
  simp only [normalizedDerivOfComplex]
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]

private lemma normalizedDerivOfComplex_mul_at {f g : ℍ → ℂ} {τ : ℍ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f τ) (hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g τ) :
    D (fun z ↦ f z * g z) τ = D f τ * g τ + f τ * D g τ := by
  have hdf := UpperHalfPlane.mdifferentiableAt_iff.mp hf
  have hdg := UpperHalfPlane.mdifferentiableAt_iff.mp hg
  have hcomp : (fun z ↦ f z * g z) ∘ ofComplex = (f ∘ ofComplex) * (g ∘ ofComplex) := rfl
  simp only [normalizedDerivOfComplex, hcomp, deriv_mul hdf hdg, Function.comp_apply,
    ofComplex_apply]
  ring

private lemma normalizedDerivOfComplex_div_at {f g : ℍ → ℂ} {τ : ℍ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f τ) (hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g τ)
    (hg0 : g τ ≠ 0) :
    D (fun z ↦ f z / g z) τ = (D f τ * g τ - f τ * D g τ) / g τ ^ 2 := by
  have hdf := UpperHalfPlane.mdifferentiableAt_iff.mp hf
  have hdg := UpperHalfPlane.mdifferentiableAt_iff.mp hg
  have hcomp : (fun z ↦ f z / g z) ∘ ofComplex = (f ∘ ofComplex) / (g ∘ ofComplex) := rfl
  have hg0' : (g ∘ ofComplex) (τ : ℂ) ≠ 0 := by simpa [ofComplex_apply] using hg0
  simp only [normalizedDerivOfComplex, hcomp, deriv_div hdf hdg hg0', Function.comp_apply,
    ofComplex_apply]
  ring

private lemma normalizedDerivOfComplex_pow_at {f : ℍ → ℂ} {τ : ℍ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f τ) (n : ℕ) :
    D (fun z ↦ f z ^ n) τ = (n : ℂ) * f τ ^ (n - 1) * D f τ := by
  have hdf := UpperHalfPlane.mdifferentiableAt_iff.mp hf
  have hcomp : (fun z ↦ f z ^ n) ∘ ofComplex = (f ∘ ofComplex) ^ n := rfl
  simp only [normalizedDerivOfComplex, hcomp, deriv_pow hdf n, Function.comp_apply,
    ofComplex_apply]
  ring

private lemma normalizedDerivOfComplex_inv_j_at {τ : ℍ} (hE₄ : E₄ τ ≠ 0) :
    D (fun z ↦ (1728 : ℂ) / j z) τ = ((1728 : ℂ) / j τ) * (E₆ τ / E₄ τ) := by
  have hj0 : j τ ≠ 0 := by rwa [ne_eq, TauCeti.ModularForm.j_eq_zero_iff]
  rw [normalizedDerivOfComplex_div_at mdifferentiableAt_const
    (TauCeti.ModularForm.j_mdifferentiable τ) hj0]
  have hDc : D (fun _ : ℍ ↦ (1728 : ℂ)) τ = 0 := congrFun (normalizedDerivOfComplex_const 1728) τ
  have hDj := congrFun normalizedDerivOfComplex_j τ
  rw [hDc, hDj, TauCeti.ModularForm.j_apply]
  field_simp [discriminant_ne_zero τ, hE₄]
  ring

/-- Any holomorphic function `u` on a neighborhood of `τ : ℍ` satisfying `u(z)^4 = E₄(z)` near `τ`
with `E₄(τ) ≠ 0` and `E₆(τ) ≠ 0` satisfies the Fricke--Klein `D`-coordinate differential equation
$$
  D\!\left(\frac{E_4}{E_6} D u\right)(\tau)
    = \frac{1728}{j(\tau)} \frac{E_4(\tau)^2}{E_6(\tau)}
        \left(\frac{1}{2}\frac{E_4(\tau)}{E_6(\tau)} D u(\tau) + \frac{5}{144} u(\tau)\right).
$$ -/
theorem frickeKlein_theta_ode_of_pow_four_eq_E₄ {u : ℍ → ℂ} {τ : ℍ}
    (hu_hol : ∀ᶠ z in 𝓝 τ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u z)
    (hu4 : ∀ᶠ z in 𝓝 τ, u z ^ 4 = E₄ z)
    (hE₄ : E₄ τ ≠ 0) (hE₆ : E₆ τ ≠ 0) :
    D (fun z ↦ (E₄ z / E₆ z) * D u z) τ =
      ((1728 : ℂ) / j τ) * (E₄ τ ^ 2 / E₆ τ) *
        ((1 / 2 : ℂ) * (E₄ τ / E₆ τ) * D u τ + (5 / 144 : ℂ) * u τ) := by
  have hE₄_nhd : ∀ᶠ z in 𝓝 τ, E₄ z ≠ 0 :=
    (ModularFormClass.holo E₄).continuous.continuousAt.eventually_ne hE₄
  have hE₆_nhd : ∀ᶠ z in 𝓝 τ, E₆ z ≠ 0 :=
    (ModularFormClass.holo E₆).continuous.continuousAt.eventually_ne hE₆
  have hDu_nhd : ∀ᶠ z in 𝓝 τ, D u z = u z * (E2 z - E₆ z / E₄ z) / 12 := by
    filter_upwards [hu_hol.eventually_nhds, hu4.eventually_nhds, hE₄_nhd] with z hz_hol hz4 hE4z
    have hz_hol' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u z := hz_hol.self_of_nhds
    have hz4' : u z ^ 4 = E₄ z := hz4.self_of_nhds
    have huz : u z ≠ 0 := fun h ↦ hE4z (by rw [← hz4', h]; norm_num)
    have hDpow : D (fun w ↦ u w ^ 4) z = D E₄ z :=
      normalizedDerivOfComplex_eq_of_eventuallyEq hz4
    rw [normalizedDerivOfComplex_pow_at hz_hol' 4] at hDpow
    have hDE4 := congrFun Derivative.normalizedDerivOfComplex_E₄ z
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul] at hDE4
    rw [hDE4] at hDpow
    have hu3 : u z ^ 3 = E₄ z / u z := by
      rw [eq_div_iff huz]
      simpa [pow_succ] using hz4'
    simp only [Nat.cast_ofNat, show (4 - 1 : ℕ) = 3 by rfl] at hDpow
    rw [hu3] at hDpow
    field_simp [huz, hE4z] at hDpow ⊢
    linear_combination hDpow
  have hDu_τ : D u τ = u τ * (E2 τ - E₆ τ / E₄ τ) / 12 := hDu_nhd.self_of_nhds
  have hprod_nhd : (fun z ↦ (E₄ z / E₆ z) * D u z) =ᶠ[𝓝 τ]
      fun z ↦ u z * (E2 z * E₄ z - E₆ z) / (12 * E₆ z) := by
    filter_upwards [hDu_nhd, hE₄_nhd, hE₆_nhd] with z hDuz hE4z hE6z
    rw [hDuz]
    field_simp [hE4z, hE6z]
  rw [normalizedDerivOfComplex_eq_of_eventuallyEq hprod_nhd]
  have hMD_u : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u τ := hu_hol.self_of_nhds
  have hMD_E2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) E2 τ := E2_mdifferentiable τ
  have hMD_E4 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) E₄ τ := ModularFormClass.holo E₄ τ
  have hMD_E6 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) E₆ τ := ModularFormClass.holo E₆ τ
  have hMD_sub : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ E2 z * E₄ z - E₆ z) τ :=
    (hMD_E2.mul hMD_E4).sub hMD_E6
  have hMD_num : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ u z * (E2 z * E₄ z - E₆ z)) τ :=
    hMD_u.mul hMD_sub
  have hMD_den : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ (12 : ℂ) * E₆ z) τ :=
    mdifferentiableAt_const.mul hMD_E6
  rw [normalizedDerivOfComplex_div_at hMD_num hMD_den (mul_ne_zero (by norm_num) hE₆)]
  have hD_num : D (fun z ↦ u z * (E2 z * E₄ z - E₆ z)) τ =
      D u τ * (E2 τ * E₄ τ - E₆ τ) +
        u τ * (D (fun z ↦ E2 z * E₄ z) τ - D E₆ τ) := by
    rw [normalizedDerivOfComplex_mul_at hMD_u hMD_sub]
    congr 2
    exact congrFun (normalizedDerivOfComplex_sub (E2 * E₄) E₆
      (E2_mdifferentiable.mul (ModularFormClass.holo E₄)) (ModularFormClass.holo E₆)) τ
  have hD_E2E4 : D (fun z ↦ E2 z * E₄ z) τ = D E2 τ * E₄ τ + E2 τ * D E₄ τ :=
    normalizedDerivOfComplex_mul_at hMD_E2 hMD_E4
  have hD_den : D (fun z ↦ (12 : ℂ) * E₆ z) τ = 12 * D E₆ τ := by
    simpa using normalizedDerivOfComplex_mul_at (f := fun _ ↦ (12 : ℂ)) (g := E₆)
      mdifferentiableAt_const hMD_E6
  rw [hD_num, hD_E2E4, hD_den]
  have hD2 := congrFun Derivative.normalizedDerivOfComplex_E₂ τ
  have hD4 := congrFun Derivative.normalizedDerivOfComplex_E₄ τ
  have hD6 := congrFun Derivative.normalizedDerivOfComplex_E₆ τ
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul] at hD2 hD4 hD6
  rw [hD2, hD4, hD6, hDu_τ, one_sub_E₆_sq_div_E₄_cube hE₄]
  field_simp [hE₄, hE₆]
  ring

/-- The modular hypergeometric function
$H(\tau) = {}_2F_1(1/12, 5/12; 1; 1728 / j(\tau))$ satisfies the exact same $D$-coordinate
Fricke--Klein differential equation whenever $E_4(\tau) \neq 0$, $E_6(\tau) \neq 0$, and
$\|1728 / j(\tau)\| < 1$. -/
theorem frickeKlein_theta_ode_ordinaryHypergeometric {τ : ℍ}
    (hE₄ : E₄ τ ≠ 0) (hE₆ : E₆ τ ≠ 0) (hj_norm : ‖(1728 : ℂ) / j τ‖ < 1) :
    D (fun z ↦ (E₄ z / E₆ z) *
        D (fun w ↦ ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1 (1728 / j w)) z) τ =
      ((1728 : ℂ) / j τ) * (E₄ τ ^ 2 / E₆ τ) *
        ((1 / 2 : ℂ) * (E₄ τ / E₆ τ) *
            D (fun w ↦ ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1 (1728 / j w)) τ +
          (5 / 144 : ℂ) * ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1 (1728 / j τ)) := by
  let g : ℂ → ℂ := ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1
  let t : ℍ → ℂ := fun z ↦ (1728 : ℂ) / j z
  let H : ℍ → ℂ := fun z ↦ g (t z)
  have hga : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1) :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (1 / 12 : ℂ) (5 / 12) 1
  have hE₄_nhd : ∀ᶠ z in 𝓝 τ, E₄ z ≠ 0 :=
    (ModularFormClass.holo E₄).continuous.continuousAt.eventually_ne hE₄
  have hE₆_nhd : ∀ᶠ z in 𝓝 τ, E₆ z ≠ 0 :=
    (ModularFormClass.holo E₆).continuous.continuousAt.eventually_ne hE₆
  have hj_cont : ContinuousAt t τ := by
    have hj0 : j τ ≠ 0 := by rwa [ne_eq, TauCeti.ModularForm.j_eq_zero_iff]
    exact continuousAt_const.div TauCeti.ModularForm.j_mdifferentiable.continuous.continuousAt hj0
  have ht_ball : ∀ᶠ z in 𝓝 τ, t z ∈ Metric.ball (0 : ℂ) 1 :=
    hj_cont.eventually (Metric.isOpen_ball.mem_nhds (by
      simpa [t, Metric.mem_ball, dist_zero_right] using hj_norm))
  have hDH_nhd : ∀ᶠ z in 𝓝 τ, D H z = deriv g (t z) * (t z * (E₆ z / E₄ z)) := by
    filter_upwards [hE₄_nhd, ht_ball] with z hE4z htz
    have hjz0 : j z ≠ 0 := by rwa [ne_eq, TauCeti.ModularForm.j_eq_zero_iff]
    have ht_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) t z :=
      mdifferentiableAt_const.div (TauCeti.ModularForm.j_mdifferentiable z) hjz0
    have hdt : HasDerivAt (t ∘ ofComplex) (2 * Real.pi * Complex.I * D t z) (z : ℂ) :=
      hasDerivAt_comp_ofComplex_of_mdifferentiableAt ht_md
    have hdg : HasDerivAt g (deriv g (t z)) ((t ∘ ofComplex) (z : ℂ)) := by
      simpa [ofComplex_apply] using (hga (t z) htz).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (H ∘ ofComplex)
        (deriv g (t z) * (2 * Real.pi * Complex.I * D t z)) (z : ℂ) :=
      hdg.comp (z : ℂ) hdt
    change (2 * Real.pi * Complex.I)⁻¹ * deriv (H ∘ ofComplex) (z : ℂ) = _
    rw [hcomp.deriv, normalizedDerivOfComplex_inv_j_at hE4z]
    dsimp only [t]
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero, hjz0, hE4z]
  have hDH_τ : D H τ = deriv g (t τ) * (t τ * (E₆ τ / E₄ τ)) := hDH_nhd.self_of_nhds
  have hprod_nhd : (fun z ↦ (E₄ z / E₆ z) * D H z) =ᶠ[𝓝 τ]
      fun z ↦ t z * deriv g (t z) := by
    filter_upwards [hDH_nhd, hE₄_nhd, hE₆_nhd] with z hDHz hE4z hE6z
    rw [hDHz]
    field_simp [hE4z, hE6z]
  change D (fun z ↦ (E₄ z / E₆ z) * D H z) τ =
    t τ * (E₄ τ ^ 2 / E₆ τ) * ((1 / 2 : ℂ) * (E₄ τ / E₆ τ) * D H τ + (5 / 144 : ℂ) * g (t τ))
  rw [normalizedDerivOfComplex_eq_of_eventuallyEq hprod_nhd]
  have hjτ0 : j τ ≠ 0 := by rwa [ne_eq, TauCeti.ModularForm.j_eq_zero_iff]
  have ht_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) t τ :=
    mdifferentiableAt_const.div (TauCeti.ModularForm.j_mdifferentiable τ) hjτ0
  have hdt : HasDerivAt (t ∘ ofComplex) (2 * Real.pi * Complex.I * D t τ) (τ : ℂ) :=
    hasDerivAt_comp_ofComplex_of_mdifferentiableAt ht_md
  have ht_mem : t τ ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [t, Metric.mem_ball, dist_zero_right] using hj_norm
  have hdg1 : HasDerivAt (fun w ↦ w * deriv g w)
      (1 * deriv g (t τ) + t τ * deriv (deriv g) (t τ)) ((t ∘ ofComplex) (τ : ℂ)) := by
    have hmul := (hasDerivAt_id (t τ)).fun_mul (hga (t τ) ht_mem).deriv.differentiableAt.hasDerivAt
    simpa [ofComplex_apply] using hmul
  have hD_t_dg : D (fun z ↦ t z * deriv g (t z)) τ =
      (deriv g (t τ) + t τ * deriv (deriv g) (t τ)) * (t τ * (E₆ τ / E₄ τ)) := by
    have hcomp := hdg1.comp (τ : ℂ) hdt
    change (2 * Real.pi * Complex.I)⁻¹ *
        deriv ((fun w ↦ w * deriv g w) ∘ (t ∘ ofComplex)) (τ : ℂ) = _
    rw [hcomp.deriv, normalizedDerivOfComplex_inv_j_at hE₄]
    dsimp only [t]
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero, hjτ0, hE₄]
  rw [hD_t_dg, hDH_τ]
  have hode := ordinaryHypergeometric_ode (1 / 12 : ℂ) (5 / 12) one_add_nat_ne_zero hj_norm
  have h1 : (1 / 12 : ℂ) + 5 / 12 + 1 = 3 / 2 := by norm_num
  have h2 : (1 / 12 : ℂ) * (5 / 12) = 5 / 144 := by norm_num
  rw [h1, h2] at hode
  have hgauss : t τ * (1 - t τ) * deriv (deriv g) (t τ) +
      (1 - (3 / 2 : ℂ) * t τ) * deriv g (t τ) - (5 / 144 : ℂ) * g (t τ) = 0 := by
    simpa only [g, t] using hode
  have hE6_sq : E₆ τ ^ 2 = E₄ τ ^ 3 * (1 - t τ) := by
    have h1sub : 1 - t τ = E₆ τ ^ 2 / E₄ τ ^ 3 := by
      dsimp only [t]
      rw [one_sub_E₆_sq_div_E₄_cube hE₄]
      ring
    rw [h1sub]
    field_simp [hE₄]
  have hmain : (deriv g (t τ) + t τ * deriv (deriv g) (t τ)) * (t τ * (E₆ τ / E₄ τ)) -
      t τ * (E₄ τ ^ 2 / E₆ τ) *
        ((1 / 2 : ℂ) * (E₄ τ / E₆ τ) * (deriv g (t τ) * (t τ * (E₆ τ / E₄ τ))) +
          (5 / 144 : ℂ) * g (t τ)) = 0 := by
    have hclear : E₄ τ * E₆ τ *
        ((deriv g (t τ) + t τ * deriv (deriv g) (t τ)) * (t τ * (E₆ τ / E₄ τ)) -
          t τ * (E₄ τ ^ 2 / E₆ τ) *
            ((1 / 2 : ℂ) * (E₄ τ / E₆ τ) * (deriv g (t τ) * (t τ * (E₆ τ / E₄ τ))) +
              (5 / 144 : ℂ) * g (t τ))) =
        E₄ τ ^ 3 * t τ * (t τ * (1 - t τ) * deriv (deriv g) (t τ) +
          (1 - (3 / 2 : ℂ) * t τ) * deriv g (t τ) - (5 / 144 : ℂ) * g (t τ)) := by
      have h1_eq : E₄ τ * E₆ τ *
          ((deriv g (t τ) + t τ * deriv (deriv g) (t τ)) * (t τ * (E₆ τ / E₄ τ)) -
            t τ * (E₄ τ ^ 2 / E₆ τ) *
              ((1 / 2 : ℂ) * (E₄ τ / E₆ τ) * (deriv g (t τ) * (t τ * (E₆ τ / E₄ τ))) +
                (5 / 144 : ℂ) * g (t τ))) =
          (deriv g (t τ) + t τ * deriv (deriv g) (t τ)) * t τ * E₆ τ ^ 2 -
            (1 / 2 : ℂ) * t τ ^ 2 * E₄ τ ^ 3 * deriv g (t τ) -
            (5 / 144 : ℂ) * t τ * E₄ τ ^ 3 * g (t τ) := by
        field_simp [hE₄, hE₆]
        ring
      rw [h1_eq, hE6_sq]
      ring
    rw [hgauss, mul_zero] at hclear
    exact (mul_eq_zero.mp hclear).resolve_left (mul_ne_zero hE₄ hE₆)
  exact sub_eq_zero.mp hmain

/-! ### Uniqueness in the `q`-coordinate and the Fricke--Klein identity -/

/-- An analytic function `W` at `0 : ℂ` vanishing at `0` and satisfying a regular-singular
homogeneous linear ODE `θ (a · θ W) = q · (b · θ W + c · W)` with `a(0) ≠ 0` (where
`θ f(q) = q · f'(q)`) vanishes identically on a neighborhood of `0`. -/
private lemma eventually_eq_zero_of_regular_singular_ode {W a b c : ℂ → ℂ}
    (hW : AnalyticAt ℂ W 0) (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (hc : AnalyticAt ℂ c 0) (hW0 : W 0 = 0) (ha0 : a 0 ≠ 0)
    (hode : ∀ᶠ q in 𝓝 (0 : ℂ),
      q * deriv (fun w ↦ a w * (w * deriv W w)) q =
        q * (b q * (q * deriv W q) + c q * W q)) :
    W =ᶠ[𝓝 (0 : ℂ)] 0 := by
  by_contra hne
  have hord_ne_top : analyticOrderAt W 0 ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]
    exact hne
  obtain ⟨g, hg_an, hg0, hWg⟩ := hW.analyticOrderAt_ne_top.mp hord_ne_top
  set n : ℕ := analyticOrderNatAt W 0
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    have h0 := hWg.self_of_nhds
    simp [hn_eq, hW0] at h0
    exact hg0 h0.symm
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hn_pos.ne'
  have hW_ev : W =ᶠ[𝓝 (0 : ℂ)] fun q ↦ q ^ n * g q := by
    filter_upwards [hWg] with q hq
    simpa [sub_zero, smul_eq_mul] using hq
  -- Compute `q * deriv W q = q ^ n * (n * g q + q * deriv g q)` near `0`.
  have hθW_ev : ∀ᶠ q in 𝓝 (0 : ℂ),
      q * deriv W q = q ^ n * ((n : ℂ) * g q + q * deriv g q) := by
    filter_upwards [hW_ev.eventually_nhds, hg_an.eventually_analyticAt] with q hWq hgq
    have hWq' : W =ᶠ[𝓝 q] fun w ↦ w ^ n * g w := hWq
    have hd : HasDerivAt (fun w : ℂ ↦ w ^ n * g w)
        ((n : ℂ) * q ^ (n - 1) * g q + q ^ n * deriv g q) q :=
      (hasDerivAt_pow n q).mul hgq.differentiableAt.hasDerivAt
    rw [hWq'.deriv_eq, hd.deriv, hm, Nat.add_sub_cancel, pow_succ]
    ring
  let h : ℂ → ℂ := fun q ↦ a q * ((n : ℂ) * g q + q * deriv g q)
  have hh_an : AnalyticAt ℂ h 0 :=
    ha.mul ((analyticAt_const.mul hg_an).add (analyticAt_id.mul hg_an.deriv))
  have hh0 : h 0 = (n : ℂ) * a 0 * g 0 := by
    simp only [h, zero_mul, add_zero]
    ring
  have haθW_ev : (fun q ↦ a q * (q * deriv W q)) =ᶠ[𝓝 (0 : ℂ)] fun q ↦ q ^ n * h q := by
    filter_upwards [hθW_ev] with q hq
    rw [hq]
    dsimp only [h]
    ring
  have hLHS_ev : ∀ᶠ q in 𝓝 (0 : ℂ),
      q * deriv (fun w ↦ a w * (w * deriv W w)) q =
        q ^ n * ((n : ℂ) * h q + q * deriv h q) := by
    filter_upwards [haθW_ev.eventually_nhds, hh_an.eventually_analyticAt] with q hq hhq
    have hq' : (fun w ↦ a w * (w * deriv W w)) =ᶠ[𝓝 q] fun w ↦ w ^ n * h w := hq
    have hd : HasDerivAt (fun w : ℂ ↦ w ^ n * h w)
        ((n : ℂ) * q ^ (n - 1) * h q + q ^ n * deriv h q) q :=
      (hasDerivAt_pow n q).mul hhq.differentiableAt.hasDerivAt
    rw [hq'.deriv_eq, hd.deriv, hm, Nat.add_sub_cancel, pow_succ]
    ring
  let R : ℂ → ℂ := fun q ↦ b q * ((n : ℂ) * g q + q * deriv g q) + c q * g q
  have hR_cont : ContinuousAt R 0 :=
    (hb.continuousAt.mul ((continuousAt_const.mul hg_an.continuousAt).add
      (continuousAt_id.mul hg_an.deriv.continuousAt))).add (hc.continuousAt.mul hg_an.continuousAt)
  have hlead_ev : ∀ᶠ q in 𝓝[≠] (0 : ℂ),
      (n : ℂ) * h q + q * deriv h q = q * R q := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hode.and (hLHS_ev.and (hθW_ev.and hW_ev)))] with q hq0 hq
    rcases hq with ⟨hodeq, hLHSq, hθWq, hWq⟩
    have hq0' : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq0
    have hqn0 : q ^ n ≠ 0 := pow_ne_zero n hq0'
    rw [hLHSq, hθWq, hWq] at hodeq
    have hfac : q ^ n * ((n : ℂ) * h q + q * deriv h q) = q ^ n * (q * R q) := by
      rw [hodeq]
      dsimp only [R]
      ring
    exact mul_left_cancel₀ hqn0 hfac
  have hLHS_cont : ContinuousAt (fun q ↦ (n : ℂ) * h q + q * deriv h q) 0 :=
    (continuousAt_const.mul hh_an.continuousAt).add (continuousAt_id.mul hh_an.deriv.continuousAt)
  have hRHS_cont : ContinuousAt (fun q ↦ q * R q) 0 := continuousAt_id.mul hR_cont
  have hlim_eq : (n : ℂ) * h 0 + 0 * deriv h 0 = 0 * R 0 :=
    tendsto_nhds_unique_of_eventuallyEq
      (hLHS_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (hRHS_cont.tendsto.mono_left nhdsWithin_le_nhds) hlead_ev
  rw [zero_mul, add_zero, zero_mul, hh0] at hlim_eq
  have hnℂ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hprod0 : (n : ℂ) * ((n : ℂ) * a 0 * g 0) = 0 := hlim_eq
  rcases mul_eq_zero.mp hprod0 with h1 | h2
  · exact hnℂ h1
  · rcases mul_eq_zero.mp h2 with h3 | h4
    · rcases mul_eq_zero.mp h3 with h5 | h6
      · exact hnℂ h5
      · exact ha0 h6
    · exact hg0 h4

/-- Off `q = 0` inside `ball 0 (exp (-2πA))`,
`cuspFunction 1 (D f) q = q * deriv (cuspFunction 1 f) q` for any `1`-periodic function
holomorphic above height `A ≥ 0` and bounded at `i∞`. -/
private lemma cuspFunction_normalizedDerivOfComplex_eventuallyEq {f : ℍ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hper : ∀ z : ℍ, A < z.im → f ((1 : ℝ) +ᵥ z) = f z)
    (hhol : ∀ z : ℍ, A < z.im → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z)
    (hbdd : IsBoundedAtImInfty f) :
    cuspFunction 1 (D f) =ᶠ[𝓝[≠] (0 : ℂ)] fun q ↦ q * deriv (cuspFunction 1 f) q := by
  have hdiff := TauCeti.UpperHalfPlane.differentiableOn_cuspFunction_of_lt_im one_pos hA hper hhol
    hbdd
  have hr_pos : 0 < Real.exp (-2 * Real.pi * A / 1) := Real.exp_pos _
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr_pos)] with q hq0 hqb
  have hq : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq0
  have hq_norm : ‖q‖ < Real.exp (-2 * Real.pi * A / 1) := mem_ball_zero_iff.mp hqb
  have himA : A < (Function.Periodic.invQParam 1 q).im := by
    rwa [← Function.Periodic.norm_qParam_lt_iff one_pos,
      Function.Periodic.qParam_right_inv one_ne_zero hq]
  have him : 0 < (Function.Periodic.invQParam 1 q).im := hA.trans_lt himA
  set τ : ℍ := ⟨Function.Periodic.invQParam 1 q, him⟩
  have hqτ : 𝕢 1 (τ : ℂ) = q := Function.Periodic.qParam_right_inv one_ne_zero hq
  rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq, ofComplex_apply_of_im_pos him]
  have hev : f ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)] (cuspFunction 1 f) ∘ (𝕢 1) := by
    have hopen : IsOpen {w : ℂ | A < w.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hopen.mem_nhds himA] with w hw
    have hw0 : 0 < w.im := hA.trans_lt hw
    rw [Function.comp_apply, Function.comp_apply, ofComplex_apply_of_im_pos hw0,
      ← TauCeti.UpperHalfPlane.cuspFunction_qParam_of_lt_im (f := f) one_pos hper
        (z := ⟨w, hw0⟩) hw]
    rfl
  have hd1 : DifferentiableAt ℂ (cuspFunction 1 f) (𝕢 1 (τ : ℂ)) :=
    hqτ ▸ hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hqb)
  have hd2 : HasDerivAt (𝕢 1) (2 * Real.pi * Complex.I * 𝕢 1 (τ : ℂ)) (τ : ℂ) := by
    simpa [mul_comm, Complex.ofReal_one, div_one] using
      TauCeti.Periodic.hasDerivAt_qParam 1 (τ : ℂ)
  rw [normalizedDerivOfComplex, hev.deriv_eq, (hd1.hasDerivAt.comp (τ : ℂ) hd2).deriv, hqτ]
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]

private lemma tendsto_E₄_cpow_quarter_atImInfty :
    Tendsto (fun τ : ℍ ↦ (E₄ τ) ^ ((1 : ℂ) / 4)) atImInfty (𝓝 1) := by
  have hcp : ContinuousAt (fun z : ℂ ↦ z ^ ((1 : ℂ) / 4)) 1 :=
    continuousAt_cpow_const (Or.inl (by simp))
  have h := hcp.tendsto.comp (EisensteinSeries.tendsto_E_atImInfty (k := 4))
  simpa only [Function.comp_def, Complex.one_cpow] using h

private lemma cpow_quarter_pow_four (z : ℂ) : (z ^ ((1 : ℂ) / 4)) ^ 4 = z := by
  have h := Complex.cpow_nat_inv_pow z (by decide : (4 : ℕ) ≠ 0)
  simpa only [one_div, Nat.cast_ofNat] using h

private lemma tendsto_fricke_param_atImInfty :
    Tendsto (fun τ : ℍ ↦ (1728 : ℂ) / j τ) atImInfty (𝓝 0) := by
  have hdiv := ((UpperHalfPlane.qParam_tendsto_atImInfty one_pos).const_mul (1728 : ℂ)).div
    TauCeti.ModularForm.tendsto_qParam_mul_j_atImInfty one_ne_zero
  simp only [mul_zero, zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [TauCeti.ModularForm.tendsto_qParam_mul_j_atImInfty.eventually_ne
    one_ne_zero] with τ hτ
  have hq0 : 𝕢 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hj0 : j τ ≠ 0 := right_ne_zero_of_mul hτ
  simp only [Pi.div_apply]
  field_simp [hq0, hj0]

private lemma exists_height_fricke_domain :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ τ : ℍ, A < τ.im →
      0 < (E₄ τ).re ∧ E₆ τ ≠ 0 ∧ j τ ≠ 0 ∧ ‖(1728 : ℂ) / j τ‖ < 1 / 2 := by
  have hE₄_lim : Tendsto (fun τ : ℍ ↦ E₄ τ) atImInfty (𝓝 1) :=
    EisensteinSeries.tendsto_E_atImInfty (k := 4)
  have hE₆_lim : Tendsto (fun τ : ℍ ↦ E₆ τ) atImInfty (𝓝 1) :=
    EisensteinSeries.tendsto_E_atImInfty (k := 6)
  have h1 : ∀ᶠ τ in atImInfty, 0 < (E₄ τ).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp hE₄_lim).eventually
      (Ioi_mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re))
  have h2 : ∀ᶠ τ in atImInfty, E₆ τ ≠ 0 := hE₆_lim.eventually_ne one_ne_zero
  have h3 : ∀ᶠ τ in atImInfty, j τ ≠ 0 := by
    filter_upwards [TauCeti.ModularForm.tendsto_qParam_mul_j_atImInfty.eventually_ne
      one_ne_zero] with τ hτ
    exact right_ne_zero_of_mul hτ
  have h4 : ∀ᶠ τ in atImInfty, ‖(1728 : ℂ) / j τ‖ < 1 / 2 := by
    have hnorm : Tendsto (fun τ : ℍ ↦ ‖(1728 : ℂ) / j τ‖) atImInfty (𝓝 0) := by
      simpa using tendsto_fricke_param_atImInfty.norm
    exact hnorm.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev : ∀ᶠ τ in atImInfty,
      0 < (E₄ τ).re ∧ E₆ τ ≠ 0 ∧ j τ ≠ 0 ∧ ‖(1728 : ℂ) / j τ‖ < 1 / 2 := by
    filter_upwards [h1, h2, h3, h4] with τ h1τ h2τ h3τ h4τ
    exact ⟨h1τ, h2τ, h3τ, h4τ⟩
  obtain ⟨A₀, hA₀⟩ := (atImInfty_mem _).mp hev
  exact ⟨max A₀ 0, le_max_right _ _, fun τ hτ ↦ hA₀ τ ((le_max_left A₀ 0).trans hτ.le)⟩

private lemma cuspFunction_zero_eq_of_tendsto {f : ℍ → ℂ} {A : ℝ} {L : ℂ}
    (hf_an : AnalyticAt ℂ (cuspFunction 1 f) 0)
    (hf_per : ∀ τ : ℍ, A < τ.im → f ((1 : ℝ) +ᵥ τ) = f τ)
    (hf_lim : Tendsto f atImInfty (𝓝 L)) :
    cuspFunction 1 f 0 = L := by
  have htend : Tendsto (fun τ : ℍ ↦ cuspFunction 1 f (𝕢 1 τ)) atImInfty
      (𝓝 (cuspFunction 1 f 0)) :=
    hf_an.continuousAt.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)
  have hev : ∀ᶠ τ : ℍ in atImInfty, cuspFunction 1 f (𝕢 1 τ) = f τ :=
    (atImInfty_mem _).mpr ⟨A + 1, fun τ hτ ↦
      TauCeti.UpperHalfPlane.cuspFunction_qParam_of_lt_im (f := f) one_pos hf_per (by linarith)⟩
  exact tendsto_nhds_unique (htend.congr' hev) hf_lim

/-- Transfer the `D`-coordinate Fricke--Klein ODE from `{τ : ℍ | A < τ.im}` to the `q`-coordinate
on a punctured neighborhood of `q = 0`. -/
private lemma cuspFunction_fricke_ode_of_theta_ode {f : ℍ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hA_prop : ∀ τ : ℍ, A < τ.im → E₆ τ ≠ 0 ∧ j τ ≠ 0)
    (hf_per : ∀ z : ℍ, A < z.im → f ((1 : ℝ) +ᵥ z) = f z)
    (hf_hol : ∀ z : ℍ, A < z.im → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z)
    (hf_an0 : AnalyticAt ℂ (cuspFunction 1 f) 0)
    (hf_Dcusp : cuspFunction 1 (D f) =ᶠ[𝓝[≠] (0 : ℂ)] fun q ↦ q * deriv (cuspFunction 1 f) q)
    (hf_ode : ∀ τ : ℍ, A < τ.im →
      D (fun z ↦ (E₄ z / E₆ z) * D f z) τ =
        ((1728 : ℂ) / j τ) * (E₄ τ ^ 2 / E₆ τ) *
          ((1 / 2 : ℂ) * (E₄ τ / E₆ τ) * D f τ + (5 / 144 : ℂ) * f τ)) :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ),
      q * deriv (fun w ↦ (cuspFunction 1 E₄ w / cuspFunction 1 E₆ w) *
          (w * deriv (cuspFunction 1 f) w)) q =
        q * ((((1728 : ℂ) / cuspFunction 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ) q) *
            (cuspFunction 1 E₄ q ^ 2 / cuspFunction 1 E₆ q) *
            ((1 / 2 : ℂ) * (cuspFunction 1 E₄ q / cuspFunction 1 E₆ q))) *
            (q * deriv (cuspFunction 1 f) q) +
          (((1728 : ℂ) / cuspFunction 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ) q) *
            (cuspFunction 1 E₄ q ^ 2 / cuspFunction 1 E₆ q) * (5 / 144 : ℂ)) *
            cuspFunction 1 f q) := by
  let cE₄ : ℂ → ℂ := cuspFunction 1 E₄
  let cE₆ : ℂ → ℂ := cuspFunction 1 E₆
  let a : ℂ → ℂ := fun q ↦ cE₄ q / cE₆ q
  have hcE₄_an : AnalyticAt ℂ cE₄ 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hcE₆_an : AnalyticAt ℂ cE₆ 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL
  have hcE₆_0 : cE₆ 0 = 1 := by
    simpa [cE₆, UpperHalfPlane.qExpansion_coeff] using
      EisensteinSeries.E_qExpansion_coeff_zero (k := 6) (by norm_num) ⟨3, rfl⟩
  have ha_an : AnalyticAt ℂ a 0 := hcE₄_an.div hcE₆_an (by rw [hcE₆_0]; exact one_ne_zero)
  let F : ℍ → ℂ := fun z ↦ (E₄ z / E₆ z) * D f z
  have hF_cusp : cuspFunction 1 F =ᶠ[𝓝[≠] (0 : ℂ)]
      fun q ↦ a q * (q * deriv (cuspFunction 1 f) q) := by
    filter_upwards [hf_Dcusp, self_mem_nhdsWithin] with q hqD hq0
    have hq : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq0
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq]
    dsimp only [F, a, cE₄, cE₆]
    rw [← TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq E₄,
      ← TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq E₆,
      ← TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq (D f), hqD]
  have hF_an : AnalyticAt ℂ (fun q ↦ a q * (q * deriv (cuspFunction 1 f) q)) 0 :=
    ha_an.mul (analyticAt_id.mul hf_an0.deriv)
  have hF_nhds : cuspFunction 1 F =ᶠ[𝓝 (0 : ℂ)]
      fun q ↦ a q * (q * deriv (cuspFunction 1 f) q) :=
    TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt hF_cusp hF_an.continuousAt
  have hF_per : ∀ z : ℍ, A < z.im → F ((1 : ℝ) +ᵥ z) = F z := fun z hz ↦ by
    have hDf_vadd : D f ((1 : ℝ) +ᵥ z) = D f z := by
      have hopen : IsOpen {w : ℂ | A < w.im} := isOpen_lt continuous_const Complex.continuous_im
      have hev : (fun w ↦ (f ∘ ofComplex) (w + 1)) =ᶠ[𝓝 (z : ℂ)] (f ∘ ofComplex) := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        have hw0 : 0 < w.im := hA.trans_lt hw
        have hw1 : 0 < (w + 1).im := by simpa using hw0
        rw [Function.comp_apply, Function.comp_apply, ofComplex_apply_of_im_pos hw0,
          ofComplex_apply_of_im_pos hw1]
        have hadd : (⟨w + 1, hw1⟩ : ℍ) = (1 : ℝ) +ᵥ (⟨w, hw0⟩ : ℍ) := by ext; simp [add_comm]
        rw [hadd, hf_per ⟨w, hw0⟩ hw]
      simp only [normalizedDerivOfComplex, coe_vadd, Complex.ofReal_one]
      congr 1
      have hshift := hev.deriv_eq
      rw [deriv_comp_add_const (f ∘ ofComplex) (1 : ℂ) (z : ℂ)] at hshift
      simpa [add_comm] using hshift
    have hE4_v := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods E₄ z one_mem_strictPeriods_SL
    have hE6_v := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods E₆ z one_mem_strictPeriods_SL
    simp only [F, hE4_v, hE6_v, hDf_vadd]
  have hF_hol : ∀ z : ℍ, A < z.im → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F z := fun z hz ↦ by
    have ⟨hE6z, _⟩ := hA_prop z hz
    have hDf_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D f) z := by
      rw [UpperHalfPlane.mdifferentiableAt_iff]
      have hopen : IsOpen {w : ℂ | A < w.im} := isOpen_lt continuous_const Complex.continuous_im
      have hf_diffOn : DifferentiableOn ℂ (f ∘ ofComplex) {w : ℂ | A < w.im} := fun w hw ↦
        (UpperHalfPlane.mdifferentiableAt_iff.mp
          (hf_hol ⟨w, hA.trans_lt hw⟩ hw)).differentiableWithinAt
      have hder : DifferentiableAt ℂ (fun w ↦ (2 * Real.pi * Complex.I)⁻¹ *
          deriv (f ∘ ofComplex) w) (z : ℂ) :=
        ((hf_diffOn.deriv hopen).differentiableAt (hopen.mem_nhds hz)).const_mul _
      refine hder.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hz] with w hw
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos (hA.trans_lt hw),
        normalizedDerivOfComplex]
    exact ((ModularFormClass.holo E₄ z).div (ModularFormClass.holo E₆ z) hE6z).mul hDf_md
  have hF_bdd : IsBoundedAtImInfty F := by
    have hF_lim : Tendsto F atImInfty (𝓝 0) := by
      have htend : Tendsto (fun τ : ℍ ↦ cuspFunction 1 F (𝕢 1 τ)) atImInfty
          (𝓝 (cuspFunction 1 F 0)) :=
        (hF_an.congr hF_nhds.symm).continuousAt.tendsto.comp
          (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)
      have hF0 : cuspFunction 1 F 0 = 0 := by rw [hF_nhds.self_of_nhds]; simp
      rw [hF0] at htend
      refine htend.congr' ((atImInfty_mem _).mpr ⟨A + 1, fun τ hτ ↦
        TauCeti.UpperHalfPlane.cuspFunction_qParam_of_lt_im (f := F) one_pos hF_per (by linarith)⟩)
    exact hF_lim.isBigO_one ℝ
  have hDF_cusp := cuspFunction_normalizedDerivOfComplex_eventuallyEq hA hF_per hF_hol hF_bdd
  have hR_pos : 0 < Real.exp (-2 * Real.pi * A / 1) := Real.exp_pos _
  filter_upwards [self_mem_nhdsWithin, hDF_cusp, hf_Dcusp,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hR_pos),
    nhdsWithin_le_nhds hF_nhds.eventually_nhds] with q hq0 hDFq hDfq hqb hFq_nhd
  have hq : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq0
  have hq_norm : ‖q‖ < Real.exp (-2 * Real.pi * A / 1) := mem_ball_zero_iff.mp hqb
  have himA : A < (Function.Periodic.invQParam 1 q).im := by
    rwa [← Function.Periodic.norm_qParam_lt_iff one_pos,
      Function.Periodic.qParam_right_inv one_ne_zero hq]
  have him : 0 < (Function.Periodic.invQParam 1 q).im := hA.trans_lt himA
  set τ : ℍ := ⟨Function.Periodic.invQParam 1 q, him⟩
  have hqτ : 𝕢 1 (τ : ℂ) = q := Function.Periodic.qParam_right_inv one_ne_zero hq
  have hFq_eq : cuspFunction 1 F =ᶠ[𝓝 q]
      fun w ↦ a w * (w * deriv (cuspFunction 1 f) w) := hFq_nhd
  change q * deriv (fun w ↦ a w * (w * deriv (cuspFunction 1 f) w)) q = _
  rw [← hFq_eq.deriv_eq, ← hDFq, TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq,
    ofComplex_apply_of_im_pos him, hf_ode τ himA]
  have hDfτ : D f τ = q * deriv (cuspFunction 1 f) q := by
    rw [← hDfq, TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq, ofComplex_apply_of_im_pos him]
  have hcE4 : cuspFunction 1 E₄ q = E₄ τ := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq, ofComplex_apply_of_im_pos him]
  have hcE6 : cuspFunction 1 E₆ q = E₆ τ := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq, ofComplex_apply_of_im_pos him]
  have hcqj : cuspFunction 1 (fun z : ℍ ↦ 𝕢 1 z * j z) q = q * j τ := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq, ofComplex_apply_of_im_pos him, hqτ]
  have hcf : cuspFunction 1 f q = f τ := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq, ofComplex_apply_of_im_pos him]
  rw [hcE4, hcE6, hcqj, hcf, hDfτ]
  have ⟨hE6τ, hjτ0⟩ := hA_prop τ himA
  field_simp [hq, hjτ0, hE6τ]

/-- **The Fricke--Klein hypergeometric identity**: there exists a height `Y₀ : ℝ` such that for
every `τ : ℍ` with `Y₀ < τ.im`:
1. `j τ ≠ 0` and `‖1728 / j τ‖ < 1`,
2. `₂F₁(1/12, 5/12; 1; 1728 / j τ) = E₄(τ)^{1/4}` (principal branch), and
3. `₂F₁(1/12, 5/12; 1; 1728 / j τ)^4 = E₄(τ)`. -/
theorem exists_im_gt_ordinaryHypergeometric_eq_E₄_cpow :
    ∃ Y₀ : ℝ, ∀ τ : ℍ, Y₀ < τ.im →
      j τ ≠ 0 ∧ ‖(1728 : ℂ) / j τ‖ < 1 ∧
        ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1 (1728 / j τ) = (E₄ τ) ^ ((1 : ℂ) / 4) ∧
        (ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1 (1728 / j τ)) ^ 4 = E₄ τ := by
  obtain ⟨A, hA_nonneg, hA_prop⟩ := exists_height_fricke_domain
  let g : ℂ → ℂ := ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1
  let H : ℍ → ℂ := fun τ ↦ g ((1728 : ℂ) / j τ)
  let u : ℍ → ℂ := fun τ ↦ (E₄ τ) ^ ((1 : ℂ) / 4)
  have hga : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1) :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (1 / 12 : ℂ) (5 / 12) 1
  have hH_per : ∀ τ : ℍ, A < τ.im → H ((1 : ℝ) +ᵥ τ) = H τ := fun τ _ ↦ by
    simp only [H, ← modular_T_smul, TauCeti.ModularForm.j_smul_SL2Z]
  have hu_per : ∀ τ : ℍ, A < τ.im → u ((1 : ℝ) +ᵥ τ) = u τ := fun τ _ ↦ by
    simp only [u, SlashInvariantForm.vAdd_apply_of_mem_strictPeriods E₄ τ one_mem_strictPeriods_SL]
  have hH_hol : ∀ τ : ℍ, A < τ.im → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H τ := fun τ hτ ↦ by
    have ⟨_, _, hj0, htn⟩ := hA_prop τ hτ
    have ht_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ (1728 : ℂ) / j z) τ :=
      mdifferentiableAt_const.div (TauCeti.ModularForm.j_mdifferentiable τ) hj0
    have hmem : (1728 : ℂ) / j τ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    exact (hga _ hmem).differentiableAt.mdifferentiableAt.comp τ ht_md
  have hu_hol : ∀ τ : ℍ, A < τ.im → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u τ := fun τ hτ ↦ by
    have ⟨hre, _, _, _⟩ := hA_prop τ hτ
    rw [UpperHalfPlane.mdifferentiableAt_iff]
    exact (UpperHalfPlane.mdifferentiableAt_iff.mp (ModularFormClass.holo E₄ τ)).cpow_const
      (Or.inl (by simpa [ofComplex_apply] using hre))
  have hH_lim : Tendsto H atImInfty (𝓝 1) := by
    have hgc : ContinuousAt g 0 := (hga 0 (Metric.mem_ball_self zero_lt_one)).continuousAt
    simpa only [Function.comp_def, g, ordinaryHypergeometric_zero] using
      hgc.tendsto.comp tendsto_fricke_param_atImInfty
  have hu_lim : Tendsto u atImInfty (𝓝 1) := tendsto_E₄_cpow_quarter_atImInfty
  set R : ℝ := Real.exp (-2 * Real.pi * A / 1)
  have hR_pos : 0 < R := Real.exp_pos _
  have hH_anOn : AnalyticOnNhd ℂ (cuspFunction 1 H) (Metric.ball 0 R) :=
    (TauCeti.UpperHalfPlane.differentiableOn_cuspFunction_of_lt_im one_pos hA_nonneg hH_per hH_hol
      (hH_lim.isBigO_one ℝ)).analyticOnNhd Metric.isOpen_ball
  have hu_anOn : AnalyticOnNhd ℂ (cuspFunction 1 u) (Metric.ball 0 R) :=
    (TauCeti.UpperHalfPlane.differentiableOn_cuspFunction_of_lt_im one_pos hA_nonneg hu_per hu_hol
      (hu_lim.isBigO_one ℝ)).analyticOnNhd Metric.isOpen_ball
  have hH_an0 : AnalyticAt ℂ (cuspFunction 1 H) 0 := hH_anOn 0 (Metric.mem_ball_self hR_pos)
  have hu_an0 : AnalyticAt ℂ (cuspFunction 1 u) 0 := hu_anOn 0 (Metric.mem_ball_self hR_pos)
  -- Setup coefficient functions `a, b, c` at `q = 0`.
  let cE₄ : ℂ → ℂ := cuspFunction 1 E₄
  let cE₆ : ℂ → ℂ := cuspFunction 1 E₆
  let cqj : ℂ → ℂ := cuspFunction 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)
  have hcE₄_an : AnalyticAt ℂ cE₄ 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hcE₆_an : AnalyticAt ℂ cE₆ 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL
  have hcqj_an : AnalyticAt ℂ cqj 0 := TauCeti.ModularForm.analyticAt_cuspFunction_qParam_mul_j
  have hcE₄_0 : cE₄ 0 = 1 := by
    simpa [cE₄, UpperHalfPlane.qExpansion_coeff] using
      EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩
  have hcE₆_0 : cE₆ 0 = 1 := by
    simpa [cE₆, UpperHalfPlane.qExpansion_coeff] using
      EisensteinSeries.E_qExpansion_coeff_zero (k := 6) (by norm_num) ⟨3, rfl⟩
  have hcqj_0 : cqj 0 = 1 := TauCeti.ModularForm.cuspFunction_qParam_mul_j_zero
  let a : ℂ → ℂ := fun q ↦ cE₄ q / cE₆ q
  let b : ℂ → ℂ := fun q ↦ ((1728 : ℂ) / cqj q) * (cE₄ q ^ 2 / cE₆ q) * ((1 / 2 : ℂ) * a q)
  let c : ℂ → ℂ := fun q ↦ ((1728 : ℂ) / cqj q) * (cE₄ q ^ 2 / cE₆ q) * (5 / 144 : ℂ)
  have ha_an : AnalyticAt ℂ a 0 := hcE₄_an.div hcE₆_an (by rw [hcE₆_0]; exact one_ne_zero)
  have hb_an : AnalyticAt ℂ b 0 :=
    ((analyticAt_const.div hcqj_an (by rw [hcqj_0]; exact one_ne_zero)).mul
      ((hcE₄_an.pow 2).div hcE₆_an (by rw [hcE₆_0]; exact one_ne_zero))).mul
      (analyticAt_const.mul ha_an)
  have hc_an : AnalyticAt ℂ c 0 :=
    ((analyticAt_const.div hcqj_an (by rw [hcqj_0]; exact one_ne_zero)).mul
      ((hcE₄_an.pow 2).div hcE₆_an (by rw [hcE₆_0]; exact one_ne_zero))).mul analyticAt_const
  -- Both `cuspFunction 1 H` and `cuspFunction 1 u` satisfy the `q`-coordinate ODE.
  have hODE_H := cuspFunction_fricke_ode_of_theta_ode hA_nonneg
    (fun τ hτ ↦ ⟨(hA_prop τ hτ).2.1, (hA_prop τ hτ).2.2.1⟩) hH_per hH_hol hH_an0
    (cuspFunction_normalizedDerivOfComplex_eventuallyEq hA_nonneg hH_per hH_hol
      (hH_lim.isBigO_one ℝ)) fun τ hτ ↦ by
      have ⟨hre, hE6τ, _, htn⟩ := hA_prop τ hτ
      exact frickeKlein_theta_ode_ordinaryHypergeometric (fun h ↦ by simp [h] at hre) hE6τ
        (by linarith)
  have hODE_u := cuspFunction_fricke_ode_of_theta_ode hA_nonneg
    (fun τ hτ ↦ ⟨(hA_prop τ hτ).2.1, (hA_prop τ hτ).2.2.1⟩) hu_per hu_hol hu_an0
    (cuspFunction_normalizedDerivOfComplex_eventuallyEq hA_nonneg hu_per hu_hol
      (hu_lim.isBigO_one ℝ)) fun τ hτ ↦ by
      have ⟨hre, hE6τ, _, _⟩ := hA_prop τ hτ
      have hopen : IsOpen {z : ℍ | A < z.im} :=
        isOpen_lt continuous_const UpperHalfPlane.continuous_im
      exact frickeKlein_theta_ode_of_pow_four_eq_E₄
        (by filter_upwards [hopen.mem_nhds hτ] with z hz; exact hu_hol z hz)
        (by filter_upwards [hopen.mem_nhds hτ] with z _; exact cpow_quarter_pow_four (E₄ z))
        (fun h ↦ by simp [h] at hre) hE6τ
  -- Subtract the two linear ODEs for `W = cuspFunction 1 H - cuspFunction 1 u`.
  let W : ℂ → ℂ := fun q ↦ cuspFunction 1 H q - cuspFunction 1 u q
  have hODE_W_ne : ∀ᶠ q in 𝓝[≠] (0 : ℂ),
      q * deriv (fun w ↦ a w * (w * deriv W w)) q =
        q * (b q * (q * deriv W q) + c q * W q) := by
    filter_upwards [hODE_H, hODE_u,
      nhdsWithin_le_nhds hH_an0.eventually_analyticAt,
      nhdsWithin_le_nhds hu_an0.eventually_analyticAt,
      nhdsWithin_le_nhds ha_an.eventually_analyticAt] with q hHq huq hHanq huanq haanq
    have hW_d : deriv W =ᶠ[𝓝 q]
        fun w ↦ deriv (cuspFunction 1 H) w - deriv (cuspFunction 1 u) w := by
      filter_upwards [hHanq.eventually_analyticAt, huanq.eventually_analyticAt] with w hHw huw
      exact deriv_sub hHw.differentiableAt huw.differentiableAt
    have hprod_d : (fun w ↦ a w * (w * deriv W w)) =ᶠ[𝓝 q]
        (fun w ↦ a w * (w * deriv (cuspFunction 1 H) w)) -
          fun w ↦ a w * (w * deriv (cuspFunction 1 u) w) := by
      filter_upwards [hW_d] with w hw; simp only [Pi.sub_apply, hw]; ring
    have hd1 : DifferentiableAt ℂ (fun w ↦ a w * (w * deriv (cuspFunction 1 H) w)) q :=
      haanq.differentiableAt.mul (differentiableAt_id.mul hHanq.deriv.differentiableAt)
    have hd2 : DifferentiableAt ℂ (fun w ↦ a w * (w * deriv (cuspFunction 1 u) w)) q :=
      haanq.differentiableAt.mul (differentiableAt_id.mul huanq.deriv.differentiableAt)
    rw [hprod_d.deriv_eq, deriv_sub hd1 hd2, mul_sub, hHq, huq, hW_d.self_of_nhds]
    dsimp only [W]; ring
  have hODE_W : ∀ᶠ q in 𝓝 (0 : ℂ),
      q * deriv (fun w ↦ a w * (w * deriv W w)) q =
        q * (b q * (q * deriv W q) + c q * W q) := by
    obtain ⟨U, hU_open, h0U, hU_sub⟩ := mem_nhdsWithin.mp hODE_W_ne
    filter_upwards [hU_open.mem_nhds h0U] with q hqU
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · exact hU_sub ⟨hqU, hq0⟩
  have hW_zero_nhds : W =ᶠ[𝓝 (0 : ℂ)] 0 :=
    eventually_eq_zero_of_regular_singular_ode (hH_an0.sub hu_an0) ha_an hb_an hc_an
      (by simp [W, cuspFunction_zero_eq_of_tendsto hH_an0 hH_per hH_lim,
        cuspFunction_zero_eq_of_tendsto hu_an0 hu_per hu_lim])
      (by simp [a, hcE₄_0, hcE₆_0]) hODE_W
  have hW_eqOn : Set.EqOn (cuspFunction 1 H) (cuspFunction 1 u) (Metric.ball 0 R) := fun q hq ↦
    sub_eq_zero.mp ((hH_anOn.sub hu_anOn).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) R).isPreconnected (Metric.mem_ball_self hR_pos) hW_zero_nhds hq)
  refine ⟨A, fun τ hτ ↦ ?_⟩
  have ⟨_, _, hj0, htn⟩ := hA_prop τ hτ
  have hq_mem : 𝕢 1 (τ : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (Function.Periodic.norm_qParam_lt_iff one_pos A (τ : ℂ)).mpr hτ
  have hHu : H τ = u τ := by
    rw [← TauCeti.UpperHalfPlane.cuspFunction_qParam_of_lt_im (f := H) one_pos hH_per hτ,
      ← TauCeti.UpperHalfPlane.cuspFunction_qParam_of_lt_im (f := u) one_pos hu_per hτ]
    exact hW_eqOn hq_mem
  refine ⟨hj0, by linarith, hHu, ?_⟩
  change H τ ^ 4 = E₄ τ
  rw [hHu, cpow_quarter_pow_four]

/-! ### Formal `q`-expansion of `₂F₁(1/12, 5/12; 1; 1728 / j τ)` -/

/-- The cusp function of `τ ↦ ₂F₁(1/12, 5/12; 1; 1728 / j τ)` is analytic at `q = 0`. -/
private lemma analyticAt_cuspFunction_ordinaryHypergeometric_fricke :
    AnalyticAt ℂ (cuspFunction 1
      (fun τ : ℍ ↦ ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1 (1728 / j τ))) 0 := by
  obtain ⟨Y₀, hY₀⟩ := exists_im_gt_ordinaryHypergeometric_eq_E₄_cpow
  set A : ℝ := max Y₀ 0
  have hper : ∀ τ : ℍ, A < τ.im →
      ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1 (1728 / j ((1 : ℝ) +ᵥ τ)) =
        ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1 (1728 / j τ) := fun τ _ ↦ by
    rw [← modular_T_smul, TauCeti.ModularForm.j_smul_SL2Z]
  have hga : AnalyticOnNhd ℂ (ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1)
      (Metric.ball (0 : ℂ) 1) :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (1 / 12 : ℂ) (5 / 12) 1
  have hhol : ∀ τ : ℍ, A < τ.im →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun z ↦ ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1 (1728 / j z)) τ := fun τ hτ ↦ by
    have ⟨hj0, htn, _, _⟩ := hY₀ τ ((le_max_left Y₀ 0).trans_lt hτ)
    have ht_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ (1728 : ℂ) / j z) τ :=
      mdifferentiableAt_const.div (TauCeti.ModularForm.j_mdifferentiable τ) hj0
    exact (hga _ (by
      simpa [Metric.mem_ball, dist_zero_right] using htn)).differentiableAt.mdifferentiableAt.comp
      τ ht_md
  have hbdd : IsBoundedAtImInfty
      (fun τ : ℍ ↦ ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1 (1728 / j τ)) :=
    (tendsto_E₄_cpow_quarter_atImInfty.congr'
      ((atImInfty_mem _).mpr ⟨Y₀ + 1, fun τ hτ ↦ (hY₀ τ (by linarith)).2.2.1.symm⟩)).isBigO_one ℝ
  exact ((TauCeti.UpperHalfPlane.differentiableOn_cuspFunction_of_lt_im one_pos (le_max_right _ _)
    hper hhol hbdd).analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self (Real.exp_pos _))

/-- Formal $q$-expansion identity
$(\mathrm{qExp}_1({}_2F_1(1/12, 5/12; 1; 1728 / j)))^4 = \mathrm{qExp}_1(E_4)$ in
$\mathbb{C}\llbracket q\rrbracket$. -/
theorem qExpansion_ordinaryHypergeometric_fricke_pow_four :
    (qExpansion 1 (fun τ : ℍ ↦
        ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1 (1728 / j τ))) ^ 4 =
      qExpansion 1 E₄ := by
  obtain ⟨Y₀, hY₀⟩ := exists_im_gt_ordinaryHypergeometric_eq_E₄_cpow
  rw [← TauCeti.UpperHalfPlane.qExpansion_pow
    analyticAt_cuspFunction_ordinaryHypergeometric_fricke 4]
  refine TauCeti.UpperHalfPlane.qExpansion_congr ?_
  have hEqOn := TauCeti.UpperHalfPlane.eqOn_cuspFunction_of_lt_im (w := 1) (A := Y₀) one_pos
    (f := fun τ : ℍ ↦ (ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1 (1728 / j τ)) ^ 4)
    (g := ⇑E₄) fun τ hτ ↦ (hY₀ τ hτ).2.2.2
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos _))] with q hq
  exact hEqOn hq

/-- The constant term of the $q$-expansion of ${}_2F_1(1/12, 5/12; 1; 1728 / j)$ is $1$. -/
theorem qExpansion_ordinaryHypergeometric_fricke_coeff_zero :
    (qExpansion 1 (fun τ : ℍ ↦
      ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1 (1728 / j τ))).coeff 0 = 1 := by
  obtain ⟨Y₀, hY₀⟩ := exists_im_gt_ordinaryHypergeometric_eq_E₄_cpow
  rw [UpperHalfPlane.qExpansion_coeff]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero]
  exact cuspFunction_zero_eq_of_tendsto (A := max Y₀ 0)
    analyticAt_cuspFunction_ordinaryHypergeometric_fricke
    (fun τ _ ↦ by rw [← modular_T_smul, TauCeti.ModularForm.j_smul_SL2Z])
    (tendsto_E₄_cpow_quarter_atImInfty.congr'
      ((atImInfty_mem _).mpr ⟨Y₀ + 1, fun τ hτ ↦ (hY₀ τ (by linarith)).2.2.1.symm⟩))

/-- The linear $q$-coefficient of ${}_2F_1(1/12, 5/12; 1; 1728 / j)$ is $60$. -/
theorem qExpansion_ordinaryHypergeometric_fricke_coeff_one :
    (qExpansion 1 (fun τ : ℍ ↦
      ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1 (1728 / j τ))).coeff 1 = 60 := by
  let F : PowerSeries ℂ :=
    qExpansion 1 (fun τ : ℍ ↦ ordinaryHypergeometric (1 / 12 : ℂ) (5 / 12) 1 (1728 / j τ))
  have h4 : (F ^ 4).coeff 1 = 240 := by
    simpa [F, E₄_qExpansion_coeff_one] using
      congrArg (PowerSeries.coeff 1) qExpansion_ordinaryHypergeometric_fricke_pow_four
  have h0 : F.coeff 0 = 1 := qExpansion_ordinaryHypergeometric_fricke_coeff_zero
  have hmul1 (P Q : PowerSeries ℂ) :
      (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]
  have hsq1 : (F * F).coeff 1 = 2 * F.coeff 1 := by rw [hmul1, h0]; ring
  have hsq0 : (F * F).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, one_mul]
  have hpow4 : F ^ 4 = (F * F) * (F * F) := by ring
  rw [hpow4, hmul1, hsq0, hsq1] at h4
  linear_combination h4 / 4

end ModularForm

end
