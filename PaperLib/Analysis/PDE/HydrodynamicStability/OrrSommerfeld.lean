module

public import PaperLib.Analysis.PDE.HydrodynamicStability.CompressibleBoundaryLayer

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Compressible Orr--Sommerfeld, Rayleigh, and Airy Operators

This module formalizes the differential operators and exact structural identities underlying the
linear stability analysis of two-dimensional subsonic compressible boundary layers:

* **Compressible elliptic, Rayleigh, Airy, and Orr--Sommerfeld operators**
  (`compressibleLaplacian`, `rayleighOp`, `airySecondOrderOp`, `airyFourthOrderOp`,
  `orrSommerfeldOp`, `laplacianDeriv2Comm`): the generalized compressible Laplacian
  $\Lambda \varphi = \partial_Y(A^{-1}\partial_Y \varphi) - \alpha^2 \varphi$ with
  $A(Y) = 1 - m^2 (U_s(Y) - c)^2$, its incompressible reduction at $m = 0$, the divergence-form
  identity for the compressible Rayleigh operator, the Airy--commutator--potential decomposition
  of the compressible Orr--Sommerfeld operator, and the exact Airy--Airy--Rayleigh (AAR) one-step
  algebraic cancellation identity.

All results are proved under standard Lean axioms.

## Main declarations

* `HydrodynamicStability.compressibleLaplacian`, `HydrodynamicStability.rayleighOp`,
  `HydrodynamicStability.airySecondOrderOp`, `HydrodynamicStability.airyFourthOrderOp`,
  `HydrodynamicStability.orrSommerfeldOp`, `HydrodynamicStability.laplacianDeriv2Comm`:
  compressible elliptic, Rayleigh, Airy, Orr--Sommerfeld, and commutator operators.
* `HydrodynamicStability.rayleighOp_eq_divergence_form`,
  `HydrodynamicStability.orrSommerfeldOp_eq_airy_add_comm_add_potential`,
  `HydrodynamicStability.orrSommerfeldOp_eq_viscous_sub_rayleigh`,
  `HydrodynamicStability.orrSommerfeldOp_aar_step`: structural identities for Rayleigh and
  Orr--Sommerfeld operators.
-/

namespace HydrodynamicStability

public section

/-! ### Private calculus helpers -/

private theorem deriv_const_mul_complex (k : ℂ) (f : ℝ → ℂ) (Y : ℝ) :
    deriv (fun Z : ℝ ↦ k * f Z) Y = k * deriv f Y := by
  by_cases hk : k = 0
  · subst hk
    simp
  · by_cases hf : DifferentiableAt ℝ f Y
    · exact (hf.hasDerivAt.const_mul k).deriv
    · have hkf : ¬ DifferentiableAt ℝ (fun Z : ℝ ↦ k * f Z) Y := by
        intro h
        apply hf
        have hinv := h.const_mul k⁻¹
        have heq : (fun Z : ℝ ↦ k⁻¹ * (k * f Z)) = f := by
          ext Z
          rw [← mul_assoc, inv_mul_cancel₀ hk, one_mul]
        rwa [heq] at hinv
      rw [deriv_zero_of_not_differentiableAt hkf, deriv_zero_of_not_differentiableAt hf, mul_zero]

private theorem deriv_ofReal_comp (g : ℝ → ℝ) (Y : ℝ) :
    deriv (fun Z : ℝ ↦ (g Z : ℂ)) Y = ((deriv g Y : ℝ) : ℂ) := by
  by_cases hg : DifferentiableAt ℝ g Y
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt Y hg.hasDerivAt).deriv
  · have hgc : ¬ DifferentiableAt ℝ (fun Z : ℝ ↦ (g Z : ℂ)) Y := by
      intro h
      exact hg (Complex.reCLM.differentiableAt.comp Y h)
    rw [deriv_zero_of_not_differentiableAt hgc, deriv_zero_of_not_differentiableAt hg,
      Complex.ofReal_zero]

private theorem eventually_diffAt_of_contDiffAt_two {f : ℝ → ℂ} {Y : ℝ}
    (hf : ContDiffAt ℝ 2 f Y) :
    (∀ᶠ Z in nhds Y, DifferentiableAt ℝ f Z) ∧ DifferentiableAt ℝ (deriv f) Y := by
  have h1 : ContDiffAt ℝ 1 f Y := hf.of_le (by norm_num)
  have hev : ∀ᶠ Z in nhds Y, ContDiffAt ℝ 1 f Z := h1.eventually (by decide)
  have hdiff_ev : ∀ᶠ Z in nhds Y, DifferentiableAt ℝ f Z :=
    hev.mono fun _ hZ ↦ hZ.differentiableAt (by norm_num)
  have hcd_deriv : ContDiffAt ℝ 1 (deriv f) Y := hf.derivWithin (by norm_num)
  exact ⟨hdiff_ev, hcd_deriv.differentiableAt (by norm_num)⟩

private theorem contDiffAt_deriv_of_contDiffAt {f : ℝ → ℂ} {Y : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f Y) : ContDiffAt ℝ n (deriv f) Y := by
  have h : ContDiffAt ℝ (n + 1 : ℕ∞) f Y := by simpa using hf
  simpa using h.derivWithin (m := (n : ℕ∞)) (by norm_num)

private theorem deriv_deriv_add_of_contDiffAt_two {f₁ f₂ : ℝ → ℂ} {Y : ℝ}
    (hf₁ : ContDiffAt ℝ 2 f₁ Y) (hf₂ : ContDiffAt ℝ 2 f₂ Y) :
    deriv (deriv (f₁ + f₂)) Y = deriv (deriv f₁) Y + deriv (deriv f₂) Y := by
  have ⟨hev₁, hd₁⟩ := eventually_diffAt_of_contDiffAt_two hf₁
  have ⟨hev₂, hd₂⟩ := eventually_diffAt_of_contDiffAt_two hf₂
  have heq : deriv (f₁ + f₂) =ᶠ[nhds Y] deriv f₁ + deriv f₂ := by
    filter_upwards [hev₁, hev₂] with Z hZ₁ hZ₂
    exact deriv_add hZ₁ hZ₂
  rw [heq.deriv_eq, deriv_add hd₁ hd₂]

private theorem differentiableAt_machCoeff_inv {m : ℝ} {U_s : ℝ → ℝ} {c : ℂ} {Y : ℝ}
    (hU : DifferentiableAt ℝ U_s Y) (hA : machCoeff m U_s c Y ≠ 0) :
    DifferentiableAt ℝ (fun Z ↦ (machCoeff m U_s c Z)⁻¹) Y := by
  have hUc : DifferentiableAt ℝ (fun Z ↦ (U_s Z : ℂ) - c) Y :=
    (Complex.ofRealCLM.differentiableAt.comp Y hU).sub (differentiableAt_const c)
  have hA_diff : DifferentiableAt ℝ (machCoeff m U_s c) Y := by
    rw [machCoeff_def]
    exact (differentiableAt_const (1 : ℂ)).sub ((hUc.pow 2).const_mul ((m : ℂ) ^ 2))
  exact hA_diff.inv hA


/-! ### 1. Generalized compressible elliptic, Rayleigh, Airy, and Orr--Sommerfeld operators -/

/-- The generalized compressible Laplacian operator
$\Lambda \varphi(Y) = \partial_Y(A(Y)^{-1} \partial_Y \varphi(Y)) - \alpha^2 \varphi(Y)$,
where $A(Y) = 1 - m^2 (U_s(Y) - c)^2$ is the subsonic compressibility coefficient. -/
noncomputable def compressibleLaplacian (m : ℝ) (U_s : ℝ → ℝ) (α c : ℂ)
    (φ : ℝ → ℂ) (Y : ℝ) : ℂ :=
  deriv (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * deriv φ Z) Y - α ^ 2 * φ Y

theorem compressibleLaplacian_def (m : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (φ : ℝ → ℂ) :
    compressibleLaplacian m U_s α c φ =
      fun Y ↦ deriv (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * deriv φ Z) Y - α ^ 2 * φ Y := by
  rfl

@[simp]
theorem compressibleLaplacian_apply (m : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (φ : ℝ → ℂ) (Y : ℝ) :
    compressibleLaplacian m U_s α c φ Y =
      deriv (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * deriv φ Z) Y - α ^ 2 * φ Y := by
  rfl

private theorem compressibleLaplacian_congr_of_eventuallyEq {m : ℝ} {U_s : ℝ → ℝ} {α c : ℂ}
    {φ₁ φ₂ : ℝ → ℂ} {Y : ℝ} (h : φ₁ =ᶠ[nhds Y] φ₂) :
    compressibleLaplacian m U_s α c φ₁ Y = compressibleLaplacian m U_s α c φ₂ Y := by
  have hderiv_ev : deriv φ₁ =ᶠ[nhds Y] deriv φ₂ := h.deriv
  have hprod_ev :
      (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * deriv φ₁ Z) =ᶠ[nhds Y]
        (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * deriv φ₂ Z) := by
    filter_upwards [hderiv_ev] with Z hZ
    rw [hZ]
  simp only [compressibleLaplacian_apply, hprod_ev.deriv_eq, h.eq_of_nhds]

/-- At zero Mach number `m = 0`, the generalized compressible Laplacian reduces to
$\partial_Y^2 \varphi(Y) - \alpha^2 \varphi(Y)$. -/
theorem compressibleLaplacian_zero_mach (U_s : ℝ → ℝ) (α c : ℂ) (φ : ℝ → ℂ) (Y : ℝ) :
    compressibleLaplacian 0 U_s α c φ Y = deriv (deriv φ) Y - α ^ 2 * φ Y := by
  simp [compressibleLaplacian_apply]

/-- The generalized compressible Laplacian vanishes on the zero function. -/
theorem compressibleLaplacian_zero (m : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (Y : ℝ) :
    compressibleLaplacian m U_s α c 0 Y = 0 := by
  simp [compressibleLaplacian_apply]

/-- Additivity of the generalized compressible Laplacian for `C^2` functions at points where
`U_s` is differentiable and `A(Y) ≠ 0`. -/
theorem compressibleLaplacian_add {m : ℝ} {U_s : ℝ → ℝ} {α c : ℂ} {φ₁ φ₂ : ℝ → ℂ} {Y : ℝ}
    (hU : DifferentiableAt ℝ U_s Y) (hA : machCoeff m U_s c Y ≠ 0)
    (hφ₁ : ContDiffAt ℝ 2 φ₁ Y) (hφ₂ : ContDiffAt ℝ 2 φ₂ Y) :
    compressibleLaplacian m U_s α c (φ₁ + φ₂) Y =
      compressibleLaplacian m U_s α c φ₁ Y + compressibleLaplacian m U_s α c φ₂ Y := by
  have hAinv := differentiableAt_machCoeff_inv hU hA
  have ⟨hev₁, hd₁⟩ := eventually_diffAt_of_contDiffAt_two hφ₁
  have ⟨hev₂, hd₂⟩ := eventually_diffAt_of_contDiffAt_two hφ₂
  have heq :
      (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * deriv (φ₁ + φ₂) Z) =ᶠ[nhds Y]
        (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * deriv φ₁ Z) +
          (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * deriv φ₂ Z) := by
    filter_upwards [hev₁, hev₂] with Z hZ₁ hZ₂
    simp only [Pi.add_apply, deriv_add hZ₁ hZ₂, mul_add]
  simp only [compressibleLaplacian_apply, Pi.add_apply]
  rw [heq.deriv_eq, deriv_add (hAinv.fun_mul hd₁) (hAinv.fun_mul hd₂)]
  ring

/-- Complex homogeneity of the generalized compressible Laplacian under scalar multiplication. -/
theorem compressibleLaplacian_smul (m : ℝ) (U_s : ℝ → ℝ) (α c k : ℂ) (φ : ℝ → ℂ) (Y : ℝ) :
    compressibleLaplacian m U_s α c (k • φ) Y = k • compressibleLaplacian m U_s α c φ Y := by
  have hderiv : deriv (k • φ) = fun Z ↦ k * deriv φ Z := by
    ext Z
    exact deriv_const_mul_complex k φ Z
  have hmul :
      (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * deriv (k • φ) Z) =
        fun Z ↦ k * ((machCoeff m U_s c Z)⁻¹ * deriv φ Z) := by
    ext Z
    rw [hderiv]
    ring
  simp only [compressibleLaplacian_apply, Pi.smul_apply, smul_eq_mul]
  rw [hmul, deriv_const_mul_complex]
  ring

/-- The compressible Rayleigh differential operator
$\mathrm{Ray}[\varphi](Y) = (U_s(Y) - c)\,\Lambda \varphi(Y)
- \partial_Y(A(Y)^{-1} \partial_Y U_s(Y))\,\varphi(Y)$. -/
noncomputable def rayleighOp (m : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (φ : ℝ → ℂ) (Y : ℝ) : ℂ :=
  ((U_s Y : ℂ) - c) * compressibleLaplacian m U_s α c φ Y -
    deriv (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * ((deriv U_s Z : ℝ) : ℂ)) Y * φ Y

theorem rayleighOp_def (m : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (φ : ℝ → ℂ) :
    rayleighOp m U_s α c φ = fun Y ↦
      ((U_s Y : ℂ) - c) * compressibleLaplacian m U_s α c φ Y -
        deriv (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * ((deriv U_s Z : ℝ) : ℂ)) Y * φ Y := by
  rfl

@[simp]
theorem rayleighOp_apply (m : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (φ : ℝ → ℂ) (Y : ℝ) :
    rayleighOp m U_s α c φ Y =
      ((U_s Y : ℂ) - c) * compressibleLaplacian m U_s α c φ Y -
        deriv (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * ((deriv U_s Z : ℝ) : ℂ)) Y * φ Y := by
  rfl

/-- At zero Mach number `m = 0`, the compressible Rayleigh operator reduces to the classical
incompressible Rayleigh operator $(U_s - c)(\varphi'' - \alpha^2 \varphi) - U_s'' \varphi$. -/
theorem rayleighOp_zero_mach (U_s : ℝ → ℝ) (α c : ℂ) (φ : ℝ → ℂ) (Y : ℝ) :
    rayleighOp 0 U_s α c φ Y =
      ((U_s Y : ℂ) - c) * (deriv (deriv φ) Y - α ^ 2 * φ Y) -
        ((deriv (deriv U_s) Y : ℝ) : ℂ) * φ Y := by
  simp only [rayleighOp_apply, compressibleLaplacian_zero_mach, machCoeff_zero_mach, inv_one,
    one_mul]
  rw [deriv_ofReal_comp]

/-- Exact divergence-form identity for the compressible Rayleigh operator away from critical
layers `U_s(Y) = c` and sonic points `A(Y) = 0`. -/
theorem rayleighOp_eq_divergence_form {m : ℝ} {U_s : ℝ → ℝ} {α c : ℂ} {φ : ℝ → ℂ} {Y : ℝ}
    (hU : ContDiffAt ℝ 2 U_s Y) (hφ : ContDiffAt ℝ 2 φ Y)
    (hUc : (U_s Y : ℂ) - c ≠ 0) (hA : machCoeff m U_s c Y ≠ 0) :
    rayleighOp m U_s α c φ Y =
      deriv (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * ((U_s Z : ℂ) - c) ^ 2 *
        deriv (fun W ↦ φ W / ((U_s W : ℂ) - c)) Z) Y -
        α ^ 2 * ((U_s Y : ℂ) - c) * φ Y := by
  have hU_c : ContDiffAt ℝ 2 (fun Z ↦ (U_s Z : ℂ) - c) Y :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp Y hU).sub contDiffAt_const
  have ⟨hU_ev, hdU_c⟩ := eventually_diffAt_of_contDiffAt_two hU_c
  have ⟨hφ_ev, hdφ⟩ := eventually_diffAt_of_contDiffAt_two hφ
  have hU_ne_ev : ∀ᶠ Z in nhds Y, (U_s Z : ℂ) - c ≠ 0 :=
    (hU_c.continuousAt.eventually_ne hUc)
  have hU_deriv_ev :
      ∀ᶠ Z in nhds Y, deriv (fun W ↦ (U_s W : ℂ) - c) Z = ((deriv U_s Z : ℝ) : ℂ) := by
    have hU_ev_real : ∀ᶠ Z in nhds Y, DifferentiableAt ℝ U_s Z := by
      have h1 : ContDiffAt ℝ 1 U_s Y := hU.of_le (by norm_num)
      exact (h1.eventually (by decide)).mono fun _ hZ ↦ hZ.differentiableAt (by norm_num)
    filter_upwards [hU_ev_real] with Z hZ
    exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt Z hZ.hasDerivAt).sub_const c).deriv
  have hquot_ev :
      (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * ((U_s Z : ℂ) - c) ^ 2 *
        deriv (fun W ↦ φ W / ((U_s W : ℂ) - c)) Z) =ᶠ[nhds Y]
      (fun Z ↦ ((machCoeff m U_s c Z)⁻¹ * deriv φ Z) * ((U_s Z : ℂ) - c) -
        ((machCoeff m U_s c Z)⁻¹ * ((deriv U_s Z : ℝ) : ℂ)) * φ Z) := by
    filter_upwards [hU_ev, hφ_ev, hU_ne_ev, hU_deriv_ev] with Z hUZ hφZ hneZ hderZ
    rw [deriv_fun_div hφZ hUZ hneZ, hderZ]
    field_simp [hneZ]
  have hAinv : DifferentiableAt ℝ (fun Z ↦ (machCoeff m U_s c Z)⁻¹) Y :=
    differentiableAt_machCoeff_inv (hU.differentiableAt (by norm_num)) hA
  have hdU_real : DifferentiableAt ℝ (fun Z ↦ ((deriv U_s Z : ℝ) : ℂ)) Y := by
    have hcd1 : ContDiffAt ℝ 1 (deriv U_s) Y := hU.derivWithin (by norm_num)
    exact Complex.ofRealCLM.differentiableAt.comp Y (hcd1.differentiableAt (by norm_num))
  have hterm1 : DifferentiableAt ℝ (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * deriv φ Z) Y :=
    hAinv.fun_mul hdφ
  have hterm2 : DifferentiableAt ℝ (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * ((deriv U_s Z : ℝ) : ℂ)) Y :=
    hAinv.fun_mul hdU_real
  have hU_at : DifferentiableAt ℝ (fun Z ↦ (U_s Z : ℂ) - c) Y := hU_ev.self_of_nhds
  have hφ_at : DifferentiableAt ℝ φ Y := hφ_ev.self_of_nhds
  rw [hquot_ev.deriv_eq, deriv_fun_sub (hterm1.fun_mul hU_at) (hterm2.fun_mul hφ_at),
    deriv_fun_mul hterm1 hU_at, deriv_fun_mul hterm2 hφ_at, hU_deriv_ev.self_of_nhds]
  simp only [rayleighOp_apply, compressibleLaplacian_apply]
  ring

/-- The second-order Airy differential operator
$\mathrm{Airy}[w](Y) = \varepsilon (\partial_Y^2 w(Y) - \alpha^2 w(Y)) - (U_s(Y) - c) w(Y)$. -/
noncomputable def airySecondOrderOp (ε : ℂ) (U_s : ℝ → ℝ) (α c : ℂ)
    (w : ℝ → ℂ) (Y : ℝ) : ℂ :=
  ε * (deriv (deriv w) Y - α ^ 2 * w Y) - ((U_s Y : ℂ) - c) * w Y

theorem airySecondOrderOp_def (ε : ℂ) (U_s : ℝ → ℝ) (α c : ℂ) (w : ℝ → ℂ) :
    airySecondOrderOp ε U_s α c w =
      fun Y ↦ ε * (deriv (deriv w) Y - α ^ 2 * w Y) - ((U_s Y : ℂ) - c) * w Y := by
  rfl

@[simp]
theorem airySecondOrderOp_apply (ε : ℂ) (U_s : ℝ → ℝ) (α c : ℂ) (w : ℝ → ℂ) (Y : ℝ) :
    airySecondOrderOp ε U_s α c w Y =
      ε * (deriv (deriv w) Y - α ^ 2 * w Y) - ((U_s Y : ℂ) - c) * w Y := by
  rfl

/-- The second-order Airy operator vanishes on the zero function. -/
theorem airySecondOrderOp_zero (ε : ℂ) (U_s : ℝ → ℝ) (α c : ℂ) (Y : ℝ) :
    airySecondOrderOp ε U_s α c 0 Y = 0 := by
  simp [airySecondOrderOp_apply]

/-- Additivity of the second-order Airy operator on `C^2` functions. -/
theorem airySecondOrderOp_add (ε : ℂ) (U_s : ℝ → ℝ) (α c : ℂ) {w₁ w₂ : ℝ → ℂ} {Y : ℝ}
    (hw₁ : ContDiffAt ℝ 2 w₁ Y) (hw₂ : ContDiffAt ℝ 2 w₂ Y) :
    airySecondOrderOp ε U_s α c (w₁ + w₂) Y =
      airySecondOrderOp ε U_s α c w₁ Y + airySecondOrderOp ε U_s α c w₂ Y := by
  simp only [airySecondOrderOp_apply, Pi.add_apply]
  rw [deriv_deriv_add_of_contDiffAt_two hw₁ hw₂]
  ring

/-- Complex homogeneity of the second-order Airy operator under scalar multiplication. -/
theorem airySecondOrderOp_smul (ε : ℂ) (U_s : ℝ → ℝ) (α c k : ℂ) (w : ℝ → ℂ) (Y : ℝ) :
    airySecondOrderOp ε U_s α c (k • w) Y = k • airySecondOrderOp ε U_s α c w Y := by
  have h1 : deriv (k • w) = fun Z ↦ k * deriv w Z := by
    ext Z
    exact deriv_const_mul_complex k w Z
  have h2 : deriv (deriv (k • w)) Y = k * deriv (deriv w) Y := by
    rw [h1]
    exact deriv_const_mul_complex k (deriv w) Y
  simp only [airySecondOrderOp_apply, Pi.smul_apply, smul_eq_mul, h2]
  ring

/-- The fourth-order compressible Airy operator
$\mathrm{Airy}_4[\psi] = \mathrm{Airy}[\Lambda \psi]$. -/
noncomputable def airyFourthOrderOp (m : ℝ) (ε : ℂ) (U_s : ℝ → ℝ) (α c : ℂ)
    (ψ : ℝ → ℂ) (Y : ℝ) : ℂ :=
  airySecondOrderOp ε U_s α c (compressibleLaplacian m U_s α c ψ) Y

theorem airyFourthOrderOp_def (m : ℝ) (ε : ℂ) (U_s : ℝ → ℝ) (α c : ℂ) (ψ : ℝ → ℂ) :
    airyFourthOrderOp m ε U_s α c ψ =
      fun Y ↦ airySecondOrderOp ε U_s α c (compressibleLaplacian m U_s α c ψ) Y := by
  rfl

@[simp]
theorem airyFourthOrderOp_apply (m : ℝ) (ε : ℂ) (U_s : ℝ → ℝ) (α c : ℂ) (ψ : ℝ → ℂ) (Y : ℝ) :
    airyFourthOrderOp m ε U_s α c ψ Y =
      airySecondOrderOp ε U_s α c (compressibleLaplacian m U_s α c ψ) Y := by
  rfl

/-- The compressible Orr--Sommerfeld differential operator
$\mathrm{OS}[\varphi](Y) = \varepsilon\,\Lambda(\partial_Y^2 \varphi - \alpha^2 \varphi)(Y)
- (U_s(Y) - c)\,\Lambda \varphi(Y) + \partial_Y(A^{-1} \partial_Y U_s)(Y)\,\varphi(Y)$. -/
noncomputable def orrSommerfeldOp (m : ℝ) (ε : ℂ) (U_s : ℝ → ℝ) (α c : ℂ)
    (φ : ℝ → ℂ) (Y : ℝ) : ℂ :=
  ε * compressibleLaplacian m U_s α c (fun Z ↦ deriv (deriv φ) Z - α ^ 2 * φ Z) Y -
    ((U_s Y : ℂ) - c) * compressibleLaplacian m U_s α c φ Y +
    deriv (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * ((deriv U_s Z : ℝ) : ℂ)) Y * φ Y

theorem orrSommerfeldOp_def (m : ℝ) (ε : ℂ) (U_s : ℝ → ℝ) (α c : ℂ) (φ : ℝ → ℂ) :
    orrSommerfeldOp m ε U_s α c φ = fun Y ↦
      ε * compressibleLaplacian m U_s α c (fun Z ↦ deriv (deriv φ) Z - α ^ 2 * φ Z) Y -
        ((U_s Y : ℂ) - c) * compressibleLaplacian m U_s α c φ Y +
        deriv (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * ((deriv U_s Z : ℝ) : ℂ)) Y * φ Y := by
  rfl

@[simp]
theorem orrSommerfeldOp_apply (m : ℝ) (ε : ℂ) (U_s : ℝ → ℝ) (α c : ℂ) (φ : ℝ → ℂ) (Y : ℝ) :
    orrSommerfeldOp m ε U_s α c φ Y =
      ε * compressibleLaplacian m U_s α c (fun Z ↦ deriv (deriv φ) Z - α ^ 2 * φ Z) Y -
        ((U_s Y : ℂ) - c) * compressibleLaplacian m U_s α c φ Y +
        deriv (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * ((deriv U_s Z : ℝ) : ℂ)) Y * φ Y := by
  rfl

/-- At zero Mach number `m = 0`, the compressible Orr--Sommerfeld operator reduces to the
classical incompressible Orr--Sommerfeld operator. -/
theorem orrSommerfeldOp_zero_mach (ε : ℂ) (U_s : ℝ → ℝ) (α c : ℂ) (φ : ℝ → ℂ) (Y : ℝ) :
    orrSommerfeldOp 0 ε U_s α c φ Y =
      ε * (deriv (deriv (fun Z ↦ deriv (deriv φ) Z - α ^ 2 * φ Z)) Y -
          α ^ 2 * (deriv (deriv φ) Y - α ^ 2 * φ Y)) -
        ((U_s Y : ℂ) - c) * (deriv (deriv φ) Y - α ^ 2 * φ Y) +
        ((deriv (deriv U_s) Y : ℝ) : ℂ) * φ Y := by
  simp only [orrSommerfeldOp_apply, compressibleLaplacian_zero_mach, machCoeff_zero_mach,
    inv_one, one_mul]
  rw [deriv_ofReal_comp]

/-- The compressible Orr--Sommerfeld operator vanishes on the zero function. -/
theorem orrSommerfeldOp_zero (m : ℝ) (ε : ℂ) (U_s : ℝ → ℝ) (α c : ℂ) (Y : ℝ) :
    orrSommerfeldOp m ε U_s α c 0 Y = 0 := by
  simp [orrSommerfeldOp_apply]

/-- Additivity of the compressible Orr--Sommerfeld operator on `C^4` functions where `U_s` is
differentiable and `A(Y) ≠ 0`. -/
theorem orrSommerfeldOp_add {m : ℝ} (ε : ℂ) {U_s : ℝ → ℝ} {α c : ℂ} {φ₁ φ₂ : ℝ → ℂ} {Y : ℝ}
    (hU : DifferentiableAt ℝ U_s Y) (hA : machCoeff m U_s c Y ≠ 0)
    (hφ₁ : ContDiffAt ℝ 4 φ₁ Y) (hφ₂ : ContDiffAt ℝ 4 φ₂ Y) :
    orrSommerfeldOp m ε U_s α c (φ₁ + φ₂) Y =
      orrSommerfeldOp m ε U_s α c φ₁ Y + orrSommerfeldOp m ε U_s α c φ₂ Y := by
  have hφ₁_2 : ContDiffAt ℝ 2 φ₁ Y := hφ₁.of_le (by norm_num)
  have hφ₂_2 : ContDiffAt ℝ 2 φ₂ Y := hφ₂.of_le (by norm_num)
  have hddφ₁ : ContDiffAt ℝ 2 (deriv (deriv φ₁)) Y :=
    contDiffAt_deriv_of_contDiffAt (contDiffAt_deriv_of_contDiffAt hφ₁)
  have hddφ₂ : ContDiffAt ℝ 2 (deriv (deriv φ₂)) Y :=
    contDiffAt_deriv_of_contDiffAt (contDiffAt_deriv_of_contDiffAt hφ₂)
  have h1_ev : ∀ᶠ Z in nhds Y, ContDiffAt ℝ 2 φ₁ Z :=
    (hφ₁.of_le (by norm_num) : ContDiffAt ℝ 3 φ₁ Y).eventually (by decide)
      |>.mono fun _ hZ ↦ hZ.of_le (by norm_num)
  have h2_ev : ∀ᶠ Z in nhds Y, ContDiffAt ℝ 2 φ₂ Z :=
    (hφ₂.of_le (by norm_num) : ContDiffAt ℝ 3 φ₂ Y).eventually (by decide)
      |>.mono fun _ hZ ↦ hZ.of_le (by norm_num)
  have hsub_ev :
      (fun Z ↦ deriv (deriv (φ₁ + φ₂)) Z - α ^ 2 * (φ₁ + φ₂) Z) =ᶠ[nhds Y]
        (fun Z ↦ deriv (deriv φ₁) Z - α ^ 2 * φ₁ Z) +
          (fun Z ↦ deriv (deriv φ₂) Z - α ^ 2 * φ₂ Z) := by
    filter_upwards [h1_ev, h2_ev] with Z hZ₁ hZ₂
    simp only [Pi.add_apply, deriv_deriv_add_of_contDiffAt_two hZ₁ hZ₂]
    ring
  have hcd_sub₁ : ContDiffAt ℝ 2 (fun Z ↦ deriv (deriv φ₁) Z - α ^ 2 * φ₁ Z) Y :=
    hddφ₁.sub (contDiffAt_const.mul hφ₁_2)
  have hcd_sub₂ : ContDiffAt ℝ 2 (fun Z ↦ deriv (deriv φ₂) Z - α ^ 2 * φ₂ Z) Y :=
    hddφ₂.sub (contDiffAt_const.mul hφ₂_2)
  simp only [orrSommerfeldOp_apply]
  rw [compressibleLaplacian_congr_of_eventuallyEq hsub_ev,
    compressibleLaplacian_add hU hA hcd_sub₁ hcd_sub₂,
    compressibleLaplacian_add hU hA hφ₁_2 hφ₂_2]
  simp only [Pi.add_apply]
  ring

/-- Complex homogeneity of the compressible Orr--Sommerfeld operator under scalar multiplication.
-/
theorem orrSommerfeldOp_smul (m : ℝ) (ε : ℂ) (U_s : ℝ → ℝ) (α c k : ℂ) (φ : ℝ → ℂ) (Y : ℝ) :
    orrSommerfeldOp m ε U_s α c (k • φ) Y = k • orrSommerfeldOp m ε U_s α c φ Y := by
  have h1 : deriv (k • φ) = fun Z ↦ k * deriv φ Z := by
    ext Z
    exact deriv_const_mul_complex k φ Z
  have h2 : ∀ Z, deriv (deriv (k • φ)) Z = k * deriv (deriv φ) Z := fun Z ↦ by
    rw [h1]
    exact deriv_const_mul_complex k (deriv φ) Z
  have hsub :
      (fun Z ↦ deriv (deriv (k • φ)) Z - α ^ 2 * (k • φ) Z) =
        k • (fun Z ↦ deriv (deriv φ) Z - α ^ 2 * φ Z) := by
    ext Z
    simp only [h2, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [orrSommerfeldOp_apply]
  rw [hsub, compressibleLaplacian_smul, compressibleLaplacian_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The commutator $[\Lambda, \partial_Y^2]\varphi(Y) = \Lambda(\partial_Y^2 \varphi)(Y)
- \partial_Y^2(\Lambda \varphi)(Y)$ between the compressible Laplacian and $\partial_Y^2$. -/
noncomputable def laplacianDeriv2Comm (m : ℝ) (U_s : ℝ → ℝ) (α c : ℂ)
    (φ : ℝ → ℂ) (Y : ℝ) : ℂ :=
  compressibleLaplacian m U_s α c (deriv (deriv φ)) Y -
    deriv (deriv (compressibleLaplacian m U_s α c φ)) Y

theorem laplacianDeriv2Comm_def (m : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (φ : ℝ → ℂ) :
    laplacianDeriv2Comm m U_s α c φ = fun Y ↦
      compressibleLaplacian m U_s α c (deriv (deriv φ)) Y -
        deriv (deriv (compressibleLaplacian m U_s α c φ)) Y := by
  rfl

@[simp]
theorem laplacianDeriv2Comm_apply (m : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (φ : ℝ → ℂ) (Y : ℝ) :
    laplacianDeriv2Comm m U_s α c φ Y =
      compressibleLaplacian m U_s α c (deriv (deriv φ)) Y -
        deriv (deriv (compressibleLaplacian m U_s α c φ)) Y := by
  rfl

/-- At zero Mach number `m = 0`, the commutator $[\Lambda, \partial_Y^2]\varphi$ vanishes on
`C^4` functions. -/
theorem laplacianDeriv2Comm_zero_mach (U_s : ℝ → ℝ) (α c : ℂ) {φ : ℝ → ℂ} {Y : ℝ}
    (hφ : ContDiffAt ℝ 4 φ Y) :
    laplacianDeriv2Comm 0 U_s α c φ Y = 0 := by
  have hφ2 : ContDiffAt ℝ 2 φ Y := hφ.of_le (by norm_num)
  have hddφ : ContDiffAt ℝ 2 (deriv (deriv φ)) Y :=
    contDiffAt_deriv_of_contDiffAt (contDiffAt_deriv_of_contDiffAt hφ)
  have hlam :
      compressibleLaplacian 0 U_s α c φ =
        deriv (deriv φ) + (-(α ^ 2)) • φ := by
    ext Z
    simp only [compressibleLaplacian_zero_mach, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsmul2 : deriv (deriv ((-(α ^ 2)) • φ)) Y = -(α ^ 2) * deriv (deriv φ) Y := by
    have h1 : deriv ((-(α ^ 2)) • φ) = fun Z ↦ -(α ^ 2) * deriv φ Z := by
      ext Z
      exact deriv_const_mul_complex (-(α ^ 2)) φ Z
    rw [h1]
    exact deriv_const_mul_complex (-(α ^ 2)) (deriv φ) Y
  have hsmul_cd : ContDiffAt ℝ 2 ((-(α ^ 2)) • φ) Y := hφ2.const_smul (-(α ^ 2))
  rw [laplacianDeriv2Comm_apply, compressibleLaplacian_zero_mach, hlam,
    deriv_deriv_add_of_contDiffAt_two hddφ hsmul_cd, hsmul2]
  ring

/-- Airy--commutator--potential decomposition of the compressible Orr--Sommerfeld operator:
$\mathrm{OS}[\varphi](Y) = \mathrm{Airy}[\Lambda \varphi](Y)
+ \varepsilon [\Lambda, \partial_Y^2]\varphi(Y)
+ \partial_Y(A^{-1}\partial_Y U_s)(Y)\,\varphi(Y)$. -/
theorem orrSommerfeldOp_eq_airy_add_comm_add_potential {m : ℝ} (ε : ℂ) {U_s : ℝ → ℝ} {α c : ℂ}
    {φ : ℝ → ℂ} {Y : ℝ} (hU : DifferentiableAt ℝ U_s Y) (hA : machCoeff m U_s c Y ≠ 0)
    (hφ : ContDiffAt ℝ 4 φ Y) :
    orrSommerfeldOp m ε U_s α c φ Y =
      airyFourthOrderOp m ε U_s α c φ Y +
        ε * laplacianDeriv2Comm m U_s α c φ Y +
        deriv (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * ((deriv U_s Z : ℝ) : ℂ)) Y * φ Y := by
  have hφ2 : ContDiffAt ℝ 2 φ Y := hφ.of_le (by norm_num)
  have hddφ : ContDiffAt ℝ 2 (deriv (deriv φ)) Y :=
    contDiffAt_deriv_of_contDiffAt (contDiffAt_deriv_of_contDiffAt hφ)
  have hrewrite :
      (fun Z ↦ deriv (deriv φ) Z - α ^ 2 * φ Z) = deriv (deriv φ) + (-(α ^ 2)) • φ := by
    ext Z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsmul_cd : ContDiffAt ℝ 2 ((-(α ^ 2)) • φ) Y := hφ2.const_smul (-(α ^ 2))
  rw [orrSommerfeldOp_apply, hrewrite,
    compressibleLaplacian_add hU hA hddφ hsmul_cd,
    compressibleLaplacian_smul]
  simp only [airyFourthOrderOp_apply, airySecondOrderOp_apply, laplacianDeriv2Comm_apply,
    smul_eq_mul]
  ring

/-- Decomposition of the compressible Orr--Sommerfeld operator into its viscous fourth-order part
minus the compressible Rayleigh operator. -/
theorem orrSommerfeldOp_eq_viscous_sub_rayleigh (m : ℝ) (ε : ℂ) (U_s : ℝ → ℝ) (α c : ℂ)
    (φ : ℝ → ℂ) (Y : ℝ) :
    orrSommerfeldOp m ε U_s α c φ Y =
      ε * compressibleLaplacian m U_s α c (fun Z ↦ deriv (deriv φ) Z - α ^ 2 * φ Z) Y -
        rayleighOp m U_s α c φ Y := by
  simp only [orrSommerfeldOp_apply, rayleighOp_apply]
  ring

/-- Exact Airy--Airy--Rayleigh (AAR) one-step cancellation identity for the compressible
Orr--Sommerfeld operator. -/
theorem orrSommerfeldOp_aar_step {m : ℝ} {ε : ℂ} {U_s : ℝ → ℝ} {α c : ℂ}
    {ψ₀ ψ₁ φ F : ℝ → ℂ} {Y : ℝ}
    (hU : DifferentiableAt ℝ U_s Y) (hA : machCoeff m U_s c Y ≠ 0)
    (hψ₀ : ContDiffAt ℝ 4 ψ₀ Y) (hψ₁ : ContDiffAt ℝ 4 ψ₁ Y) (hφ : ContDiffAt ℝ 4 φ Y)
    (h0 : airyFourthOrderOp m ε U_s α c ψ₀ Y = F Y)
    (h1 : airyFourthOrderOp m ε U_s α c ψ₁ Y =
      -(ε * laplacianDeriv2Comm m U_s α c ψ₀ Y) -
        deriv (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * ((deriv U_s Z : ℝ) : ℂ)) Y * ψ₀ Y)
    (h2 : rayleighOp m U_s α c φ Y =
      ε * laplacianDeriv2Comm m U_s α c ψ₁ Y +
        deriv (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * ((deriv U_s Z : ℝ) : ℂ)) Y * ψ₁ Y) :
    orrSommerfeldOp m ε U_s α c (ψ₀ + ψ₁ + φ) Y =
      ε * compressibleLaplacian m U_s α c (fun Z ↦ deriv (deriv φ) Z - α ^ 2 * φ Z) Y + F Y := by
  have hadd_cd : ContDiffAt ℝ 4 (ψ₀ + ψ₁) Y := hψ₀.add hψ₁
  rw [orrSommerfeldOp_add ε hU hA hadd_cd hφ,
    orrSommerfeldOp_add ε hU hA hψ₀ hψ₁,
    orrSommerfeldOp_eq_airy_add_comm_add_potential ε hU hA hψ₀,
    orrSommerfeldOp_eq_airy_add_comm_add_potential ε hU hA hψ₁,
    orrSommerfeldOp_eq_viscous_sub_rayleigh, h0, h1, h2]
  ring


end

end HydrodynamicStability
