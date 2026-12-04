module

public import PaperLib.Analysis.PDE.HydrodynamicStability.CompressibleBoundaryLayer
public import PaperLib.Analysis.PDE.HydrodynamicStability.OrrSommerfeld
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Quasi-Incompressible and Quasi-Compressible Boundary Layer Splitting Systems

This module formalizes the coupled operator splitting between the quasi-incompressible system
$\mathcal{L}_Q$ and the quasi-compressible system $\mathcal{L}_S$, the exact stream-function
reduction to the compressible Orr--Sommerfeld equation, and the wall dispersion determinant
criterion for no-slip eigenmodes of the linearized compressible Navier--Stokes (LCNS) equations:

1. **Quasi-incompressible system and stream-function reduction** (`quasiIncompOp`, `osForcing`,
   `quasiIncompDensity`, `quasiIncompVelU`, `quasiIncompVelV`,
   `deriv_quasiIncompDensity_of_orrSommerfeldOp`, `quasiIncompOp_of_orrSommerfeldOp`): exact
   reconstruction of a solution $(\rho, u, v)$ of the quasi-incompressible system $\mathcal{L}_Q$
   from a stream function $\varphi$ solving the forced compressible Orr--Sommerfeld equation.
2. **Quasi-compressible system and LCNS operator splittings** (`quasiCompOp`,
   `quasiCompDensityOp`, `lcnsOp_sub_quasiIncompOp`, `lcnsOp_sub_quasiCompOp`): the
   quasi-compressible operator $\mathcal{L}_S$, its scalar density operator, and the exact
   remainder formulas for $\mathcal{L} - \mathcal{L}_Q$ and $\mathcal{L} - \mathcal{L}_S$.
3. **Dispersion determinant and no-slip linear combination** (`dispersionDet`,
   `dispersionDet_eq_zero_iff_div`, `exists_noSlip_lcns_of_dispersionDet_zero`): vanishing of the
   wall dispersion determinant yields a nontrivial linear combination of slow and fast LCNS modes
   satisfying the no-slip boundary condition and far-field decay.

All results are proved under standard Lean axioms.

## Main declarations

* `HydrodynamicStability.quasiIncompOp`, `HydrodynamicStability.osForcing`,
  `HydrodynamicStability.quasiIncompDensity`, `HydrodynamicStability.quasiIncompVelU`,
  `HydrodynamicStability.quasiIncompVelV`,
  `HydrodynamicStability.deriv_quasiIncompDensity_of_orrSommerfeldOp`,
  `HydrodynamicStability.quasiIncompOp_of_orrSommerfeldOp`: quasi-incompressible system and exact
  stream-function reduction.
* `HydrodynamicStability.quasiCompOp`, `HydrodynamicStability.quasiCompDensityOp`,
  `HydrodynamicStability.lcnsOp_sub_quasiIncompOp`,
  `HydrodynamicStability.lcnsOp_sub_quasiCompOp`: quasi-compressible system and exact LCNS
  operator splitting identities.
* `HydrodynamicStability.dispersionDet`, `HydrodynamicStability.dispersionDet_eq_zero_iff_div`,
  `HydrodynamicStability.exists_noSlip_lcns_of_dispersionDet_zero`: dispersion determinant and
  nontrivial no-slip LCNS eigenmode construction.
-/

namespace HydrodynamicStability

open MeasureTheory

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


/-! ### 2. Quasi-incompressible system ($\mathcal{L}_Q$) and stream-function reduction -/

/-- The quasi-incompressible differential operator $\mathcal{L}_Q$ acting on normal-mode
perturbations `(ρ, u, v)` at rescaled wall-normal coordinate `Y`. -/
noncomputable def quasiIncompOp (m ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ)
    (ρ u v : ℝ → ℂ) (Y : ℝ) : ℂ × ℂ × ℂ :=
  (Complex.I * α * ((U_s Y : ℂ) - c) * ρ Y + divAlpha α u v Y,
   (Real.sqrt ν : ℂ) *
       (deriv (deriv (fun Z ↦ u Z + ((U_s Z : ℂ) - c) * ρ Z)) Y -
         α ^ 2 * (u Y + ((U_s Y : ℂ) - c) * ρ Y)) -
     Complex.I * α * ((U_s Y : ℂ) - c) * u Y -
     v Y * ((deriv U_s Y : ℝ) : ℂ) -
     Complex.I * α * ((m : ℂ) ^ 2)⁻¹ * ρ Y,
   (Real.sqrt ν : ℂ) * (deriv (deriv v) Y - α ^ 2 * v Y) -
     Complex.I * α * ((U_s Y : ℂ) - c) * v Y -
     ((m : ℂ) ^ 2)⁻¹ * deriv ρ Y)

theorem quasiIncompOp_def (m ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (ρ u v : ℝ → ℂ) :
    quasiIncompOp m ν U_s α c ρ u v = fun Y ↦
      (Complex.I * α * ((U_s Y : ℂ) - c) * ρ Y + divAlpha α u v Y,
       (Real.sqrt ν : ℂ) *
           (deriv (deriv (fun Z ↦ u Z + ((U_s Z : ℂ) - c) * ρ Z)) Y -
             α ^ 2 * (u Y + ((U_s Y : ℂ) - c) * ρ Y)) -
         Complex.I * α * ((U_s Y : ℂ) - c) * u Y -
         v Y * ((deriv U_s Y : ℝ) : ℂ) -
         Complex.I * α * ((m : ℂ) ^ 2)⁻¹ * ρ Y,
       (Real.sqrt ν : ℂ) * (deriv (deriv v) Y - α ^ 2 * v Y) -
         Complex.I * α * ((U_s Y : ℂ) - c) * v Y -
         ((m : ℂ) ^ 2)⁻¹ * deriv ρ Y) := by
  rfl

@[simp]
theorem quasiIncompOp_apply (m ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (ρ u v : ℝ → ℂ) (Y : ℝ) :
    quasiIncompOp m ν U_s α c ρ u v Y =
      (Complex.I * α * ((U_s Y : ℂ) - c) * ρ Y + divAlpha α u v Y,
       (Real.sqrt ν : ℂ) *
           (deriv (deriv (fun Z ↦ u Z + ((U_s Z : ℂ) - c) * ρ Z)) Y -
             α ^ 2 * (u Y + ((U_s Y : ℂ) - c) * ρ Y)) -
         Complex.I * α * ((U_s Y : ℂ) - c) * u Y -
         v Y * ((deriv U_s Y : ℝ) : ℂ) -
         Complex.I * α * ((m : ℂ) ^ 2)⁻¹ * ρ Y,
       (Real.sqrt ν : ℂ) * (deriv (deriv v) Y - α ^ 2 * v Y) -
         Complex.I * α * ((U_s Y : ℂ) - c) * v Y -
         ((m : ℂ) ^ 2)⁻¹ * deriv ρ Y) := by
  rfl

/-- The quasi-incompressible operator vanishes on `(0, 0, 0)`. -/
theorem quasiIncompOp_zero (m ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (Y : ℝ) :
    quasiIncompOp m ν U_s α c 0 0 0 Y = 0 := by
  simp [quasiIncompOp_apply, divAlpha_apply]

/-- Additivity of the quasi-incompressible operator on `C^2` fields when `U_s` is `C^2` at `Y`. -/
theorem quasiIncompOp_add (m ν : ℝ) {U_s : ℝ → ℝ} (α c : ℂ)
    {ρ₁ ρ₂ u₁ u₂ v₁ v₂ : ℝ → ℂ} {Y : ℝ}
    (hU : ContDiffAt ℝ 2 U_s Y)
    (hρ₁ : ContDiffAt ℝ 2 ρ₁ Y) (hρ₂ : ContDiffAt ℝ 2 ρ₂ Y)
    (hu₁ : ContDiffAt ℝ 2 u₁ Y) (hu₂ : ContDiffAt ℝ 2 u₂ Y)
    (hv₁ : ContDiffAt ℝ 2 v₁ Y) (hv₂ : ContDiffAt ℝ 2 v₂ Y) :
    quasiIncompOp m ν U_s α c (ρ₁ + ρ₂) (u₁ + u₂) (v₁ + v₂) Y =
      quasiIncompOp m ν U_s α c ρ₁ u₁ v₁ Y + quasiIncompOp m ν U_s α c ρ₂ u₂ v₂ Y := by
  have hUc : ContDiffAt ℝ 2 (fun Z ↦ (U_s Z : ℂ) - c) Y :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp Y hU).sub contDiffAt_const
  have hw₁ : ContDiffAt ℝ 2 (fun Z ↦ u₁ Z + ((U_s Z : ℂ) - c) * ρ₁ Z) Y :=
    hu₁.add (hUc.mul hρ₁)
  have hw₂ : ContDiffAt ℝ 2 (fun Z ↦ u₂ Z + ((U_s Z : ℂ) - c) * ρ₂ Z) Y :=
    hu₂.add (hUc.mul hρ₂)
  have hw_eq :
      (fun Z ↦ (u₁ + u₂) Z + ((U_s Z : ℂ) - c) * (ρ₁ + ρ₂) Z) =
        (fun Z ↦ u₁ Z + ((U_s Z : ℂ) - c) * ρ₁ Z) +
          (fun Z ↦ u₂ Z + ((U_s Z : ℂ) - c) * ρ₂ Z) := by
    ext Z
    simp only [Pi.add_apply]
    ring
  have hv₁_at : DifferentiableAt ℝ v₁ Y := hv₁.differentiableAt (by norm_num)
  have hv₂_at : DifferentiableAt ℝ v₂ Y := hv₂.differentiableAt (by norm_num)
  have hρ₁_at : DifferentiableAt ℝ ρ₁ Y := hρ₁.differentiableAt (by norm_num)
  have hρ₂_at : DifferentiableAt ℝ ρ₂ Y := hρ₂.differentiableAt (by norm_num)
  apply Prod.ext
  · simp only [quasiIncompOp_apply, Prod.fst_add, Pi.add_apply]
    rw [divAlpha_add α hv₁_at hv₂_at]
    ring
  · apply Prod.ext
    · simp only [quasiIncompOp_apply, Prod.snd_add, Prod.fst_add]
      rw [hw_eq, deriv_deriv_add_of_contDiffAt_two hw₁ hw₂]
      simp only [Pi.add_apply]
      ring
    · simp only [quasiIncompOp_apply, Prod.snd_add, Pi.add_apply]
      rw [deriv_deriv_add_of_contDiffAt_two hv₁ hv₂, deriv_add hρ₁_at hρ₂_at]
      ring

/-- Complex homogeneity of the quasi-incompressible operator under scalar multiplication. -/
theorem quasiIncompOp_smul (m ν : ℝ) (U_s : ℝ → ℝ) (α c k : ℂ) (ρ u v : ℝ → ℂ) (Y : ℝ) :
    quasiIncompOp m ν U_s α c (k • ρ) (k • u) (k • v) Y =
      k • quasiIncompOp m ν U_s α c ρ u v Y := by
  have hderiv_smul : ∀ (f : ℝ → ℂ), deriv (k • f) = fun Z ↦ k * deriv f Z := fun f ↦ by
    ext Z
    exact deriv_const_mul_complex k f Z
  have hderiv2_smul : ∀ (f : ℝ → ℂ), deriv (deriv (k • f)) Y = k * deriv (deriv f) Y := fun f ↦ by
    rw [hderiv_smul f]
    exact deriv_const_mul_complex k (deriv f) Y
  have hcomb :
      (fun Z ↦ (k • u) Z + ((U_s Z : ℂ) - c) * (k • ρ) Z) =
        k • (fun Z ↦ u Z + ((U_s Z : ℂ) - c) * ρ Z) := by
    ext Z
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  apply Prod.ext
  · simp only [quasiIncompOp_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    rw [divAlpha_smul, smul_eq_mul]
    ring
  · apply Prod.ext
    · simp only [quasiIncompOp_apply, Prod.smul_snd, Prod.smul_fst]
      rw [hcomb, hderiv2_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [quasiIncompOp_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      rw [hderiv2_smul v, hderiv_smul ρ]
      ring

/-- The effective Orr--Sommerfeld forcing
$\Omega(f_u, f_v)(Y) = (i\alpha)^{-1}\partial_Y(A^{-1} f_u)(Y) - f_v(Y)$ induced by momentum
forcings `(f_u, f_v)`. -/
noncomputable def osForcing (m : ℝ) (U_s : ℝ → ℝ) (α c : ℂ)
    (f_u f_v : ℝ → ℂ) (Y : ℝ) : ℂ :=
  (Complex.I * α)⁻¹ * deriv (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * f_u Z) Y - f_v Y

theorem osForcing_def (m : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (f_u f_v : ℝ → ℂ) :
    osForcing m U_s α c f_u f_v = fun Y ↦
      (Complex.I * α)⁻¹ * deriv (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * f_u Z) Y - f_v Y := by
  rfl

@[simp]
theorem osForcing_apply (m : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (f_u f_v : ℝ → ℂ) (Y : ℝ) :
    osForcing m U_s α c f_u f_v Y =
      (Complex.I * α)⁻¹ * deriv (fun Z ↦ (machCoeff m U_s c Z)⁻¹ * f_u Z) Y - f_v Y := by
  rfl

/-- The density perturbation reconstructed from a compressible Orr--Sommerfeld stream function `φ`
and streamwise momentum forcing `f_u`. -/
noncomputable def quasiIncompDensity (m ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ)
    (φ f_u : ℝ → ℂ) (Y : ℝ) : ℂ :=
  (m : ℂ) ^ 2 * (machCoeff m U_s c Y)⁻¹ *
    (viscousParam ν α * (deriv (deriv (deriv φ)) Y - α ^ 2 * deriv φ Y) -
      ((U_s Y : ℂ) - c) * deriv φ Y +
      ((deriv U_s Y : ℝ) : ℂ) * φ Y -
      f_u Y / (Complex.I * α))

theorem quasiIncompDensity_def (m ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (φ f_u : ℝ → ℂ) :
    quasiIncompDensity m ν U_s α c φ f_u = fun Y ↦
      (m : ℂ) ^ 2 * (machCoeff m U_s c Y)⁻¹ *
        (viscousParam ν α * (deriv (deriv (deriv φ)) Y - α ^ 2 * deriv φ Y) -
          ((U_s Y : ℂ) - c) * deriv φ Y +
          ((deriv U_s Y : ℝ) : ℂ) * φ Y -
          f_u Y / (Complex.I * α)) := by
  rfl

@[simp]
theorem quasiIncompDensity_apply (m ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (φ f_u : ℝ → ℂ) (Y : ℝ) :
    quasiIncompDensity m ν U_s α c φ f_u Y =
      (m : ℂ) ^ 2 * (machCoeff m U_s c Y)⁻¹ *
        (viscousParam ν α * (deriv (deriv (deriv φ)) Y - α ^ 2 * deriv φ Y) -
          ((U_s Y : ℂ) - c) * deriv φ Y +
          ((deriv U_s Y : ℝ) : ℂ) * φ Y -
          f_u Y / (Complex.I * α)) := by
  rfl

/-- The streamwise velocity perturbation reconstructed from a stream function `φ` and forcing `f_u`:
$u(Y) = \varphi'(Y) - (U_s(Y) - c)\rho(Y)$. -/
noncomputable def quasiIncompVelU (m ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ)
    (φ f_u : ℝ → ℂ) (Y : ℝ) : ℂ :=
  deriv φ Y - ((U_s Y : ℂ) - c) * quasiIncompDensity m ν U_s α c φ f_u Y

theorem quasiIncompVelU_def (m ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (φ f_u : ℝ → ℂ) :
    quasiIncompVelU m ν U_s α c φ f_u = fun Y ↦
      deriv φ Y - ((U_s Y : ℂ) - c) * quasiIncompDensity m ν U_s α c φ f_u Y := by
  rfl

@[simp]
theorem quasiIncompVelU_apply (m ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (φ f_u : ℝ → ℂ) (Y : ℝ) :
    quasiIncompVelU m ν U_s α c φ f_u Y =
      deriv φ Y - ((U_s Y : ℂ) - c) * quasiIncompDensity m ν U_s α c φ f_u Y := by
  rfl

/-- The wall-normal velocity perturbation reconstructed from a stream function `φ`:
$v(Y) = -i\alpha\,\varphi(Y)$. -/
def quasiIncompVelV (α : ℂ) (φ : ℝ → ℂ) (Y : ℝ) : ℂ :=
  -(Complex.I * α) * φ Y

theorem quasiIncompVelV_def (α : ℂ) (φ : ℝ → ℂ) :
    quasiIncompVelV α φ = fun Y ↦ -(Complex.I * α) * φ Y := by
  rfl

@[simp]
theorem quasiIncompVelV_apply (α : ℂ) (φ : ℝ → ℂ) (Y : ℝ) :
    quasiIncompVelV α φ Y = -(Complex.I * α) * φ Y := by
  rfl

/-- Exact density-derivative identity for a stream-function solution of the forced compressible
Orr--Sommerfeld equation. -/
theorem deriv_quasiIncompDensity_of_orrSommerfeldOp {m ν : ℝ} {U_s : ℝ → ℝ} {α c : ℂ}
    {φ f_u f_v : ℝ → ℂ} {Y : ℝ}
    (hA : machCoeff m U_s c Y ≠ 0)
    (hU : ContDiffAt ℝ 2 U_s Y) (hφ : ContDiffAt ℝ 4 φ Y) (hfu : DifferentiableAt ℝ f_u Y)
    (hOS : orrSommerfeldOp m (viscousParam ν α) U_s α c φ Y = osForcing m U_s α c f_u f_v Y) :
    deriv (quasiIncompDensity m ν U_s α c φ f_u) Y =
      (m : ℂ) ^ 2 * α ^ 2 *
        (viscousParam ν α * (deriv (deriv φ) Y - α ^ 2 * φ Y) - ((U_s Y : ℂ) - c) * φ Y) -
      (m : ℂ) ^ 2 * f_v Y := by
  set ε : ℂ := viscousParam ν α
  have hAinv : DifferentiableAt ℝ (fun Z ↦ (machCoeff m U_s c Z)⁻¹) Y :=
    differentiableAt_machCoeff_inv (hU.differentiableAt (by norm_num)) hA
  have hU_c : ContDiffAt ℝ 2 (fun Z ↦ (U_s Z : ℂ) - c) Y :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp Y hU).sub contDiffAt_const
  have hU_c_at : DifferentiableAt ℝ (fun Z ↦ (U_s Z : ℂ) - c) Y :=
    hU_c.differentiableAt (by norm_num)
  have hU_c_deriv : deriv (fun Z ↦ (U_s Z : ℂ) - c) Y = ((deriv U_s Y : ℝ) : ℂ) :=
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt Y
      (hU.differentiableAt (by norm_num)).hasDerivAt).sub_const c).deriv
  have hdU_at : DifferentiableAt ℝ (fun Z ↦ ((deriv U_s Z : ℝ) : ℂ)) Y :=
    Complex.ofRealCLM.differentiableAt.comp Y
      ((hU.derivWithin (by norm_num) : ContDiffAt ℝ 1 (deriv U_s) Y).differentiableAt (by norm_num))
  have hφ_at : DifferentiableAt ℝ φ Y := hφ.differentiableAt (by norm_num)
  have hdφ_at : DifferentiableAt ℝ (deriv φ) Y :=
    (contDiffAt_deriv_of_contDiffAt (n := 3) hφ).differentiableAt (by norm_num)
  have hddφ : ContDiffAt ℝ 2 (deriv (deriv φ)) Y :=
    contDiffAt_deriv_of_contDiffAt (contDiffAt_deriv_of_contDiffAt hφ)
  have hdddφ_at : DifferentiableAt ℝ (deriv (deriv (deriv φ))) Y :=
    (contDiffAt_deriv_of_contDiffAt (n := 1) hddφ).differentiableAt (by norm_num)
  have hg_ev :
      (fun Z ↦ deriv (deriv (deriv φ)) Z - α ^ 2 * deriv φ Z) =ᶠ[nhds Y]
        deriv (fun Z ↦ deriv (deriv φ) Z - α ^ 2 * φ Z) := by
    have hdd_ev : ∀ᶠ Z in nhds Y, DifferentiableAt ℝ (deriv (deriv φ)) Z :=
      (eventually_diffAt_of_contDiffAt_two hddφ).1
    have hφ_ev : ∀ᶠ Z in nhds Y, DifferentiableAt ℝ φ Z :=
      (eventually_diffAt_of_contDiffAt_two (hφ.of_le (by norm_num))).1
    filter_upwards [hdd_ev, hφ_ev] with Z hZ1 hZ2
    have h1 : HasDerivAt (fun W ↦ deriv (deriv φ) W - α ^ 2 * φ W)
        (deriv (deriv (deriv φ)) Z - α ^ 2 * deriv φ Z) Z :=
      hZ1.hasDerivAt.sub (hZ2.hasDerivAt.const_mul (α ^ 2))
    exact h1.deriv.symm
  have ht1_ev :
      (fun Z ↦ ε * ((machCoeff m U_s c Z)⁻¹ *
        (deriv (deriv (deriv φ)) Z - α ^ 2 * deriv φ Z))) =ᶠ[nhds Y]
        (fun Z ↦ ε * ((machCoeff m U_s c Z)⁻¹ *
          deriv (fun W ↦ deriv (deriv φ) W - α ^ 2 * φ W) Z)) := by
    filter_upwards [hg_ev] with Z hZ
    rw [hZ]
  have ht1_diff :
      DifferentiableAt ℝ
        (fun Z ↦ ε * ((machCoeff m U_s c Z)⁻¹ *
          (deriv (deriv (deriv φ)) Z - α ^ 2 * deriv φ Z))) Y :=
    (hAinv.fun_mul (hdddφ_at.fun_sub (hdφ_at.const_mul (α ^ 2)))).const_mul ε
  have ht2_diff :
      DifferentiableAt ℝ
        (fun Z ↦ ((U_s Z : ℂ) - c) * ((machCoeff m U_s c Z)⁻¹ * deriv φ Z)) Y :=
    hU_c_at.fun_mul (hAinv.fun_mul hdφ_at)
  have ht3_diff :
      DifferentiableAt ℝ
        (fun Z ↦ ((machCoeff m U_s c Z)⁻¹ * ((deriv U_s Z : ℝ) : ℂ)) * φ Z) Y :=
    (hAinv.fun_mul hdU_at).fun_mul hφ_at
  have ht4_diff :
      DifferentiableAt ℝ
        (fun Z ↦ (Complex.I * α)⁻¹ * ((machCoeff m U_s c Z)⁻¹ * f_u Z)) Y :=
    (hAinv.fun_mul hfu).const_mul (Complex.I * α)⁻¹
  have hdecomp :
      quasiIncompDensity m ν U_s α c φ f_u =
        fun Z ↦ (m : ℂ) ^ 2 *
          ((ε * ((machCoeff m U_s c Z)⁻¹ * (deriv (deriv (deriv φ)) Z - α ^ 2 * deriv φ Z)) -
            ((U_s Z : ℂ) - c) * ((machCoeff m U_s c Z)⁻¹ * deriv φ Z)) +
            ((machCoeff m U_s c Z)⁻¹ * ((deriv U_s Z : ℝ) : ℂ)) * φ Z -
            (Complex.I * α)⁻¹ * ((machCoeff m U_s c Z)⁻¹ * f_u Z)) := by
    ext Z
    simp only [quasiIncompDensity_apply, ε, div_eq_mul_inv]
    ring
  rw [hdecomp, deriv_const_mul_complex,
    deriv_fun_sub ((ht1_diff.fun_sub ht2_diff).fun_add ht3_diff) ht4_diff,
    deriv_fun_add (ht1_diff.fun_sub ht2_diff) ht3_diff,
    deriv_fun_sub ht1_diff ht2_diff,
    ht1_ev.deriv_eq, deriv_const_mul_complex, deriv_const_mul_complex,
    deriv_fun_mul hU_c_at (hAinv.fun_mul hdφ_at),
    deriv_fun_mul (hAinv.fun_mul hdU_at) hφ_at, hU_c_deriv]
  simp only [orrSommerfeldOp_apply, compressibleLaplacian_apply, osForcing_apply] at hOS
  linear_combination (m : ℂ) ^ 2 * hOS

/-- Exact stream-function reduction: if `φ` solves the forced compressible Orr--Sommerfeld equation
with forcing `osForcing m U_s α c f_u f_v`, then the reconstructed fields
`(quasiIncompDensity, quasiIncompVelU, quasiIncompVelV)` solve the quasi-incompressible system
`quasiIncompOp m ν U_s α c ρ u v Y = (0, f_u Y, f_v Y)`. -/
theorem quasiIncompOp_of_orrSommerfeldOp {m ν : ℝ} {U_s : ℝ → ℝ} {α c : ℂ}
    {φ f_u f_v : ℝ → ℂ} {Y : ℝ}
    (hm : m ≠ 0) (hα : α ≠ 0) (hA : machCoeff m U_s c Y ≠ 0)
    (hU : ContDiffAt ℝ 2 U_s Y) (hφ : ContDiffAt ℝ 4 φ Y) (hfu : DifferentiableAt ℝ f_u Y)
    (hOS : orrSommerfeldOp m (viscousParam ν α) U_s α c φ Y = osForcing m U_s α c f_u f_v Y) :
    quasiIncompOp m ν U_s α c
      (quasiIncompDensity m ν U_s α c φ f_u)
      (quasiIncompVelU m ν U_s α c φ f_u)
      (quasiIncompVelV α φ) Y = (0, f_u Y, f_v Y) := by
  set ρ := quasiIncompDensity m ν U_s α c φ f_u
  set u := quasiIncompVelU m ν U_s α c φ f_u
  set v := quasiIncompVelV α φ
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hIα : Complex.I * α ≠ 0 := mul_ne_zero Complex.I_ne_zero hα
  have hsqrt : (Real.sqrt ν : ℂ) = viscousParam ν α * (Complex.I * α) :=
    (viscousParam_mul_I_mul_alpha hα).symm
  have hdv : deriv v = fun Z ↦ -(Complex.I * α) * deriv φ Z := by
    ext Z
    exact deriv_const_mul_complex (-(Complex.I * α)) φ Z
  have hddv : deriv (deriv v) Y = -(Complex.I * α) * deriv (deriv φ) Y := by
    rw [hdv]
    exact deriv_const_mul_complex (-(Complex.I * α)) (deriv φ) Y
  have hu_add : (fun Z ↦ u Z + ((U_s Z : ℂ) - c) * ρ Z) = deriv φ := by
    ext Z
    simp only [u, quasiIncompVelU_apply]
    ring
  have hdρ : deriv ρ Y =
      (m : ℂ) ^ 2 * α ^ 2 *
        (viscousParam ν α * (deriv (deriv φ) Y - α ^ 2 * φ Y) - ((U_s Y : ℂ) - c) * φ Y) -
      (m : ℂ) ^ 2 * f_v Y :=
    deriv_quasiIncompDensity_of_orrSommerfeldOp hA hU hφ hfu hOS
  apply Prod.ext
  · simp only [quasiIncompOp_apply, divAlpha_apply, hdv, u, v, quasiIncompVelU_apply,
      quasiIncompVelV_apply]
    ring
  · apply Prod.ext
    · simp only [quasiIncompOp_apply, hu_add]
      rw [hsqrt]
      simp only [u, v, ρ, quasiIncompVelU_apply, quasiIncompVelV_apply, quasiIncompDensity_apply]
      field_simp [hmC, hIα, hA]
      rw [machCoeff_apply]
      ring
    · simp only [quasiIncompOp_apply, hddv, hdρ]
      rw [hsqrt]
      simp only [v, quasiIncompVelV_apply]
      field_simp [hmC]
      ring_nf
      simp only [Complex.I_sq]
      ring

/-! ### 3. Quasi-compressible system ($\mathcal{L}_S$) and LCNS operator splitting -/

/-- The quasi-compressible differential-integral operator $\mathcal{L}_S$ acting on normal-mode
perturbations `(ρ, u, v)` at `Y`. -/
noncomputable def quasiCompOp (m lam ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ)
    (ρ u v : ℝ → ℂ) (Y : ℝ) : ℂ × ℂ × ℂ :=
  (Complex.I * α * ((U_s Y : ℂ) - c) * ρ Y + divAlpha α u v Y,
   (Real.sqrt ν : ℂ) * (deriv (deriv u) Y - α ^ 2 * u Y) +
     Complex.I * α * (lam : ℂ) * (Real.sqrt ν : ℂ) * divAlpha α u v Y -
     Complex.I * α * ((U_s Y : ℂ) - c) * u Y -
     (Complex.I * α * ((m : ℂ) ^ 2)⁻¹ +
       (Real.sqrt ν : ℂ) * ((deriv (deriv U_s) Y : ℝ) : ℂ)) * ρ Y,
   (Real.sqrt ν : ℂ) * (deriv (deriv v) Y - α ^ 2 * v Y) +
     (lam : ℂ) * (Real.sqrt ν : ℂ) * deriv (divAlpha α u v) Y -
     Complex.I * α * ((U_s Y : ℂ) - c) * v Y -
     (∫ Z in Set.Ioi Y, Complex.I * α * ((deriv U_s Z : ℝ) : ℂ) * v Z) -
     ((m : ℂ) ^ 2)⁻¹ * deriv ρ Y)

theorem quasiCompOp_def (m lam ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (ρ u v : ℝ → ℂ) :
    quasiCompOp m lam ν U_s α c ρ u v = fun Y ↦
      (Complex.I * α * ((U_s Y : ℂ) - c) * ρ Y + divAlpha α u v Y,
       (Real.sqrt ν : ℂ) * (deriv (deriv u) Y - α ^ 2 * u Y) +
         Complex.I * α * (lam : ℂ) * (Real.sqrt ν : ℂ) * divAlpha α u v Y -
         Complex.I * α * ((U_s Y : ℂ) - c) * u Y -
         (Complex.I * α * ((m : ℂ) ^ 2)⁻¹ +
           (Real.sqrt ν : ℂ) * ((deriv (deriv U_s) Y : ℝ) : ℂ)) * ρ Y,
       (Real.sqrt ν : ℂ) * (deriv (deriv v) Y - α ^ 2 * v Y) +
         (lam : ℂ) * (Real.sqrt ν : ℂ) * deriv (divAlpha α u v) Y -
         Complex.I * α * ((U_s Y : ℂ) - c) * v Y -
         (∫ Z in Set.Ioi Y, Complex.I * α * ((deriv U_s Z : ℝ) : ℂ) * v Z) -
         ((m : ℂ) ^ 2)⁻¹ * deriv ρ Y) := by
  rfl

@[simp]
theorem quasiCompOp_apply (m lam ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (ρ u v : ℝ → ℂ) (Y : ℝ) :
    quasiCompOp m lam ν U_s α c ρ u v Y =
      (Complex.I * α * ((U_s Y : ℂ) - c) * ρ Y + divAlpha α u v Y,
       (Real.sqrt ν : ℂ) * (deriv (deriv u) Y - α ^ 2 * u Y) +
         Complex.I * α * (lam : ℂ) * (Real.sqrt ν : ℂ) * divAlpha α u v Y -
         Complex.I * α * ((U_s Y : ℂ) - c) * u Y -
         (Complex.I * α * ((m : ℂ) ^ 2)⁻¹ +
           (Real.sqrt ν : ℂ) * ((deriv (deriv U_s) Y : ℝ) : ℂ)) * ρ Y,
       (Real.sqrt ν : ℂ) * (deriv (deriv v) Y - α ^ 2 * v Y) +
         (lam : ℂ) * (Real.sqrt ν : ℂ) * deriv (divAlpha α u v) Y -
         Complex.I * α * ((U_s Y : ℂ) - c) * v Y -
         (∫ Z in Set.Ioi Y, Complex.I * α * ((deriv U_s Z : ℝ) : ℂ) * v Z) -
         ((m : ℂ) ^ 2)⁻¹ * deriv ρ Y) := by
  rfl

/-- The scalar second-order density operator associated with the quasi-compressible system
$\mathcal{L}_S$. -/
noncomputable def quasiCompDensityOp (m lam ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ)
    (ρ : ℝ → ℂ) (Y : ℝ) : ℂ :=
  -(Complex.I * α * (Real.sqrt ν : ℂ) * (1 + (lam : ℂ))) *
      (deriv (deriv (fun Z ↦ ((U_s Z : ℂ) - c) * ρ Z)) Y -
        α ^ 2 * (((U_s Y : ℂ) - c) * ρ Y)) -
    α ^ 2 * ((U_s Y : ℂ) - c) ^ 2 * ρ Y -
    ((m : ℂ) ^ 2)⁻¹ * (deriv (deriv ρ) Y - α ^ 2 * ρ Y) -
    Complex.I * α * (Real.sqrt ν : ℂ) * ((deriv (deriv U_s) Y : ℝ) : ℂ) * ρ Y

theorem quasiCompDensityOp_def (m lam ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (ρ : ℝ → ℂ) :
    quasiCompDensityOp m lam ν U_s α c ρ = fun Y ↦
      -(Complex.I * α * (Real.sqrt ν : ℂ) * (1 + (lam : ℂ))) *
          (deriv (deriv (fun Z ↦ ((U_s Z : ℂ) - c) * ρ Z)) Y -
            α ^ 2 * (((U_s Y : ℂ) - c) * ρ Y)) -
        α ^ 2 * ((U_s Y : ℂ) - c) ^ 2 * ρ Y -
        ((m : ℂ) ^ 2)⁻¹ * (deriv (deriv ρ) Y - α ^ 2 * ρ Y) -
        Complex.I * α * (Real.sqrt ν : ℂ) * ((deriv (deriv U_s) Y : ℝ) : ℂ) * ρ Y := by
  rfl

@[simp]
theorem quasiCompDensityOp_apply (m lam ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ) (ρ : ℝ → ℂ) (Y : ℝ) :
    quasiCompDensityOp m lam ν U_s α c ρ Y =
      -(Complex.I * α * (Real.sqrt ν : ℂ) * (1 + (lam : ℂ))) *
          (deriv (deriv (fun Z ↦ ((U_s Z : ℂ) - c) * ρ Z)) Y -
            α ^ 2 * (((U_s Y : ℂ) - c) * ρ Y)) -
        α ^ 2 * ((U_s Y : ℂ) - c) ^ 2 * ρ Y -
        ((m : ℂ) ^ 2)⁻¹ * (deriv (deriv ρ) Y - α ^ 2 * ρ Y) -
        Complex.I * α * (Real.sqrt ν : ℂ) * ((deriv (deriv U_s) Y : ℝ) : ℂ) * ρ Y := by
  rfl

/-- Exact splitting remainder $\mathcal{L}(\rho, u, v) - \mathcal{L}_Q(\rho, u, v)$ between the
full LCNS operator and the quasi-incompressible operator for `C^2` fields. -/
theorem lcnsOp_sub_quasiIncompOp (m lam ν : ℝ) {U_s : ℝ → ℝ} (α c : ℂ)
    {ρ u v : ℝ → ℂ} {Y : ℝ}
    (hU : ContDiffAt ℝ 2 U_s Y) (hρ : ContDiffAt ℝ 2 ρ Y) (hu : ContDiffAt ℝ 2 u Y) :
    lcnsOp m lam ν U_s α c ρ u v Y - quasiIncompOp m ν U_s α c ρ u v Y =
      (0,
       -(Real.sqrt ν : ℂ) *
           (deriv (deriv (fun Z ↦ ((U_s Z : ℂ) - c) * ρ Z)) Y -
             α ^ 2 * (((U_s Y : ℂ) - c) * ρ Y)) +
         Complex.I * α * (lam : ℂ) * (Real.sqrt ν : ℂ) * divAlpha α u v Y -
         (Real.sqrt ν : ℂ) * ((deriv (deriv U_s) Y : ℝ) : ℂ) * ρ Y,
       (lam : ℂ) * (Real.sqrt ν : ℂ) * deriv (divAlpha α u v) Y) := by
  have hUc : ContDiffAt ℝ 2 (fun Z ↦ (U_s Z : ℂ) - c) Y :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp Y hU).sub contDiffAt_const
  have hprod : ContDiffAt ℝ 2 (fun Z ↦ ((U_s Z : ℂ) - c) * ρ Z) Y := hUc.mul hρ
  have hsum : (fun Z ↦ u Z + ((U_s Z : ℂ) - c) * ρ Z) =
      u + (fun Z ↦ ((U_s Z : ℂ) - c) * ρ Z) := rfl
  apply Prod.ext
  · simp only [lcnsOp_apply, quasiIncompOp_apply, Prod.fst_sub]
    ring
  · apply Prod.ext
    · simp only [lcnsOp_apply, quasiIncompOp_apply, Prod.snd_sub, Prod.fst_sub]
      rw [hsum, deriv_deriv_add_of_contDiffAt_two hu hprod]
      ring
    · simp only [lcnsOp_apply, quasiIncompOp_apply, Prod.snd_sub]
      ring

/-- Exact splitting remainder $\mathcal{L}(\rho, u, v) - \mathcal{L}_S(\rho, u, v)$ between the
full LCNS operator and the quasi-compressible operator. -/
theorem lcnsOp_sub_quasiCompOp (m lam ν : ℝ) (U_s : ℝ → ℝ) (α c : ℂ)
    (ρ u v : ℝ → ℂ) (Y : ℝ) :
    lcnsOp m lam ν U_s α c ρ u v Y - quasiCompOp m lam ν U_s α c ρ u v Y =
      (0,
       -(((deriv U_s Y : ℝ) : ℂ) * v Y),
       ∫ Z in Set.Ioi Y, Complex.I * α * ((deriv U_s Z : ℝ) : ℂ) * v Z) := by
  apply Prod.ext
  · simp only [lcnsOp_apply, quasiCompOp_apply, Prod.fst_sub]
    ring
  · apply Prod.ext
    · simp only [lcnsOp_apply, quasiCompOp_apply, Prod.snd_sub, Prod.fst_sub]
      ring
    · simp only [lcnsOp_apply, quasiCompOp_apply, Prod.snd_sub]
      ring

/-! ### 4. Dispersion determinant and no-slip linear combination -/

/-- The wall dispersion determinant $D = u_s(0) v_f(0) - u_f(0) v_s(0)$ associated with slow and
fast normal-mode velocity profiles `(u_s, v_s)` and `(u_f, v_f)`. -/
def dispersionDet (u_s v_s u_f v_f : ℝ → ℂ) : ℂ :=
  u_s 0 * v_f 0 - u_f 0 * v_s 0

theorem dispersionDet_def (u_s v_s u_f : ℝ → ℂ) :
    dispersionDet u_s v_s u_f = fun v_f ↦ u_s 0 * v_f 0 - u_f 0 * v_s 0 := by
  rfl

@[simp]
theorem dispersionDet_apply (u_s v_s u_f v_f : ℝ → ℂ) :
    dispersionDet u_s v_s u_f v_f = u_s 0 * v_f 0 - u_f 0 * v_s 0 := by
  rfl

/-- When both wall-normal velocity traces `v_s 0` and `v_f 0` are nonzero, vanishing of the
dispersion determinant is equivalent to equality of the wall impedance ratios
$u_s(0)/v_s(0) = u_f(0)/v_f(0)$. -/
theorem dispersionDet_eq_zero_iff_div {u_s v_s u_f v_f : ℝ → ℂ}
    (hv_s : v_s 0 ≠ 0) (hv_f : v_f 0 ≠ 0) :
    dispersionDet u_s v_s u_f v_f = 0 ↔ u_s 0 / v_s 0 = u_f 0 / v_f 0 := by
  rw [dispersionDet_apply, sub_eq_zero, div_eq_div_iff hv_s hv_f]

/-- Vanishing of the dispersion determinant for two decaying LCNS normal-mode solutions yields a
nontrivial linear combination satisfying both `SatisfiesLCNSMode` and `SatisfiesNoSlipBC`. -/
theorem exists_noSlip_lcns_of_dispersionDet_zero {m lam ν : ℝ} {U_s : ℝ → ℝ} {α c : ℂ}
    {ρ_s u_s v_s ρ_f u_f v_f : ℝ → ℂ}
    (hρ_s : DifferentiableOn ℝ ρ_s (Set.Ioi 0))
    (hρ_f : DifferentiableOn ℝ ρ_f (Set.Ioi 0))
    (hu_s : ContDiffOn ℝ 2 u_s (Set.Ioi 0))
    (hu_f : ContDiffOn ℝ 2 u_f (Set.Ioi 0))
    (hv_s : ContDiffOn ℝ 2 v_s (Set.Ioi 0))
    (hv_f : ContDiffOn ℝ 2 v_f (Set.Ioi 0))
    (hmode_s : SatisfiesLCNSMode m lam ν U_s α c ρ_s u_s v_s)
    (hmode_f : SatisfiesLCNSMode m lam ν U_s α c ρ_f u_f v_f)
    (hu_s_lim : Filter.Tendsto u_s Filter.atTop (nhds 0))
    (hv_s_lim : Filter.Tendsto v_s Filter.atTop (nhds 0))
    (hu_f_lim : Filter.Tendsto u_f Filter.atTop (nhds 0))
    (hv_f_lim : Filter.Tendsto v_f Filter.atTop (nhds 0))
    (hdet : dispersionDet u_s v_s u_f v_f = 0) :
    ∃ C_s C_f : ℂ, (C_s, C_f) ≠ (0, 0) ∧
      SatisfiesLCNSMode m lam ν U_s α c
        (C_s • ρ_s + C_f • ρ_f) (C_s • u_s + C_f • u_f) (C_s • v_s + C_f • v_f) ∧
      SatisfiesNoSlipBC (C_s • u_s + C_f • u_f) (C_s • v_s + C_f • v_f) := by
  have hlin_mode : ∀ C_s C_f : ℂ,
      SatisfiesLCNSMode m lam ν U_s α c
        (C_s • ρ_s + C_f • ρ_f) (C_s • u_s + C_f • u_f) (C_s • v_s + C_f • v_f) := by
    intro C_s C_f
    rw [satisfiesLCNSMode_iff]
    intro Y hY
    have hmem : Set.Ioi (0 : ℝ) ∈ nhds Y := isOpen_Ioi.mem_nhds hY
    have hρs' : DifferentiableAt ℝ (C_s • ρ_s) Y := (hρ_s.differentiableAt hmem).const_smul C_s
    have hρf' : DifferentiableAt ℝ (C_f • ρ_f) Y := (hρ_f.differentiableAt hmem).const_smul C_f
    have hus' : ContDiffAt ℝ 2 (C_s • u_s) Y := (hu_s.contDiffAt hmem).const_smul C_s
    have huf' : ContDiffAt ℝ 2 (C_f • u_f) Y := (hu_f.contDiffAt hmem).const_smul C_f
    have hvs' : ContDiffAt ℝ 2 (C_s • v_s) Y := (hv_s.contDiffAt hmem).const_smul C_s
    have hvf' : ContDiffAt ℝ 2 (C_f • v_f) Y := (hv_f.contDiffAt hmem).const_smul C_f
    rw [satisfiesLCNSMode_iff] at hmode_s hmode_f
    rw [lcnsOp_add m lam ν U_s α c hρs' hρf' hus' huf' hvs' hvf',
      lcnsOp_smul, lcnsOp_smul, hmode_s Y hY, hmode_f Y hY]
    simp
  have hlin_lim : ∀ C_s C_f : ℂ,
      Filter.Tendsto (C_s • u_s + C_f • u_f) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (C_s • v_s + C_f • v_f) Filter.atTop (nhds 0) := by
    intro C_s C_f
    constructor
    · have h := (hu_s_lim.const_smul C_s).add (hu_f_lim.const_smul C_f)
      simpa [Pi.add_def, Pi.smul_def, smul_eq_mul] using h
    · have h := (hv_s_lim.const_smul C_s).add (hv_f_lim.const_smul C_f)
      simpa [Pi.add_def, Pi.smul_def, smul_eq_mul] using h
  by_cases hvs : v_s 0 ≠ 0
  · refine ⟨v_f 0, -v_s 0, ?_, hlin_mode _ _, ?_⟩
    · intro hpair
      have h0 : -v_s 0 = 0 := congrArg Prod.snd hpair
      exact hvs (neg_eq_zero.mp h0)
    · rw [satisfiesNoSlipBC_iff]
      refine ⟨?_, ?_, (hlin_lim _ _).1, (hlin_lim _ _).2⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [dispersionDet_apply] at hdet
        linear_combination hdet
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
  · push Not at hvs
    by_cases hus : u_s 0 ≠ 0
    · refine ⟨u_f 0, -u_s 0, ?_, hlin_mode _ _, ?_⟩
      · intro hpair
        have h0 : -u_s 0 = 0 := congrArg Prod.snd hpair
        exact hus (neg_eq_zero.mp h0)
      · rw [satisfiesNoSlipBC_iff]
        refine ⟨?_, ?_, (hlin_lim _ _).1, (hlin_lim _ _).2⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [dispersionDet_apply] at hdet
          linear_combination -hdet
    · push Not at hus
      refine ⟨1, 0, by simp, hlin_mode _ _, ?_⟩
      rw [satisfiesNoSlipBC_iff]
      refine ⟨?_, ?_, (hlin_lim _ _).1, (hlin_lim _ _).2⟩
      · simp [hus]
      · simp [hvs]


end

end HydrodynamicStability
