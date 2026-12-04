module

public import PaperLib.Analysis.ODE.CrumDarboux
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# `(1+1)`-Dimensional Partial Derivatives and Time-Dependent Darboux Transformations

Reusable `(1+1)`-dimensional spatial and temporal derivative operators on functions `ℝ → ℝ → F`,
Schwarz mixed-partial commutation from `ContDiffAt ℝ 2`, regularity propagation, and the
time-dependent Darboux transformation (Matveev–Salle) for the imaginary-time Schrödinger equation
`-∂_t Ψ = -∂_x^2 Ψ + V(x, t) Ψ`.

## Main declarations

- `PDE.spaceDeriv`, `PDE.spaceSecondDeriv`, `PDE.spaceThirdDeriv`, `PDE.timeDeriv` and their
  `_def`, `_apply`, congruence, and smoothness propagation lemmas.
- `PDE.timeDeriv_spaceDeriv_eq_spaceDeriv_timeDeriv` (mixed-partial Schwarz commutation).
- `PDE.IsImaginaryTimeSchrodingerAt`, `PDE.IsImaginaryTimeSchrodingerOn`,
  `PDE.timeDepDarbouxPotential`, `PDE.timeDepDarbouxTransform`.
- `PDE.timeDepDarbouxTransform_isImaginaryTimeSchrodingerAt`,
  `PDE.timeDepDarbouxTransform_isImaginaryTimeSchrodingerOn`.
- `PDE.isImaginaryTimeSchrodingerOn_free_exp`, `PDE.timeDepDarboux_free_exp_witness`,
  `PDE.timeDepDarboux_rational_witness`, and `PDE.not_isImaginaryTimeSchrodingerAt_bad_aux_witness`.

## Source correspondence

- Classical references: G. Darboux (1882), M. M. Crum (1955), and V. B. Matveev & M. A. Salle
  (1991), *Darboux Transformations and Solitons*, Springer, Chapter 1.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace PDE

/-! ### `(1+1)`-Dimensional Partial Derivatives -/

section PartialDerivs

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Spatial derivative `∂_x f(x, t)` of `f : ℝ → ℝ → F`. -/
noncomputable def spaceDeriv (f : ℝ → ℝ → F) (x t : ℝ) : F :=
  deriv (fun ξ ↦ f ξ t) x

/-- Definitional formula for `PDE.spaceDeriv`. -/
theorem spaceDeriv_def (f : ℝ → ℝ → F) :
    spaceDeriv f = fun x t ↦ deriv (fun ξ ↦ f ξ t) x := by rfl

/-- Pointwise evaluation formula for `PDE.spaceDeriv`. -/
@[simp, grind =]
theorem spaceDeriv_apply (f : ℝ → ℝ → F) (x t : ℝ) :
    spaceDeriv f x t = deriv (fun ξ ↦ f ξ t) x := by rfl

/-- Second spatial derivative `∂_x^2 f(x, t)` of `f : ℝ → ℝ → F`. -/
noncomputable def spaceSecondDeriv (f : ℝ → ℝ → F) (x t : ℝ) : F :=
  spaceDeriv (spaceDeriv f) x t

/-- Definitional formula for `PDE.spaceSecondDeriv`. -/
theorem spaceSecondDeriv_def (f : ℝ → ℝ → F) :
    spaceSecondDeriv f = fun x t ↦ spaceDeriv (spaceDeriv f) x t := by rfl

/-- Pointwise evaluation formula for `PDE.spaceSecondDeriv`. -/
@[simp, grind =]
theorem spaceSecondDeriv_apply (f : ℝ → ℝ → F) (x t : ℝ) :
    spaceSecondDeriv f x t = deriv (fun ξ ↦ spaceDeriv f ξ t) x := by rfl

/-- Third spatial derivative `∂_x^3 f(x, t)` of `f : ℝ → ℝ → F`. -/
noncomputable def spaceThirdDeriv (f : ℝ → ℝ → F) (x t : ℝ) : F :=
  spaceDeriv (spaceSecondDeriv f) x t

/-- Definitional formula for `PDE.spaceThirdDeriv`. -/
theorem spaceThirdDeriv_def (f : ℝ → ℝ → F) :
    spaceThirdDeriv f = fun x t ↦ spaceDeriv (spaceSecondDeriv f) x t := by rfl

/-- Pointwise evaluation formula for `PDE.spaceThirdDeriv`. -/
@[simp, grind =]
theorem spaceThirdDeriv_apply (f : ℝ → ℝ → F) (x t : ℝ) :
    spaceThirdDeriv f x t = deriv (fun ξ ↦ spaceSecondDeriv f ξ t) x := by rfl

/-- Temporal derivative `∂_t f(x, t)` of `f : ℝ → ℝ → F`. -/
noncomputable def timeDeriv (f : ℝ → ℝ → F) (x t : ℝ) : F :=
  deriv (fun τ ↦ f x τ) t

/-- Definitional formula for `PDE.timeDeriv`. -/
theorem timeDeriv_def (f : ℝ → ℝ → F) :
    timeDeriv f = fun x t ↦ deriv (fun τ ↦ f x τ) t := by rfl

/-- Pointwise evaluation formula for `PDE.timeDeriv`. -/
@[simp, grind =]
theorem timeDeriv_apply (f : ℝ → ℝ → F) (x t : ℝ) :
    timeDeriv f x t = deriv (fun τ ↦ f x τ) t := by rfl

/-- Extract `HasDerivAt` in `x` from `DifferentiableAt` of the spatial slice. -/
theorem hasDerivAt_spaceDeriv {f : ℝ → ℝ → F} {x t : ℝ}
    (hf : DifferentiableAt ℝ (fun ξ ↦ f ξ t) x) :
    HasDerivAt (fun ξ ↦ f ξ t) (spaceDeriv f x t) x := by
  rw [spaceDeriv_apply]
  exact hf.hasDerivAt

/-- Extract `HasDerivAt` in `t` from `DifferentiableAt` of the time slice. -/
theorem hasDerivAt_timeDeriv {f : ℝ → ℝ → F} {x t : ℝ}
    (hf : DifferentiableAt ℝ (fun τ ↦ f x τ) t) :
    HasDerivAt (fun τ ↦ f x τ) (timeDeriv f x t) t := by
  rw [timeDeriv_apply]
  exact hf.hasDerivAt

/-- Spatial slice `f · t` is `C^n` at `x` when `Function.uncurry f` is `C^n` at `(x, t)`. -/
theorem contDiffAt_spaceSlice {n : ℕ∞ω} {f : ℝ → ℝ → F} {x t : ℝ}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (x, t)) :
    ContDiffAt ℝ n (fun ξ ↦ f ξ t) x :=
  hf.comp x (contDiffAt_id.prodMk contDiffAt_const)

/-- Time slice `f x ·` is `C^n` at `t` when `Function.uncurry f` is `C^n` at `(x, t)`. -/
theorem contDiffAt_timeSlice {n : ℕ∞ω} {f : ℝ → ℝ → F} {x t : ℝ}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (x, t)) :
    ContDiffAt ℝ n (fun τ ↦ f x τ) t :=
  hf.comp t (contDiffAt_const.prodMk contDiffAt_id)

/-- Near `(x, t)`, `spaceDeriv f p.1 p.2 = fderiv ℝ (uncurry f) p (1, 0)` when `uncurry f` is
`C^1` at `(x, t)`. -/
private lemma spaceDeriv_eventuallyEq_fderiv {f : ℝ → ℝ → F} {x t : ℝ}
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (x, t)) :
    (fun p : ℝ × ℝ ↦ spaceDeriv f p.1 p.2) =ᶠ[𝓝 (x, t)]
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0) := by
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by simp)
  refine hev.mono fun p hp ↦ ?_
  dsimp only
  have hcurve : HasDerivAt (fun ξ ↦ (ξ, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  rw [spaceDeriv_apply]
  change deriv (Function.uncurry f ∘ fun ξ ↦ (ξ, p.2)) p.1 = _
  exact (hp.hasFDerivAt.comp_hasDerivAt p.1 hcurve).deriv

/-- Near `(x, t)`, `timeDeriv f p.1 p.2 = fderiv ℝ (uncurry f) p (0, 1)` when `uncurry f` is
`C^1` at `(x, t)`. -/
private lemma timeDeriv_eventuallyEq_fderiv {f : ℝ → ℝ → F} {x t : ℝ}
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (x, t)) :
    (fun p : ℝ × ℝ ↦ timeDeriv f p.1 p.2) =ᶠ[𝓝 (x, t)]
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1) := by
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by simp)
  refine hev.mono fun p hp ↦ ?_
  dsimp only
  have hcurve : HasDerivAt (fun τ ↦ (p.1, τ)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  rw [timeDeriv_apply]
  change deriv (Function.uncurry f ∘ fun τ ↦ (p.1, τ)) p.2 = _
  exact (hp.hasFDerivAt.comp_hasDerivAt p.2 hcurve).deriv

/-- Smoothness propagation for `PDE.spaceDeriv` in `(x, t)`. -/
theorem contDiffAt_spaceDeriv {n m : ℕ∞ω} {f : ℝ → ℝ → F} {x t : ℝ}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (x, t)) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (Function.uncurry (spaceDeriv f)) (x, t) := by
  have h1 : ContDiffAt ℝ 1 (Function.uncurry f) (x, t) :=
    hf.of_le (le_trans le_add_self hmn)
  have hclm : ContDiffAt ℝ m
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0)) (x, t) :=
    (ContinuousLinearMap.apply ℝ F ((1, 0) : ℝ × ℝ)).contDiff.contDiffAt.comp (x, t)
      (hf.fderiv_right hmn)
  exact hclm.congr_of_eventuallyEq (spaceDeriv_eventuallyEq_fderiv h1)

/-- Smoothness propagation for `PDE.timeDeriv` in `(x, t)`. -/
theorem contDiffAt_timeDeriv {n m : ℕ∞ω} {f : ℝ → ℝ → F} {x t : ℝ}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (x, t)) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (Function.uncurry (timeDeriv f)) (x, t) := by
  have h1 : ContDiffAt ℝ 1 (Function.uncurry f) (x, t) :=
    hf.of_le (le_trans le_add_self hmn)
  have hclm : ContDiffAt ℝ m
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1)) (x, t) :=
    (ContinuousLinearMap.apply ℝ F ((0, 1) : ℝ × ℝ)).contDiff.contDiffAt.comp (x, t)
      (hf.fderiv_right hmn)
  exact hclm.congr_of_eventuallyEq (timeDeriv_eventuallyEq_fderiv h1)

/-- Smoothness propagation for `PDE.spaceSecondDeriv` in `(x, t)`. -/
theorem contDiffAt_spaceSecondDeriv {n m : ℕ∞ω} {f : ℝ → ℝ → F} {x t : ℝ}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (x, t)) (hmn : m + 2 ≤ n) :
    ContDiffAt ℝ m (Function.uncurry (spaceSecondDeriv f)) (x, t) := by
  have h1 : ContDiffAt ℝ (m + 1) (Function.uncurry (spaceDeriv f)) (x, t) :=
    contDiffAt_spaceDeriv hf (by simpa [add_assoc, one_add_one_eq_two] using hmn)
  exact contDiffAt_spaceDeriv h1 le_rfl

/-- **Mixed-partial Schwarz commutation**: for `C^2` functions `ℝ → ℝ → F`,
`∂_t (∂_x f) = ∂_x (∂_t f)` at `(x, t)`. -/
theorem timeDeriv_spaceDeriv_eq_spaceDeriv_timeDeriv {f : ℝ → ℝ → F} {x t : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, t)) :
    timeDeriv (spaceDeriv f) x t = spaceDeriv (timeDeriv f) x t := by
  let u : ℝ × ℝ → F := Function.uncurry f
  have h1 : ContDiffAt ℝ 1 u (x, t) := hf.of_le (by norm_num)
  have hsymm : fderiv ℝ (fderiv ℝ u) (x, t) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ u) (x, t) (1, 0) (0, 1) :=
    (hf.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ u) (x, t) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have ht_tend : Tendsto (fun τ : ℝ ↦ (x, τ)) (𝓝 t) (𝓝 (x, t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hx_tend : Tendsto (fun ξ : ℝ ↦ (ξ, t)) (𝓝 x) (𝓝 (x, t)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have hd_xt : HasDerivAt (fun τ ↦ fderiv ℝ u (x, τ) (1, 0))
      (fderiv ℝ (fderiv ℝ u) (x, t) (0, 1) (1, 0)) t := by
    have hclm := (ContinuousLinearMap.apply ℝ F ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp (x, t)
      hdf_diff.hasFDerivAt
    have hcurve : HasDerivAt (fun τ ↦ (x, τ)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact hclm.comp_hasDerivAt t hcurve
  have hd_tx : HasDerivAt (fun ξ ↦ fderiv ℝ u (ξ, t) (0, 1))
      (fderiv ℝ (fderiv ℝ u) (x, t) (1, 0) (0, 1)) x := by
    have hclm := (ContinuousLinearMap.apply ℝ F ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp (x, t)
      hdf_diff.hasFDerivAt
    have hcurve : HasDerivAt (fun ξ ↦ (ξ, t)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    exact hclm.comp_hasDerivAt x hcurve
  have hev_xt : (fun τ ↦ spaceDeriv f x τ) =ᶠ[𝓝 t] fun τ ↦ fderiv ℝ u (x, τ) (1, 0) :=
    ht_tend.eventually (spaceDeriv_eventuallyEq_fderiv h1)
  have hev_tx : (fun ξ ↦ timeDeriv f ξ t) =ᶠ[𝓝 x] fun ξ ↦ fderiv ℝ u (ξ, t) (0, 1) :=
    hx_tend.eventually (timeDeriv_eventuallyEq_fderiv h1)
  rw [timeDeriv_apply, hev_xt.deriv_eq, hd_xt.deriv,
    spaceDeriv_apply, hev_tx.deriv_eq, hd_tx.deriv, hsymm]

/-- Spatial slice congruence for `PDE.spaceDeriv`. -/
theorem spaceDeriv_congr_space {f g : ℝ → ℝ → F} {x t : ℝ}
    (h : (fun ξ ↦ f ξ t) =ᶠ[𝓝 x] fun ξ ↦ g ξ t) :
    spaceDeriv f x t = spaceDeriv g x t := by
  rw [spaceDeriv_apply, spaceDeriv_apply]
  exact h.deriv_eq

/-- Time slice congruence for `PDE.timeDeriv`. -/
theorem timeDeriv_congr_time {f g : ℝ → ℝ → F} {x t : ℝ}
    (h : (fun τ ↦ f x τ) =ᶠ[𝓝 t] fun τ ↦ g x τ) :
    timeDeriv f x t = timeDeriv g x t := by
  rw [timeDeriv_apply, timeDeriv_apply]
  exact h.deriv_eq

/-- Neighborhood congruence for `PDE.spaceSecondDeriv`. -/
theorem spaceSecondDeriv_congr_space {f g : ℝ → ℝ → F} {x t : ℝ}
    (h : (fun ξ ↦ f ξ t) =ᶠ[𝓝 x] fun ξ ↦ g ξ t) :
    spaceSecondDeriv f x t = spaceSecondDeriv g x t := by
  rw [spaceSecondDeriv_apply, spaceSecondDeriv_apply]
  exact (h.deriv).deriv_eq

end PartialDerivs

/-! ### Imaginary-Time Schrödinger Equation and Time-Dependent Darboux Transformation -/

section TimeDependentDarboux

/-- Pointwise `(1+1)`-dimensional imaginary-time Schrödinger equation:
`-∂_t ψ(x, t) = -∂_x^2 ψ(x, t) + V(x, t) ψ(x, t)`. -/
def IsImaginaryTimeSchrodingerAt (V ψ : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  -timeDeriv ψ x t = -spaceSecondDeriv ψ x t + V x t * ψ x t

/-- Definitional formula for `PDE.IsImaginaryTimeSchrodingerAt`. -/
theorem isImaginaryTimeSchrodingerAt_def (V ψ : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsImaginaryTimeSchrodingerAt V ψ x t =
      (-timeDeriv ψ x t = -spaceSecondDeriv ψ x t + V x t * ψ x t) := by rfl

/-- Simplification lemma for `PDE.IsImaginaryTimeSchrodingerAt`. -/
@[simp, grind =]
theorem isImaginaryTimeSchrodingerAt_iff {V ψ : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsImaginaryTimeSchrodingerAt V ψ x t ↔
      -timeDeriv ψ x t = -spaceSecondDeriv ψ x t + V x t * ψ x t := by
  exact Iff.rfl

/-- Domain-wide imaginary-time Schrödinger equation on `U ×ˢ T`. -/
def IsImaginaryTimeSchrodingerOn (V ψ : ℝ → ℝ → ℝ) (U T : Set ℝ) : Prop :=
  ∀ x ∈ U, ∀ t ∈ T, IsImaginaryTimeSchrodingerAt V ψ x t

/-- Definitional formula for `PDE.IsImaginaryTimeSchrodingerOn`. -/
theorem isImaginaryTimeSchrodingerOn_def (V ψ : ℝ → ℝ → ℝ) (U T : Set ℝ) :
    IsImaginaryTimeSchrodingerOn V ψ U T =
      (∀ x ∈ U, ∀ t ∈ T, IsImaginaryTimeSchrodingerAt V ψ x t) := by rfl

/-- Simplification lemma for `PDE.IsImaginaryTimeSchrodingerOn`. -/
@[simp, grind =]
theorem isImaginaryTimeSchrodingerOn_iff {V ψ : ℝ → ℝ → ℝ} {U T : Set ℝ} :
    IsImaginaryTimeSchrodingerOn V ψ U T ↔
      ∀ x ∈ U, ∀ t ∈ T, IsImaginaryTimeSchrodingerAt V ψ x t := by
  exact Iff.rfl

/-- Monotonicity of `PDE.IsImaginaryTimeSchrodingerOn` under subset inclusion. -/
theorem IsImaginaryTimeSchrodingerOn.mono {V ψ : ℝ → ℝ → ℝ} {U₁ U₂ T₁ T₂ : Set ℝ}
    (h : IsImaginaryTimeSchrodingerOn V ψ U₂ T₂) (hU : U₁ ⊆ U₂) (hT : T₁ ⊆ T₂) :
    IsImaginaryTimeSchrodingerOn V ψ U₁ T₁ :=
  fun x hx t ht ↦ h x (hU hx) t (hT ht)

/-- Time-dependent Darboux transformed potential:
`V₁(x, t) = V₀(x, t) - 2 ∂_x^2 (log |ψ₀|)(x, t)`, defined via `ODE.darbouxPotential`. -/
noncomputable def timeDepDarbouxPotential (V₀ ψ₀ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ODE.darbouxPotential (fun ξ ↦ V₀ ξ t) (fun ξ ↦ ψ₀ ξ t) x

/-- Definitional formula for `PDE.timeDepDarbouxPotential`. -/
theorem timeDepDarbouxPotential_def (V₀ ψ₀ : ℝ → ℝ → ℝ) :
    timeDepDarbouxPotential V₀ ψ₀ =
      fun x t ↦ ODE.darbouxPotential (fun ξ ↦ V₀ ξ t) (fun ξ ↦ ψ₀ ξ t) x := by rfl

/-- Pointwise evaluation formula for `PDE.timeDepDarbouxPotential`. -/
@[simp, grind =]
theorem timeDepDarbouxPotential_apply (V₀ ψ₀ : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDepDarbouxPotential V₀ ψ₀ x t =
      V₀ x t - 2 * spaceSecondDeriv (fun ξ τ ↦ Real.log |ψ₀ ξ τ|) x t := by
  rw [timeDepDarbouxPotential, ODE.darbouxPotential_def, spaceSecondDeriv_apply]
  simp only [spaceDeriv_apply]

/-- Time-dependent Darboux transform of `Ψ₀` with auxiliary function `ψ₀`:
`(∂_x - (∂_x ψ₀ / ψ₀)) Ψ₀`, defined via `ODE.darbouxTransform`. -/
noncomputable def timeDepDarbouxTransform (ψ₀ Ψ₀ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ODE.darbouxTransform (fun ξ ↦ ψ₀ ξ t) (fun ξ ↦ Ψ₀ ξ t) x

/-- Definitional formula for `PDE.timeDepDarbouxTransform`. -/
theorem timeDepDarbouxTransform_def (ψ₀ Ψ₀ : ℝ → ℝ → ℝ) :
    timeDepDarbouxTransform ψ₀ Ψ₀ =
      fun x t ↦ ODE.darbouxTransform (fun ξ ↦ ψ₀ ξ t) (fun ξ ↦ Ψ₀ ξ t) x := by rfl

/-- Pointwise evaluation formula for `PDE.timeDepDarbouxTransform`. -/
@[simp, grind =]
theorem timeDepDarbouxTransform_apply (ψ₀ Ψ₀ : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDepDarbouxTransform ψ₀ Ψ₀ x t =
      ODE.darbouxTransform (fun ξ ↦ ψ₀ ξ t) (fun ξ ↦ Ψ₀ ξ t) x := by rfl

/-- Logarithmic-derivative formula for `PDE.timeDepDarbouxTransform` when `ψ₀ x t ≠ 0`. -/
theorem timeDepDarbouxTransform_eq_sub {ψ₀ Ψ₀ : ℝ → ℝ → ℝ} {x t : ℝ} (h0 : ψ₀ x t ≠ 0) :
    timeDepDarbouxTransform ψ₀ Ψ₀ x t =
      spaceDeriv Ψ₀ x t - (spaceDeriv ψ₀ x t / ψ₀ x t) * Ψ₀ x t := by
  simpa [timeDepDarbouxTransform_apply, spaceDeriv_apply] using
    ODE.darbouxTransform_eq_sub (φ₀ := fun ξ ↦ ψ₀ ξ t) (φ := fun ξ ↦ Ψ₀ ξ t) h0

/-- Logarithmic-derivative formula using `Real.log (ψ₀ · t)` when `0 < ψ₀ x t` locally. -/
theorem timeDepDarbouxTransform_eq_sub_log {ψ₀ Ψ₀ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hψ₀ : DifferentiableAt ℝ (fun ξ ↦ ψ₀ ξ t) x) (hpos : 0 < ψ₀ x t) :
    timeDepDarbouxTransform ψ₀ Ψ₀ x t =
      spaceDeriv Ψ₀ x t - spaceDeriv (fun ξ τ ↦ Real.log (ψ₀ ξ τ)) x t * Ψ₀ x t := by
  rw [timeDepDarbouxTransform_eq_sub hpos.ne']
  simp only [spaceDeriv_apply]
  rw [(hψ₀.hasDerivAt.log hpos.ne').deriv]

private lemma hasDerivAt_spaceDeriv_of_contDiff {f : ℝ → ℝ → ℝ} {x t : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, t)) :
    HasDerivAt (fun ξ ↦ spaceDeriv f ξ t) (spaceSecondDeriv f x t) x :=
  (contDiffAt_spaceSlice (contDiffAt_spaceDeriv hf le_rfl)).differentiableAt one_ne_zero
    |>.hasDerivAt

private lemma hasDerivAt_spaceSecondDeriv_of_contDiff {f : ℝ → ℝ → ℝ} {x t : ℝ}
    (hf : ContDiffAt ℝ 3 (Function.uncurry f) (x, t)) :
    HasDerivAt (fun ξ ↦ spaceSecondDeriv f ξ t) (spaceThirdDeriv f x t) x := by
  have h2 : ContDiffAt ℝ 1 (Function.uncurry (spaceSecondDeriv f)) (x, t) :=
    contDiffAt_spaceSecondDeriv hf (by norm_num)
  exact (contDiffAt_spaceSlice h2).differentiableAt one_ne_zero |>.hasDerivAt

private lemma hasDerivAt_timeDeriv_of_contDiff {f : ℝ → ℝ → ℝ} {x t : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, t)) :
    HasDerivAt (fun ξ ↦ timeDeriv f ξ t) (spaceDeriv (timeDeriv f) x t) x :=
  (contDiffAt_spaceSlice (contDiffAt_timeDeriv hf le_rfl)).differentiableAt one_ne_zero
    |>.hasDerivAt

/-- **Matveev–Salle time-dependent Darboux transformation theorem**: if `ψ₀` and `Ψ₀` are `C^3`
near `(x, t)` with `ψ₀ x t ≠ 0`, and both solve `-∂_t f = -∂_x^2 f + V₀ f` on a neighborhood of
`(x, t)`, then `timeDepDarbouxTransform ψ₀ Ψ₀` solves the Darboux-transformed Schrödinger
equation with potential `timeDepDarbouxPotential V₀ ψ₀` at `(x, t)`. -/
theorem timeDepDarbouxTransform_isImaginaryTimeSchrodingerAt
    {V₀ ψ₀ Ψ₀ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hψ₀ : ContDiffAt ℝ 3 (Function.uncurry ψ₀) (x, t))
    (hΨ₀ : ContDiffAt ℝ 3 (Function.uncurry Ψ₀) (x, t))
    (hne : ψ₀ x t ≠ 0)
    (hsol_ψ₀ : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), IsImaginaryTimeSchrodingerAt V₀ ψ₀ p.1 p.2)
    (hsol_Ψ₀ : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), IsImaginaryTimeSchrodingerAt V₀ Ψ₀ p.1 p.2) :
    IsImaginaryTimeSchrodingerAt
      (timeDepDarbouxPotential V₀ ψ₀) (timeDepDarbouxTransform ψ₀ Ψ₀) x t := by
  let u : ℝ → ℝ → ℝ := fun ξ τ ↦ spaceDeriv ψ₀ ξ τ / ψ₀ ξ τ
  let Ψ₁ : ℝ → ℝ → ℝ := timeDepDarbouxTransform ψ₀ Ψ₀
  have hψ₀_ne_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), ψ₀ p.1 p.2 ≠ 0 :=
    (hψ₀.continuousAt).eventually_ne hne
  have hψ₀_cd_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), ContDiffAt ℝ 3 (Function.uncurry ψ₀) p :=
    hψ₀.eventually (by simp)
  have hΨ₀_cd_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), ContDiffAt ℝ 3 (Function.uncurry Ψ₀) p :=
    hΨ₀.eventually (by simp)
  have hψ₀_2 : ContDiffAt ℝ 2 (Function.uncurry ψ₀) (x, t) := hψ₀.of_le (by norm_num)
  have hΨ₀_2 : ContDiffAt ℝ 2 (Function.uncurry Ψ₀) (x, t) := hΨ₀.of_le (by norm_num)
  have hV_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      V₀ p.1 p.2 = (spaceSecondDeriv ψ₀ p.1 p.2 - timeDeriv ψ₀ p.1 p.2) / ψ₀ p.1 p.2 := by
    filter_upwards [hsol_ψ₀, hψ₀_ne_ev] with p hp hpn
    rw [isImaginaryTimeSchrodingerAt_iff] at hp
    field_simp [hpn]
    linarith
  have hV_pt : V₀ x t = (spaceSecondDeriv ψ₀ x t - timeDeriv ψ₀ x t) / ψ₀ x t :=
    hV_ev.self_of_nhds
  have hu_cd : ContDiffAt ℝ 2 (Function.uncurry u) (x, t) := by
    have hsd : ContDiffAt ℝ 2 (Function.uncurry (spaceDeriv ψ₀)) (x, t) :=
      contDiffAt_spaceDeriv hψ₀ (by norm_num)
    exact hsd.div hψ₀_2 hne
  have hΨ₁_ev : (fun p : ℝ × ℝ ↦ Ψ₁ p.1 p.2) =ᶠ[𝓝 (x, t)]
      fun p : ℝ × ℝ ↦ spaceDeriv Ψ₀ p.1 p.2 - u p.1 p.2 * Ψ₀ p.1 p.2 :=
    hψ₀_ne_ev.mono fun p hpn ↦ timeDepDarbouxTransform_eq_sub hpn
  have ht_tend : Tendsto (fun τ : ℝ ↦ (x, τ)) (𝓝 t) (𝓝 (x, t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hx_tend : Tendsto (fun ξ : ℝ ↦ (ξ, t)) (𝓝 x) (𝓝 (x, t)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have hΨ₀_x_t : HasDerivAt (fun τ ↦ spaceDeriv Ψ₀ x τ)
      (timeDeriv (spaceDeriv Ψ₀) x t) t :=
    (contDiffAt_timeSlice (contDiffAt_spaceDeriv hΨ₀_2 le_rfl)).differentiableAt one_ne_zero
      |>.hasDerivAt
  have hu_t : HasDerivAt (fun τ ↦ u x τ) (timeDeriv u x t) t :=
    (contDiffAt_timeSlice hu_cd).differentiableAt (by norm_num) |>.hasDerivAt
  have hΨ₀_t : HasDerivAt (fun τ ↦ Ψ₀ x τ) (timeDeriv Ψ₀ x t) t :=
    (contDiffAt_timeSlice hΨ₀_2).differentiableAt (by norm_num) |>.hasDerivAt
  have hΨ₁_time : timeDeriv Ψ₁ x t =
      timeDeriv (spaceDeriv Ψ₀) x t - (timeDeriv u x t * Ψ₀ x t + u x t * timeDeriv Ψ₀ x t) := by
    have ht_ev : (fun τ ↦ Ψ₁ x τ) =ᶠ[𝓝 t] fun τ ↦ spaceDeriv Ψ₀ x τ - u x τ * Ψ₀ x τ :=
      ht_tend.eventually hΨ₁_ev
    rw [timeDeriv_apply, ht_ev.deriv_eq]
    exact (hΨ₀_x_t.sub (hu_t.mul hΨ₀_t)).deriv
  have hV_deriv : HasDerivAt (fun ξ ↦ V₀ ξ t)
      (((spaceThirdDeriv ψ₀ x t - spaceDeriv (timeDeriv ψ₀) x t) * ψ₀ x t -
        (spaceSecondDeriv ψ₀ x t - timeDeriv ψ₀ x t) * spaceDeriv ψ₀ x t) / (ψ₀ x t) ^ 2) x := by
    have hnum := (hasDerivAt_spaceSecondDeriv_of_contDiff hψ₀).sub
      (hasDerivAt_timeDeriv_of_contDiff hψ₀_2)
    have hden : HasDerivAt (fun ξ ↦ ψ₀ ξ t) (spaceDeriv ψ₀ x t) x :=
      (contDiffAt_spaceSlice hψ₀_2).differentiableAt (by norm_num) |>.hasDerivAt
    exact (hnum.div hden hne).congr_of_eventuallyEq (hx_tend.eventually hV_ev)
  have hΨ₀_time_x : spaceDeriv (timeDeriv Ψ₀) x t =
      spaceThirdDeriv Ψ₀ x t -
        ((((spaceThirdDeriv ψ₀ x t - spaceDeriv (timeDeriv ψ₀) x t) * ψ₀ x t -
            (spaceSecondDeriv ψ₀ x t - timeDeriv ψ₀ x t) * spaceDeriv ψ₀ x t) / (ψ₀ x t) ^ 2) *
          Ψ₀ x t + V₀ x t * spaceDeriv Ψ₀ x t) := by
    have hev : (fun ξ ↦ timeDeriv Ψ₀ ξ t) =ᶠ[𝓝 x]
        fun ξ ↦ spaceSecondDeriv Ψ₀ ξ t - V₀ ξ t * Ψ₀ ξ t := by
      refine (hx_tend.eventually hsol_Ψ₀).mono fun ξ h1 ↦ ?_
      rw [isImaginaryTimeSchrodingerAt_iff] at h1
      linarith
    have hdΨ₀ : HasDerivAt (fun ξ ↦ Ψ₀ ξ t) (spaceDeriv Ψ₀ x t) x :=
      (contDiffAt_spaceSlice hΨ₀_2).differentiableAt (by norm_num) |>.hasDerivAt
    rw [spaceDeriv_apply, hev.deriv_eq]
    exact ((hasDerivAt_spaceSecondDeriv_of_contDiff hΨ₀).sub (hV_deriv.mul hdΨ₀)).deriv
  have hu_x : HasDerivAt (fun ξ ↦ u ξ t) (spaceDeriv u x t) x :=
    (contDiffAt_spaceSlice hu_cd).differentiableAt (by norm_num) |>.hasDerivAt
  have hu_x_eq : spaceDeriv u x t =
      (spaceSecondDeriv ψ₀ x t * ψ₀ x t - (spaceDeriv ψ₀ x t) ^ 2) / (ψ₀ x t) ^ 2 := by
    have hnum := hasDerivAt_spaceDeriv_of_contDiff hψ₀_2
    have hden : HasDerivAt (fun ξ ↦ ψ₀ ξ t) (spaceDeriv ψ₀ x t) x :=
      (contDiffAt_spaceSlice hψ₀_2).differentiableAt (by norm_num) |>.hasDerivAt
    simpa [u, spaceDeriv_apply, sq] using (hnum.fun_div hden hne).deriv
  have hu_second_eq : spaceSecondDeriv u x t =
      ((spaceThirdDeriv ψ₀ x t * ψ₀ x t + spaceSecondDeriv ψ₀ x t * spaceDeriv ψ₀ x t -
          2 * spaceDeriv ψ₀ x t * spaceSecondDeriv ψ₀ x t) * (ψ₀ x t) ^ 2 -
        (spaceSecondDeriv ψ₀ x t * ψ₀ x t - (spaceDeriv ψ₀ x t) ^ 2) *
          (2 * ψ₀ x t * spaceDeriv ψ₀ x t)) / (ψ₀ x t) ^ 4 := by
    have hev : (fun ξ ↦ spaceDeriv u ξ t) =ᶠ[𝓝 x]
        fun ξ ↦ (spaceSecondDeriv ψ₀ ξ t * ψ₀ ξ t - (spaceDeriv ψ₀ ξ t) ^ 2) /
          (ψ₀ ξ t) ^ 2 := by
      refine (hx_tend.eventually (hψ₀_cd_ev.and hψ₀_ne_ev)).mono fun ξ ⟨hc, hneξ⟩ ↦ ?_
      have hc2 : ContDiffAt ℝ 2 (Function.uncurry ψ₀) (ξ, t) := hc.of_le (by norm_num)
      have hn := hasDerivAt_spaceDeriv_of_contDiff hc2
      have hd : HasDerivAt (fun z ↦ ψ₀ z t) (spaceDeriv ψ₀ ξ t) ξ :=
        (contDiffAt_spaceSlice hc2).differentiableAt (by norm_num) |>.hasDerivAt
      simpa [u, spaceDeriv_apply, sq] using (hn.fun_div hd hneξ).deriv
    have hdψ : HasDerivAt (fun ξ ↦ ψ₀ ξ t) (spaceDeriv ψ₀ x t) x :=
      (contDiffAt_spaceSlice hψ₀_2).differentiableAt (by norm_num) |>.hasDerivAt
    have hdψ' := hasDerivAt_spaceDeriv_of_contDiff hψ₀_2
    have hdψ'' := hasDerivAt_spaceSecondDeriv_of_contDiff hψ₀
    have hsq : HasDerivAt (fun ξ ↦ (spaceDeriv ψ₀ ξ t) ^ 2)
        (2 * spaceDeriv ψ₀ x t * spaceSecondDeriv ψ₀ x t) x := by
      have hp := hdψ'.pow 2
      rw [show (2 : ℕ) * spaceDeriv ψ₀ x t ^ (2 - 1) * spaceSecondDeriv ψ₀ x t =
        2 * spaceDeriv ψ₀ x t * spaceSecondDeriv ψ₀ x t by ring] at hp
      exact hp
    have hnum : HasDerivAt (fun ξ ↦ spaceSecondDeriv ψ₀ ξ t * ψ₀ ξ t - (spaceDeriv ψ₀ ξ t) ^ 2)
        ((spaceThirdDeriv ψ₀ x t * ψ₀ x t + spaceSecondDeriv ψ₀ x t * spaceDeriv ψ₀ x t) -
          2 * spaceDeriv ψ₀ x t * spaceSecondDeriv ψ₀ x t) x :=
      (hdψ''.mul hdψ).sub hsq
    have hden : HasDerivAt (fun ξ ↦ (ψ₀ ξ t) ^ 2) (2 * ψ₀ x t * spaceDeriv ψ₀ x t) x := by
      have hp := hdψ.pow 2
      rw [show (2 : ℕ) * ψ₀ x t ^ (2 - 1) * spaceDeriv ψ₀ x t =
        2 * ψ₀ x t * spaceDeriv ψ₀ x t by ring] at hp
      exact hp
    have hq : HasDerivAt
        (fun ξ ↦ (spaceSecondDeriv ψ₀ ξ t * ψ₀ ξ t - (spaceDeriv ψ₀ ξ t) ^ 2) / (ψ₀ ξ t) ^ 2)
        (((spaceThirdDeriv ψ₀ x t * ψ₀ x t + spaceSecondDeriv ψ₀ x t * spaceDeriv ψ₀ x t -
            2 * spaceDeriv ψ₀ x t * spaceSecondDeriv ψ₀ x t) * (ψ₀ x t) ^ 2 -
          (spaceSecondDeriv ψ₀ x t * ψ₀ x t - (spaceDeriv ψ₀ x t) ^ 2) *
            (2 * ψ₀ x t * spaceDeriv ψ₀ x t)) / ((ψ₀ x t) ^ 2) ^ 2) x :=
      hnum.div hden (pow_ne_zero 2 hne)
    rw [spaceSecondDeriv_apply, hev.deriv_eq, hq.deriv]
    ring
  have hu_time_eq : timeDeriv u x t =
      (spaceDeriv (timeDeriv ψ₀) x t * ψ₀ x t - spaceDeriv ψ₀ x t * timeDeriv ψ₀ x t) /
        (ψ₀ x t) ^ 2 := by
    have hst : timeDeriv (spaceDeriv ψ₀) x t = spaceDeriv (timeDeriv ψ₀) x t :=
      timeDeriv_spaceDeriv_eq_spaceDeriv_timeDeriv hψ₀_2
    have hnum_t : HasDerivAt (fun τ ↦ spaceDeriv ψ₀ x τ) (timeDeriv (spaceDeriv ψ₀) x t) t :=
      (contDiffAt_timeSlice (contDiffAt_spaceDeriv hψ₀_2 le_rfl)).differentiableAt one_ne_zero
        |>.hasDerivAt
    have hden_t : HasDerivAt (fun τ ↦ ψ₀ x τ) (timeDeriv ψ₀ x t) t :=
      (contDiffAt_timeSlice hψ₀_2).differentiableAt (by norm_num) |>.hasDerivAt
    have hq : HasDerivAt (fun τ ↦ spaceDeriv ψ₀ x τ / ψ₀ x τ)
        ((timeDeriv (spaceDeriv ψ₀) x t * ψ₀ x t - spaceDeriv ψ₀ x t * timeDeriv ψ₀ x t) /
          (ψ₀ x t) ^ 2) t :=
      hnum_t.div hden_t hne
    rw [timeDeriv_apply]
    change deriv (fun τ ↦ spaceDeriv ψ₀ x τ / ψ₀ x τ) t = _
    rw [hq.deriv, hst]
  have hΨ₁_x_ev : (fun ξ ↦ spaceDeriv Ψ₁ ξ t) =ᶠ[𝓝 x]
      fun ξ ↦ spaceSecondDeriv Ψ₀ ξ t -
        (spaceDeriv u ξ t * Ψ₀ ξ t + u ξ t * spaceDeriv Ψ₀ ξ t) := by
    refine (hx_tend.eventually (hψ₀_cd_ev.and (hΨ₀_cd_ev.and hψ₀_ne_ev))).mono
      fun ξ ⟨hcψ, hcΨ, hneξ⟩ ↦ ?_
    dsimp only
    have hcψ2 : ContDiffAt ℝ 2 (Function.uncurry ψ₀) (ξ, t) := hcψ.of_le (by norm_num)
    have hcΨ2 : ContDiffAt ℝ 2 (Function.uncurry Ψ₀) (ξ, t) := hcΨ.of_le (by norm_num)
    have hucd : ContDiffAt ℝ 2 (Function.uncurry u) (ξ, t) :=
      (contDiffAt_spaceDeriv hcψ (by norm_num)).div hcψ2 hneξ
    have h1 := hasDerivAt_spaceDeriv_of_contDiff hcΨ2
    have h2 : HasDerivAt (fun z ↦ u z t) (spaceDeriv u ξ t) ξ :=
      (contDiffAt_spaceSlice hucd).differentiableAt (by norm_num) |>.hasDerivAt
    have h3 : HasDerivAt (fun z ↦ Ψ₀ z t) (spaceDeriv Ψ₀ ξ t) ξ :=
      (contDiffAt_spaceSlice hcΨ2).differentiableAt (by norm_num) |>.hasDerivAt
    have hevξ : (fun z ↦ Ψ₁ z t) =ᶠ[𝓝 ξ]
        fun z ↦ spaceDeriv Ψ₀ z t - u z t * Ψ₀ z t := by
      refine (continuousAt_id.prodMk continuousAt_const |>.tendsto.eventually
        (hcψ2.continuousAt.eventually_ne hneξ)).mono fun z hz ↦ ?_
      exact timeDepDarbouxTransform_eq_sub hz
    rw [spaceDeriv_apply, hevξ.deriv_eq]
    exact (h1.sub (h2.mul h3)).deriv
  have hΨ₁_xx : spaceSecondDeriv Ψ₁ x t =
      spaceThirdDeriv Ψ₀ x t -
        (spaceSecondDeriv u x t * Ψ₀ x t + 2 * spaceDeriv u x t * spaceDeriv Ψ₀ x t +
          u x t * spaceSecondDeriv Ψ₀ x t) := by
    have h1 := hasDerivAt_spaceSecondDeriv_of_contDiff hΨ₀
    have h2 : HasDerivAt (fun ξ ↦ spaceDeriv u ξ t) (spaceSecondDeriv u x t) x :=
      hasDerivAt_spaceDeriv_of_contDiff hu_cd
    have h3 : HasDerivAt (fun ξ ↦ Ψ₀ ξ t) (spaceDeriv Ψ₀ x t) x :=
      (contDiffAt_spaceSlice hΨ₀_2).differentiableAt (by norm_num) |>.hasDerivAt
    have h4 := hu_x
    have h5 := hasDerivAt_spaceDeriv_of_contDiff hΨ₀_2
    have hd : HasDerivAt
        (fun ξ ↦ spaceSecondDeriv Ψ₀ ξ t -
          (spaceDeriv u ξ t * Ψ₀ ξ t + u ξ t * spaceDeriv Ψ₀ ξ t))
        (spaceThirdDeriv Ψ₀ x t -
          (spaceSecondDeriv u x t * Ψ₀ x t + spaceDeriv u x t * spaceDeriv Ψ₀ x t +
            (spaceDeriv u x t * spaceDeriv Ψ₀ x t + u x t * spaceSecondDeriv Ψ₀ x t))) x :=
      h1.sub ((h2.mul h3).add (h4.mul h5))
    rw [spaceSecondDeriv_apply, hΨ₁_x_ev.deriv_eq, hd.deriv]
    ring
  have hlog : spaceSecondDeriv (fun ξ τ ↦ Real.log |ψ₀ ξ τ|) x t =
      (spaceSecondDeriv ψ₀ x t * ψ₀ x t - (spaceDeriv ψ₀ x t) ^ 2) / (ψ₀ x t) ^ 2 := by
    simpa [spaceSecondDeriv_apply, spaceDeriv_apply] using
      ODE.deriv_deriv_log_abs (contDiffAt_spaceSlice hψ₀_2) hne
  have hΨ₀_time_pt : timeDeriv Ψ₀ x t = spaceSecondDeriv Ψ₀ x t - V₀ x t * Ψ₀ x t := by
    have := hsol_Ψ₀.self_of_nhds
    rw [isImaginaryTimeSchrodingerAt_iff] at this
    linarith
  have hst_Ψ₀ : timeDeriv (spaceDeriv Ψ₀) x t = spaceDeriv (timeDeriv Ψ₀) x t :=
    timeDeriv_spaceDeriv_eq_spaceDeriv_timeDeriv hΨ₀_2
  rw [isImaginaryTimeSchrodingerAt_iff, timeDepDarbouxPotential_apply, hlog,
    timeDepDarbouxTransform_eq_sub hne, hΨ₁_time, hΨ₁_xx, hst_Ψ₀, hΨ₀_time_x, hu_time_eq,
    hu_x_eq, hu_second_eq, hΨ₀_time_pt, hV_pt]
  simp only [u]
  field_simp [hne]
  ring

/-- Open-domain corollary of `PDE.timeDepDarbouxTransform_isImaginaryTimeSchrodingerAt`:
if `U` and `T` are open, `ψ₀` and `Ψ₀` are `C^3` on `U ×ˢ T`, `ψ₀` never vanishes on `U ×ˢ T`,
and both solve `-∂_t f = -∂_x^2 f + V₀ f` on `U ×ˢ T`, then `timeDepDarbouxTransform ψ₀ Ψ₀`
solves the Darboux-transformed Schrödinger equation on `U ×ˢ T`. -/
theorem timeDepDarbouxTransform_isImaginaryTimeSchrodingerOn
    {V₀ ψ₀ Ψ₀ : ℝ → ℝ → ℝ} {U T : Set ℝ}
    (hU : IsOpen U) (hT : IsOpen T)
    (hψ₀ : ContDiffOn ℝ 3 (Function.uncurry ψ₀) (U ×ˢ T))
    (hΨ₀ : ContDiffOn ℝ 3 (Function.uncurry Ψ₀) (U ×ˢ T))
    (hne : ∀ x ∈ U, ∀ t ∈ T, ψ₀ x t ≠ 0)
    (hsol_ψ₀ : IsImaginaryTimeSchrodingerOn V₀ ψ₀ U T)
    (hsol_Ψ₀ : IsImaginaryTimeSchrodingerOn V₀ Ψ₀ U T) :
    IsImaginaryTimeSchrodingerOn
      (timeDepDarbouxPotential V₀ ψ₀) (timeDepDarbouxTransform ψ₀ Ψ₀) U T := by
  intro x hx t ht
  have hUT : IsOpen (U ×ˢ T) := hU.prod hT
  have hmem : (x, t) ∈ U ×ˢ T := ⟨hx, ht⟩
  refine timeDepDarbouxTransform_isImaginaryTimeSchrodingerAt
    (hψ₀.contDiffAt (hUT.mem_nhds hmem))
    (hΨ₀.contDiffAt (hUT.mem_nhds hmem))
    (hne x hx t ht) ?_ ?_
  · exact Filter.eventually_of_mem (hUT.mem_nhds hmem) fun p hp ↦ hsol_ψ₀ p.1 hp.1 p.2 hp.2
  · exact Filter.eventually_of_mem (hUT.mem_nhds hmem) fun p hp ↦ hsol_Ψ₀ p.1 hp.1 p.2 hp.2

/-! ### Base Cases and Sharpness Witnesses -/

/-- Exact exponential solution `exp (a x + a^2 t)` to the free imaginary-time Schrödinger
equation `V = 0`. -/
theorem isImaginaryTimeSchrodingerOn_free_exp (a : ℝ) :
    IsImaginaryTimeSchrodingerOn 0 (fun x t ↦ Real.exp (a * x + a ^ 2 * t)) Set.univ Set.univ := by
  intro x _ t _
  rw [isImaginaryTimeSchrodingerAt_iff]
  have hx : ∀ ξ : ℝ,
      HasDerivAt (fun z ↦ Real.exp (a * z + a ^ 2 * t))
        (a * Real.exp (a * ξ + a ^ 2 * t)) ξ := fun ξ ↦ by
    have hlin : HasDerivAt (fun z ↦ a * z + a ^ 2 * t) a ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul a).add_const (a ^ 2 * t)
    simpa [mul_comm] using hlin.exp
  have hsd : (fun ξ ↦ spaceDeriv (fun z τ ↦ Real.exp (a * z + a ^ 2 * τ)) ξ t) =
      fun ξ ↦ a * Real.exp (a * ξ + a ^ 2 * t) := funext fun ξ ↦ (hx ξ).deriv
  have hxx : spaceSecondDeriv (fun z τ ↦ Real.exp (a * z + a ^ 2 * τ)) x t =
      a ^ 2 * Real.exp (a * x + a ^ 2 * t) := by
    rw [spaceSecondDeriv_apply, hsd]
    have h2 := ((hx x).const_mul a).deriv
    simpa [pow_two, mul_assoc] using h2
  have ht : timeDeriv (fun z τ ↦ Real.exp (a * z + a ^ 2 * τ)) x t =
      a ^ 2 * Real.exp (a * x + a ^ 2 * t) := by
    have hlin : HasDerivAt (fun τ ↦ a * x + a ^ 2 * τ) (a ^ 2) t := by
      simpa using ((hasDerivAt_id t).const_mul (a ^ 2)).const_add (a * x)
    rw [timeDeriv_apply, hlin.exp.deriv]
    ring
  rw [ht, hxx]
  simp

/-- Positive witness for `PDE.timeDepDarbouxTransform_isImaginaryTimeSchrodingerOn` using
exponential heat-equation modes `ψ₀(x, t) = exp (x + t)` and `Ψ₀(x, t) = exp (2x + 4t)`. -/
theorem timeDepDarboux_free_exp_witness (x t : ℝ) :
    let ψ₀ : ℝ → ℝ → ℝ := fun ξ τ ↦ Real.exp (ξ + τ)
    let Ψ₀ : ℝ → ℝ → ℝ := fun ξ τ ↦ Real.exp (2 * ξ + 4 * τ)
    timeDepDarbouxPotential 0 ψ₀ x t = 0 ∧
      timeDepDarbouxTransform ψ₀ Ψ₀ x t = Real.exp (2 * x + 4 * t) ∧
      IsImaginaryTimeSchrodingerAt (timeDepDarbouxPotential 0 ψ₀)
        (timeDepDarbouxTransform ψ₀ Ψ₀) x t := by
  intro ψ₀ Ψ₀
  have hψ₀_cd : ContDiff ℝ 3 (Function.uncurry ψ₀) := (contDiff_fst.add contDiff_snd).exp
  have hΨ₀_cd : ContDiff ℝ 3 (Function.uncurry Ψ₀) :=
    ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).exp
  have hsol₁ : IsImaginaryTimeSchrodingerOn 0 ψ₀ Set.univ Set.univ := by
    simpa [ψ₀] using isImaginaryTimeSchrodingerOn_free_exp 1
  have hsol₂ : IsImaginaryTimeSchrodingerOn 0 Ψ₀ Set.univ Set.univ := by
    simpa [Ψ₀, show (2 : ℝ) ^ 2 = 4 by norm_num] using isImaginaryTimeSchrodingerOn_free_exp 2
  have hDarb := timeDepDarbouxTransform_isImaginaryTimeSchrodingerOn isOpen_univ isOpen_univ
    hψ₀_cd.contDiffOn hΨ₀_cd.contDiffOn (fun ξ _ τ _ ↦ Real.exp_ne_zero _) hsol₁ hsol₂ x
    (Set.mem_univ x) t (Set.mem_univ t)
  have hψ₀_dx : spaceDeriv ψ₀ x t = ψ₀ x t := by
    have hlin : HasDerivAt (fun ξ ↦ ξ + t) 1 x := (hasDerivAt_id x).add_const t
    rw [spaceDeriv_apply]
    simp [ψ₀, hlin.exp.deriv]
  have hΨ₀_dx : spaceDeriv Ψ₀ x t = 2 * Ψ₀ x t := by
    have hlin : HasDerivAt (fun ξ ↦ 2 * ξ + 4 * t) 2 x :=
      (((hasDerivAt_id x).const_mul 2).congr_deriv (by ring)).add_const (4 * t)
    rw [spaceDeriv_apply, hlin.exp.deriv]
    simp [Ψ₀, mul_comm]
  have hlog : spaceSecondDeriv (fun ξ τ ↦ Real.log |ψ₀ ξ τ|) x t = 0 := by
    have hev : (fun ξ ↦ Real.log |ψ₀ ξ t|) = fun ξ ↦ ξ + t := funext fun ξ ↦ by
      rw [abs_of_pos (Real.exp_pos _), Real.log_exp]
    have hd1 : (fun ξ ↦ deriv (fun z ↦ Real.log |ψ₀ z t|) ξ) = fun _ ↦ 1 := by
      ext ξ
      rw [hev]
      exact ((hasDerivAt_id ξ).add_const t).deriv
    rw [spaceSecondDeriv_apply]
    simp only [spaceDeriv_apply, hd1, deriv_const']
  refine ⟨?_, ?_, hDarb⟩
  · rw [timeDepDarbouxPotential_apply, hlog]
    simp
  · rw [timeDepDarbouxTransform_eq_sub (Real.exp_ne_zero _), hψ₀_dx, hΨ₀_dx,
      div_self (Real.exp_ne_zero _)]
    simp [Ψ₀]
    ring

/-- Nontrivial Darboux potential witness from the stationary free solution `ψ₀(x, t) = x`
(`x ≠ 0`), yielding `V₁(x, t) = 2 / x^2 ≠ 0` and an explicit solution to the transformed PDE. -/
theorem timeDepDarboux_rational_witness {x t : ℝ} (hx : x ≠ 0) :
    let ψ₀ : ℝ → ℝ → ℝ := fun ξ _ ↦ ξ
    let Ψ₀ : ℝ → ℝ → ℝ := fun ξ τ ↦ Real.exp (ξ + τ)
    timeDepDarbouxPotential 0 ψ₀ x t = 2 / x ^ 2 ∧
      timeDepDarbouxTransform ψ₀ Ψ₀ x t = (1 - 1 / x) * Real.exp (x + t) ∧
      IsImaginaryTimeSchrodingerAt (timeDepDarbouxPotential 0 ψ₀)
        (timeDepDarbouxTransform ψ₀ Ψ₀) x t := by
  intro ψ₀ Ψ₀
  have hψ₀_cd : ContDiffAt ℝ 3 (Function.uncurry ψ₀) (x, t) := contDiff_fst.contDiffAt
  have hΨ₀_cd : ContDiffAt ℝ 3 (Function.uncurry Ψ₀) (x, t) :=
    (contDiff_fst.add contDiff_snd).exp.contDiffAt
  have hsol_ψ₀ : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), IsImaginaryTimeSchrodingerAt 0 ψ₀ p.1 p.2 := by
    refine Eventually.of_forall fun p ↦ ?_
    rw [isImaginaryTimeSchrodingerAt_iff]
    have hdx : (fun ξ ↦ spaceDeriv ψ₀ ξ p.2) = fun _ ↦ 1 := funext fun ξ ↦ by
      simp [ψ₀, spaceDeriv_apply]
    have hxx : spaceSecondDeriv ψ₀ p.1 p.2 = 0 := by
      rw [spaceSecondDeriv_apply, hdx, deriv_const']
    have ht : timeDeriv ψ₀ p.1 p.2 = 0 := by
      rw [timeDeriv_apply]
      exact deriv_const p.2 p.1
    rw [ht, hxx]
    simp
  have hsol_Ψ₀ : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), IsImaginaryTimeSchrodingerAt 0 Ψ₀ p.1 p.2 :=
    Eventually.of_forall fun p ↦ by
      simpa [Ψ₀] using isImaginaryTimeSchrodingerOn_free_exp 1 p.1 (Set.mem_univ _) p.2
        (Set.mem_univ _)
  have hDarb := timeDepDarbouxTransform_isImaginaryTimeSchrodingerAt hψ₀_cd hΨ₀_cd hx hsol_ψ₀
    hsol_Ψ₀
  have hlog : spaceSecondDeriv (fun ξ τ ↦ Real.log |ψ₀ ξ τ|) x t = -1 / x ^ 2 := by
    have h1 : ContDiffAt ℝ 2 (fun ξ : ℝ ↦ ξ) x := contDiffAt_id
    simpa [ψ₀, spaceSecondDeriv_apply, spaceDeriv_apply, deriv_id''] using
      ODE.deriv_deriv_log_abs h1 hx
  have hψ₀_dx : spaceDeriv ψ₀ x t = 1 := by simp [ψ₀, spaceDeriv_apply]
  have hΨ₀_dx : spaceDeriv Ψ₀ x t = Ψ₀ x t := by
    have hlin : HasDerivAt (fun ξ ↦ ξ + t) 1 x := (hasDerivAt_id x).add_const t
    rw [spaceDeriv_apply]
    simp [Ψ₀, hlin.exp.deriv]
  refine ⟨?_, ?_, hDarb⟩
  · rw [timeDepDarbouxPotential_apply, hlog]
    simp only [Pi.zero_apply]
    ring
  · rw [timeDepDarbouxTransform_eq_sub hx, hψ₀_dx, hΨ₀_dx]
    simp [Ψ₀]
    ring

/-- Sharpness counterexample: if the auxiliary function `ψ₀(x, t) = exp (x * t)` fails the free
imaginary-time Schrödinger equation (`V₀ = 0`), then `timeDepDarbouxTransform ψ₀ (fun _ _ ↦ 1)`
fails the transformed equation at `(0, 0)`. -/
theorem not_isImaginaryTimeSchrodingerAt_bad_aux_witness :
    let ψ₀ : ℝ → ℝ → ℝ := fun ξ τ ↦ Real.exp (ξ * τ)
    let Ψ₀ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    IsImaginaryTimeSchrodingerAt 0 Ψ₀ 0 0 ∧
      ¬ IsImaginaryTimeSchrodingerAt (timeDepDarbouxPotential 0 ψ₀)
        (timeDepDarbouxTransform ψ₀ Ψ₀) 0 0 := by
  intro ψ₀ Ψ₀
  refine ⟨?_, ?_⟩
  · rw [isImaginaryTimeSchrodingerAt_iff]
    have hdx : (fun ξ ↦ spaceDeriv Ψ₀ ξ 0) = fun _ ↦ 0 := funext fun ξ ↦ by
      rw [spaceDeriv_apply]
      exact deriv_const ξ 1
    have hxx : spaceSecondDeriv Ψ₀ 0 0 = 0 := by
      rw [spaceSecondDeriv_apply, hdx, deriv_const']
    have ht : timeDeriv Ψ₀ 0 0 = 0 := by
      rw [timeDeriv_apply]
      exact deriv_const 0 1
    rw [ht, hxx]
    simp
  · rw [isImaginaryTimeSchrodingerAt_iff]
    have hlog : spaceSecondDeriv (fun ξ τ ↦ Real.log |ψ₀ ξ τ|) 0 0 = 0 := by
      have hev : (fun ξ ↦ Real.log |ψ₀ ξ 0|) = fun _ ↦ 0 := funext fun ξ ↦ by
        simp [ψ₀]
      have hd1 : (fun ξ ↦ deriv (fun z ↦ Real.log |ψ₀ z 0|) ξ) = fun _ ↦ 0 := by
        ext ξ; rw [hev, deriv_const']
      rw [spaceSecondDeriv_apply]
      simp only [spaceDeriv_apply, hd1, deriv_const']
    have hV₁ : timeDepDarbouxPotential 0 ψ₀ 0 0 = 0 := by
      rw [timeDepDarbouxPotential_apply, hlog]
      simp
    have hψ₀_dx : ∀ ξ τ : ℝ, spaceDeriv ψ₀ ξ τ = τ * Real.exp (ξ * τ) := fun ξ τ ↦ by
      have hlin : HasDerivAt (fun z ↦ z * τ) τ ξ := by
        simpa using (hasDerivAt_id ξ).mul_const τ
      rw [spaceDeriv_apply, hlin.exp.deriv]
      ring
    have hΨ₁_ev : ∀ τ : ℝ, (fun ξ ↦ timeDepDarbouxTransform ψ₀ Ψ₀ ξ τ) = fun _ ↦ -τ := fun τ ↦
      funext fun ξ ↦ by
        rw [timeDepDarbouxTransform_eq_sub (Real.exp_ne_zero _), hψ₀_dx]
        have hΨ₀_dx : spaceDeriv Ψ₀ ξ τ = 0 := by
          rw [spaceDeriv_apply]
          exact deriv_const ξ 1
        rw [hΨ₀_dx]
        simp [ψ₀, Ψ₀]
    have hΨ₁_t : timeDeriv (timeDepDarbouxTransform ψ₀ Ψ₀) 0 0 = -1 := by
      have hev : (fun τ ↦ timeDepDarbouxTransform ψ₀ Ψ₀ 0 τ) = fun τ ↦ -τ := funext fun τ ↦ by
        exact congrFun (hΨ₁_ev τ) 0
      rw [timeDeriv_apply, hev]
      exact (hasDerivAt_id (0 : ℝ)).neg.deriv
    have hΨ₁_dx : (fun ξ ↦ spaceDeriv (timeDepDarbouxTransform ψ₀ Ψ₀) ξ 0) = fun _ ↦ 0 := by
      ext ξ
      rw [spaceDeriv_apply, hΨ₁_ev 0, deriv_const']
    have hΨ₁_xx : spaceSecondDeriv (timeDepDarbouxTransform ψ₀ Ψ₀) 0 0 = 0 := by
      rw [spaceSecondDeriv_apply, hΨ₁_dx, deriv_const']
    have hΨ₁_0 : timeDepDarbouxTransform ψ₀ Ψ₀ 0 0 = 0 := by
      simpa using congrFun (hΨ₁_ev 0) 0
    intro h
    rw [hV₁, hΨ₁_t, hΨ₁_xx, hΨ₁_0] at h
    norm_num at h

end TimeDependentDarboux

end PDE

end

