module

public import PaperLib.Analysis.Sobolev.WeightedHalfLine
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Exponentially Weighted Hydrodynamic Stability Function Spaces

This module formalizes the exponentially weighted half-line function spaces and $\varepsilon$-scaled
norms used for the Rayleigh, Orr--Sommerfeld, and linearized compressible Navier--Stokes equations
on $[0, \infty)$:

* **Weighted hydrodynamic spaces** (`MemRayleighTildeSpace`, `rayleighTildeNorm`,
  `MemRayleighSpace`, `rayleighNorm`, `MemOSSpace`, `osNorm`, `MemDensityZSpace`, `densityZNorm`,
  `MemVelXtildeSpace`, `velXtildeNorm`): weighted spaces $\tilde{\mathcal{Y}}_\theta$,
  $\mathcal{Y}_\theta$, $\mathcal{X}_\eta$, $\mathcal{Z}_\theta$, and
  $\tilde{\mathcal{X}}_{\varepsilon,\theta}$ built on `ExpWeightedHalfLine`, with nonnegativity of
  each norm.
* **Continuous embedding** (`memOSSpace_of_memRayleighSpace`, `osNorm_le_mul_rayleighNorm`):
  continuous embedding $\mathcal{Y}_\theta \hookrightarrow \mathcal{X}_\theta$ whenever $U_s - c$ is
  uniformly bounded on $[0, \infty)$.

All results are proved under standard Lean axioms.

## Main declarations

* `HydrodynamicStability.MemRayleighTildeSpace`, `HydrodynamicStability.rayleighTildeNorm`,
  `HydrodynamicStability.MemRayleighSpace`, `HydrodynamicStability.rayleighNorm`,
  `HydrodynamicStability.MemOSSpace`, `HydrodynamicStability.osNorm`,
  `HydrodynamicStability.MemDensityZSpace`, `HydrodynamicStability.densityZNorm`,
  `HydrodynamicStability.MemVelXtildeSpace`, `HydrodynamicStability.velXtildeNorm`:
  exponentially weighted hydrodynamic function spaces and norms.
* `HydrodynamicStability.memOSSpace_of_memRayleighSpace`,
  `HydrodynamicStability.osNorm_le_mul_rayleighNorm`: continuous embedding
  $\mathcal{Y}_\theta \hookrightarrow \mathcal{X}_\theta$.
-/

namespace HydrodynamicStability

open ExpWeightedHalfLine

public section

/-! ### 5. Exponentially weighted hydrodynamic function spaces -/

/-- Membership in the exponentially weighted second-order Rayleigh space
$\tilde{\mathcal{Y}}_\theta$: `f` is `C^2` on `[0, ∞)` and `(U_s - c) f''`, `f'`, and `f` lie
in $L^\infty_\theta(\mathbb{R}_+; \mathbb{C})$. -/
def MemRayleighTildeSpace (U_s : ℝ → ℝ) (c : ℂ) (θ : ℝ) (f : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 2 f (Set.Ici (0 : ℝ)) ∧
  MemExpWeightedLinfty θ (fun Y ↦ ((U_s Y : ℂ) - c) * deriv (deriv f) Y) ∧
  MemExpWeightedLinfty θ (deriv f) ∧
  MemExpWeightedLinfty θ f

theorem memRayleighTildeSpace_def (U_s : ℝ → ℝ) (c : ℂ) (θ : ℝ) (f : ℝ → ℂ) :
    MemRayleighTildeSpace U_s c θ f =
      (ContDiffOn ℝ 2 f (Set.Ici (0 : ℝ)) ∧
        MemExpWeightedLinfty θ (fun Y ↦ ((U_s Y : ℂ) - c) * deriv (deriv f) Y) ∧
        MemExpWeightedLinfty θ (deriv f) ∧
        MemExpWeightedLinfty θ f) := by
  rfl

@[simp]
theorem memRayleighTildeSpace_iff (U_s : ℝ → ℝ) (c : ℂ) (θ : ℝ) (f : ℝ → ℂ) :
    MemRayleighTildeSpace U_s c θ f ↔
      ContDiffOn ℝ 2 f (Set.Ici (0 : ℝ)) ∧
      MemExpWeightedLinfty θ (fun Y ↦ ((U_s Y : ℂ) - c) * deriv (deriv f) Y) ∧
      MemExpWeightedLinfty θ (deriv f) ∧
      MemExpWeightedLinfty θ f := by
  rfl

/-- The weighted norm on $\tilde{\mathcal{Y}}_\theta$. -/
noncomputable def rayleighTildeNorm (U_s : ℝ → ℝ) (c : ℂ) (θ : ℝ) (f : ℝ → ℂ) : ℝ :=
  expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) * deriv (deriv f) Y) +
    expWeightedLinftyNorm θ (deriv f) +
    expWeightedLinftyNorm θ f

theorem rayleighTildeNorm_def (U_s : ℝ → ℝ) (c : ℂ) (θ : ℝ) :
    rayleighTildeNorm U_s c θ = fun f ↦
      expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) * deriv (deriv f) Y) +
        expWeightedLinftyNorm θ (deriv f) +
        expWeightedLinftyNorm θ f := by
  rfl

@[simp]
theorem rayleighTildeNorm_apply (U_s : ℝ → ℝ) (c : ℂ) (θ : ℝ) (f : ℝ → ℂ) :
    rayleighTildeNorm U_s c θ f =
      expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) * deriv (deriv f) Y) +
        expWeightedLinftyNorm θ (deriv f) +
        expWeightedLinftyNorm θ f := by
  rfl

/-- Nonnegativity of `rayleighTildeNorm`. -/
theorem rayleighTildeNorm_nonneg (U_s : ℝ → ℝ) (c : ℂ) (θ : ℝ) (f : ℝ → ℂ) :
    0 ≤ rayleighTildeNorm U_s c θ f := by
  rw [rayleighTildeNorm_apply]
  exact add_nonneg (add_nonneg (expWeightedLinftyNorm_nonneg _ _)
    (expWeightedLinftyNorm_nonneg _ _)) (expWeightedLinftyNorm_nonneg _ _)

/-- Membership in the exponentially weighted fourth-order Rayleigh space $\mathcal{Y}_\theta$:
`f` is `C^4` on `[0, ∞)` and `(U_s - c) f⁽⁴⁾`, `(U_s - c) f⁽³⁾`, `(U_s - c) f''`, `f'`, and `f`
lie in $L^\infty_\theta(\mathbb{R}_+; \mathbb{C})$. -/
def MemRayleighSpace (U_s : ℝ → ℝ) (_ε c : ℂ) (θ : ℝ) (f : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 4 f (Set.Ici (0 : ℝ)) ∧
  MemExpWeightedLinfty θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 4 f Y) ∧
  MemExpWeightedLinfty θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 3 f Y) ∧
  MemExpWeightedLinfty θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 2 f Y) ∧
  MemExpWeightedLinfty θ (deriv f) ∧
  MemExpWeightedLinfty θ f

theorem memRayleighSpace_def (U_s : ℝ → ℝ) (ε c : ℂ) (θ : ℝ) (f : ℝ → ℂ) :
    MemRayleighSpace U_s ε c θ f =
      (ContDiffOn ℝ 4 f (Set.Ici (0 : ℝ)) ∧
        MemExpWeightedLinfty θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 4 f Y) ∧
        MemExpWeightedLinfty θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 3 f Y) ∧
        MemExpWeightedLinfty θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 2 f Y) ∧
        MemExpWeightedLinfty θ (deriv f) ∧
        MemExpWeightedLinfty θ f) := by
  rfl

@[simp]
theorem memRayleighSpace_iff (U_s : ℝ → ℝ) (ε c : ℂ) (θ : ℝ) (f : ℝ → ℂ) :
    MemRayleighSpace U_s ε c θ f ↔
      ContDiffOn ℝ 4 f (Set.Ici (0 : ℝ)) ∧
      MemExpWeightedLinfty θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 4 f Y) ∧
      MemExpWeightedLinfty θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 3 f Y) ∧
      MemExpWeightedLinfty θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 2 f Y) ∧
      MemExpWeightedLinfty θ (deriv f) ∧
      MemExpWeightedLinfty θ f := by
  rfl

/-- The $\varepsilon$-scaled weighted norm on $\mathcal{Y}_\theta$. -/
noncomputable def rayleighNorm (U_s : ℝ → ℝ) (ε c : ℂ) (θ : ℝ) (f : ℝ → ℂ) : ℝ :=
  ‖ε‖ ^ ((2 : ℝ) / 3) *
      expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 4 f Y) +
    ‖ε‖ ^ ((1 : ℝ) / 3) *
      expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 3 f Y) +
    expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 2 f Y) +
    expWeightedLinftyNorm θ (deriv f) +
    expWeightedLinftyNorm θ f

theorem rayleighNorm_def (U_s : ℝ → ℝ) (ε c : ℂ) (θ : ℝ) :
    rayleighNorm U_s ε c θ = fun f ↦
      ‖ε‖ ^ ((2 : ℝ) / 3) *
          expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 4 f Y) +
        ‖ε‖ ^ ((1 : ℝ) / 3) *
          expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 3 f Y) +
        expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 2 f Y) +
        expWeightedLinftyNorm θ (deriv f) +
        expWeightedLinftyNorm θ f := by
  rfl

@[simp]
theorem rayleighNorm_apply (U_s : ℝ → ℝ) (ε c : ℂ) (θ : ℝ) (f : ℝ → ℂ) :
    rayleighNorm U_s ε c θ f =
      ‖ε‖ ^ ((2 : ℝ) / 3) *
          expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 4 f Y) +
        ‖ε‖ ^ ((1 : ℝ) / 3) *
          expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 3 f Y) +
        expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 2 f Y) +
        expWeightedLinftyNorm θ (deriv f) +
        expWeightedLinftyNorm θ f := by
  rfl

/-- Nonnegativity of `rayleighNorm`. -/
theorem rayleighNorm_nonneg (U_s : ℝ → ℝ) (ε c : ℂ) (θ : ℝ) (f : ℝ → ℂ) :
    0 ≤ rayleighNorm U_s ε c θ f := by
  rw [rayleighNorm_apply]
  have h1 : 0 ≤ ‖ε‖ ^ ((2 : ℝ) / 3) *
      expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 4 f Y) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg ε) _) (expWeightedLinftyNorm_nonneg _ _)
  have h2 : 0 ≤ ‖ε‖ ^ ((1 : ℝ) / 3) *
      expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 3 f Y) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg ε) _) (expWeightedLinftyNorm_nonneg _ _)
  have h3 := expWeightedLinftyNorm_nonneg θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 2 f Y)
  have h4 := expWeightedLinftyNorm_nonneg θ (deriv f)
  have h5 := expWeightedLinftyNorm_nonneg θ f
  linarith

/-- Membership in the exponentially weighted Orr--Sommerfeld space $\mathcal{X}_\eta$:
`f` is `C^4` on `[0, ∞)` and `(U_s - c) f⁽⁴⁾`, `(U_s - c) f⁽³⁾`, `(U_s - c)^2 f''`,
`(U_s - c) f'`, and `f` lie in $L^\infty_\eta(\mathbb{R}_+; \mathbb{C})$. -/
def MemOSSpace (U_s : ℝ → ℝ) (_ε c : ℂ) (η : ℝ) (f : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 4 f (Set.Ici (0 : ℝ)) ∧
  MemExpWeightedLinfty η (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 4 f Y) ∧
  MemExpWeightedLinfty η (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 3 f Y) ∧
  MemExpWeightedLinfty η (fun Y ↦ ((U_s Y : ℂ) - c) ^ 2 * iteratedDeriv 2 f Y) ∧
  MemExpWeightedLinfty η (fun Y ↦ ((U_s Y : ℂ) - c) * deriv f Y) ∧
  MemExpWeightedLinfty η f

theorem memOSSpace_def (U_s : ℝ → ℝ) (ε c : ℂ) (η : ℝ) (f : ℝ → ℂ) :
    MemOSSpace U_s ε c η f =
      (ContDiffOn ℝ 4 f (Set.Ici (0 : ℝ)) ∧
        MemExpWeightedLinfty η (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 4 f Y) ∧
        MemExpWeightedLinfty η (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 3 f Y) ∧
        MemExpWeightedLinfty η (fun Y ↦ ((U_s Y : ℂ) - c) ^ 2 * iteratedDeriv 2 f Y) ∧
        MemExpWeightedLinfty η (fun Y ↦ ((U_s Y : ℂ) - c) * deriv f Y) ∧
        MemExpWeightedLinfty η f) := by
  rfl

@[simp]
theorem memOSSpace_iff (U_s : ℝ → ℝ) (ε c : ℂ) (η : ℝ) (f : ℝ → ℂ) :
    MemOSSpace U_s ε c η f ↔
      ContDiffOn ℝ 4 f (Set.Ici (0 : ℝ)) ∧
      MemExpWeightedLinfty η (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 4 f Y) ∧
      MemExpWeightedLinfty η (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 3 f Y) ∧
      MemExpWeightedLinfty η (fun Y ↦ ((U_s Y : ℂ) - c) ^ 2 * iteratedDeriv 2 f Y) ∧
      MemExpWeightedLinfty η (fun Y ↦ ((U_s Y : ℂ) - c) * deriv f Y) ∧
      MemExpWeightedLinfty η f := by
  rfl

/-- The $\varepsilon$-scaled weighted norm on $\mathcal{X}_\eta$. -/
noncomputable def osNorm (U_s : ℝ → ℝ) (ε c : ℂ) (η : ℝ) (f : ℝ → ℂ) : ℝ :=
  ‖ε‖ * expWeightedLinftyNorm η (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 4 f Y) +
    ‖ε‖ ^ ((2 : ℝ) / 3) *
      expWeightedLinftyNorm η (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 3 f Y) +
    expWeightedLinftyNorm η (fun Y ↦ ((U_s Y : ℂ) - c) ^ 2 * iteratedDeriv 2 f Y) +
    expWeightedLinftyNorm η (fun Y ↦ ((U_s Y : ℂ) - c) * deriv f Y) +
    expWeightedLinftyNorm η f

theorem osNorm_def (U_s : ℝ → ℝ) (ε c : ℂ) (η : ℝ) :
    osNorm U_s ε c η = fun f ↦
      ‖ε‖ * expWeightedLinftyNorm η (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 4 f Y) +
        ‖ε‖ ^ ((2 : ℝ) / 3) *
          expWeightedLinftyNorm η (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 3 f Y) +
        expWeightedLinftyNorm η (fun Y ↦ ((U_s Y : ℂ) - c) ^ 2 * iteratedDeriv 2 f Y) +
        expWeightedLinftyNorm η (fun Y ↦ ((U_s Y : ℂ) - c) * deriv f Y) +
        expWeightedLinftyNorm η f := by
  rfl

@[simp]
theorem osNorm_apply (U_s : ℝ → ℝ) (ε c : ℂ) (η : ℝ) (f : ℝ → ℂ) :
    osNorm U_s ε c η f =
      ‖ε‖ * expWeightedLinftyNorm η (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 4 f Y) +
        ‖ε‖ ^ ((2 : ℝ) / 3) *
          expWeightedLinftyNorm η (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 3 f Y) +
        expWeightedLinftyNorm η (fun Y ↦ ((U_s Y : ℂ) - c) ^ 2 * iteratedDeriv 2 f Y) +
        expWeightedLinftyNorm η (fun Y ↦ ((U_s Y : ℂ) - c) * deriv f Y) +
        expWeightedLinftyNorm η f := by
  rfl

/-- Nonnegativity of `osNorm`. -/
theorem osNorm_nonneg (U_s : ℝ → ℝ) (ε c : ℂ) (η : ℝ) (f : ℝ → ℂ) :
    0 ≤ osNorm U_s ε c η f := by
  rw [osNorm_apply]
  have h1 : 0 ≤ ‖ε‖ *
      expWeightedLinftyNorm η (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 4 f Y) :=
    mul_nonneg (norm_nonneg ε) (expWeightedLinftyNorm_nonneg _ _)
  have h2 : 0 ≤ ‖ε‖ ^ ((2 : ℝ) / 3) *
      expWeightedLinftyNorm η (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 3 f Y) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg ε) _) (expWeightedLinftyNorm_nonneg _ _)
  have h3 := expWeightedLinftyNorm_nonneg η (fun Y ↦ ((U_s Y : ℂ) - c) ^ 2 * iteratedDeriv 2 f Y)
  have h4 := expWeightedLinftyNorm_nonneg η (fun Y ↦ ((U_s Y : ℂ) - c) * deriv f Y)
  have h5 := expWeightedLinftyNorm_nonneg η f
  linarith

/-- Membership in the exponentially weighted density space $\mathcal{Z}_\theta = W^{1,\infty}_\theta
(\mathbb{R}_+; \mathbb{C})$. -/
def MemDensityZSpace (θ : ℝ) (f : ℝ → ℂ) : Prop :=
  MemExpWeightedWkpInfty 1 θ f

theorem memDensityZSpace_def (θ : ℝ) (f : ℝ → ℂ) :
    MemDensityZSpace θ f = MemExpWeightedWkpInfty 1 θ f := by
  rfl

@[simp]
theorem memDensityZSpace_iff (θ : ℝ) (f : ℝ → ℂ) :
    MemDensityZSpace θ f ↔ MemExpWeightedWkpInfty 1 θ f := by
  rfl

/-- The weighted norm on $\mathcal{Z}_\theta$. -/
noncomputable def densityZNorm (θ : ℝ) (f : ℝ → ℂ) : ℝ :=
  expWeightedLinftyNorm θ f + expWeightedLinftyNorm θ (deriv f)

theorem densityZNorm_def (θ : ℝ) :
    densityZNorm θ = fun f ↦ expWeightedLinftyNorm θ f + expWeightedLinftyNorm θ (deriv f) := by
  rfl

@[simp]
theorem densityZNorm_apply (θ : ℝ) (f : ℝ → ℂ) :
    densityZNorm θ f = expWeightedLinftyNorm θ f + expWeightedLinftyNorm θ (deriv f) := by
  rfl

/-- Nonnegativity of `densityZNorm`. -/
theorem densityZNorm_nonneg (θ : ℝ) (f : ℝ → ℂ) : 0 ≤ densityZNorm θ f := by
  rw [densityZNorm_apply]
  exact add_nonneg (expWeightedLinftyNorm_nonneg _ _) (expWeightedLinftyNorm_nonneg _ _)

/-- Membership in the exponentially weighted velocity space
$\tilde{\mathcal{X}}_{\varepsilon,\theta} = W^{2,\infty}_\theta(\mathbb{R}_+; \mathbb{C})$. -/
def MemVelXtildeSpace (_ε : ℂ) (θ : ℝ) (f : ℝ → ℂ) : Prop :=
  MemExpWeightedWkpInfty 2 θ f

theorem memVelXtildeSpace_def (ε : ℂ) (θ : ℝ) (f : ℝ → ℂ) :
    MemVelXtildeSpace ε θ f = MemExpWeightedWkpInfty 2 θ f := by
  rfl

@[simp]
theorem memVelXtildeSpace_iff (ε : ℂ) (θ : ℝ) (f : ℝ → ℂ) :
    MemVelXtildeSpace ε θ f ↔ MemExpWeightedWkpInfty 2 θ f := by
  rfl

/-- The $\varepsilon$-scaled weighted norm on $\tilde{\mathcal{X}}_{\varepsilon,\theta}$. -/
noncomputable def velXtildeNorm (ε : ℂ) (θ : ℝ) (f : ℝ → ℂ) : ℝ :=
  ‖ε‖ ^ ((1 : ℝ) / 3) * expWeightedLinftyNorm θ (deriv (deriv f)) +
    expWeightedLinftyNorm θ (deriv f) +
    expWeightedLinftyNorm θ f

theorem velXtildeNorm_def (ε : ℂ) (θ : ℝ) :
    velXtildeNorm ε θ = fun f ↦
      ‖ε‖ ^ ((1 : ℝ) / 3) * expWeightedLinftyNorm θ (deriv (deriv f)) +
        expWeightedLinftyNorm θ (deriv f) +
        expWeightedLinftyNorm θ f := by
  rfl

@[simp]
theorem velXtildeNorm_apply (ε : ℂ) (θ : ℝ) (f : ℝ → ℂ) :
    velXtildeNorm ε θ f =
      ‖ε‖ ^ ((1 : ℝ) / 3) * expWeightedLinftyNorm θ (deriv (deriv f)) +
        expWeightedLinftyNorm θ (deriv f) +
        expWeightedLinftyNorm θ f := by
  rfl

/-- Nonnegativity of `velXtildeNorm`. -/
theorem velXtildeNorm_nonneg (ε : ℂ) (θ : ℝ) (f : ℝ → ℂ) : 0 ≤ velXtildeNorm ε θ f := by
  rw [velXtildeNorm_apply]
  have h1 : 0 ≤ ‖ε‖ ^ ((1 : ℝ) / 3) * expWeightedLinftyNorm θ (deriv (deriv f)) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg ε) _) (expWeightedLinftyNorm_nonneg _ _)
  have h2 := expWeightedLinftyNorm_nonneg θ (deriv f)
  have h3 := expWeightedLinftyNorm_nonneg θ f
  linarith

private theorem rpow_one_third_mul_two_thirds (r : ℝ) (hr : 0 ≤ r) :
    r ^ ((1 : ℝ) / 3) * r ^ ((2 : ℝ) / 3) = r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp
  · rw [← Real.rpow_add hpos]
    norm_num

private theorem rpow_one_third_mul_one_third (r : ℝ) (hr : 0 ≤ r) :
    r ^ ((1 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) = r ^ ((2 : ℝ) / 3) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp [Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0)]
  · rw [← Real.rpow_add hpos]
    norm_num

private theorem expWeightedLinftyNorm_mul_bdd_le {θ M : ℝ} {g h : ℝ → ℂ}
    (hg : ∀ Y : ℝ, 0 ≤ Y → ‖g Y‖ ≤ M) (hh : MemExpWeightedLinfty θ h) :
    expWeightedLinftyNorm θ (fun Y ↦ g Y * h Y) ≤ M * expWeightedLinftyNorm θ h := by
  refine expWeightedLinftyNorm_le fun Y hY ↦ ?_
  have hM : 0 ≤ M := (norm_nonneg (g Y)).trans (hg Y hY)
  have hwt := mul_norm_le_expWeightedLinftyNorm hh hY
  calc
    Real.exp (θ * Y) * ‖g Y * h Y‖
        = ‖g Y‖ * (Real.exp (θ * Y) * ‖h Y‖) := by rw [norm_mul]; ring
    _ ≤ M * expWeightedLinftyNorm θ h :=
      mul_le_mul (hg Y hY) hwt (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hM

/-- Whenever `U_s - c` is uniformly bounded on `[0, ∞)`, every element of `MemRayleighSpace`
belongs to `MemOSSpace` at the same decay rate. -/
theorem memOSSpace_of_memRayleighSpace {U_s : ℝ → ℝ} {ε c : ℂ} {θ M : ℝ} {f : ℝ → ℂ}
    (hU_bd : ∀ Y : ℝ, 0 ≤ Y → ‖(U_s Y : ℂ) - c‖ ≤ M)
    (hf : MemRayleighSpace U_s ε c θ f) :
    MemOSSpace U_s ε c θ f := by
  rcases hf with ⟨hcd, h4, h3, h2, h1, h0⟩
  refine ⟨hcd, h4, h3, ?_, ?_, h0⟩
  · rw [memExpWeightedLinfty_iff]
    have hM : 0 ≤ M := (norm_nonneg ((U_s 0 : ℂ) - c)).trans (hU_bd 0 (le_refl 0))
    refine ⟨M * expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 2 f Y),
      fun Y hY ↦ ?_⟩
    have hwt := mul_norm_le_expWeightedLinftyNorm h2 hY
    have hsq : ((U_s Y : ℂ) - c) ^ 2 * iteratedDeriv 2 f Y =
        ((U_s Y : ℂ) - c) * (((U_s Y : ℂ) - c) * iteratedDeriv 2 f Y) := by ring
    calc
      Real.exp (θ * Y) * ‖((U_s Y : ℂ) - c) ^ 2 * iteratedDeriv 2 f Y‖
          = ‖(U_s Y : ℂ) - c‖ *
              (Real.exp (θ * Y) * ‖((U_s Y : ℂ) - c) * iteratedDeriv 2 f Y‖) := by
        rw [hsq, norm_mul]; ring
      _ ≤ M * expWeightedLinftyNorm θ (fun Z ↦ ((U_s Z : ℂ) - c) * iteratedDeriv 2 f Z) :=
        mul_le_mul (hU_bd Y hY) hwt (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hM
  · rw [memExpWeightedLinfty_iff]
    have hM : 0 ≤ M := (norm_nonneg ((U_s 0 : ℂ) - c)).trans (hU_bd 0 (le_refl 0))
    refine ⟨M * expWeightedLinftyNorm θ (deriv f), fun Y hY ↦ ?_⟩
    have hwt := mul_norm_le_expWeightedLinftyNorm h1 hY
    calc
      Real.exp (θ * Y) * ‖((U_s Y : ℂ) - c) * deriv f Y‖
          = ‖(U_s Y : ℂ) - c‖ * (Real.exp (θ * Y) * ‖deriv f Y‖) := by rw [norm_mul]; ring
      _ ≤ M * expWeightedLinftyNorm θ (deriv f) :=
        mul_le_mul (hU_bd Y hY) hwt (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hM

/-- Continuous embedding norm bound $\mathcal{Y}_\theta \hookrightarrow \mathcal{X}_\theta$:
if `‖(U_s Y : ℂ) - c‖ ≤ M` for all `Y ≥ 0` and `‖ε‖^(1/3) ≤ M`, then
`osNorm U_s ε c θ f ≤ max 1 M * rayleighNorm U_s ε c θ f`. -/
theorem osNorm_le_mul_rayleighNorm {U_s : ℝ → ℝ} {ε c : ℂ} {θ M : ℝ} {f : ℝ → ℂ}
    (hU_bd : ∀ Y : ℝ, 0 ≤ Y → ‖(U_s Y : ℂ) - c‖ ≤ M)
    (hε_bd : ‖ε‖ ^ ((1 : ℝ) / 3) ≤ M)
    (hf : MemRayleighSpace U_s ε c θ f) :
    osNorm U_s ε c θ f ≤ max 1 M * rayleighNorm U_s ε c θ f := by
  rcases hf with ⟨-, -, -, h2, h1, -⟩
  have h1le : (1 : ℝ) ≤ max 1 M := le_max_left 1 M
  have hMle : M ≤ max 1 M := le_max_right 1 M
  have ht1 :
      ‖ε‖ * expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 4 f Y) ≤
        max 1 M * (‖ε‖ ^ ((2 : ℝ) / 3) *
          expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 4 f Y)) := by
    have hfac : ‖ε‖ = ‖ε‖ ^ ((1 : ℝ) / 3) * ‖ε‖ ^ ((2 : ℝ) / 3) :=
      (rpow_one_third_mul_two_thirds ‖ε‖ (norm_nonneg ε)).symm
    conv_lhs => rw [hfac, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hε_bd.trans hMle)
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg ε) _)
        (expWeightedLinftyNorm_nonneg θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 4 f Y)))
  have ht2 :
      ‖ε‖ ^ ((2 : ℝ) / 3) *
          expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 3 f Y) ≤
        max 1 M * (‖ε‖ ^ ((1 : ℝ) / 3) *
          expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 3 f Y)) := by
    have hfac : ‖ε‖ ^ ((2 : ℝ) / 3) = ‖ε‖ ^ ((1 : ℝ) / 3) * ‖ε‖ ^ ((1 : ℝ) / 3) :=
      (rpow_one_third_mul_one_third ‖ε‖ (norm_nonneg ε)).symm
    conv_lhs => rw [hfac, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hε_bd.trans hMle)
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg ε) _)
        (expWeightedLinftyNorm_nonneg θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 3 f Y)))
  have ht3 :
      expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) ^ 2 * iteratedDeriv 2 f Y) ≤
        max 1 M * expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) * iteratedDeriv 2 f Y) := by
    have hfun :
        (fun Y ↦ ((U_s Y : ℂ) - c) ^ 2 * iteratedDeriv 2 f Y) =
          fun Y ↦ ((U_s Y : ℂ) - c) * (((U_s Y : ℂ) - c) * iteratedDeriv 2 f Y) := by
      ext Y
      ring
    rw [hfun]
    exact (expWeightedLinftyNorm_mul_bdd_le hU_bd h2).trans
      (mul_le_mul_of_nonneg_right hMle (expWeightedLinftyNorm_nonneg _ _))
  have ht4 :
      expWeightedLinftyNorm θ (fun Y ↦ ((U_s Y : ℂ) - c) * deriv f Y) ≤
        max 1 M * expWeightedLinftyNorm θ (deriv f) :=
    (expWeightedLinftyNorm_mul_bdd_le hU_bd h1).trans
      (mul_le_mul_of_nonneg_right hMle (expWeightedLinftyNorm_nonneg _ _))
  have ht5 : expWeightedLinftyNorm θ f ≤ max 1 M * expWeightedLinftyNorm θ f := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right h1le (expWeightedLinftyNorm_nonneg θ f)
  simp only [osNorm_apply, rayleighNorm_apply]
  linarith


end

end HydrodynamicStability
