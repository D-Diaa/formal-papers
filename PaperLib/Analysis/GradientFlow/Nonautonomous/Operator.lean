/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GradientFlow.Nonautonomous.Defs
public import PaperLib.Analysis.GradientFlow.Nonautonomous.Pillar

/-!
# Nonautonomous Subdifferential Gradient Flows: Solution Operator and Complete Continuity

Ergonomic solution-operator API for nonautonomous convex subdifferential evolution inclusions
`v'(t) + ∂φ_t(v(t)) ∋ g(t)` on `[0, T]`, proved under standard Lean axioms and building on:

1. `PaperLib.Analysis.GradientFlow.Nonautonomous.Defs`:
   `GradientFlow.yotsutaniExponent`, `GradientFlow.IsYotsutaniPotentialFamily`,
   `GradientFlow.HasCompactSublevelOnBounded`,
   `GradientFlow.IsNonautonomousSubdiffStrongSolution`, full contraction stability and uniqueness
   on `[0, T]`, `L¹` and `L²` a priori energy bounds via `TauCeti.brezis_gronwall_le`, quadratic
   base-case complete continuity on `ℝ`, and sharpness counterexamples on `ℓ²` and `ℝ`.
2. `PaperLib.Analysis.GradientFlow.Nonautonomous.Pillar`: Yotsutani existence
   `GradientFlow.yotsutani_strongSolution_exists`, Guillaume–Syam weak-to-uniform complete
   continuity `GradientFlow.guillaumeSyam_completeContinuity`, and existence-uniqueness
   `GradientFlow.yotsutani_strongSolution_existsUnique`.

## Main declarations

* `GradientFlow.yotsutaniSolution` and `GradientFlow.yotsutaniSolution_def`: canonical strong
  solution `ℝ → H` selected from `GradientFlow.yotsutani_strongSolution_exists`.
* `GradientFlow.isNonautonomousSubdiffStrongSolution_yotsutaniSolution`: verification that
  `GradientFlow.yotsutaniSolution` is a strong solution on `[0, T]`.
* `GradientFlow.yotsutaniSolution_eq_of_isNonautonomousSubdiffStrongSolution`: uniqueness
  identification on `[0, T]` against any other strong solution with the same `(φ, T, g, v₀)`.
* `GradientFlow.yotsutaniSolution_continuousOn`, `GradientFlow.yotsutaniSolution_apply_zero`,
  `GradientFlow.yotsutaniSolution_norm_le_add_sqrt_mul_eLpNorm`,
  `GradientFlow.yotsutaniSolution_congr_ae`: continuity, initial value, `L²` energy estimate, and
  a.e.-forcing invariance.
* `GradientFlow.tendstoUniformlyOn_yotsutaniSolution` and
  `GradientFlow.yotsutaniSolution_lp_tendstoUniformlyOn`: weak-to-uniform complete continuity of
  `GradientFlow.yotsutaniSolution` in `L²(0, T; H)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal InnerProductSpace

namespace GradientFlow

section SolutionOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ} {Z : Set ℝ} {α : ℝ} {φ : ℝ → H → EReal}

/-- Canonical strong solution `ℝ → H` to `v'(t) + ∂φ_t(v(t)) ∋ g(t)` on `[0, T]` with initial
datum `v₀ ∈ closure (dom φ 0)` and forcing `g ∈ L²(0, T; H)`, selected from
`GradientFlow.yotsutani_strongSolution_exists`. -/
@[expose] noncomputable def yotsutaniSolution (hφ : IsYotsutaniPotentialFamily T Z α φ)
    {v₀ : H} (hv₀ : v₀ ∈ closure {x : H | φ 0 x ≠ ⊤})
    {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) : ℝ → H :=
  (yotsutani_strongSolution_exists hφ hv₀ hg).choose

/-- Defining equality for `GradientFlow.yotsutaniSolution`. -/
theorem yotsutaniSolution_def (hφ : IsYotsutaniPotentialFamily T Z α φ)
    {v₀ : H} (hv₀ : v₀ ∈ closure {x : H | φ 0 x ≠ ⊤})
    {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    yotsutaniSolution hφ hv₀ hg = (yotsutani_strongSolution_exists hφ hv₀ hg).choose := rfl

/-- `GradientFlow.yotsutaniSolution` is a strong solution of `(φ, T, g, v₀)`. -/
theorem isNonautonomousSubdiffStrongSolution_yotsutaniSolution
    (hφ : IsYotsutaniPotentialFamily T Z α φ)
    {v₀ : H} (hv₀ : v₀ ∈ closure {x : H | φ 0 x ≠ ⊤})
    {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    IsNonautonomousSubdiffStrongSolution φ T g v₀ (yotsutaniSolution hφ hv₀ hg) :=
  (yotsutani_strongSolution_exists hφ hv₀ hg).choose_spec

/-- Uniqueness identification: any strong solution `w` of `(φ, T, g, v₀)` agrees with
`GradientFlow.yotsutaniSolution hφ hv₀ hg` everywhere on `[0, T]`. -/
theorem yotsutaniSolution_eq_of_isNonautonomousSubdiffStrongSolution
    (hφ : IsYotsutaniPotentialFamily T Z α φ)
    {v₀ : H} (hv₀ : v₀ ∈ closure {x : H | φ 0 x ≠ ⊤})
    {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    {w : ℝ → H} (hw : IsNonautonomousSubdiffStrongSolution φ T g v₀ w) :
    ∀ t ∈ Icc 0 T, yotsutaniSolution hφ hv₀ hg t = w t :=
  (isNonautonomousSubdiffStrongSolution_yotsutaniSolution hφ hv₀ hg).eq_of_eq hw

/-- `GradientFlow.yotsutaniSolution` is continuous on `[0, T]`. -/
theorem yotsutaniSolution_continuousOn
    (hφ : IsYotsutaniPotentialFamily T Z α φ)
    {v₀ : H} (hv₀ : v₀ ∈ closure {x : H | φ 0 x ≠ ⊤})
    {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    ContinuousOn (yotsutaniSolution hφ hv₀ hg) (Icc 0 T) :=
  (isNonautonomousSubdiffStrongSolution_yotsutaniSolution hφ hv₀ hg).continuousOn

/-- `GradientFlow.yotsutaniSolution` satisfies the initial condition `v 0 = v₀`. -/
@[simp]
theorem yotsutaniSolution_apply_zero
    (hφ : IsYotsutaniPotentialFamily T Z α φ)
    {v₀ : H} (hv₀ : v₀ ∈ closure {x : H | φ 0 x ≠ ⊤})
    {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    yotsutaniSolution hφ hv₀ hg 0 = v₀ :=
  (isNonautonomousSubdiffStrongSolution_yotsutaniSolution hφ hv₀ hg).apply_zero

/-- A priori `L²` energy bound for `GradientFlow.yotsutaniSolution` when `0 ∈ ∂φ_t(0)` for almost
every `t ∈ (0, T)`. -/
theorem yotsutaniSolution_norm_le_add_sqrt_mul_eLpNorm
    (hφ : IsYotsutaniPotentialFamily T Z α φ)
    {v₀ : H} (hv₀ : v₀ ∈ closure {x : H | φ 0 x ≠ ⊤})
    {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (hzero : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (0 : H) ∈ subdifferential (innerₗ H) (φ t) 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖yotsutaniSolution hφ hv₀ hg t‖ ≤ ‖v₀‖ + Real.sqrt T * ‖hg.toLp g‖ :=
  (isNonautonomousSubdiffStrongSolution_yotsutaniSolution hφ hv₀ hg).norm_le_add_sqrt_mul_eLpNorm
    hφ.T_pos hzero hg ht

/-- Modifying the forcing `g` on a null subset of `(0, T)` leaves `GradientFlow.yotsutaniSolution`
unchanged on `[0, T]`. -/
theorem yotsutaniSolution_congr_ae
    (hφ : IsYotsutaniPotentialFamily T Z α φ)
    {v₀ : H} (hv₀ : v₀ ∈ closure {x : H | φ 0 x ≠ ⊤})
    {g₁ g₂ : ℝ → H} (hg₁ : MemLp g₁ 2 (volume.restrict (Ioo 0 T)))
    (hg₂ : MemLp g₂ 2 (volume.restrict (Ioo 0 T)))
    (hge : g₁ =ᵐ[volume.restrict (Ioo 0 T)] g₂) :
    ∀ t ∈ Icc 0 T, yotsutaniSolution hφ hv₀ hg₁ t = yotsutaniSolution hφ hv₀ hg₂ t :=
  ((isNonautonomousSubdiffStrongSolution_yotsutaniSolution hφ hv₀ hg₁).congr_ae hge).eq_of_eq
    (isNonautonomousSubdiffStrongSolution_yotsutaniSolution hφ hv₀ hg₂)

/-- **Weak-to-uniform complete continuity of `GradientFlow.yotsutaniSolution`** under
`GradientFlow.HasCompactSublevelOnBounded`: if `gₙ ⇀ g` in `L²(0, T; H)`, then
`yotsutaniSolution hφ hv₀ (hgₙ n)` converges uniformly on `[0, T]` to
`yotsutaniSolution hφ hv₀ hg`. -/
theorem tendstoUniformlyOn_yotsutaniSolution
    (hφ : IsYotsutaniPotentialFamily T Z α φ)
    (hcpt : HasCompactSublevelOnBounded T Z φ)
    {v₀ : H} (hv₀ : v₀ ∈ closure {x : H | φ 0 x ≠ ⊤})
    {gₙ : ℕ → ℝ → H} {g : ℝ → H}
    (hgₙ : ∀ n, MemLp (gₙ n) 2 (volume.restrict (Ioo 0 T)))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo 0 T)))
        ((hgₙ n).toLp (gₙ n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo 0 T))) (hg.toLp g)))) :
    TendstoUniformlyOn (fun n ↦ yotsutaniSolution hφ hv₀ (hgₙ n))
      (yotsutaniSolution hφ hv₀ hg) atTop (Icc 0 T) :=
  guillaumeSyam_completeContinuity hφ hcpt hv₀ hgₙ hg hweak
    (fun n ↦ isNonautonomousSubdiffStrongSolution_yotsutaniSolution hφ hv₀ (hgₙ n))
    (isNonautonomousSubdiffStrongSolution_yotsutaniSolution hφ hv₀ hg)

/-- `Lp`-packaged form of `GradientFlow.tendstoUniformlyOn_yotsutaniSolution` for sequences
`gₙ : ℕ → Lp H 2 (volume.restrict (Ioo 0 T))` converging weakly to `g`. -/
theorem yotsutaniSolution_lp_tendstoUniformlyOn
    (hφ : IsYotsutaniPotentialFamily T Z α φ)
    (hcpt : HasCompactSublevelOnBounded T Z φ)
    {v₀ : H} (hv₀ : v₀ ∈ closure {x : H | φ 0 x ≠ ⊤})
    {gₙ : ℕ → Lp H 2 (volume.restrict (Ioo 0 T))}
    {g : Lp H 2 (volume.restrict (Ioo 0 T))}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo 0 T))) (gₙ n))
      atTop (𝓝 (toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo 0 T))) g))) :
    TendstoUniformlyOn (fun n ↦ yotsutaniSolution hφ hv₀ (Lp.memLp (gₙ n)))
      (yotsutaniSolution hφ hv₀ (Lp.memLp g)) atTop (Icc 0 T) :=
  tendstoUniformlyOn_yotsutaniSolution hφ hcpt hv₀ (fun n ↦ Lp.memLp (gₙ n)) (Lp.memLp g)
    (by simpa only [Lp.toLp_coeFn] using hweak)

end SolutionOperator

end GradientFlow

end
