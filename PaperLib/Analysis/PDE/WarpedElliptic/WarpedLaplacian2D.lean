/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.WarpedElliptic.WarpedLaplacian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Two-Dimensional Classical Warped-Product Semilinear Solutions

Module refining `PaperLib.PDE.IsWarpedSemilinearSolOn` in dimension `N = 2` on `I × ℝ` by enforcing
genuine classical `C²` regularity (`HasDerivAt` for both first and second partial derivatives) in
**both** the radial coordinate `r` and the angular coordinate `θ` along every slice.

Because Lean's totalized `deriv` evaluates to `0` at points of nondifferentiability, enforcing only
radial `HasDerivAt` admits discontinuous angular profiles (such as step functions) when the PDE
reduces to a purely radial equation. `PaperLib.PDE.IsWarpedSemilinearSol2DOn` eliminates this
pathology, bridges cleanly to `PaperLib.PDE.warpedLaplacian2D` and
`PaperLib.PDE.IsWarpedSemilinearSolOn`, automatically extracts global `C²` regularity of the
angular factor `w` from any nontrivial separable solution `u(r, θ) = h(r) w(θ)`, and yields
two-dimensional pseudo-radial separation equivalences with no redundant external angular-regularity
hypothesis.

## Main definitions

- `PaperLib.PDE.IsWarpedSemilinearSol2DOn`, `PaperLib.PDE.IsPseudoRadialSol2DOn`,
  `PaperLib.PDE.IsNonRadialPseudoRadialSol2DOn`.

## Main results

- **2D classical solution predicate**: `PaperLib.PDE.isWarpedSemilinearSol2DOn_def`,
  `PaperLib.PDE.isWarpedSemilinearSol2DOn_iff`, `PaperLib.PDE.isWarpedSemilinearSol2DOn_empty`,
  `PaperLib.PDE.IsWarpedSemilinearSol2DOn.mono`, `PaperLib.PDE.IsWarpedSemilinearSol2DOn.neg`,
  `PaperLib.PDE.IsWarpedSemilinearSol2DOn.toIsWarpedSemilinearSolOn`,
  `PaperLib.PDE.isWarpedSemilinearSol2DOn_iff_isWarpedSemilinearSolOn`,
  `PaperLib.PDE.isWarpedSemilinearSol2DOn_iff_warpedLaplacian2D`.
- **2D pseudo-radial solution bridges**: `PaperLib.PDE.isPseudoRadialSol2DOn_def`,
  `PaperLib.PDE.isPseudoRadialSol2DOn_iff`, `PaperLib.PDE.isNonRadialPseudoRadialSol2DOn_def`,
  `PaperLib.PDE.isNonRadialPseudoRadialSol2DOn_iff`,
  `PaperLib.PDE.isWarpedSemilinearSol2DOn_of_isPseudoRadialOn`,
  `PaperLib.PDE.hasDerivAt_angular_of_isWarpedSemilinearSol2DOn`,
  `PaperLib.PDE.isWarpedSemilinearSol2DOn_iff_of_isPseudoRadialOn`,
  `PaperLib.PDE.exists_nonRadialPseudoRadialSol2DOn_iff`,
  `PaperLib.PDE.exists_nonRadialPseudoRadialSol2DOn_mode_iff`.
- **Zero solution & angular anti-vacuity**: `PaperLib.PDE.isWarpedSemilinearSol2DOn_zero`,
  `PaperLib.PDE.angular_step_not_isWarpedSemilinearSol2DOn`.

## References

- J. Jost, *Riemannian Geometry and Geometric Analysis*, Springer, 2017.
  DOI: `10.1007/978-3-319-61860-9`.
- A. L. Besse, *Einstein Manifolds*, Springer, 1987. DOI: `10.1007/978-3-540-74311-8`.
- J. M. Lee, *Introduction to Riemannian Manifolds*, Springer, 2018.
  DOI: `10.1007/978-3-319-91755-9`.
- E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, AMS, 2000.
  DOI: `10.1090/cln/005`.
- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001. DOI: `10.1007/978-3-642-61798-0`.
-/

public section

namespace PaperLib.PDE

open Filter Set Topology

/-! ### 1. Two-Dimensional Classical Solution Predicate -/

section Classical2D

/-- Genuine classical `C²` solution predicate for the two-dimensional warped-product semilinear
elliptic equation `Δ^g_{LB} u = ε u |u|^{q-1}` on `I × ℝ`, enforcing `HasDerivAt` for both first
and second partial derivatives in both the radial variable `r` and the angular variable `θ` along
every slice. -/
def IsWarpedSemilinearSol2DOn (I : Set ℝ) (a b : ℝ → ℝ) (ε q : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ r ∈ I, ∀ θ : ℝ,
    HasDerivAt (fun s ↦ u (s, θ)) (deriv (fun s ↦ u (s, θ)) r) r ∧
      HasDerivAt (deriv (fun s ↦ u (s, θ))) (deriv (deriv (fun s ↦ u (s, θ))) r) r ∧
      HasDerivAt (fun φ ↦ u (r, φ)) (deriv (fun φ ↦ u (r, φ)) θ) θ ∧
      HasDerivAt (deriv (fun φ ↦ u (r, φ))) (deriv (deriv (fun φ ↦ u (r, φ))) θ) θ ∧
      warpedLaplacianLB 2 a b (fun f φ ↦ deriv (deriv f) φ) u (r, θ) =
        ε * ODE.signedPow q (u (r, θ))

theorem isWarpedSemilinearSol2DOn_def (I : Set ℝ) (a b : ℝ → ℝ) (ε q : ℝ) (u : ℝ × ℝ → ℝ) :
    IsWarpedSemilinearSol2DOn I a b ε q u =
      (∀ r ∈ I, ∀ θ : ℝ,
        HasDerivAt (fun s ↦ u (s, θ)) (deriv (fun s ↦ u (s, θ)) r) r ∧
          HasDerivAt (deriv (fun s ↦ u (s, θ))) (deriv (deriv (fun s ↦ u (s, θ))) r) r ∧
          HasDerivAt (fun φ ↦ u (r, φ)) (deriv (fun φ ↦ u (r, φ)) θ) θ ∧
          HasDerivAt (deriv (fun φ ↦ u (r, φ))) (deriv (deriv (fun φ ↦ u (r, φ))) θ) θ ∧
          warpedLaplacianLB 2 a b (fun f φ ↦ deriv (deriv f) φ) u (r, θ) =
            ε * ODE.signedPow q (u (r, θ))) := by rfl

@[grind =]
theorem isWarpedSemilinearSol2DOn_iff {I : Set ℝ} {a b : ℝ → ℝ} {ε q : ℝ} {u : ℝ × ℝ → ℝ} :
    IsWarpedSemilinearSol2DOn I a b ε q u ↔
      ∀ r ∈ I, ∀ θ : ℝ,
        HasDerivAt (fun s ↦ u (s, θ)) (deriv (fun s ↦ u (s, θ)) r) r ∧
          HasDerivAt (deriv (fun s ↦ u (s, θ))) (deriv (deriv (fun s ↦ u (s, θ))) r) r ∧
          HasDerivAt (fun φ ↦ u (r, φ)) (deriv (fun φ ↦ u (r, φ)) θ) θ ∧
          HasDerivAt (deriv (fun φ ↦ u (r, φ))) (deriv (deriv (fun φ ↦ u (r, φ))) θ) θ ∧
          warpedLaplacianLB 2 a b (fun f φ ↦ deriv (deriv f) φ) u (r, θ) =
            ε * ODE.signedPow q (u (r, θ)) := Iff.rfl

@[simp]
theorem isWarpedSemilinearSol2DOn_empty (a b : ℝ → ℝ) (ε q : ℝ) (u : ℝ × ℝ → ℝ) :
    IsWarpedSemilinearSol2DOn ∅ a b ε q u := fun _ hr ↦ hr.elim

theorem IsWarpedSemilinearSol2DOn.mono {I J : Set ℝ} (hJI : J ⊆ I) {a b : ℝ → ℝ} {ε q : ℝ}
    {u : ℝ × ℝ → ℝ} (hsol : IsWarpedSemilinearSol2DOn I a b ε q u) :
    IsWarpedSemilinearSol2DOn J a b ε q u := fun r hr ↦ hsol r (hJI hr)

/-- Every 2D classical solution satisfies the general `N = 2` warped semilinear solution
predicate. -/
theorem IsWarpedSemilinearSol2DOn.toIsWarpedSemilinearSolOn {I : Set ℝ} {a b : ℝ → ℝ} {ε q : ℝ}
    {u : ℝ × ℝ → ℝ} (hsol : IsWarpedSemilinearSol2DOn I a b ε q u) :
    IsWarpedSemilinearSolOn I 2 a b (fun f φ ↦ deriv (deriv f) φ) ε q u :=
  isWarpedSemilinearSolOn_iff.mpr fun r hr θ ↦
    ⟨(hsol r hr θ).1, (hsol r hr θ).2.1, (hsol r hr θ).2.2.2.2⟩

/-- Equivalence between `PaperLib.PDE.IsWarpedSemilinearSol2DOn` and
`PaperLib.PDE.IsWarpedSemilinearSolOn` at `N = 2` augmented with angular `HasDerivAt` regularity for
both first and second derivatives. -/
theorem isWarpedSemilinearSol2DOn_iff_isWarpedSemilinearSolOn {I : Set ℝ} {a b : ℝ → ℝ} {ε q : ℝ}
    {u : ℝ × ℝ → ℝ} :
    IsWarpedSemilinearSol2DOn I a b ε q u ↔
      IsWarpedSemilinearSolOn I 2 a b (fun f φ ↦ deriv (deriv f) φ) ε q u ∧
        ∀ r ∈ I, ∀ θ : ℝ,
          HasDerivAt (fun φ ↦ u (r, φ)) (deriv (fun φ ↦ u (r, φ)) θ) θ ∧
            HasDerivAt (deriv (fun φ ↦ u (r, φ))) (deriv (deriv (fun φ ↦ u (r, φ))) θ) θ :=
  ⟨fun h ↦ ⟨h.toIsWarpedSemilinearSolOn, fun r hr θ ↦ ⟨(h r hr θ).2.2.1, (h r hr θ).2.2.2.1⟩⟩,
    fun ⟨hsol, hang⟩ r hr θ ↦
      let hs := isWarpedSemilinearSolOn_iff.mp hsol r hr θ
      ⟨hs.1, hs.2.1, (hang r hr θ).1, (hang r hr θ).2, hs.2.2⟩⟩

/-- Oddness symmetry: if `u` is a 2D classical solution of `Δ^g_{LB} u = ε u |u|^{q-1}`, then `-u`
is also a 2D classical solution. -/
theorem IsWarpedSemilinearSol2DOn.neg {I : Set ℝ} {a b : ℝ → ℝ} {ε q : ℝ} {u : ℝ × ℝ → ℝ}
    (hsol : IsWarpedSemilinearSol2DOn I a b ε q u) :
    IsWarpedSemilinearSol2DOn I a b ε q (fun p ↦ -u p) := by
  have hlap_neg : ∀ (f : ℝ → ℝ) (θ : ℝ),
      deriv (deriv (fun τ ↦ -f τ)) θ = -deriv (deriv f) θ := fun f θ ↦ by
    rw [show deriv (fun τ ↦ -f τ) = fun τ ↦ -deriv f τ from funext fun _ ↦ deriv.fun_neg]
    exact deriv.fun_neg
  rw [isWarpedSemilinearSol2DOn_iff_isWarpedSemilinearSolOn]
  refine ⟨hsol.toIsWarpedSemilinearSolOn.neg hlap_neg, fun r hr θ ↦ ?_⟩
  obtain ⟨_, _, hθ1, hθ2, _⟩ := hsol r hr θ
  have hdn : deriv (fun φ ↦ -u (r, φ)) = fun φ ↦ -deriv (fun τ ↦ u (r, τ)) φ :=
    funext fun _ ↦ deriv.fun_neg
  have h1 := hθ1.neg
  have h2 := hθ2.neg
  exact ⟨by rwa [← h1.deriv] at h1, by rw [hdn]; rwa [← h2.deriv] at h2⟩

/-- Direct coordinate characterization of `PaperLib.PDE.IsWarpedSemilinearSol2DOn` in terms of
`PaperLib.PDE.warpedLaplacian2D` whenever `IsWarpedMetricOn I a b` holds. -/
theorem isWarpedSemilinearSol2DOn_iff_warpedLaplacian2D {I : Set ℝ} {a b : ℝ → ℝ}
    (hg : IsWarpedMetricOn I a b) {ε q : ℝ} {u : ℝ × ℝ → ℝ} :
    IsWarpedSemilinearSol2DOn I a b ε q u ↔
      ∀ r ∈ I, ∀ θ : ℝ,
        HasDerivAt (fun s ↦ u (s, θ)) (deriv (fun s ↦ u (s, θ)) r) r ∧
          HasDerivAt (deriv (fun s ↦ u (s, θ))) (deriv (deriv (fun s ↦ u (s, θ))) r) r ∧
          HasDerivAt (fun φ ↦ u (r, φ)) (deriv (fun φ ↦ u (r, φ)) θ) θ ∧
          HasDerivAt (deriv (fun φ ↦ u (r, φ))) (deriv (deriv (fun φ ↦ u (r, φ))) θ) θ ∧
          warpedLaplacian2D a b u (r, θ) = ε * ODE.signedPow q (u (r, θ)) :=
  forall₂_congr fun r hr ↦ forall_congr' fun θ ↦ by
    rw [warpedLaplacianLB_two_eq_warpedLaplacian2D u (r, θ) (hg.ne_zero_a hr) (hg.ne_zero_b hr)
      (hg.differentiableAt_a hr) (hg.differentiableAt_b hr)]

end Classical2D

/-! ### 2. Separable and Pseudo-Radial Bridges in Dimension Two -/

section PseudoRadial2D

/-- Classical 2D pseudo-radial (separable) solution predicate on `I × ℝ`, enforcing `C²` regularity
in both `r` and `θ`. -/
def IsPseudoRadialSol2DOn (I : Set ℝ) (a b : ℝ → ℝ) (ε q : ℝ) (u : ℝ × ℝ → ℝ)
    (h w : ℝ → ℝ) : Prop :=
  IsPseudoRadialOn I u h w ∧ IsWarpedSemilinearSol2DOn I a b ε q u

theorem isPseudoRadialSol2DOn_def (I : Set ℝ) (a b : ℝ → ℝ) (ε q : ℝ) (u : ℝ × ℝ → ℝ)
    (h w : ℝ → ℝ) :
    IsPseudoRadialSol2DOn I a b ε q u h w =
      (IsPseudoRadialOn I u h w ∧ IsWarpedSemilinearSol2DOn I a b ε q u) := by rfl

@[grind =]
theorem isPseudoRadialSol2DOn_iff {I : Set ℝ} {a b : ℝ → ℝ} {ε q : ℝ} {u : ℝ × ℝ → ℝ}
    {h w : ℝ → ℝ} :
    IsPseudoRadialSol2DOn I a b ε q u h w ↔
      IsPseudoRadialOn I u h w ∧ IsWarpedSemilinearSol2DOn I a b ε q u := Iff.rfl

/-- Classical 2D non-radial pseudo-radial solution predicate on `I × ℝ`, enforcing `C²` regularity
in both `r` and `θ`. -/
def IsNonRadialPseudoRadialSol2DOn (I : Set ℝ) (a b : ℝ → ℝ) (ε q : ℝ) (u : ℝ × ℝ → ℝ)
    (h w : ℝ → ℝ) : Prop :=
  IsNonRadialPseudoRadialOn I u h w ∧ IsWarpedSemilinearSol2DOn I a b ε q u

theorem isNonRadialPseudoRadialSol2DOn_def (I : Set ℝ) (a b : ℝ → ℝ) (ε q : ℝ) (u : ℝ × ℝ → ℝ)
    (h w : ℝ → ℝ) :
    IsNonRadialPseudoRadialSol2DOn I a b ε q u h w =
      (IsNonRadialPseudoRadialOn I u h w ∧ IsWarpedSemilinearSol2DOn I a b ε q u) := by rfl

@[grind =]
theorem isNonRadialPseudoRadialSol2DOn_iff {I : Set ℝ} {a b : ℝ → ℝ} {ε q : ℝ} {u : ℝ × ℝ → ℝ}
    {h w : ℝ → ℝ} :
    IsNonRadialPseudoRadialSol2DOn I a b ε q u h w ↔
      IsNonRadialPseudoRadialOn I u h w ∧ IsWarpedSemilinearSol2DOn I a b ε q u := Iff.rfl

theorem IsPseudoRadialSol2DOn.toIsPseudoRadialSolOn {I : Set ℝ} {a b : ℝ → ℝ} {ε q : ℝ}
    {u : ℝ × ℝ → ℝ} {h w : ℝ → ℝ} (hsol : IsPseudoRadialSol2DOn I a b ε q u h w) :
    IsPseudoRadialSolOn I 2 a b (fun f φ ↦ deriv (deriv f) φ) ε q u h w :=
  isPseudoRadialSolOn_iff.mpr ⟨hsol.1, hsol.2.toIsWarpedSemilinearSolOn⟩

theorem IsNonRadialPseudoRadialSol2DOn.toIsNonRadialPseudoRadialSolOn {I : Set ℝ} {a b : ℝ → ℝ}
    {ε q : ℝ} {u : ℝ × ℝ → ℝ} {h w : ℝ → ℝ}
    (hsol : IsNonRadialPseudoRadialSol2DOn I a b ε q u h w) :
    IsNonRadialPseudoRadialSolOn I 2 a b (fun f φ ↦ deriv (deriv f) φ) ε q u h w :=
  isNonRadialPseudoRadialSolOn_iff.mpr ⟨hsol.1, hsol.2.toIsWarpedSemilinearSolOn⟩

/-- If `u(r, θ) = h(r) w(θ)` on `I` solves the general `N = 2` warped semilinear equation and `w`
is globally twice differentiable (`HasDerivAt`), then `u` is a genuine 2D classical solution. -/
theorem isWarpedSemilinearSol2DOn_of_isPseudoRadialOn {I : Set ℝ} {a b : ℝ → ℝ} {ε q : ℝ}
    {u : ℝ × ℝ → ℝ} {h w : ℝ → ℝ} (hpr : IsPseudoRadialOn I u h w)
    (hw_c2 : ∀ θ : ℝ, HasDerivAt w (deriv w θ) θ ∧ HasDerivAt (deriv w) (deriv (deriv w) θ) θ)
    (hsol : IsWarpedSemilinearSolOn I 2 a b (fun f φ ↦ deriv (deriv f) φ) ε q u) :
    IsWarpedSemilinearSol2DOn I a b ε q u := by
  rw [isWarpedSemilinearSol2DOn_iff_isWarpedSemilinearSolOn]
  refine ⟨hsol, fun r hr θ ↦ ?_⟩
  have hslice : (fun φ ↦ u (r, φ)) = fun φ ↦ h r * w φ :=
    funext fun φ ↦ isPseudoRadialOn_iff.mp hpr r hr φ
  have hdm : deriv (fun φ ↦ h r * w φ) = fun φ ↦ h r * deriv w φ :=
    funext fun _ ↦ deriv_const_mul_field (h r)
  rw [hslice, hdm]
  have hd1 := (hw_c2 θ).1.const_mul (h r)
  have hd2 := (hw_c2 θ).2.const_mul (h r)
  exact ⟨hd1, by rwa [← hd2.deriv] at hd2⟩

/-- Automatic angular regularity extraction: if `u(r, θ) = h(r) w(θ)` on `I` satisfies
`PaperLib.PDE.IsWarpedSemilinearSol2DOn` and `h r₀ ≠ 0` for some `r₀ ∈ I`, then `w` is automatically
globally twice differentiable (`HasDerivAt`) on `ℝ`. -/
theorem hasDerivAt_angular_of_isWarpedSemilinearSol2DOn {I : Set ℝ} {a b : ℝ → ℝ} {ε q : ℝ}
    {u : ℝ × ℝ → ℝ} {h w : ℝ → ℝ} (hpr : IsPseudoRadialOn I u h w)
    (hh_nz : ∃ r₀ ∈ I, h r₀ ≠ 0) (hsol : IsWarpedSemilinearSol2DOn I a b ε q u) (θ : ℝ) :
    HasDerivAt w (deriv w θ) θ ∧ HasDerivAt (deriv w) (deriv (deriv w) θ) θ := by
  obtain ⟨r₀, hr₀, hhr₀⟩ := hh_nz
  obtain ⟨_, _, hθ1, hθ2, _⟩ := hsol r₀ hr₀ θ
  have hw_eq : w = fun φ ↦ (h r₀)⁻¹ * u (r₀, φ) :=
    funext fun φ ↦ by rw [isPseudoRadialOn_iff.mp hpr r₀ hr₀ φ, inv_mul_cancel_left₀ hhr₀]
  have hdw_eq : deriv w = fun φ ↦ (h r₀)⁻¹ * deriv (fun τ ↦ u (r₀, τ)) φ := by
    rw [hw_eq]; exact funext fun _ ↦ deriv_const_mul_field (h r₀)⁻¹
  have hd1 := hθ1.const_mul (h r₀)⁻¹
  have hd2 := hθ2.const_mul (h r₀)⁻¹
  refine ⟨?_, ?_⟩
  · rw [hw_eq]; rwa [← hd1.deriv] at hd1
  · rw [hdw_eq]; rwa [← hd2.deriv] at hd2

/-- Equivalence between `PaperLib.PDE.IsWarpedSemilinearSol2DOn` and
`PaperLib.PDE.IsWarpedSemilinearSolOn` at `N = 2` for a separable function `u(r, θ) = h(r) w(θ)`
with globally `C²` angular factor `w`. -/
theorem isWarpedSemilinearSol2DOn_iff_of_isPseudoRadialOn {I : Set ℝ} {a b : ℝ → ℝ} {ε q : ℝ}
    {u : ℝ × ℝ → ℝ} {h w : ℝ → ℝ} (hpr : IsPseudoRadialOn I u h w)
    (hw_c2 : ∀ θ : ℝ, HasDerivAt w (deriv w θ) θ ∧ HasDerivAt (deriv w) (deriv (deriv w) θ) θ) :
    IsWarpedSemilinearSol2DOn I a b ε q u ↔
      IsWarpedSemilinearSolOn I 2 a b (fun f φ ↦ deriv (deriv f) φ) ε q u :=
  ⟨IsWarpedSemilinearSol2DOn.toIsWarpedSemilinearSolOn,
    isWarpedSemilinearSol2DOn_of_isPseudoRadialOn hpr hw_c2⟩

/-- **Two-dimensional (`N = 2`) pseudo-radial separation equivalence for genuine `C²` solutions**:
no separate angular-regularity hypothesis on `w` is needed on the left-hand side because
`PaperLib.PDE.IsNonRadialPseudoRadialSol2DOn` enforces `HasDerivAt` in both `r` and `θ`. -/
theorem exists_nonRadialPseudoRadialSol2DOn_iff
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    {a b : ℝ → ℝ} (hg : IsWarpedMetricOn I a b) {ε q : ℝ} (hε : ε ≠ 0) (hq : q ≠ 1) :
    (∃ (u : ℝ × ℝ → ℝ) (h w : ℝ → ℝ), Function.Periodic w (2 * Real.pi) ∧
      IsNonRadialPseudoRadialSol2DOn I a b ε q u h w) ↔
      ∃ μ : ℝ, SatisfiesWarpedMetricCondition2DOn I a b q μ ∧
        ∃ w : ℝ → ℝ, Function.Periodic w (2 * Real.pi) ∧
          (∃ θ₁ θ₂ : ℝ, w θ₁ ≠ w θ₂) ∧ ODE.IsAngularODESol μ ε q w := by
  rw [← exists_nonRadialPseudoRadialSolOn_two_iff hI_open hI_conn hI_ne hg hε hq]
  constructor
  · rintro ⟨u, h, w, hw_per, hsol⟩
    obtain ⟨hpr, hh_nz, _⟩ := isNonRadialPseudoRadialOn_iff_exists.mp hsol.1
    exact ⟨u, h, w, hw_per,
      hasDerivAt_angular_of_isWarpedSemilinearSol2DOn hpr hh_nz hsol.2,
      hsol.toIsNonRadialPseudoRadialSolOn⟩
  · rintro ⟨u, h, w, hw_per, hw_c2, hsol⟩
    obtain ⟨hnr, hsol'⟩ := isNonRadialPseudoRadialSolOn_iff.mp hsol
    exact ⟨u, h, w, hw_per, hnr,
      isWarpedSemilinearSol2DOn_of_isPseudoRadialOn
        (isNonRadialPseudoRadialOn_iff.mp hnr).1 hw_c2 hsol'⟩

/-- **Mode-`k` two-dimensional pseudo-radial separation equivalence for genuine `C²` solutions**:
preserves the exact least positive period `2π / k` without any separate angular-regularity
assumption on `w`. -/
theorem exists_nonRadialPseudoRadialSol2DOn_mode_iff
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    {a b : ℝ → ℝ} (hg : IsWarpedMetricOn I a b) {ε q : ℝ} (hε : ε ≠ 0) (hq : q ≠ 1) (k : ℕ) :
    (∃ (u : ℝ × ℝ → ℝ) (h w : ℝ → ℝ), IsPeriodicMode k w ∧
      IsNonRadialPseudoRadialSol2DOn I a b ε q u h w) ↔
      ∃ μ : ℝ, SatisfiesWarpedMetricCondition2DOn I a b q μ ∧
        ∃ w : ℝ → ℝ, IsPeriodicMode k w ∧ ODE.IsAngularODESol μ ε q w := by
  rw [← exists_nonRadialPseudoRadialSolOn_mode_iff hI_open hI_conn hI_ne hg hε hq k]
  constructor
  · rintro ⟨u, h, w, hw_mode, hsol⟩
    obtain ⟨hpr, hh_nz, _⟩ := isNonRadialPseudoRadialOn_iff_exists.mp hsol.1
    exact ⟨u, h, w, hw_mode,
      hasDerivAt_angular_of_isWarpedSemilinearSol2DOn hpr hh_nz hsol.2,
      hsol.toIsNonRadialPseudoRadialSolOn⟩
  · rintro ⟨u, h, w, hw_mode, hw_c2, hsol⟩
    obtain ⟨hnr, hsol'⟩ := isNonRadialPseudoRadialSolOn_iff.mp hsol
    exact ⟨u, h, w, hw_mode, hnr,
      isWarpedSemilinearSol2DOn_of_isPseudoRadialOn
        (isNonRadialPseudoRadialOn_iff.mp hnr).1 hw_c2 hsol'⟩

end PseudoRadial2D

/-! ### 3. Non-Vacuity and Angular Anti-Vacuity Witnesses -/

section Witnesses

/-- The identically zero function is a classical 2D warped semilinear solution for any metric and
parameters. -/
theorem isWarpedSemilinearSol2DOn_zero (I : Set ℝ) (a b : ℝ → ℝ) (ε q : ℝ) :
    IsWarpedSemilinearSol2DOn I a b ε q (fun _ ↦ 0) := fun r _ θ ↦ by
  have hconst : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
  have hd0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (deriv (fun _ : ℝ ↦ (0 : ℝ)) r) r := by
    rw [hconst]; exact hasDerivAt_const r 0
  have hd0' : HasDerivAt (deriv (fun _ : ℝ ↦ (0 : ℝ)))
      (deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) r) r := by
    rw [hconst, deriv_const]; exact hasDerivAt_const r 0
  have hθ0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (deriv (fun _ : ℝ ↦ (0 : ℝ)) θ) θ := by
    rw [hconst]; exact hasDerivAt_const θ 0
  have hθ0' : HasDerivAt (deriv (fun _ : ℝ ↦ (0 : ℝ)))
      (deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) θ) θ := by
    rw [hconst, deriv_const]; exact hasDerivAt_const θ 0
  refine ⟨hd0, hd0', hθ0, hθ0', ?_⟩
  rw [warpedLaplacianLB_apply, warpedRadialLBOp_apply]
  dsimp only
  rw [hconst, deriv_const, ODE.signedPow_zero]
  simp only [deriv_const, mul_zero, add_zero]

/-- Positive and negative witnesses for `PaperLib.PDE.IsWarpedSemilinearSol2DOn`:
1. The nonzero radial solution `u(r, θ) = r⁻¹` solves `Δ u = u |u|²` classically in 2D on
   `(0, ∞) × ℝ`.
2. The constant function `u ≡ 1` fails `PaperLib.PDE.IsWarpedSemilinearSol2DOn` for
   `Δ u = u |u|²`. -/
private theorem exists_isWarpedSemilinearSol2DOn_witnesses :
    IsPseudoRadialSol2DOn (Set.Ioi 0) (fun _ ↦ 1) id 1 3
        (fun p : ℝ × ℝ ↦ warpedRadialProfile id 3 p.1 * 1) (warpedRadialProfile id 3) (fun _ ↦ 1) ∧
      ¬ IsWarpedSemilinearSol2DOn (Set.Ioi 0) (fun _ ↦ 1) id 1 3 (fun _ : ℝ × ℝ ↦ 1) := by
  have hg : IsWarpedMetricOn (Set.Ioi 0) (fun _ ↦ 1) id :=
    isWarpedMetricOn_iff.mpr fun r hr ↦ ⟨zero_lt_one, hr,
      by have hd := hasDerivAt_const r (1 : ℝ); rwa [← hd.deriv] at hd,
      by have hd := hasDerivAt_id r; rwa [← hd.deriv] at hd⟩
  have hmc : SatisfiesWarpedMetricConditionOn (Set.Ioi 0) 2 (fun _ ↦ 1) id 3 1 :=
    (satisfiesWarpedMetricConditionOn_two_iff isOpen_Ioi hg (by norm_num)).mpr <|
      (satisfiesWarpedMetricCondition2DOn_euclideanPlane_iff ⟨1, zero_lt_one⟩ (fun _ h ↦ h)
        (by norm_num)).mpr (by norm_num)
  have hsol1 : IsWarpedSemilinearSolOn (Set.Ioi 0) 2 (fun _ ↦ 1) id
      (fun f θ ↦ deriv (deriv f) θ) 1 3
      (fun p : ℝ × ℝ ↦ warpedRadialProfile id 3 p.1 * 1) :=
    isWarpedSemilinearSolOn_iff.mpr fun r hr θ ↦ by
      obtain ⟨hd1, hd2, hrad⟩ := isWarpedMetricOn_iff.mp hg |> fun _ ↦
        (satisfiesWarpedMetricConditionOn_iff.mp hmc) r hr
      have h1 : (fun s ↦ warpedRadialProfile id 3 s * (1 : ℝ)) = warpedRadialProfile id 3 :=
        funext fun s ↦ mul_one _
      refine ⟨by rw [h1]; exact hd1, by rw [h1]; exact hd2, ?_⟩
      rw [warpedLaplacianLB_apply, h1, hrad]
      have hlap0 : deriv (deriv (fun _ : ℝ ↦ warpedRadialProfile id 3 r * 1)) θ = 0 := by
        rw [show deriv (fun _ : ℝ ↦ warpedRadialProfile id 3 r * 1) = fun _ ↦ 0 from
          funext fun _ ↦ deriv_const _ _, deriv_const]
      dsimp only
      rw [hlap0, add_zero, one_mul, mul_one,
        inv_sq_mul_warpedRadialProfile (b := id) hr (by norm_num), one_mul]
  have h1c2 : ∀ θ : ℝ, HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) (deriv (fun _ : ℝ ↦ (1 : ℝ)) θ) θ ∧
      HasDerivAt (deriv (fun _ : ℝ ↦ (1 : ℝ))) (deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) θ) θ :=
    fun θ ↦ by
      have hd1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
      exact ⟨by rw [hd1]; exact hasDerivAt_const θ 1,
        by rw [hd1, deriv_const]; exact hasDerivAt_const θ 0⟩
  have hpr : IsPseudoRadialOn (Set.Ioi 0)
      (fun p : ℝ × ℝ ↦ warpedRadialProfile id 3 p.1 * 1) (warpedRadialProfile id 3) (fun _ ↦ 1) :=
    isPseudoRadialOn_mul (Set.Ioi 0) (warpedRadialProfile id 3) (fun _ ↦ 1)
  refine ⟨⟨hpr, isWarpedSemilinearSol2DOn_of_isPseudoRadialOn hpr h1c2 hsol1⟩, fun h ↦ ?_⟩
  have hpde := (isWarpedSemilinearSolOn_iff.mp h.toIsWarpedSemilinearSolOn 1 zero_lt_one 0).2.2
  rw [warpedLaplacianLB_apply, warpedRadialLBOp_apply,
    show deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _,
    deriv_const, ODE.signedPow_one_right] at hpde
  norm_num at hpde

/-- **Angular anti-vacuity witness**: for any radial profile `h` that does not vanish identically
on `I`, the angular step function `u(r, θ) = h(r) * (if 0 ≤ θ then 1 else 0)` is rejected by
`PaperLib.PDE.IsWarpedSemilinearSol2DOn` for every metric `(a, b)` and every `(ε, q)`, even when
`h` solves the radial equation (where `PaperLib.PDE.IsWarpedSemilinearSolOn` alone would accept the
discontinuous angular step at `θ = 0` via totalized `deriv`). -/
theorem angular_step_not_isWarpedSemilinearSol2DOn {I : Set ℝ} {a b h : ℝ → ℝ} {ε q : ℝ}
    (hh_nz : ∃ r₀ ∈ I, h r₀ ≠ 0) :
    ¬ IsWarpedSemilinearSol2DOn I a b ε q
      (fun p : ℝ × ℝ ↦ h p.1 * (if 0 ≤ p.2 then (1 : ℝ) else 0)) := by
  intro hsol
  have hw_c2 := hasDerivAt_angular_of_isWarpedSemilinearSol2DOn
    (isPseudoRadialOn_mul I h (fun θ ↦ if 0 ≤ θ then (1 : ℝ) else 0)) hh_nz hsol 0
  have hcont : ContinuousAt (fun θ : ℝ ↦ if 0 ≤ θ then (1 : ℝ) else 0) 0 := hw_c2.1.continuousAt
  have ht1 : Tendsto (fun θ : ℝ ↦ if 0 ≤ θ then (1 : ℝ) else 0) (𝓝[<] (0 : ℝ)) (𝓝 1) := by
    simpa only [le_refl, ↓reduceIte] using
      hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ)))
  have ht0 : Tendsto (fun θ : ℝ ↦ if 0 ≤ θ then (1 : ℝ) else 0) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ < 0)
      simp [not_le.mpr hθ]
  exact one_ne_zero (tendsto_nhds_unique ht1 ht0)

end Witnesses

end PaperLib.PDE
