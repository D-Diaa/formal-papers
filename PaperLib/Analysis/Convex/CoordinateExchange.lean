/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.EuclideanHessian
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

import PaperLib.LinearAlgebra.Matrix.SylvesterFinTwo
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Coordinate Exchange Transformations, Convexity Equivalences, and Hessian Congruence

Coordinate-exchange diffeomorphisms replacing the first coordinate `u 0` of
`u ∈ EuclideanSpace ℝ (Fin (n + 1))` by `w 0 = φ u` on an open convex domain `D`, together with
inverse regularity, first-order convexity/concavity equivalences, and second-order Hessian
congruence:

1. **Exchange coordinates and inverse**: `PaperLib.Convex.exchangeCoord`,
   `PaperLib.Convex.exchangeInvCoord`, `PaperLib.Convex.exchangeTransform`, global injectivity
   along strictly monotone first-coordinate slices, and bijection laws.
2. **Inverse regularity and first derivatives**: openness of `exchangeCoord φ '' D`, $C^k$
   smoothness of `exchangeInvCoord` and `exchangeTransform`, and exact Fréchet derivative /
   gradient formulas.
3. **First-order convexity and concavity equivalences**: for $C^1$ `φ` with `∂_{u₀} φ < 0` on
   `D`, preservation and local-to-global reflection of `ConvexOn`, `StrictConvexOn`, `ConcaveOn`,
   and `StrictConcaveOn`, switched equivalences when `∂_{u₀} φ > 0`, and
   `PaperLib.Convex.not_convex_exchangeCoord_image`.
4. **Second-order Hessian congruence**: `PaperLib.Convex.exchangeCongruenceMat`,
   `PaperLib.Convex.sndFDeriv_exchangeTransform_comp`,
   `PaperLib.Convex.hessianMat_exchangeTransform_congruence`, and equivalences for
   `IsPosConvexOn`, `IsNegConcaveOn`, `IsPosSemidefHessianOn`, and `IsNegSemidefHessianOn` under
   both sign conditions.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace Matrix ContDiff

namespace PaperLib

namespace Convex

section DefinitionsAndInjectivity

variable {n : ℕ}

/-- First-coordinate exchange map `u ↦ (φ u, u 1, ..., u n)` on
`EuclideanSpace ℝ (Fin (n + 1))`. -/
noncomputable def exchangeCoord (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cases (φ u) (fun i : Fin n ↦ u.ofLp i.succ))

theorem exchangeCoord_def (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    exchangeCoord φ = fun u ↦ WithLp.toLp 2 (Fin.cases (φ u) (fun i : Fin n ↦ u.ofLp i.succ)) := by
  ext u j; rw [exchangeCoord]

@[simp, grind =] theorem exchangeCoord_apply (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) :
    exchangeCoord φ u = WithLp.toLp 2 (Fin.cases (φ u) (fun i : Fin n ↦ u.ofLp i.succ)) := by
  rw [exchangeCoord]

/-- Zero-th coordinate of `exchangeCoord φ u`. -/
theorem exchangeCoord_ofLp_zero (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) : (exchangeCoord φ u).ofLp 0 = φ u := by simp

/-- Tail coordinates `(i.succ)` of `exchangeCoord φ u`. -/
theorem exchangeCoord_ofLp_succ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    (exchangeCoord φ u).ofLp i.succ = u.ofLp i.succ := by simp

/-- Partial inverse of `exchangeCoord φ` on `D`. -/
noncomputable def exchangeInvCoord (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
  Function.invFunOn (exchangeCoord φ) D

theorem exchangeInvCoord_def (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    exchangeInvCoord φ D = Function.invFunOn (exchangeCoord φ) D := by rw [exchangeInvCoord]

@[simp, grind =] theorem exchangeInvCoord_apply (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin (n + 1)))) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    exchangeInvCoord φ D w = Function.invFunOn (exchangeCoord φ) D w := by rw [exchangeInvCoord]

/-- Coordinate-exchange transform `ψ(w) = u₀(w)` recovering the first coordinate of the inverse
of `exchangeCoord φ` on `D`. -/
noncomputable def exchangeTransform (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin (n + 1)))) (w : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (exchangeInvCoord φ D w).ofLp 0

theorem exchangeTransform_def (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    exchangeTransform φ D = fun w ↦ (exchangeInvCoord φ D w).ofLp 0 := by
  ext w; rw [exchangeTransform]

@[simp, grind =] theorem exchangeTransform_apply (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin (n + 1)))) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    exchangeTransform φ D w = (exchangeInvCoord φ D w).ofLp 0 := by rw [exchangeTransform]

private lemma eq_add_smul_single_zero {u v : EuclideanSpace ℝ (Fin (n + 1))}
    (htail : ∀ i : Fin n, u.ofLp i.succ = v.ofLp i.succ) :
    u = v + (u.ofLp 0 - v.ofLp 0) • EuclideanSpace.single 0 (1 : ℝ) := by
  ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      PiLp.ofLp_single, Pi.single_eq_same]; ring
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      PiLp.ofLp_single, Pi.single_eq_of_ne (Fin.succ_ne_zero i), mul_zero, add_zero]
    exact htail i

private lemma slice_convex {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hD_conv : Convex ℝ D)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    Convex ℝ ((fun t : ℝ ↦ v + t • EuclideanSpace.single 0 (1 : ℝ)) ⁻¹' D) := by
  intro s hs t ht a b ha hb hab
  change v + (a * s + b * t) • EuclideanSpace.single 0 (1 : ℝ) ∈ D
  rw [show v + (a * s + b * t) • EuclideanSpace.single 0 (1 : ℝ) =
      a • (v + s • EuclideanSpace.single 0 (1 : ℝ)) +
        b • (v + t • EuclideanSpace.single 0 (1 : ℝ)) by
    rw [show a = 1 - b by linarith]; module]
  exact hD_conv hs ht ha hb hab

private lemma slice_hasDerivAt {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D)
    (hφ : DifferentiableOn ℝ φ D) {v : EuclideanSpace ℝ (Fin (n + 1))} {t : ℝ}
    (ht : v + t • EuclideanSpace.single 0 (1 : ℝ) ∈ D) :
    HasDerivAt (fun s : ℝ ↦ φ (v + s • EuclideanSpace.single 0 (1 : ℝ)))
      (fderiv ℝ φ (v + t • EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 0 1)) t :=
  ((hφ _ ht).differentiableAt (hD_open.mem_nhds ht)).hasFDerivAt.comp_hasDerivAt t
    (by simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single 0 (1 : ℝ))).const_add v)

private lemma slice_strictAntiOn {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D)
    (hneg : ∀ u ∈ D, fderiv ℝ φ u (EuclideanSpace.single 0 1) < 0)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    StrictAntiOn (fun t : ℝ ↦ φ (v + t • EuclideanSpace.single 0 (1 : ℝ)))
      ((fun t : ℝ ↦ v + t • EuclideanSpace.single 0 (1 : ℝ)) ⁻¹' D) :=
  strictAntiOn_of_deriv_neg (slice_convex hD_conv v)
    (fun _ ht ↦ (slice_hasDerivAt hD_open hφ ht).continuousAt.continuousWithinAt) fun t ht ↦ by
    have ht' : t ∈ (fun s : ℝ ↦ v + s • EuclideanSpace.single 0 (1 : ℝ)) ⁻¹' D :=
      interior_subset ht
    rw [(slice_hasDerivAt hD_open hφ ht').deriv]; exact hneg _ ht'

private lemma slice_strictMonoOn {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D)
    (hpos : ∀ u ∈ D, 0 < fderiv ℝ φ u (EuclideanSpace.single 0 1))
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    StrictMonoOn (fun t : ℝ ↦ φ (v + t • EuclideanSpace.single 0 (1 : ℝ)))
      ((fun t : ℝ ↦ v + t • EuclideanSpace.single 0 (1 : ℝ)) ⁻¹' D) :=
  strictMonoOn_of_deriv_pos (slice_convex hD_conv v)
    (fun _ ht ↦ (slice_hasDerivAt hD_open hφ ht).continuousAt.continuousWithinAt) fun t ht ↦ by
    have ht' : t ∈ (fun s : ℝ ↦ v + s • EuclideanSpace.single 0 (1 : ℝ)) ⁻¹' D :=
      interior_subset ht
    rw [(slice_hasDerivAt hD_open hφ ht').deriv]; exact hpos _ ht'

/-- Constant-sign dichotomy for `∂_{u₀} φ` on an open convex set `D` when `φ` is $C^1$ and
`∂_{u₀} φ ≠ 0` everywhere on `D`. -/
theorem fderiv_single_zero_const_sign {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 1 φ D)
    (hne : ∀ u ∈ D, fderiv ℝ φ u (EuclideanSpace.single 0 1) ≠ 0) :
    (∀ u ∈ D, fderiv ℝ φ u (EuclideanSpace.single 0 1) < 0) ∨
      (∀ u ∈ D, 0 < fderiv ℝ φ u (EuclideanSpace.single 0 1)) := by
  let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun u ↦ fderiv ℝ φ u (EuclideanSpace.single 0 1)
  have hg_cont : ContinuousOn g D := fun u hu ↦
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
      ).continuous.continuousAt.comp
      ((hφ.contDiffAt (hD_open.mem_nhds hu)).fderiv_right (m := 0) le_rfl).continuousAt
    ).continuousWithinAt
  rcases hD_conv.isPreconnected.mapsTo_Ioi_or_Iio hg_cont hne with hpos | hneg
  · exact Or.inr hpos
  · exact Or.inl hneg

private lemma injOn_of_slice_inj {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hslice : ∀ v, Set.InjOn (fun t : ℝ ↦ φ (v + t • EuclideanSpace.single 0 (1 : ℝ)))
      ((fun t : ℝ ↦ v + t • EuclideanSpace.single 0 (1 : ℝ)) ⁻¹' D)) :
    Set.InjOn (exchangeCoord φ) D := by
  intro u₁ hu₁ u₂ hu₂ heq
  have h0 : φ u₁ = φ u₂ := by
    simpa [exchangeCoord_ofLp_zero] using congrArg (fun w ↦ w.ofLp 0) heq
  have htail : ∀ i : Fin n, u₁.ofLp i.succ = u₂.ofLp i.succ := fun i ↦ by
    simpa [exchangeCoord_ofLp_succ] using congrArg (fun w ↦ w.ofLp i.succ) heq
  have hu₁_eq := eq_add_smul_single_zero htail
  have hd0 : u₁.ofLp 0 - u₂.ofLp 0 = 0 := hslice u₂
    (by simpa [← hu₁_eq] using hu₁) (by simpa using hu₂)
    (by dsimp only; rw [← hu₁_eq, zero_smul, add_zero]; exact h0)
  rw [hu₁_eq, hd0, zero_smul, add_zero]

/-- Global injectivity of `exchangeCoord φ` on an open convex set `D` when `∂_{u₀} φ < 0`. -/
theorem injOn_exchangeCoord_of_neg {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D)
    (hneg : ∀ u ∈ D, fderiv ℝ φ u (EuclideanSpace.single 0 1) < 0) :
    Set.InjOn (exchangeCoord φ) D :=
  injOn_of_slice_inj fun v ↦ (slice_strictAntiOn hD_open hD_conv hφ hneg v).injOn

/-- Global injectivity of `exchangeCoord φ` on an open convex set `D` when `∂_{u₀} φ > 0`. -/
theorem injOn_exchangeCoord_of_pos {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D)
    (hpos : ∀ u ∈ D, 0 < fderiv ℝ φ u (EuclideanSpace.single 0 1)) :
    Set.InjOn (exchangeCoord φ) D :=
  injOn_of_slice_inj fun v ↦ (slice_strictMonoOn hD_open hD_conv hφ hpos v).injOn

/-- Global injectivity of `exchangeCoord φ` on an open convex set `D` when `φ` is $C^1$ and
`∂_{u₀} φ ≠ 0` on `D`. -/
theorem injOn_exchangeCoord {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 1 φ D)
    (hne : ∀ u ∈ D, fderiv ℝ φ u (EuclideanSpace.single 0 1) ≠ 0) :
    Set.InjOn (exchangeCoord φ) D := by
  rcases fderiv_single_zero_const_sign hD_open hD_conv hφ hne with hneg | hpos
  · exact injOn_exchangeCoord_of_neg hD_open hD_conv (hφ.differentiableOn one_ne_zero) hneg
  · exact injOn_exchangeCoord_of_pos hD_open hD_conv (hφ.differentiableOn one_ne_zero) hpos

/-- Every `w ∈ exchangeCoord φ '' D` is mapped into `D` by `exchangeInvCoord φ D`. -/
theorem exchangeInvCoord_mem {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {w : EuclideanSpace ℝ (Fin (n + 1))}
    (hw : w ∈ exchangeCoord φ '' D) : exchangeInvCoord φ D w ∈ D :=
  Function.invFunOn_mem hw

/-- Right inverse identity `exchangeCoord φ (exchangeInvCoord φ D w) = w` on
`exchangeCoord φ '' D`. -/
theorem exchangeCoord_exchangeInvCoord {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {w : EuclideanSpace ℝ (Fin (n + 1))}
    (hw : w ∈ exchangeCoord φ '' D) : exchangeCoord φ (exchangeInvCoord φ D w) = w :=
  Function.invFunOn_eq hw

/-- Tail coordinates are preserved by `exchangeInvCoord φ D` on `exchangeCoord φ '' D`. -/
theorem exchangeInvCoord_ofLp_succ {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {w : EuclideanSpace ℝ (Fin (n + 1))}
    (hw : w ∈ exchangeCoord φ '' D) (i : Fin n) :
    (exchangeInvCoord φ D w).ofLp i.succ = w.ofLp i.succ := by
  rw [← exchangeCoord_ofLp_succ φ (exchangeInvCoord φ D w) i,
    exchangeCoord_exchangeInvCoord hw]

/-- `φ (exchangeInvCoord φ D w) = w.ofLp 0` on `exchangeCoord φ '' D`. -/
theorem phi_exchangeInvCoord {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {w : EuclideanSpace ℝ (Fin (n + 1))}
    (hw : w ∈ exchangeCoord φ '' D) : φ (exchangeInvCoord φ D w) = w.ofLp 0 := by
  rw [← exchangeCoord_ofLp_zero φ (exchangeInvCoord φ D w), exchangeCoord_exchangeInvCoord hw]

/-- Left inverse identity `exchangeInvCoord φ D (exchangeCoord φ u) = u` when `exchangeCoord φ`
is injective on `D`. -/
theorem exchangeInvCoord_exchangeCoord {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hinj : Set.InjOn (exchangeCoord φ) D)
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ D) :
    exchangeInvCoord φ D (exchangeCoord φ u) = u :=
  hinj.leftInvOn_invFunOn hu

/-- Evaluation of `exchangeTransform φ D` at `exchangeCoord φ u` recovers `u.ofLp 0`. -/
theorem exchangeTransform_exchangeCoord {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hinj : Set.InjOn (exchangeCoord φ) D)
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ D) :
    exchangeTransform φ D (exchangeCoord φ u) = u.ofLp 0 := by
  rw [exchangeTransform_apply, exchangeInvCoord_exchangeCoord hinj hu]

/-- Bijection between `D` and `exchangeCoord φ '' D` via `exchangeCoord φ`. -/
theorem bijOn_exchangeCoord {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hinj : Set.InjOn (exchangeCoord φ) D) :
    Set.BijOn (exchangeCoord φ) D (exchangeCoord φ '' D) :=
  hinj.bijOn_image

/-- Bijection between `exchangeCoord φ '' D` and `D` via `exchangeInvCoord φ D`. -/
theorem bijOn_exchangeInvCoord {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hinj : Set.InjOn (exchangeCoord φ) D) :
    Set.BijOn (exchangeInvCoord φ D) (exchangeCoord φ '' D) D :=
  ⟨fun _ hw ↦ exchangeInvCoord_mem hw,
    fun _ hw₁ _ hw₂ heq ↦ by
      rw [← exchangeCoord_exchangeInvCoord hw₁, heq, exchangeCoord_exchangeInvCoord hw₂],
    fun u hu ↦ ⟨exchangeCoord φ u, Set.mem_image_of_mem _ hu,
      exchangeInvCoord_exchangeCoord hinj hu⟩⟩

end DefinitionsAndInjectivity

section RegularityAndFirstDerivatives

variable {n : ℕ}

/-- Linearized coordinate-exchange map `v ↦ (ℓ v, v 1, ..., v n)` associated with `ℓ`. -/
noncomputable def exchangeFDerivCLM (ℓ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  ({ toFun := fun v ↦ WithLp.toLp 2 (Fin.cases (ℓ v) (fun i : Fin n ↦ v.ofLp i.succ))
     map_add' := fun x y ↦ by ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
     map_smul' := fun c x ↦ by ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp } :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))).toContinuousLinearMap

@[simp, grind =] theorem exchangeFDerivCLM_apply (ℓ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    exchangeFDerivCLM ℓ v = WithLp.toLp 2 (Fin.cases (ℓ v) (fun i : Fin n ↦ v.ofLp i.succ)) := by
  rw [exchangeFDerivCLM]; rfl

private lemma euclidean_eq_single_zero_add_sum (v : EuclideanSpace ℝ (Fin (n + 1))) :
    v = v.ofLp 0 • EuclideanSpace.single 0 (1 : ℝ) +
      ∑ i : Fin n, v.ofLp i.succ • EuclideanSpace.single i.succ (1 : ℝ) := by
  have hsum : v = ∑ k : Fin (n + 1), v.ofLp k • EuclideanSpace.single k (1 : ℝ) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hsum, Fin.sum_univ_succ]

/-- Invertible linearized coordinate-exchange map when `ℓ e₀ ≠ 0`. -/
noncomputable def exchangeFDerivCLE (ℓ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (hℓ : ℓ (EuclideanSpace.single 0 1) ≠ 0) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  let a0 := ℓ (EuclideanSpace.single 0 1)
  ({ toFun := fun v ↦ exchangeFDerivCLM ℓ v
     invFun := fun y ↦ WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ)
       ((y.ofLp 0 - ∑ i : Fin n, ℓ (EuclideanSpace.single i.succ 1) * y.ofLp i.succ) / a0)
       (fun i : Fin n ↦ y.ofLp i.succ))
     left_inv := fun v ↦ by
       have ha0 : a0 ≠ 0 := hℓ
       have hℓv : ℓ v = v.ofLp 0 * a0 +
           ∑ i : Fin n, ℓ (EuclideanSpace.single i.succ 1) * v.ofLp i.succ := by
         conv_lhs => rw [euclidean_eq_single_zero_add_sum v]
         simp [a0, map_add, map_sum, map_smul, smul_eq_mul, mul_comm]
       ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
       · simp only [exchangeFDerivCLM_apply, WithLp.ofLp_toLp, Fin.cases_zero, Fin.cases_succ,
           hℓv]
         field_simp [ha0]; ring
       · simp
     right_inv := fun y ↦ by
       have ha0 : a0 ≠ 0 := hℓ
       let v : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ)
         ((y.ofLp 0 - ∑ i : Fin n, ℓ (EuclideanSpace.single i.succ 1) * y.ofLp i.succ) / a0)
         (fun i : Fin n ↦ y.ofLp i.succ))
       have hℓv : ℓ v = y.ofLp 0 := by
         conv_lhs => rw [euclidean_eq_single_zero_add_sum v]
         simp only [map_add, map_sum, map_smul, smul_eq_mul, v, Fin.cases_zero, Fin.cases_succ, a0]
         have hcomm : ∑ i : Fin n, y.ofLp i.succ * ℓ (EuclideanSpace.single i.succ 1) =
             ∑ i : Fin n, ℓ (EuclideanSpace.single i.succ 1) * y.ofLp i.succ :=
           Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
         rw [hcomm]; field_simp [ha0]; ring
       change exchangeFDerivCLM ℓ v = y
       ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
       · simp only [exchangeFDerivCLM_apply, WithLp.ofLp_toLp, Fin.cases_zero]; exact hℓv
       · simp [v]
     map_add' := fun x y ↦ map_add (exchangeFDerivCLM ℓ) x y
     map_smul' := fun c x ↦ map_smul (exchangeFDerivCLM ℓ) c x } :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))).toContinuousLinearEquiv

@[simp] theorem coe_exchangeFDerivCLE (ℓ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (hℓ : ℓ (EuclideanSpace.single 0 1) ≠ 0) :
    (exchangeFDerivCLE ℓ hℓ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1))) = exchangeFDerivCLM ℓ := by
  ext v j; rw [exchangeFDerivCLE]; rfl

theorem exchangeFDerivCLE_symm_apply (ℓ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (hℓ : ℓ (EuclideanSpace.single 0 1) ≠ 0) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ((exchangeFDerivCLE ℓ hℓ).symm y).ofLp 0 =
      (y.ofLp 0 - ∑ i : Fin n, ℓ (EuclideanSpace.single i.succ 1) * y.ofLp i.succ) /
        ℓ (EuclideanSpace.single 0 1) := by
  rw [exchangeFDerivCLE]; rfl

/-- Fréchet derivative of `exchangeCoord φ` at `u` when `HasFDerivAt φ φ' u`. -/
theorem hasFDerivAt_exchangeCoord {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {φ' : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ} {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hφ : HasFDerivAt φ φ' u) :
    HasFDerivAt (exchangeCoord φ) (exchangeFDerivCLM φ') u := by
  have hpi : HasFDerivAt
      (fun z ↦ Fin.cases (motive := fun _ ↦ ℝ) (φ z) (fun i : Fin n ↦ z.ofLp i.succ))
      (ContinuousLinearMap.pi (Fin.cases (motive := fun _ ↦
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) φ'
        (fun i : Fin n ↦ (EuclideanSpace.proj i.succ :
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)))) u := by
    rw [hasFDerivAt_pi]; intro j; refine Fin.cases ?_ (fun i ↦ ?_) j
    · simpa using hφ
    · simpa using (EuclideanSpace.proj (𝕜 := ℝ) i.succ).hasFDerivAt (x := u)
  let equiv := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)).symm
  refine ((equiv.toContinuousLinearMap.hasFDerivAt.comp u hpi).congr_fderiv ?_
    ).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    ext j; simp [equiv, exchangeCoord_apply, PiLp.coe_symm_continuousLinearEquiv])
  ext v j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [equiv]

/-- Within-set $C^k$ smoothness of `exchangeCoord φ` from `ContDiffWithinAt ℝ k φ D u`. -/
theorem contDiffWithinAt_exchangeCoord {k : ℕ∞ω} {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hφ : ContDiffWithinAt ℝ k φ D u) :
    ContDiffWithinAt ℝ k (exchangeCoord φ) D u := by
  have hpi : ContDiffWithinAt ℝ k
      (fun z ↦ Fin.cases (motive := fun _ ↦ ℝ) (φ z) (fun i : Fin n ↦ z.ofLp i.succ)) D u := by
    rw [contDiffWithinAt_pi]; intro j; refine Fin.cases ?_ (fun i ↦ ?_) j
    · simpa using hφ
    · simpa using (EuclideanSpace.proj (𝕜 := ℝ) i.succ).contDiff.contDiffWithinAt
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)).symm.toContinuousLinearMap
    ).contDiff.contDiffAt.comp_contDiffWithinAt u hpi

/-- Pointwise $C^k$ smoothness of `exchangeCoord φ` from `ContDiffAt ℝ k φ u`. -/
theorem contDiffAt_exchangeCoord {k : ℕ∞ω} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hφ : ContDiffAt ℝ k φ u) :
    ContDiffAt ℝ k (exchangeCoord φ) u := by
  rw [← contDiffWithinAt_univ] at hφ ⊢; exact contDiffWithinAt_exchangeCoord hφ

/-- Domainwise $C^k$ smoothness of `exchangeCoord φ` from `ContDiffOn ℝ k φ D`. -/
theorem contDiffOn_exchangeCoord {k : ℕ∞ω} {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hφ : ContDiffOn ℝ k φ D) :
    ContDiffOn ℝ k (exchangeCoord φ) D := fun _ hu ↦ contDiffWithinAt_exchangeCoord (hφ _ hu)

private lemma hasFDerivAt_exchangeCoord_cle {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hφ : ContDiffOn ℝ 1 φ D)
    (hne : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) ≠ 0)
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ D) :
    HasFDerivAt (exchangeCoord φ) (exchangeFDerivCLE (fderiv ℝ φ u) (hne u hu) :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) u := by
  rw [coe_exchangeFDerivCLE]
  exact hasFDerivAt_exchangeCoord
    ((hφ.contDiffAt (hD_open.mem_nhds hu)).differentiableAt one_ne_zero).hasFDerivAt

/-- Openness of the exchanged image `exchangeCoord φ '' D` for $C^1$ `φ` with `∂_{u₀} φ ≠ 0`. -/
theorem isOpen_exchangeCoord_image {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hφ : ContDiffOn ℝ 1 φ D)
    (hne : ∀ u ∈ D, fderiv ℝ φ u (EuclideanSpace.single 0 1) ≠ 0) :
    IsOpen (exchangeCoord φ '' D) := by
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨u, hu, rfl⟩
  have hPhi_at := contDiffAt_exchangeCoord (hφ.contDiffAt (hD_open.mem_nhds hu))
  have hderiv := hasFDerivAt_exchangeCoord_cle hD_open hφ hne hu
  let Φ := hPhi_at.toOpenPartialHomeomorph (exchangeCoord φ) hderiv one_ne_zero
  refine mem_nhds_iff.mpr ⟨Φ.target ∩ Φ.symm ⁻¹' D, fun y hy ↦ ⟨Φ.symm y, hy.2,
    by simpa [Φ] using Φ.right_inv hy.1⟩, Φ.isOpen_inter_preimage_symm hD_open,
    ⟨hPhi_at.image_mem_toOpenPartialHomeomorph_target hderiv one_ne_zero, by
      change Φ.symm (Φ u) ∈ D
      rw [Φ.left_inv (hPhi_at.mem_toOpenPartialHomeomorph_source hderiv one_ne_zero)]; exact hu⟩⟩

private lemma exchangeInvCoord_eventuallyEq_localInverse
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hφ : ContDiffOn ℝ 1 φ D)
    (hne : ∀ u ∈ D, fderiv ℝ φ u (EuclideanSpace.single 0 1) ≠ 0)
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ D)
    {k : ℕ∞ω} (hk : 1 ≤ k) (hφk : ContDiffAt ℝ k φ u) :
    exchangeInvCoord φ D =ᶠ[𝓝 (exchangeCoord φ u)]
      (contDiffAt_exchangeCoord hφk).localInverse
        (hasFDerivAt_exchangeCoord_cle hD_open hφ hne hu) (zero_lt_one.trans_le hk).ne' := by
  have hk_ne : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  have hPhi := contDiffAt_exchangeCoord hφk
  have hderiv := hasFDerivAt_exchangeCoord_cle hD_open hφ hne hu
  have hstrict := hPhi.hasStrictFDerivAt hderiv hk_ne
  have hinj := injOn_exchangeCoord hD_open hD_conv hφ hne
  filter_upwards [hstrict.localInverse_tendsto.eventually (hD_open.mem_nhds hu),
    hstrict.eventually_right_inverse] with y hyD hyinv
  have heq : exchangeCoord φ (hstrict.localInverse (exchangeCoord φ)
      (exchangeFDerivCLE (fderiv ℝ φ u) (hne u hu)) u y) = y := hyinv
  calc exchangeInvCoord φ D y
      = exchangeInvCoord φ D (exchangeCoord φ (hPhi.localInverse hderiv hk_ne y)) := by
          rw [show hPhi.localInverse hderiv hk_ne y = hstrict.localInverse (exchangeCoord φ)
            (exchangeFDerivCLE (fderiv ℝ φ u) (hne u hu)) u y from rfl, heq]
    _ = hPhi.localInverse hderiv hk_ne y := exchangeInvCoord_exchangeCoord hinj hyD

/-- $C^k$ regularity (`1 ≤ k`) of `exchangeInvCoord φ D` on `exchangeCoord φ '' D`. -/
theorem contDiffOn_exchangeInvCoord {k : ℕ∞ω} (hk : 1 ≤ k)
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hφ : ContDiffOn ℝ k φ D)
    (hne : ∀ u ∈ D, fderiv ℝ φ u (EuclideanSpace.single 0 1) ≠ 0) :
    ContDiffOn ℝ k (exchangeInvCoord φ D) (exchangeCoord φ '' D) := by
  have hφ1 : ContDiffOn ℝ 1 φ D := hφ.of_le hk
  rintro _ ⟨u, hu, rfl⟩
  have hφk := hφ.contDiffAt (hD_open.mem_nhds hu)
  exact (((contDiffAt_exchangeCoord hφk).to_localInverse (hasFDerivAt_exchangeCoord_cle hD_open
    hφ1 hne hu) (zero_lt_one.trans_le hk).ne').congr_of_eventuallyEq
    (exchangeInvCoord_eventuallyEq_localInverse hD_open hD_conv hφ1 hne hu hk hφk)
    ).contDiffWithinAt

/-- $C^k$ regularity (`1 ≤ k`) of `exchangeTransform φ D` on `exchangeCoord φ '' D`. -/
theorem contDiffOn_exchangeTransform {k : ℕ∞ω} (hk : 1 ≤ k)
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hφ : ContDiffOn ℝ k φ D)
    (hne : ∀ u ∈ D, fderiv ℝ φ u (EuclideanSpace.single 0 1) ≠ 0) :
    ContDiffOn ℝ k (exchangeTransform φ D) (exchangeCoord φ '' D) := by
  have heq : exchangeTransform φ D =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) ∘ exchangeInvCoord φ D := by ext w; rfl
  rw [heq]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.comp_contDiffOn
    (contDiffOn_exchangeInvCoord hk hD_open hD_conv hφ hne)

/-- Fréchet derivative of `exchangeInvCoord φ D` at `exchangeCoord φ u`. -/
theorem hasFDerivAt_exchangeInvCoord {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 1 φ D)
    (hne : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) ≠ 0)
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ D) :
    HasFDerivAt (exchangeInvCoord φ D)
      ((exchangeFDerivCLE (fderiv ℝ φ u) (hne u hu)).symm :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (exchangeCoord φ u) := by
  have hφ_at := hφ.contDiffAt (hD_open.mem_nhds hu)
  exact (((contDiffAt_exchangeCoord hφ_at).hasStrictFDerivAt
    (hasFDerivAt_exchangeCoord_cle hD_open hφ hne hu) one_ne_zero).to_localInverse.hasFDerivAt
    ).congr_of_eventuallyEq
    (exchangeInvCoord_eventuallyEq_localInverse hD_open hD_conv hφ hne hu le_rfl hφ_at)

/-- Exact Fréchet derivative of `exchangeTransform φ D` at `exchangeCoord φ u`. -/
theorem hasFDerivAt_exchangeTransform {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 1 φ D)
    (hne : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) ≠ 0)
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ D) :
    HasFDerivAt (exchangeTransform φ D)
      ((fderiv ℝ φ u (EuclideanSpace.single 0 1))⁻¹ •
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)) -
          ∑ i : Fin n, fderiv ℝ φ u (EuclideanSpace.single i.succ 1) •
            EuclideanSpace.proj (𝕜 := ℝ) i.succ))
      (exchangeCoord φ u) := by
  have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt.comp
    (exchangeCoord φ u) (hasFDerivAt_exchangeInvCoord hD_open hD_conv hφ hne hu)
  refine hcomp.congr_fderiv ?_
  ext y
  rw [ContinuousLinearMap.comp_apply]
  change ((exchangeFDerivCLE (fderiv ℝ φ u) (hne u hu)).symm y).ofLp 0 = _
  rw [exchangeFDerivCLE_symm_apply, smul_apply, sub_apply, sum_apply]
  simp [EuclideanSpace.proj]; ring

private lemma ofLp_gradient_eq_fderiv (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin (n + 1)) :
    (gradient f z).ofLp k = fderiv ℝ f z (EuclideanSpace.single k 1) := by
  have h : ⟪gradient f z, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = (gradient f z).ofLp k := by
    simp [-inner_gradient_left, EuclideanSpace.inner_single_right]
  rw [inner_gradient_left] at h; exact h.symm

/-- First partial derivative `∂_{w₀} ψ` of `ψ = exchangeTransform φ D` at `exchangeCoord φ u`. -/
theorem gradient_exchangeTransform_fst {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 1 φ D) (hne : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) ≠ 0)
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ D) :
    (gradient (exchangeTransform φ D) (exchangeCoord φ u)).ofLp 0 = ((gradient φ u).ofLp 0)⁻¹ := by
  rw [ofLp_gradient_eq_fderiv, ofLp_gradient_eq_fderiv,
    (hasFDerivAt_exchangeTransform hD_open hD_conv hφ hne hu).fderiv]
  simp [smul_apply, sub_apply, sum_apply, EuclideanSpace.proj, Fin.succ_ne_zero]

/-- Remaining partial derivatives `∂_{w_{i+1}} ψ` of `ψ = exchangeTransform φ D` at
`exchangeCoord φ u`. -/
theorem gradient_exchangeTransform_succ {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 1 φ D) (hne : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) ≠ 0)
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ D) (i : Fin n) :
    (gradient (exchangeTransform φ D) (exchangeCoord φ u)).ofLp i.succ =
      -((gradient φ u).ofLp i.succ) / (gradient φ u).ofLp 0 := by
  rw [ofLp_gradient_eq_fderiv, ofLp_gradient_eq_fderiv, ofLp_gradient_eq_fderiv,
    (hasFDerivAt_exchangeTransform hD_open hD_conv hφ hne hu).fderiv]
  simp [smul_apply, sub_apply, sum_apply, EuclideanSpace.proj, Fin.succ_ne_zero]; ring

end RegularityAndFirstDerivatives

section FirstOrderConvexityEquivalences

variable {n : ℕ}

private lemma slice_le_iff_of_neg {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D) (hneg : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) < 0)
    {u v : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ D) (hv : v ∈ D)
    (htail : ∀ i : Fin n, u.ofLp i.succ = v.ofLp i.succ) :
    φ u ≤ φ v ↔ v.ofLp 0 ≤ u.ofLp 0 := by
  have hu_eq := eq_add_smul_single_zero htail
  have hanti := slice_strictAntiOn hD_open hD_conv hφ hneg v
  rw [show φ u = φ (v + (u.ofLp 0 - v.ofLp 0) • EuclideanSpace.single 0 (1 : ℝ)) by rw [← hu_eq],
    show φ v = φ (v + (0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) by simp,
    hanti.le_iff_ge
      (show v + (u.ofLp 0 - v.ofLp 0) • EuclideanSpace.single 0 (1 : ℝ) ∈ D by rwa [← hu_eq])
      (show v + (0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) ∈ D by simpa using hv)]
  simp [sub_nonneg]

private lemma slice_lt_iff_of_neg {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D) (hneg : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) < 0)
    {u v : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ D) (hv : v ∈ D)
    (htail : ∀ i : Fin n, u.ofLp i.succ = v.ofLp i.succ) :
    φ u < φ v ↔ v.ofLp 0 < u.ofLp 0 := by
  have hu_eq := eq_add_smul_single_zero htail
  have hanti := slice_strictAntiOn hD_open hD_conv hφ hneg v
  rw [show φ u = φ (v + (u.ofLp 0 - v.ofLp 0) • EuclideanSpace.single 0 (1 : ℝ)) by rw [← hu_eq],
    show φ v = φ (v + (0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) by simp,
    hanti.lt_iff_gt
      (show v + (u.ofLp 0 - v.ofLp 0) • EuclideanSpace.single 0 (1 : ℝ) ∈ D by rwa [← hu_eq])
      (show v + (0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) ∈ D by simpa using hv)]
  simp [sub_pos]

private lemma slice_le_iff_of_pos {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D) (hpos : ∀ z ∈ D, 0 < fderiv ℝ φ z (EuclideanSpace.single 0 1))
    {u v : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ D) (hv : v ∈ D)
    (htail : ∀ i : Fin n, u.ofLp i.succ = v.ofLp i.succ) :
    φ u ≤ φ v ↔ u.ofLp 0 ≤ v.ofLp 0 := by
  have hu_eq := eq_add_smul_single_zero htail
  have hmono := slice_strictMonoOn hD_open hD_conv hφ hpos v
  rw [show φ u = φ (v + (u.ofLp 0 - v.ofLp 0) • EuclideanSpace.single 0 (1 : ℝ)) by rw [← hu_eq],
    show φ v = φ (v + (0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) by simp,
    hmono.le_iff_le
      (show v + (u.ofLp 0 - v.ofLp 0) • EuclideanSpace.single 0 (1 : ℝ) ∈ D by rwa [← hu_eq])
      (show v + (0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) ∈ D by simpa using hv)]
  simp

private lemma slice_lt_iff_of_pos {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D) (hpos : ∀ z ∈ D, 0 < fderiv ℝ φ z (EuclideanSpace.single 0 1))
    {u v : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ D) (hv : v ∈ D)
    (htail : ∀ i : Fin n, u.ofLp i.succ = v.ofLp i.succ) :
    φ u < φ v ↔ u.ofLp 0 < v.ofLp 0 := by
  have hu_eq := eq_add_smul_single_zero htail
  have hmono := slice_strictMonoOn hD_open hD_conv hφ hpos v
  rw [show φ u = φ (v + (u.ofLp 0 - v.ofLp 0) • EuclideanSpace.single 0 (1 : ℝ)) by rw [← hu_eq],
    show φ v = φ (v + (0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) by simp,
    hmono.lt_iff_lt
      (show v + (u.ofLp 0 - v.ofLp 0) • EuclideanSpace.single 0 (1 : ℝ) ∈ D by rwa [← hu_eq])
      (show v + (0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) ∈ D by simpa using hv)]
  simp

private lemma combo_tail_eq {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {w₁ w₂ : EuclideanSpace ℝ (Fin (n + 1))} (hw₁ : w₁ ∈ exchangeCoord φ '' D)
    (hw₂ : w₂ ∈ exchangeCoord φ '' D) {a b : ℝ}
    (hw : a • w₁ + b • w₂ ∈ exchangeCoord φ '' D) (i : Fin n) :
    (a • exchangeInvCoord φ D w₁ + b • exchangeInvCoord φ D w₂).ofLp i.succ =
      (exchangeInvCoord φ D (a • w₁ + b • w₂)).ofLp i.succ := by
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    exchangeInvCoord_ofLp_succ hw₁ i, exchangeInvCoord_ofLp_succ hw₂ i,
    exchangeInvCoord_ofLp_succ hw i]

private lemma combo_phi_eq {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {w₁ w₂ : EuclideanSpace ℝ (Fin (n + 1))} (hw₁ : w₁ ∈ exchangeCoord φ '' D)
    (hw₂ : w₂ ∈ exchangeCoord φ '' D) {a b : ℝ}
    (hw : a • w₁ + b • w₂ ∈ exchangeCoord φ '' D) :
    φ (exchangeInvCoord φ D (a • w₁ + b • w₂)) =
      a * φ (exchangeInvCoord φ D w₁) + b * φ (exchangeInvCoord φ D w₂) := by
  rw [phi_exchangeInvCoord hw, phi_exchangeInvCoord hw₁, phi_exchangeInvCoord hw₂]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma local_ball_lift {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hφ : ContDiffOn ℝ 1 φ D)
    (hne : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) ≠ 0)
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ D) :
    ∃ (W B : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      IsOpen W ∧ Convex ℝ W ∧ W ⊆ exchangeCoord φ '' D ∧
      IsOpen B ∧ Convex ℝ B ∧ u ∈ B ∧ B ⊆ D ∧
      ∀ z ∈ B, exchangeCoord φ z ∈ W := by
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp
    (isOpen_exchangeCoord_image hD_open hφ hne) (exchangeCoord φ u) (Set.mem_image_of_mem _ hu)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.isOpen_iff.mp hD_open u hu
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.continuousAt_iff.mp
    (contDiffAt_exchangeCoord (hφ.contDiffAt (hD_open.mem_nhds hu))).continuousAt r hr_pos
  refine ⟨Metric.ball (exchangeCoord φ u) r, Metric.ball u (min δ₀ δ₁),
    Metric.isOpen_ball, convex_ball _ r, hr_ball, Metric.isOpen_ball, convex_ball u (min δ₀ δ₁),
    Metric.mem_ball_self (lt_min hδ₀_pos hδ₁_pos),
    fun _ hz ↦ hδ₀_ball (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)),
    fun _ hz ↦ Metric.mem_ball.mpr (hδ₁_ball (lt_of_lt_of_le (Metric.mem_ball.mp hz)
      (min_le_right _ _)))⟩

private lemma invCoord_ne_of_ne {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {w₁ w₂ : EuclideanSpace ℝ (Fin (n + 1))}
    (hw₁ : w₁ ∈ exchangeCoord φ '' D) (hw₂ : w₂ ∈ exchangeCoord φ '' D) (hne : w₁ ≠ w₂) :
    exchangeInvCoord φ D w₁ ≠ exchangeInvCoord φ D w₂ := fun heq ↦ hne (by
  rw [← exchangeCoord_exchangeInvCoord hw₁, heq, exchangeCoord_exchangeInvCoord hw₂])

/-- Under `∂_{u₀} φ < 0`, convexity of `φ` on `D` transfers to `exchangeTransform φ D` on any
convex subset `W ⊆ exchangeCoord φ '' D`. -/
theorem ConvexOn.exchangeTransform_of_neg {D W : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hφ : DifferentiableOn ℝ φ D)
    (hneg : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) < 0)
    (hconv : ConvexOn ℝ D φ) (hW_conv : Convex ℝ W) (hWD : W ⊆ exchangeCoord φ '' D) :
    ConvexOn ℝ W (exchangeTransform φ D) :=
  ⟨hW_conv, fun _ hw₁ _ hw₂ _ _ ha hb hab ↦ by
    have hw := hWD (hW_conv hw₁ hw₂ ha hb hab)
    have hle := hconv.2 (exchangeInvCoord_mem (hWD hw₁)) (exchangeInvCoord_mem (hWD hw₂)) ha hb hab
    simp only [smul_eq_mul] at hle; rw [← combo_phi_eq (hWD hw₁) (hWD hw₂) hw] at hle
    simpa [exchangeTransform_apply, smul_eq_mul] using
      (slice_le_iff_of_neg hD_open hconv.1 hφ hneg (hconv.1 (exchangeInvCoord_mem (hWD hw₁))
        (exchangeInvCoord_mem (hWD hw₂)) ha hb hab) (exchangeInvCoord_mem hw)
        (combo_tail_eq (hWD hw₁) (hWD hw₂) hw)).mp hle⟩

/-- Under `∂_{u₀} φ < 0`, strict convexity of `φ` on `D` transfers to `exchangeTransform φ D`
on any convex subset `W ⊆ exchangeCoord φ '' D`. -/
theorem StrictConvexOn.exchangeTransform_of_neg {D W : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hφ : DifferentiableOn ℝ φ D)
    (hneg : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) < 0)
    (hsc : StrictConvexOn ℝ D φ) (hW_conv : Convex ℝ W) (hWD : W ⊆ exchangeCoord φ '' D) :
    StrictConvexOn ℝ W (exchangeTransform φ D) :=
  ⟨hW_conv, fun _ hw₁ _ hw₂ hne _ _ ha hb hab ↦ by
    have hw := hWD (hW_conv hw₁ hw₂ ha.le hb.le hab)
    have hlt := hsc.2 (exchangeInvCoord_mem (hWD hw₁)) (exchangeInvCoord_mem (hWD hw₂))
      (invCoord_ne_of_ne (hWD hw₁) (hWD hw₂) hne) ha hb hab
    simp only [smul_eq_mul] at hlt; rw [← combo_phi_eq (hWD hw₁) (hWD hw₂) hw] at hlt
    simpa [exchangeTransform_apply, smul_eq_mul] using
      (slice_lt_iff_of_neg hD_open hsc.1 hφ hneg (hsc.1 (exchangeInvCoord_mem (hWD hw₁))
        (exchangeInvCoord_mem (hWD hw₂)) ha.le hb.le hab) (exchangeInvCoord_mem hw)
        (combo_tail_eq (hWD hw₁) (hWD hw₂) hw)).mp hlt⟩

/-- Under `∂_{u₀} φ < 0`, concavity of `φ` on `D` transfers to `exchangeTransform φ D` on any
convex subset `W ⊆ exchangeCoord φ '' D`. -/
theorem ConcaveOn.exchangeTransform_of_neg {D W : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hφ : DifferentiableOn ℝ φ D)
    (hneg : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) < 0)
    (hconc : ConcaveOn ℝ D φ) (hW_conv : Convex ℝ W) (hWD : W ⊆ exchangeCoord φ '' D) :
    ConcaveOn ℝ W (exchangeTransform φ D) :=
  ⟨hW_conv, fun _ hw₁ _ hw₂ _ _ ha hb hab ↦ by
    have hw := hWD (hW_conv hw₁ hw₂ ha hb hab)
    have hge := hconc.2 (exchangeInvCoord_mem (hWD hw₁)) (exchangeInvCoord_mem (hWD hw₂)) ha hb hab
    simp only [smul_eq_mul] at hge; rw [← combo_phi_eq (hWD hw₁) (hWD hw₂) hw] at hge
    simpa [exchangeTransform_apply, smul_eq_mul] using
      (slice_le_iff_of_neg hD_open hconc.1 hφ hneg (exchangeInvCoord_mem hw)
        (hconc.1 (exchangeInvCoord_mem (hWD hw₁)) (exchangeInvCoord_mem (hWD hw₂)) ha hb hab)
        (fun i ↦ (combo_tail_eq (hWD hw₁) (hWD hw₂) hw i).symm)).mp hge⟩

/-- Under `∂_{u₀} φ < 0`, strict concavity of `φ` on `D` transfers to `exchangeTransform φ D`
on any convex subset `W ⊆ exchangeCoord φ '' D`. -/
theorem StrictConcaveOn.exchangeTransform_of_neg {D W : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hφ : DifferentiableOn ℝ φ D)
    (hneg : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) < 0)
    (hsc : StrictConcaveOn ℝ D φ) (hW_conv : Convex ℝ W) (hWD : W ⊆ exchangeCoord φ '' D) :
    StrictConcaveOn ℝ W (exchangeTransform φ D) :=
  ⟨hW_conv, fun _ hw₁ _ hw₂ hne _ _ ha hb hab ↦ by
    have hw := hWD (hW_conv hw₁ hw₂ ha.le hb.le hab)
    have hgt := hsc.2 (exchangeInvCoord_mem (hWD hw₁)) (exchangeInvCoord_mem (hWD hw₂))
      (invCoord_ne_of_ne (hWD hw₁) (hWD hw₂) hne) ha hb hab
    simp only [smul_eq_mul] at hgt; rw [← combo_phi_eq (hWD hw₁) (hWD hw₂) hw] at hgt
    simpa [exchangeTransform_apply, smul_eq_mul] using
      (slice_lt_iff_of_neg hD_open hsc.1 hφ hneg (exchangeInvCoord_mem hw)
        (hsc.1 (exchangeInvCoord_mem (hWD hw₁)) (exchangeInvCoord_mem (hWD hw₂)) ha.le hb.le hab)
        (fun i ↦ (combo_tail_eq (hWD hw₁) (hWD hw₂) hw i).symm)).mp hgt⟩

private lemma exchange_combo_facts {D W B : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hinj : Set.InjOn (exchangeCoord φ) D)
    (hWc : Convex ℝ W) (hWD : W ⊆ exchangeCoord φ '' D) (hBD : B ⊆ D)
    (hBW : ∀ z ∈ B, exchangeCoord φ z ∈ W) {u₁ u₂ : EuclideanSpace ℝ (Fin (n + 1))}
    (hu₁ : u₁ ∈ B) (hu₂ : u₂ ∈ B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let w := a • exchangeCoord φ u₁ + b • exchangeCoord φ u₂
    w ∈ exchangeCoord φ '' D ∧ exchangeCoord φ u₁ ∈ W ∧ exchangeCoord φ u₂ ∈ W ∧
      exchangeTransform φ D (exchangeCoord φ u₁) = u₁.ofLp 0 ∧
      exchangeTransform φ D (exchangeCoord φ u₂) = u₂.ofLp 0 ∧
      (∀ i : Fin n, (a • u₁ + b • u₂).ofLp i.succ = (exchangeInvCoord φ D w).ofLp i.succ) ∧
      φ (exchangeInvCoord φ D w) = a * φ u₁ + b * φ u₂ := by
  have hw := hWD (hWc (hBW u₁ hu₁) (hBW u₂ hu₂) ha hb hab)
  have he1 := exchangeInvCoord_exchangeCoord hinj (hBD hu₁)
  have he2 := exchangeInvCoord_exchangeCoord hinj (hBD hu₂)
  refine ⟨hw, hBW u₁ hu₁, hBW u₂ hu₂, exchangeTransform_exchangeCoord hinj (hBD hu₁),
    exchangeTransform_exchangeCoord hinj (hBD hu₂), fun i ↦ ?_, ?_⟩
  · have h := combo_tail_eq (Set.mem_image_of_mem _ (hBD hu₁))
      (Set.mem_image_of_mem _ (hBD hu₂)) hw i
    rwa [he1, he2] at h
  · have h := combo_phi_eq (Set.mem_image_of_mem _ (hBD hu₁))
      (Set.mem_image_of_mem _ (hBD hu₂)) hw
    rwa [he1, he2] at h

private lemma local_convexOn_lift {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 1 φ D) (hne : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) ≠ 0)
    (hB : ∀ ⦃W B : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsOpen W → Convex ℝ W →
      W ⊆ exchangeCoord φ '' D → Convex ℝ B → B ⊆ D → (∀ z ∈ B, exchangeCoord φ z ∈ W) →
      ConvexOn ℝ B φ) : ConvexOn ℝ D φ := by
  refine convexOn_of_locally_convexOn hD_open hD_conv (hφ.differentiableOn one_ne_zero)
    fun u hu ↦ ?_
  obtain ⟨W, B, hWo, hWc, hWD, hBo, hBc, huB, hBD, hBW⟩ := local_ball_lift hD_open hφ hne hu
  exact ⟨B, hBo, hBc, huB, hBD, hB hWo hWc hWD hBc hBD hBW⟩

private lemma local_strictConvexOn_lift {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 1 φ D) (hne : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) ≠ 0)
    (hB : ∀ ⦃W B : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsOpen W → Convex ℝ W →
      W ⊆ exchangeCoord φ '' D → Convex ℝ B → B ⊆ D → (∀ z ∈ B, exchangeCoord φ z ∈ W) →
      StrictConvexOn ℝ B φ) : StrictConvexOn ℝ D φ := by
  refine strictConvexOn_of_locally_strictConvexOn hD_open hD_conv
    (hφ.differentiableOn one_ne_zero) fun u hu ↦ ?_
  obtain ⟨W, B, hWo, hWc, hWD, hBo, hBc, huB, hBD, hBW⟩ := local_ball_lift hD_open hφ hne hu
  exact ⟨B, hBo, hBc, huB, hBD, hB hWo hWc hWD hBc hBD hBW⟩

private lemma local_concaveOn_lift {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 1 φ D) (hne : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) ≠ 0)
    (hB : ∀ ⦃W B : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsOpen W → Convex ℝ W →
      W ⊆ exchangeCoord φ '' D → Convex ℝ B → B ⊆ D → (∀ z ∈ B, exchangeCoord φ z ∈ W) →
      ConcaveOn ℝ B φ) : ConcaveOn ℝ D φ := by
  rw [← neg_convexOn_iff]
  refine convexOn_of_locally_convexOn hD_open hD_conv (hφ.differentiableOn one_ne_zero).neg
    fun u hu ↦ ?_
  obtain ⟨W, B, hWo, hWc, hWD, hBo, hBc, huB, hBD, hBW⟩ := local_ball_lift hD_open hφ hne hu
  exact ⟨B, hBo, hBc, huB, hBD, neg_convexOn_iff.mpr (hB hWo hWc hWD hBc hBD hBW)⟩

private lemma local_strictConcaveOn_lift {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 1 φ D) (hne : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) ≠ 0)
    (hB : ∀ ⦃W B : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsOpen W → Convex ℝ W →
      W ⊆ exchangeCoord φ '' D → Convex ℝ B → B ⊆ D → (∀ z ∈ B, exchangeCoord φ z ∈ W) →
      StrictConcaveOn ℝ B φ) : StrictConcaveOn ℝ D φ := by
  rw [← neg_strictConvexOn_iff]
  refine strictConvexOn_of_locally_strictConvexOn hD_open hD_conv
    (hφ.differentiableOn one_ne_zero).neg fun u hu ↦ ?_
  obtain ⟨W, B, hWo, hWc, hWD, hBo, hBc, huB, hBD, hBW⟩ := local_ball_lift hD_open hφ hne hu
  exact ⟨B, hBo, hBc, huB, hBD, neg_strictConvexOn_iff.mpr (hB hWo hWc hWD hBc hBD hBW)⟩

/-- Local-to-global converse under `∂_{u₀} φ < 0`: if `exchangeTransform φ D` is convex on
every open convex subset `W ⊆ exchangeCoord φ '' D`, then `φ` is convex on `D`. -/
theorem convexOn_of_exchangeTransform_of_neg {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 1 φ D) (hneg : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) < 0)
    (hloc : ∀ W, IsOpen W → Convex ℝ W → W ⊆ exchangeCoord φ '' D →
      ConvexOn ℝ W (exchangeTransform φ D)) : ConvexOn ℝ D φ :=
  local_convexOn_lift hD_open hD_conv hφ (fun z hz ↦ (hneg z hz).ne)
    fun _ _ hWo hWc hWD hBc hBD hBW ↦ ⟨hBc, fun _ hu₁ _ hu₂ _ _ ha hb hab ↦ by
      have hd := hφ.differentiableOn one_ne_zero
      obtain ⟨hw, hw₁, hw₂, h1, h2, htail, hrhs⟩ := exchange_combo_facts
        (injOn_exchangeCoord_of_neg hD_open hD_conv hd hneg) hWc hWD hBD hBW hu₁ hu₂ ha hb hab
      have hpsi := (hloc _ hWo hWc hWD).2 hw₁ hw₂ ha hb hab
      rw [h1, h2, smul_eq_mul, smul_eq_mul] at hpsi
      exact hrhs ▸ (slice_le_iff_of_neg hD_open hD_conv hd hneg (hBD (hBc hu₁ hu₂ ha hb hab))
        (exchangeInvCoord_mem hw) htail).mpr hpsi⟩

/-- Local-to-global converse under `∂_{u₀} φ < 0`: if `exchangeTransform φ D` is strictly convex
on every open convex `W ⊆ exchangeCoord φ '' D`, then `φ` is strictly convex on `D`. -/
theorem strictConvexOn_of_exchangeTransform_of_neg {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 1 φ D) (hneg : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) < 0)
    (hloc : ∀ W, IsOpen W → Convex ℝ W → W ⊆ exchangeCoord φ '' D →
      StrictConvexOn ℝ W (exchangeTransform φ D)) : StrictConvexOn ℝ D φ :=
  local_strictConvexOn_lift hD_open hD_conv hφ (fun z hz ↦ (hneg z hz).ne)
    fun _ _ hWo hWc hWD hBc hBD hBW ↦ ⟨hBc, fun _ hu₁ _ hu₂ hne_u _ _ ha hb hab ↦ by
      have hd := hφ.differentiableOn one_ne_zero
      have hinj := injOn_exchangeCoord_of_neg hD_open hD_conv hd hneg
      obtain ⟨hw, hw₁, hw₂, h1, h2, htail, hrhs⟩ := exchange_combo_facts hinj hWc hWD hBD hBW hu₁
        hu₂ ha.le hb.le hab
      have hpsi := (hloc _ hWo hWc hWD).2 hw₁ hw₂ (hinj.ne (hBD hu₁) (hBD hu₂) hne_u) ha hb hab
      rw [h1, h2, smul_eq_mul, smul_eq_mul] at hpsi
      exact hrhs ▸ (slice_lt_iff_of_neg hD_open hD_conv hd hneg (hBD (hBc hu₁ hu₂ ha.le hb.le hab))
        (exchangeInvCoord_mem hw) htail).mpr hpsi⟩

/-- Local-to-global converse under `∂_{u₀} φ < 0`: if `exchangeTransform φ D` is concave on
every open convex `W ⊆ exchangeCoord φ '' D`, then `φ` is concave on `D`. -/
theorem concaveOn_of_exchangeTransform_of_neg {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 1 φ D) (hneg : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) < 0)
    (hloc : ∀ W, IsOpen W → Convex ℝ W → W ⊆ exchangeCoord φ '' D →
      ConcaveOn ℝ W (exchangeTransform φ D)) : ConcaveOn ℝ D φ :=
  local_concaveOn_lift hD_open hD_conv hφ (fun z hz ↦ (hneg z hz).ne)
    fun _ _ hWo hWc hWD hBc hBD hBW ↦ ⟨hBc, fun _ hu₁ _ hu₂ _ _ ha hb hab ↦ by
      have hd := hφ.differentiableOn one_ne_zero
      obtain ⟨hw, hw₁, hw₂, h1, h2, htail, hlhs⟩ := exchange_combo_facts
        (injOn_exchangeCoord_of_neg hD_open hD_conv hd hneg) hWc hWD hBD hBW hu₁ hu₂ ha hb hab
      have hpsi := (hloc _ hWo hWc hWD).2 hw₁ hw₂ ha hb hab
      rw [h1, h2, smul_eq_mul, smul_eq_mul] at hpsi
      exact hlhs ▸ (slice_le_iff_of_neg hD_open hD_conv hd hneg (exchangeInvCoord_mem hw)
        (hBD (hBc hu₁ hu₂ ha hb hab)) (fun i ↦ (htail i).symm)).mpr hpsi⟩

/-- Local-to-global converse under `∂_{u₀} φ < 0`: if `exchangeTransform φ D` is strictly
concave on every open convex `W ⊆ exchangeCoord φ '' D`, then `φ` is strictly concave on `D`. -/
theorem strictConcaveOn_of_exchangeTransform_of_neg {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 1 φ D) (hneg : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) < 0)
    (hloc : ∀ W, IsOpen W → Convex ℝ W → W ⊆ exchangeCoord φ '' D →
      StrictConcaveOn ℝ W (exchangeTransform φ D)) : StrictConcaveOn ℝ D φ :=
  local_strictConcaveOn_lift hD_open hD_conv hφ (fun z hz ↦ (hneg z hz).ne)
    fun _ _ hWo hWc hWD hBc hBD hBW ↦ ⟨hBc, fun _ hu₁ _ hu₂ hne_u _ _ ha hb hab ↦ by
      have hd := hφ.differentiableOn one_ne_zero
      have hinj := injOn_exchangeCoord_of_neg hD_open hD_conv hd hneg
      obtain ⟨hw, hw₁, hw₂, h1, h2, htail, hlhs⟩ := exchange_combo_facts hinj hWc hWD hBD hBW hu₁
        hu₂ ha.le hb.le hab
      have hpsi := (hloc _ hWo hWc hWD).2 hw₁ hw₂ (hinj.ne (hBD hu₁) (hBD hu₂) hne_u) ha hb hab
      rw [h1, h2, smul_eq_mul, smul_eq_mul] at hpsi
      exact hlhs ▸ (slice_lt_iff_of_neg hD_open hD_conv hd hneg (exchangeInvCoord_mem hw)
        (hBD (hBc hu₁ hu₂ ha.le hb.le hab)) (fun i ↦ (htail i).symm)).mpr hpsi⟩

/-- Global `ConvexOn` equivalence when `exchangeCoord φ '' D` is convex and `∂_{u₀} φ < 0`. -/
theorem convexOn_exchangeTransform_iff_of_neg {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 1 φ D)
    (hneg : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) < 0)
    (hIm : Convex ℝ (exchangeCoord φ '' D)) :
    ConvexOn ℝ (exchangeCoord φ '' D) (exchangeTransform φ D) ↔ ConvexOn ℝ D φ :=
  ⟨fun h ↦ convexOn_of_exchangeTransform_of_neg hD_open hD_conv hφ hneg
      (fun _ _ hWc hWD ↦ ⟨hWc, fun _ hx _ hy _ _ ha hb hab ↦ h.2 (hWD hx) (hWD hy) ha hb hab⟩),
    fun h ↦ ConvexOn.exchangeTransform_of_neg hD_open (hφ.differentiableOn one_ne_zero) hneg
      h hIm Subset.rfl⟩

/-- Global `StrictConvexOn` equivalence when `exchangeCoord φ '' D` is convex and
`∂_{u₀} φ < 0`. -/
theorem strictConvexOn_exchangeTransform_iff_of_neg {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 1 φ D)
    (hneg : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) < 0)
    (hIm : Convex ℝ (exchangeCoord φ '' D)) :
    StrictConvexOn ℝ (exchangeCoord φ '' D) (exchangeTransform φ D) ↔ StrictConvexOn ℝ D φ :=
  ⟨fun h ↦ strictConvexOn_of_exchangeTransform_of_neg hD_open hD_conv hφ hneg
      (fun _ _ hWc hWD ↦ ⟨hWc, fun _ hx _ hy hne _ _ ha hb hab ↦
        h.2 (hWD hx) (hWD hy) hne ha hb hab⟩),
    fun h ↦ StrictConvexOn.exchangeTransform_of_neg hD_open (hφ.differentiableOn one_ne_zero)
      hneg h hIm Subset.rfl⟩

/-- Global `ConcaveOn` equivalence when `exchangeCoord φ '' D` is convex and `∂_{u₀} φ < 0`. -/
theorem concaveOn_exchangeTransform_iff_of_neg {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 1 φ D)
    (hneg : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) < 0)
    (hIm : Convex ℝ (exchangeCoord φ '' D)) :
    ConcaveOn ℝ (exchangeCoord φ '' D) (exchangeTransform φ D) ↔ ConcaveOn ℝ D φ :=
  ⟨fun h ↦ concaveOn_of_exchangeTransform_of_neg hD_open hD_conv hφ hneg
      (fun _ _ hWc hWD ↦ ⟨hWc, fun _ hx _ hy _ _ ha hb hab ↦ h.2 (hWD hx) (hWD hy) ha hb hab⟩),
    fun h ↦ ConcaveOn.exchangeTransform_of_neg hD_open (hφ.differentiableOn one_ne_zero) hneg
      h hIm Subset.rfl⟩

/-- Global `StrictConcaveOn` equivalence when `exchangeCoord φ '' D` is convex and
`∂_{u₀} φ < 0`. -/
theorem strictConcaveOn_exchangeTransform_iff_of_neg {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 1 φ D)
    (hneg : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) < 0)
    (hIm : Convex ℝ (exchangeCoord φ '' D)) :
    StrictConcaveOn ℝ (exchangeCoord φ '' D) (exchangeTransform φ D) ↔ StrictConcaveOn ℝ D φ :=
  ⟨fun h ↦ strictConcaveOn_of_exchangeTransform_of_neg hD_open hD_conv hφ hneg
      (fun _ _ hWc hWD ↦ ⟨hWc, fun _ hx _ hy hne _ _ ha hb hab ↦
        h.2 (hWD hx) (hWD hy) hne ha hb hab⟩),
    fun h ↦ StrictConcaveOn.exchangeTransform_of_neg hD_open (hφ.differentiableOn one_ne_zero)
      hneg h hIm Subset.rfl⟩

/-- Under `∂_{u₀} φ > 0`, convexity of `φ` on `D` transfers to concavity of `exchangeTransform φ D`
on any convex subset `W ⊆ exchangeCoord φ '' D`. -/
theorem ConvexOn.concaveOn_exchangeTransform_of_pos {D W : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hφ : DifferentiableOn ℝ φ D)
    (hpos : ∀ z ∈ D, 0 < fderiv ℝ φ z (EuclideanSpace.single 0 1))
    (hconv : ConvexOn ℝ D φ) (hW_conv : Convex ℝ W) (hWD : W ⊆ exchangeCoord φ '' D) :
    ConcaveOn ℝ W (exchangeTransform φ D) :=
  ⟨hW_conv, fun _ hw₁ _ hw₂ _ _ ha hb hab ↦ by
    have hw := hWD (hW_conv hw₁ hw₂ ha hb hab)
    have hle := hconv.2 (exchangeInvCoord_mem (hWD hw₁)) (exchangeInvCoord_mem (hWD hw₂)) ha hb hab
    simp only [smul_eq_mul] at hle; rw [← combo_phi_eq (hWD hw₁) (hWD hw₂) hw] at hle
    simpa [exchangeTransform_apply, smul_eq_mul] using
      (slice_le_iff_of_pos hD_open hconv.1 hφ hpos (hconv.1 (exchangeInvCoord_mem (hWD hw₁))
        (exchangeInvCoord_mem (hWD hw₂)) ha hb hab) (exchangeInvCoord_mem hw)
        (combo_tail_eq (hWD hw₁) (hWD hw₂) hw)).mp hle⟩

/-- Under `∂_{u₀} φ > 0`, strict convexity of `φ` on `D` transfers to strict concavity of
`exchangeTransform φ D` on any convex subset `W ⊆ exchangeCoord φ '' D`. -/
theorem StrictConvexOn.strictConcaveOn_exchangeTransform_of_pos
    {D W : Set (EuclideanSpace ℝ (Fin (n + 1)))} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hφ : DifferentiableOn ℝ φ D)
    (hpos : ∀ z ∈ D, 0 < fderiv ℝ φ z (EuclideanSpace.single 0 1))
    (hsc : StrictConvexOn ℝ D φ) (hW_conv : Convex ℝ W) (hWD : W ⊆ exchangeCoord φ '' D) :
    StrictConcaveOn ℝ W (exchangeTransform φ D) :=
  ⟨hW_conv, fun _ hw₁ _ hw₂ hne _ _ ha hb hab ↦ by
    have hw := hWD (hW_conv hw₁ hw₂ ha.le hb.le hab)
    have hlt := hsc.2 (exchangeInvCoord_mem (hWD hw₁)) (exchangeInvCoord_mem (hWD hw₂))
      (invCoord_ne_of_ne (hWD hw₁) (hWD hw₂) hne) ha hb hab
    simp only [smul_eq_mul] at hlt; rw [← combo_phi_eq (hWD hw₁) (hWD hw₂) hw] at hlt
    simpa [exchangeTransform_apply, smul_eq_mul] using
      (slice_lt_iff_of_pos hD_open hsc.1 hφ hpos (hsc.1 (exchangeInvCoord_mem (hWD hw₁))
        (exchangeInvCoord_mem (hWD hw₂)) ha.le hb.le hab) (exchangeInvCoord_mem hw)
        (combo_tail_eq (hWD hw₁) (hWD hw₂) hw)).mp hlt⟩

/-- Under `∂_{u₀} φ > 0`, concavity of `φ` on `D` transfers to convexity of `exchangeTransform φ D`
on any convex subset `W ⊆ exchangeCoord φ '' D`. -/
theorem ConcaveOn.convexOn_exchangeTransform_of_pos {D W : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hφ : DifferentiableOn ℝ φ D)
    (hpos : ∀ z ∈ D, 0 < fderiv ℝ φ z (EuclideanSpace.single 0 1))
    (hconc : ConcaveOn ℝ D φ) (hW_conv : Convex ℝ W) (hWD : W ⊆ exchangeCoord φ '' D) :
    ConvexOn ℝ W (exchangeTransform φ D) :=
  ⟨hW_conv, fun _ hw₁ _ hw₂ _ _ ha hb hab ↦ by
    have hw := hWD (hW_conv hw₁ hw₂ ha hb hab)
    have hge := hconc.2 (exchangeInvCoord_mem (hWD hw₁)) (exchangeInvCoord_mem (hWD hw₂)) ha hb hab
    simp only [smul_eq_mul] at hge; rw [← combo_phi_eq (hWD hw₁) (hWD hw₂) hw] at hge
    simpa [exchangeTransform_apply, smul_eq_mul] using
      (slice_le_iff_of_pos hD_open hconc.1 hφ hpos (exchangeInvCoord_mem hw)
        (hconc.1 (exchangeInvCoord_mem (hWD hw₁)) (exchangeInvCoord_mem (hWD hw₂)) ha hb hab)
        (fun i ↦ (combo_tail_eq (hWD hw₁) (hWD hw₂) hw i).symm)).mp hge⟩

/-- Under `∂_{u₀} φ > 0`, strict concavity of `φ` on `D` transfers to strict convexity of
`exchangeTransform φ D` on any convex subset `W ⊆ exchangeCoord φ '' D`. -/
theorem StrictConcaveOn.strictConvexOn_exchangeTransform_of_pos
    {D W : Set (EuclideanSpace ℝ (Fin (n + 1)))} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hφ : DifferentiableOn ℝ φ D)
    (hpos : ∀ z ∈ D, 0 < fderiv ℝ φ z (EuclideanSpace.single 0 1))
    (hsc : StrictConcaveOn ℝ D φ) (hW_conv : Convex ℝ W) (hWD : W ⊆ exchangeCoord φ '' D) :
    StrictConvexOn ℝ W (exchangeTransform φ D) :=
  ⟨hW_conv, fun _ hw₁ _ hw₂ hne _ _ ha hb hab ↦ by
    have hw := hWD (hW_conv hw₁ hw₂ ha.le hb.le hab)
    have hgt := hsc.2 (exchangeInvCoord_mem (hWD hw₁)) (exchangeInvCoord_mem (hWD hw₂))
      (invCoord_ne_of_ne (hWD hw₁) (hWD hw₂) hne) ha hb hab
    simp only [smul_eq_mul] at hgt; rw [← combo_phi_eq (hWD hw₁) (hWD hw₂) hw] at hgt
    simpa [exchangeTransform_apply, smul_eq_mul] using
      (slice_lt_iff_of_pos hD_open hsc.1 hφ hpos (exchangeInvCoord_mem hw)
        (hsc.1 (exchangeInvCoord_mem (hWD hw₁)) (exchangeInvCoord_mem (hWD hw₂)) ha.le hb.le hab)
        (fun i ↦ (combo_tail_eq (hWD hw₁) (hWD hw₂) hw i).symm)).mp hgt⟩

/-- Local-to-global converse under `∂_{u₀} φ > 0`: concavity of `exchangeTransform φ D` on every
open convex `W ⊆ exchangeCoord φ '' D` implies convexity of `φ` on `D`. -/
theorem convexOn_of_concaveOn_exchangeTransform_of_pos
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hφ : ContDiffOn ℝ 1 φ D)
    (hpos : ∀ z ∈ D, 0 < fderiv ℝ φ z (EuclideanSpace.single 0 1))
    (hloc : ∀ W, IsOpen W → Convex ℝ W → W ⊆ exchangeCoord φ '' D →
      ConcaveOn ℝ W (exchangeTransform φ D)) : ConvexOn ℝ D φ :=
  local_convexOn_lift hD_open hD_conv hφ (fun z hz ↦ (hpos z hz).ne')
    fun _ _ hWo hWc hWD hBc hBD hBW ↦ ⟨hBc, fun _ hu₁ _ hu₂ _ _ ha hb hab ↦ by
      have hd := hφ.differentiableOn one_ne_zero
      obtain ⟨hw, hw₁, hw₂, h1, h2, htail, hrhs⟩ := exchange_combo_facts
        (injOn_exchangeCoord_of_pos hD_open hD_conv hd hpos) hWc hWD hBD hBW hu₁ hu₂ ha hb hab
      have hpsi := (hloc _ hWo hWc hWD).2 hw₁ hw₂ ha hb hab
      rw [h1, h2, smul_eq_mul, smul_eq_mul] at hpsi
      exact hrhs ▸ (slice_le_iff_of_pos hD_open hD_conv hd hpos (hBD (hBc hu₁ hu₂ ha hb hab))
        (exchangeInvCoord_mem hw) htail).mpr hpsi⟩

/-- Local-to-global converse under `∂_{u₀} φ > 0`: strict concavity of `exchangeTransform φ D` on
every open convex `W ⊆ exchangeCoord φ '' D` implies strict convexity of `φ` on `D`. -/
theorem strictConvexOn_of_strictConcaveOn_exchangeTransform_of_pos
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hφ : ContDiffOn ℝ 1 φ D)
    (hpos : ∀ z ∈ D, 0 < fderiv ℝ φ z (EuclideanSpace.single 0 1))
    (hloc : ∀ W, IsOpen W → Convex ℝ W → W ⊆ exchangeCoord φ '' D →
      StrictConcaveOn ℝ W (exchangeTransform φ D)) : StrictConvexOn ℝ D φ :=
  local_strictConvexOn_lift hD_open hD_conv hφ (fun z hz ↦ (hpos z hz).ne')
    fun _ _ hWo hWc hWD hBc hBD hBW ↦ ⟨hBc, fun _ hu₁ _ hu₂ hne_u _ _ ha hb hab ↦ by
      have hd := hφ.differentiableOn one_ne_zero
      have hinj := injOn_exchangeCoord_of_pos hD_open hD_conv hd hpos
      obtain ⟨hw, hw₁, hw₂, h1, h2, htail, hrhs⟩ := exchange_combo_facts hinj hWc hWD hBD hBW hu₁
        hu₂ ha.le hb.le hab
      have hpsi := (hloc _ hWo hWc hWD).2 hw₁ hw₂ (hinj.ne (hBD hu₁) (hBD hu₂) hne_u) ha hb hab
      rw [h1, h2, smul_eq_mul, smul_eq_mul] at hpsi
      exact hrhs ▸ (slice_lt_iff_of_pos hD_open hD_conv hd hpos (hBD (hBc hu₁ hu₂ ha.le hb.le hab))
        (exchangeInvCoord_mem hw) htail).mpr hpsi⟩

/-- Local-to-global converse under `∂_{u₀} φ > 0`: convexity of `exchangeTransform φ D` on every
open convex `W ⊆ exchangeCoord φ '' D` implies concavity of `φ` on `D`. -/
theorem concaveOn_of_convexOn_exchangeTransform_of_pos
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hφ : ContDiffOn ℝ 1 φ D)
    (hpos : ∀ z ∈ D, 0 < fderiv ℝ φ z (EuclideanSpace.single 0 1))
    (hloc : ∀ W, IsOpen W → Convex ℝ W → W ⊆ exchangeCoord φ '' D →
      ConvexOn ℝ W (exchangeTransform φ D)) : ConcaveOn ℝ D φ :=
  local_concaveOn_lift hD_open hD_conv hφ (fun z hz ↦ (hpos z hz).ne')
    fun _ _ hWo hWc hWD hBc hBD hBW ↦ ⟨hBc, fun _ hu₁ _ hu₂ _ _ ha hb hab ↦ by
      have hd := hφ.differentiableOn one_ne_zero
      obtain ⟨hw, hw₁, hw₂, h1, h2, htail, hlhs⟩ := exchange_combo_facts
        (injOn_exchangeCoord_of_pos hD_open hD_conv hd hpos) hWc hWD hBD hBW hu₁ hu₂ ha hb hab
      have hpsi := (hloc _ hWo hWc hWD).2 hw₁ hw₂ ha hb hab
      rw [h1, h2, smul_eq_mul, smul_eq_mul] at hpsi
      exact hlhs ▸ (slice_le_iff_of_pos hD_open hD_conv hd hpos (exchangeInvCoord_mem hw)
        (hBD (hBc hu₁ hu₂ ha hb hab)) (fun i ↦ (htail i).symm)).mpr hpsi⟩

/-- Local-to-global converse under `∂_{u₀} φ > 0`: strict convexity of `exchangeTransform φ D` on
every open convex `W ⊆ exchangeCoord φ '' D` implies strict concavity of `φ` on `D`. -/
theorem strictConcaveOn_of_strictConvexOn_exchangeTransform_of_pos
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hφ : ContDiffOn ℝ 1 φ D)
    (hpos : ∀ z ∈ D, 0 < fderiv ℝ φ z (EuclideanSpace.single 0 1))
    (hloc : ∀ W, IsOpen W → Convex ℝ W → W ⊆ exchangeCoord φ '' D →
      StrictConvexOn ℝ W (exchangeTransform φ D)) : StrictConcaveOn ℝ D φ :=
  local_strictConcaveOn_lift hD_open hD_conv hφ (fun z hz ↦ (hpos z hz).ne')
    fun _ _ hWo hWc hWD hBc hBD hBW ↦ ⟨hBc, fun _ hu₁ _ hu₂ hne_u _ _ ha hb hab ↦ by
      have hd := hφ.differentiableOn one_ne_zero
      have hinj := injOn_exchangeCoord_of_pos hD_open hD_conv hd hpos
      obtain ⟨hw, hw₁, hw₂, h1, h2, htail, hlhs⟩ := exchange_combo_facts hinj hWc hWD hBD hBW hu₁
        hu₂ ha.le hb.le hab
      have hpsi := (hloc _ hWo hWc hWD).2 hw₁ hw₂ (hinj.ne (hBD hu₁) (hBD hu₂) hne_u) ha hb hab
      rw [h1, h2, smul_eq_mul, smul_eq_mul] at hpsi
      exact hlhs ▸ (slice_lt_iff_of_pos hD_open hD_conv hd hpos (exchangeInvCoord_mem hw)
        (hBD (hBc hu₁ hu₂ ha.le hb.le hab)) (fun i ↦ (htail i).symm)).mpr hpsi⟩

/-- Global switched equivalence when `exchangeCoord φ '' D` is convex and `∂_{u₀} φ > 0`:
`ConcaveOn (exchangeCoord φ '' D) (exchangeTransform φ D) ↔ ConvexOn D φ`. -/
theorem concaveOn_exchangeTransform_iff_convexOn_of_pos
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hφ : ContDiffOn ℝ 1 φ D)
    (hpos : ∀ z ∈ D, 0 < fderiv ℝ φ z (EuclideanSpace.single 0 1))
    (hIm : Convex ℝ (exchangeCoord φ '' D)) :
    ConcaveOn ℝ (exchangeCoord φ '' D) (exchangeTransform φ D) ↔ ConvexOn ℝ D φ :=
  ⟨fun h ↦ convexOn_of_concaveOn_exchangeTransform_of_pos hD_open hD_conv hφ hpos
      (fun _ _ hWc hWD ↦ ⟨hWc, fun _ hx _ hy _ _ ha hb hab ↦ h.2 (hWD hx) (hWD hy) ha hb hab⟩),
    fun h ↦ ConvexOn.concaveOn_exchangeTransform_of_pos hD_open (hφ.differentiableOn one_ne_zero)
      hpos h hIm Subset.rfl⟩

/-- Global switched equivalence when `exchangeCoord φ '' D` is convex and `∂_{u₀} φ > 0`:
`StrictConcaveOn (exchangeCoord φ '' D) (exchangeTransform φ D) ↔ StrictConvexOn D φ`. -/
theorem strictConcaveOn_exchangeTransform_iff_strictConvexOn_of_pos
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hφ : ContDiffOn ℝ 1 φ D)
    (hpos : ∀ z ∈ D, 0 < fderiv ℝ φ z (EuclideanSpace.single 0 1))
    (hIm : Convex ℝ (exchangeCoord φ '' D)) :
    StrictConcaveOn ℝ (exchangeCoord φ '' D) (exchangeTransform φ D) ↔ StrictConvexOn ℝ D φ :=
  ⟨fun h ↦ strictConvexOn_of_strictConcaveOn_exchangeTransform_of_pos hD_open hD_conv hφ hpos
      (fun _ _ hWc hWD ↦ ⟨hWc, fun _ hx _ hy hne _ _ ha hb hab ↦
        h.2 (hWD hx) (hWD hy) hne ha hb hab⟩),
    fun h ↦ StrictConvexOn.strictConcaveOn_exchangeTransform_of_pos hD_open
      (hφ.differentiableOn one_ne_zero) hpos h hIm Subset.rfl⟩

/-- Global switched equivalence when `exchangeCoord φ '' D` is convex and `∂_{u₀} φ > 0`:
`ConvexOn (exchangeCoord φ '' D) (exchangeTransform φ D) ↔ ConcaveOn D φ`. -/
theorem convexOn_exchangeTransform_iff_concaveOn_of_pos
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hφ : ContDiffOn ℝ 1 φ D)
    (hpos : ∀ z ∈ D, 0 < fderiv ℝ φ z (EuclideanSpace.single 0 1))
    (hIm : Convex ℝ (exchangeCoord φ '' D)) :
    ConvexOn ℝ (exchangeCoord φ '' D) (exchangeTransform φ D) ↔ ConcaveOn ℝ D φ :=
  ⟨fun h ↦ concaveOn_of_convexOn_exchangeTransform_of_pos hD_open hD_conv hφ hpos
      (fun _ _ hWc hWD ↦ ⟨hWc, fun _ hx _ hy _ _ ha hb hab ↦ h.2 (hWD hx) (hWD hy) ha hb hab⟩),
    fun h ↦ ConcaveOn.convexOn_exchangeTransform_of_pos hD_open (hφ.differentiableOn one_ne_zero)
      hpos h hIm Subset.rfl⟩

/-- Global switched equivalence when `exchangeCoord φ '' D` is convex and `∂_{u₀} φ > 0`:
`StrictConvexOn (exchangeCoord φ '' D) (exchangeTransform φ D) ↔ StrictConcaveOn D φ`. -/
theorem strictConvexOn_exchangeTransform_iff_strictConcaveOn_of_pos
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hφ : ContDiffOn ℝ 1 φ D)
    (hpos : ∀ z ∈ D, 0 < fderiv ℝ φ z (EuclideanSpace.single 0 1))
    (hIm : Convex ℝ (exchangeCoord φ '' D)) :
    StrictConvexOn ℝ (exchangeCoord φ '' D) (exchangeTransform φ D) ↔ StrictConcaveOn ℝ D φ :=
  ⟨fun h ↦ strictConcaveOn_of_strictConvexOn_exchangeTransform_of_pos hD_open hD_conv hφ hpos
      (fun _ _ hWc hWD ↦ ⟨hWc, fun _ hx _ hy hne _ _ ha hb hab ↦
        h.2 (hWD hx) (hWD hy) hne ha hb hab⟩),
    fun h ↦ StrictConcaveOn.strictConvexOn_exchangeTransform_of_pos hD_open
      (hφ.differentiableOn one_ne_zero) hpos h hIm Subset.rfl⟩

/-- **Non-convex image counterexample**: there exist an open, convex, nonempty box
`D ⊆ EuclideanSpace ℝ (Fin 2)` and a $C^\infty$ uniformly positive-convex function `φ` with
`∂_{u₀} φ < 0` everywhere on `D`, such that `exchangeCoord φ '' D` is not convex. -/
theorem not_convex_exchangeCoord_image :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 2))) (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsOpen D ∧ Convex ℝ D ∧ D.Nonempty ∧ ContDiff ℝ ⊤ φ ∧ IsUnifPosConvexOn D φ ∧
        (∀ u ∈ D, fderiv ℝ φ u (EuclideanSpace.single 0 1) < 0) ∧
        ¬ Convex ℝ (exchangeCoord φ '' D) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let D : Set (EuclideanSpace ℝ (Fin 2)) :=
    (p0 ⁻¹' Ioo (0 : ℝ) 1) ∩ (p1 ⁻¹' Ioo (-1 : ℝ) 1)
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ -3 * p0 u + (p0 u) ^ 2 + 3 * (p1 u) ^ 2
  have hD_open : IsOpen D :=
    (isOpen_Ioo.preimage p0.continuous).inter (isOpen_Ioo.preimage p1.continuous)
  have hD_conv : Convex ℝ D :=
    ((convex_Ioo (0 : ℝ) 1).linear_preimage p0.toLinearMap).inter
      ((convex_Ioo (-1 : ℝ) 1).linear_preimage p1.toLinearMap)
  have hD_ne : D.Nonempty := ⟨WithLp.toLp 2 ![1 / 2, 0], by simp [D, p0, p1]; norm_num⟩
  have hφ_smooth : ContDiff ℝ ⊤ φ :=
    ((contDiff_const.mul p0.contDiff).add (p0.contDiff.pow 2)).add
      (contDiff_const.mul (p1.contDiff.pow 2))
  have hfd1 : ∀ u, HasFDerivAt φ ((-3 + 2 * p0 u) • p0 + (6 * p1 u) • p1) u := fun u ↦
    (((p0.hasFDerivAt.const_mul (-3 : ℝ)).add
      ((hasDerivAt_pow 2 (p0 u)).comp_hasFDerivAt u p0.hasFDerivAt)).congr_fderiv
      (by ext v; simp; ring)).add
      ((((hasDerivAt_pow 2 (p1 u)).comp_hasFDerivAt u p1.hasFDerivAt).const_mul
        (3 : ℝ)).congr_fderiv (by ext v; simp; ring))
  have hneg : ∀ u ∈ D, fderiv ℝ φ u (EuclideanSpace.single 0 1) < 0 := fun u hu ↦ by
    rw [(hfd1 u).fderiv]; simp [p0, p1, EuclideanSpace.proj]
    linarith [show u.ofLp 0 < 1 from hu.1.2]
  have hfd2 : ∀ u, HasFDerivAt (fderiv ℝ φ) ((2 • p0).smulRight p0 + (6 • p1).smulRight p1) u :=
    fun u ↦ by
      rw [show fderiv ℝ φ = fun z ↦ (-3 + 2 * p0 z) • p0 + (6 * p1 z) • p1 from
        funext fun z ↦ (hfd1 z).fderiv]
      exact ((((p0.hasFDerivAt.const_mul (2 : ℝ)).const_add (-3 : ℝ)).smul_const p0).congr_fderiv
        (by ext v w; simp)).add
        (((p1.hasFDerivAt.const_mul (6 : ℝ)).smul_const p1).congr_fderiv (by ext v w; simp))
  have hhess : ∀ u, hessianMat φ u = Matrix.of ![![(2 : ℝ), 0], ![0, 6]] := fun u ↦ by
    ext i j; rw [hessianMat_apply, (hfd2 u).fderiv]
    fin_cases i <;> fin_cases j <;> simp [p0, p1, EuclideanSpace.proj]
  have hunif : IsUnifPosConvexOn D φ := by
    rw [isUnifPosConvexOn_iff]
    refine ⟨fun u _ ↦ by rw [hhess u]; ext i j; fin_cases i <;> fin_cases j <;> simp,
      2, by norm_num, fun u _ x ↦ ?_⟩
    rw [hhess u, EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x.ofLp 1)]
  refine ⟨D, φ, hD_open, hD_conv, hD_ne, hφ_smooth, hunif, hneg, fun hIm ↦ ?_⟩
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -3 / 4]
  let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 3 / 4]
  obtain ⟨u, hu, heq⟩ := hIm
    (Set.mem_image_of_mem _ (show u₁ ∈ D by simp [D, p0, p1, u₁]; norm_num))
    (Set.mem_image_of_mem _ (show u₂ ∈ D by simp [D, p0, p1, u₂]; norm_num))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h1 : u.ofLp 1 = 0 := by
    have he1 := congrArg (fun z ↦ z.ofLp (0 : Fin 1).succ) heq
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      exchangeCoord_ofLp_succ] at he1
    have ha : u₁.ofLp (0 : Fin 1).succ = -3 / 4 := by simp [u₁]
    have hb : u₂.ofLp (0 : Fin 1).succ = 3 / 4 := by simp [u₂]
    change u.ofLp (0 : Fin 1).succ = 0; linarith
  have h0 : φ u = 7 / 16 := by
    have he0 := congrArg (fun z ↦ z.ofLp 0) heq; simp [exchangeCoord_apply] at he0
    have hphi1 : φ u₁ = 7 / 16 := by simp [φ, p0, p1, EuclideanSpace.proj, u₁]; norm_num
    have hphi2 : φ u₂ = 7 / 16 := by simp [φ, p0, p1, EuclideanSpace.proj, u₂]; norm_num
    linarith
  have hu_neg : φ u < 0 := by
    rw [show φ u = u.ofLp 0 * (u.ofLp 0 - 3) by simp [φ, p0, p1, EuclideanSpace.proj, h1]; ring]
    exact mul_neg_of_pos_of_neg (show 0 < u.ofLp 0 from hu.1.1)
      (by linarith [show u.ofLp 0 < 1 from hu.1.2])
  linarith

end FirstOrderConvexityEquivalences

section HessianCongruence

variable {n : ℕ}

/-- Congruence matrix `N(u)` for `exchangeCoord φ` at `u`, whose columns are the images of the
standard basis vectors under `fderiv ℝ (exchangeCoord φ) u`. -/
noncomputable def exchangeCongruenceMat (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then fderiv ℝ φ u (EuclideanSpace.single j 1) else if i = j then 1 else 0

theorem exchangeCongruenceMat_def (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) :
    exchangeCongruenceMat φ u = Matrix.of fun i j ↦
      if i = 0 then fderiv ℝ φ u (EuclideanSpace.single j 1) else if i = j then 1 else 0 := by
  rw [exchangeCongruenceMat]

@[simp, grind =] theorem exchangeCongruenceMat_apply (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) (i j : Fin (n + 1)) :
    exchangeCongruenceMat φ u i j =
      if i = 0 then fderiv ℝ φ u (EuclideanSpace.single j 1) else if i = j then 1 else 0 := by
  rw [exchangeCongruenceMat]; rfl

/-- Determinant of `exchangeCongruenceMat φ u` equals `∂_{u₀} φ u`. -/
theorem exchangeCongruenceMat_det (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) :
    (exchangeCongruenceMat φ u).det = fderiv ℝ φ u (EuclideanSpace.single 0 1) := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hsub : ((exchangeCongruenceMat φ u).submatrix (Fin.succAbove 0) Fin.succ) = 1 := by
    ext i j; simp [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_ne_zero, Matrix.one_apply]
  rw [hsub, Matrix.det_one]; simp [Fin.succ_ne_zero]

/-- Invertibility (`IsUnit det`) of `exchangeCongruenceMat φ u` when `∂_{u₀} φ u ≠ 0`. -/
theorem isUnit_det_exchangeCongruenceMat {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hne : fderiv ℝ φ u (EuclideanSpace.single 0 1) ≠ 0) :
    IsUnit (exchangeCongruenceMat φ u).det := by
  rw [exchangeCongruenceMat_det]; exact isUnit_iff_ne_zero.mpr hne

/-- Coordinate-free second-derivative identity for `ψ = exchangeTransform φ D` at `w = Φ u`:
`D²ψ(Φ u)(DΦ(u) z₁, DΦ(u) z₂) = -(∂_{u₀} φ u)⁻¹ * D²φ(u)(z₁, z₂)`. -/
theorem sndFDeriv_exchangeTransform_comp {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hne : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) ≠ 0)
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ D)
    (z₁ z₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (fderiv ℝ (exchangeTransform φ D)) (exchangeCoord φ u)
        (fderiv ℝ (exchangeCoord φ) u z₁) (fderiv ℝ (exchangeCoord φ) u z₂) =
      -(fderiv ℝ φ u (EuclideanSpace.single 0 1))⁻¹ * fderiv ℝ (fderiv ℝ φ) u z₁ z₂ := by
  have hφ1 : ContDiffOn ℝ 1 φ D := hφ.of_le (by norm_num)
  have hinj := injOn_exchangeCoord hD_open hD_conv hφ1 hne
  have hIm_open := isOpen_exchangeCoord_image hD_open hφ1 hne
  have hψ_c2 := contDiffOn_exchangeTransform (k := 2) (by norm_num) hD_open hD_conv hφ hne
  have hψ_at := hψ_c2.contDiffAt (hIm_open.mem_nhds (Set.mem_image_of_mem _ hu))
  have hφ_at := hφ.contDiffAt (hD_open.mem_nhds hu)
  have hPhi_der : HasFDerivAt (exchangeCoord φ) (fderiv ℝ (exchangeCoord φ) u) u :=
    ((contDiffAt_exchangeCoord hφ_at).differentiableAt (by norm_num)).hasFDerivAt
  have hf1 := (((hψ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt).comp u hPhi_der
  let ins0 : (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :=
    ({ toFun := fun ℓ ↦ ℓ.smulRight (EuclideanSpace.single 0 (1 : ℝ))
       map_add' := fun a b ↦ by ext v j; simp only [add_apply, ContinuousLinearMap.smulRight_apply,
         WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
       map_smul' := fun c a ↦ by ext v j; simp } :
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      ).toContinuousLinearMap
  have hfPhi_ev : fderiv ℝ (exchangeCoord φ) =ᶠ[𝓝 u]
      fun z ↦ ins0 (fderiv ℝ φ z) + exchangeFDerivCLM 0 := by
    filter_upwards [hD_open.mem_nhds hu] with z hz
    rw [(hasFDerivAt_exchangeCoord (((hφ.contDiffAt (hD_open.mem_nhds hz)).differentiableAt
      (by norm_num)).hasFDerivAt)).fderiv]
    ext v j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [ins0]
  have hf2 := ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1))) z₂).hasFDerivAt.comp
    u ((ins0.hasFDerivAt.comp u (((hφ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt)).add_const (exchangeFDerivCLM 0))).congr_of_eventuallyEq
    (hfPhi_ev.mono fun z hz ↦ congrArg (· z₂) hz)
  have hcomp_ev : ∀ᶠ z in 𝓝 u, fderiv ℝ (exchangeTransform φ D) (exchangeCoord φ z)
      (fderiv ℝ (exchangeCoord φ) z z₂) = z₂.ofLp 0 := by
    filter_upwards [hD_open.mem_nhds hu] with z hz
    have hψΦ : (exchangeTransform φ D) ∘ (exchangeCoord φ) =ᶠ[𝓝 z]
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) := by
      filter_upwards [hD_open.mem_nhds hz] with x hx; exact exchangeTransform_exchangeCoord hinj hx
    have hch := ((hψ_c2.contDiffAt (hIm_open.mem_nhds
      (Set.mem_image_of_mem _ hz))).differentiableAt (by norm_num)).hasFDerivAt.comp z
      ((contDiffAt_exchangeCoord (hφ.contDiffAt (hD_open.mem_nhds hz))).differentiableAt
        (by norm_num)).hasFDerivAt
    have hp0 : fderiv ℝ ((exchangeTransform φ D) ∘ (exchangeCoord φ)) z =
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)) := by
      rw [hψΦ.fderiv_eq]; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt.fderiv
    simpa [EuclideanSpace.proj] using DFunLike.congr_fun (hch.fderiv.symm.trans hp0) z₂
  have heq0 := DFunLike.congr_fun ((hf1.clm_apply hf2).unique
    ((hasFDerivAt_const (z₂.ofLp 0) u).congr_of_eventuallyEq hcomp_ev)) z₁
  have hpsi_e0 : fderiv ℝ (exchangeTransform φ D) (exchangeCoord φ u) (EuclideanSpace.single 0 1) =
      (fderiv ℝ φ u (EuclideanSpace.single 0 1))⁻¹ := by
    rw [(hasFDerivAt_exchangeTransform hD_open hD_conv hφ1 hne hu).fderiv]
    simp [smul_apply, sub_apply, sum_apply, EuclideanSpace.proj, Fin.succ_ne_zero]
  simp only [add_apply, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply, zero_apply] at heq0
  have hins0 : ins0 (fderiv ℝ (fderiv ℝ φ) u z₁) z₂ =
      fderiv ℝ (fderiv ℝ φ) u z₁ z₂ • EuclideanSpace.single 0 (1 : ℝ) := by simp [ins0]
  rw [hins0, map_smul, smul_eq_mul, hpsi_e0] at heq0; linarith

/-- **Hessian congruence under coordinate exchange**: for $C^2$ `φ` on open convex `D` with
`∂_{u₀} φ ≠ 0`, `(N u)ᵀ * hessianMat (exchangeTransform φ D) (exchangeCoord φ u) * N u =
-(∂_{u₀} φ u)⁻¹ • hessianMat φ u`, where `N u = exchangeCongruenceMat φ u`. -/
theorem hessianMat_exchangeTransform_congruence {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hne : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) ≠ 0)
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ D) :
    (exchangeCongruenceMat φ u)ᵀ *
        hessianMat (exchangeTransform φ D) (exchangeCoord φ u) * exchangeCongruenceMat φ u =
      -(fderiv ℝ φ u (EuclideanSpace.single 0 1))⁻¹ • hessianMat φ u := by
  have hPhi_fd : fderiv ℝ (exchangeCoord φ) u = exchangeFDerivCLM (fderiv ℝ φ u) :=
    (hasFDerivAt_exchangeCoord
      (((hφ.contDiffAt (hD_open.mem_nhds hu)).differentiableAt (by norm_num)).hasFDerivAt)).fderiv
  have hcol : ∀ k : Fin (n + 1),
      (fderiv ℝ (exchangeCoord φ) u (EuclideanSpace.single k 1)).ofLp =
        (exchangeCongruenceMat φ u).col k := fun k ↦ by
    ext r; rw [hPhi_fd, exchangeFDerivCLM_apply, WithLp.ofLp_toLp, Matrix.col_apply,
      exchangeCongruenceMat_apply]
    refine Fin.cases ?_ (fun i ↦ ?_) r <;> simp [Fin.succ_ne_zero, eq_comm]
  ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hcongr_ij :
      ∑ r : Fin (n + 1), (exchangeCongruenceMat φ u)ᵀ i r *
          (hessianMat (exchangeTransform φ D) (exchangeCoord φ u) *
            exchangeCongruenceMat φ u) r j =
        (exchangeCongruenceMat φ u).col i ⬝ᵥ
          (hessianMat (exchangeTransform φ D) (exchangeCoord φ u) *ᵥ
            (exchangeCongruenceMat φ u).col j) := by
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply]
  rw [hcongr_ij, ← hcol i, ← hcol j, ← fderiv_fderiv_eq_dotProduct_hessianMat,
    sndFDeriv_exchangeTransform_comp hD_open hD_conv hφ hne hu]
  simp [hessianMat_apply]

/-- Hessian congruence evaluated at `w ∈ exchangeCoord φ '' D` via `u = exchangeInvCoord φ D w`. -/
theorem hessianMat_exchangeTransform_congruence_of_mem
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hφ : ContDiffOn ℝ 2 φ D)
    (hne : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) ≠ 0)
    {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : w ∈ exchangeCoord φ '' D) :
    let u := exchangeInvCoord φ D w
    (exchangeCongruenceMat φ u)ᵀ * hessianMat (exchangeTransform φ D) w *
        exchangeCongruenceMat φ u =
      -(fderiv ℝ φ u (EuclideanSpace.single 0 1))⁻¹ • hessianMat φ u := by
  dsimp only
  have heq :=
    hessianMat_exchangeTransform_congruence hD_open hD_conv hφ hne (exchangeInvCoord_mem hw)
  rwa [exchangeCoord_exchangeInvCoord hw] at heq

private lemma smul_posDef_iff_of_pos {m : ℕ} {c : ℝ} (hc : 0 < c) {H : Matrix (Fin m) (Fin m) ℝ} :
    (c • H).PosDef ↔ H.PosDef :=
  ⟨fun h ↦ by
      simpa [smul_smul, hc.ne'] using Matrix.smul_posDef_of_pos (inv_pos.mpr hc) h,
    Matrix.smul_posDef_of_pos hc⟩

private lemma smul_posSemidef_iff_of_pos {m : ℕ} {c : ℝ} (hc : 0 < c)
    {H : Matrix (Fin m) (Fin m) ℝ} : (c • H).PosSemidef ↔ H.PosSemidef :=
  ⟨fun h ↦ by
      simpa [smul_smul, hc.ne'] using Matrix.smul_posSemidef_of_nonneg (inv_pos.mpr hc).le h,
    Matrix.smul_posSemidef_of_nonneg hc.le⟩

private lemma forall_image_iff {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Pψ Pφ : EuclideanSpace ℝ (Fin (n + 1)) → Prop}
    (hpt : ∀ u ∈ D, Pψ (exchangeCoord φ u) ↔ Pφ u) :
    (∀ w ∈ exchangeCoord φ '' D, Pψ w) ↔ (∀ u ∈ D, Pφ u) :=
  ⟨fun h u hu ↦ (hpt u hu).mp (h _ (Set.mem_image_of_mem _ hu)),
    fun h _ ⟨u, hu, heq⟩ ↦ heq ▸ (hpt u hu).mpr (h u hu)⟩

private lemma exchange_smul_eq (s t a : ℝ) (ht : t * t = 1)
    (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    s • (-a⁻¹ • H) = (-(s * t) * a⁻¹) • (t • H) := by
  rw [smul_smul, smul_smul]; congr 1; rw [← mul_one (s * -a⁻¹), ← ht]; ring

private lemma exchange_posDef_iff {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hne : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) ≠ 0)
    (s t : ℝ) (ht : t * t = 1)
    (hsign : ∀ u ∈ D, 0 < -(s * t) * (fderiv ℝ φ u (EuclideanSpace.single 0 1))⁻¹) :
    (∀ w ∈ exchangeCoord φ '' D, (s • hessianMat (exchangeTransform φ D) w).PosDef) ↔
      ∀ u ∈ D, (t • hessianMat φ u).PosDef := by
  refine forall_image_iff fun u hu ↦ ?_
  rw [← Matrix.posDef_congruence_iff_of_isUnit_det (isUnit_det_exchangeCongruenceMat (hne u hu)),
    Matrix.mul_smul, Matrix.smul_mul, hessianMat_exchangeTransform_congruence hD_open hD_conv hφ
      hne hu, exchange_smul_eq s t _ ht, smul_posDef_iff_of_pos (hsign u hu)]

private lemma exchange_posSemidef_iff {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hne : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) ≠ 0)
    (s t : ℝ) (ht : t * t = 1)
    (hsign : ∀ u ∈ D, 0 < -(s * t) * (fderiv ℝ φ u (EuclideanSpace.single 0 1))⁻¹) :
    (∀ w ∈ exchangeCoord φ '' D, (s • hessianMat (exchangeTransform φ D) w).PosSemidef) ↔
      ∀ u ∈ D, (t • hessianMat φ u).PosSemidef := by
  refine forall_image_iff fun u hu ↦ ?_
  rw [← Matrix.posSemidef_congruence_iff_of_isUnit_det
      (isUnit_det_exchangeCongruenceMat (hne u hu)), Matrix.mul_smul, Matrix.smul_mul,
    hessianMat_exchangeTransform_congruence hD_open hD_conv hφ hne hu,
    exchange_smul_eq s t _ ht, smul_posSemidef_iff_of_pos (hsign u hu)]

/-- Under `∂_{u₀} φ < 0`, `IsPosConvexOn (exchangeCoord φ '' D) (exchangeTransform φ D)` is
equivalent to `IsPosConvexOn D φ`. -/
theorem isPosConvexOn_exchangeTransform_iff_of_neg {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hneg : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) < 0) :
    IsPosConvexOn (exchangeCoord φ '' D) (exchangeTransform φ D) ↔ IsPosConvexOn D φ := by
  simpa only [isPosConvexOn_iff, one_smul] using exchange_posDef_iff hD_open hD_conv hφ
    (fun z hz ↦ (hneg z hz).ne) 1 1 (by norm_num) (fun u hu ↦ by simpa using hneg u hu)

/-- Under `∂_{u₀} φ < 0`, `IsNegConcaveOn (exchangeCoord φ '' D) (exchangeTransform φ D)` is
equivalent to `IsNegConcaveOn D φ`. -/
theorem isNegConcaveOn_exchangeTransform_iff_of_neg {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hneg : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) < 0) :
    IsNegConcaveOn (exchangeCoord φ '' D) (exchangeTransform φ D) ↔ IsNegConcaveOn D φ := by
  simpa only [isNegConcaveOn_iff, neg_one_smul] using exchange_posDef_iff hD_open hD_conv hφ
    (fun z hz ↦ (hneg z hz).ne) (-1) (-1) (by norm_num) (fun u hu ↦ by simpa using hneg u hu)

/-- Under `∂_{u₀} φ < 0`, `IsPosSemidefHessianOn (exchangeCoord φ '' D) (exchangeTransform φ D)` is
equivalent to `IsPosSemidefHessianOn D φ`. -/
theorem isPosSemidefHessianOn_exchangeTransform_iff_of_neg
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hφ : ContDiffOn ℝ 2 φ D)
    (hneg : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) < 0) :
    IsPosSemidefHessianOn (exchangeCoord φ '' D) (exchangeTransform φ D) ↔
      IsPosSemidefHessianOn D φ := by
  simpa only [isPosSemidefHessianOn_iff, one_smul] using exchange_posSemidef_iff hD_open hD_conv
    hφ (fun z hz ↦ (hneg z hz).ne) 1 1 (by norm_num) (fun u hu ↦ by simpa using hneg u hu)

/-- Under `∂_{u₀} φ < 0`, `IsNegSemidefHessianOn (exchangeCoord φ '' D) (exchangeTransform φ D)` is
equivalent to `IsNegSemidefHessianOn D φ`. -/
theorem isNegSemidefHessianOn_exchangeTransform_iff_of_neg
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hφ : ContDiffOn ℝ 2 φ D)
    (hneg : ∀ z ∈ D, fderiv ℝ φ z (EuclideanSpace.single 0 1) < 0) :
    IsNegSemidefHessianOn (exchangeCoord φ '' D) (exchangeTransform φ D) ↔
      IsNegSemidefHessianOn D φ := by
  simpa only [isNegSemidefHessianOn_iff, neg_one_smul] using exchange_posSemidef_iff hD_open
    hD_conv hφ (fun z hz ↦ (hneg z hz).ne) (-1) (-1) (by norm_num)
    (fun u hu ↦ by simpa using hneg u hu)

/-- Under `∂_{u₀} φ > 0`, `IsPosConvexOn (exchangeCoord φ '' D) (exchangeTransform φ D)` is
equivalent to `IsNegConcaveOn D φ`. -/
theorem isPosConvexOn_exchangeTransform_iff_isNegConcaveOn_of_pos
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hφ : ContDiffOn ℝ 2 φ D)
    (hpos : ∀ z ∈ D, 0 < fderiv ℝ φ z (EuclideanSpace.single 0 1)) :
    IsPosConvexOn (exchangeCoord φ '' D) (exchangeTransform φ D) ↔ IsNegConcaveOn D φ := by
  simpa only [isPosConvexOn_iff, isNegConcaveOn_iff, one_smul, neg_one_smul] using
    exchange_posDef_iff hD_open hD_conv hφ (fun z hz ↦ (hpos z hz).ne') 1 (-1) (by norm_num)
      (fun u hu ↦ by simpa using hpos u hu)

/-- Under `∂_{u₀} φ > 0`, `IsNegConcaveOn (exchangeCoord φ '' D) (exchangeTransform φ D)` is
equivalent to `IsPosConvexOn D φ`. -/
theorem isNegConcaveOn_exchangeTransform_iff_isPosConvexOn_of_pos
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hφ : ContDiffOn ℝ 2 φ D)
    (hpos : ∀ z ∈ D, 0 < fderiv ℝ φ z (EuclideanSpace.single 0 1)) :
    IsNegConcaveOn (exchangeCoord φ '' D) (exchangeTransform φ D) ↔ IsPosConvexOn D φ := by
  simpa only [isNegConcaveOn_iff, isPosConvexOn_iff, one_smul, neg_one_smul] using
    exchange_posDef_iff hD_open hD_conv hφ (fun z hz ↦ (hpos z hz).ne') (-1) 1 (by norm_num)
      (fun u hu ↦ by simpa using hpos u hu)

/-- Under `∂_{u₀} φ > 0`, `IsPosSemidefHessianOn (exchangeCoord φ '' D) (exchangeTransform φ D)` is
equivalent to `IsNegSemidefHessianOn D φ`. -/
theorem isPosSemidefHessianOn_exchangeTransform_iff_isNegSemidefHessianOn_of_pos
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hφ : ContDiffOn ℝ 2 φ D)
    (hpos : ∀ z ∈ D, 0 < fderiv ℝ φ z (EuclideanSpace.single 0 1)) :
    IsPosSemidefHessianOn (exchangeCoord φ '' D) (exchangeTransform φ D) ↔
      IsNegSemidefHessianOn D φ := by
  simpa only [isPosSemidefHessianOn_iff, isNegSemidefHessianOn_iff, one_smul, neg_one_smul] using
    exchange_posSemidef_iff hD_open hD_conv hφ (fun z hz ↦ (hpos z hz).ne') 1 (-1) (by norm_num)
      (fun u hu ↦ by simpa using hpos u hu)

/-- Under `∂_{u₀} φ > 0`, `IsNegSemidefHessianOn (exchangeCoord φ '' D) (exchangeTransform φ D)` is
equivalent to `IsPosSemidefHessianOn D φ`. -/
theorem isNegSemidefHessianOn_exchangeTransform_iff_isPosSemidefHessianOn_of_pos
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hφ : ContDiffOn ℝ 2 φ D)
    (hpos : ∀ z ∈ D, 0 < fderiv ℝ φ z (EuclideanSpace.single 0 1)) :
    IsNegSemidefHessianOn (exchangeCoord φ '' D) (exchangeTransform φ D) ↔
      IsPosSemidefHessianOn D φ := by
  simpa only [isNegSemidefHessianOn_iff, isPosSemidefHessianOn_iff, one_smul, neg_one_smul] using
    exchange_posSemidef_iff hD_open hD_conv hφ (fun z hz ↦ (hpos z hz).ne') (-1) 1 (by norm_num)
      (fun u hu ↦ by simpa using hpos u hu)

end HessianCongruence

end Convex

end PaperLib
