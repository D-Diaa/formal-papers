module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local Input Strict Passivity, Integrator Augmentation, and Bounded-Real Cascades

Coordinate-free foundations for continuous-time local input strict passivity on real normed vector
spaces (`NormedAddCommGroup` / `NormedSpace ℝ`) and pure functions `f : X → U → X`, `h : X → U → Y`.

## Main declarations

- `PaperLib.Dynamics.IsControlEquilibrium`, `PaperLib.Dynamics.IsForwardControlTrajectoryOn`:
  control equilibria and forward differentiable control trajectories on `Set ℝ` (restriction,
  continuity, time-shift, and `ContinuousLinearEquiv` transport).
- `PaperLib.Dynamics.HasLocalInputStrictPassivityStorage`,
  `PaperLib.Dynamics.IsLocallyInputStrictlyPassive`: local `C¹` input-strict passivity storage
  certificates, chain-rule derivatives, domain/index monotonicity, `X ≃L[ℝ] X'` coordinate
  transport, and single- and two-interval fencing bounds.
- `PaperLib.Dynamics.integratorAugmentDrift`, `PaperLib.Dynamics.integratorAugmentOutput`,
  `PaperLib.Dynamics.integratorAugmentStorage`,
  `HasLocalInputStrictPassivityStorage.integratorAugment`,
  `IsLocallyInputStrictlyPassive.integratorAugment`: parallel integrator augmentation on `X × ℝ`.
- `PaperLib.Dynamics.hasLocalInputStrictPassivityStorage_zero_of_subsingleton`,
  `PaperLib.Dynamics.hasLocalInputStrictPassivityStorage_zero_of_inner`: static/memoryless
  passivity.
- `PaperLib.Dynamics.weighted_young_perfect_square`, `PaperLib.Dynamics.weighted_young_abs_le`:
  weighted Young's identity and absolute-value inequality.
- `PaperLib.Dynamics.HasBoundedRealStorage`, `PaperLib.Dynamics.feedforwardCascadeDrift`,
  `PaperLib.Dynamics.feedforwardCascadeOutput`,
  `HasBoundedRealStorage.passivity_feedforward_cascade_pos`,
  `HasBoundedRealStorage.passivity_feedforward_cascade_of_nonneg`,
  `HasBoundedRealStorage.passivity_feedforward_cascade_nonneg`: bounded-real feedforward cascades.
- `PaperLib.Dynamics.clampedRamp`, `clampedRamp_mem_Icc`, `abs_clampedRamp_sub_le`,
  `lipschitzWith_clampedRamp`, `continuous_clampedRamp`, `antitone_clampedRamp`: clamped-ramp
  static pre-filter matching `Set.projIcc`.
- Sharpness and obstruction results (`not_isLocallyInputStrictlyPassive_neg_output`,
  `not_hasBoundedRealStorage_gain_exceeded`,
  `not_isLocallyInputStrictlyPassive_feedforwardCascade_zero_gain_boundary`).
-/

public section

open Set

namespace PaperLib.Dynamics

private lemma hasDerivAt_const_mul_sq_sub (c xStar x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ c * (z - xStar) ^ 2) (2 * c * (x - xStar)) x := by
  have h1 : HasDerivAt (fun z : ℝ ↦ (z - xStar) ^ 2) (2 * (x - xStar)) x := by
    simpa [Function.comp_def] using
      (hasDerivAt_pow 2 (x - xStar)).comp x ((hasDerivAt_id x).sub_const xStar)
  convert h1.const_mul c using 1; ring

private lemma fderiv_const_mul_sq_sub (c xStar x v : ℝ) :
    fderiv ℝ (fun z : ℝ ↦ c * (z - xStar) ^ 2) x v = 2 * c * (x - xStar) * v := by
  rw [(hasDerivAt_const_mul_sq_sub c xStar x).hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring

/-! ### 1. Control equilibria and forward trajectories -/

section ControlEquilibrium
variable {X U Y : Type*} [Zero X]

/-- `(xStar, uStar, yStar)` is a control equilibrium of `(f, h)` when `f xStar uStar = 0` and
`h xStar uStar = yStar`. -/
@[expose]
def IsControlEquilibrium (f : X → U → X) (h : X → U → Y) (xStar : X) (uStar : U) (yStar : Y) :
    Prop := f xStar uStar = 0 ∧ h xStar uStar = yStar

/-- Definitional unfolding of `IsControlEquilibrium`. -/
theorem isControlEquilibrium_def (f : X → U → X) (h : X → U → Y) (xStar : X) (uStar : U)
    (yStar : Y) :
    IsControlEquilibrium f h xStar uStar yStar = (f xStar uStar = 0 ∧ h xStar uStar = yStar) := rfl

/-- Characterization of `IsControlEquilibrium`. -/
@[simp, grind =]
theorem isControlEquilibrium_iff {f : X → U → X} {h : X → U → Y} {xStar : X} {uStar : U}
    {yStar : Y} :
    IsControlEquilibrium f h xStar uStar yStar ↔ f xStar uStar = 0 ∧ h xStar uStar = yStar :=
  Iff.rfl
end ControlEquilibrium

section ForwardTrajectory
variable {X X' U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Transport of a control equilibrium across `e : X ≃L[ℝ] X'`. -/
theorem IsControlEquilibrium.comp_continuousLinearEquiv [NormedAddCommGroup X'] [NormedSpace ℝ X']
    {Y : Type*} {f : X → U → X} {h : X → U → Y} {xStar : X} {uStar : U} {yStar : Y}
    (heq : IsControlEquilibrium f h xStar uStar yStar) (e : X ≃L[ℝ] X') :
    IsControlEquilibrium (fun x' u ↦ e (f (e.symm x') u)) (fun x' u ↦ h (e.symm x') u)
      (e xStar) uStar yStar :=
  ⟨by simp [e.symm_apply_apply, heq.1], by simp [e.symm_apply_apply, heq.2]⟩

/-- `(x, u)` is a forward control trajectory of `f` on `s` if `x` has derivative within `s` equal
to `f (x t) (u t)` at every `t ∈ s`. -/
@[expose]
def IsForwardControlTrajectoryOn (f : X → U → X) (x : ℝ → X) (u : ℝ → U) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt x (f (x t) (u t)) s t

/-- Definitional unfolding of `IsForwardControlTrajectoryOn`. -/
theorem isForwardControlTrajectoryOn_def (f : X → U → X) (x : ℝ → X) (u : ℝ → U) (s : Set ℝ) :
    IsForwardControlTrajectoryOn f x u s = ∀ t ∈ s, HasDerivWithinAt x (f (x t) (u t)) s t := rfl

/-- Characterization of `IsForwardControlTrajectoryOn`. -/
@[grind =]
theorem isForwardControlTrajectoryOn_iff {f : X → U → X} {x : ℝ → X} {u : ℝ → U} {s : Set ℝ} :
    IsForwardControlTrajectoryOn f x u s ↔ ∀ t ∈ s, HasDerivWithinAt x (f (x t) (u t)) s t :=
  Iff.rfl

variable {f : X → U → X} {x : ℝ → X} {u : ℝ → U} {s s' : Set ℝ}

/-- Restricting a forward control trajectory to `s' ⊆ s`. -/
theorem IsForwardControlTrajectoryOn.mono (hx : IsForwardControlTrajectoryOn f x u s)
    (hss' : s' ⊆ s) : IsForwardControlTrajectoryOn f x u s' :=
  fun t ht ↦ (hx t (hss' ht)).mono hss'

/-- Every forward control trajectory on `s` is continuous on `s`. -/
theorem IsForwardControlTrajectoryOn.continuousOn (hx : IsForwardControlTrajectoryOn f x u s) :
    ContinuousOn x s := fun t ht ↦ (hx t ht).continuousWithinAt

/-- Constructing a forward control trajectory on `s` from two-sided derivatives. -/
theorem IsForwardControlTrajectoryOn.of_hasDerivAt (hx : ∀ t ∈ s, HasDerivAt x (f (x t) (u t)) t) :
    IsForwardControlTrajectoryOn f x u s := fun t ht ↦ (hx t ht).hasDerivWithinAt

/-- Time-shifting a forward control trajectory by `τ : ℝ`. -/
theorem IsForwardControlTrajectoryOn.comp_add_right (hx : IsForwardControlTrajectoryOn f x u s)
    (τ : ℝ) : IsForwardControlTrajectoryOn f (fun t ↦ x (t + τ)) (fun t ↦ u (t + τ))
      ((fun t ↦ t + τ) ⁻¹' s) := fun t ht ↦ by
  have h1 : HasDerivWithinAt (fun r : ℝ ↦ r + τ) 1 ((fun r ↦ r + τ) ⁻¹' s) t :=
    ((hasDerivAt_id t).add_const τ).hasDerivWithinAt
  simpa only [Function.comp_def, one_smul] using (hx (t + τ) ht).scomp t h1 (mapsTo_preimage _ s)

/-- Forward time-shift invariance on right-unbounded rays `Set.Ici`. -/
theorem IsForwardControlTrajectoryOn.shift_Ici {t₀ t₁ τ : ℝ}
    (hx : IsForwardControlTrajectoryOn f x u (Ici t₀)) (hshift : t₀ ≤ t₁ + τ) :
    IsForwardControlTrajectoryOn f (fun t ↦ x (t + τ)) (fun t ↦ u (t + τ)) (Ici t₁) :=
  (hx.comp_add_right τ).mono fun _ ht ↦ le_trans hshift (add_le_add_left ht τ)

/-- Transporting a forward control trajectory across `e : X ≃L[ℝ] X'`. -/
theorem IsForwardControlTrajectoryOn.comp_continuousLinearEquiv [NormedAddCommGroup X']
    [NormedSpace ℝ X'] (hx : IsForwardControlTrajectoryOn f x u s) (e : X ≃L[ℝ] X') :
    IsForwardControlTrajectoryOn (fun x' v ↦ e (f (e.symm x') v)) (fun t ↦ e (x t)) u s :=
  fun t ht ↦ by
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using
      e.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
end ForwardTrajectory

/-! ### 2. Local input strict passivity storage -/

section PassivityStorage
variable {X X' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Certificate of local input strict passivity for `ẋ = f(x, u)`, `y = h(x, u)` around
`(xStar, uStar)` with `C¹` storage `V`, dissipation `θ`, and passivity index `η > 0`. -/
structure HasLocalInputStrictPassivityStorage (f : X → ℝ → X) (h : X → ℝ → ℝ) (xStar : X)
    (uStar : ℝ) (Xset : Set X) (Uset : Set ℝ) (V : X → ℝ) (θ : ℝ → ℝ) (η : ℝ) : Prop where
  /-- The input strict passivity index is strictly positive. -/
  index_pos : 0 < η
  /-- The state domain `Xset` is open. -/
  isOpen_state : IsOpen Xset
  /-- The reference state `xStar` belongs to `Xset`. -/
  mem_state : xStar ∈ Xset
  /-- The input domain `Uset` is open. -/
  isOpen_input : IsOpen Uset
  /-- The reference input `uStar` belongs to `Uset`. -/
  mem_input : uStar ∈ Uset
  /-- The storage function `V` is `C¹` on `Xset`. -/
  contDiffOn : ContDiffOn ℝ 1 V Xset
  /-- The storage function vanishes at `xStar`. -/
  storage_zero : V xStar = 0
  /-- The storage function is strictly positive on `Xset \ {xStar}`. -/
  storage_pos : ∀ x ∈ Xset, x ≠ xStar → 0 < V x
  /-- The dissipation function vanishes at zero input deviation. -/
  dissipation_zero : θ 0 = 0
  /-- The dissipation function is everywhere nonnegative. -/
  dissipation_nonneg : ∀ e : ℝ, 0 ≤ θ e
  /-- The dissipation function dominates `η * e ^ 2`. -/
  dissipation_ge : ∀ e : ℝ, η * e ^ 2 ≤ θ e
  /-- Differential dissipation inequality on `Xset × Uset`. -/
  supply_le : ∀ x ∈ Xset, ∀ u ∈ Uset,
    fderiv ℝ V x (f x u) ≤ (u - uStar) * (h x u - h xStar uStar) - θ (u - uStar)

namespace HasLocalInputStrictPassivityStorage
variable {f : X → ℝ → X} {h : X → ℝ → ℝ} {xStar : X} {uStar : ℝ} {Xset : Set X} {Uset : Set ℝ}
  {V : X → ℝ} {θ : ℝ → ℝ} {η : ℝ}
  (hS : HasLocalInputStrictPassivityStorage f h xStar uStar Xset Uset V θ η)
include hS

/-- The storage function `V` is nonnegative throughout `Xset`. -/
theorem storage_nonneg {x : X} (hx : x ∈ Xset) : 0 ≤ V x := by
  by_cases hxeq : x = xStar
  · simp [hxeq, hS.storage_zero]
  · exact (hS.storage_pos x hx hxeq).le

/-- On `Xset`, `V x = 0` holds if and only if `x = xStar`. -/
theorem storage_eq_zero_iff {x : X} (hx : x ∈ Xset) : V x = 0 ↔ x = xStar :=
  ⟨fun hv ↦ by by_contra hne; exact (hS.storage_pos x hx hne).ne' hv,
    fun hxeq ↦ by rw [hxeq, hS.storage_zero]⟩

/-- Quadratic form of the differential supply inequality with index `η`. -/
theorem supply_le_quadratic {x : X} (hx : x ∈ Xset) {u : ℝ} (hu : u ∈ Uset) :
    fderiv ℝ V x (f x u) ≤ (u - uStar) * (h x u - h xStar uStar) - η * (u - uStar) ^ 2 := by
  linarith [hS.supply_le x hx u hu, hS.dissipation_ge (u - uStar)]

/-- The storage function `V` has Fréchet derivative `fderiv ℝ V x` at `x ∈ Xset`. -/
theorem hasFDerivAt {x : X} (hx : x ∈ Xset) : HasFDerivAt V (fderiv ℝ V x) x :=
  ((hS.contDiffOn.contDiffAt (hS.isOpen_state.mem_nhds hx)).differentiableAt
    one_ne_zero).hasFDerivAt

/-- Chain rule for `V ∘ x` along a curve `x` with derivative `f (x t) (u t)` within `s`. -/
theorem hasDerivWithinAt_comp {x : ℝ → X} {u : ℝ → ℝ} {s : Set ℝ} {t : ℝ} (hx : x t ∈ Xset)
    (hdx : HasDerivWithinAt x (f (x t) (u t)) s t) :
    HasDerivWithinAt (V ∘ x) (fderiv ℝ V (x t) (f (x t) (u t))) s t :=
  (hS.hasFDerivAt hx).comp_hasDerivWithinAt t hdx

/-- Shrinking the open state and input neighborhoods preserves storage. -/
theorem mono_domain {Xset' : Set X} {Uset' : Set ℝ} (hX' : IsOpen Xset') (hx' : xStar ∈ Xset')
    (hXsub : Xset' ⊆ Xset) (hU' : IsOpen Uset') (hu' : uStar ∈ Uset') (hUsub : Uset' ⊆ Uset) :
    HasLocalInputStrictPassivityStorage f h xStar uStar Xset' Uset' V θ η :=
  { hS with
    isOpen_state := hX', mem_state := hx', isOpen_input := hU', mem_input := hu',
    contDiffOn := hS.contDiffOn.mono hXsub,
    storage_pos := fun x hx hne ↦ hS.storage_pos x (hXsub hx) hne,
    supply_le := fun x hx u hu ↦ hS.supply_le x (hXsub hx) u (hUsub hu) }

/-- Decreasing the passivity index `η' ≤ η` with `0 < η'` preserves storage. -/
theorem mono_index {η' : ℝ} (hη'pos : 0 < η') (hη'le : η' ≤ η) :
    HasLocalInputStrictPassivityStorage f h xStar uStar Xset Uset V θ η' :=
  { hS with
    index_pos := hη'pos,
    dissipation_ge := fun e ↦
      le_trans (mul_le_mul_of_nonneg_right hη'le (sq_nonneg e)) (hS.dissipation_ge e) }

private theorem le_antideriv_sub_of_bound {a b : ℝ} {x : ℝ → X} {u P P' : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Icc a b)) (hx_mem : MapsTo x (Icc a b) Xset)
    (hdx : ∀ t ∈ Ico a b, HasDerivWithinAt x (f (x t) (u t)) (Ici t) t)
    (hu_mem : ∀ t ∈ Ico a b, u t ∈ Uset) (hP_cont : ContinuousOn P (Icc a b))
    (hdP : ∀ t ∈ Ico a b, HasDerivWithinAt P (P' t) (Ici t) t)
    (hbound : ∀ t ∈ Ico a b,
      (u t - uStar) * (h (x t) (u t) - h xStar uStar) - θ (u t - uStar) ≤ P' t) :
    ∀ ⦃t⦄, t ∈ Icc a b → V (x t) - V (x a) ≤ P t - P a := fun t ht ↦ by
  have hres := image_le_of_deriv_right_le_deriv_boundary
    (hS.contDiffOn.continuousOn.comp hx_cont hx_mem)
    (fun r hr ↦ hS.hasDerivWithinAt_comp (hx_mem ⟨hr.1, hr.2.le⟩) (hdx r hr))
    (B := fun r ↦ P r + (V (x a) - P a)) (by simp)
    (hP_cont.add continuousOn_const) (fun r hr ↦ (hdP r hr).add_const (V (x a) - P a))
    (fun r hr ↦ le_trans (hS.supply_le (x r) (hx_mem ⟨hr.1, hr.2.le⟩) (u r) (hu_mem r hr))
      (hbound r hr)) ht
  dsimp only [Function.comp_apply] at hres; linarith

/-- Antiderivative dissipation inequality with quadratic input dissipation `c ≤ η` on `[a, b]`. -/
theorem le_antideriv_sub_quadratic {a b c : ℝ} (hab : a ≤ b) (hc : c ≤ η) {x : ℝ → X}
    {u P : ℝ → ℝ} (hx_cont : ContinuousOn x (Icc a b)) (hx_mem : MapsTo x (Icc a b) Xset)
    (hdx : ∀ t ∈ Ico a b, HasDerivWithinAt x (f (x t) (u t)) (Ici t) t)
    (hu_mem : ∀ t ∈ Ico a b, u t ∈ Uset) (hP_cont : ContinuousOn P (Icc a b))
    (hdP : ∀ t ∈ Ico a b, HasDerivWithinAt P
      ((u t - uStar) * (h (x t) (u t) - h xStar uStar) - c * (u t - uStar) ^ 2) (Ici t) t) :
    V (x b) - V (x a) ≤ P b - P a :=
  hS.le_antideriv_sub_of_bound hx_cont hx_mem hdx hu_mem hP_cont hdP (fun t _ ↦ by
    linarith [hS.dissipation_ge (u t - uStar),
      mul_le_mul_of_nonneg_right hc (sq_nonneg (u t - uStar))]) ⟨hab, le_rfl⟩

/-- Integral supply bound on `[a, b]` using a continuous antiderivative `P` of the supply rate. -/
theorem le_antideriv_sub {a b : ℝ} (hab : a ≤ b) {x : ℝ → X} {u P : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Icc a b)) (hx_mem : MapsTo x (Icc a b) Xset)
    (hdx : ∀ t ∈ Ico a b, HasDerivWithinAt x (f (x t) (u t)) (Ici t) t)
    (hu_mem : ∀ t ∈ Ico a b, u t ∈ Uset) (hP_cont : ContinuousOn P (Icc a b))
    (hdP : ∀ t ∈ Ico a b,
      HasDerivWithinAt P ((u t - uStar) * (h (x t) (u t) - h xStar uStar)) (Ici t) t) :
    V (x b) - V (x a) ≤ P b - P a :=
  hS.le_antideriv_sub_quadratic hab hS.index_pos.le hx_cont hx_mem hdx hu_mem hP_cont
    fun t ht ↦ by simpa only [zero_mul, sub_zero] using hdP t ht

/-- Two-interval piecewise antiderivative dissipation inequality on `[a, m]` and `[m, b]`. -/
theorem le_antideriv_sub_two_interval {a m b c : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hc : c ≤ η)
    {x : ℝ → X} {u₁ u₂ P₁ P₂ : ℝ → ℝ}
    (hx₁ : ContinuousOn x (Icc a m)) (hm₁ : MapsTo x (Icc a m) Xset)
    (hdx₁ : ∀ t ∈ Ico a m, HasDerivWithinAt x (f (x t) (u₁ t)) (Ici t) t)
    (hu₁ : ∀ t ∈ Ico a m, u₁ t ∈ Uset) (hP₁ : ContinuousOn P₁ (Icc a m))
    (hdP₁ : ∀ t ∈ Ico a m, HasDerivWithinAt P₁
      ((u₁ t - uStar) * (h (x t) (u₁ t) - h xStar uStar) - c * (u₁ t - uStar) ^ 2) (Ici t) t)
    (hx₂ : ContinuousOn x (Icc m b)) (hm₂ : MapsTo x (Icc m b) Xset)
    (hdx₂ : ∀ t ∈ Ico m b, HasDerivWithinAt x (f (x t) (u₂ t)) (Ici t) t)
    (hu₂ : ∀ t ∈ Ico m b, u₂ t ∈ Uset) (hP₂ : ContinuousOn P₂ (Icc m b))
    (hdP₂ : ∀ t ∈ Ico m b, HasDerivWithinAt P₂
      ((u₂ t - uStar) * (h (x t) (u₂ t) - h xStar uStar) - c * (u₂ t - uStar) ^ 2) (Ici t) t) :
    V (x b) - V (x a) ≤ (P₁ m - P₁ a) + (P₂ b - P₂ m) := by
  linarith [hS.le_antideriv_sub_quadratic ham hc hx₁ hm₁ hdx₁ hu₁ hP₁ hdP₁,
    hS.le_antideriv_sub_quadratic hmb hc hx₂ hm₂ hdx₂ hu₂ hP₂ hdP₂]

/-- Two-interval piecewise supply bound with a single continuous antiderivative `P` on `[a, b]`. -/
theorem le_antideriv_sub_piecewise {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) {x : ℝ → X}
    {u₁ u₂ P : ℝ → ℝ} (hx_cont : ContinuousOn x (Icc a b)) (hx_mem : MapsTo x (Icc a b) Xset)
    (hdx₁ : ∀ t ∈ Ico a m, HasDerivWithinAt x (f (x t) (u₁ t)) (Ici t) t)
    (hu₁ : ∀ t ∈ Ico a m, u₁ t ∈ Uset)
    (hdP₁ : ∀ t ∈ Ico a m,
      HasDerivWithinAt P ((u₁ t - uStar) * (h (x t) (u₁ t) - h xStar uStar)) (Ici t) t)
    (hdx₂ : ∀ t ∈ Ico m b, HasDerivWithinAt x (f (x t) (u₂ t)) (Ici t) t)
    (hu₂ : ∀ t ∈ Ico m b, u₂ t ∈ Uset)
    (hdP₂ : ∀ t ∈ Ico m b,
      HasDerivWithinAt P ((u₂ t - uStar) * (h (x t) (u₂ t) - h xStar uStar)) (Ici t) t)
    (hP_cont : ContinuousOn P (Icc a b)) : V (x b) - V (x a) ≤ P b - P a := by
  linarith [hS.le_antideriv_sub ham (hx_cont.mono (Icc_subset_Icc_right hmb))
      (hx_mem.mono_left (Icc_subset_Icc_right hmb)) hdx₁ hu₁
      (hP_cont.mono (Icc_subset_Icc_right hmb)) hdP₁,
    hS.le_antideriv_sub hmb (hx_cont.mono (Icc_subset_Icc_left ham))
      (hx_mem.mono_left (Icc_subset_Icc_left ham)) hdx₂ hu₂
      (hP_cont.mono (Icc_subset_Icc_left ham)) hdP₂]
end HasLocalInputStrictPassivityStorage

/-- Local input strict passivity with index `η` at `(xStar, uStar)`. -/
@[expose]
def IsLocallyInputStrictlyPassive (f : X → ℝ → X) (h : X → ℝ → ℝ) (xStar : X) (uStar : ℝ)
    (η : ℝ) : Prop :=
  ∃ Xset Uset V θ, HasLocalInputStrictPassivityStorage f h xStar uStar Xset Uset V θ η

/-- Definitional unfolding of `IsLocallyInputStrictlyPassive`. -/
theorem isLocallyInputStrictlyPassive_def (f : X → ℝ → X) (h : X → ℝ → ℝ) (xStar : X) (uStar : ℝ)
    (η : ℝ) :
    IsLocallyInputStrictlyPassive f h xStar uStar η =
      ∃ Xset Uset V θ, HasLocalInputStrictPassivityStorage f h xStar uStar Xset Uset V θ η := rfl

/-- Characterization of `IsLocallyInputStrictlyPassive`. -/
@[grind =]
theorem isLocallyInputStrictlyPassive_iff {f : X → ℝ → X} {h : X → ℝ → ℝ} {xStar : X}
    {uStar : ℝ} {η : ℝ} :
    IsLocallyInputStrictlyPassive f h xStar uStar η ↔
      ∃ Xset Uset V θ, HasLocalInputStrictPassivityStorage f h xStar uStar Xset Uset V θ η :=
  Iff.rfl

/-- Promote an explicit storage certificate to `IsLocallyInputStrictlyPassive`. -/
theorem HasLocalInputStrictPassivityStorage.isLocallyInputStrictlyPassive {f : X → ℝ → X}
    {h : X → ℝ → ℝ} {xStar : X} {uStar : ℝ} {Xset : Set X} {Uset : Set ℝ} {V : X → ℝ}
    {θ : ℝ → ℝ} {η : ℝ}
    (hS : HasLocalInputStrictPassivityStorage f h xStar uStar Xset Uset V θ η) :
    IsLocallyInputStrictlyPassive f h xStar uStar η := ⟨Xset, Uset, V, θ, hS⟩

/-! ### 3. Coordinate transport across continuous linear equivalences -/

/-- Transport of `HasLocalInputStrictPassivityStorage` across `e : X ≃L[ℝ] X'`. -/
theorem HasLocalInputStrictPassivityStorage.comp_continuousLinearEquiv [NormedAddCommGroup X']
    [NormedSpace ℝ X'] {f : X → ℝ → X} {h : X → ℝ → ℝ} {xStar : X} {uStar : ℝ} {Xset : Set X}
    {Uset : Set ℝ} {V : X → ℝ} {θ : ℝ → ℝ} {η : ℝ}
    (hS : HasLocalInputStrictPassivityStorage f h xStar uStar Xset Uset V θ η) (e : X ≃L[ℝ] X') :
    HasLocalInputStrictPassivityStorage (fun x' u ↦ e (f (e.symm x') u))
      (fun x' u ↦ h (e.symm x') u) (e xStar) uStar (e.symm ⁻¹' Xset) Uset
      (fun x' ↦ V (e.symm x')) θ η :=
  { index_pos := hS.index_pos, isOpen_state := hS.isOpen_state.preimage e.symm.continuous,
    mem_state := by simpa only [mem_preimage, e.symm_apply_apply] using hS.mem_state,
    isOpen_input := hS.isOpen_input, mem_input := hS.mem_input,
    contDiffOn := hS.contDiffOn.comp e.symm.contDiff.contDiffOn (mapsTo_preimage _ _),
    storage_zero := by simp [e.symm_apply_apply, hS.storage_zero],
    storage_pos := fun x' hx' hne ↦ hS.storage_pos (e.symm x') hx' fun heq ↦
      hne (by simpa only [e.apply_symm_apply] using congrArg e heq),
    dissipation_zero := hS.dissipation_zero, dissipation_nonneg := hS.dissipation_nonneg,
    dissipation_ge := hS.dissipation_ge,
    supply_le := fun x' hx' u hu ↦ by
      have hcomp : HasFDerivAt (fun z ↦ V (e.symm z))
          ((fderiv ℝ V (e.symm x')).comp (e.symm : X' →L[ℝ] X)) x' :=
        (hS.hasFDerivAt hx').comp x' e.symm.hasFDerivAt
      rw [hcomp.fderiv]
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        e.symm_apply_apply] using hS.supply_le (e.symm x') hx' u hu }

/-- Transport of `IsLocallyInputStrictlyPassive` across `e : X ≃L[ℝ] X'`. -/
theorem IsLocallyInputStrictlyPassive.comp_continuousLinearEquiv [NormedAddCommGroup X']
    [NormedSpace ℝ X'] {f : X → ℝ → X} {h : X → ℝ → ℝ} {xStar : X} {uStar : ℝ} {η : ℝ}
    (hp : IsLocallyInputStrictlyPassive f h xStar uStar η) (e : X ≃L[ℝ] X') :
    IsLocallyInputStrictlyPassive (fun x' u ↦ e (f (e.symm x') u))
      (fun x' u ↦ h (e.symm x') u) (e xStar) uStar η := by
  obtain ⟨_, _, _, _, hS⟩ := hp
  exact (hS.comp_continuousLinearEquiv e).isLocallyInputStrictlyPassive
end PassivityStorage

/-! ### 4. Parallel integrator augmentation -/

section IntegratorAugment

/-- Drift of the parallel integrator augmentation on `X × ℝ`: `(f p.1 u, υ⁻¹ * (u - uRef))`. -/
@[expose]
noncomputable def integratorAugmentDrift {X : Type*} (f : X → ℝ → X) (υ uRef : ℝ) (p : X × ℝ)
    (u : ℝ) : X × ℝ := (f p.1 u, υ⁻¹ * (u - uRef))

/-- Definitional unfolding of `integratorAugmentDrift`. -/
theorem integratorAugmentDrift_def {X : Type*} (f : X → ℝ → X) (υ uRef : ℝ) :
    integratorAugmentDrift f υ uRef = fun p u ↦ (f p.1 u, υ⁻¹ * (u - uRef)) := rfl

/-- Evaluation of `integratorAugmentDrift`. -/
@[simp, grind =]
theorem integratorAugmentDrift_apply {X : Type*} (f : X → ℝ → X) (υ uRef : ℝ) (p : X × ℝ)
    (u : ℝ) : integratorAugmentDrift f υ uRef p u = (f p.1 u, υ⁻¹ * (u - uRef)) := rfl

/-- Output of the parallel integrator augmentation on `X × ℝ`: `h p.1 u + p.2`. -/
@[expose]
def integratorAugmentOutput {X : Type*} (h : X → ℝ → ℝ) (p : X × ℝ) (u : ℝ) : ℝ := h p.1 u + p.2

/-- Definitional unfolding of `integratorAugmentOutput`. -/
theorem integratorAugmentOutput_def {X : Type*} (h : X → ℝ → ℝ) :
    integratorAugmentOutput h = fun p u ↦ h p.1 u + p.2 := rfl

/-- Evaluation of `integratorAugmentOutput`. -/
@[simp, grind =]
theorem integratorAugmentOutput_apply {X : Type*} (h : X → ℝ → ℝ) (p : X × ℝ) (u : ℝ) :
    integratorAugmentOutput h p u = h p.1 u + p.2 := rfl

/-- Storage function for parallel integrator augmentation: `V p.1 + (υ / 2) * (p.2 - zStar) ^ 2`.
-/
@[expose]
noncomputable def integratorAugmentStorage {X : Type*} (V : X → ℝ) (υ zStar : ℝ) (p : X × ℝ) : ℝ :=
  V p.1 + (υ / 2) * (p.2 - zStar) ^ 2

/-- Definitional unfolding of `integratorAugmentStorage`. -/
theorem integratorAugmentStorage_def {X : Type*} (V : X → ℝ) (υ zStar : ℝ) :
    integratorAugmentStorage V υ zStar = fun p ↦ V p.1 + (υ / 2) * (p.2 - zStar) ^ 2 := rfl

/-- Evaluation of `integratorAugmentStorage`. -/
@[simp, grind =]
theorem integratorAugmentStorage_apply {X : Type*} (V : X → ℝ) (υ zStar : ℝ) (p : X × ℝ) :
    integratorAugmentStorage V υ zStar p = V p.1 + (υ / 2) * (p.2 - zStar) ^ 2 := rfl

/-- Equilibria of the integrator-augmented system at `uRef = uStar` match those of `(f, h)`. -/
theorem isControlEquilibrium_integratorAugment_iff {X : Type*} [Zero X] (f : X → ℝ → X)
    (h : X → ℝ → ℝ) (υ : ℝ) (xStar : X) (zStar uStar yStar : ℝ) :
    IsControlEquilibrium (integratorAugmentDrift f υ uStar) (integratorAugmentOutput h)
      (xStar, zStar) uStar (yStar + zStar) ↔ IsControlEquilibrium f h xStar uStar yStar := by
  simp [Prod.ext_iff]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Parallel integrator augmentation preserves `HasLocalInputStrictPassivityStorage` on `X × ℝ`
with unchanged dissipation `θ` and index `η`, for every `υ > 0`. -/
theorem HasLocalInputStrictPassivityStorage.integratorAugment {f : X → ℝ → X} {h : X → ℝ → ℝ}
    {xStar : X} {uStar : ℝ} {Xset : Set X} {Uset : Set ℝ} {V : X → ℝ} {θ : ℝ → ℝ} {η : ℝ}
    (hS : HasLocalInputStrictPassivityStorage f h xStar uStar Xset Uset V θ η) {υ : ℝ}
    (hυ : 0 < υ) (zStar : ℝ) :
    HasLocalInputStrictPassivityStorage (integratorAugmentDrift f υ uStar)
      (integratorAugmentOutput h) (xStar, zStar) uStar (Xset ×ˢ univ) Uset
      (integratorAugmentStorage V υ zStar) θ η :=
  { index_pos := hS.index_pos, isOpen_state := hS.isOpen_state.prod isOpen_univ,
    mem_state := ⟨hS.mem_state, mem_univ zStar⟩, isOpen_input := hS.isOpen_input,
    mem_input := hS.mem_input,
    contDiffOn := by
      have h1 : ContDiffOn ℝ 1 (fun p : X × ℝ ↦ V p.1) (Xset ×ˢ univ) :=
        hS.contDiffOn.comp contDiff_fst.contDiffOn (fun p hp ↦ hp.1)
      exact h1.add (contDiff_const.mul ((contDiff_snd.sub contDiff_const).pow 2)).contDiffOn,
    storage_zero := by simp [hS.storage_zero],
    storage_pos := fun p hp hne ↦ by
      simp only [integratorAugmentStorage_apply]
      by_cases hp1 : p.1 = xStar
      · have hsq : 0 < (p.2 - zStar) ^ 2 :=
          sq_pos_of_ne_zero (sub_ne_zero.mpr fun h2 ↦ hne (Prod.ext hp1 h2))
        rw [hp1, hS.storage_zero, zero_add]; positivity
      · linarith [hS.storage_pos p.1 hp.1 hp1,
          mul_nonneg (div_nonneg hυ.le (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg (p.2 - zStar))],
    dissipation_zero := hS.dissipation_zero, dissipation_nonneg := hS.dissipation_nonneg,
    dissipation_ge := hS.dissipation_ge,
    supply_le := fun p hp u hu ↦ by
      have h1 := (hS.hasFDerivAt hp.1).comp p (ContinuousLinearMap.fst ℝ X ℝ).hasFDerivAt
      have h2 := (hasDerivAt_const_mul_sq_sub (υ / 2) zStar p.2).hasFDerivAt.comp p
        (ContinuousLinearMap.snd ℝ X ℝ).hasFDerivAt
      rw [show integratorAugmentStorage V υ zStar =
        (V ∘ Prod.fst) + ((fun z : ℝ ↦ (υ / 2) * (z - zStar) ^ 2) ∘ Prod.snd) from rfl,
        (h1.add h2).fderiv]
      simp only [integratorAugmentDrift_apply, integratorAugmentOutput_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      have hcancel : υ⁻¹ * (u - uStar) * (2 * (υ / 2) * (p.2 - zStar)) =
          (u - uStar) * (p.2 - zStar) := by field_simp [hυ.ne']
      linarith [hS.supply_le p.1 hp.1 u hu] }

/-- Parallel integrator augmentation preserves `IsLocallyInputStrictlyPassive` with index `η`. -/
theorem IsLocallyInputStrictlyPassive.integratorAugment {f : X → ℝ → X} {h : X → ℝ → ℝ}
    {xStar : X} {uStar : ℝ} {η : ℝ} (hp : IsLocallyInputStrictlyPassive f h xStar uStar η)
    {υ : ℝ} (hυ : 0 < υ) (zStar : ℝ) :
    IsLocallyInputStrictlyPassive (integratorAugmentDrift f υ uStar)
      (integratorAugmentOutput h) (xStar, zStar) uStar η := by
  obtain ⟨_, _, _, _, hS⟩ := hp
  exact (hS.integratorAugment hυ zStar).isLocallyInputStrictlyPassive
end IntegratorAugment

/-! ### 5. Static and memoryless passivity -/

section StaticPassivity

/-- Memoryless (zero-drift) local input strict passivity on a subsingleton state space (such as
`Fin 0 → ℝ`) with trivial storage `V = 0`. -/
theorem hasLocalInputStrictPassivityStorage_zero_of_subsingleton {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Subsingleton X] {h : X → ℝ → ℝ} {xStar : X}
    {uStar : ℝ} {Uset : Set ℝ} {η : ℝ} (hη : 0 < η) (hU : IsOpen Uset) (huStar : uStar ∈ Uset)
    (hsec : ∀ u ∈ Uset, η * (u - uStar) ^ 2 ≤ (u - uStar) * (h xStar u - h xStar uStar)) :
    HasLocalInputStrictPassivityStorage (fun _ _ ↦ (0 : X)) h xStar uStar univ Uset
      (fun _ ↦ (0 : ℝ)) (fun e ↦ η * e ^ 2) η :=
  { index_pos := hη, isOpen_state := isOpen_univ, mem_state := mem_univ xStar,
    isOpen_input := hU, mem_input := huStar, contDiffOn := contDiffOn_const, storage_zero := rfl,
    storage_pos := fun x _ hne ↦ (hne (Subsingleton.elim x xStar)).elim,
    dissipation_zero := by ring, dissipation_nonneg := fun e ↦ by positivity,
    dissipation_ge := fun _ ↦ le_rfl,
    supply_le := fun x _ u hu ↦ by rw [Subsingleton.elim x xStar, map_zero]; linarith [hsec u hu] }

/-- Memoryless (zero-drift) local input strict passivity on any real inner product space, using the
quadratic storage `V x = ‖x - xStar‖ ^ 2 / 2`. -/
theorem hasLocalInputStrictPassivityStorage_zero_of_inner {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {h : X → ℝ → ℝ} {xStar : X} {uStar : ℝ} {Xset : Set X} {Uset : Set ℝ}
    {η : ℝ} (hη : 0 < η) (hX : IsOpen Xset) (hxStar : xStar ∈ Xset) (hU : IsOpen Uset)
    (huStar : uStar ∈ Uset)
    (hsec : ∀ x ∈ Xset, ∀ u ∈ Uset,
      η * (u - uStar) ^ 2 ≤ (u - uStar) * (h x u - h xStar uStar)) :
    HasLocalInputStrictPassivityStorage (fun _ _ ↦ (0 : X)) h xStar uStar Xset Uset
      (fun x ↦ ‖x - xStar‖ ^ 2 / 2) (fun e ↦ η * e ^ 2) η :=
  { index_pos := hη, isOpen_state := hX, mem_state := hxStar, isOpen_input := hU,
    mem_input := huStar,
    contDiffOn :=
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div_const 2 |>.contDiffOn,
    storage_zero := by simp,
    storage_pos := fun x _ hne ↦ by
      have : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne); positivity,
    dissipation_zero := by ring, dissipation_nonneg := fun e ↦ by positivity,
    dissipation_ge := fun _ ↦ le_rfl,
    supply_le := fun x hx u hu ↦ by rw [map_zero]; linarith [hsec x hx u hu] }
end StaticPassivity

/-! ### 6. Weighted Young's inequality -/

section WeightedYoung

/-- Exact completion-of-the-square identity underlying the weighted Young inequality. -/
theorem weighted_young_perfect_square {β ξ : ℝ} (hβ : 0 ≤ β) (hξ : 0 < ξ) (x y : ℝ) :
    β * x * y = (β / (2 * ξ)) * x ^ 2 + (ξ * β / 2) * y ^ 2 -
      (x * Real.sqrt (β / (2 * ξ)) - y * Real.sqrt (ξ * β / 2)) ^ 2 := by
  have ha : 0 ≤ β / (2 * ξ) := by positivity
  have hb : 0 ≤ ξ * β / 2 := by positivity
  have hprod : Real.sqrt (β / (2 * ξ)) * Real.sqrt (ξ * β / 2) = β / 2 := by
    rw [← Real.sqrt_mul ha,
      show (β / (2 * ξ)) * (ξ * β / 2) = (β / 2) ^ 2 by field_simp [hξ.ne'],
      Real.sqrt_sq (by positivity)]
  calc β * x * y = 2 * x * y * (β / 2) := by ring
    _ = 2 * x * y * (Real.sqrt (β / (2 * ξ)) * Real.sqrt (ξ * β / 2)) := by rw [hprod]
    _ = x ^ 2 * Real.sqrt (β / (2 * ξ)) ^ 2 + y ^ 2 * Real.sqrt (ξ * β / 2) ^ 2 -
          (x * Real.sqrt (β / (2 * ξ)) - y * Real.sqrt (ξ * β / 2)) ^ 2 := by ring
    _ = (β / (2 * ξ)) * x ^ 2 + (ξ * β / 2) * y ^ 2 -
          (x * Real.sqrt (β / (2 * ξ)) - y * Real.sqrt (ξ * β / 2)) ^ 2 := by
      rw [Real.sq_sqrt ha, Real.sq_sqrt hb]; ring

/-- Weighted Young inequality for absolute values: for `β ≥ 0` and `ξ > 0`,
`β * |x| * |y| ≤ (β / (2 * ξ)) * x ^ 2 + (ξ * β / 2) * y ^ 2`. -/
theorem weighted_young_abs_le {β ξ : ℝ} (hβ : 0 ≤ β) (hξ : 0 < ξ) (x y : ℝ) :
    β * |x| * |y| ≤ (β / (2 * ξ)) * x ^ 2 + (ξ * β / 2) * y ^ 2 := by
  have hid := weighted_young_perfect_square hβ hξ |x| |y|
  rw [sq_abs, sq_abs] at hid
  linarith [sq_nonneg (|x| * Real.sqrt (β / (2 * ξ)) - |y| * Real.sqrt (ξ * β / 2))]
end WeightedYoung

/-! ### 7. Bounded-real storage and feedforward cascade passivity -/

section BoundedReal
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Certificate of local `L₂`-gain (bounded-real) storage for `ẋ = f(x, v)`, `y = h(x, v)` around
`(xStar, vStar)` with gain `K > 0` and `C¹` storage `W`. -/
structure HasBoundedRealStorage (f : X → ℝ → X) (h : X → ℝ → ℝ) (xStar : X) (vStar : ℝ) (K : ℝ)
    (Xset : Set X) (Vset : Set ℝ) (W : X → ℝ) : Prop where
  /-- The `L₂`-gain bound `K` is strictly positive. -/
  gain_pos : 0 < K
  /-- The state domain `Xset` is open. -/
  isOpen_state : IsOpen Xset
  /-- The reference state `xStar` belongs to `Xset`. -/
  mem_state : xStar ∈ Xset
  /-- The input domain `Vset` is open. -/
  isOpen_input : IsOpen Vset
  /-- The reference input `vStar` belongs to `Vset`. -/
  mem_input : vStar ∈ Vset
  /-- The storage function `W` is `C¹` on `Xset`. -/
  contDiffOn : ContDiffOn ℝ 1 W Xset
  /-- The storage function vanishes at `xStar`. -/
  storage_zero : W xStar = 0
  /-- The storage function is strictly positive on `Xset \ {xStar}`. -/
  storage_pos : ∀ x ∈ Xset, x ≠ xStar → 0 < W x
  /-- Differential bounded-real dissipation inequality on `Xset × Vset`. -/
  dissipation_le : ∀ x ∈ Xset, ∀ v ∈ Vset,
    fderiv ℝ W x (f x v) + (h x v - h xStar vStar) ^ 2 ≤ K ^ 2 * (v - vStar) ^ 2

/-- Drift of a feedforward cascade formed by pre-composing `f` with `φ : ℝ → ℝ`. -/
@[expose]
def feedforwardCascadeDrift {X : Type*} (f : X → ℝ → X) (φ : ℝ → ℝ) (x : X) (u : ℝ) : X :=
  f x (φ u)

/-- Definitional unfolding of `feedforwardCascadeDrift`. -/
theorem feedforwardCascadeDrift_def {X : Type*} (f : X → ℝ → X) (φ : ℝ → ℝ) :
    feedforwardCascadeDrift f φ = fun x u ↦ f x (φ u) := rfl

/-- Evaluation of `feedforwardCascadeDrift`. -/
@[simp, grind =]
theorem feedforwardCascadeDrift_apply {X : Type*} (f : X → ℝ → X) (φ : ℝ → ℝ) (x : X) (u : ℝ) :
    feedforwardCascadeDrift f φ x u = f x (φ u) := rfl

/-- Output of a feedforward cascade formed by pre-composing `h` with `φ` and adding `β * u + cOut`.
-/
@[expose]
def feedforwardCascadeOutput {X : Type*} (h : X → ℝ → ℝ) (φ : ℝ → ℝ) (β cOut : ℝ) (x : X)
    (u : ℝ) : ℝ := h x (φ u) + β * u + cOut

/-- Definitional unfolding of `feedforwardCascadeOutput`. -/
theorem feedforwardCascadeOutput_def {X : Type*} (h : X → ℝ → ℝ) (φ : ℝ → ℝ) (β cOut : ℝ) :
    feedforwardCascadeOutput h φ β cOut = fun x u ↦ h x (φ u) + β * u + cOut := rfl

/-- Evaluation of `feedforwardCascadeOutput`. -/
@[simp, grind =]
theorem feedforwardCascadeOutput_apply {X : Type*} (h : X → ℝ → ℝ) (φ : ℝ → ℝ) (β cOut : ℝ)
    (x : X) (u : ℝ) :
    feedforwardCascadeOutput h φ β cOut x u = h x (φ u) + β * u + cOut := rfl

namespace HasBoundedRealStorage
variable {f : X → ℝ → X} {h : X → ℝ → ℝ} {xStar : X} {vStar K : ℝ} {Xset : Set X} {Vset : Set ℝ}
  {W : X → ℝ} (hW : HasBoundedRealStorage f h xStar vStar K Xset Vset W)
  {φ : ℝ → ℝ} {Uset : Set ℝ} {uStar γ β η : ℝ}
include hW

/-- The bounded-real storage function `W` has Fréchet derivative `fderiv ℝ W x` at `x ∈ Xset`. -/
theorem hasFDerivAt {x : X} (hx : x ∈ Xset) : HasFDerivAt W (fderiv ℝ W x) x :=
  ((hW.contDiffOn.contDiffAt (hW.isOpen_state.mem_nhds hx)).differentiableAt
    one_ne_zero).hasFDerivAt

/-- Feedforward cascade passivity with positive pre-filter gain `γ > 0`: for `γ * K < β`,
`V x = (1 / (2 * γ * K)) * W x` certifies local input strict passivity with index `β - γ * K`. -/
theorem passivity_feedforward_cascade_pos (cOut : ℝ) (hU : IsOpen Uset) (huStar : uStar ∈ Uset)
    (hvStar : φ uStar = vStar) (hγ : 0 < γ) (hβ : γ * K < β) (hmaps : MapsTo φ Uset Vset)
    (hlip : ∀ u ∈ Uset, |φ u - φ uStar| ≤ γ * |u - uStar|) :
    HasLocalInputStrictPassivityStorage (feedforwardCascadeDrift f φ)
      (feedforwardCascadeOutput h φ β cOut) xStar uStar Xset Uset
      (fun x ↦ (1 / (2 * γ * K)) * W x) (fun e ↦ (β - γ * K) * e ^ 2) (β - γ * K) := by
  have hK : 0 < K := hW.gain_pos
  have hc_pos : 0 < 1 / (2 * γ * K) := by positivity
  refine
    { index_pos := sub_pos.mpr hβ, isOpen_state := hW.isOpen_state, mem_state := hW.mem_state,
      isOpen_input := hU, mem_input := huStar, contDiffOn := contDiffOn_const.mul hW.contDiffOn,
      storage_zero := by simp [hW.storage_zero],
      storage_pos := fun x hx hne ↦ mul_pos hc_pos (hW.storage_pos x hx hne),
      dissipation_zero := by ring,
      dissipation_nonneg := fun e ↦ mul_nonneg (sub_pos.mpr hβ).le (sq_nonneg e),
      dissipation_ge := fun _ ↦ le_rfl, supply_le := fun x hx u hu ↦ ?_ }
  rw [feedforwardCascadeDrift_apply, ((hW.hasFDerivAt hx).const_mul (1 / (2 * γ * K))).fderiv]
  simp only [feedforwardCascadeOutput_apply, smul_apply, smul_eq_mul]
  have hdiss := hW.dissipation_le x hx (φ u) (hmaps hu); rw [← hvStar] at hdiss
  set e : ℝ := u - uStar; set δy : ℝ := h x (φ u) - h xStar (φ uStar)
  have hφ_sq : (φ u - φ uStar) ^ 2 ≤ γ ^ 2 * e ^ 2 := by
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hlip u hu) 2
  have hW_le : fderiv ℝ W x (f x (φ u)) ≤ K ^ 2 * γ ^ 2 * e ^ 2 - δy ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hφ_sq (sq_nonneg K)]
  have hscaled : (1 / (2 * γ * K)) * fderiv ℝ W x (f x (φ u)) ≤
      (γ * K / 2) * e ^ 2 - (1 / (2 * γ * K)) * δy ^ 2 := by
    have heq : (1 / (2 * γ * K)) * (K ^ 2 * γ ^ 2 * e ^ 2 - δy ^ 2) =
        (γ * K / 2) * e ^ 2 - (1 / (2 * γ * K)) * δy ^ 2 := by field_simp [hγ.ne', hK.ne']
    linarith [mul_le_mul_of_nonneg_left hW_le hc_pos.le]
  have hyoung := weighted_young_abs_le (β := 1) zero_le_one (mul_pos hγ hK) δy e
  rw [show (1 : ℝ) * |δy| * |e| = |δy| * |e| by ring,
    show 1 / (2 * (γ * K)) = 1 / (2 * γ * K) by ring,
    show γ * K * 1 / 2 = γ * K / 2 by ring] at hyoung
  have hcross : -(e * δy) ≤ |δy| * |e| :=
    (le_abs_self _).trans_eq (by rw [abs_neg, abs_mul, mul_comm])
  have hrhs : (u - uStar) * (h x (φ u) + β * u + cOut - (h xStar (φ uStar) + β * uStar + cOut)) -
      (β - γ * K) * (u - uStar) ^ 2 = e * δy + γ * K * e ^ 2 := by dsimp only [e, δy]; ring
  rw [hrhs]; linarith

/-- Explicit-storage feedforward cascade passivity for arbitrary real gain `γ` (including `γ = 0`):
under `0 < η`, `η ≤ β - γ * K`, and `η < β` (automatic when `γ > 0`, sharp when `γ = 0`),
`V x = (1 / (2 * (β - η))) * W x` certifies passivity index `η`. -/
theorem passivity_feedforward_cascade_of_nonneg (cOut : ℝ) (hU : IsOpen Uset)
    (huStar : uStar ∈ Uset) (hvStar : φ uStar = vStar) (hη_pos : 0 < η) (hη_le : η ≤ β - γ * K)
    (hη_lt : η < β) (hmaps : MapsTo φ Uset Vset)
    (hlip : ∀ u ∈ Uset, |φ u - φ uStar| ≤ γ * |u - uStar|) :
    HasLocalInputStrictPassivityStorage (feedforwardCascadeDrift f φ)
      (feedforwardCascadeOutput h φ β cOut) xStar uStar Xset Uset
      (fun x ↦ (1 / (2 * (β - η))) * W x) (fun e ↦ η * e ^ 2) η := by
  have hK : 0 < K := hW.gain_pos
  let γ' : ℝ := (β - η) / K
  have hγ'K : γ' * K = β - η := div_mul_cancel₀ (β - η) hK.ne'
  have hγ_le : γ ≤ γ' := (le_div_iff₀ hK).mpr (by linarith)
  have hS := hW.passivity_feedforward_cascade_pos cOut hU huStar hvStar
    (div_pos (sub_pos.mpr hη_lt) hK) (by linarith : γ' * K < β) hmaps
    (fun u hu ↦ le_trans (hlip u hu) (mul_le_mul_of_nonneg_right hγ_le (abs_nonneg _)))
  have hscale : (fun x ↦ (1 / (2 * γ' * K)) * W x) = fun x ↦ (1 / (2 * (β - η))) * W x := by
    ext x; rw [show 2 * γ' * K = 2 * (β - η) by rw [mul_assoc, hγ'K]]
  rwa [hscale, show β - γ' * K = η by linarith] at hS

/-- Existential feedforward cascade passivity for arbitrary real gain `γ` (including `γ = 0`). The
strict bound `η < β` is sharp when `γ = 0` (see
`not_isLocallyInputStrictlyPassive_feedforwardCascade_zero_gain_boundary`). -/
theorem passivity_feedforward_cascade_nonneg (cOut : ℝ) (hU : IsOpen Uset) (huStar : uStar ∈ Uset)
    (hvStar : φ uStar = vStar) (hη_pos : 0 < η) (hη_le : η ≤ β - γ * K) (hη_lt : η < β)
    (hmaps : MapsTo φ Uset Vset) (hlip : ∀ u ∈ Uset, |φ u - φ uStar| ≤ γ * |u - uStar|) :
    ∃ V : X → ℝ, HasLocalInputStrictPassivityStorage (feedforwardCascadeDrift f φ)
      (feedforwardCascadeOutput h φ β cOut) xStar uStar Xset Uset V (fun e ↦ η * e ^ 2) η :=
  ⟨_, hW.passivity_feedforward_cascade_of_nonneg cOut hU huStar hvStar hη_pos hη_le hη_lt hmaps
    hlip⟩
end HasBoundedRealStorage
end BoundedReal

/-! ### 8. Clamped-ramp static pre-filter -/

section ClampedRamp

/-- Clamped-ramp static pre-filter `x ↦ pMax - slope * (max a (min b x) - a)`, matching affine
saturation via `Set.projIcc a b`. -/
@[expose]
def clampedRamp (pMax slope a b x : ℝ) : ℝ := pMax - slope * (max a (min b x) - a)

/-- Definitional unfolding of `clampedRamp`. -/
theorem clampedRamp_def (pMax slope a b x : ℝ) :
    clampedRamp pMax slope a b x = pMax - slope * (max a (min b x) - a) := rfl

/-- Representation of `clampedRamp` via `Set.projIcc` whenever `a ≤ b`. -/
theorem clampedRamp_eq_projIcc {a b : ℝ} (hab : a ≤ b) (pMax slope x : ℝ) :
    clampedRamp pMax slope a b x = pMax - slope * ((Set.projIcc a b hab x : ℝ) - a) := rfl

/-- Zero slope yields the constant output `pMax`. -/
@[simp, grind =]
theorem clampedRamp_zero_slope (pMax a b x : ℝ) : clampedRamp pMax 0 a b x = pMax := by
  simp [clampedRamp_def]

/-- At the lower breakpoint `a`, `clampedRamp` equals `pMax`. -/
@[simp, grind =]
theorem clampedRamp_self_left (pMax slope a b : ℝ) : clampedRamp pMax slope a b a = pMax := by
  simp [clampedRamp_def]

/-- Below the lower threshold `a`, the clamped ramp saturates at `pMax`. -/
theorem clampedRamp_of_le {pMax slope a b x : ℝ} (hx : x ≤ a) :
    clampedRamp pMax slope a b x = pMax := by
  simp [clampedRamp_def, max_eq_left (le_trans (min_le_right b x) hx)]

/-- Inside `[a, b]`, the clamped ramp is affine with slope `-slope`. -/
theorem clampedRamp_of_mem_Icc {pMax slope a b x : ℝ} (hx : x ∈ Icc a b) :
    clampedRamp pMax slope a b x = pMax - slope * (x - a) := by
  simp [clampedRamp_def, min_eq_right hx.2, max_eq_right hx.1]

/-- Above `b` (when `a ≤ b`), the clamped ramp saturates at `pMax - slope * (b - a)`. -/
theorem clampedRamp_of_ge {pMax slope a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) :
    clampedRamp pMax slope a b x = pMax - slope * (b - a) := by
  simp [clampedRamp_def, min_eq_left hx, max_eq_right hab]

/-- Range containment for the clamped ramp when `a ≤ b` and `0 ≤ slope`. -/
theorem clampedRamp_mem_Icc {pMax slope a b : ℝ} (hab : a ≤ b) (hs : 0 ≤ slope) (x : ℝ) :
    clampedRamp pMax slope a b x ∈ Icc (pMax - slope * (b - a)) pMax := by
  have h1 := mul_nonneg hs (sub_nonneg.mpr (le_max_left a (min b x)))
  have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right (max_le hab (min_le_left b x)) a) hs
  rw [clampedRamp_def]; exact ⟨by linarith, by linarith⟩

/-- Global Lipschitz bound for `clampedRamp` with constant `slope ≥ 0`. -/
theorem abs_clampedRamp_sub_le {pMax slope a b : ℝ} (hs : 0 ≤ slope) (x y : ℝ) :
    |clampedRamp pMax slope a b x - clampedRamp pMax slope a b y| ≤ slope * |x - y| := by
  have hdiff : clampedRamp pMax slope a b x - clampedRamp pMax slope a b y =
      -slope * (max a (min b x) - max a (min b y)) := by simp only [clampedRamp_def]; ring
  have hmax : |max a (min b x) - max a (min b y)| ≤ |min b x - min b y| := by
    rw [max_comm a (min b x), max_comm a (min b y)]
    exact abs_max_sub_max_le_abs (min b x) (min b y) a
  have hmin : |min b x - min b y| ≤ |x - y| := by
    rcases le_total b x with hbx | hbx <;> rcases le_total b y with hby | hby <;>
      simp only [min_eq_left, min_eq_right, hbx, hby, sub_self, abs_zero, abs_nonneg, abs_le]
    · exact ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
    · exact ⟨by linarith [neg_le_abs (x - y)], by linarith [abs_nonneg (x - y)]⟩
    · exact ⟨by linarith [neg_le_abs (x - y)], by linarith [le_abs_self (x - y)]⟩
  rw [hdiff, abs_mul, abs_neg, abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left (le_trans hmax hmin) hs

/-- `clampedRamp pMax slope a b` is globally `LipschitzWith (Real.toNNReal slope)`. -/
theorem lipschitzWith_clampedRamp (pMax : ℝ) {slope : ℝ} (hs : 0 ≤ slope) (a b : ℝ) :
    LipschitzWith (Real.toNNReal slope) (clampedRamp pMax slope a b) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simpa only [Real.dist_eq, Real.coe_toNNReal slope hs] using
    abs_clampedRamp_sub_le (pMax := pMax) (a := a) (b := b) hs x y

/-- `clampedRamp pMax slope a b` is continuous for all real parameters. -/
theorem continuous_clampedRamp (pMax slope a b : ℝ) : Continuous (clampedRamp pMax slope a b) :=
  continuous_const.sub (continuous_const.mul
    ((continuous_const.max (continuous_const.min continuous_id)).sub continuous_const))

/-- `clampedRamp pMax slope a b` is antitone whenever `0 ≤ slope`. -/
theorem antitone_clampedRamp {pMax slope a b : ℝ} (hs : 0 ≤ slope) :
    Antitone (clampedRamp pMax slope a b) := fun _ _ hxy ↦ by
  simp only [clampedRamp_def]
  linarith [mul_le_mul_of_nonneg_left
    (sub_le_sub_right (max_le_max_left a (min_le_min_left b hxy)) a) hs]
end ClampedRamp

/-! ### 9. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Active scalar passive system witness: `ẋ = -x + u`, `y = x + d * u` (`d > 0`) at equilibrium
`(xStar, xStar)` admits storage `V x = (x - xStar) ^ 2 / 2` with passivity index `d`. -/
private theorem hasLocalInputStrictPassivityStorage_scalar_witness (xStar : ℝ) {d : ℝ}
    (hd : 0 < d) :
    IsControlEquilibrium (fun x u : ℝ ↦ -x + u) (fun x u : ℝ ↦ x + d * u) xStar xStar
        (xStar + d * xStar) ∧
      HasLocalInputStrictPassivityStorage (fun x u : ℝ ↦ -x + u) (fun x u : ℝ ↦ x + d * u)
        xStar xStar univ univ (fun x ↦ (x - xStar) ^ 2 / 2) (fun e ↦ d * e ^ 2) d := by
  refine ⟨⟨by ring, rfl⟩,
    { index_pos := hd, isOpen_state := isOpen_univ, mem_state := mem_univ xStar,
      isOpen_input := isOpen_univ, mem_input := mem_univ xStar,
      contDiffOn := (((contDiff_id.sub contDiff_const).pow 2).div_const 2).contDiffOn,
      storage_zero := by ring,
      storage_pos := fun x _ hne ↦ by linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)],
      dissipation_zero := by ring, dissipation_nonneg := fun e ↦ by positivity,
      dissipation_ge := fun _ ↦ le_rfl, supply_le := fun x _ u _ ↦ ?_ }⟩
  rw [show (fun z : ℝ ↦ (z - xStar) ^ 2 / 2) = fun z ↦ (1 / 2 : ℝ) * (z - xStar) ^ 2 by
      ext z; ring, fderiv_const_mul_sq_sub]
  nlinarith [sq_nonneg (x - xStar)]

/-- Negative witness: zero drift with inverted output `h x u = -u` fails
`IsLocallyInputStrictlyPassive` for every `(xStar, uStar, η)`. -/
theorem not_isLocallyInputStrictlyPassive_neg_output (xStar uStar η : ℝ) :
    ¬ IsLocallyInputStrictlyPassive (fun _ _ : ℝ ↦ (0 : ℝ)) (fun _ u : ℝ ↦ -u) xStar uStar η := by
  rintro ⟨_, Uset, _, _, hS⟩
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hS.isOpen_input uStar hS.mem_input
  have hu : uStar + r / 2 ∈ Uset := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr_pos)]; linarith)
  have hle := hS.supply_le_quadratic hS.mem_state hu; rw [map_zero] at hle
  have hpos : 0 < (1 + η) * (r / 2) ^ 2 :=
    mul_pos (by linarith [hS.index_pos]) (sq_pos_of_pos (half_pos hr_pos))
  nlinarith

/-- Active scalar bounded-real witness: `ẋ = -x + v`, `y = x` has gain `K = 1` with storage
`W x = (x - xStar) ^ 2`. -/
private theorem hasBoundedRealStorage_scalar_witness (xStar : ℝ) :
    HasBoundedRealStorage (fun x v : ℝ ↦ -x + v) (fun x _ : ℝ ↦ x) xStar xStar 1 univ univ
      (fun x ↦ (x - xStar) ^ 2) :=
  { gain_pos := zero_lt_one, isOpen_state := isOpen_univ, mem_state := mem_univ xStar,
    isOpen_input := isOpen_univ, mem_input := mem_univ xStar,
    contDiffOn := ((contDiff_id.sub contDiff_const).pow 2).contDiffOn, storage_zero := by ring,
    storage_pos := fun x _ hne ↦ sq_pos_of_ne_zero (sub_ne_zero.mpr hne),
    dissipation_le := fun x _ v _ ↦ by
      rw [show (fun z : ℝ ↦ (z - xStar) ^ 2) = fun z ↦ (1 : ℝ) * (z - xStar) ^ 2 by ext z; ring,
        fderiv_const_mul_sq_sub]
      nlinarith [sq_nonneg ((x - xStar) - (v - xStar))] }

/-- Negative witness for `HasBoundedRealStorage`: zero drift with static gain `K + 1` exceeds `K`.
-/
theorem not_hasBoundedRealStorage_gain_exceeded (xStar vStar K : ℝ) (Xset Vset : Set ℝ)
    (W : ℝ → ℝ) :
    ¬ HasBoundedRealStorage (fun _ _ : ℝ ↦ (0 : ℝ)) (fun _ v : ℝ ↦ (K + 1) * v)
        xStar vStar K Xset Vset W := by
  intro hW
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hW.isOpen_input vStar hW.mem_input
  have hv : vStar + r / 2 ∈ Vset := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr_pos)]; linarith)
  have hle := hW.dissipation_le xStar hW.mem_state (vStar + r / 2) hv
  rw [map_zero, zero_add] at hle
  nlinarith [hW.gain_pos, sq_pos_of_pos (half_pos hr_pos)]

/-- Sharpness counterexample for `passivity_feedforward_cascade_of_nonneg` /
`passivity_feedforward_cascade_nonneg`: when `γ = 0`, `η < β` cannot be relaxed to `η ≤ β - γ * K`
(`η = β`). Here `f x _ = -x`, `h x _ = x`, `W x = x ^ 2 / 2` satisfies `HasBoundedRealStorage`
with `K = 1`, `φ _ = 0` has gain `γ = 0`, yet for `β = 1`, `cOut = 0`, `η = 1`, the cascade is
not locally input strictly passive. -/
theorem not_isLocallyInputStrictlyPassive_feedforwardCascade_zero_gain_boundary :
    HasBoundedRealStorage (fun x _ : ℝ ↦ -x) (fun x _ : ℝ ↦ x) 0 0 1 univ univ
        (fun x ↦ x ^ 2 / 2) ∧
      ¬ IsLocallyInputStrictlyPassive
        (feedforwardCascadeDrift (fun x _ : ℝ ↦ -x) (fun _ : ℝ ↦ (0 : ℝ)))
        (feedforwardCascadeOutput (fun x _ : ℝ ↦ x) (fun _ : ℝ ↦ (0 : ℝ)) 1 0) 0 0 1 := by
  constructor
  · exact
      { gain_pos := zero_lt_one, isOpen_state := isOpen_univ, mem_state := mem_univ 0,
        isOpen_input := isOpen_univ, mem_input := mem_univ 0,
        contDiffOn := ((contDiff_id.pow 2).div_const 2).contDiffOn, storage_zero := by ring,
        storage_pos := fun x _ hne ↦ by linarith [sq_pos_of_ne_zero hne],
        dissipation_le := fun x _ v _ ↦ by
          rw [show (fun z : ℝ ↦ z ^ 2 / 2) = fun z ↦ (1 / 2 : ℝ) * (z - 0) ^ 2 by ext z; ring,
            fderiv_const_mul_sq_sub]; nlinarith [sq_nonneg v] }
  rintro ⟨Xset, Uset, V, _, hS⟩
  obtain ⟨rx, hrx, hxball⟩ := Metric.isOpen_iff.mp hS.isOpen_state 0 hS.mem_state
  obtain ⟨ru, hru, huball⟩ := Metric.isOpen_iff.mp hS.isOpen_input 0 hS.mem_input
  have hcont : ContinuousAt (fun x : ℝ ↦ fderiv ℝ V x 1) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ 1).continuous.continuousAt.comp <|
      (hS.contDiffOn.contDiffAt (hS.isOpen_state.mem_nhds hS.mem_state)).continuousAt_fderiv
        one_ne_zero
  have htend : Filter.Tendsto (fun n : ℕ ↦ rx / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_const_div_atTop_nhds_zero_nat rx).comp (Filter.tendsto_add_atTop_nat 2)
  have hbound : ∀ s : ℝ, |s| = 1 → ∀ n : ℕ,
      ru / 2 ≤ s * fderiv ℝ V (s * (rx / ((n : ℝ) + 2))) 1 := fun s hs n ↦ by
    have hd : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hxpos : 0 < rx / ((n : ℝ) + 2) := div_pos hrx hd
    have hmemX : s * (rx / ((n : ℝ) + 2)) ∈ Xset := hxball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, hs, one_mul, abs_of_pos hxpos]
      exact (div_lt_iff₀ hd).mpr (by nlinarith))
    have hmemU : -(s * (ru / 2)) ∈ Uset := huball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_mul, hs, one_mul,
        abs_of_pos (half_pos hru)]; linarith)
    have hle := hS.supply_le_quadratic hmemX hmemU
    simp only [feedforwardCascadeDrift_apply, feedforwardCascadeOutput_apply] at hle
    let xn : ℝ := s * (rx / ((n : ℝ) + 2))
    have hlin : fderiv ℝ V xn (-xn) = -xn * fderiv ℝ V xn 1 := by
      simpa only [smul_eq_mul, mul_one] using map_smul (fderiv ℝ V xn) (-xn) (1 : ℝ)
    change fderiv ℝ V xn (-xn) ≤ _ at hle; rw [hlin] at hle
    have hsq : s ^ 2 = 1 := by nlinarith [sq_abs s]
    have hcalc : (-(s * (ru / 2)) - 0) * (xn + 1 * -(s * (ru / 2)) + 0 - (0 + 1 * 0 + 0)) -
        1 * (-(s * (ru / 2)) - 0) ^ 2 = -(s ^ 2 * (ru / 2) * (rx / ((n : ℝ) + 2))) := by
      dsimp only [xn]; ring
    rw [hcalc, hsq, one_mul] at hle; dsimp only [xn] at hle; nlinarith
  have hge : ru / 2 ≤ fderiv ℝ V 0 1 :=
    ge_of_tendsto (hcont.tendsto.comp htend) (Filter.Eventually.of_forall fun n ↦ by
      simpa only [one_mul, Function.comp_apply] using hbound 1 (by norm_num) n)
  have hle : fderiv ℝ V 0 1 ≤ -(ru / 2) := by
    refine le_of_tendsto (hcont.tendsto.comp (by simpa only [neg_zero] using htend.neg))
      (Filter.Eventually.of_forall fun n ↦ ?_)
    have hb := hbound (-1) (by norm_num) n
    simp only [neg_one_mul, Function.comp_apply] at hb ⊢; linarith
  linarith
end Witnesses

end PaperLib.Dynamics
