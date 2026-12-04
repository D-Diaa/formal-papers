/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Directional Derivatives and Boundary Gradient Alignment on `C¹` Domains

First-order boundary calculus for scalar functions on bounded `C¹` domains in
`EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), proved purely under standard Lean axioms:

1. **Directional derivatives and continuous gradient extensions** (`normalDerivAt`,
   `HasContinuousGradOnClosure`): basic calculus and algebraic closure properties (`zero`, `neg`,
   `smul`, `add`, `sub`, domain monotonicity) for scalar functions whose gradient extends
   continuously to `closure Ω`.
2. **Local `C¹` boundary-chart characterization** (`chart_closure_frontier_iff`): in a
   boundary-flattening chart `(Φ, Ψ)` mapping `B ∩ U` onto `{y ∈ V | 0 < y₀}`, points of `U` in
   `closure B` and `frontier B` are characterized by `0 ≤ Φ z 0` and `Φ z 0 = 0`.
3. **Boundary gradient alignment and normal-ray sign** (`grad_eq_inner_c1OutwardNormal_smul`,
   `inner_grad_c1OutwardNormal_nonneg_of_nonneg_ext`): if `u` has continuous gradient `g` up to
   `closure Ω` (where `Ω` contains either the interior or exterior side of `B` near `x ∈ ∂B`)
   and vanishes on `W ∩ frontier B`, then `g x` is parallel to the outward unit normal `ν_B x`;
   moreover, if `u ≥ 0` on `D \ closure ω` and `u x = 0` at `x ∈ frontier ω`, then
   `0 ≤ ⟪g x, ν_ω x⟫_ℝ`.

## Main declarations

* `EllipticPDE.normalDerivAt`, `EllipticPDE.normalDerivAt_def`,
  `EllipticPDE.normalDerivAt_apply`, `EllipticPDE.normalDerivAt_eq_inner_gradient`
* `EllipticPDE.HasContinuousGradOnClosure`, `EllipticPDE.hasContinuousGradOnClosure_def`,
  `EllipticPDE.hasContinuousGradOnClosure_iff`,
  `EllipticPDE.HasContinuousGradOnClosure.continuousOn_val`,
  `EllipticPDE.HasContinuousGradOnClosure.continuousOn_grad`,
  `EllipticPDE.HasContinuousGradOnClosure.gradient_eq`,
  `EllipticPDE.HasContinuousGradOnClosure.mono`, `EllipticPDE.HasContinuousGradOnClosure.zero`,
  `EllipticPDE.HasContinuousGradOnClosure.neg`, `EllipticPDE.HasContinuousGradOnClosure.smul`,
  `EllipticPDE.HasContinuousGradOnClosure.add`, `EllipticPDE.HasContinuousGradOnClosure.sub`
* `EllipticPDE.chart_closure_frontier_iff`
* `EllipticPDE.grad_eq_inner_c1OutwardNormal_smul`
* `EllipticPDE.inner_grad_c1OutwardNormal_nonneg_of_nonneg_ext`
* `EllipticPDE.exists_interior_ball_of_isC11Domain`,
  `EllipticPDE.exists_exterior_ball_of_isC11Domain`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace EllipticPDE

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.PDE
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### Section 1: Normal derivative and continuous gradient on closure -/

section BasicDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Directional derivative of `u : E → ℝ` in the direction `ν` at `x`, defined via the
Fréchet derivative `fderiv ℝ u x ν`. -/
def normalDerivAt (u : E → ℝ) (ν x : E) : ℝ :=
  fderiv ℝ u x ν

/-- Unfolding equality for `EllipticPDE.normalDerivAt`. -/
theorem normalDerivAt_def (u : E → ℝ) (ν : E) :
    normalDerivAt u ν = fun x ↦ fderiv ℝ u x ν := by
  ext x; rw [normalDerivAt]

@[simp]
theorem normalDerivAt_apply (u : E → ℝ) (ν x : E) :
    normalDerivAt u ν x = fderiv ℝ u x ν := by
  rw [normalDerivAt]

/-- On a complete inner product space, the directional derivative `normalDerivAt u ν x` of a
differentiable scalar function equals the inner product `⟪∇ u x, ν⟫_ℝ`. -/
theorem normalDerivAt_eq_inner_gradient [CompleteSpace E] {u : E → ℝ} {ν x : E}
    (hu : DifferentiableAt ℝ u x) :
    normalDerivAt u ν x = ⟪∇ u x, ν⟫_ℝ := by
  rw [normalDerivAt_apply, hu.hasGradientAt.fderiv_apply]

/-- A function `u : E → ℝ` admits a continuous gradient extension `g : E → E` on `closure Ω` if
both `u` and `g` are continuous on `closure Ω` and `∇ u x = g x` for every `x ∈ Ω`. -/
def HasContinuousGradOnClosure [CompleteSpace E] (Ω : Set E) (u : E → ℝ) (g : E → E) : Prop :=
  ContinuousOn u (closure Ω) ∧ ContinuousOn g (closure Ω) ∧ ∀ x ∈ Ω, ∇ u x = g x

/-- Unfolding equality for `EllipticPDE.HasContinuousGradOnClosure`. -/
theorem hasContinuousGradOnClosure_def [CompleteSpace E] (Ω : Set E) (u : E → ℝ) (g : E → E) :
    HasContinuousGradOnClosure Ω u g =
      (ContinuousOn u (closure Ω) ∧ ContinuousOn g (closure Ω) ∧ ∀ x ∈ Ω, ∇ u x = g x) := by
  rw [HasContinuousGradOnClosure]

@[simp]
theorem hasContinuousGradOnClosure_iff [CompleteSpace E] (Ω : Set E) (u : E → ℝ) (g : E → E) :
    HasContinuousGradOnClosure Ω u g ↔
      ContinuousOn u (closure Ω) ∧ ContinuousOn g (closure Ω) ∧ ∀ x ∈ Ω, ∇ u x = g x := by
  rw [HasContinuousGradOnClosure]

section GradClosureAPI

variable [CompleteSpace E] {Ω Ω' : Set E} {u u₁ u₂ : E → ℝ} {g g₁ g₂ : E → E}

/-- Value continuity projection of `HasContinuousGradOnClosure`. -/
theorem HasContinuousGradOnClosure.continuousOn_val (h : HasContinuousGradOnClosure Ω u g) :
    ContinuousOn u (closure Ω) :=
  (hasContinuousGradOnClosure_iff Ω u g).1 h |>.1

/-- Gradient continuity projection of `HasContinuousGradOnClosure`. -/
theorem HasContinuousGradOnClosure.continuousOn_grad (h : HasContinuousGradOnClosure Ω u g) :
    ContinuousOn g (closure Ω) :=
  (hasContinuousGradOnClosure_iff Ω u g).1 h |>.2.1

/-- Interior gradient agreement projection of `HasContinuousGradOnClosure`. -/
theorem HasContinuousGradOnClosure.gradient_eq (h : HasContinuousGradOnClosure Ω u g)
    {x : E} (hx : x ∈ Ω) : ∇ u x = g x :=
  (hasContinuousGradOnClosure_iff Ω u g).1 h |>.2.2 x hx

/-- Monotonicity of `HasContinuousGradOnClosure` under shrinking the domain. -/
theorem HasContinuousGradOnClosure.mono (h : HasContinuousGradOnClosure Ω u g)
    (hsub : Ω' ⊆ Ω) : HasContinuousGradOnClosure Ω' u g := by
  rw [hasContinuousGradOnClosure_iff]
  exact ⟨h.continuousOn_val.mono (closure_mono hsub),
    h.continuousOn_grad.mono (closure_mono hsub), fun x hx ↦ h.gradient_eq (hsub hx)⟩

/-- Zero function has continuous zero gradient on the closure of any set. -/
theorem HasContinuousGradOnClosure.zero (Ω : Set E) :
    HasContinuousGradOnClosure Ω (0 : E → ℝ) (0 : E → E) := by
  rw [hasContinuousGradOnClosure_iff]
  refine ⟨continuousOn_const, continuousOn_const, fun x _ ↦ ?_⟩
  change ∇ (fun _ : E ↦ (0 : ℝ)) x = 0
  exact gradient_fun_const x (0 : ℝ)

/-- Negation preserves `HasContinuousGradOnClosure`. -/
theorem HasContinuousGradOnClosure.neg (h : HasContinuousGradOnClosure Ω u g) :
    HasContinuousGradOnClosure Ω (-u) (-g) := by
  rw [hasContinuousGradOnClosure_iff]
  refine ⟨h.continuousOn_val.neg, h.continuousOn_grad.neg, fun x hx ↦ ?_⟩
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, Pi.neg_apply, map_neg, fderiv_neg, ← h.gradient_eq hx, toDual_gradient]

/-- Scalar multiplication preserves `HasContinuousGradOnClosure`. -/
theorem HasContinuousGradOnClosure.smul (h : HasContinuousGradOnClosure Ω u g) (c : ℝ) :
    HasContinuousGradOnClosure Ω (c • u) (c • g) := by
  rw [hasContinuousGradOnClosure_iff]
  refine ⟨h.continuousOn_val.const_smul c, h.continuousOn_grad.const_smul c, fun x hx ↦ ?_⟩
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, Pi.smul_apply, map_smul]
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul]
    change fderiv ℝ (Function.const E (0 : ℝ)) x = 0
    exact congrFun (fderiv_const (𝕜 := ℝ) (E := E) (0 : ℝ)) x
  · ext v
    have hgrad : fderiv ℝ (c • u) x = c • fderiv ℝ u x := by
      by_cases hd : DifferentiableAt ℝ u x
      · exact fderiv_const_smul hd c
      · have hnd : ¬ DifferentiableAt ℝ (c • u) x := fun hcu ↦ hd <| by
          have := hcu.const_smul c⁻¹
          rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
        rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd,
          smul_zero]
    rw [hgrad, smul_apply, smul_apply, ← h.gradient_eq hx, toDual_gradient]

/-- Addition preserves `HasContinuousGradOnClosure` when both functions are differentiable on
`Ω`. -/
theorem HasContinuousGradOnClosure.add (h₁ : HasContinuousGradOnClosure Ω u₁ g₁)
    (h₂ : HasContinuousGradOnClosure Ω u₂ g₂)
    (hd₁ : ∀ x ∈ Ω, DifferentiableAt ℝ u₁ x) (hd₂ : ∀ x ∈ Ω, DifferentiableAt ℝ u₂ x) :
    HasContinuousGradOnClosure Ω (u₁ + u₂) (g₁ + g₂) := by
  rw [hasContinuousGradOnClosure_iff]
  refine ⟨h₁.continuousOn_val.add h₂.continuousOn_val,
    h₁.continuousOn_grad.add h₂.continuousOn_grad, fun x hx ↦ ?_⟩
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, Pi.add_apply, map_add, ← h₁.gradient_eq hx, ← h₂.gradient_eq hx,
    toDual_gradient, toDual_gradient]
  exact fderiv_add (hd₁ x hx) (hd₂ x hx)

/-- Subtraction preserves `HasContinuousGradOnClosure` when both functions are differentiable on
`Ω`. -/
theorem HasContinuousGradOnClosure.sub (h₁ : HasContinuousGradOnClosure Ω u₁ g₁)
    (h₂ : HasContinuousGradOnClosure Ω u₂ g₂)
    (hd₁ : ∀ x ∈ Ω, DifferentiableAt ℝ u₁ x) (hd₂ : ∀ x ∈ Ω, DifferentiableAt ℝ u₂ x) :
    HasContinuousGradOnClosure Ω (u₁ - u₂) (g₁ - g₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h₁.add h₂.neg hd₁ (fun x hx ↦ (hd₂ x hx).neg)

end GradClosureAPI

end BasicDefs

/-! ### Section 2: Local `C¹` chart characterization and boundary gradient alignment -/

section BoundaryChart

private def coordZeroCLM {n : ℕ} (hn : 0 < n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

/-- In a local `C¹` boundary-flattening chart `(Φ, Ψ)` between open sets `U` and `V` mapping
`B ∩ U` onto `{y ∈ V | 0 < y₀}`, points of `U` in `closure B` and `frontier B` are characterized
by `0 ≤ Φ z 0` and `Φ z 0 = 0`, respectively. -/
theorem chart_closure_frontier_iff {n : ℕ} {hn : 0 < n}
    {B U V : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hB_open : IsOpen B) (hU : IsOpen U) (hV : IsOpen V)
    (hΦUV : MapsTo Φ U V) (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V)
    (hΦcd : ContDiffOn ℝ 1 Φ U) (hΨcd : ContDiffOn ℝ 1 Ψ V)
    (hchart : ∀ z ∈ U, z ∈ B ↔ 0 < Φ z ⟨0, hn⟩) :
    (∀ z ∈ U, z ∈ closure B ↔ 0 ≤ Φ z ⟨0, hn⟩) ∧
    (∀ z ∈ U, z ∈ frontier B ↔ Φ z ⟨0, hn⟩ = 0) := by
  have hcl : ∀ z ∈ U, z ∈ closure B ↔ 0 ≤ Φ z ⟨0, hn⟩ := fun z hzU ↦ by
    constructor
    · intro hzcl
      by_contra hlt
      push Not at hlt
      let W : Set (EuclideanSpace ℝ (Fin n)) := U ∩ (fun w ↦ Φ w ⟨0, hn⟩) ⁻¹' Iio 0
      have hW : IsOpen W :=
        ((coordZeroCLM hn).continuous.comp_continuousOn hΦcd.continuousOn).isOpen_inter_preimage
          hU isOpen_Iio
      obtain ⟨w, hwW, hwB⟩ := _root_.mem_closure_iff.mp hzcl W hW ⟨hzU, hlt⟩
      linarith [(hchart w hwW.1).mp hwB, show Φ w ⟨0, hn⟩ < 0 from hwW.2]
    · intro hge
      rw [_root_.mem_closure_iff]
      intro W hW hzW
      have hΨc := hΨcd.continuousOn.continuousAt (hV.mem_nhds (hΦUV hzU))
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
        (hV.mem_nhds (hΦUV hzU))
        (hΨc.preimage_mem_nhds ((hW.inter hU).mem_nhds (by rw [hL hzU]; exact ⟨hzW, hzU⟩)))
      let y₁ : EuclideanSpace ℝ (Fin n) := Φ z + (ε / 2) • EuclideanSpace.single ⟨0, hn⟩ 1
      obtain ⟨hy₁V, hΨy₁W, hΨy₁U⟩ := hball (by
        rw [mem_ball, dist_eq_norm, show y₁ - Φ z = (ε / 2) • EuclideanSpace.single ⟨0, hn⟩ 1 by
          simp [y₁], norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ε / 2),
          PiLp.norm_single, norm_one, mul_one]
        linarith)
      refine ⟨Ψ y₁, hΨy₁W, (hchart (Ψ y₁) hΨy₁U).mpr ?_⟩
      rw [hR hy₁V]
      have hy1 : y₁ ⟨0, hn⟩ = Φ z ⟨0, hn⟩ + ε / 2 := by simp [y₁]
      linarith
  refine ⟨hcl, fun z hzU ↦ ?_⟩
  rw [frontier, Set.mem_sdiff, hB_open.interior_eq, hcl z hzU, hchart z hzU, not_lt]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

private lemma chart_fderiv_comp_id {n : ℕ} {U V : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hV : IsOpen V) (hΦUV : MapsTo Φ U V) (hL : LeftInvOn Ψ Φ U)
    (hΦcd : ContDiffOn ℝ 1 Φ U) (hΨcd : ContDiffOn ℝ 1 Ψ V)
    {z : EuclideanSpace ℝ (Fin n)} (hzU : z ∈ U) :
    (fderiv ℝ Ψ (Φ z)).comp (fderiv ℝ Φ z) = ContinuousLinearMap.id ℝ _ := by
  have hΦ := ((hΦcd.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero).hasFDerivAt
  have hΨ :=
    ((hΨcd.contDiffAt (hV.mem_nhds (hΦUV hzU))).differentiableAt one_ne_zero).hasFDerivAt
  exact ((hΨ.comp z hΦ).congr_of_eventuallyEq
    (Eventually.mono (hU.mem_nhds hzU) fun w hw ↦ (hL hw).symm)).unique (hasFDerivAt_id z)

private lemma continuousAt_chart_ray {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))}
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV : IsOpen V) (hΨcd : ContDiffOn ℝ 1 Ψ V)
    (y₀ e₀ w : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (hyw : y₀ + (0 * σ) • e₀ + w ∈ V) :
    ContinuousAt (fun d : ℝ ↦ Ψ (y₀ + (d * σ) • e₀ + w)) 0 := by
  have hline : Continuous (fun d : ℝ ↦ y₀ + (d * σ) • e₀ + w) :=
    (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)).add
      continuous_const
  exact ContinuousAt.comp (f := fun d : ℝ ↦ y₀ + (d * σ) • e₀ + w) (x := (0 : ℝ))
    (hΨcd.continuousOn.continuousAt (hV.mem_nhds hyw)) hline.continuousAt

private lemma chart_tangent_inner_zero {n : ℕ} {hn : 0 < n}
    {B U V Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV : IsOpen V) (hΦUV : MapsTo Φ U V) (hΨVU : MapsTo Ψ V U)
    (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V)
    (hΨcd : ContDiffOn ℝ 1 Ψ V)
    (hchart : ∀ z ∈ U, z ∈ B ↔ 0 < Φ z ⟨0, hn⟩)
    (hcl : ∀ z ∈ U, z ∈ closure B ↔ 0 ≤ Φ z ⟨0, hn⟩)
    (hfr : ∀ z ∈ U, z ∈ frontier B ↔ Φ z ⟨0, hn⟩ = 0)
    (hU_sub_W : U ⊆ W)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgrad : HasContinuousGradOnClosure Ω u g)
    (hu_diff : ∀ y ∈ Ω, DifferentiableAt ℝ u y)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hside : ∀ y ∈ W, (σ = 1 → y ∈ B → y ∈ Ω) ∧ (σ = -1 → y ∉ closure B → y ∈ Ω))
    (hu_zero : ∀ y ∈ W ∩ frontier B, u y = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hxU : x ∈ U) (hΦx0 : Φ x ⟨0, hn⟩ = 0)
    {τ v : EuclideanSpace ℝ (Fin n)} (hv0 : v ⟨0, hn⟩ = 0)
    (hΨv : fderiv ℝ Ψ (Φ x) v = τ) :
    ⟪g x, τ⟫_ℝ = 0 := by
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_zero : e0 ⟨0, hn⟩ = 1 := by simp [e0]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV (Φ x) (hΦUV hxU)
  let ρ : ℝ := r / (2 * (1 + ‖v‖))
  have hρ : 0 < ρ := by positivity
  let p : ℝ × ℝ → EuclideanSpace ℝ (Fin n) := fun q ↦ Φ x + (q.1 * σ) • e0 + q.2 • v
  have hpV : ∀ δ ∈ Icc 0 ρ, ∀ s ∈ Icc (-ρ) ρ, p (δ, s) ∈ V := by
    intro δ hδ s hs
    apply hball
    rw [mem_ball, dist_eq_norm]
    have hdiff : p (δ, s) - Φ x = (δ * σ) • e0 + s • v := by simp [p]; abel
    rw [hdiff]
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have h1 : ‖(δ * σ) • e0‖ ≤ ρ := by
      rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_mul, hσ_abs, mul_one,
        abs_of_nonneg hδ.1]
      exact hδ.2
    have h2 : ‖s • v‖ ≤ ρ * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr hs) (norm_nonneg _)
    calc ‖(δ * σ) • e0 + s • v‖ ≤ ‖(δ * σ) • e0‖ + ‖s • v‖ := norm_add_le _ _
      _ ≤ ρ + ρ * ‖v‖ := add_le_add h1 h2
      _ = r / 2 := by dsimp only [ρ]; field_simp
      _ < r := half_lt_self hr
  have hγ_mem_Ω : ∀ δ ∈ Ioc 0 ρ, ∀ s ∈ Icc (-ρ) ρ, Ψ (p (δ, s)) ∈ Ω := by
    intro δ hδ s hs
    have hV' := hpV δ ⟨hδ.1.le, hδ.2⟩ s hs
    have hU' : Ψ (p (δ, s)) ∈ U := hΨVU hV'
    have hcoord : Φ (Ψ (p (δ, s))) ⟨0, hn⟩ = δ * σ := by
      rw [hR hV']
      simp [p, hΦx0, he0_zero, hv0]
    rcases hσ with rfl | rfl
    · refine (hside _ (hU_sub_W hU')).1 rfl ((hchart _ hU').mpr ?_)
      rw [hcoord, mul_one]; exact hδ.1
    · refine (hside _ (hU_sub_W hU')).2 rfl fun hcl_mem ↦ ?_
      have hge := (hcl _ hU').mp hcl_mem
      rw [hcoord] at hge
      linarith [hδ.1]
  have hγ0_fr : ∀ s ∈ Icc (-ρ) ρ, Ψ (p (0, s)) ∈ W ∩ frontier B := by
    intro s hs
    have hV' := hpV 0 ⟨le_rfl, hρ.le⟩ s hs
    have hU' := hΨVU hV'
    refine ⟨hU_sub_W hU', (hfr _ hU').mpr ?_⟩
    rw [hR hV']
    simp [p, hΦx0, hv0]
  have hγ_mem_cl : ∀ δ ∈ Icc 0 ρ, ∀ s ∈ Icc (-ρ) ρ, Ψ (p (δ, s)) ∈ closure Ω := by
    intro δ hδ s hs
    by_cases hδ0 : δ = 0
    · subst hδ0
      have hp_cont : ContinuousAt (fun d : ℝ ↦ Ψ (p (d, s))) 0 :=
        continuousAt_chart_ray hV hΨcd (Φ x) e0 (s • v) σ (hpV 0 ⟨le_rfl, hρ.le⟩ s hs)
      refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
        (hp_cont.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsGT hρ] with d hd
      exact hγ_mem_Ω d ⟨hd.1, hd.2.le⟩ s hs
    · exact subset_closure (hγ_mem_Ω δ ⟨lt_of_le_of_ne hδ.1 (Ne.symm hδ0), hδ.2⟩ s hs)
  obtain ⟨F, hF_eq⟩ : ∃ F : ℝ → ℝ → ℝ,
      F = fun δ s ↦ ⟪g (Ψ (p (δ, s))), fderiv ℝ Ψ (p (δ, s)) v⟫_ℝ := ⟨_, rfl⟩
  have hp_cont_prod : Continuous p :=
    (continuous_const.add ((continuous_fst.mul continuous_const).smul continuous_const)).add
      (continuous_snd.smul continuous_const)
  have hF_cont : ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 q.2) (Icc 0 ρ ×ˢ Icc (-ρ) ρ) := by
    rw [hF_eq]
    have hΨ_on : ContinuousOn (fun q : ℝ × ℝ ↦ Ψ (p q)) (Icc 0 ρ ×ˢ Icc (-ρ) ρ) :=
      hΨcd.continuousOn.comp hp_cont_prod.continuousOn
        fun q (hq : q ∈ Icc 0 ρ ×ˢ Icc (-ρ) ρ) ↦ hpV q.1 hq.1 q.2 hq.2
    have hg_on : ContinuousOn (fun q : ℝ × ℝ ↦ g (Ψ (p q))) (Icc 0 ρ ×ˢ Icc (-ρ) ρ) :=
      hgrad.continuousOn_grad.comp hΨ_on
        fun q (hq : q ∈ Icc 0 ρ ×ˢ Icc (-ρ) ρ) ↦ hγ_mem_cl q.1 hq.1 q.2 hq.2
    have hfderiv_on :
        ContinuousOn (fun q : ℝ × ℝ ↦ fderiv ℝ Ψ (p q) v) (Icc 0 ρ ×ˢ Icc (-ρ) ρ) :=
      ((hΨcd.continuousOn_fderiv_of_isOpen hV le_rfl).comp hp_cont_prod.continuousOn
        fun q (hq : q ∈ Icc 0 ρ ×ˢ Icc (-ρ) ρ) ↦ hpV q.1 hq.1 q.2 hq.2).clm_apply
        continuousOn_const
    exact hg_on.inner hfderiv_on
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF_cont
  have hint_zero : ∀ t ∈ Ioo 0 ρ, ∫ s in (0 : ℝ)..t, F 0 s = 0 := by
    intro t ht
    have h_eq : ∀ δ ∈ Ioo 0 ρ,
        u (Ψ (p (δ, t))) - u (Ψ (p (δ, 0))) = ∫ s in (0 : ℝ)..t, F δ s := by
      intro δ hδ
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ u (Ψ (p (δ, s)))) (fun s hs ↦ ?_) ?_
      · rw [uIcc_of_le ht.1.le] at hs
        have hs' : s ∈ Icc (-ρ) ρ := ⟨by linarith [hs.1], hs.2.trans ht.2.le⟩
        have hV' := hpV δ ⟨hδ.1.le, hδ.2.le⟩ s hs'
        have hline : HasDerivAt (fun s' : ℝ ↦ p (δ, s')) v s := by
          simpa [p] using ((hasDerivAt_id s).smul_const v).const_add (Φ x + (δ * σ) • e0)
        have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ (p (δ, s))) (p (δ, s)) :=
          ((hΨcd.contDiffAt (hV.mem_nhds hV')).differentiableAt one_ne_zero).hasFDerivAt
        have hγd : HasDerivAt (fun s' ↦ Ψ (p (δ, s'))) (fderiv ℝ Ψ (p (δ, s)) v) s :=
          hΨd.comp_hasDerivAt s hline
        have hud : HasFDerivAt u (fderiv ℝ u (Ψ (p (δ, s)))) (Ψ (p (δ, s))) :=
          (hu_diff _ (hγ_mem_Ω δ ⟨hδ.1, hδ.2.le⟩ s hs')).hasFDerivAt
        refine (hud.comp_hasDerivAt s hγd).congr_deriv ?_
        rw [hF_eq, ← inner_gradient_left, hgrad.gradient_eq (hγ_mem_Ω δ ⟨hδ.1, hδ.2.le⟩ s hs')]
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ht.1.le]
        have hmapδ : MapsTo (fun s : ℝ ↦ (δ, s)) (Icc 0 t) (Icc 0 ρ ×ˢ Icc (-ρ) ρ) :=
          fun s hs ↦ Set.mk_mem_prod ⟨hδ.1.le, hδ.2.le⟩ ⟨by linarith [hs.1], hs.2.trans ht.2.le⟩
        change ContinuousOn ((fun q : ℝ × ℝ ↦ F q.1 q.2) ∘ (fun s : ℝ ↦ (δ, s))) (Icc 0 t)
        exact hF_cont.comp (continuousOn_const.prodMk continuousOn_id) hmapδ
    have hLHS : Tendsto (fun δ ↦ u (Ψ (p (δ, t))) - u (Ψ (p (δ, 0)))) (𝓝[>] 0) (𝓝 0) := by
      have ht_cl : ∀ s ∈ Icc (-ρ) ρ,
          Tendsto (fun δ ↦ u (Ψ (p (δ, s)))) (𝓝[>] 0) (𝓝 0) := by
        intro s hs
        have h0_eq : u (Ψ (p (0, s))) = 0 := hu_zero _ (hγ0_fr s hs)
        conv_rhs => rw [← h0_eq]
        have hcont_d : ContinuousAt (fun δ ↦ Ψ (p (δ, s))) 0 :=
          continuousAt_chart_ray hV hΨcd (Φ x) e0 (s • v) σ (hpV 0 ⟨le_rfl, hρ.le⟩ s hs)
        have hmap : Tendsto (fun δ : ℝ ↦ Ψ (p (δ, s))) (𝓝[>] 0) (𝓝[closure Ω] Ψ (p (0, s))) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
            (fun δ : ℝ ↦ Ψ (p (δ, s))) (hcont_d.tendsto.mono_left nhdsWithin_le_nhds) ?_
          filter_upwards [Ioo_mem_nhdsGT hρ] with δ hδ
          exact hγ_mem_cl δ ⟨hδ.1.le, hδ.2.le⟩ s hs
        exact (hgrad.continuousOn_val _ (hγ_mem_cl 0 ⟨le_rfl, hρ.le⟩ s hs)).tendsto.comp hmap
      simpa using (ht_cl t ⟨by linarith [ht.1], ht.2.le⟩).sub
        (ht_cl 0 ⟨by linarith, hρ.le⟩)
    have hRHS : Tendsto (fun δ ↦ ∫ s in (0 : ℝ)..t, F δ s) (𝓝[>] 0)
        (𝓝 (∫ s in (0 : ℝ)..t, F 0 s)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ M) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [Ioo_mem_nhdsGT hρ] with δ hδ
        have hmapδ : MapsTo (fun s : ℝ ↦ (δ, s)) (uIoc 0 t) (Icc 0 ρ ×ˢ Icc (-ρ) ρ) :=
          fun s hs ↦ by
            rw [uIoc_of_le ht.1.le] at hs
            exact Set.mk_mem_prod ⟨hδ.1.le, hδ.2.le⟩ ⟨by linarith [hs.1], hs.2.trans ht.2.le⟩
        have hc : ContinuousOn (fun s ↦ F δ s) (uIoc 0 t) :=
          hF_cont.comp (continuousOn_const.prodMk continuousOn_id) hmapδ
        exact hc.aestronglyMeasurable measurableSet_uIoc
      · filter_upwards [Ioo_mem_nhdsGT hρ] with δ hδ
        refine ae_of_all _ fun s hs ↦ ?_
        rw [uIoc_of_le ht.1.le] at hs
        exact hM (δ, s) (Set.mk_mem_prod ⟨hδ.1.le, hδ.2.le⟩
          ⟨by linarith [hs.1], hs.2.trans ht.2.le⟩)
      · refine ae_of_all _ fun s hs ↦ ?_
        rw [uIoc_of_le ht.1.le] at hs
        have hs' : s ∈ Icc (-ρ) ρ := ⟨by linarith [hs.1], hs.2.trans ht.2.le⟩
        have hmap0 : MapsTo (fun δ : ℝ ↦ (δ, s)) (Icc 0 ρ) (Icc 0 ρ ×ˢ Icc (-ρ) ρ) :=
          fun δ hδ ↦ Set.mk_mem_prod hδ hs'
        have hc : ContinuousWithinAt (fun δ : ℝ ↦ F δ s) (Icc 0 ρ) 0 := by
          change ContinuousWithinAt ((fun q : ℝ × ℝ ↦ F q.1 q.2) ∘ (fun δ : ℝ ↦ (δ, s)))
            (Icc 0 ρ) 0
          exact ContinuousWithinAt.comp (f := fun δ : ℝ ↦ (δ, s)) (x := (0 : ℝ))
            (hF_cont (0, s) (Set.mk_mem_prod ⟨le_rfl, hρ.le⟩ hs'))
            (continuousWithinAt_id.prodMk continuousWithinAt_const) hmap0
        exact hc.tendsto.mono_left <|
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun δ : ℝ ↦ δ)
            (tendsto_id.mono_left nhdsWithin_le_nhds)
            (by filter_upwards [Ioo_mem_nhdsGT hρ] with δ hδ; exact ⟨hδ.1.le, hδ.2.le⟩)
    have hLHS' : Tendsto (fun δ ↦ ∫ s in (0 : ℝ)..t, F δ s) (𝓝[>] 0) (𝓝 0) :=
      hLHS.congr' (by filter_upwards [Ioo_mem_nhdsGT hρ] with δ hδ; exact h_eq δ hδ)
    exact tendsto_nhds_unique hRHS hLHS'
  have hF0_cont : ContinuousOn (F 0) (Icc (-ρ) ρ) :=
    hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ Set.mk_mem_prod ⟨le_rfl, hρ.le⟩ hs
  have hsub_self : uIcc (0 : ℝ) 0 ⊆ Icc (-ρ) ρ := by
    rw [uIcc_self]
    rintro s rfl
    exact ⟨neg_nonpos.mpr hρ.le, hρ.le⟩
  have hder : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, F 0 s) (F 0 0) 0 := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · exact (hF0_cont.mono hsub_self).intervalIntegrable
    · exact ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun y hy ↦ hF0_cont.continuousAt (Icc_mem_nhds hy.1 hy.2)) 0 ⟨neg_lt_zero.mpr hρ, hρ⟩
    · exact hF0_cont.continuousAt (Icc_mem_nhds (neg_lt_zero.mpr hρ) hρ)
  have hder0 : HasDerivWithinAt (fun t ↦ ∫ s in (0 : ℝ)..t, F 0 s) 0 (Ici 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [Ico_mem_nhdsGE hρ] with t ht
    by_cases ht0 : t = 0
    · subst ht0; simp
    · exact hint_zero t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
  have hF00 : F 0 0 = 0 :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0) hder.hasDerivWithinAt hder0
  simpa [hF_eq, p, hL hxU, hΨv] using hF00

/-- Unified boundary-curve FTC lemma: if `u` has continuous gradient `g` on `closure Ω` and
vanishes on `W ∩ frontier B`, where `Ω` contains the `σ`-side (`σ = 1` interior or `σ = -1`
exterior) of a `C¹` domain `B` inside an open neighborhood `W` of `x ∈ W ∩ frontier B`, then
`g x` is parallel to `c1OutwardNormal hn B x`, i.e. `g x = ⟪g x, ν x⟫_ℝ • ν x`. -/
theorem grad_eq_inner_c1OutwardNormal_smul {n : ℕ} {hn : 0 < n}
    {B Ω W : Set (EuclideanSpace ℝ (Fin n))} (hB : IsC1Domain hn B)
    (hW : IsOpen W) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgrad : HasContinuousGradOnClosure Ω u g)
    (hu_diff : ∀ y ∈ Ω, DifferentiableAt ℝ u y)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hside : ∀ y ∈ W, (σ = 1 → y ∈ B → y ∈ Ω) ∧ (σ = -1 → y ∉ closure B → y ∈ Ω))
    (hu_zero : ∀ y ∈ W ∩ frontier B, u y = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hxW : x ∈ W) (hxfr : x ∈ frontier B) :
    g x = ⟪g x, c1OutwardNormal hn B x⟫_ℝ • c1OutwardNormal hn B x := by
  obtain ⟨U₀, V₀, Φ, Ψ, hU₀, hV₀, hxU₀, hΦUV₀, hΨVU₀, hL₀, hR₀, hΦcd₀, hΨcd₀, hchart₀⟩ :=
    (isC1Domain_iff hn B).1 hB |>.2.2.2 x hxfr
  let U : Set (EuclideanSpace ℝ (Fin n)) := U₀ ∩ W
  have hU : IsOpen U := hU₀.inter hW
  have hxU : x ∈ U := ⟨hxU₀, hxW⟩
  let V : Set (EuclideanSpace ℝ (Fin n)) := V₀ ∩ Ψ ⁻¹' W
  have hV : IsOpen V :=
    hΨcd₀.continuousOn.isOpen_inter_preimage hV₀ hW
  have hΦUV : MapsTo Φ U V := fun z hz ↦ ⟨hΦUV₀ hz.1, by simp [hL₀ hz.1, hz.2]⟩
  have hΨVU : MapsTo Ψ V U := fun y hy ↦ ⟨hΨVU₀ hy.1, hy.2⟩
  have hL : LeftInvOn Ψ Φ U := hL₀.mono inter_subset_left
  have hR : RightInvOn Ψ Φ V := hR₀.mono inter_subset_left
  have hΦcd : ContDiffOn ℝ 1 Φ U := hΦcd₀.mono inter_subset_left
  have hΨcd : ContDiffOn ℝ 1 Ψ V := hΨcd₀.mono inter_subset_left
  have hchart : ∀ z ∈ U, z ∈ B ↔ 0 < Φ z ⟨0, hn⟩ := fun z hz ↦ hchart₀ z hz.1
  have ⟨hcl, hfr⟩ := chart_closure_frontier_iff hB.isOpen hU hV hΦUV hL hR hΦcd hΨcd hchart
  have hcomp : (fderiv ℝ Ψ (Φ x)).comp (fderiv ℝ Φ x) = ContinuousLinearMap.id ℝ _ :=
    chart_fderiv_comp_id hU hV hΦUV hL hΦcd hΨcd hxU
  have hΦx0 : Φ x ⟨0, hn⟩ = 0 := (hfr x hxU).mp hxfr
  set ν := c1OutwardNormal hn B x
  have hν_norm : ‖ν‖ = 1 := norm_c1OutwardNormal hB hxfr
  have hν_eq : ν = -(‖∇ (fun w ↦ Φ w ⟨0, hn⟩) x‖⁻¹ • ∇ (fun w ↦ Φ w ⟨0, hn⟩) x) :=
    c1OutwardNormal_eq_of_chart hB.isOpen hU hV hΦUV hΨVU hL hR hΦcd hΨcd hchart hxU hxfr
  have horth : ∀ τ : EuclideanSpace ℝ (Fin n), ⟪τ, ν⟫_ℝ = 0 → ⟪g x, τ⟫_ℝ = 0 := by
    intro τ hτ
    have hgrad_ne : ∇ (fun w ↦ Φ w ⟨0, hn⟩) x ≠ 0 := by
      intro h0
      rw [h0, smul_zero, neg_zero] at hν_eq
      rw [hν_eq, norm_zero] at hν_norm
      exact zero_ne_one hν_norm
    have hτg : ⟪∇ (fun w ↦ Φ w ⟨0, hn⟩) x, τ⟫_ℝ = 0 := by
      rw [hν_eq, real_inner_comm, inner_neg_left, real_inner_smul_left, neg_eq_zero,
        mul_eq_zero] at hτ
      exact hτ.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hgrad_ne))
    let v : EuclideanSpace ℝ (Fin n) := fderiv ℝ Φ x τ
    have hv0 : v ⟨0, hn⟩ = 0 := by
      have h0 : HasFDerivAt (fun w ↦ Φ w ⟨0, hn⟩) ((coordZeroCLM hn).comp (fderiv ℝ Φ x)) x :=
        (coordZeroCLM hn).hasFDerivAt.comp x
          ((hΦcd.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero).hasFDerivAt
      change ((coordZeroCLM hn).comp (fderiv ℝ Φ x)) τ = 0
      rwa [← h0.fderiv, ← inner_gradient_left]
    have hΨv : fderiv ℝ Ψ (Φ x) v = τ := by
      simpa [v, ContinuousLinearMap.comp_apply] using congrArg (fun T ↦ T τ) hcomp
    exact chart_tangent_inner_zero hV hΦUV hΨVU hL hR hΨcd hchart hcl hfr (fun _ hz ↦ hz.2)
      hgrad hu_diff hσ hside hu_zero hxU hΦx0 hv0 hΨv
  let τ : EuclideanSpace ℝ (Fin n) := g x - ⟪g x, ν⟫_ℝ • ν
  have hτ_orth : ⟪τ, ν⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm]
    ring
  have hντ : ⟪ν, τ⟫_ℝ = 0 := by
    rw [real_inner_comm, hτ_orth]
  have hτ_norm : ‖τ‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    calc ⟪τ, τ⟫_ℝ = ⟪g x, τ⟫_ℝ - ⟪g x, ν⟫_ℝ * ⟪ν, τ⟫_ℝ := by
          rw [inner_sub_left, real_inner_smul_left]
      _ = 0 := by rw [horth τ hτ_orth, hντ, mul_zero, sub_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hτ_norm))

/-- Normal-ray FTC lemma: if `u ≥ 0` on `D \ closure ω` with continuous gradient `g` up to the
closure, `u x = 0` at `x ∈ frontier ω`, and `closure ω ⊆ D` (`D` open, `ω` a `C¹` domain), then
`0 ≤ ⟪g x, c1OutwardNormal hn ω x⟫_ℝ`. -/
theorem inner_grad_c1OutwardNormal_nonneg_of_nonneg_ext {n : ℕ} {hn : 0 < n}
    {D ω : Set (EuclideanSpace ℝ (Fin n))} (hD_open : IsOpen D) (hω : IsC1Domain hn ω)
    (hsub : closure ω ⊆ D) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgrad : HasContinuousGradOnClosure (D \ closure ω) u g)
    (hu_diff : ∀ y ∈ D \ closure ω, DifferentiableAt ℝ u y)
    (hu_nonneg : ∀ y ∈ D \ closure ω, 0 ≤ u y)
    {x : EuclideanSpace ℝ (Fin n)} (hxfr : x ∈ frontier ω) (hux : u x = 0) :
    0 ≤ ⟪g x, c1OutwardNormal hn ω x⟫_ℝ := by
  set Ω := D \ closure ω
  set ν := c1OutwardNormal hn ω x
  obtain ⟨ε₁, hε₁, hout⟩ :=
    (isBoundaryOutwardNormal_iff.mp (isBoundaryOutwardNormal_c1OutwardNormal hω)).2 x hxfr
  have hxD : x ∈ D := hsub (frontier_subset_closure hxfr)
  have hline_cont : Continuous (fun t : ℝ ↦ x + t • ν) :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.isOpen_iff.mp
    (hD_open.preimage hline_cont) 0 (by simpa using hxD)
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hray_Ω : ∀ t ∈ Ioo 0 ε, x + t • ν ∈ Ω := fun t ht ↦ by
    refine ⟨hball ?_, (hout t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩).2⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2.trans_le (min_le_right _ _)
  have hx_cl : x ∈ closure Ω := by
    have hlim : Tendsto (fun t : ℝ ↦ x + t • ν) (𝓝[>] 0) (𝓝 x) := by
      simpa using (hline_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    exact hray_Ω t ht
  have hray_cl : ∀ t ∈ Icc 0 (ε / 2), x + t • ν ∈ closure Ω := fun t ht ↦ by
    by_cases ht0 : t = 0
    · subst ht0; simpa using hx_cl
    · exact subset_closure (hray_Ω t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),
        ht.2.trans_lt (half_lt_self hε)⟩)
  let φ : ℝ → ℝ := fun s ↦ ⟪g (x + s • ν), ν⟫_ℝ
  have hφ_cont : ContinuousOn φ (Icc 0 (ε / 2)) :=
    (hgrad.continuousOn_grad.comp hline_cont.continuousOn hray_cl).inner continuousOn_const
  have hint_nonneg : ∀ t ∈ Ioo 0 (ε / 2), 0 ≤ ∫ s in (0 : ℝ)..t, φ s := by
    intro t ht
    have h_eq : ∀ δ ∈ Ioo 0 t,
        u (x + t • ν) - u (x + δ • ν) = ∫ s in δ..t, φ s := by
      intro δ hδ
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ u (x + s • ν)) (fun s hs ↦ ?_) ?_
      · rw [uIcc_of_le hδ.2.le] at hs
        have hsΩ : x + s • ν ∈ Ω :=
          hray_Ω s ⟨hδ.1.trans_le hs.1, hs.2.trans_lt (ht.2.trans (half_lt_self hε))⟩
        have hld : HasDerivAt (fun r : ℝ ↦ x + r • ν) ν s :=
          (((hasDerivAt_id s).smul_const ν).const_add x).congr_deriv (one_smul ℝ ν)
        refine ((hu_diff _ hsΩ).hasFDerivAt.comp_hasDerivAt s hld).congr_deriv ?_
        rw [← inner_gradient_left, hgrad.gradient_eq hsΩ]
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hδ.2.le]
        exact hφ_cont.mono fun s hs ↦ ⟨hδ.1.le.trans hs.1, hs.2.trans ht.2.le⟩
    have hlim_int : Tendsto (fun δ ↦ ∫ s in δ..t, φ s) (𝓝[>] 0)
        (𝓝 (∫ s in (0 : ℝ)..t, φ s)) := by
      have hsub_eq : ∀ δ ∈ Ioo 0 t,
          ∫ s in δ..t, φ s = (∫ s in (0 : ℝ)..t, φ s) - ∫ s in (0 : ℝ)..δ, φ s := by
        intro δ hδ
        have h1 : IntervalIntegrable φ volume 0 δ :=
          (hφ_cont.mono (by rw [uIcc_of_le hδ.1.le]; exact fun s hs ↦
            ⟨hs.1, hs.2.trans (hδ.2.le.trans ht.2.le)⟩)).intervalIntegrable
        have h2 : IntervalIntegrable φ volume δ t :=
          (hφ_cont.mono (by rw [uIcc_of_le hδ.2.le]; exact fun s hs ↦
            ⟨hδ.1.le.trans hs.1, hs.2.trans ht.2.le⟩)).intervalIntegrable
        linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have h0 : Tendsto (fun δ ↦ ∫ s in (0 : ℝ)..δ, φ s) (𝓝[>] 0) (𝓝 0) := by
        have hφ_int : IntegrableOn φ (uIcc 0 (ε / 2)) volume := by
          rw [uIcc_of_le (half_pos hε).le]
          exact hφ_cont.integrableOn_Icc
        have hcont_I : ContinuousOn (fun δ ↦ ∫ s in (0 : ℝ)..δ, φ s) (Icc 0 (ε / 2)) := by
          rw [← uIcc_of_le (half_pos hε).le]
          exact intervalIntegral.continuousOn_primitive_interval hφ_int
        have h0_eq : ∫ s in (0 : ℝ)..(0 : ℝ), φ s = 0 := intervalIntegral.integral_same
        conv_rhs => rw [← h0_eq]
        exact (hcont_I 0 ⟨le_rfl, (half_pos hε).le⟩).tendsto.mono_left <|
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_id.mono_left nhdsWithin_le_nhds)
            (by filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with δ hδ; exact ⟨hδ.1.le, hδ.2.le⟩)
      have hsub0 : Tendsto (fun δ ↦ (∫ s in (0 : ℝ)..t, φ s) - ∫ s in (0 : ℝ)..δ, φ s)
          (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..t, φ s)) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := ∫ s in (0 : ℝ)..t, φ s)).sub h0
      refine hsub0.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht.1] with δ hδ
      exact (hsub_eq δ hδ).symm
    have hlim_u : Tendsto (fun δ : ℝ ↦ u (x + t • ν) - u (x + δ • ν)) (𝓝[>] 0)
        (𝓝 (u (x + t • ν) - u x)) := by
      have hline_tend : Tendsto (fun δ : ℝ ↦ x + δ • ν) (𝓝[>] 0) (𝓝 x) := by
        have h0 := (hline_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using h0
      have hmap : Tendsto (fun δ : ℝ ↦ x + δ • ν) (𝓝[>] 0) (𝓝[closure Ω] x) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          (fun δ : ℝ ↦ x + δ • ν) hline_tend ?_
        filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with δ hδ
        exact hray_cl δ ⟨hδ.1.le, hδ.2.le⟩
      have hsub_u : Tendsto (fun δ : ℝ ↦ u (x + t • ν) - u (x + δ • ν)) (𝓝[>] 0)
          (𝓝 (u (x + t • ν) - u x)) :=
        (tendsto_const_nhds (x := u (x + t • ν))).sub
          ((hgrad.continuousOn_val x hx_cl).tendsto.comp hmap)
      exact hsub_u
    have hlim_eq : u (x + t • ν) - u x = ∫ s in (0 : ℝ)..t, φ s :=
      tendsto_nhds_unique hlim_u (hlim_int.congr'
        (by filter_upwards [Ioo_mem_nhdsGT ht.1] with δ hδ; exact (h_eq δ hδ).symm))
    rw [← hlim_eq, hux, sub_zero]
    exact hu_nonneg _ (hray_Ω t ⟨ht.1, ht.2.trans (half_lt_self hε)⟩)
  have h0_le : 0 ≤ φ 0 := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨δ, hδ, hball_φ⟩ := Metric.continuousWithinAt_iff.mp
      (hφ_cont 0 ⟨le_rfl, (half_pos hε).le⟩) η hη
    let t : ℝ := min δ (ε / 2) / 2
    have ht_pos : 0 < t := by positivity
    have ht_lt_half : t < ε / 2 := by
      dsimp [t]
      linarith [min_le_right δ (ε / 2)]
    have ht_lt_δ : t < δ := by
      dsimp [t]
      linarith [min_le_left δ (ε / 2)]
    have hφ_int : IntervalIntegrable φ volume 0 t := by
      refine (hφ_cont.mono fun s hs ↦ ?_).intervalIntegrable
      rw [uIcc_of_le ht_pos.le, Set.mem_Icc] at hs
      rw [Set.mem_Icc]
      exact ⟨hs.1, hs.2.trans ht_lt_half.le⟩
    have hint_le : ∫ s in (0 : ℝ)..t, φ s ≤ ∫ _ in (0 : ℝ)..t, (φ 0 + η) := by
      refine intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := t) ht_pos.le hφ_int
        (intervalIntegrable_const (c := φ 0 + η)) fun s hs ↦ ?_
      rw [Set.mem_Icc] at hs
      have hdist : dist s 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact hs.2.trans_lt ht_lt_δ
      have hφs := hball_φ ⟨hs.1, hs.2.trans ht_lt_half.le⟩ hdist
      rw [Real.dist_eq] at hφs
      linarith [(abs_lt.mp hφs).2]
    have hconst : ∫ _ in (0 : ℝ)..t, (φ 0 + η) = t * (φ 0 + η) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hprod_nonneg : 0 ≤ t * (φ 0 + η) :=
      (hint_nonneg t ⟨ht_pos, ht_lt_half⟩).trans (hint_le.trans_eq hconst)
    have hsum_nonneg : 0 ≤ φ 0 + η := (mul_nonneg_iff_of_pos_left ht_pos).mp hprod_nonneg
    linarith
  simpa [φ] using h0_le

private lemma exists_side_ball_of_isC11Domain {n : ℕ} {hn : 0 < n}
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsC11Domain hn B)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier B)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ R > 0, ∀ z ∈ closedBall (x₀ - (σ * R) • c1OutwardNormal hn B x₀) R \ {x₀},
      (σ = 1 → z ∈ B) ∧ (σ = -1 → z ∉ closure B) := by
  obtain ⟨U, V, Φ, Ψ, K, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hΦL, _, hchart⟩ :=
    (isC11Domain_iff hn B).1 hB |>.2.2.2 x₀ hx₀
  obtain ⟨r, hr, hballU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ Φ z ⟨0, hn⟩
  have hφ_cd : ContDiffOn ℝ 1 φ U := (coordZeroCLM hn).contDiff.comp_contDiffOn hΦcd
  have ⟨hcl, hfr⟩ :=
    chart_closure_frontier_iff hB.isOpen hU hV hΦUV hL hR hΦcd hΨcd hchart
  have hφx₀ : φ x₀ = 0 := (hfr x₀ hx₀U).mp hx₀
  set ν := c1OutwardNormal hn B x₀
  have hν_norm : ‖ν‖ = 1 := norm_c1OutwardNormal hB.isC1Domain hx₀
  have hν_eq : ν = -(‖∇ φ x₀‖⁻¹ • ∇ φ x₀) :=
    c1OutwardNormal_eq_of_chart hB.isOpen hU hV hΦUV hΨVU hL hR hΦcd hΨcd hchart hx₀U hx₀
  have hc₀_pos : 0 < ‖∇ φ x₀‖ := by
    by_contra h0
    have hg0 : ∇ φ x₀ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _))
    rw [hg0, smul_zero, neg_zero] at hν_eq
    rw [hν_eq, norm_zero] at hν_norm
    exact zero_ne_one hν_norm
  have hgrad_x₀ : ∇ φ x₀ = -‖∇ φ x₀‖ • ν := by
    rw [hν_eq, smul_neg, neg_smul, neg_neg, smul_smul, mul_inv_cancel₀ hc₀_pos.ne', one_smul]
  have hcoord_norm : ‖coordZeroCLM hn‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simpa [coordZeroCLM, Real.norm_eq_abs] using PiLp.norm_apply_le v ⟨0, hn⟩
  have hgrad_lip : ∀ z ∈ U, ‖∇ φ z - ∇ φ x₀‖ ≤ (K : ℝ) * ‖z - x₀‖ := by
    intro z hz
    have hzΦ : HasFDerivAt Φ (fderiv ℝ Φ z) z :=
      ((hΦcd.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
    have hx₀Φ : HasFDerivAt Φ (fderiv ℝ Φ x₀) x₀ :=
      ((hΦcd.contDiffAt (hU.mem_nhds hx₀U)).differentiableAt one_ne_zero).hasFDerivAt
    have hzφ : HasFDerivAt φ ((coordZeroCLM hn).comp (fderiv ℝ Φ z)) z :=
      (coordZeroCLM hn).hasFDerivAt.comp z hzΦ
    have hx₀φ : HasFDerivAt φ ((coordZeroCLM hn).comp (fderiv ℝ Φ x₀)) x₀ :=
      (coordZeroCLM hn).hasFDerivAt.comp x₀ hx₀Φ
    have heq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (∇ φ z - ∇ φ x₀) =
        (coordZeroCLM hn).comp (fderiv ℝ Φ z - fderiv ℝ Φ x₀) := by
      rw [map_sub, toDual_gradient, toDual_gradient, hzφ.fderiv, hx₀φ.fderiv,
        ContinuousLinearMap.comp_sub]
    rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))),
      heq]
    have hcomp := ContinuousLinearMap.opNorm_comp_le (coordZeroCLM hn)
      (fderiv ℝ Φ z - fderiv ℝ Φ x₀)
    have hlip := hΦL.dist_le_mul z hz x₀ hx₀U
    rw [dist_eq_norm, dist_eq_norm] at hlip
    calc ‖(coordZeroCLM hn).comp (fderiv ℝ Φ z - fderiv ℝ Φ x₀)‖
        ≤ ‖coordZeroCLM hn‖ * ‖fderiv ℝ Φ z - fderiv ℝ Φ x₀‖ := hcomp
      _ ≤ 1 * ((K : ℝ) * ‖z - x₀‖) := by
          gcongr
      _ = (K : ℝ) * ‖z - x₀‖ := one_mul _
  have hφ_taylor : ∀ z ∈ ball x₀ r,
      |φ z - ⟪∇ φ x₀, z - x₀⟫_ℝ| ≤ (K : ℝ) * ‖z - x₀‖ ^ 2 := by
    intro z hz
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + t • (z - x₀)
    have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball x₀ r := fun t ht ↦ by
      refine (convex_ball x₀ r).segment_subset (mem_ball_self hr) hz
        ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, ?_⟩
      dsimp [γ]
      module
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hgrad_cont : ContinuousOn (fun t ↦ ∇ φ (γ t)) (Icc 0 1) := by
      have hgradφ_U : ContinuousOn (∇ φ) U :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
          (hφ_cd.continuousOn_fderiv_of_isOpen hU le_rfl)
      exact hgradφ_U.comp hγ_cont.continuousOn fun t ht ↦ hballU (hγ_ball t ht)
    have hint1 : ∫ t in (0 : ℝ)..1, ⟪∇ φ (γ t), z - x₀⟫_ℝ = φ z := by
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s ↦ φ (γ s)) ⟪∇ φ (γ t), z - x₀⟫_ℝ t := by
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        have hγtU : γ t ∈ U := hballU (hγ_ball t ht)
        have hφd : HasFDerivAt φ (fderiv ℝ φ (γ t)) (γ t) :=
          ((hφ_cd.contDiffAt (hU.mem_nhds hγtU)).differentiableAt one_ne_zero).hasFDerivAt
        have hγd : HasDerivAt γ (z - x₀) t := by
          simpa [γ] using ((hasDerivAt_id t).smul_const (z - x₀)).const_add x₀
        refine (hφd.comp_hasDerivAt t hγd).congr_deriv ?_
        rw [← inner_gradient_left]
      have hint_able : IntervalIntegrable (fun t ↦ ⟪∇ φ (γ t), z - x₀⟫_ℝ) volume 0 1 := by
        refine (hgrad_cont.inner continuousOn_const).mono ?_ |>.intervalIntegrable
        rw [uIcc_of_le zero_le_one]
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_able
      simpa [γ, hφx₀] using hsub
    have hint2 : ∫ _ in (0 : ℝ)..1, ⟪∇ φ x₀, z - x₀⟫_ℝ = ⟪∇ φ x₀, z - x₀⟫_ℝ := by
      simp
    have hint_sub : φ z - ⟪∇ φ x₀, z - x₀⟫_ℝ =
        ∫ t in (0 : ℝ)..1, ⟪∇ φ (γ t) - ∇ φ x₀, z - x₀⟫_ℝ := by
      have h1 : IntervalIntegrable (fun t ↦ ⟪∇ φ (γ t), z - x₀⟫_ℝ) volume 0 1 := by
        refine (hgrad_cont.inner continuousOn_const).mono ?_ |>.intervalIntegrable
        rw [uIcc_of_le zero_le_one]
      have h2 : IntervalIntegrable (fun _ : ℝ ↦ ⟪∇ φ x₀, z - x₀⟫_ℝ) volume 0 1 :=
        intervalIntegrable_const
      rw [← hint1, ← hint2, ← intervalIntegral.integral_sub h1 h2]
      simp_rw [inner_sub_left]
    rw [hint_sub]
    have hdiff_int : IntervalIntegrable (fun t ↦ ‖⟪∇ φ (γ t) - ∇ φ x₀, z - x₀⟫_ℝ‖) volume 0 1 := by
      refine (((hgrad_cont.sub continuousOn_const).inner continuousOn_const).norm).mono ?_
        |>.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
    calc |∫ t in (0 : ℝ)..1, ⟪∇ φ (γ t) - ∇ φ x₀, z - x₀⟫_ℝ|
        ≤ ∫ t in (0 : ℝ)..1, |⟪∇ φ (γ t) - ∇ φ x₀, z - x₀⟫_ℝ| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, (K : ℝ) * ‖z - x₀‖ ^ 2 := by
          refine intervalIntegral.integral_mono_on zero_le_one hdiff_int intervalIntegrable_const
            fun t ht ↦ ?_
          have hγtU : γ t ∈ U := hballU (hγ_ball t ht)
          have h1 : |⟪∇ φ (γ t) - ∇ φ x₀, z - x₀⟫_ℝ| ≤
              ‖∇ φ (γ t) - ∇ φ x₀‖ * ‖z - x₀‖ := abs_real_inner_le_norm _ _
          have h2 : ‖∇ φ (γ t) - ∇ φ x₀‖ ≤ (K : ℝ) * ‖γ t - x₀‖ := hgrad_lip (γ t) hγtU
          have h3 : ‖γ t - x₀‖ ≤ ‖z - x₀‖ := by
            have hsub : γ t - x₀ = t • (z - x₀) := by simp [γ]
            rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
            exact mul_le_of_le_one_left (norm_nonneg _) ht.2
          calc |⟪∇ φ (γ t) - ∇ φ x₀, z - x₀⟫_ℝ|
              ≤ ‖∇ φ (γ t) - ∇ φ x₀‖ * ‖z - x₀‖ := h1
            _ ≤ ((K : ℝ) * ‖γ t - x₀‖) * ‖z - x₀‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
            _ ≤ ((K : ℝ) * ‖z - x₀‖) * ‖z - x₀‖ := by gcongr
            _ = (K : ℝ) * ‖z - x₀‖ ^ 2 := by ring
      _ = (K : ℝ) * ‖z - x₀‖ ^ 2 := by simp
  let R : ℝ := min (r / 4) (‖∇ φ x₀‖ / (4 * ((K : ℝ) + 1)))
  have hR_pos : 0 < R := lt_min (by positivity) (by positivity)
  have h2R_lt : 2 * R < r := by
    have : R ≤ r / 4 := min_le_left _ _
    linarith
  have hKR_lt : 2 * (K : ℝ) * R < ‖∇ φ x₀‖ := by
    have hle : R ≤ ‖∇ φ x₀‖ / (4 * ((K : ℝ) + 1)) := min_le_right _ _
    have hden : 0 < (K : ℝ) + 1 := by positivity
    have hmul : 2 * ((K : ℝ) + 1) * R ≤ ‖∇ φ x₀‖ / 2 := by
      have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * ((K : ℝ) + 1))
      calc 2 * ((K : ℝ) + 1) * R
          ≤ 2 * ((K : ℝ) + 1) * (‖∇ φ x₀‖ / (4 * ((K : ℝ) + 1))) := this
        _ = ‖∇ φ x₀‖ / 2 := by field_simp [hden.ne']; ring
    have hK_lt : 2 * (K : ℝ) * R ≤ 2 * ((K : ℝ) + 1) * R := by nlinarith [hR_pos.le]
    linarith
  refine ⟨R, hR_pos, fun z hz ↦ ?_⟩
  rcases hz with ⟨hzball, hzx₀⟩
  have hzx₀_ne : z - x₀ ≠ 0 := sub_ne_zero.mpr hzx₀
  have hzx₀_pos : 0 < ‖z - x₀‖ := norm_pos_iff.mpr hzx₀_ne
  set y : EuclideanSpace ℝ (Fin n) := x₀ - (σ * R) • ν
  have hzy : ‖z - y‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hzball
  have hyx₀ : ‖y - x₀‖ = R := by
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [show y - x₀ = -((σ * R) • ν) by simp [y], norm_neg, norm_smul, Real.norm_eq_abs,
      abs_mul, hσ_abs, one_mul, abs_of_pos hR_pos, hν_norm, mul_one]
  have hzx₀_ball : z ∈ ball x₀ r := by
    rw [mem_ball, dist_eq_norm]
    calc ‖z - x₀‖ = ‖(z - y) + (y - x₀)‖ := by abel_nf
      _ ≤ ‖z - y‖ + ‖y - x₀‖ := norm_add_le _ _
      _ ≤ R + R := add_le_add hzy hyx₀.le
      _ < r := by linarith
  have hsq : ‖(z - x₀) + (σ * R) • ν‖ ^ 2 ≤ R ^ 2 := by
    have heq : (z - x₀) + (σ * R) • ν = z - y := by simp [y]; abel
    rw [heq]
    exact sq_le_sq₀ (norm_nonneg _) hR_pos.le |>.mpr hzy
  have hnorm_σRν : ‖(σ * R) • ν‖ ^ 2 = R ^ 2 := by
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hσ_abs, one_mul, abs_of_pos hR_pos, hν_norm,
      mul_one]
  rw [norm_add_sq_real, hnorm_σRν, real_inner_smul_right] at hsq
  have hinner_bound : ‖z - x₀‖ ^ 2 / (2 * R) ≤ -(σ * ⟪z - x₀, ν⟫_ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hφ_tay := hφ_taylor z hzx₀_ball
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσφ_tay : |σ * φ z - σ * ⟪∇ φ x₀, z - x₀⟫_ℝ| ≤ (K : ℝ) * ‖z - x₀‖ ^ 2 := by
    rw [← mul_sub, abs_mul, hσ_abs, one_mul]
    exact hφ_tay
  have hlin_term : σ * ⟪∇ φ x₀, z - x₀⟫_ℝ = ‖∇ φ x₀‖ * (-(σ * ⟪z - x₀, ν⟫_ℝ)) := by
    conv_lhs => rw [hgrad_x₀]
    rw [real_inner_smul_left, real_inner_comm]
    ring
  have hσφ_pos : 0 < σ * φ z := by
    have h1 : σ * ⟪∇ φ x₀, z - x₀⟫_ℝ - (K : ℝ) * ‖z - x₀‖ ^ 2 ≤ σ * φ z := by
      linarith [(abs_le.mp hσφ_tay).1]
    have h2 : (‖∇ φ x₀‖ / (2 * R) - (K : ℝ)) * ‖z - x₀‖ ^ 2 ≤
        ‖∇ φ x₀‖ * (-(σ * ⟪z - x₀, ν⟫_ℝ)) - (K : ℝ) * ‖z - x₀‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hinner_bound hc₀_pos.le
      have hdiv_eq : (‖∇ φ x₀‖ / (2 * R)) * ‖z - x₀‖ ^ 2 =
          ‖∇ φ x₀‖ * (‖z - x₀‖ ^ 2 / (2 * R)) := by ring
      linarith
    have hcoeff : 0 < ‖∇ φ x₀‖ / (2 * R) - (K : ℝ) := by
      rw [sub_pos, lt_div_iff₀ (by positivity)]
      linarith
    have hterm_pos : 0 < (‖∇ φ x₀‖ / (2 * R) - (K : ℝ)) * ‖z - x₀‖ ^ 2 :=
      mul_pos hcoeff (sq_pos_of_pos hzx₀_pos)
    linarith
  have hzU : z ∈ U := hballU hzx₀_ball
  refine ⟨fun h1 ↦ ?_, fun hneg ↦ ?_⟩
  · rw [h1, one_mul] at hσφ_pos
    exact (hchart z hzU).mpr hσφ_pos
  · rw [hneg, neg_one_mul, neg_pos] at hσφ_pos
    intro hzcl
    have hge := (hcl z hzU).mp hzcl
    linarith

/-- Every boundary point `x₀ ∈ frontier B` of a bounded `C^{1,1}` domain `B` admits an interior
touching ball `ball (x₀ - R • ν_B x₀) R ⊆ B` (in fact
`closedBall (x₀ - R • ν_B x₀) R \ {x₀} ⊆ B`). -/
theorem exists_interior_ball_of_isC11Domain {n : ℕ} {hn : 0 < n}
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsC11Domain hn B)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier B) :
    ∃ R > 0,
      closedBall (x₀ - R • c1OutwardNormal hn B x₀) R \ {x₀} ⊆ B ∧
      ball (x₀ - R • c1OutwardNormal hn B x₀) R ⊆ B := by
  obtain ⟨R, hR, hside⟩ := exists_side_ball_of_isC11Domain hB hx₀ (σ := 1) (Or.inl rfl)
  refine ⟨R, hR, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ closedBall (x₀ - (1 * R) • c1OutwardNormal hn B x₀) R \ {x₀} := by
      rwa [one_mul]
    exact (hside z hz').1 rfl
  · intro z hz
    have hne : z ≠ x₀ := by
      rintro rfl
      rw [mem_ball, dist_eq_norm,
        show z - (z - R • c1OutwardNormal hn B z) = R • c1OutwardNormal hn B z by abel,
        norm_smul, Real.norm_of_nonneg hR.le, norm_c1OutwardNormal hB.isC1Domain hx₀, mul_one]
        at hz
      exact lt_irrefl R hz
    have hz' : z ∈ closedBall (x₀ - (1 * R) • c1OutwardNormal hn B x₀) R \ {x₀} := by
      rw [one_mul]
      exact ⟨ball_subset_closedBall hz, hne⟩
    exact (hside z hz').1 rfl

/-- Every boundary point `x₀ ∈ frontier B` of a bounded `C^{1,1}` domain `B` admits an exterior
touching ball `ball (x₀ + R • ν_B x₀) R ⊆ (closure B)ᶜ` (in fact
`closedBall (x₀ + R • ν_B x₀) R \ {x₀} ⊆ (closure B)ᶜ`). -/
theorem exists_exterior_ball_of_isC11Domain {n : ℕ} {hn : 0 < n}
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsC11Domain hn B)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier B) :
    ∃ R > 0,
      closedBall (x₀ + R • c1OutwardNormal hn B x₀) R \ {x₀} ⊆ (closure B)ᶜ ∧
      ball (x₀ + R • c1OutwardNormal hn B x₀) R ⊆ (closure B)ᶜ := by
  obtain ⟨R, hR, hside⟩ := exists_side_ball_of_isC11Domain hB hx₀ (σ := -1) (Or.inr rfl)
  refine ⟨R, hR, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ closedBall (x₀ - (-1 * R) • c1OutwardNormal hn B x₀) R \ {x₀} := by
      rwa [neg_one_mul, neg_smul, sub_neg_eq_add]
    exact (hside z hz').2 rfl
  · intro z hz
    have hne : z ≠ x₀ := by
      rintro rfl
      rw [mem_ball, dist_eq_norm,
        show z - (z + R • c1OutwardNormal hn B z) = -(R • c1OutwardNormal hn B z) by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hR.le, norm_c1OutwardNormal hB.isC1Domain hx₀,
        mul_one] at hz
      exact lt_irrefl R hz
    have hz' : z ∈ closedBall (x₀ - (-1 * R) • c1OutwardNormal hn B x₀) R \ {x₀} := by
      rw [neg_one_mul, neg_smul, sub_neg_eq_add]
      exact ⟨ball_subset_closedBall hz, hne⟩
    exact (hside z hz').2 rfl

end BoundaryChart

end EllipticPDE
