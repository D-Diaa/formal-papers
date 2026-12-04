/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.Minimax.DanskinEnvelope
public import PaperLib.Optimization.Minimax.SaddleOperator
public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import Mathlib.Order.SaddlePoint

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Danskin Envelope Smoothness, Minimax Geometry, and Mirror-Prox Projections

Smoothness, convexity, Polyak–Łojasiewicz inheritance, saddle-point duality, and Euclidean
mirror-prox projection inequalities for parametric minimax problems on real Hilbert spaces.

## Main declarations

* `Optimization.strongConcaveArgmax`, `Optimization.strongConcaveArgmax_def`,
  `Optimization.strongConcaveArgmax_apply`, `Optimization.strongConcaveArgmax_mem`,
  `Optimization.isMaxOn_strongConcaveArgmax`, `Optimization.strongConcaveArgmax_eq_of_isMaxOn`,
  `Optimization.sSup_eq_apply_strongConcaveArgmax`,
  `Optimization.norm_strongConcaveArgmax_sub_le`,
  `Optimization.hasLipschitzGrad_sSup_of_strongConcaveOn`.
* `Optimization.convexOn_sSup_of_forall`, `Optimization.isWeaklyConvexOn_sSup_of_forall`,
  `Optimization.strongConvexOn_sSup_of_forall`, `Optimization.isPolyakLojasiewicz_sSup_of_forall`,
  `Optimization.isSaddlePointOn_of_isMinOn_sSup`,
  `Optimization.isSaddlePointOn_strongConcaveArgmax_of_isMinOn`.
* `Optimization.existsUnique_isSaddlePointOn_of_strongConvex_strongConcave`,
  `Optimization.quarter_mul_norm_sub_sq_le_saddleGap_add`.
* `Optimization.inner_hilbertProjection_two_step_le`,
  `Optimization.sum_inner_hilbertProjection_seq_le`,
  `Optimization.danskinSmoothness_quadratic_witness`, `Optimization.mirrorProx_two_step_witness`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Optimization

private lemma norm_fst_le_withLp_norm {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (z : WithLp 2 (E₁ × E₂)) : ‖z.fst‖ ≤ ‖z‖ :=
  le_of_sq_le_sq (by linarith [WithLp.prod_norm_sq_eq_of_L2 z, sq_nonneg ‖z.snd‖]) (norm_nonneg z)

private lemma norm_snd_le_withLp_norm {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (z : WithLp 2 (E₁ × E₂)) : ‖z.snd‖ ≤ ‖z‖ :=
  le_of_sq_le_sq (by linarith [WithLp.prod_norm_sq_eq_of_L2 z, sq_nonneg ‖z.fst‖]) (norm_nonneg z)

private lemma norm_withLp_sub_same_snd {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (x₁ x₂ : E₁) (y : E₂) :
    ‖WithLp.toLp 2 (x₁, y) - WithLp.toLp 2 (x₂, y)‖ = ‖x₁ - x₂‖ := by
  have hsq : ‖WithLp.toLp 2 (x₁, y) - WithLp.toLp 2 (x₂, y)‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 := by
    simpa [sub_self] using
      WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x₁, y) - WithLp.toLp 2 (x₂, y))
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

private lemma norm_withLp_sub_le_add {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (x₁ x₂ : E₁) (y₁ y₂ : E₂) :
    ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖ ≤ ‖x₁ - x₂‖ + ‖y₁ - y₂‖ := by
  have h : ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖ ^ 2 =
      ‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2 := by
    simpa using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂))
  exact le_of_sq_le_sq (by nlinarith [norm_nonneg (x₁ - x₂), norm_nonneg (y₁ - y₂)])
    (add_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma existsUnique_isMinOn_univ_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {lam₁ : ℝ} {P : E → ℝ} (hcont : Continuous P)
    (hconv : StrongConvexOn univ lam₁ P) (hlam₁ : 0 < lam₁) :
    ∃! xStar : E, IsMinOn P univ xStar := by
  obtain ⟨xStar, ⟨_, hmax⟩, huniq⟩ := existsUnique_isMaxOn_of_strongConcaveOn
    (univ_nonempty (α := E)) isClosed_univ hcont.neg.continuousOn
    (UniformConvexOn.neg hconv) hlam₁
  have hiff : ∀ x : E, IsMinOn P univ x ↔ IsMaxOn (-P) univ x := fun x ↦
    ⟨fun hm z hz ↦ neg_le_neg (hm hz), fun hm z hz ↦ le_of_neg_le_neg (hm hz)⟩
  exact ⟨xStar, (hiff xStar).2 hmax, fun x hx ↦ huniq x ⟨mem_univ x, (hiff x).1 hx⟩⟩

/-- Unique constrained maximizer of `y ↦ f x y` over `Y : Set E₂` when one exists uniquely,
defaulting to `0 : E₂` otherwise. -/
noncomputable def strongConcaveArgmax {E₁ E₂ : Type*} [Zero E₂]
    (Y : Set E₂) (f : E₁ → E₂ → ℝ) (x : E₁) : E₂ :=
  @dite E₂ (∃! u, u ∈ Y ∧ IsMaxOn (f x) Y u) (Classical.propDecidable _)
    (fun h ↦ h.exists.choose) (fun _ ↦ 0)

/-- Function-level definitional formula for `Optimization.strongConcaveArgmax`. -/
theorem strongConcaveArgmax_def {E₁ E₂ : Type*} [Zero E₂] (Y : Set E₂) (f : E₁ → E₂ → ℝ) :
    strongConcaveArgmax Y f = fun x ↦
      @dite E₂ (∃! u, u ∈ Y ∧ IsMaxOn (f x) Y u) (Classical.propDecidable _)
        (fun h ↦ h.exists.choose) (fun _ ↦ 0) := by ext x; rw [strongConcaveArgmax]

/-- Pointwise definitional formula for `Optimization.strongConcaveArgmax`. -/
@[simp, grind =]
theorem strongConcaveArgmax_apply {E₁ E₂ : Type*} [Zero E₂]
    (Y : Set E₂) (f : E₁ → E₂ → ℝ) (x : E₁) :
    strongConcaveArgmax Y f x =
      @dite E₂ (∃! u, u ∈ Y ∧ IsMaxOn (f x) Y u) (Classical.propDecidable _)
        (fun h ↦ h.exists.choose) (fun _ ↦ 0) := by rw [strongConcaveArgmax]

private lemma strongConcaveArgmax_spec_of_existsUnique {E₁ E₂ : Type*} [Zero E₂]
    {Y : Set E₂} {f : E₁ → E₂ → ℝ} {x : E₁} (h : ∃! u, u ∈ Y ∧ IsMaxOn (f x) Y u) :
    strongConcaveArgmax Y f x ∈ Y ∧ IsMaxOn (f x) Y (strongConcaveArgmax Y f x) := by
  rw [strongConcaveArgmax_apply, dite_eq_left_of_eq_true (eq_true h)]; exact h.exists.choose_spec

section NormedArgmax
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]

/-- Membership of `strongConcaveArgmax Y f x` in a nonempty closed set `Y` under strong concavity
(`0 < μ_y`) and continuity on `Y`. -/
theorem strongConcaveArgmax_mem {Y : Set E₂} {μ_y : ℝ} {f : E₁ → E₂ → ℝ} {x : E₁}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hcont : ContinuousOn (f x) Y)
    (hconc : StrongConcaveOn Y μ_y (f x)) (hμy : 0 < μ_y) : strongConcaveArgmax Y f x ∈ Y :=
  (strongConcaveArgmax_spec_of_existsUnique
    (existsUnique_isMaxOn_of_strongConcaveOn hYne hYcl hcont hconc hμy)).1

/-- Optimality of `strongConcaveArgmax Y f x` on `Y` under strong concavity (`0 < μ_y`). -/
theorem isMaxOn_strongConcaveArgmax {Y : Set E₂} {μ_y : ℝ} {f : E₁ → E₂ → ℝ} {x : E₁}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hcont : ContinuousOn (f x) Y)
    (hconc : StrongConcaveOn Y μ_y (f x)) (hμy : 0 < μ_y) :
    IsMaxOn (f x) Y (strongConcaveArgmax Y f x) :=
  (strongConcaveArgmax_spec_of_existsUnique
    (existsUnique_isMaxOn_of_strongConcaveOn hYne hYcl hcont hconc hμy)).2

/-- Any `u ∈ Y` maximizing `f x` on `Y` equals `strongConcaveArgmax Y f x`. -/
theorem strongConcaveArgmax_eq_of_isMaxOn {Y : Set E₂} {μ_y : ℝ} {f : E₁ → E₂ → ℝ} {x : E₁}
    {u : E₂} (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hcont : ContinuousOn (f x) Y)
    (hconc : StrongConcaveOn Y μ_y (f x)) (hμy : 0 < μ_y) (hu : u ∈ Y)
    (hmax : IsMaxOn (f x) Y u) : strongConcaveArgmax Y f x = u :=
  (existsUnique_isMaxOn_of_strongConcaveOn hYne hYcl hcont hconc hμy).unique
    ⟨strongConcaveArgmax_mem hYne hYcl hcont hconc hμy,
      isMaxOn_strongConcaveArgmax hYne hYcl hcont hconc hμy⟩ ⟨hu, hmax⟩

/-- Attainment of `sSup ((f x) '' Y)` at `strongConcaveArgmax Y f x`. -/
theorem sSup_eq_apply_strongConcaveArgmax {Y : Set E₂} {μ_y : ℝ} {f : E₁ → E₂ → ℝ} {x : E₁}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hcont : ContinuousOn (f x) Y)
    (hconc : StrongConcaveOn Y μ_y (f x)) (hμy : 0 < μ_y) :
    sSup ((f x) '' Y) = f x (strongConcaveArgmax Y f x) :=
  sSup_image_eq_of_isMaxOn (strongConcaveArgmax_mem hYne hYcl hcont hconc hμy)
    (isMaxOn_strongConcaveArgmax hYne hYcl hcont hconc hμy)
end NormedArgmax

/-- `(ℓ / μ_y)`-Lipschitz sensitivity of `strongConcaveArgmax Y f` when `y ↦ gy x y` is
`ℓ`-Lipschitz in `x` on `Y`. -/
theorem norm_strongConcaveArgmax_sub_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {Y : Set E₂} {μ_y ℓ : ℝ} {f : E₁ → E₂ → ℝ} {gy : E₁ → E₂ → E₂} {x₁ x₂ : E₁}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hμy : 0 < μ_y)
    (hconc₁ : StrongConcaveOn Y μ_y (f x₁)) (hconc₂ : StrongConcaveOn Y μ_y (f x₂))
    (hcont₁ : ContinuousOn (f x₁) Y) (hcont₂ : ContinuousOn (f x₂) Y)
    (hdy₁ : ∀ y ∈ Y, HasFDerivAt (f x₁) (innerSL ℝ (gy x₁ y)) y)
    (hdy₂ : ∀ y ∈ Y, HasFDerivAt (f x₂) (innerSL ℝ (gy x₂ y)) y)
    (hlip : ∀ y ∈ Y, ‖gy x₁ y - gy x₂ y‖ ≤ ℓ * ‖x₁ - x₂‖) :
    ‖strongConcaveArgmax Y f x₁ - strongConcaveArgmax Y f x₂‖ ≤ (ℓ / μ_y) * ‖x₁ - x₂‖ := by
  have hu₁ := strongConcaveArgmax_mem hYne hYcl hcont₁ hconc₁ hμy
  have hu₂ := strongConcaveArgmax_mem hYne hYcl hcont₂ hconc₂ hμy
  exact (norm_sub_le_of_isMaxOn_strongConcaveOn hμy hconc₁ hu₁ hu₂
    (isMaxOn_strongConcaveArgmax hYne hYcl hcont₁ hconc₁ hμy)
    (isMaxOn_strongConcaveArgmax hYne hYcl hcont₂ hconc₂ hμy)
    (hdy₁ _ hu₁) (hdy₁ _ hu₂) (hdy₂ _ hu₂)).trans
    ((div_le_div_of_nonneg_right (hlip _ hu₂) hμy.le).trans_eq (by ring))

/-- **Danskin envelope `(ℓ + ℓ ^ 2 / μ_y)`-smoothness**: when `f x` is `μ_y`-strongly concave
(`0 < μ_y`) on a nonempty closed set `Y ⊆ E₂` and `saddleGradOp` is `ℓ`-Lipschitz across `E₁ × Y`,
`x ↦ sSup ((f x) '' Y)` is globally `(ℓ + ℓ ^ 2 / μ_y)`-smooth with gradient
`x ↦ gx x (strongConcaveArgmax Y f x)`. -/
theorem hasLipschitzGrad_sSup_of_strongConcaveOn {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {Y : Set E₂} {μ_y ℓ : ℝ} {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hμy : 0 < μ_y) (hℓ : 0 ≤ ℓ)
    (hconc : ∀ x, StrongConcaveOn Y μ_y (f x))
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x, ∀ y ∈ Y, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y)
    (hlip : ∀ (x₁ x₂ : E₁), ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      ‖saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) -
        saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂))‖ ≤
        ℓ * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖) :
    TauCeti.HasLipschitzGrad (ℓ + ℓ ^ 2 / μ_y) (fun x ↦ sSup ((f x) '' Y))
      (fun x ↦ gx x (strongConcaveArgmax Y f x)) := by
  have hcont : ∀ x, ContinuousOn (f x) Y := fun x y hy ↦
    (hdy x y hy).continuousAt.continuousWithinAt
  have hgy_lip : ∀ (x₁ x₂ : E₁), ∀ y ∈ Y, ‖gy x₁ y - gy x₂ y‖ ≤ ℓ * ‖x₁ - x₂‖ :=
    fun x₁ x₂ y hy ↦ by
      have h := hlip x₁ x₂ y hy y hy
      have hsnd := norm_snd_le_withLp_norm
        (saddleGradOp gx gy (WithLp.toLp 2 (x₁, y)) - saddleGradOp gx gy (WithLp.toLp 2 (x₂, y)))
      rw [WithLp.sub_snd, saddleGradOp_snd, saddleGradOp_snd, neg_sub_neg, norm_sub_rev] at hsnd
      rw [norm_withLp_sub_same_snd] at h; exact hsnd.trans h
  have hgx_lip : ∀ (x₁ x₂ : E₁), ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ≤ ℓ * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := fun x₁ x₂ y₁ hy₁ y₂ hy₂ ↦ by
    have hfst := norm_fst_le_withLp_norm
      (saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) - saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂)))
    rw [WithLp.sub_fst, saddleGradOp_fst, saddleGradOp_fst] at hfst
    exact hfst.trans ((hlip x₁ x₂ y₁ hy₁ y₂ hy₂).trans
      (mul_le_mul_of_nonneg_left (norm_withLp_sub_le_add x₁ x₂ y₁ y₂) hℓ))
  let u : E₁ → E₂ := strongConcaveArgmax Y f
  have hu_mem : ∀ x, u x ∈ Y := fun x ↦ strongConcaveArgmax_mem hYne hYcl (hcont x) (hconc x) hμy
  have hu_max : ∀ x, IsMaxOn (f x) Y (u x) :=
    fun x ↦ isMaxOn_strongConcaveArgmax hYne hYcl (hcont x) (hconc x) hμy
  have hu_lip : ∀ x₁ x₂ : E₁, ‖u x₁ - u x₂‖ ≤ (ℓ / μ_y) * ‖x₁ - x₂‖ := fun x₁ x₂ ↦
    norm_strongConcaveArgmax_sub_le hYne hYcl hμy (hconc x₁) (hconc x₂)
      (hcont x₁) (hcont x₂) (hdy x₁) (hdy x₂) (hgy_lip x₁ x₂)
  have hu_cont : Continuous u := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (ℓ / μ_y)) fun x₁ x₂ ↦ ?_).continuous
    simpa [dist_eq_norm, Real.coe_toNNReal _ (div_nonneg hℓ hμy.le)] using hu_lip x₁ x₂
  refine ⟨by positivity, fun x₀ ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · let uSub : E₁ → Y := fun x ↦ ⟨u x, hu_mem x⟩
    have hgxSub_cont : ContinuousAt (fun p : E₁ × Y ↦ gx p.1 p.2.1) (x₀, uSub x₀) := by
      refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (2 * ℓ)) fun p q ↦ ?_).continuous
        |>.continuousAt
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
      have hd1 : ‖p.1 - q.1‖ ≤ dist p q :=
        (dist_eq_norm p.1 q.1).symm.trans_le (le_max_left (dist p.1 q.1) (dist p.2 q.2))
      have hd2 : ‖p.2.1 - q.2.1‖ ≤ dist p q :=
        (dist_eq_norm p.2.1 q.2.1).symm.trans_le (le_max_right (dist p.1 q.1) (dist p.2 q.2))
      exact (hgx_lip p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2).trans
        ((mul_le_mul_of_nonneg_left (add_le_add hd1 hd2) hℓ).trans_eq (by ring))
    exact (hasFDerivAt_eval_innerSL_of_isMaxOn (C := Set.univ)
      (φ := fun x (y : Y) ↦ f x y.1) (gx := fun x (y : Y) ↦ gx x y.1) (u := uSub)
      (Eventually.of_forall fun x ↦ ⟨mem_univ _, fun y _ ↦ hu_max x y.2⟩)
      (hu_cont.subtype_mk hu_mem).continuousAt
      (Eventually.of_forall fun p ↦ hdx p.1 p.2.1) hgxSub_cont).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦
          sSup_eq_apply_strongConcaveArgmax hYne hYcl (hcont x) (hconc x) hμy)
  · exact (hgx_lip x₁ x₂ (u x₁) (hu_mem x₁) (u x₂) (hu_mem x₂)).trans
      ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (hu_lip x₁ x₂)) hℓ).trans_eq (by ring))

/-- Pointwise supremum over a nonempty `Y` preserves `ConvexOn` when bounded above on `X`. -/
theorem convexOn_sSup_of_forall {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → ℝ} (hYne : Y.Nonempty) (hX : Convex ℝ X)
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y))
    (hbdd : ∀ x ∈ X, BddAbove ((f x) '' Y)) : ConvexOn ℝ X (fun x ↦ sSup ((f x) '' Y)) := by
  refine ⟨hX, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ csSup_le (hYne.image _) ?_⟩
  rintro _ ⟨y, hy, rfl⟩; have hc := (hconv y hy).2 hx₁ hx₂ ha hb hab; simp only [smul_eq_mul] at *
  linarith [mul_le_mul_of_nonneg_left (le_csSup (hbdd x₁ hx₁) ⟨y, hy, rfl⟩) ha,
    mul_le_mul_of_nonneg_left (le_csSup (hbdd x₂ hx₂) ⟨y, hy, rfl⟩) hb]

/-- Pointwise supremum over a nonempty `Y` preserves `PaperLib.Optimization.IsWeaklyConvexOn` on
`X`. -/
theorem isWeaklyConvexOn_sSup_of_forall {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] {X : Set E₁} {Y : Set E₂} {ρ : ℝ} {f : E₁ → E₂ → ℝ}
    (hYne : Y.Nonempty) (hX : Convex ℝ X)
    (hwc : ∀ y ∈ Y, PaperLib.Optimization.IsWeaklyConvexOn ρ (fun x ↦ f x y) X)
    (hbdd : ∀ x ∈ X, BddAbove ((f x) '' Y)) :
    PaperLib.Optimization.IsWeaklyConvexOn ρ (fun x ↦ sSup ((f x) '' Y)) X := by
  obtain ⟨y₀, hy₀⟩ := hYne; have hne : Y.Nonempty := ⟨y₀, hy₀⟩
  let g : E₁ → E₂ → ℝ := fun x y ↦ f x y + ρ / 2 * ‖x‖ ^ 2
  have hg_bdd : ∀ x ∈ X, BddAbove ((g x) '' Y) := fun x hx ↦ by
    obtain ⟨M, hM⟩ := hbdd x hx
    exact ⟨M + ρ / 2 * ‖x‖ ^ 2, by
      rintro _ ⟨y, hy, rfl⟩; have hfM : f x y ≤ M := hM ⟨y, hy, rfl⟩; dsimp only [g]; linarith⟩
  refine PaperLib.Optimization.isWeaklyConvexOn_iff.2 ⟨(hwc y₀ hy₀).nonneg,
    (convexOn_sSup_of_forall hne hX (fun y hy ↦ (hwc y hy).convexOn) hg_bdd).congr fun x hx ↦ ?_⟩
  change sSup ((g x) '' Y) = sSup ((f x) '' Y) + ρ / 2 * ‖x‖ ^ 2
  refine le_antisymm (csSup_le (hne.image (g x)) ?_)
    (add_le_of_le_sub_right (csSup_le (hne.image (f x)) ?_))
  · rintro _ ⟨y, hy, rfl⟩; dsimp only [g]; linarith [le_csSup (hbdd x hx) ⟨y, hy, rfl⟩]
  · rintro _ ⟨y, hy, rfl⟩
    have hle : g x y ≤ sSup ((g x) '' Y) := le_csSup (hg_bdd x hx) ⟨y, hy, rfl⟩
    dsimp only [g] at hle; linarith

/-- Pointwise supremum over a nonempty `Y` preserves `StrongConvexOn` on any real normed space. -/
theorem strongConvexOn_sSup_of_forall {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {X : Set E₁} {Y : Set E₂} {lam₁ : ℝ} {f : E₁ → E₂ → ℝ} (hYne : Y.Nonempty)
    (hsc : ∀ y ∈ Y, StrongConvexOn X lam₁ (fun x ↦ f x y))
    (hbdd : ∀ x ∈ X, BddAbove ((f x) '' Y)) :
    StrongConvexOn X lam₁ (fun x ↦ sSup ((f x) '' Y)) := by
  obtain ⟨y₀, hy₀⟩ := hYne
  refine ⟨(hsc y₀ hy₀).1, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; refine csSup_le (Set.Nonempty.image _ ⟨y₀, hy₀⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hy_sc := (hsc y hy).2 hx₁ hx₂ ha hb hab; simp only [smul_eq_mul] at hy_sc
  linarith [mul_le_mul_of_nonneg_left (le_csSup (hbdd x₁ hx₁) ⟨y, hy, rfl⟩) ha,
    mul_le_mul_of_nonneg_left (le_csSup (hbdd x₂ hx₂) ⟨y, hy, rfl⟩) hb]

/-- **Primal Polyak–Łojasiewicz inheritance for supremum envelopes**: if every slice `x ↦ f x y`
(`y ∈ Y`) satisfies `IsPolyakLojasiewicz μ_x (fInf y)`, `yHat x ∈ Y` maximizes `f x` on `Y`, and
`xStar` globally minimizes `sSup ((f ·) '' Y)`, then the envelope is `μ_x`-PL. -/
theorem isPolyakLojasiewicz_sSup_of_forall {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    {Y : Set E₂} {μ_x : ℝ} {fInf : E₂ → ℝ} {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁}
    {yHat : E₁ → E₂} {xStar : E₁} (hYne : Y.Nonempty)
    (hyHat_mem : ∀ x, yHat x ∈ Y) (hyHat_max : ∀ x, IsMaxOn (f x) Y (yHat x))
    (hpl : ∀ y ∈ Y, TauCeti.IsPolyakLojasiewicz μ_x (fInf y) (fun x ↦ f x y) (fun x ↦ gx x y))
    (hmin : IsMinOn (fun x ↦ sSup ((f x) '' Y)) univ xStar) :
    TauCeti.IsPolyakLojasiewicz μ_x (sSup ((f xStar) '' Y))
      (fun x ↦ sSup ((f x) '' Y)) (fun x ↦ gx x (yHat x)) := by
  obtain ⟨y₀, hy₀⟩ := hYne
  have hsup_eq : ∀ x, sSup ((f x) '' Y) = f x (yHat x) :=
    fun x ↦ sSup_image_eq_of_isMaxOn (hyHat_mem x) (hyHat_max x)
  refine ⟨(hpl y₀ hy₀).pos, fun x ↦ ⟨hmin (mem_univ x), ?_⟩⟩
  have hyx : yHat x ∈ Y := hyHat_mem x
  have hinf_le : fInf (yHat x) ≤ sSup ((f xStar) '' Y) :=
    ((hpl (yHat x) hyx).le_apply xStar).trans
      ((hyHat_max xStar hyx).trans_eq (hsup_eq xStar).symm)
  have hμx : 0 < μ_x := (hpl y₀ hy₀).pos; dsimp only; rw [hsup_eq x]
  exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans
    ((hpl (yHat x) hyx).two_mul_sub_le_norm_sq x)

/-- **Global envelope minimizer yields a saddle point under primal PL** on `Set.univ × Y`. -/
theorem isSaddlePointOn_of_isMinOn_sSup {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] {Y : Set E₂} {μ_x : ℝ} {fInf : E₂ → ℝ}
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {yHat : E₁ → E₂} {xStar : E₁}
    (hyHat_max : IsMaxOn (f xStar) Y (yHat xStar))
    (hdP : HasFDerivAt (fun x ↦ sSup ((f x) '' Y)) (innerSL ℝ (gx xStar (yHat xStar))) xStar)
    (hpl : TauCeti.IsPolyakLojasiewicz μ_x (fInf (yHat xStar))
      (fun x ↦ f x (yHat xStar)) (fun x ↦ gx x (yHat xStar)))
    (hmin : IsMinOn (fun x ↦ sSup ((f x) '' Y)) univ xStar) :
    IsSaddlePointOn univ Y f xStar (yHat xStar) := by
  set g0 : E₁ := gx xStar (yHat xStar)
  let φ : ℝ → ℝ := fun t ↦ sSup ((f (xStar + t • g0)) '' Y)
  have hloc : IsLocalMin φ 0 :=
    Eventually.of_forall fun t ↦ by simpa [φ] using hmin (mem_univ (xStar + t • g0))
  have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • g0) g0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g0).const_add xStar
  have hd0 : HasFDerivAt (fun x ↦ sSup ((f x) '' Y)) (innerSL ℝ g0) (xStar + (0 : ℝ) • g0) := by
    simpa only [zero_smul, add_zero] using hdP
  have hd : HasDerivAt φ (‖g0‖ ^ 2) 0 := by
    simpa [φ, Function.comp_def, real_inner_self_eq_norm_sq] using
      hd0.comp_hasDerivAt (0 : ℝ) hpath
  have hg0 : g0 = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (IsLocalMin.hasDerivAt_eq_zero hloc hd))
  exact fun x _ y hy ↦
    (hyHat_max hy).trans ((hpl.apply_eq_of_eq_zero hg0).trans_le (hpl.le_apply x))

/-- Specialization of `isSaddlePointOn_of_isMinOn_sSup` to `strongConcaveArgmax Y f xStar`. -/
theorem isSaddlePointOn_strongConcaveArgmax_of_isMinOn {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {Y : Set E₂} {μ_x μ_y ℓ : ℝ} {fInf : E₂ → ℝ} {f : E₁ → E₂ → ℝ}
    {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {xStar : E₁}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hμy : 0 < μ_y) (hℓ : 0 ≤ ℓ)
    (hconc : ∀ x, StrongConcaveOn Y μ_y (f x))
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x, ∀ y ∈ Y, HasFDerivAt (f x) (innerSL ℝ (gy x y)) y)
    (hlip : ∀ (x₁ x₂ : E₁), ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      ‖saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) -
        saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂))‖ ≤
        ℓ * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖)
    (hpl : ∀ y ∈ Y, TauCeti.IsPolyakLojasiewicz μ_x (fInf y) (fun x ↦ f x y) (fun x ↦ gx x y))
    (hmin : IsMinOn (fun x ↦ sSup ((f x) '' Y)) univ xStar) :
    IsSaddlePointOn univ Y f xStar (strongConcaveArgmax Y f xStar) := by
  have hcont : ContinuousOn (f xStar) Y := fun y hy ↦
    (hdy xStar y hy).continuousAt.continuousWithinAt
  have hsm := hasLipschitzGrad_sSup_of_strongConcaveOn hYne hYcl hμy hℓ hconc hdx hdy hlip
  exact isSaddlePointOn_of_isMinOn_sSup
    (isMaxOn_strongConcaveArgmax hYne hYcl hcont (hconc xStar) hμy) (hsm.hasFDerivAt xStar)
    (hpl _ (strongConcaveArgmax_mem hYne hYcl hcont (hconc xStar) hμy)) hmin

/-- **Unique global-constrained saddle point** for a `lam₁`-strongly convex, `lam₂`-strongly
concave smooth minimax objective `h : E₁ → E₂ → ℝ` on `Set.univ × Y`. -/
theorem existsUnique_isSaddlePointOn_of_strongConvex_strongConcave {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {Y : Set E₂} {lam₁ lam₂ ℓ : ℝ} {h : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hℓ : 0 ≤ ℓ)
    (hconv : ∀ y ∈ Y, StrongConvexOn univ lam₁ (fun x ↦ h x y))
    (hconc : ∀ x, StrongConcaveOn Y lam₂ (h x))
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ h x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x, ∀ y ∈ Y, HasFDerivAt (h x) (innerSL ℝ (gy x y)) y)
    (hlip : ∀ (x₁ x₂ : E₁), ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      ‖saddleGradOp gx gy (WithLp.toLp 2 (x₁, y₁)) -
        saddleGradOp gx gy (WithLp.toLp 2 (x₂, y₂))‖ ≤
        ℓ * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖) :
    ∃! z : E₁ × E₂, z.2 ∈ Y ∧ IsSaddlePointOn univ Y h z.1 z.2 := by
  have hcont_y : ∀ x, ContinuousOn (h x) Y := fun x y hy ↦
    (hdy x y hy).continuousAt.continuousWithinAt
  have hbdd : ∀ x ∈ (univ : Set E₁), BddAbove ((h x) '' Y) := fun x _ ↦
    bddAbove_image_of_strongConcaveOn (hcont_y x) (hconc x) hlam₂
  have hP_smooth := hasLipschitzGrad_sSup_of_strongConcaveOn hYne hYcl hlam₂ hℓ hconc hdx hdy hlip
  obtain ⟨xStar, hxStar_min, hxStar_uniq⟩ := existsUnique_isMinOn_univ_of_strongConvexOn
    hP_smooth.continuous (strongConvexOn_sSup_of_forall hYne hconv hbdd) hlam₁
  set yStar : E₂ := strongConcaveArgmax Y h xStar
  have hyStar : yStar ∈ Y := strongConcaveArgmax_mem hYne hYcl (hcont_y xStar) (hconc xStar) hlam₂
  have hyStar_max : IsMaxOn (h xStar) Y yStar :=
    isMaxOn_strongConcaveArgmax hYne hYcl (hcont_y xStar) (hconc xStar) hlam₂
  have hgP_zero : gx xStar yStar = 0 := hP_smooth.grad_eq_zero_of_isMin hxStar_min
  have hsaddle : IsSaddlePointOn univ Y h xStar yStar := fun x _ y hy ↦ by
    have htan := (hconv yStar hyStar).add_inner_add_half_le_of_hasFDerivAt
      (g := fun x' ↦ gx x' yStar) (hdx xStar yStar) x
    rw [hgP_zero, inner_zero_left, add_zero] at htan
    have hy_le : h xStar y ≤ h xStar yStar := hyStar_max hy
    linarith [show 0 ≤ lam₁ / 2 * ‖x - xStar‖ ^ 2 by positivity]
  refine ⟨(xStar, yStar), ⟨hyStar, hsaddle⟩, ?_⟩
  rintro ⟨x', y'⟩ ⟨hy', hs'⟩; dsimp only at hy' hs'
  have hx'_eq : x' = xStar := hxStar_uniq x' fun x _ ↦ by
    change sSup ((h x') '' Y) ≤ sSup ((h x) '' Y)
    rw [sSup_image_eq_of_isMaxOn hy' (fun y hy ↦ hs' x' (mem_univ x') y hy)]
    exact (hs' x (mem_univ x) y' hy').trans (le_csSup (hbdd x (mem_univ x)) ⟨y', hy', rfl⟩)
  subst hx'_eq
  exact Prod.ext rfl (strongConcaveArgmax_eq_of_isMaxOn hYne hYcl (hcont_y x') (hconc x') hlam₂
    hy' (fun y hy ↦ hs' x' (mem_univ x') y hy)).symm

/-- **Quarter-norm distance-to-duality-gap bound** on `X × Y` (`0 ≤ lam₁`, `0 ≤ lam₂`). -/
theorem quarter_mul_norm_sub_sq_le_saddleGap_add {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {X : Set E₁} {Y : Set E₂} {lam₁ lam₂ : ℝ} {h : E₁ → E₂ → ℝ}
    {xStar x₀ x₁ xHat₀ xHat₁ : E₁} {yStar y₀ y₁ yHat₀ yHat₁ : E₂}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hconv : ∀ y ∈ Y, StrongConvexOn X lam₁ (fun x ↦ h x y))
    (hconc : ∀ x ∈ X, StrongConcaveOn Y lam₂ (fun y ↦ h x y))
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y) (hsaddle : IsSaddlePointOn X Y h xStar yStar)
    (hx₀ : x₀ ∈ X) (hx₁ : x₁ ∈ X) (hy₀ : y₀ ∈ Y) (hy₁ : y₁ ∈ Y)
    (hmin₀ : IsMinOn (fun x ↦ h x y₀) X xHat₀) (hxHat₁ : xHat₁ ∈ X)
    (hmin₁ : IsMinOn (fun x ↦ h x y₁) X xHat₁) (hmax₀ : IsMaxOn (fun y ↦ h x₀ y) Y yHat₀)
    (hyHat₁ : yHat₁ ∈ Y) (hmax₁ : IsMaxOn (fun y ↦ h x₁ y) Y yHat₁) :
    (lam₁ / 4) * ‖xHat₁ - x₀‖ ^ 2 + (lam₂ / 4) * ‖yHat₁ - y₀‖ ^ 2 ≤
      (h x₀ yHat₀ - h xHat₀ y₀) + (h x₁ yHat₁ - h xHat₁ y₁) := by
  have hmaxStar : IsMaxOn (fun y ↦ h xStar y) Y yStar := fun y hy ↦ hsaddle xStar hxStar y hy
  have hgx₀ := half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn
    (UniformConvexOn.neg (hconv yStar hyStar))
    (fun x hx ↦ neg_le_neg (hsaddle x hx yStar hyStar)) hxStar hx₀
  have hgy₀ := half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn
    (hconc xStar hxStar) hmaxStar hyStar hy₀
  have hgx₁ := half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn
    (UniformConvexOn.neg (hconv y₁ hy₁))
    (fun x hx ↦ neg_le_neg (isMinOn_iff.1 hmin₁ x hx)) hxHat₁ hxStar
  have hgy₁ := half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn
    (hconc x₁ hx₁) hmax₁ hyHat₁ hyStar
  simp only [Pi.neg_apply] at hgx₀ hgx₁
  rw [norm_sub_rev xStar xHat₁] at hgx₁; rw [norm_sub_rev yStar yHat₁] at hgy₁
  have htx := norm_sub_le_norm_sub_add_norm_sub xHat₁ xStar x₀
  have hty := norm_sub_le_norm_sub_add_norm_sub yHat₁ yStar y₀
  rw [norm_sub_rev xStar x₀] at htx; rw [norm_sub_rev yStar y₀] at hty
  have htri_x : ‖xHat₁ - x₀‖ ^ 2 ≤ 2 * (‖xHat₁ - xStar‖ ^ 2 + ‖x₀ - xStar‖ ^ 2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htx 2, sq_nonneg (‖xHat₁ - xStar‖ - ‖x₀ - xStar‖)]
  have htri_y : ‖yHat₁ - y₀‖ ^ 2 ≤ 2 * (‖yHat₁ - yStar‖ ^ 2 + ‖y₀ - yStar‖ ^ 2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hty 2, sq_nonneg (‖yHat₁ - yStar‖ - ‖y₀ - yStar‖)]
  nlinarith [isMaxOn_iff.1 hmax₀ yStar hyStar, isMinOn_iff.1 hmin₀ xStar hxStar,
    isMaxOn_iff.1 hmaxStar y₁ hy₁, hsaddle x₁ hx₁ yStar hyStar]

section MirrorProxInequalities
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Euclidean Mirror-Prox two-step projection inequality** on a nonempty complete convex `K`. -/
theorem inner_hilbertProjection_two_step_le {K : Set H}
    (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (z₀ ζ₁ ζ₂ : H) {z : H} (hz : z ∈ K) :
    ⟪ζ₂, GameTheory.hilbertProjection K hne hcomp hconv (z₀ - ζ₁) - z⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖z - z₀‖ ^ 2 -
        (1 / 2 : ℝ) * ‖GameTheory.hilbertProjection K hne hcomp hconv (z₀ - ζ₂) - z‖ ^ 2 -
        (1 / 2 : ℝ) * ‖GameTheory.hilbertProjection K hne hcomp hconv (z₀ - ζ₁) - z₀‖ ^ 2 -
        (1 / 2 : ℝ) * ‖GameTheory.hilbertProjection K hne hcomp hconv (z₀ - ζ₁) -
          GameTheory.hilbertProjection K hne hcomp hconv (z₀ - ζ₂)‖ ^ 2 + ‖ζ₁ - ζ₂‖ ^ 2 := by
  set w₁ := GameTheory.hilbertProjection K hne hcomp hconv (z₀ - ζ₁)
  set w₂ := GameTheory.hilbertProjection K hne hcomp hconv (z₀ - ζ₂)
  have hvi₂ := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (z₀ - ζ₂) hz
  have hvi₁ := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (z₀ - ζ₁)
    (GameTheory.hilbertProjection_mem K hne hcomp hconv (z₀ - ζ₂))
  change ⟪(z₀ - ζ₂) - w₂, z - w₂⟫_ℝ ≤ 0 at hvi₂; change ⟪(z₀ - ζ₁) - w₁, w₂ - w₁⟫_ℝ ≤ 0 at hvi₁
  rw [show (z₀ - ζ₂) - w₂ = (z₀ - w₂) - ζ₂ by abel, show z - w₂ = -(w₂ - z) by abel,
    inner_neg_right, inner_sub_left] at hvi₂
  rw [show (z₀ - ζ₁) - w₁ = (z₀ - w₁) - ζ₁ by abel, show w₂ - w₁ = -(w₁ - w₂) by abel,
    inner_neg_right, inner_sub_left] at hvi₁
  have h3pt₂ : ⟪z₀ - w₂, w₂ - z⟫_ℝ = (1 / 2 : ℝ) * ‖z - z₀‖ ^ 2 -
      (1 / 2 : ℝ) * ‖w₂ - z‖ ^ 2 - (1 / 2 : ℝ) * ‖w₂ - z₀‖ ^ 2 := by
    rw [show z - z₀ = -((w₂ - z) + (z₀ - w₂)) by abel, norm_neg, norm_add_sq_real,
      norm_sub_rev z₀ w₂, real_inner_comm (w₂ - z) (z₀ - w₂)]; ring
  have h3pt₁ : ⟪z₀ - w₁, w₁ - w₂⟫_ℝ = (1 / 2 : ℝ) * ‖w₂ - z₀‖ ^ 2 -
      (1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ 2 - (1 / 2 : ℝ) * ‖w₁ - z₀‖ ^ 2 := by
    rw [show w₂ - z₀ = (w₁ - z₀) - (w₁ - w₂) by abel, norm_sub_sq_real,
      show z₀ - w₁ = -(w₁ - z₀) by abel, inner_neg_left]; ring
  have hl := (GameTheory.lipschitzWith_one_hilbertProjection K hne hcomp hconv).dist_le_mul
    (z₀ - ζ₁) (z₀ - ζ₂)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hl
  rw [show (z₀ - ζ₁) - (z₀ - ζ₂) = -(ζ₁ - ζ₂) by abel, norm_neg] at hl
  have h1 := real_inner_le_norm (ζ₂ - ζ₁) (w₁ - w₂); rw [norm_sub_rev ζ₂ ζ₁] at h1
  have hcs : ⟪ζ₂ - ζ₁, w₁ - w₂⟫_ℝ ≤ ‖ζ₁ - ζ₂‖ ^ 2 := by nlinarith [norm_nonneg (ζ₁ - ζ₂)]
  have hdec : ⟪ζ₂, w₁ - z⟫_ℝ = ⟪ζ₂, w₂ - z⟫_ℝ + ⟪ζ₁, w₁ - w₂⟫_ℝ + ⟪ζ₂ - ζ₁, w₁ - w₂⟫_ℝ := by
    rw [show w₁ - z = (w₂ - z) + (w₁ - w₂) by abel, inner_add_right, inner_sub_left]; ring
  linarith

/-- **Projected mirror-descent telescoping sequence inequality** on a nonempty complete convex
set `K ⊆ H`. -/
theorem sum_inner_hilbertProjection_seq_le {K : Set H}
    (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    {ζ v : ℕ → H} {v₀ u : H} {T : ℕ} (hv₀ : v 0 = v₀)
    (hstep : ∀ t < T, v (t + 1) = GameTheory.hilbertProjection K hne hcomp hconv (v t - ζ t))
    (hu : u ∈ K) :
    ∑ t ∈ Finset.range T, ⟪ζ t, v t - u⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖v₀ - u‖ ^ 2 + (1 / 2 : ℝ) * ∑ t ∈ Finset.range T, ‖ζ t‖ ^ 2 := by
  have hone : ∀ t < T, ⟪ζ t, v t - u⟫_ℝ ≤ (1 / 2 : ℝ) * ‖v t - u‖ ^ 2 -
      (1 / 2 : ℝ) * ‖v (t + 1) - u‖ ^ 2 + (1 / 2 : ℝ) * ‖ζ t‖ ^ 2 := fun t ht ↦ by
    have hvi := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (v t - ζ t) hu
    rw [← hstep t ht, show (v t - ζ t) - v (t + 1) = (v t - v (t + 1)) - ζ t by abel,
      show u - v (t + 1) = -(v (t + 1) - u) by abel, inner_neg_right, inner_sub_left] at hvi
    have h3pt : ⟪v t - v (t + 1), v (t + 1) - u⟫_ℝ = (1 / 2 : ℝ) * ‖v t - u‖ ^ 2 -
        (1 / 2 : ℝ) * ‖v (t + 1) - u‖ ^ 2 - (1 / 2 : ℝ) * ‖v (t + 1) - v t‖ ^ 2 := by
      rw [show v t - u = (v (t + 1) - u) + (v t - v (t + 1)) by abel, norm_add_sq_real,
        norm_sub_rev (v (t + 1)) (v t), real_inner_comm (v (t + 1) - u) (v t - v (t + 1))]; ring
    have h1 := real_inner_le_norm (ζ t) (v t - v (t + 1))
    rw [norm_sub_rev (v t) (v (t + 1))] at h1
    have hcs : ⟪ζ t, v t - v (t + 1)⟫_ℝ ≤
        (1 / 2 : ℝ) * ‖v (t + 1) - v t‖ ^ 2 + (1 / 2 : ℝ) * ‖ζ t‖ ^ 2 := by
      nlinarith [sq_nonneg (‖ζ t‖ - ‖v (t + 1) - v t‖)]
    have hdec : ⟪ζ t, v t - u⟫_ℝ = ⟪ζ t, v t - v (t + 1)⟫_ℝ + ⟪ζ t, v (t + 1) - u⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    linarith
  have hsum := Finset.sum_le_sum fun t ht ↦ hone t (Finset.mem_range.1 ht)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun k ↦ (1 / 2 : ℝ) * ‖v k - u‖ ^ 2) T, hv₀] at hsum
  linarith [sq_nonneg ‖v T - u‖]
end MirrorProxInequalities

/-- Concrete Hilbert-space quadratic witness verifying `strongConcaveArgmax`, exact envelope value
`(1 / 2) * ‖x‖ ^ 2`, and `HasLipschitzGrad (2 + 2 ^ 2 / 1)` via
`hasLipschitzGrad_sSup_of_strongConcaveOn` for `f x y = ⟪x, y⟫_ℝ - (1 / 2) * ‖y‖ ^ 2`. -/
theorem danskinSmoothness_quadratic_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    let f : E → E → ℝ := fun x y ↦ ⟪x, y⟫_ℝ - (1 / 2 : ℝ) * ‖y‖ ^ 2
    (∀ x : E, strongConcaveArgmax univ f x = x) ∧
      (∀ x : E, sSup ((f x) '' univ) = (1 / 2 : ℝ) * ‖x‖ ^ 2) ∧
      TauCeti.HasLipschitzGrad (2 + 2 ^ 2 / 1) (fun x : E ↦ sSup ((f x) '' univ)) id := by
  intro f
  have hconc : ∀ x : E, StrongConcaveOn univ (1 : ℝ) (f x) := fun x ↦ by
    rw [strongConcaveOn_iff_convex,
      show (fun y : E ↦ f x y + 1 / (2 : ℝ) * ‖y‖ ^ 2) = fun y ↦ ⟪x, y⟫_ℝ by
        funext y; simp only [f]; ring]
    refine ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ ?_⟩
    simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]; linarith
  have hdx : ∀ x y : E, HasFDerivAt (fun x' : E ↦ f x' y) (innerSL ℝ y) x := fun x y ↦ by
    have h1 : HasFDerivAt (fun x' : E ↦ ⟪y, x'⟫_ℝ) (innerSL ℝ y) x := (innerSL ℝ y).hasFDerivAt
    rw [funext fun x' ↦ real_inner_comm x' y] at h1
    simpa only [f, sub_zero] using h1.sub_const ((1 / 2 : ℝ) * ‖y‖ ^ 2)
  have hdy : ∀ x : E, ∀ y ∈ (univ : Set E), HasFDerivAt (f x) (innerSL ℝ (x - y)) y := fun x y _ ↦
    ((innerSL ℝ x).hasFDerivAt.sub
      (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv
        (by ext v; simp only [smul_apply, nsmul_eq_mul, smul_eq_mul, innerSL_apply_apply]; ring))
      ).congr_fderiv (map_sub (innerSL ℝ) x y).symm
  have hcont : ∀ x : E, ContinuousOn (f x) univ := fun x y hy ↦
    (hdy x y hy).continuousAt.continuousWithinAt
  have harg : ∀ x : E, strongConcaveArgmax univ f x = x := fun x ↦
    strongConcaveArgmax_eq_of_isMaxOn univ_nonempty isClosed_univ (hcont x) (hconc x)
      zero_lt_one (mem_univ x) fun y _ ↦ by
        have hexp : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 := by
          simpa only [real_inner_comm y x] using norm_sub_sq_real y x
        change ⟪x, y⟫_ℝ - (1 / 2 : ℝ) * ‖y‖ ^ 2 ≤ ⟪x, x⟫_ℝ - (1 / 2 : ℝ) * ‖x‖ ^ 2
        rw [real_inner_self_eq_norm_sq]; nlinarith [sq_nonneg ‖y - x‖]
  have hlip : ∀ (x₁ x₂ : E), ∀ y₁ ∈ (univ : Set E), ∀ y₂ ∈ (univ : Set E),
      ‖saddleGradOp (fun _ y ↦ y) (fun x y ↦ x - y) (WithLp.toLp 2 (x₁, y₁)) -
        saddleGradOp (fun _ y ↦ y) (fun x y ↦ x - y) (WithLp.toLp 2 (x₂, y₂))‖ ≤
        2 * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖ := fun x₁ x₂ y₁ _ y₂ _ ↦ by
    have hb := norm_saddleGradOp_sub_le_global (gx := fun _ : E ↦ fun y : E ↦ y)
      (gy := fun x y : E ↦ x - y) (lxx := 0) (lxy := 1) (lyx := 1) (lyy := 1)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun a₁ a₂ b ↦ by rw [one_mul, show a₁ - b - (a₂ - b) = a₁ - a₂ by abel])
      (fun a b₁ b₂ ↦ by rw [one_mul, show a - b₁ - (a - b₂) = -(b₁ - b₂) by abel, norm_neg])
      (WithLp.toLp 2 (x₁, y₁)) (WithLp.toLp 2 (x₂, y₂))
    rwa [show saddleBlockLipConst 0 1 1 1 = 2 by rw [saddleBlockLipConst_def]; norm_num] at hb
  have hsm := hasLipschitzGrad_sSup_of_strongConcaveOn univ_nonempty isClosed_univ zero_lt_one
    (by norm_num : (0 : ℝ) ≤ 2) hconc hdx hdy hlip
  rw [show (fun x : E ↦ strongConcaveArgmax univ f x) = id from funext harg] at hsm
  refine ⟨harg, fun x ↦ ?_, hsm⟩
  rw [sSup_eq_apply_strongConcaveArgmax univ_nonempty isClosed_univ (hcont x) (hconc x)
    zero_lt_one, harg x]; simp only [f, real_inner_self_eq_norm_sq]; ring

/-- Concrete active Euclidean Mirror-Prox two-step witness on `K = Set.Icc (0 : ℝ) 1` where both
projections hit distinct boundary/interior points (`w₁ = 0 ≠ 1 / 2 = w₂`). -/
theorem mirrorProx_two_step_witness :
    let K : Set ℝ := Icc 0 1
    let hne : K.Nonempty := ⟨0, left_mem_Icc.2 zero_le_one⟩
    let hcomp : IsComplete K := isClosed_Icc.isComplete
    let hconv : Convex ℝ K := convex_Icc 0 1
    let w₁ := GameTheory.hilbertProjection K hne hcomp hconv (1 - 2)
    let w₂ := GameTheory.hilbertProjection K hne hcomp hconv (1 - (1 / 2 : ℝ))
    w₁ = 0 ∧ w₂ = 1 / 2 ∧ w₁ ≠ w₂ ∧ ⟪(1 / 2 : ℝ), w₁ - (0 : ℝ)⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖(0 : ℝ) - 1‖ ^ 2 - (1 / 2 : ℝ) * ‖w₂ - (0 : ℝ)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖w₁ - (1 : ℝ)‖ ^ 2 - (1 / 2 : ℝ) * ‖w₁ - w₂‖ ^ 2 +
        ‖(2 : ℝ) - 1 / 2‖ ^ 2 := by
  intro K hne hcomp hconv w₁ w₂
  have hw₁ : w₁ = 0 := ((GameTheory.eq_hilbertProjection_iff hne hcomp hconv).2
    ⟨left_mem_Icc.2 zero_le_one, fun y hy ↦ by
      simp only [sub_zero, RCLike.inner_apply, conj_trivial]; nlinarith [hy.1]⟩).symm
  have hw₂ : w₂ = 1 / 2 := by
    change GameTheory.hilbertProjection K hne hcomp hconv (1 - (1 / 2 : ℝ)) = 1 / 2
    rw [GameTheory.hilbertProjection_eq_self hne hcomp hconv ⟨by norm_num, by norm_num⟩]; norm_num
  exact ⟨hw₁, hw₂, by rw [hw₁, hw₂]; norm_num,
    inner_hilbertProjection_two_step_le hne hcomp hconv 1 2 (1 / 2) (left_mem_Icc.2 zero_le_one)⟩

end Optimization
