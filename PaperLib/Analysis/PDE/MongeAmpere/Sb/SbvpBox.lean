/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.SbvpSetup

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# Domain Boxes, Extension Bounds, and Fixed-Point Upgrades for Fourth-Order Continuation

This module provides the reusable infrastructure supporting the two-stage Leray–Schauder
continuation proof in `SbvpContinuation`:

1. **Congruence, boundary extension, and compactness helpers**:
   `eventuallyEq_gradient`, `domainCk_eq_of_eqOn_open`, `norm_iteratedFDeriv_sub_le`,
   `eval_bounds_of_interior`, `hessMatrix3_det_bounds_of_interior`,
   `hessMatrix3_quad_lower_of_interior`, `domainCk2_norm_le_of_c3_bound`,
   `convex_combo_eval_bounds`, `isCompact_prod_image_of_closedBall`,
   `isCompact_prod_singleton_of_closedBall`, `build_psi_dom`, `tendsto_F_rhs_pointwise`.
2. **Product-space boxes (`sbvpBoxOpen`, `sbvpBoxClosed`)**:
   open and closed boxes in `DomainCkHolderSpace 3 γ × DomainCkHolderSpace 2 γ` with `@[simp]`
   membership characterizations and openness/closedness/inclusion lemmas.
3. **Base solution & fixed-point upgrade**:
   `base_solution_u_star` (builds the `t = 0` solution `det D²u_* = 1` and extracts
   `lam_ap ≤ 1 ≤ Lam_ap`) and `fixed_point_upgrade` (upgrades any coupled fixed point `(v, w)` to
   a classical `C^{4,β}` solution `u_β` via `SchurBootstrap` and invokes `hApriori t`).
-/

public section

noncomputable section

open PaperLib.PDE (DomainCkHolderSpace IsUniformlyConvexDomainOfClass dense_open_in_closure
  det_mongeAmpereHessian mongeAmpereCofactor mongeAmpereCofactor_def mongeAmpereDet
  mongeAmpereHessian mongeAmpereHessian_apply)
open Metric Set Topology Filter
open scoped ContDiff Gradient Matrix NNReal

namespace TauCeti.PDE

/-! ## Section 1: Congruence, Extension, and Compactness Helpers -/

section Helpers

/-- Local equality of smooth functions implies local equality of their gradients. -/
theorem eventuallyEq_gradient {m : ℕ}
    {f g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (m + 1))}
    (h : f =ᶠ[𝓝 x] g) : (∇ f) =ᶠ[𝓝 x] (∇ g) :=
  h.eventuallyEq_nhds.mono fun _ hy ↦ by simp only [gradient, hy.fderiv_eq]

/-- Two elements of `DomainCkHolderSpace k α` that agree on the open set `Ω` are equal. -/
theorem domainCk_eq_of_eqOn_open {m k : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {u v : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ}
    (h : ∀ x (hx : x ∈ Ω), u ⟨x, subset_closure hx⟩ = v ⟨x, subset_closure hx⟩) : u = v := by
  have hcl : EqOn u.toAmbientFun v.toAmbientFun (closure Ω) :=
    eqOn_closure_of_continuousOn_eqOn_open_euc u.continuousOn_closure v.continuousOn_closure
      fun x hx ↦ by
        rw [u.toAmbientFun_of_mem (subset_closure hx), v.toAmbientFun_of_mem (subset_closure hx),
          DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe]
        exact h x hx
  refine DomainCkHolderSpace.ext fun z ↦ ?_
  have hz := hcl z.2
  rwa [u.toAmbientFun_of_mem z.2, v.toAmbientFun_of_mem z.2,
    DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe] at hz

/-- Pointwise bound on the difference of `r`-th Fréchet derivatives in `DomainCkHolderSpace k α`. -/
theorem norm_iteratedFDeriv_sub_le {m k : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (u v : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ)
    {r : ℕ} (hr : r ≤ k) {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) :
    ‖iteratedFDeriv ℝ r u.toAmbientFun x - iteratedFDeriv ℝ r v.toAmbientFun x‖ ≤ ‖u - v‖ := by
  have hrl : r < k + 1 := Nat.lt_succ_of_le hr
  have hu := u.iteratedFDeriv_toAmbientFun_eq ⟨r, hrl⟩ hx
  have hv := v.iteratedFDeriv_toAmbientFun_eq ⟨r, hrl⟩ hx
  have huv := (u - v).iteratedFDeriv_toAmbientFun_eq ⟨r, hrl⟩ hx
  have hdiff : (u - v).iteratedFDeriv ⟨r, hrl⟩ =
      u.iteratedFDeriv ⟨r, hrl⟩ - v.iteratedFDeriv ⟨r, hrl⟩ := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ v, DomainCkHolderSpace.iteratedFDeriv_add,
      DomainCkHolderSpace.iteratedFDeriv_smul, neg_one_smul, sub_eq_add_neg]
  have heq : iteratedFDeriv ℝ r u.toAmbientFun x - iteratedFDeriv ℝ r v.toAmbientFun x =
      iteratedFDeriv ℝ r (u - v).toAmbientFun x := by
    rw [hu, hv, huv, hdiff]; rfl
  rw [heq]
  exact (u - v).norm_iteratedFDeriv_apply_le hr hx

/-- Extend pointwise `[a, b]` bounds of `w ∈ DomainCkHolderSpace k α` from `Ω` to `closure Ω`. -/
theorem eval_bounds_of_interior {m k : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (w : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ) {a b : ℝ}
    (h : ∀ x (hx : x ∈ Ω), a ≤ w ⟨x, subset_closure hx⟩ ∧ w ⟨x, subset_closure hx⟩ ≤ b) :
    ∀ z : closure Ω, a ≤ w z ∧ w z ≤ b := by
  have hcont : Continuous (fun z : closure Ω ↦ w z) :=
    (continuousOn_iff_continuous_domRestrict.1 w.continuousOn_closure).congr fun z ↦ by
      change w.toAmbientFun z.1 = w z
      rw [w.toAmbientFun_of_mem z.2, DomainCkHolderSpace.toFun_eq_coe]
  have hdense : Dense {z : closure Ω | z.1 ∈ Ω} := dense_open_in_closure Ω
  intro z
  have hmem : z ∈ closure {y : closure Ω | y.1 ∈ Ω} := by rw [hdense.closure_eq]; exact mem_univ z
  refine ⟨?_, ?_⟩
  · have hcl : IsClosed {y : closure Ω | a ≤ w y} := isClosed_le continuous_const hcont
    exact (closure_minimal (fun y hy ↦ (h y.1 hy).1) hcl hmem : a ≤ w z)
  · have hcl : IsClosed {y : closure Ω | w y ≤ b} := isClosed_le hcont continuous_const
    exact (closure_minimal (fun y hy ↦ (h y.1 hy).2) hcl hmem : w z ≤ b)

/-- Extend `[a, b]` determinant bounds of `v ∈ DomainCkHolderSpace 3 α` from `Ω` to `closure Ω`. -/
theorem hessMatrix3_det_bounds_of_interior {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (v : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ) {a b : ℝ}
    (h : ∀ x ∈ Ω, a ≤ mongeAmpereDet v.toAmbientFun x ∧ mongeAmpereDet v.toAmbientFun x ≤ b) :
    ∀ z : closure Ω, a ≤ (hessMatrix3 hΩ_open v z).det ∧ (hessMatrix3 hΩ_open v z).det ≤ b := by
  let q : closure Ω → ℝ := fun z ↦ (hessMatrix3 hΩ_open v z).det
  have hcont : Continuous q := continuous_hessMatrix3_det hΩ_open v
  have hdense : Dense {z : closure Ω | z.1 ∈ Ω} := dense_open_in_closure Ω
  intro z
  have hmem : z ∈ closure {y : closure Ω | y.1 ∈ Ω} := by rw [hdense.closure_eq]; exact mem_univ z
  refine ⟨?_, ?_⟩
  · have hcl : IsClosed {y : closure Ω | a ≤ q y} := isClosed_le continuous_const hcont
    have hsub : {y : closure Ω | y.1 ∈ Ω} ⊆ {y : closure Ω | a ≤ q y} := fun y hy ↦ by
      cases y with
      | mk x hx =>
        change a ≤ (hessMatrix3 hΩ_open v ⟨x, hx⟩).det
        rw [hessMatrix3_eq_mongeAmpereHessian hΩ_open v hy, det_mongeAmpereHessian]
        exact (h x hy).1
    exact (closure_minimal hsub hcl hmem : a ≤ q z)
  · have hcl : IsClosed {y : closure Ω | q y ≤ b} := isClosed_le hcont continuous_const
    have hsub : {y : closure Ω | y.1 ∈ Ω} ⊆ {y : closure Ω | q y ≤ b} := fun y hy ↦ by
      cases y with
      | mk x hx =>
        change (hessMatrix3 hΩ_open v ⟨x, hx⟩).det ≤ b
        rw [hessMatrix3_eq_mongeAmpereHessian hΩ_open v hy, det_mongeAmpereHessian]
        exact (h x hy).2
    exact (closure_minimal hsub hcl hmem : q z ≤ b)

/-- Extend the quadratic form lower bound of `mongeAmpereHessian v` from `Ω` to `closure Ω`. -/
theorem hessMatrix3_quad_lower_of_interior {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (v : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ) {lam_H Lam_H : ℝ}
    (hell : UniformlyEllipticOn Ω (mongeAmpereHessian v.toAmbientFun) lam_H Lam_H) :
    ∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
      lam_H ≤ (hessMatrix3 hΩ_open v z).toQuadraticForm' ξ := by
  have hdense : Dense {z : closure Ω | z.1 ∈ Ω} := dense_open_in_closure Ω
  intro z ξ hξ
  rw [hessMatrix3_quad_eq_iteratedFDeriv hΩ_open v z ξ]
  let q : closure Ω → ℝ := fun y ↦ v.iteratedFDeriv ⟨2, by omega⟩ y ![ξ, ξ]
  have hcont : Continuous q :=
    (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin (m + 1))) ℝ ![ξ, ξ]).continuous.comp
      (v.iteratedFDeriv ⟨2, by omega⟩).continuous
  have hcl : IsClosed {y : closure Ω | lam_H ≤ q y} := isClosed_le continuous_const hcont
  have hsub : {y : closure Ω | y.1 ∈ Ω} ⊆ {y : closure Ω | lam_H ≤ q y} := fun y hy ↦ by
    cases y with
    | mk x hx =>
      change lam_H ≤ v.iteratedFDeriv ⟨2, by omega⟩ ⟨x, hx⟩ ![ξ, ξ]
      rw [← hessMatrix3_quad_eq_iteratedFDeriv hΩ_open v ⟨x, hx⟩ ξ,
        hessMatrix3_eq_mongeAmpereHessian hΩ_open v hy]
      have h1 := ((uniformlyEllipticOn_iff.1 hell).2.2 hy).1 ξ
      rwa [hξ, one_pow, mul_one] at h1
  have hmem : z ∈ closure {y : closure Ω | y.1 ∈ Ω} := by rw [hdense.closure_eq]; exact mem_univ z
  exact (closure_minimal hsub hcl hmem : lam_H ≤ q z)

/-- Control the `DomainCkHolderSpace 2 β` norm by a `C³` bound on `Ω`. -/
theorem domainCk2_norm_le_of_c3_bound {m : ℕ} {β : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hβ : 0 < β) (hβ1 : β ≤ 1)
    (u₂ : DomainCkHolderSpace 2 β ⟨Ω, hΩ_open⟩ ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hcd : ContDiffOn ℝ 3 u₂.toAmbientFun Ω)
    (hbnd : ∀ r ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ r u₂.toAmbientFun x‖ ≤ M) :
    ‖u₂‖ ≤ (3 : ℝ) * M + M * ((Metric.diam Ω).toNNReal ^ ((1 : ℝ) - β) : ℝ) := by
  have hloc := localCkHolder_of_contDiffOn_succ_bound (k := 2) (γ := β) (B := M.toNNReal)
    hΩ_open hΩ_conv hΩ_bdd hβ1 hcd fun r hr x hx ↦
      (hbnd r hr x hx).trans (Real.le_coe_toNNReal M)
  obtain ⟨w, hw_eq, hw_norm⟩ :=
    exists_domainCkHolder_of_localCkHolder hΩ_open hΩ_conv hβ hloc
  have heq : u₂ = w := domainCk_eq_of_eqOn_open hΩ_open fun x hx ↦ by
    rw [hw_eq x hx, u₂.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe]
  rw [heq]
  refine hw_norm.trans (le_of_eq ?_)
  rw [NNReal.coe_mul, Real.coe_toNNReal M hM]
  push_cast
  ring

/-- Convex combination `(1 - s) • one_k + s • w` preserves norm bound `R` and pointwise `[a, b]`. -/
theorem convex_combo_eval_bounds {m k : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (one_k w : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ)
    (hone : ∀ z : closure Ω, one_k z = 1)
    {R a b s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h1_norm : ‖one_k‖ ≤ R) (hw_norm : ‖w‖ ≤ R)
    (ha1 : a ≤ 1) (h1b : 1 ≤ b)
    (hw_bnd : ∀ z : closure Ω, a ≤ w z ∧ w z ≤ b) :
    ‖(1 - s) • one_k + s • w‖ ≤ R ∧
      ∀ z : closure Ω,
        a ≤ ((1 - s) • one_k + s • w) z ∧ ((1 - s) • one_k + s • w) z ≤ b := by
  have hs0 : 0 ≤ s := hs.1
  have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  refine ⟨?_, fun z ↦ ?_⟩
  · calc ‖(1 - s) • one_k + s • w‖
        ≤ ‖(1 - s) • one_k‖ + ‖s • w‖ := norm_add_le _ _
      _ = |1 - s| * ‖one_k‖ + |s| * ‖w‖ := by simp [norm_smul]
      _ = (1 - s) * ‖one_k‖ + s * ‖w‖ := by rw [abs_of_nonneg hs1, abs_of_nonneg hs0]
      _ ≤ (1 - s) * R + s * R := add_le_add (mul_le_mul_of_nonneg_left h1_norm hs1)
          (mul_le_mul_of_nonneg_left hw_norm hs0)
      _ = R := by ring
  · rw [DomainCkHolderSpace.coe_add, Pi.add_apply, DomainCkHolderSpace.coe_smul,
      DomainCkHolderSpace.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hone z, mul_one]
    exact ⟨by nlinarith [(hw_bnd z).1], by nlinarith [(hw_bnd z).2]⟩

/-- Relative compactness of a product image factored through two compact linear operators. -/
theorem isCompact_prod_image_of_closedBall
    {A X₁ X₂ Y₁ Y₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    {S : Set A} {f : A → Y₁ × Y₂}
    {L₁ : X₁ →L[ℝ] Y₁} (hL₁ : IsCompactOperator (L₁ : X₁ →ₗ[ℝ] Y₁))
    {L₂ : X₂ →L[ℝ] Y₂} (hL₂ : IsCompactOperator (L₂ : X₂ →ₗ[ℝ] Y₂))
    {M₁ M₂ : ℝ}
    (hfac : ∀ a ∈ S, ∃ x₁ : X₁, ∃ x₂ : X₂,
      ‖x₁‖ ≤ M₁ ∧ ‖x₂‖ ≤ M₂ ∧ f a = (L₁ x₁, L₂ x₂)) :
    IsCompact (closure (f '' S)) := by
  let K₁ : Set Y₁ := closure ((L₁ : X₁ →ₗ[ℝ] Y₁) '' closedBall 0 M₁)
  let K₂ : Set Y₂ := closure ((L₂ : X₂ →ₗ[ℝ] Y₂) '' closedBall 0 M₂)
  have hK₁ : IsCompact K₁ := hL₁.isCompact_closure_image_closedBall M₁
  have hK₂ : IsCompact K₂ := hL₂.isCompact_closure_image_closedBall M₂
  have hsub : f '' S ⊆ K₁ ×ˢ K₂ := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨x₁, x₂, h1, h2, heq⟩ := hfac a ha
    rw [heq]
    exact ⟨subset_closure ⟨x₁, by simpa [mem_closedBall, dist_zero_right] using h1, rfl⟩,
      subset_closure ⟨x₂, by simpa [mem_closedBall, dist_zero_right] using h2, rfl⟩⟩
  exact (hK₁.prod hK₂).of_isClosed_subset isClosed_closure
    (closure_minimal hsub (isClosed_closure.prod isClosed_closure))

/-- Relative compactness of a product image with constant second coordinate. -/
theorem isCompact_prod_singleton_of_closedBall
    {A X₁ Y₁ Y₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [TopologicalSpace Y₂] [T1Space Y₂]
    {S : Set A} {f : A → Y₁ × Y₂} {c₂ : Y₂}
    {L₁ : X₁ →L[ℝ] Y₁} (hL₁ : IsCompactOperator (L₁ : X₁ →ₗ[ℝ] Y₁))
    {M₁ : ℝ}
    (hfac : ∀ a ∈ S, ∃ x₁ : X₁, ‖x₁‖ ≤ M₁ ∧ f a = (L₁ x₁, c₂)) :
    IsCompact (closure (f '' S)) := by
  let K₁ : Set Y₁ := closure ((L₁ : X₁ →ₗ[ℝ] Y₁) '' closedBall 0 M₁)
  have hK₁ : IsCompact K₁ := hL₁.isCompact_closure_image_closedBall M₁
  have hsub : f '' S ⊆ K₁ ×ˢ ({c₂} : Set Y₂) := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨x₁, h1, heq⟩ := hfac a ha
    rw [heq]
    exact ⟨subset_closure ⟨x₁, by simpa [mem_closedBall, dist_zero_right] using h1, rfl⟩, rfl⟩
  exact (hK₁.prod isCompact_singleton).of_isClosed_subset isClosed_closure
    (closure_minimal hsub (isClosed_closure.prod isClosed_singleton))

/-- Embed a `C³` bounded boundary datum `ψ` into `DomainCkHolderSpace 2 β`. -/
theorem build_psi_dom {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1)
    {ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mψ : ℝ}
    (hψ_cont : ContinuousOn ψ (closure Ω)) (hψ_cd : ContDiffOn ℝ 3 ψ Ω)
    (hψ_bdd : ∀ r ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ r ψ x‖ ≤ Mψ) :
    ∃ ψ_dom : DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ,
      ∀ z : closure Ω, ψ_dom z = ψ z.1 := by
  have hloc := localCkHolder_of_contDiffOn_succ_bound (k := 2) (γ := β) (B := Mψ.toNNReal)
    hΩ.isOpen hΩ.convex hΩ.isBounded hβ1.le hψ_cd fun r hr x hx ↦
      (hψ_bdd r hr x hx).trans (Real.le_coe_toNNReal Mψ)
  obtain ⟨ψ_dom, hψ_eq, -⟩ :=
    exists_domainCkHolder_of_localCkHolder hΩ.isOpen hΩ.convex hβ hloc
  have hcl : EqOn ψ_dom.toAmbientFun ψ (closure Ω) :=
    eqOn_closure_of_continuousOn_eqOn_open_euc ψ_dom.continuousOn_closure hψ_cont fun x hx ↦ by
      rw [ψ_dom.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe,
        hψ_eq x hx]
  refine ⟨ψ_dom, fun z ↦ ?_⟩
  have h := hcl z.2
  rwa [ψ_dom.toAmbientFun_of_mem z.2, DomainCkHolderSpace.toFun_eq_coe] at h

/-- Pointwise convergence of the nonlinear forcing `F_rhs` along a sequence converging in
`DomainCkHolderSpace 3 γ`. -/
theorem tendsto_F_rhs_pointwise {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ_open : IsOpen Ω) {γ : ℝ≥0} {δ₁ δ₂ R : ℝ} (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂) (hR : 0 ≤ R)
    (F_rhs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin (m + 1)) →
      (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) → ℝ)
    (hF_cont : ∀ {d₁ d₂ r : ℝ}, 0 < d₁ → d₁ ≤ d₂ → 0 ≤ r →
      ∀ (v : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
        (v_lim : EuclideanSpace ℝ (Fin (m + 1)) → ℝ),
        (∀ j, ContinuousOn (v j) (closure Ω) ∧ ContDiffOn ℝ 3 (v j) Ω ∧ ConvexOn ℝ Ω (v j) ∧
          (∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k (v j) x‖ ≤ r) ∧
          (∀ x ∈ Ω, d₁ ≤ mongeAmpereDet (v j) x ∧ mongeAmpereDet (v j) x ≤ d₂)) →
        ContinuousOn v_lim (closure Ω) → ContDiffOn ℝ 3 v_lim Ω → ConvexOn ℝ Ω v_lim →
        (∀ k ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k v_lim x‖ ≤ r) →
        (∀ x ∈ Ω, d₁ ≤ mongeAmpereDet v_lim x ∧ mongeAmpereDet v_lim x ≤ d₂) →
        (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ k ≤ 2, ∀ x ∈ Ω,
          ‖iteratedFDeriv ℝ k (v j) x - iteratedFDeriv ℝ k v_lim x‖ ≤ ε) →
        ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ x ∈ Ω,
          |F_rhs x (v j x) (∇ (v j) x) (fderiv ℝ (∇ (v j)) x) -
            F_rhs x (v_lim x) (∇ v_lim x) (fderiv ℝ (∇ v_lim) x)| ≤ ε)
    {v_seq : ℕ → DomainCkHolderSpace 3 γ ⟨Ω, hΩ_open⟩ ℝ}
    {v_lim : DomainCkHolderSpace 3 γ ⟨Ω, hΩ_open⟩ ℝ}
    (hv_tend : Tendsto v_seq atTop (𝓝 v_lim))
    (hv_conv : ∀ j, ConvexOn ℝ Ω (v_seq j).toAmbientFun)
    (hv_norm : ∀ j, ‖v_seq j‖ ≤ R)
    (hv_det : ∀ j, ∀ x ∈ Ω,
      δ₁ ≤ mongeAmpereDet (v_seq j).toAmbientFun x ∧
        mongeAmpereDet (v_seq j).toAmbientFun x ≤ δ₂)
    (hlim_conv : ConvexOn ℝ Ω v_lim.toAmbientFun)
    (hlim_norm : ‖v_lim‖ ≤ R)
    (hlim_det : ∀ x ∈ Ω,
      δ₁ ≤ mongeAmpereDet v_lim.toAmbientFun x ∧ mongeAmpereDet v_lim.toAmbientFun x ≤ δ₂) :
    ∀ x ∈ Ω, Tendsto (fun j ↦ F_rhs x ((v_seq j).toAmbientFun x) (∇ (v_seq j).toAmbientFun x)
        (fderiv ℝ (∇ (v_seq j).toAmbientFun) x))
      atTop (𝓝 (F_rhs x (v_lim.toAmbientFun x) (∇ v_lim.toAmbientFun x)
        (fderiv ℝ (∇ v_lim.toAmbientFun) x))) := by
  have hunif := hF_cont hδ₁ hδ₁₂ hR (fun j ↦ (v_seq j).toAmbientFun) v_lim.toAmbientFun
    (fun j ↦ ⟨(v_seq j).continuousOn_closure, (v_seq j).contDiffOn, hv_conv j,
      fun r hr x hx ↦ ((v_seq j).norm_iteratedFDeriv_apply_le hr hx).trans (hv_norm j),
      hv_det j⟩)
    v_lim.continuousOn_closure v_lim.contDiffOn hlim_conv
    (fun r hr x hx ↦ (v_lim.norm_iteratedFDeriv_apply_le hr hx).trans hlim_norm)
    hlim_det
    (fun ε hε ↦ by
      obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 hv_tend ε hε
      refine ⟨J, fun j hj r hr x hx ↦ ?_⟩
      have hd : ‖v_seq j - v_lim‖ < ε := by simpa only [dist_eq_norm] using hJ j hj
      exact (norm_iteratedFDeriv_sub_le hΩ_open (v_seq j) v_lim (hr.trans (by omega)) hx).trans
        hd.le)
  intro x hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨J, fun j hj ↦ ?_⟩
  rw [Real.dist_eq]
  exact (hJ j hj x hx).trans_lt (half_lt_self hε)

end Helpers

/-! ## Section 2: Open and Closed Continuation Boxes -/

section BoxDefs

/-- Open continuation box in `DomainCkHolderSpace 3 γ × DomainCkHolderSpace 2 γ`. -/
def sbvpBoxOpen {m : ℕ} {γ : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (R_v R_w a_w b_w c_q a_d b_d : ℝ) :
    Set (DomainCkHolderSpace 3 γ ⟨Ω, hΩ_open⟩ ℝ × DomainCkHolderSpace 2 γ ⟨Ω, hΩ_open⟩ ℝ) :=
  {p | ‖p.1‖ < R_v ∧ ‖p.2‖ < R_w ∧
    (∀ z : closure Ω, a_w < p.2 z ∧ p.2 z < b_w) ∧
    (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
      c_q < (hessMatrix3 hΩ_open p.1 z).toQuadraticForm' ξ) ∧
    (∀ z : closure Ω, a_d < (hessMatrix3 hΩ_open p.1 z).det ∧
      (hessMatrix3 hΩ_open p.1 z).det < b_d)}

/-- Closed continuation box in `DomainCkHolderSpace 3 γ × DomainCkHolderSpace 2 γ`. -/
def sbvpBoxClosed {m : ℕ} {γ : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ_open : IsOpen Ω) (R_v R_w a_w b_w c_q a_d b_d : ℝ) :
    Set (DomainCkHolderSpace 3 γ ⟨Ω, hΩ_open⟩ ℝ × DomainCkHolderSpace 2 γ ⟨Ω, hΩ_open⟩ ℝ) :=
  {p | ‖p.1‖ ≤ R_v ∧ ‖p.2‖ ≤ R_w ∧
    (∀ z : closure Ω, a_w ≤ p.2 z ∧ p.2 z ≤ b_w) ∧
    (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
      c_q ≤ (hessMatrix3 hΩ_open p.1 z).toQuadraticForm' ξ) ∧
    (∀ z : closure Ω, a_d ≤ (hessMatrix3 hΩ_open p.1 z).det ∧
      (hessMatrix3 hΩ_open p.1 z).det ≤ b_d)}

@[simp]
theorem mem_sbvpBoxOpen_iff {m : ℕ} {γ : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (R_v R_w a_w b_w c_q a_d b_d : ℝ)
    (p : DomainCkHolderSpace 3 γ ⟨Ω, hΩ_open⟩ ℝ × DomainCkHolderSpace 2 γ ⟨Ω, hΩ_open⟩ ℝ) :
    p ∈ sbvpBoxOpen (γ := γ) hΩ_open R_v R_w a_w b_w c_q a_d b_d ↔
      ‖p.1‖ < R_v ∧ ‖p.2‖ < R_w ∧
      (∀ z : closure Ω, a_w < p.2 z ∧ p.2 z < b_w) ∧
      (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
        c_q < (hessMatrix3 hΩ_open p.1 z).toQuadraticForm' ξ) ∧
      (∀ z : closure Ω, a_d < (hessMatrix3 hΩ_open p.1 z).det ∧
        (hessMatrix3 hΩ_open p.1 z).det < b_d) := Iff.rfl

@[simp]
theorem mem_sbvpBoxClosed_iff {m : ℕ} {γ : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (R_v R_w a_w b_w c_q a_d b_d : ℝ)
    (p : DomainCkHolderSpace 3 γ ⟨Ω, hΩ_open⟩ ℝ × DomainCkHolderSpace 2 γ ⟨Ω, hΩ_open⟩ ℝ) :
    p ∈ sbvpBoxClosed (γ := γ) hΩ_open R_v R_w a_w b_w c_q a_d b_d ↔
      ‖p.1‖ ≤ R_v ∧ ‖p.2‖ ≤ R_w ∧
      (∀ z : closure Ω, a_w ≤ p.2 z ∧ p.2 z ≤ b_w) ∧
      (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
        c_q ≤ (hessMatrix3 hΩ_open p.1 z).toQuadraticForm' ξ) ∧
      (∀ z : closure Ω, a_d ≤ (hessMatrix3 hΩ_open p.1 z).det ∧
        (hessMatrix3 hΩ_open p.1 z).det ≤ b_d) := Iff.rfl

theorem isOpen_sbvpBoxOpen {m : ℕ} {γ : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_cpt : IsCompact (closure Ω)) (R_v R_w a_w b_w c_q a_d b_d : ℝ) :
    IsOpen (sbvpBoxOpen (γ := γ) hΩ_open R_v R_w a_w b_w c_q a_d b_d) := by
  let Z := DomainCkHolderSpace 3 γ ⟨Ω, hΩ_open⟩ ℝ × DomainCkHolderSpace 2 γ ⟨Ω, hΩ_open⟩ ℝ
  let S₁ : Set Z := (fun p : Z ↦ ‖p.1‖) ⁻¹' Iio R_v
  let S₂ : Set Z := (fun p : Z ↦ ‖p.2‖) ⁻¹' Iio R_w
  let S₃ : Set Z :=
    Prod.snd ⁻¹' {w : DomainCkHolderSpace 2 γ ⟨Ω, hΩ_open⟩ ℝ | ∀ z : closure Ω, a_w < w z}
  let S₄ : Set Z :=
    Prod.snd ⁻¹' {w : DomainCkHolderSpace 2 γ ⟨Ω, hΩ_open⟩ ℝ | ∀ z : closure Ω, w z < b_w}
  let S₅ : Set Z := Prod.fst ⁻¹' {v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ_open⟩ ℝ |
    ∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
      c_q < (hessMatrix3 hΩ_open v z).toQuadraticForm' ξ}
  let S₆ : Set Z := Prod.fst ⁻¹' {v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ_open⟩ ℝ |
    ∀ z : closure Ω, a_d < (hessMatrix3 hΩ_open v z).det}
  let S₇ : Set Z := Prod.fst ⁻¹' {v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ_open⟩ ℝ |
    ∀ z : closure Ω, (hessMatrix3 hΩ_open v z).det < b_d}
  have heq : sbvpBoxOpen (γ := γ) hΩ_open R_v R_w a_w b_w c_q a_d b_d =
      S₁ ∩ S₂ ∩ S₃ ∩ S₄ ∩ S₅ ∩ S₆ ∩ S₇ := by
    ext ⟨v, w⟩
    simp only [mem_sbvpBoxOpen_iff, S₁, S₂, S₃, S₄, S₅, S₆, S₇, mem_inter_iff, mem_preimage,
      mem_Iio, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦
        ⟨⟨⟨⟨⟨⟨h1, h2⟩, fun z ↦ (h3 z).1⟩, fun z ↦ (h3 z).2⟩, h4⟩,
          fun z ↦ (h5 z).1⟩, fun z ↦ (h5 z).2⟩,
      fun ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3a⟩, h3b⟩, h4⟩, h5a⟩, h5b⟩ ↦
        ⟨h1, h2, fun z ↦ ⟨h3a z, h3b z⟩, h4, fun z ↦ ⟨h5a z, h5b z⟩⟩⟩
  rw [heq]
  have h1 : IsOpen S₁ := isOpen_Iio.preimage (continuous_norm.comp continuous_fst)
  have h2 : IsOpen S₂ := isOpen_Iio.preimage (continuous_norm.comp continuous_snd)
  have h3 : IsOpen S₃ := (isOpen_domainCk_eval_gt hΩ_open hΩ_cpt a_w).preimage continuous_snd
  have h4 : IsOpen S₄ := (isOpen_domainCk_eval_lt hΩ_open hΩ_cpt b_w).preimage continuous_snd
  have h5 : IsOpen S₅ := (isOpen_hessMatrix3_quad_gt hΩ_open hΩ_cpt c_q).preimage continuous_fst
  have h6 : IsOpen S₆ := (isOpen_hessMatrix3_det_gt hΩ_open hΩ_cpt a_d).preimage continuous_fst
  have h7 : IsOpen S₇ := (isOpen_hessMatrix3_det_lt hΩ_open hΩ_cpt b_d).preimage continuous_fst
  exact (((((h1.inter h2).inter h3).inter h4).inter h5).inter h6).inter h7

theorem isClosed_sbvpBoxClosed {m : ℕ} {γ : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ_open : IsOpen Ω) (R_v R_w a_w b_w c_q a_d b_d : ℝ) :
    IsClosed (sbvpBoxClosed (γ := γ) hΩ_open R_v R_w a_w b_w c_q a_d b_d) := by
  let Z := DomainCkHolderSpace 3 γ ⟨Ω, hΩ_open⟩ ℝ × DomainCkHolderSpace 2 γ ⟨Ω, hΩ_open⟩ ℝ
  let S₁ : Set Z := (fun p : Z ↦ ‖p.1‖) ⁻¹' Iic R_v
  let S₂ : Set Z := (fun p : Z ↦ ‖p.2‖) ⁻¹' Iic R_w
  let S₃ : Set Z :=
    Prod.snd ⁻¹' {w : DomainCkHolderSpace 2 γ ⟨Ω, hΩ_open⟩ ℝ | ∀ z : closure Ω, a_w ≤ w z}
  let S₄ : Set Z :=
    Prod.snd ⁻¹' {w : DomainCkHolderSpace 2 γ ⟨Ω, hΩ_open⟩ ℝ | ∀ z : closure Ω, w z ≤ b_w}
  let S₅ : Set Z := Prod.fst ⁻¹' {v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ_open⟩ ℝ |
    ∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
      c_q ≤ (hessMatrix3 hΩ_open v z).toQuadraticForm' ξ}
  let S₆ : Set Z := Prod.fst ⁻¹' {v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ_open⟩ ℝ |
    ∀ z : closure Ω, a_d ≤ (hessMatrix3 hΩ_open v z).det}
  let S₇ : Set Z := Prod.fst ⁻¹' {v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ_open⟩ ℝ |
    ∀ z : closure Ω, (hessMatrix3 hΩ_open v z).det ≤ b_d}
  have heq : sbvpBoxClosed (γ := γ) hΩ_open R_v R_w a_w b_w c_q a_d b_d =
      S₁ ∩ S₂ ∩ S₃ ∩ S₄ ∩ S₅ ∩ S₆ ∩ S₇ := by
    ext ⟨v, w⟩
    simp only [mem_sbvpBoxClosed_iff, S₁, S₂, S₃, S₄, S₅, S₆, S₇, mem_inter_iff, mem_preimage,
      mem_Iic, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦
        ⟨⟨⟨⟨⟨⟨h1, h2⟩, fun z ↦ (h3 z).1⟩, fun z ↦ (h3 z).2⟩, h4⟩,
          fun z ↦ (h5 z).1⟩, fun z ↦ (h5 z).2⟩,
      fun ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3a⟩, h3b⟩, h4⟩, h5a⟩, h5b⟩ ↦
        ⟨h1, h2, fun z ↦ ⟨h3a z, h3b z⟩, h4, fun z ↦ ⟨h5a z, h5b z⟩⟩⟩
  rw [heq]
  have h1 : IsClosed S₁ := isClosed_Iic.preimage (continuous_norm.comp continuous_fst)
  have h2 : IsClosed S₂ := isClosed_Iic.preimage (continuous_norm.comp continuous_snd)
  have h3 : IsClosed S₃ := (isClosed_domainCk_eval_ge hΩ_open a_w).preimage continuous_snd
  have h4 : IsClosed S₄ := (isClosed_domainCk_eval_le hΩ_open b_w).preimage continuous_snd
  have h5 : IsClosed S₅ := (isClosed_hessMatrix3_quad_ge hΩ_open c_q).preimage continuous_fst
  have h6 : IsClosed S₆ := (isClosed_hessMatrix3_det_ge hΩ_open a_d).preimage continuous_fst
  have h7 : IsClosed S₇ := (isClosed_hessMatrix3_det_le hΩ_open b_d).preimage continuous_fst
  exact (((((h1.inter h2).inter h3).inter h4).inter h5).inter h6).inter h7

theorem sbvpBoxOpen_subset_sbvpBoxClosed {m : ℕ} {γ : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (R_v R_w a_w b_w c_q a_d b_d : ℝ) :
    sbvpBoxOpen (γ := γ) hΩ_open R_v R_w a_w b_w c_q a_d b_d ⊆
      sbvpBoxClosed (γ := γ) hΩ_open R_v R_w a_w b_w c_q a_d b_d :=
  fun _ ⟨h1, h2, h3, h4, h5⟩ ↦
    ⟨h1.le, h2.le, fun z ↦ ⟨(h3 z).1.le, (h3 z).2.le⟩,
      fun z ξ hξ ↦ (h4 z ξ hξ).le, fun z ↦ ⟨(h5 z).1.le, (h5 z).2.le⟩⟩

end BoxDefs

/-! ## Section 3: Base Solution and Fixed-Point Regularity Upgrade -/

section BaseAndUpgrade

/-- Construct the `t = 0` base solution `det D²u_star = 1`, `u_star = φ` on `frontier Ω`,
and apply `hApriori 0` to obtain `lam_ap ≤ 1 ≤ Lam_ap` and `C³` bound `M_ap`. -/
theorem base_solution_u_star {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1)
    {φ ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mφ lam_ap Lam_ap M_ap : ℝ} (hMφ : 0 ≤ Mφ)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ)
    (F_rhs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin (m + 1)) →
      (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) → ℝ)
    (hApriori : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω → ConvexOn ℝ Ω u →
      (∃ K : ℝ≥0, HolderOnWith K β (iteratedFDeriv ℝ 4 u) Ω) →
      (∃ c C : ℝ, 0 < c ∧ ∀ x ∈ Ω, c ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ C) →
      EqOn u φ (frontier Ω) →
      (∀ z ∈ frontier Ω, Tendsto (fun x ↦ (mongeAmpereDet u x)⁻¹)
        (nhdsWithin z Ω) (𝓝 ((1 - t) + t * ψ z))) →
      (∀ x ∈ Ω, nonDivergenceOp (mongeAmpereCofactor u) 0 0
        (fun y ↦ (mongeAmpereDet u y)⁻¹) x = t * F_rhs x (u x) (∇ u x) (fderiv ℝ (∇ u) x)) →
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam_ap) ∧
        (∀ r ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ r u x‖ ≤ M_ap)) :
    ∃ u_star : DomainCkHolderSpace 4 β ⟨Ω, hΩ.isOpen⟩ ℝ,
      ConvexOn ℝ Ω u_star.toAmbientFun ∧
      (∀ z (hz : z ∈ frontier Ω), u_star ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
      (∀ x ∈ Ω, mongeAmpereDet u_star.toAmbientFun x = 1) ∧
      lam_ap ≤ 1 ∧ 1 ≤ Lam_ap ∧
      (∀ r ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ r u_star.toAmbientFun x‖ ≤ M_ap) := by
  obtain ⟨one2, hone2⟩ := exists_const_domainCk (k := 2) hΩ.isOpen hΩ.convex hβ (1 : ℝ)
  obtain ⟨u_star, ⟨hconv, hbdry, hdet⟩, -⟩ :=
    existsUnique_mongeAmpere_dirichlet_c4alpha hΩ hβ hβ1 hMφ hφ_cont hφ_cd hφ_bdd one2 one_pos
      (fun x hx ↦ by rw [hone2])
  have hdet1 : ∀ x ∈ Ω, mongeAmpereDet u_star.toAmbientFun x = 1 := fun x hx ↦ by
    rw [hdet x hx, hone2]
  have hap := hApriori 0 ⟨le_rfl, zero_le_one⟩ u_star.toAmbientFun
    u_star.continuousOn_closure u_star.contDiffOn hconv
    ⟨‖u_star‖₊, u_star.holderOnWith_iteratedFDeriv⟩
    ⟨1, 1, one_pos, fun x hx ↦ by rw [hdet1 x hx]; exact ⟨le_rfl, le_rfl⟩⟩
    (fun z hz ↦ by
      rw [u_star.toAmbientFun_of_mem (frontier_subset_closure hz),
        DomainCkHolderSpace.toFun_eq_coe, hbdry z hz])
    (fun z _ ↦ by
      have hev : (fun x ↦ (mongeAmpereDet u_star.toAmbientFun x)⁻¹) =ᶠ[nhdsWithin z Ω]
          fun _ ↦ ((1 - 0) + 0 * ψ z : ℝ) :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ by
          dsimp only
          rw [hdet1 x hx]; norm_num
      exact tendsto_const_nhds.congr' hev.symm)
    (fun x hx ↦ by
      have hev : (fun y ↦ (mongeAmpereDet u_star.toAmbientFun y)⁻¹) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
          dsimp only
          rw [hdet1 y hy, inv_one]
      rw [nonDivergenceOp_apply, hev.fderiv.fderiv_eq, zero_mul]
      simp)
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  have h1 : lam_ap ≤ 1 ∧ 1 ≤ Lam_ap := by
    have hd := hap.1 x₀ hx₀
    rwa [hdet1 x₀ hx₀] at hd
  exact ⟨u_star, hconv, hbdry, hdet1, h1.1, h1.2, hap.2⟩

/-- Upgrade any fixed point `(v, w)` of the coupled `C^{3,γ} × C^{2,γ}` operator at time `t` to a
classical `C^{4,β}` convex solution `u_β`, invoking `hApriori t`. -/
theorem fixed_point_upgrade {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {γ β : ℝ≥0}
    (hβ : 0 < β) (hβ1 : β < 1)
    {φ ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mφ lam_ap Lam_ap M_ap : ℝ}
    (hMφ : 0 ≤ Mφ) (hlam_ap : 0 < lam_ap) (hlamLam_ap : lam_ap ≤ Lam_ap)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ)
    (F_rhs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin (m + 1)) →
      (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) → ℝ)
    (hApriori : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω → ConvexOn ℝ Ω u →
      (∃ K : ℝ≥0, HolderOnWith K β (iteratedFDeriv ℝ 4 u) Ω) →
      (∃ c C : ℝ, 0 < c ∧ ∀ x ∈ Ω, c ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ C) →
      EqOn u φ (frontier Ω) →
      (∀ z ∈ frontier Ω, Tendsto (fun x ↦ (mongeAmpereDet u x)⁻¹)
        (nhdsWithin z Ω) (𝓝 ((1 - t) + t * ψ z))) →
      (∀ x ∈ Ω, nonDivergenceOp (mongeAmpereCofactor u) 0 0
        (fun y ↦ (mongeAmpereDet u y)⁻¹) x = t * F_rhs x (u x) (∇ u x) (fderiv ℝ (∇ u) x)) →
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam_ap) ∧
        (∀ r ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ r u x‖ ≤ M_ap))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
    (w : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
    (u_γ : DomainCkHolderSpace 4 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
    (w_β : DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ)
    (hv_eq : ∀ z : closure Ω, v z = u_γ z)
    (hw_eq : ∀ z : closure Ω, w z = w_β z)
    (hw_bnd : ∀ z : closure Ω, 1 / (2 * Lam_ap) ≤ w z ∧ w z ≤ 2 / lam_ap)
    (hu_conv : ConvexOn ℝ Ω u_γ.toAmbientFun)
    (hu_bdry : ∀ z (hz : z ∈ frontier Ω), u_γ ⟨z, frontier_subset_closure hz⟩ = φ z)
    (hu_det : ∀ x (hx : x ∈ Ω), mongeAmpereDet u_γ.toAmbientFun x = (w ⟨x, subset_closure hx⟩)⁻¹)
    (hw_bdry : ∀ z (hz : z ∈ frontier Ω),
      w_β ⟨z, frontier_subset_closure hz⟩ = (1 - t) + t * ψ z)
    (hw_pde : ∀ x ∈ Ω, nonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 w_β.toAmbientFun x =
      t * F_rhs x (v.toAmbientFun x) (∇ v.toAmbientFun x) (fderiv ℝ (∇ v.toAmbientFun) x)) :
    ∃ u_β : DomainCkHolderSpace 4 β ⟨Ω, hΩ.isOpen⟩ ℝ,
      (∀ z : closure Ω, u_β z = u_γ z) ∧
      ConvexOn ℝ Ω u_β.toAmbientFun ∧
      (∀ z (hz : z ∈ frontier Ω), u_β ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
      (∀ x (hx : x ∈ Ω), mongeAmpereDet u_β.toAmbientFun x = (w_β ⟨x, subset_closure hx⟩)⁻¹) ∧
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u_β.toAmbientFun x ∧
        mongeAmpereDet u_β.toAmbientFun x ≤ Lam_ap) ∧
      (∀ r ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ r u_β.toAmbientFun x‖ ≤ M_ap) ∧
      (∀ z ∈ frontier Ω, Tendsto (fun x ↦ (mongeAmpereDet u_β.toAmbientFun x)⁻¹)
        (nhdsWithin z Ω) (𝓝 ((1 - t) + t * ψ z))) ∧
      (∀ x ∈ Ω, nonDivergenceOp (mongeAmpereCofactor u_β.toAmbientFun) 0 0
        (fun y ↦ (mongeAmpereDet u_β.toAmbientFun y)⁻¹) x =
          t * F_rhs x (u_β.toAmbientFun x) (∇ u_β.toAmbientFun x)
            (fderiv ℝ (∇ u_β.toAmbientFun) x)) := by
  have hLam_pos : 0 < Lam_ap := lt_of_lt_of_le hlam_ap hlamLam_ap
  let cw : ℝ := 1 / (2 * Lam_ap)
  have hcw : 0 < cw := by positivity
  let c_nn : ℝ≥0 := cw.toNNReal
  have hc_nn : 0 < c_nn := Real.toNNReal_pos.2 hcw
  have hwβ_low : ∀ z : closure Ω, cw ≤ w_β z ∧ w_β z ≤ 2 / lam_ap := fun z ↦ by
    have hz := hw_bnd z
    rwa [hw_eq z] at hz
  have hwβ_abs : ∀ x ∈ Ω, (c_nn : ℝ) ≤ |w_β.toAmbientFun x| := fun x hx ↦ by
    rw [Real.coe_toNNReal cw hcw.le, w_β.toAmbientFun_of_mem (subset_closure hx),
      DomainCkHolderSpace.toFun_eq_coe]
    have h1 := (hwβ_low ⟨x, subset_closure hx⟩).1
    rwa [abs_of_pos (lt_of_lt_of_le hcw h1)]
  have hinv_loc := LocalCkHolder.inv hΩ.isOpen hΩ.convex hΩ.isBounded hβ1.le hc_nn
    (LocalCkHolder.of_domainCkHolder w_β) hwβ_abs
  have hinv_bnd : ∀ x ∈ Ω, lam_ap / 2 ≤ (w_β.toAmbientFun x)⁻¹ ∧
      (w_β.toAmbientFun x)⁻¹ ≤ 2 * Lam_ap := fun x hx ↦ by
    rw [w_β.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe]
    have hlo := (hwβ_low ⟨x, subset_closure hx⟩).1
    have hhi := (hwβ_low ⟨x, subset_closure hx⟩).2
    have hpos : 0 < w_β ⟨x, subset_closure hx⟩ := lt_of_lt_of_le hcw hlo
    refine ⟨?_, ?_⟩
    · have h1 : (2 / lam_ap)⁻¹ ≤ (w_β ⟨x, subset_closure hx⟩)⁻¹ := inv_anti₀ hpos hhi
      simpa [inv_div] using h1
    · have h1 : (w_β ⟨x, subset_closure hx⟩)⁻¹ ≤ cw⁻¹ := inv_anti₀ hcw hlo
      have hcw_inv : cw⁻¹ = 2 * Lam_ap := by simp [cw]
      rwa [hcw_inv] at h1
  have hu_det_wβ : ∀ x ∈ Ω, mongeAmpereDet u_γ.toAmbientFun x = (w_β.toAmbientFun x)⁻¹ :=
    fun x hx ↦ by
      rw [hu_det x hx, hw_eq ⟨x, subset_closure hx⟩,
        w_β.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe]
  obtain ⟨_, _, hboot⟩ := exists_mongeAmpere_c4alpha_of_domainCkHolder
    hΩ (θ := γ) hβ hβ1 (c_g := lam_ap / 2) (C_g := 2 * Lam_ap)
    (B_g := (invBound ((Metric.diam Ω).toNNReal ^ ((1 : ℝ) - β)) c_nn 2 ‖w_β‖₊ ‖w_β‖₊).1)
    (K_g := (invBound ((Metric.diam Ω).toNNReal ^ ((1 : ℝ) - β)) c_nn 2 ‖w_β‖₊ ‖w_β‖₊).2)
    (half_pos hlam_ap) (by linarith) hMφ
  have hu_bdry' : EqOn u_γ.toAmbientFun φ (frontier Ω) := fun z hz ↦ by
    rw [u_γ.toAmbientFun_of_mem (frontier_subset_closure hz), DomainCkHolderSpace.toFun_eq_coe,
      hu_bdry z hz]
  obtain ⟨u_β, huβ_eq, _⟩ := hboot u_γ hu_conv hinv_loc hinv_bnd hu_det_wβ hφ_cont hφ_cd hφ_bdd
    hu_bdry'
  have huβ_eq_cl : ∀ z : closure Ω, u_β z = u_γ z := fun z ↦ huβ_eq z.1 z.2
  have huv_ev : ∀ x ∈ Ω, u_β.toAmbientFun =ᶠ[𝓝 x] v.toAmbientFun := fun x hx ↦
    Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
      rw [u_β.toAmbientFun_of_mem (subset_closure hy), v.toAmbientFun_of_mem (subset_closure hy),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
        huβ_eq_cl ⟨y, subset_closure hy⟩, hv_eq ⟨y, subset_closure hy⟩]
  have huγ_ev : ∀ x ∈ Ω, u_β.toAmbientFun =ᶠ[𝓝 x] u_γ.toAmbientFun := fun x hx ↦
    Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
      rw [u_β.toAmbientFun_of_mem (subset_closure hy), u_γ.toAmbientFun_of_mem (subset_closure hy),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
        huβ_eq_cl ⟨y, subset_closure hy⟩]
  have huβ_conv : ConvexOn ℝ Ω u_β.toAmbientFun :=
    hu_conv.congr fun x hx ↦ ((huγ_ev x hx).self_of_nhds).symm
  have huβ_bdry : ∀ z (hz : z ∈ frontier Ω), u_β ⟨z, frontier_subset_closure hz⟩ = φ z :=
    fun z hz ↦ by rw [huβ_eq_cl, hu_bdry z hz]
  have huβ_hess : ∀ x ∈ Ω, mongeAmpereHessian u_β.toAmbientFun x =
      mongeAmpereHessian u_γ.toAmbientFun x := fun x hx ↦ by
    ext i j
    rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, (huγ_ev x hx).fderiv.fderiv_eq]
  have huβ_det : ∀ x (hx : x ∈ Ω),
      mongeAmpereDet u_β.toAmbientFun x = (w_β ⟨x, subset_closure hx⟩)⁻¹ := fun x hx ↦ by
    rw [← det_mongeAmpereHessian, huβ_hess x hx, det_mongeAmpereHessian, hu_det x hx,
      hw_eq ⟨x, subset_closure hx⟩]
  have huβ_det_inv : ∀ x ∈ Ω, (mongeAmpereDet u_β.toAmbientFun x)⁻¹ = w_β.toAmbientFun x :=
    fun x hx ↦ by
      rw [huβ_det x hx, inv_inv, w_β.toAmbientFun_of_mem (subset_closure hx),
        DomainCkHolderSpace.toFun_eq_coe]
  have huβ_cof : ∀ x ∈ Ω,
      mongeAmpereCofactor u_β.toAmbientFun x = mongeAmpereCofactor v.toAmbientFun x :=
    fun x hx ↦ by
      rw [mongeAmpereCofactor_def, mongeAmpereCofactor_def]
      congr 1; ext i j
      rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, (huv_ev x hx).fderiv.fderiv_eq]
  have huβ_tend : ∀ z ∈ frontier Ω, Tendsto (fun x ↦ (mongeAmpereDet u_β.toAmbientFun x)⁻¹)
      (nhdsWithin z Ω) (𝓝 ((1 - t) + t * ψ z)) := fun z hz ↦ by
    have hcont_z : Tendsto w_β.toAmbientFun (nhdsWithin z Ω) (𝓝 (w_β.toAmbientFun z)) :=
      (w_β.continuousOn_closure z (frontier_subset_closure hz)).mono subset_closure
    have hval : w_β.toAmbientFun z = (1 - t) + t * ψ z := by
      rw [w_β.toAmbientFun_of_mem (frontier_subset_closure hz), DomainCkHolderSpace.toFun_eq_coe,
        hw_bdry z hz]
    rw [hval] at hcont_z
    exact hcont_z.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦
      (huβ_det_inv x hx).symm)
  have huβ_pde : ∀ x ∈ Ω, nonDivergenceOp (mongeAmpereCofactor u_β.toAmbientFun) 0 0
      (fun y ↦ (mongeAmpereDet u_β.toAmbientFun y)⁻¹) x =
        t * F_rhs x (u_β.toAmbientFun x) (∇ u_β.toAmbientFun x)
          (fderiv ℝ (∇ u_β.toAmbientFun) x) := fun x hx ↦ by
    have hev_inv : (fun y ↦ (mongeAmpereDet u_β.toAmbientFun y)⁻¹) =ᶠ[𝓝 x] w_β.toAmbientFun :=
      Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ huβ_det_inv y hy
    have hev_g := eventuallyEq_gradient (huv_ev x hx)
    have hnd : nonDivergenceOp (mongeAmpereCofactor u_β.toAmbientFun) 0 0
        (fun y ↦ (mongeAmpereDet u_β.toAmbientFun y)⁻¹) x =
        nonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 w_β.toAmbientFun x := by
      simp only [nonDivergenceOp_apply, Pi.zero_apply, map_zero, zero_mul, add_zero,
        huβ_cof x hx, hev_inv.fderiv.fderiv_eq]
    rw [hnd, hw_pde x hx, (huv_ev x hx).self_of_nhds, hev_g.self_of_nhds, hev_g.fderiv_eq]
  have hap := hApriori t ht u_β.toAmbientFun
    u_β.continuousOn_closure u_β.contDiffOn huβ_conv
    ⟨‖u_β‖₊, u_β.holderOnWith_iteratedFDeriv⟩
    ⟨lam_ap / 2, 2 * Lam_ap, half_pos hlam_ap, fun x hx ↦ by
      rw [huβ_det x hx]
      have h1 := hinv_bnd x hx
      rwa [w_β.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe] at h1⟩
    (fun z hz ↦ by
      rw [u_β.toAmbientFun_of_mem (frontier_subset_closure hz), DomainCkHolderSpace.toFun_eq_coe,
        huβ_bdry z hz])
    huβ_tend huβ_pde
  exact ⟨u_β, huβ_eq_cl, huβ_conv, huβ_bdry, huβ_det, hap.1, hap.2, huβ_tend, huβ_pde⟩

end BaseAndUpgrade

end TauCeti.PDE

end
