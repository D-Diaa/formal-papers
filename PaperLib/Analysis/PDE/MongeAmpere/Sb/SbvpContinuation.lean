/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Sequences
import PaperLib.Analysis.PDE.MongeAmpere.Sb.SbvpBox

/-!
# Two-Stage Leray–Schauder Continuation for Fourth-Order Monge–Ampère SBVPs

This module proves
`PaperLib.Analysis.PDE.MongeAmpere.Sb.mongeAmpere_sbvp_leraySchauder_continuation_c4beta`,
establishing classical `C^{4,β}` Leray–Schauder continuation for fourth-order Monge–Ampère
second boundary value problems under standard Lean axioms.

The proof works in the product Banach space
`Z = DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ × DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ`
with `γ = β / 2 < β < 1`, on an open bounded domain `U_open ⊆ Z` whose closure lies inside the
strictly elliptic/positive-determinant box `K_closed ⊆ Z`. Two compact homotopies
`H₁, H₂ : ℝ → Z → Z` are concatenated via `leraySchauder_continuation_two_stage`:
* `H₁(s, (v, w)) = (incl₄₃ (S_MA ((1 - s) • 1 + s • w)), 1)` deforms the constant base map
  `(u_*, 1)` (where `det D²u_* = 1`, `u_* = φ` on `frontier Ω`) to `H₂(0, ·)`.
* `H₂(t, (v, w)) = (incl₄₃ (S_MA w), incl_exp (S_w t v))` solves the Monge–Ampère equation
  `det D²u = w⁻¹` with `u = φ` on `frontier Ω` and the linearized cofactor Dirichlet problem
  `U_v^{ij} D_{ij} w_out = t · F_rhs(x, v, ∇v, D²v)` with `w_out = (1 - t) + t · ψ` on
  `frontier Ω`.

Every fixed point `(v, w) ∈ closure U_open` of `H₂ t` upgrades via `fixed_point_upgrade` to a
classical `C^{4,β}` convex solution `u_β`, enabling direct application of `hApriori t`. This rules
out fixed points on `frontier U_open` and delivers the desired `C^{4,β}` solution at `t = 1`.
-/

noncomputable section

open TauCeti.PDE
open PaperLib.PDE (DomainCkHolderSpace IsUniformlyConvexDomainOfClass det_mongeAmpereHessian
  mongeAmpereCofactor mongeAmpereCofactor_def mongeAmpereDet mongeAmpereHessian
  mongeAmpereHessian_apply mongeAmpereHessian_posSemidef_of_convexOn
  uniformlyEllipticOn_hessian_and_cofactor_of_bounds)
open Metric Set Topology Filter
open scoped ContDiff Gradient Matrix NNReal

namespace PaperLib.Analysis.PDE.MongeAmpere.Sb

/-! ## Helper Lemmas for Operators and A Priori Box Radii -/

section ContinuationHelpers

/-- Construct the Monge–Ampère Dirichlet solution operator `S_MA` and reciprocal map `g_MA` on the
bounded positive-`w` slice of the continuation box. -/
private lemma exists_S_MA_operator {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {γ : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mφ lam_ap Lam_ap R_w : ℝ}
    (hMφ : 0 ≤ Mφ) (hlam_ap : 0 < lam_ap) (hLam_ap : 0 < Lam_ap) (hRw_nn : 0 ≤ R_w)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) :
    ∃ (M_inv_box M_u4_box : ℝ)
      (S_MA : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ →
        DomainCkHolderSpace 4 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
      (g_MA : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ →
        DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ),
      0 ≤ M_inv_box ∧ 0 < M_u4_box ∧
      ∀ w : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ,
        ‖w‖ ≤ R_w → (∀ z : closure Ω, 1 / (2 * Lam_ap) ≤ w z ∧ w z ≤ 2 / lam_ap) →
        (∀ z : closure Ω, g_MA w z = (w z)⁻¹) ∧ ‖g_MA w‖ ≤ M_inv_box ∧
        (∀ z : closure Ω, lam_ap / 2 ≤ g_MA w z) ∧
        ConvexOn ℝ Ω (S_MA w).toAmbientFun ∧
        (∀ z (hz : z ∈ frontier Ω), S_MA w ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
        (∀ x (hx : x ∈ Ω),
          mongeAmpereDet (S_MA w).toAmbientFun x = g_MA w ⟨x, subset_closure hx⟩) ∧
        ‖S_MA w‖ ≤ M_u4_box := by
  obtain ⟨M_inv_box, hMinv_box_nn, hMinv_box⟩ :=
    exists_inv_domainCk_bound hΩ.isOpen hΩ.convex hΩ.isBounded hγ hγ1
      (c_w := 1 / (2 * Lam_ap)) (M_w := R_w) (by positivity) hRw_nn
  obtain ⟨M_u4_box, hMu4_box_pos, hMu4_box⟩ :=
    mongeAmpere_dirichlet_c4alpha_bound_uniform hΩ hγ hγ1 (half_pos hlam_ap) hMinv_box_nn hMφ
  have hMA_exists : ∀ w : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ,
      ‖w‖ ≤ R_w → (∀ z : closure Ω, 1 / (2 * Lam_ap) ≤ w z ∧ w z ≤ 2 / lam_ap) →
      ∃ g : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ,
        ∃ u : DomainCkHolderSpace 4 γ ⟨Ω, hΩ.isOpen⟩ ℝ,
          (∀ z : closure Ω, g z = (w z)⁻¹) ∧ ‖g‖ ≤ M_inv_box ∧
          (∀ z : closure Ω, lam_ap / 2 ≤ g z) ∧
          ConvexOn ℝ Ω u.toAmbientFun ∧
          (∀ z (hz : z ∈ frontier Ω), u ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
          (∀ x (hx : x ∈ Ω), mongeAmpereDet u.toAmbientFun x = g ⟨x, subset_closure hx⟩) ∧
          ‖u‖ ≤ M_u4_box := by
    intro w hw_norm hw_bnd
    obtain ⟨g, hg_eq, hg_norm⟩ := hMinv_box w hw_norm (fun z ↦ (hw_bnd z).1)
    have hg_low : ∀ z : closure Ω, lam_ap / 2 ≤ g z := fun z ↦ by
      rw [hg_eq z]
      have hpos : 0 < w z := lt_of_lt_of_le (by positivity) (hw_bnd z).1
      simpa [inv_div] using inv_anti₀ hpos (hw_bnd z).2
    obtain ⟨u, ⟨hu_conv, hu_bdry, hu_det⟩, _⟩ :=
      existsUnique_mongeAmpere_dirichlet_c4alpha hΩ hγ hγ1 hMφ hφ_cont hφ_cd hφ_bdd g
        (half_pos hlam_ap) (fun x hx ↦ hg_low ⟨x, subset_closure hx⟩)
    have hu_norm : ‖u‖ ≤ M_u4_box :=
      hMu4_box u g hu_conv hg_norm (fun x hx ↦ hg_low ⟨x, subset_closure hx⟩) hu_det
        hφ_cont hφ_cd hφ_bdd hu_bdry
    exact ⟨g, u, hg_eq, hg_norm, hg_low, hu_conv, hu_bdry, hu_det, hu_norm⟩
  have hex : ∀ w : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ,
      ∃ (g : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
        (u : DomainCkHolderSpace 4 γ ⟨Ω, hΩ.isOpen⟩ ℝ),
        ‖w‖ ≤ R_w → (∀ z : closure Ω, 1 / (2 * Lam_ap) ≤ w z ∧ w z ≤ 2 / lam_ap) →
        (∀ z : closure Ω, g z = (w z)⁻¹) ∧ ‖g‖ ≤ M_inv_box ∧
        (∀ z : closure Ω, lam_ap / 2 ≤ g z) ∧
        ConvexOn ℝ Ω u.toAmbientFun ∧
        (∀ z (hz : z ∈ frontier Ω), u ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
        (∀ x (hx : x ∈ Ω), mongeAmpereDet u.toAmbientFun x = g ⟨x, subset_closure hx⟩) ∧
        ‖u‖ ≤ M_u4_box := fun w ↦ by
    by_cases h : ‖w‖ ≤ R_w ∧ ∀ z : closure Ω, 1 / (2 * Lam_ap) ≤ w z ∧ w z ≤ 2 / lam_ap
    · obtain ⟨g, u, hgu⟩ := hMA_exists w h.1 h.2
      exact ⟨g, u, fun _ _ ↦ hgu⟩
    · exact ⟨0, 0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  exact ⟨M_inv_box, M_u4_box, fun w ↦ (hex w).choose_spec.choose, fun w ↦ (hex w).choose,
    hMinv_box_nn, hMu4_box_pos, fun w h1 h2 ↦ (hex w).choose_spec.choose_spec h1 h2⟩

/-- Construct the linearized cofactor Dirichlet solution operator `S_w` on the `v`-slice of the
continuation box together with uniform box ellipticity and `C^{2,β}` bounds. -/
private lemma exists_S_w_operator {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {γ β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1)
    (one2_β ψ_dom : DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ)
    {ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hone2_β : ∀ z : closure Ω, one2_β z = 1)
    (hψ_dom : ∀ z : closure Ω, ψ_dom z = ψ z.1)
    {lam_ap Lam_ap lam_H_ap R_v : ℝ}
    (hlam_ap : 0 < lam_ap) (hlamLam_ap : lam_ap ≤ Lam_ap)
    (hlam_H_ap : 0 < lam_H_ap) (hRv_nn : 0 ≤ R_v)
    (F_rhs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin (m + 1)) →
      (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) → ℝ)
    (hF_bdd : ∀ {δ₁ δ₂ R : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → 0 ≤ R →
      ∃ KF : ℝ, 0 ≤ KF ∧
        ∀ v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
          ContinuousOn v (closure Ω) → ContDiffOn ℝ 3 v Ω → ConvexOn ℝ Ω v →
          (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j v x‖ ≤ R) →
          (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet v x ∧ mongeAmpereDet v x ≤ δ₂) →
          (∀ x ∈ Ω, |F_rhs x (v x) (∇ v x) (fderiv ℝ (∇ v) x)| ≤ KF) ∧
            HolderOnWith KF.toNNReal β
              (fun x ↦ F_rhs x (v x) (∇ v x) (fderiv ℝ (∇ v) x)) Ω) :
    ∃ (lam_U_box Lam_U_box M_w_box : ℝ)
      (S_w : ℝ → DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ →
        DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ),
      0 < lam_U_box ∧ 0 ≤ M_w_box ∧
      (∀ v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ,
        ‖v‖ ≤ R_v →
        (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
          lam_H_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).toQuadraticForm' ξ) →
        (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).det ∧
          (hessMatrix3 hΩ.isOpen v z).det ≤ 2 * Lam_ap) →
        ConvexOn ℝ Ω v.toAmbientFun ∧
        (∀ x ∈ Ω, lam_ap / 2 ≤ mongeAmpereDet v.toAmbientFun x ∧
          mongeAmpereDet v.toAmbientFun x ≤ 2 * Lam_ap) ∧
        UniformlyEllipticOn Ω (mongeAmpereCofactor v.toAmbientFun) lam_U_box Lam_U_box) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ,
        ‖v‖ ≤ R_v →
        (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
          lam_H_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).toQuadraticForm' ξ) →
        (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).det ∧
          (hessMatrix3 hΩ.isOpen v z).det ≤ 2 * Lam_ap) →
        ‖S_w t v‖ ≤ M_w_box ∧
        (∀ z (hz : z ∈ frontier Ω),
          S_w t v ⟨z, frontier_subset_closure hz⟩ = (1 - t) + t * ψ z) ∧
        (∀ x ∈ Ω, nonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0
          (S_w t v).toAmbientFun x = t * F_rhs x (v.toAmbientFun x) (∇ v.toAmbientFun x)
            (fderiv ℝ (∇ v.toAmbientFun) x)) ∧
        (t = 0 → S_w t v = one2_β)) := by
  let incl_3γ_2β : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ :=
    DomainCkHolderSpace.inclusionOrderL (k := 2) hΩ.isBounded hΩ.convex hβ1.le
  let M_box : ℝ := max R_v (max (lam_ap / 2) 1)
  have hM_box_ge1 : 1 ≤ M_box := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM_box_pos : 0 < M_box := lt_of_lt_of_le zero_lt_one hM_box_ge1
  have hlam_box_pow : lam_ap / 2 ≤ M_box ^ (m + 1) :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans
      (le_self_pow₀ hM_box_ge1 (Nat.succ_ne_zero m))
  let lam_U_box : ℝ := (lam_ap / 2) / M_box
  let Lam_U_box : ℝ := M_box ^ m
  have hlam_U_box : 0 < lam_U_box := div_pos (half_pos hlam_ap) hM_box_pos
  let M_v2_box : ℝ := ‖incl_3γ_2β‖ * R_v
  have hMv2_box_nn : 0 ≤ M_v2_box := by positivity
  obtain ⟨KF_box, hKF_box_nn, hKF_box⟩ :=
    hF_bdd (δ₁ := lam_ap / 2) (δ₂ := 2 * Lam_ap) (R := R_v)
      (half_pos hlam_ap) (by linarith) hRv_nn
  obtain ⟨C_sch_box, hC_sch_box_pos, hC_sch_box⟩ :=
    exists_global_schauder_bound hΩ hβ hβ1 (Lam := Lam_U_box) hlam_U_box
      (cofactorCoeffM m M_v2_box.toNNReal)
  let M_w_box : ℝ := C_sch_box * (2 * KF_box + (‖one2_β‖ + ‖ψ_dom‖))
  have hMw_box_nn : 0 ≤ M_w_box := by positivity
  have hv_box_props : ∀ v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ,
      ‖v‖ ≤ R_v →
      (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
        lam_H_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).toQuadraticForm' ξ) →
      (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).det ∧
        (hessMatrix3 hΩ.isOpen v z).det ≤ 2 * Lam_ap) →
      ConvexOn ℝ Ω v.toAmbientFun ∧
      (∀ x ∈ Ω, lam_ap / 2 ≤ mongeAmpereDet v.toAmbientFun x ∧
        mongeAmpereDet v.toAmbientFun x ≤ 2 * Lam_ap) ∧
      UniformlyEllipticOn Ω (mongeAmpereCofactor (incl_3γ_2β v).toAmbientFun)
        lam_U_box Lam_U_box ∧
      UniformlyEllipticOn Ω (mongeAmpereCofactor v.toAmbientFun) lam_U_box Lam_U_box := by
    intro v hv_norm hv_quad hv_det
    have hconv : ConvexOn ℝ Ω v.toAmbientFun :=
      convexOn_of_hessMatrix3_quad_nonneg hΩ.isOpen hΩ.convex v fun z ξ hξ ↦
        (half_pos hlam_H_ap).le.trans (hv_quad z ξ hξ)
    have hdet : ∀ x ∈ Ω, lam_ap / 2 ≤ mongeAmpereDet v.toAmbientFun x ∧
        mongeAmpereDet v.toAmbientFun x ≤ 2 * Lam_ap := fun x hx ↦ by
      have h := hv_det ⟨x, subset_closure hx⟩
      rwa [hessMatrix3_eq_mongeAmpereHessian hΩ.isOpen v hx, det_mongeAmpereHessian] at h
    have hell_v : UniformlyEllipticOn Ω (mongeAmpereCofactor v.toAmbientFun)
        lam_U_box Lam_U_box := by
      have h := (uniformlyEllipticOn_hessian_and_cofactor_of_bounds hΩ.dim_pos
        (half_pos hlam_ap) hM_box_pos hlam_box_pow
        (fun x hx ↦ mongeAmpereHessian_posSemidef_of_convexOn hΩ.isOpen hconv
          (v.contDiffOn.of_le (by norm_num)) hx)
        (fun x hx ↦ (hdet x hx).1)
        (fun x hx ↦ ((v.norm_iteratedFDeriv_apply_le (i := 2) (by omega) hx).trans
          hv_norm).trans (le_max_left _ _))).2
      simpa only [Nat.add_sub_cancel] using h
    have hv2_ev : ∀ x ∈ Ω, (incl_3γ_2β v).toAmbientFun =ᶠ[𝓝 x] v.toAmbientFun := fun x hx ↦
      Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
        rw [(incl_3γ_2β v).toAmbientFun_of_mem (subset_closure hy),
          v.toAmbientFun_of_mem (subset_closure hy),
          DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe]
        exact DomainCkHolderSpace.inclusionOrderL_apply hΩ.isBounded hΩ.convex hβ1.le v
          ⟨y, subset_closure hy⟩
    have hell_v2 : UniformlyEllipticOn Ω (mongeAmpereCofactor (incl_3γ_2β v).toAmbientFun)
        lam_U_box Lam_U_box := by
      rw [uniformlyEllipticOn_iff] at hell_v ⊢
      refine ⟨hell_v.1, hell_v.2.1, fun x hx ↦ ?_⟩
      have hcof : mongeAmpereCofactor (incl_3γ_2β v).toAmbientFun x =
          mongeAmpereCofactor v.toAmbientFun x := by
        rw [mongeAmpereCofactor_def, mongeAmpereCofactor_def]
        congr 1; ext i j
        rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, (hv2_ev x hx).fderiv.fderiv_eq]
      rw [hcof]
      exact hell_v.2.2 hx
    exact ⟨hconv, hdet, hell_v2, hell_v⟩
  have hSw_exists : ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ∀ v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ,
        ‖v‖ ≤ R_v →
        (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
          lam_H_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).toQuadraticForm' ξ) →
        (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).det ∧
          (hessMatrix3 hΩ.isOpen v z).det ≤ 2 * Lam_ap) →
        ∃ w_β : DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ,
          ‖w_β‖ ≤ M_w_box ∧
          (∀ z (hz : z ∈ frontier Ω),
            w_β ⟨z, frontier_subset_closure hz⟩ = (1 - t) + t * ψ z) ∧
          (∀ x ∈ Ω, nonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 w_β.toAmbientFun x =
            t * F_rhs x (v.toAmbientFun x) (∇ v.toAmbientFun x)
              (fderiv ℝ (∇ v.toAmbientFun) x)) ∧
          (t = 0 → w_β = one2_β) := by
    intro t ht v hv_norm hv_quad hv_det
    obtain ⟨hconv, hdet, hell_v2, _⟩ := hv_box_props v hv_norm hv_quad hv_det
    have hf_props := hKF_box v.toAmbientFun v.continuousOn_closure v.contDiffOn hconv
      (fun r hr x hx ↦ (v.norm_iteratedFDeriv_apply_le hr hx).trans hv_norm) hdet
    obtain ⟨f_dom, hf_eq, hf_norm⟩ :=
      exists_domainCk_c0_of_holder hΩ.isOpen hΩ.convex hβ hKF_box_nn hf_props.1 hf_props.2
    let v₂ := incl_3γ_2β v
    let E := cofactorCoeffs hΩ.isOpen v₂ hlam_U_box hell_v2
    let g_bdry : DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ := (1 - t) • one2_β + t • ψ_dom
    obtain ⟨w_β, ⟨hw_eq, hw_bdry⟩, hw_uniq⟩ :=
      existsUnique_nonDivOpCLM_dirichlet hΩ hβ hβ1 E (-(t • f_dom)) g_bdry
    have hv2_nn : ‖v₂‖₊ ≤ M_v2_box.toNNReal := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M_v2_box hMv2_box_nn]
      exact (incl_3γ_2β.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _))
    have hEM : E.M ≤ cofactorCoeffM m M_v2_box.toNNReal := by
      dsimp only [E]
      rw [cofactorCoeffs_M]
      exact cofactorCoeffM_mono m hv2_nn
    have hw_norm_bd : ‖w_β‖ ≤ M_w_box := by
      have hsch := hC_sch_box E (by dsimp only [E]; rw [cofactorCoeffs_lam])
        (by dsimp only [E]; rw [cofactorCoeffs_Lam]) hEM w_β g_bdry hw_bdry
      rw [hw_eq] at hsch
      have htf : ‖-(t • f_dom)‖ ≤ 2 * KF_box := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans
          (by simpa only [one_mul] using hf_norm)
      have hgb : ‖g_bdry‖ ≤ ‖one2_β‖ + ‖ψ_dom‖ := by
        calc ‖(1 - t) • one2_β + t • ψ_dom‖
            ≤ ‖(1 - t) • one2_β‖ + ‖t • ψ_dom‖ := norm_add_le _ _
          _ = (1 - t) * ‖one2_β‖ + t * ‖ψ_dom‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_nonneg ht.1]
          _ ≤ 1 * ‖one2_β‖ + 1 * ‖ψ_dom‖ := add_le_add
              (mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))
          _ = ‖one2_β‖ + ‖ψ_dom‖ := by ring
      exact hsch.trans (mul_le_mul_of_nonneg_left (add_le_add htf hgb) hC_sch_box_pos.le)
    have hv2_ev : ∀ x ∈ Ω, v₂.toAmbientFun =ᶠ[𝓝 x] v.toAmbientFun := fun x hx ↦
      Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
        rw [v₂.toAmbientFun_of_mem (subset_closure hy), v.toAmbientFun_of_mem (subset_closure hy),
          DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe]
        exact DomainCkHolderSpace.inclusionOrderL_apply hΩ.isBounded hΩ.convex hβ1.le v
          ⟨y, subset_closure hy⟩
    have hw_bdry_val : ∀ z (hz : z ∈ frontier Ω),
        w_β ⟨z, frontier_subset_closure hz⟩ = (1 - t) + t * ψ z := fun z hz ↦ by
      rw [hw_bdry z hz]
      simp only [g_bdry, DomainCkHolderSpace.coe_add, Pi.add_apply, DomainCkHolderSpace.coe_smul,
        Pi.smul_apply, smul_eq_mul, hone2_β, hψ_dom, mul_one]
    have hw_pde_val : ∀ x ∈ Ω,
        nonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 w_β.toAmbientFun x =
          t * F_rhs x (v.toAmbientFun x) (∇ v.toAmbientFun x)
            (fderiv ℝ (∇ v.toAmbientFun) x) := fun x hx ↦ by
      have h1 := congrArg (fun q : DomainCkHolderSpace 0 β ⟨Ω, hΩ.isOpen⟩ ℝ ↦
        q ⟨x, subset_closure hx⟩) hw_eq
      rw [nonDivOpCLM_cofactor_eq_neg_nonDivergenceOp hΩ.isOpen hΩ.isBounded hΩ.convex
        hβ hβ1.le v₂ hlam_U_box hell_v2 w_β hx] at h1
      have hneg : (-(t • f_dom)) ⟨x, subset_closure hx⟩ = -(t * f_dom ⟨x, subset_closure hx⟩) := by
        rw [← neg_one_smul ℝ (t • f_dom), DomainCkHolderSpace.coe_smul, Pi.smul_apply,
          DomainCkHolderSpace.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring
      rw [hneg, hf_eq x hx] at h1
      have hcof : mongeAmpereCofactor v₂.toAmbientFun x = mongeAmpereCofactor v.toAmbientFun x := by
        rw [mongeAmpereCofactor_def, mongeAmpereCofactor_def]
        congr 1; ext i j
        rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, (hv2_ev x hx).fderiv.fderiv_eq]
      have hnd : nonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 w_β.toAmbientFun x =
          nonDivergenceOp (mongeAmpereCofactor v₂.toAmbientFun) 0 0 w_β.toAmbientFun x := by
        simp only [nonDivergenceOp_apply, hcof]
      rw [hnd]
      linarith
    have hzero : t = 0 → w_β = one2_β := fun ht0 ↦ by
      refine (hw_uniq one2_β ⟨?_, ?_⟩).symm
      · rw [ht0, zero_smul, neg_zero]
        exact nonDivOpCLM_const_eq_zero hΩ.isOpen hΩ.isBounded hΩ.convex hβ hβ1.le E
          (cofactorCoeffs_b hΩ.isOpen v₂ hlam_U_box hell_v2)
          (cofactorCoeffs_c hΩ.isOpen v₂ hlam_U_box hell_v2) one2_β 1 hone2_β
      · intro z hz
        simp only [g_bdry, ht0, sub_zero, one_smul, zero_smul, add_zero]
    exact ⟨w_β, hw_norm_bd, hw_bdry_val, hw_pde_val, hzero⟩
  have hex : ∀ (t : ℝ) (v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ),
      ∃ w_β : DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ,
        t ∈ Icc (0 : ℝ) 1 → ‖v‖ ≤ R_v →
        (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
          lam_H_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).toQuadraticForm' ξ) →
        (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).det ∧
          (hessMatrix3 hΩ.isOpen v z).det ≤ 2 * Lam_ap) →
        ‖w_β‖ ≤ M_w_box ∧
        (∀ z (hz : z ∈ frontier Ω),
          w_β ⟨z, frontier_subset_closure hz⟩ = (1 - t) + t * ψ z) ∧
        (∀ x ∈ Ω, nonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0
          w_β.toAmbientFun x = t * F_rhs x (v.toAmbientFun x) (∇ v.toAmbientFun x)
            (fderiv ℝ (∇ v.toAmbientFun) x)) ∧
        (t = 0 → w_β = one2_β) := fun t v ↦ by
    by_cases h : t ∈ Icc (0 : ℝ) 1 ∧ ‖v‖ ≤ R_v ∧
        (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
          lam_H_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).toQuadraticForm' ξ) ∧
        (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).det ∧
          (hessMatrix3 hΩ.isOpen v z).det ≤ 2 * Lam_ap)
    · obtain ⟨w_β, hw⟩ := hSw_exists t h.1 v h.2.1 h.2.2.1 h.2.2.2
      exact ⟨w_β, fun _ _ _ _ ↦ hw⟩
    · exact ⟨0, fun ht h1 h2 h3 ↦ absurd ⟨ht, h1, h2, h3⟩ h⟩
  exact ⟨lam_U_box, Lam_U_box, M_w_box, fun t v ↦ (hex t v).choose,
    hlam_U_box, hMw_box_nn,
    fun v h1 h2 h3 ↦ ⟨(hv_box_props v h1 h2 h3).1, (hv_box_props v h1 h2 h3).2.1,
      (hv_box_props v h1 h2 h3).2.2.2⟩,
    fun t ht v h1 h2 h3 ↦ (hex t v).choose_spec ht h1 h2 h3⟩

/-- Choose uniform open-box parameters `(lam_H_ap, R_v, R_w)` from the `[lam_ap, Lam_ap]` and
`M_ap` a priori bounds so that both the `t = 0` base point `(v_star, 1)` AND every upgraded fixed
point of `H₂ t` lie strictly inside `sbvpBoxOpen`. -/
private lemma exists_apriori_radii {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {γ β : ℝ≥0} (hγβ : γ < β) (hγ1 : γ < 1) (hβ : 0 < β) (hβ1 : β < 1)
    {φ ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mφ lam_ap Lam_ap M_ap : ℝ}
    (hMφ : 0 ≤ Mφ) (hlam_ap : 0 < lam_ap) (hlamLam_ap : lam_ap ≤ Lam_ap) (hM_ap : 0 < M_ap)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ)
    (one2_β ψ_dom : DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ)
    (one2_γ : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
    (hone2_β : ∀ z : closure Ω, one2_β z = 1)
    (hone2_γ : ∀ z : closure Ω, one2_γ z = 1)
    (hψ_dom : ∀ z : closure Ω, ψ_dom z = ψ z.1)
    (u_star : DomainCkHolderSpace 4 β ⟨Ω, hΩ.isOpen⟩ ℝ)
    (hu_star_conv : ConvexOn ℝ Ω u_star.toAmbientFun)
    (hu_star_det : ∀ x ∈ Ω, mongeAmpereDet u_star.toAmbientFun x = 1)
    (hlam_le_1 : lam_ap ≤ 1) (h1_le_Lam : 1 ≤ Lam_ap)
    (hu_star_c3 : ∀ r ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ r u_star.toAmbientFun x‖ ≤ M_ap)
    (F_rhs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin (m + 1)) →
      (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) → ℝ)
    (hF_bdd : ∀ {δ₁ δ₂ R : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → 0 ≤ R →
      ∃ KF : ℝ, 0 ≤ KF ∧
        ∀ v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
          ContinuousOn v (closure Ω) → ContDiffOn ℝ 3 v Ω → ConvexOn ℝ Ω v →
          (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j v x‖ ≤ R) →
          (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet v x ∧ mongeAmpereDet v x ≤ δ₂) →
          (∀ x ∈ Ω, |F_rhs x (v x) (∇ v x) (fderiv ℝ (∇ v) x)| ≤ KF) ∧
            HolderOnWith KF.toNNReal β
              (fun x ↦ F_rhs x (v x) (∇ v x) (fderiv ℝ (∇ v) x)) Ω) :
    ∃ lam_H_ap R_v R_w : ℝ,
      0 < lam_H_ap ∧ 0 ≤ R_v ∧ 0 ≤ R_w ∧ ‖one2_γ‖ ≤ R_w ∧
      (DomainCkHolderSpace.inclusionOrderL (k := 3) hΩ.isBounded hΩ.convex hγ1.le u_star,
        one2_γ) ∈
        sbvpBoxOpen (γ := γ) hΩ.isOpen R_v R_w (1 / (2 * Lam_ap)) (2 / lam_ap)
          (lam_H_ap / 2) (lam_ap / 2) (2 * Lam_ap) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ∀ (p : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ ×
            DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
          (u_β : DomainCkHolderSpace 4 β ⟨Ω, hΩ.isOpen⟩ ℝ)
          (w_β : DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ),
          p.2 = DomainCkHolderSpace.inclusionExponentL hΩ.isBounded hγβ.le w_β →
          (∀ z : closure Ω, p.1 z = u_β z) →
          (∀ z : closure Ω, 1 / (2 * Lam_ap) ≤ p.2 z) →
          ConvexOn ℝ Ω u_β.toAmbientFun →
          (∀ z (hz : z ∈ frontier Ω), u_β ⟨z, frontier_subset_closure hz⟩ = φ z) →
          (∀ x (hx : x ∈ Ω),
            mongeAmpereDet u_β.toAmbientFun x = (w_β ⟨x, subset_closure hx⟩)⁻¹) →
          (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u_β.toAmbientFun x ∧
            mongeAmpereDet u_β.toAmbientFun x ≤ Lam_ap) →
          (∀ r ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ r u_β.toAmbientFun x‖ ≤ M_ap) →
          (∀ z (hz : z ∈ frontier Ω),
            w_β ⟨z, frontier_subset_closure hz⟩ = (1 - t) + t * ψ z) →
          (∀ x ∈ Ω, nonDivergenceOp (mongeAmpereCofactor p.1.toAmbientFun) 0 0
            w_β.toAmbientFun x =
              t * F_rhs x (p.1.toAmbientFun x) (∇ p.1.toAmbientFun x)
                (fderiv ℝ (∇ p.1.toAmbientFun) x)) →
          p ∈ sbvpBoxOpen (γ := γ) hΩ.isOpen R_v R_w (1 / (2 * Lam_ap)) (2 / lam_ap)
            (lam_H_ap / 2) (lam_ap / 2) (2 * Lam_ap) := by
  have hLam_ap : 0 < Lam_ap := lt_of_lt_of_le hlam_ap hlamLam_ap
  let incl_4β_3γ : DomainCkHolderSpace 4 β ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ :=
    DomainCkHolderSpace.inclusionOrderL (k := 3) hΩ.isBounded hΩ.convex hγ1.le
  let incl_3γ_2β : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ :=
    DomainCkHolderSpace.inclusionOrderL (k := 2) hΩ.isBounded hΩ.convex hβ1.le
  let incl_2β_2γ : DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ :=
    DomainCkHolderSpace.inclusionExponentL hΩ.isBounded hγβ.le
  let M_spec : ℝ := max M_ap (max lam_ap 1)
  have hM_spec_ge1 : 1 ≤ M_spec := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM_spec_pos : 0 < M_spec := lt_of_lt_of_le zero_lt_one hM_spec_ge1
  have hlam_le_spec : lam_ap ≤ M_spec ^ (m + 1) :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans
      (le_self_pow₀ hM_spec_ge1 (Nat.succ_ne_zero m))
  let lam_H_ap : ℝ := lam_ap / M_spec ^ m
  let lam_U_ap : ℝ := lam_ap / M_spec
  let Lam_U_ap : ℝ := M_spec ^ m
  have hlam_H_ap : 0 < lam_H_ap := div_pos hlam_ap (pow_pos hM_spec_pos m)
  have hlam_U_ap : 0 < lam_U_ap := div_pos hlam_ap hM_spec_pos
  let M_u2_ap : ℝ := (3 : ℝ) * M_ap + M_ap * ((Metric.diam Ω).toNNReal ^ ((1 : ℝ) - β) : ℝ)
  have hMu2_ap_nn : 0 ≤ M_u2_ap := by positivity
  obtain ⟨KF_ap, hKF_ap_nn, hKF_ap⟩ := hF_bdd hlam_ap hlamLam_ap hM_ap.le
  obtain ⟨C_sch_ap, hC_sch_ap_pos, hC_sch_ap⟩ :=
    exists_global_schauder_bound hΩ hβ hβ1 (Lam := Lam_U_ap) hlam_U_ap
      (cofactorCoeffM m M_u2_ap.toNNReal)
  let M_w_ap : ℝ := C_sch_ap * (2 * KF_ap + (‖one2_β‖ + ‖ψ_dom‖))
  have hMw_ap_nn : 0 ≤ M_w_ap := by positivity
  obtain ⟨M_inv_ap, hMinv_ap_nn, hMinv_ap⟩ :=
    exists_inv_domainCk_bound hΩ.isOpen hΩ.convex hΩ.isBounded hβ hβ1
      (c_w := 1 / Lam_ap) (M_w := M_w_ap) (by positivity) hMw_ap_nn
  obtain ⟨M_u4_ap, hMu4_ap_pos, hMu4_ap⟩ :=
    mongeAmpere_dirichlet_c4alpha_bound_uniform hΩ hβ hβ1 hlam_ap hMinv_ap_nn hMφ
  let v_star : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ := incl_4β_3γ u_star
  let R_v : ℝ := max (‖incl_4β_3γ‖ * M_u4_ap) ‖v_star‖ + 1
  let R_w : ℝ := max (‖incl_2β_2γ‖ * M_w_ap) ‖one2_γ‖ + 1
  have hRv_nn : 0 ≤ R_v := by positivity
  have hRw_nn : 0 ≤ R_w := by positivity
  have hone2_γ_norm_le : ‖one2_γ‖ ≤ R_w :=
    (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hv_star_ev : ∀ x ∈ Ω, v_star.toAmbientFun =ᶠ[𝓝 x] u_star.toAmbientFun := fun x hx ↦
    Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
      rw [v_star.toAmbientFun_of_mem (subset_closure hy),
        u_star.toAmbientFun_of_mem (subset_closure hy),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe]
      exact DomainCkHolderSpace.inclusionOrderL_apply hΩ.isBounded hΩ.convex hγ1.le u_star
        ⟨y, subset_closure hy⟩
  have hp_star_mem : (v_star, one2_γ) ∈ sbvpBoxOpen (γ := γ) hΩ.isOpen R_v R_w
      (1 / (2 * Lam_ap)) (2 / lam_ap) (lam_H_ap / 2) (lam_ap / 2) (2 * Lam_ap) := by
    rw [mem_sbvpBoxOpen_iff]
    refine ⟨?_, ?_, fun z ↦ ?_, fun z ξ hξ ↦ ?_, fun z ↦ ?_⟩
    · exact lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    · exact lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    · rw [hone2_γ z]
      refine ⟨?_, ?_⟩
      · rw [div_lt_one (by positivity)]; linarith
      · rw [lt_div_iff₀ hlam_ap]; linarith
    · have hv_star_conv : ConvexOn ℝ Ω v_star.toAmbientFun :=
        hu_star_conv.congr fun x hx ↦ ((hv_star_ev x hx).self_of_nhds).symm
      have hv_star_hess : ∀ x ∈ Ω,
          mongeAmpereHessian v_star.toAmbientFun x = mongeAmpereHessian u_star.toAmbientFun x :=
        fun x hx ↦ by
          ext i j
          rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply,
            (hv_star_ev x hx).fderiv.fderiv_eq]
      have hell := (uniformlyEllipticOn_hessian_and_cofactor_of_bounds hΩ.dim_pos
        hlam_ap hM_spec_pos hlam_le_spec
        (fun x hx ↦ mongeAmpereHessian_posSemidef_of_convexOn hΩ.isOpen hv_star_conv
          (v_star.contDiffOn.of_le (by norm_num)) hx)
        (fun x hx ↦ by
          rw [← det_mongeAmpereHessian, hv_star_hess x hx, det_mongeAmpereHessian,
            hu_star_det x hx]
          exact hlam_le_1)
        (fun x hx ↦ by
          rw [((hv_star_ev x hx).iteratedFDeriv ℝ 2).eq_of_nhds]
          exact (hu_star_c3 2 (by omega) x hx).trans (le_max_left _ _))).1
      have hq := hessMatrix3_quad_lower_of_interior hΩ.isOpen v_star
        (by simpa only [Nat.add_sub_cancel] using hell) z ξ hξ
      linarith
    · have hv_star_det : ∀ x ∈ Ω, mongeAmpereDet v_star.toAmbientFun x = 1 := fun x hx ↦ by
        rw [← det_mongeAmpereHessian]
        have hH : mongeAmpereHessian v_star.toAmbientFun x =
            mongeAmpereHessian u_star.toAmbientFun x := by
          ext i j
          rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply,
            (hv_star_ev x hx).fderiv.fderiv_eq]
        rw [hH, det_mongeAmpereHessian, hu_star_det x hx]
      have hd := hessMatrix3_det_bounds_of_interior hΩ.isOpen v_star
        (fun x hx ↦ by rw [hv_star_det x hx]; exact ⟨le_rfl, le_rfl⟩) z
      exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
  refine ⟨lam_H_ap, R_v, R_w, hlam_H_ap, hRv_nn, hRw_nn, hone2_γ_norm_le, hp_star_mem, ?_⟩
  intro t ht p u_β w_β hw_eq_fix hu_eq hp2_low hu_conv hu_bdry hu_det hap_det hap_c3 hw_bdry_v
    hw_pde_v
  have hpu_ev : ∀ x ∈ Ω, p.1.toAmbientFun =ᶠ[𝓝 x] u_β.toAmbientFun := fun x hx ↦
    Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
      rw [p.1.toAmbientFun_of_mem (subset_closure hy),
        u_β.toAmbientFun_of_mem (subset_closure hy),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe, hu_eq]
  have hwβ_det_bnd : ∀ z : closure Ω, 1 / Lam_ap ≤ w_β z ∧ w_β z ≤ 1 / lam_ap :=
    eval_bounds_of_interior hΩ.isOpen w_β fun x hx ↦ by
      have hd := hap_det x hx
      rw [hu_det x hx] at hd
      have hw_pos : 0 < w_β ⟨x, subset_closure hx⟩ := by
        have h := hp2_low ⟨x, subset_closure hx⟩
        rw [hw_eq_fix, DomainCkHolderSpace.inclusionExponentL_apply hΩ.isBounded hγβ.le w_β
          ⟨x, subset_closure hx⟩] at h
        exact lt_of_lt_of_le (by positivity) h
      refine ⟨?_, ?_⟩
      · have := inv_anti₀ (inv_pos.2 hw_pos) hd.2
        rwa [inv_inv, ← one_div] at this
      · have := inv_anti₀ hlam_ap hd.1
        rwa [inv_inv, ← one_div] at this
  let u₂ := incl_3γ_2β p.1
  have hu2_ev : ∀ x ∈ Ω, u₂.toAmbientFun =ᶠ[𝓝 x] u_β.toAmbientFun := fun x hx ↦
    Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
      rw [u₂.toAmbientFun_of_mem (subset_closure hy),
        u_β.toAmbientFun_of_mem (subset_closure hy),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe]
      dsimp only [u₂, incl_3γ_2β]
      rw [DomainCkHolderSpace.inclusionOrderL_apply hΩ.isBounded hΩ.convex hβ1.le p.1
          ⟨y, subset_closure hy⟩,
        hu_eq ⟨y, subset_closure hy⟩]
  have hu2_cd3 : ContDiffOn ℝ 3 u₂.toAmbientFun Ω :=
    (u_β.contDiffOn.of_le (by norm_num)).congr fun x hx ↦ (hu2_ev x hx).self_of_nhds
  have hu2_c3 : ∀ r ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ r u₂.toAmbientFun x‖ ≤ M_ap :=
    fun r hr x hx ↦ by
      rw [((hu2_ev x hx).iteratedFDeriv ℝ r).eq_of_nhds]
      exact hap_c3 r hr x hx
  have hu2_norm : ‖u₂‖ ≤ M_u2_ap :=
    domainCk2_norm_le_of_c3_bound hΩ.isOpen hΩ.convex hΩ.isBounded hβ hβ1.le u₂ hM_ap.le
      hu2_cd3 hu2_c3
  have hu2_conv : ConvexOn ℝ Ω u₂.toAmbientFun :=
    hu_conv.congr fun x hx ↦ ((hu2_ev x hx).self_of_nhds).symm
  have hu2_hess_eq : ∀ x ∈ Ω,
      mongeAmpereHessian u₂.toAmbientFun x = mongeAmpereHessian u_β.toAmbientFun x :=
    fun x hx ↦ by
      ext i j
      rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, (hu2_ev x hx).fderiv.fderiv_eq]
  have hell_ap := uniformlyEllipticOn_hessian_and_cofactor_of_bounds hΩ.dim_pos
    hlam_ap hM_spec_pos hlam_le_spec
    (fun x hx ↦ mongeAmpereHessian_posSemidef_of_convexOn hΩ.isOpen hu2_conv
      (u₂.contDiffOn.of_le (by norm_num)) hx)
    (fun x hx ↦ by
      rw [← det_mongeAmpereHessian, hu2_hess_eq x hx, det_mongeAmpereHessian]
      exact (hap_det x hx).1)
    (fun x hx ↦ (hu2_c3 2 (by omega) x hx).trans (le_max_left _ _))
  have hell_U_ap : UniformlyEllipticOn Ω (mongeAmpereCofactor u₂.toAmbientFun)
      lam_U_ap Lam_U_ap := by simpa only [Nat.add_sub_cancel] using hell_ap.2
  let E_ap := cofactorCoeffs hΩ.isOpen u₂ hlam_U_ap hell_U_ap
  have hE_M : E_ap.M ≤ cofactorCoeffM m M_u2_ap.toNNReal := by
    dsimp only [E_ap]
    rw [cofactorCoeffs_M]
    refine cofactorCoeffM_mono m ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M_u2_ap hMu2_ap_nn]
    exact hu2_norm
  have hf_ap_props := hKF_ap u_β.toAmbientFun u_β.continuousOn_closure
    (u_β.contDiffOn.of_le (by norm_num)) hu_conv hap_c3 hap_det
  obtain ⟨f_ap, hf_ap_eq, hf_ap_norm⟩ :=
    exists_domainCk_c0_of_holder hΩ.isOpen hΩ.convex hβ hKF_ap_nn hf_ap_props.1 hf_ap_props.2
  have hLw_eq : nonDivOpCLM (U := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded hΩ.convex hβ hβ1.le E_ap w_β =
      -(t • f_ap) := by
    refine domainCk_eq_of_eqOn_open hΩ.isOpen fun x hx ↦ ?_
    rw [nonDivOpCLM_cofactor_eq_neg_nonDivergenceOp hΩ.isOpen hΩ.isBounded hΩ.convex
      hβ hβ1.le u₂ hlam_U_ap hell_U_ap w_β hx]
    have hcof_eq : mongeAmpereCofactor u₂.toAmbientFun x =
        mongeAmpereCofactor p.1.toAmbientFun x := by
      rw [mongeAmpereCofactor_def, mongeAmpereCofactor_def]
      congr 1; ext i j
      rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply,
        (hu2_ev x hx).fderiv.fderiv_eq, (hpu_ev x hx).fderiv.fderiv_eq]
    have hev_g := eventuallyEq_gradient (hpu_ev x hx)
    have hneg : (-(t • f_ap)) ⟨x, subset_closure hx⟩ = -(t * f_ap ⟨x, subset_closure hx⟩) := by
      rw [← neg_one_smul ℝ (t • f_ap), DomainCkHolderSpace.coe_smul, Pi.smul_apply,
        DomainCkHolderSpace.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    have hnd : nonDivergenceOp (mongeAmpereCofactor u₂.toAmbientFun) 0 0 w_β.toAmbientFun x =
        nonDivergenceOp (mongeAmpereCofactor p.1.toAmbientFun) 0 0 w_β.toAmbientFun x := by
      simp only [nonDivergenceOp_apply, hcof_eq]
    rw [hnd, hw_pde_v x hx, hneg,
      hf_ap_eq x hx, (hpu_ev x hx).self_of_nhds, hev_g.self_of_nhds, hev_g.fderiv_eq]
  let g_bdry : DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ := (1 - t) • one2_β + t • ψ_dom
  have hw_bdry_g : ∀ z (hz : z ∈ frontier Ω),
      w_β ⟨z, frontier_subset_closure hz⟩ = g_bdry ⟨z, frontier_subset_closure hz⟩ :=
    fun z hz ↦ by
      rw [hw_bdry_v z hz]
      simp only [g_bdry, DomainCkHolderSpace.coe_add, Pi.add_apply, DomainCkHolderSpace.coe_smul,
        Pi.smul_apply, smul_eq_mul, hone2_β, hψ_dom, mul_one]
  have hwβ_norm : ‖w_β‖ ≤ M_w_ap := by
    have hsch := hC_sch_ap E_ap (by dsimp only [E_ap]; rw [cofactorCoeffs_lam])
      (by dsimp only [E_ap]; rw [cofactorCoeffs_Lam]) hE_M w_β g_bdry hw_bdry_g
    rw [hLw_eq] at hsch
    have htf : ‖-(t • f_ap)‖ ≤ 2 * KF_ap := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans
        (by simpa only [one_mul] using hf_ap_norm)
    have hgb : ‖g_bdry‖ ≤ ‖one2_β‖ + ‖ψ_dom‖ := by
      calc ‖(1 - t) • one2_β + t • ψ_dom‖
          ≤ ‖(1 - t) • one2_β‖ + ‖t • ψ_dom‖ := norm_add_le _ _
        _ = (1 - t) * ‖one2_β‖ + t * ‖ψ_dom‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_nonneg ht.1]
        _ ≤ 1 * ‖one2_β‖ + 1 * ‖ψ_dom‖ := add_le_add
            (mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))
        _ = ‖one2_β‖ + ‖ψ_dom‖ := by ring
    exact hsch.trans (mul_le_mul_of_nonneg_left (add_le_add htf hgb) hC_sch_ap_pos.le)
  obtain ⟨g_β, hgβ_eq, hgβ_norm⟩ := hMinv_ap w_β hwβ_norm (fun z ↦ (hwβ_det_bnd z).1)
  have huβ_norm : ‖u_β‖ ≤ M_u4_ap :=
    hMu4_ap u_β g_β hu_conv hgβ_norm
      (fun x hx ↦ by
        rw [hgβ_eq ⟨x, subset_closure hx⟩, ← hu_det x hx]
        exact (hap_det x hx).1)
      (fun x hx ↦ by rw [hgβ_eq ⟨x, subset_closure hx⟩, hu_det x hx])
      hφ_cont hφ_cd hφ_bdd hu_bdry
  have hp1_eq : p.1 = incl_4β_3γ u_β := DomainCkHolderSpace.ext fun z ↦ by
    dsimp only [incl_4β_3γ]
    rw [DomainCkHolderSpace.inclusionOrderL_apply hΩ.isBounded hΩ.convex hγ1.le u_β z, hu_eq z]
  rw [mem_sbvpBoxOpen_iff]
  refine ⟨?_, ?_, fun z ↦ ?_, fun z ξ hξ ↦ ?_, fun z ↦ ?_⟩
  · rw [hp1_eq]
    calc ‖incl_4β_3γ u_β‖ ≤ ‖incl_4β_3γ‖ * ‖u_β‖ := incl_4β_3γ.le_opNorm u_β
      _ ≤ ‖incl_4β_3γ‖ * M_u4_ap := mul_le_mul_of_nonneg_left huβ_norm (norm_nonneg _)
      _ < R_v := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  · rw [hw_eq_fix]
    calc ‖incl_2β_2γ w_β‖ ≤ ‖incl_2β_2γ‖ * ‖w_β‖ := incl_2β_2γ.le_opNorm w_β
      _ ≤ ‖incl_2β_2γ‖ * M_w_ap := mul_le_mul_of_nonneg_left hwβ_norm (norm_nonneg _)
      _ < R_w := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  · rw [hw_eq_fix, DomainCkHolderSpace.inclusionExponentL_apply hΩ.isBounded hγβ.le w_β z]
    have h1 : 1 / (2 * Lam_ap) < 1 / Lam_ap :=
      div_lt_div_of_pos_left one_pos hLam_ap (by linarith)
    have h2 : 1 / lam_ap < 2 / lam_ap :=
      div_lt_div_of_pos_right (by norm_num) hlam_ap
    exact ⟨h1.trans_le (hwβ_det_bnd z).1, (hwβ_det_bnd z).2.trans_lt h2⟩
  · have hell_H : UniformlyEllipticOn Ω (mongeAmpereHessian p.1.toAmbientFun)
        lam_H_ap M_spec := by
      have h := hell_ap.1
      rw [uniformlyEllipticOn_iff] at h ⊢
      refine ⟨by simpa only [Nat.add_sub_cancel] using h.1, h.2.1, fun x hx ↦ ?_⟩
      have hH : mongeAmpereHessian p.1.toAmbientFun x = mongeAmpereHessian u₂.toAmbientFun x := by
        ext i j
        rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply,
          (hpu_ev x hx).fderiv.fderiv_eq, (hu2_ev x hx).fderiv.fderiv_eq]
      rw [hH]
      simpa only [Nat.add_sub_cancel] using h.2.2 hx
    have hq := hessMatrix3_quad_lower_of_interior hΩ.isOpen p.1 hell_H z ξ hξ
    linarith
  · have hp1_det : ∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet p.1.toAmbientFun x ∧
        mongeAmpereDet p.1.toAmbientFun x ≤ Lam_ap := fun x hx ↦ by
      have hH : mongeAmpereHessian p.1.toAmbientFun x =
          mongeAmpereHessian u_β.toAmbientFun x := by
        ext i j
        rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, (hpu_ev x hx).fderiv.fderiv_eq]
      rw [← det_mongeAmpereHessian, hH, det_mongeAmpereHessian]
      exact hap_det x hx
    have hd := hessMatrix3_det_bounds_of_interior hΩ.isOpen p.1 hp1_det z
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩

end ContinuationHelpers

/-! ## Main Leray–Schauder Continuation Theorems -/

section ContinuationProof

/-- Dimension-specialized (`n = m + 1`) pure-proof under standard Lean axioms of
`mongeAmpere_sbvp_leraySchauder_continuation_c4beta`. -/
private theorem mongeAmpere_sbvp_leraySchauder_continuation_c4beta_succ
    {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1)
    {φ ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mφ Mψ lam_ap Lam_ap M_ap : ℝ}
    (hMφ : 0 ≤ Mφ) (_hMψ : 0 ≤ Mψ)
    (hlam_ap : 0 < lam_ap) (hlamLam_ap : lam_ap ≤ Lam_ap) (hM_ap : 0 < M_ap)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ)
    (hψ_cont : ContinuousOn ψ (closure Ω)) (hψ_cd : ContDiffOn ℝ 3 ψ Ω)
    (hψ_bdd : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j ψ x‖ ≤ Mψ)
    (F_rhs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin (m + 1)) →
      (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) → ℝ)
    (hF_bdd : ∀ {δ₁ δ₂ R : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → 0 ≤ R →
      ∃ KF : ℝ, 0 ≤ KF ∧
        ∀ v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
          ContinuousOn v (closure Ω) → ContDiffOn ℝ 3 v Ω → ConvexOn ℝ Ω v →
          (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j v x‖ ≤ R) →
          (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet v x ∧ mongeAmpereDet v x ≤ δ₂) →
          (∀ x ∈ Ω, |F_rhs x (v x) (∇ v x) (fderiv ℝ (∇ v) x)| ≤ KF) ∧
            HolderOnWith KF.toNNReal β
              (fun x ↦ F_rhs x (v x) (∇ v x) (fderiv ℝ (∇ v) x)) Ω)
    (hF_cont : ∀ {δ₁ δ₂ R : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → 0 ≤ R →
      ∀ (v : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (v_lim : EuclideanSpace ℝ (Fin (m + 1)) → ℝ),
        (∀ j, ContinuousOn (v j) (closure Ω) ∧ ContDiffOn ℝ 3 (v j) Ω ∧ ConvexOn ℝ Ω (v j) ∧
          (∀ r ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ r (v j) x‖ ≤ R) ∧
          (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet (v j) x ∧ mongeAmpereDet (v j) x ≤ δ₂)) →
        ContinuousOn v_lim (closure Ω) → ContDiffOn ℝ 3 v_lim Ω → ConvexOn ℝ Ω v_lim →
        (∀ r ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ r v_lim x‖ ≤ R) →
        (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet v_lim x ∧ mongeAmpereDet v_lim x ≤ δ₂) →
        (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ r ≤ 2, ∀ x ∈ Ω,
          ‖iteratedFDeriv ℝ r (v j) x - iteratedFDeriv ℝ r v_lim x‖ ≤ ε) →
        ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ x ∈ Ω,
          |F_rhs x (v j x) (∇ (v j) x) (fderiv ℝ (∇ (v j)) x) -
            F_rhs x (v_lim x) (∇ v_lim x) (fderiv ℝ (∇ v_lim) x)| ≤ ε)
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
    ∃ u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 4 u Ω ∧ ConvexOn ℝ Ω u ∧
      (∃ K : ℝ≥0, HolderOnWith K β (iteratedFDeriv ℝ 4 u) Ω) ∧
      (∀ r ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ r u x‖ ≤ M_ap) ∧
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam_ap) ∧
      EqOn u φ (frontier Ω) ∧
      (∀ z ∈ frontier Ω, Tendsto (fun x ↦ (mongeAmpereDet u x)⁻¹)
        (nhdsWithin z Ω) (𝓝 (ψ z))) ∧
      (∀ x ∈ Ω, nonDivergenceOp (mongeAmpereCofactor u) 0 0
        (fun y ↦ (mongeAmpereDet u y)⁻¹) x = F_rhs x (u x) (∇ u x) (fderiv ℝ (∇ u) x)) := by
  let γ : ℝ≥0 := β / 2
  have hγ : 0 < γ := half_pos hβ
  have hγβ : γ < β := half_lt_self hβ
  have hγ1 : γ < 1 := hγβ.trans hβ1
  have hLam_ap : 0 < Lam_ap := lt_of_lt_of_le hlam_ap hlamLam_ap
  let incl_4β_3γ : DomainCkHolderSpace 4 β ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ :=
    DomainCkHolderSpace.inclusionOrderL (k := 3) hΩ.isBounded hΩ.convex hγ1.le
  let incl_4γ_3γ : DomainCkHolderSpace 4 γ ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ :=
    DomainCkHolderSpace.inclusionOrderL (k := 3) hΩ.isBounded hΩ.convex hγ1.le
  let incl_2β_2γ : DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ :=
    DomainCkHolderSpace.inclusionExponentL hΩ.isBounded hγβ.le
  obtain ⟨one2_β, hone2_β⟩ := exists_const_domainCk (k := 2) hΩ.isOpen hΩ.convex hβ (1 : ℝ)
  obtain ⟨one2_γ, hone2_γ⟩ := exists_const_domainCk (k := 2) hΩ.isOpen hΩ.convex hγ (1 : ℝ)
  obtain ⟨ψ_dom, hψ_dom⟩ := build_psi_dom hΩ hβ hβ1 hψ_cont hψ_cd hψ_bdd
  obtain ⟨u_star, hu_star_conv, hu_star_bdry, hu_star_det, hlam_le_1, h1_le_Lam, hu_star_c3⟩ :=
    base_solution_u_star hΩ hβ hβ1 hMφ hφ_cont hφ_cd hφ_bdd F_rhs hApriori
  obtain ⟨lam_H_ap, R_v, R_w, hlam_H_ap, hRv_nn, hRw_nn, hone2_γ_norm_le, hp_star_mem, hap_mem⟩ :=
    exists_apriori_radii hΩ hγβ hγ1 hβ hβ1 hMφ hlam_ap hlamLam_ap hM_ap
      hφ_cont hφ_cd hφ_bdd one2_β ψ_dom one2_γ hone2_β hone2_γ hψ_dom
      u_star hu_star_conv hu_star_det hlam_le_1 h1_le_Lam hu_star_c3 F_rhs hF_bdd
  let v_star : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ := incl_4β_3γ u_star
  let U_open := sbvpBoxOpen (γ := γ) hΩ.isOpen R_v R_w (1 / (2 * Lam_ap)) (2 / lam_ap)
    (lam_H_ap / 2) (lam_ap / 2) (2 * Lam_ap)
  let K_closed := sbvpBoxClosed (γ := γ) hΩ.isOpen R_v R_w (1 / (2 * Lam_ap)) (2 / lam_ap)
    (lam_H_ap / 2) (lam_ap / 2) (2 * Lam_ap)
  have hU_open : IsOpen U_open := isOpen_sbvpBoxOpen hΩ.isOpen hΩ.isCompact_closure _ _ _ _ _ _ _
  have hK_closed : IsClosed K_closed := isClosed_sbvpBoxClosed hΩ.isOpen _ _ _ _ _ _ _
  have hcl_sub : ∀ ⦃p : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ ×
      DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ⦄, p ∈ closure U_open →
      ‖p.1‖ ≤ R_v ∧ ‖p.2‖ ≤ R_w ∧
      (∀ z : closure Ω, 1 / (2 * Lam_ap) ≤ p.2 z ∧ p.2 z ≤ 2 / lam_ap) ∧
      (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
        lam_H_ap / 2 ≤ (hessMatrix3 hΩ.isOpen p.1 z).toQuadraticForm' ξ) ∧
      (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen p.1 z).det ∧
        (hessMatrix3 hΩ.isOpen p.1 z).det ≤ 2 * Lam_ap) :=
    fun p hp ↦ (mem_sbvpBoxClosed_iff hΩ.isOpen _ _ _ _ _ _ _ p).1
      (closure_minimal (sbvpBoxOpen_subset_sbvpBoxClosed hΩ.isOpen _ _ _ _ _ _ _) hK_closed hp)
  obtain ⟨M_inv_box, M_u4_box, S_MA, g_MA, hMinv_box_nn, _, hS_MA_spec⟩ :=
    exists_S_MA_operator hΩ hγ hγ1 hMφ hlam_ap hLam_ap hRw_nn hφ_cont hφ_cd hφ_bdd
  obtain ⟨lam_U_box, Lam_U_box, M_w_box, S_w, hlam_U_box, _, hv_box_props, hS_w_spec⟩ :=
    exists_S_w_operator hΩ (γ := γ) hβ hβ1 one2_β ψ_dom hone2_β hψ_dom
      hlam_ap hlamLam_ap hlam_H_ap hRv_nn F_rhs hF_bdd
  let H₁ : ℝ → DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ ×
      DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ →
      DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ ×
      DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ :=
    fun s p ↦ (incl_4γ_3γ (S_MA ((1 - s) • one2_γ + s • p.2)), one2_γ)
  let H₂ : ℝ → DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ ×
      DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ →
      DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ ×
      DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ :=
    fun t p ↦ (incl_4γ_3γ (S_MA p.2), incl_2β_2γ (S_w t p.1))
  have h1_bounds : 1 / (2 * Lam_ap) ≤ 1 ∧ 1 ≤ 2 / lam_ap :=
    ⟨(div_le_one (by positivity)).2 (by linarith), (le_div_iff₀ hlam_ap).2 (by linarith)⟩
  have hMA_one : incl_4γ_3γ (S_MA one2_γ) = v_star := by
    have hone_bnd : ∀ z : closure Ω, 1 / (2 * Lam_ap) ≤ one2_γ z ∧ one2_γ z ≤ 2 / lam_ap :=
      fun z ↦ by rw [hone2_γ z]; exact h1_bounds
    obtain ⟨hg_eq, _, _, hu_conv, hu_bdry, hu_det, _⟩ :=
      hS_MA_spec one2_γ hone2_γ_norm_le hone_bnd
    have heq_cl := mongeAmpere_dirichlet_unique (Nat.succ_pos m) hΩ.isOpen hΩ.isBounded
      (S_MA one2_γ).continuousOn_closure u_star.continuousOn_closure
      ((S_MA one2_γ).contDiffOn.of_le (by norm_num)) (u_star.contDiffOn.of_le (by norm_num))
      hu_conv hu_star_conv
      (fun z hz ↦ by
        rw [(S_MA one2_γ).toAmbientFun_of_mem (frontier_subset_closure hz),
          u_star.toAmbientFun_of_mem (frontier_subset_closure hz),
          DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
          hu_bdry z hz, hu_star_bdry z hz])
      (fun x hx ↦ by
        rw [hu_det x hx, hg_eq ⟨x, subset_closure hx⟩, hone2_γ ⟨x, subset_closure hx⟩,
          inv_one, hu_star_det x hx])
    refine DomainCkHolderSpace.ext fun z ↦ ?_
    dsimp only [incl_4γ_3γ, v_star, incl_4β_3γ]
    rw [DomainCkHolderSpace.inclusionOrderL_apply hΩ.isBounded hΩ.convex hγ1.le (S_MA one2_γ) z,
      DomainCkHolderSpace.inclusionOrderL_apply hΩ.isBounded hΩ.convex hγ1.le u_star z]
    have hz := heq_cl z.1 z.2
    rwa [(S_MA one2_γ).toAmbientFun_of_mem z.2, u_star.toAmbientFun_of_mem z.2,
      DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe] at hz
  have hH₁_zero : ∀ p ∈ closure U_open, H₁ 0 p = (v_star, one2_γ) := fun p _ ↦ by
    simp only [H₁, sub_zero, one_smul, zero_smul, add_zero, hMA_one]
  have hH_match : ∀ p ∈ closure U_open, H₁ 1 p = H₂ 0 p := fun p hp ↦ by
    have hpK := hcl_sub hp
    have hw0 := (hS_w_spec 0 ⟨le_rfl, zero_le_one⟩ p.1 hpK.1 hpK.2.2.2.1 hpK.2.2.2.2).2.2.2 rfl
    simp only [H₁, H₂, sub_self, zero_smul, one_smul, zero_add, hw0]
    congr 1
    refine DomainCkHolderSpace.ext fun z ↦ ?_
    dsimp only [incl_2β_2γ]
    rw [DomainCkHolderSpace.inclusionExponentL_apply hΩ.isBounded hγβ.le one2_β z,
      hone2_β z, hone2_γ z]
  have hcpt_43 : IsCompactOperator (incl_4γ_3γ : DomainCkHolderSpace 4 γ ⟨Ω, hΩ.isOpen⟩ ℝ →ₗ[ℝ]
      DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ) :=
    DomainCkHolderSpace.isCompactOperator_inclusionOrderL hΩ.isBounded hΩ.convex hγ1
  have hcpt_22 : IsCompactOperator (incl_2β_2γ : DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ →ₗ[ℝ]
      DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ) :=
    DomainCkHolderSpace.isCompactOperator_inclusionExponentL hΩ.isBounded hΩ.convex hγβ
  have hH₁_cpt : IsCompact (closure ((Function.uncurry H₁) ''
      (Icc (0 : ℝ) 1 ×ˢ closure U_open))) :=
    isCompact_prod_singleton_of_closedBall hcpt_43 (M₁ := M_u4_box) (c₂ := one2_γ)
      fun ⟨s, p⟩ hsp ↦ by
        have hpK := hcl_sub hsp.2
        have hws := convex_combo_eval_bounds hΩ.isOpen one2_γ p.2 hone2_γ hsp.1
          hone2_γ_norm_le hpK.2.1 h1_bounds.1 h1_bounds.2 hpK.2.2.1
        exact ⟨S_MA ((1 - s) • one2_γ + s • p.2),
          (hS_MA_spec _ hws.1 hws.2).2.2.2.2.2.2, rfl⟩
  have hH₂_cpt : IsCompact (closure ((Function.uncurry H₂) ''
      (Icc (0 : ℝ) 1 ×ˢ closure U_open))) :=
    isCompact_prod_image_of_closedBall hcpt_43 hcpt_22 (M₁ := M_u4_box) (M₂ := M_w_box)
      fun ⟨t, p⟩ htp ↦ by
        have hpK := hcl_sub htp.2
        exact ⟨S_MA p.2, S_w t p.1,
          (hS_MA_spec p.2 hpK.2.1 hpK.2.2.1).2.2.2.2.2.2,
          (hS_w_spec t htp.1 p.1 hpK.1 hpK.2.2.2.1 hpK.2.2.2.2).1, rfl⟩
  have hH₁_cont : ContinuousOn (Function.uncurry H₁) (Icc (0 : ℝ) 1 ×ˢ closure U_open) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro seq a hlim
    have hval : Tendsto (fun k ↦ (seq k).1) atTop (𝓝 a.1) := tendsto_subtype_rng.1 hlim
    have hs_tend : Tendsto (fun k ↦ (seq k).1.1) atTop (𝓝 a.1.1) :=
      continuous_fst.continuousAt.tendsto.comp hval
    have hw_tend : Tendsto (fun k ↦ (seq k).1.2.2) atTop (𝓝 a.1.2.2) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hval
    let ws : ℕ → DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ :=
      fun k ↦ (1 - (seq k).1.1) • one2_γ + (seq k).1.1 • (seq k).1.2.2
    let ws_a : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ :=
      (1 - a.1.1) • one2_γ + a.1.1 • a.1.2.2
    have hws_tend : Tendsto ws atTop (𝓝 ws_a) :=
      ((tendsto_const_nhds.sub hs_tend).smul_const one2_γ).add (hs_tend.smul hw_tend)
    have hws_ok : ∀ k, ‖ws k‖ ≤ R_w ∧
        ∀ z : closure Ω, 1 / (2 * Lam_ap) ≤ ws k z ∧ ws k z ≤ 2 / lam_ap := fun k ↦
      convex_combo_eval_bounds hΩ.isOpen one2_γ (seq k).1.2.2 hone2_γ (seq k).2.1
        hone2_γ_norm_le (hcl_sub (seq k).2.2).2.1 h1_bounds.1 h1_bounds.2
        (hcl_sub (seq k).2.2).2.2.1
    have hws_a_ok : ‖ws_a‖ ≤ R_w ∧
        ∀ z : closure Ω, 1 / (2 * Lam_ap) ≤ ws_a z ∧ ws_a z ≤ 2 / lam_ap :=
      convex_combo_eval_bounds hΩ.isOpen one2_γ a.1.2.2 hone2_γ a.2.1
        hone2_γ_norm_le (hcl_sub a.2.2).2.1 h1_bounds.1 h1_bounds.2 (hcl_sub a.2.2).2.2.1
    have hws_MA := fun k ↦ hS_MA_spec (ws k) (hws_ok k).1 (hws_ok k).2
    have hwsa_MA := hS_MA_spec ws_a hws_a_ok.1 hws_a_ok.2
    have h1 := tendsto_mongeAmpere_dirichlet_c3 hΩ hγ hγ1 hMφ (half_pos hlam_ap) hMinv_box_nn
      hφ_cont hφ_cd hφ_bdd
      (g_seq := fun k ↦ g_MA (ws k)) (g := g_MA ws_a)
      (fun k ↦ (hws_MA k).2.1)
      (fun k x hx ↦ (hws_MA k).2.2.1 ⟨x, subset_closure hx⟩)
      (fun x hx ↦ by
        have hpt := tendsto_eval_of_tendsto_domainCk hΩ.isOpen hws_tend ⟨x, subset_closure hx⟩
        have hpos : ws_a ⟨x, subset_closure hx⟩ ≠ 0 :=
          (lt_of_lt_of_le (by positivity) (hws_a_ok.2 ⟨x, subset_closure hx⟩).1).ne'
        have hinv := hpt.inv₀ hpos
        rw [← hwsa_MA.1 ⟨x, subset_closure hx⟩] at hinv
        exact hinv.congr fun k ↦ ((hws_MA k).1 ⟨x, subset_closure hx⟩).symm)
      (u_seq := fun k ↦ S_MA (ws k)) (u := S_MA ws_a)
      (fun k ↦ (hws_MA k).2.2.2.1)
      (fun k ↦ (hws_MA k).2.2.2.2.1)
      (fun k ↦ (hws_MA k).2.2.2.2.2.1)
      hwsa_MA.2.2.2.1 hwsa_MA.2.2.2.2.1 hwsa_MA.2.2.2.2.2.1
    exact h1.prodMk_nhds tendsto_const_nhds
  have hH₂_cont : ContinuousOn (Function.uncurry H₂) (Icc (0 : ℝ) 1 ×ˢ closure U_open) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro seq a hlim
    have hval : Tendsto (fun k ↦ (seq k).1) atTop (𝓝 a.1) := tendsto_subtype_rng.1 hlim
    have ht_tend : Tendsto (fun k ↦ (seq k).1.1) atTop (𝓝 a.1.1) :=
      continuous_fst.continuousAt.tendsto.comp hval
    have hv_tend : Tendsto (fun k ↦ (seq k).1.2.1) atTop (𝓝 a.1.2.1) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hval
    have hw_tend : Tendsto (fun k ↦ (seq k).1.2.2) atTop (𝓝 a.1.2.2) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hval
    have haK := hcl_sub a.2.2
    have hseqK := fun k ↦ hcl_sub (seq k).2.2
    have hseqMA := fun k ↦ hS_MA_spec (seq k).1.2.2 (hseqK k).2.1 (hseqK k).2.2.1
    have haMA := hS_MA_spec a.1.2.2 haK.2.1 haK.2.2.1
    have h1 := tendsto_mongeAmpere_dirichlet_c3 hΩ hγ hγ1 hMφ (half_pos hlam_ap) hMinv_box_nn
      hφ_cont hφ_cd hφ_bdd
      (g_seq := fun k ↦ g_MA (seq k).1.2.2) (g := g_MA a.1.2.2)
      (fun k ↦ (hseqMA k).2.1)
      (fun k x hx ↦ (hseqMA k).2.2.1 ⟨x, subset_closure hx⟩)
      (fun x hx ↦ by
        have hpt := tendsto_eval_of_tendsto_domainCk hΩ.isOpen hw_tend ⟨x, subset_closure hx⟩
        have hpos : a.1.2.2 ⟨x, subset_closure hx⟩ ≠ 0 :=
          (lt_of_lt_of_le (by positivity) (haK.2.2.1 ⟨x, subset_closure hx⟩).1).ne'
        have hinv := hpt.inv₀ hpos
        rw [← haMA.1 ⟨x, subset_closure hx⟩] at hinv
        exact hinv.congr fun k ↦ ((hseqMA k).1 ⟨x, subset_closure hx⟩).symm)
      (u_seq := fun k ↦ S_MA (seq k).1.2.2) (u := S_MA a.1.2.2)
      (fun k ↦ (hseqMA k).2.2.2.1)
      (fun k ↦ (hseqMA k).2.2.2.2.1)
      (fun k ↦ (hseqMA k).2.2.2.2.2.1)
      haMA.2.2.2.1 haMA.2.2.2.2.1 haMA.2.2.2.2.2.1
    obtain ⟨ha_conv, ha_det, ha_ell⟩ :=
      hv_box_props a.1.2.1 haK.1 haK.2.2.2.1 haK.2.2.2.2
    have hseqV := fun k ↦ hv_box_props (seq k).1.2.1 (hseqK k).1 (hseqK k).2.2.2.1
      (hseqK k).2.2.2.2
    have hf_tend := tendsto_F_rhs_pointwise hΩ.isOpen (half_pos hlam_ap) (by linarith) hRv_nn
      F_rhs hF_cont hv_tend
      (fun k ↦ (hseqV k).1) (fun k ↦ (hseqK k).1) (fun k ↦ (hseqV k).2.1)
      ha_conv haK.1 ha_det
    have hseqSw := fun k ↦ hS_w_spec (seq k).1.1 (seq k).2.1 (seq k).1.2.1 (hseqK k).1
      (hseqK k).2.2.2.1 (hseqK k).2.2.2.2
    have haSw := hS_w_spec a.1.1 a.2.1 a.1.2.1 haK.1 haK.2.2.2.1 haK.2.2.2.2
    have h2 := tendsto_nonDiv_cofactor_sol hΩ hγ hγβ hβ1 (ψ := ψ) ht_tend hv_tend hlam_U_box ha_ell
      hf_tend
      (w_seq := fun k ↦ S_w (seq k).1.1 (seq k).1.2.1) (w := S_w a.1.1 a.1.2.1)
      (M_w := M_w_box)
      (fun k ↦ (hseqSw k).1) (fun k ↦ (hseqSw k).2.1) (fun k ↦ (hseqSw k).2.2.1)
      haSw.2.1 haSw.2.2.1
    exact h1.prodMk_nhds h2
  have hH₁_bdry : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ frontier U_open, H₁ s p ≠ p := by
    intro s _ p hp hfix
    have hp_notU : p ∉ U_open := by
      have h := hp.2; rwa [hU_open.interior_eq] at h
    have hw_eq : p.2 = one2_γ := (congrArg Prod.snd hfix).symm
    have hcomb : (1 - s) • one2_γ + s • p.2 = one2_γ := by
      rw [hw_eq, ← add_smul, sub_add_cancel, one_smul]
    have hv_eq : p.1 = v_star := by
      have h1 := congrArg Prod.fst hfix
      dsimp only [H₁] at h1
      rw [hcomb, hMA_one] at h1
      exact h1.symm
    have hp_eq : p = (v_star, one2_γ) := Prod.ext hv_eq hw_eq
    exact hp_notU (hp_eq ▸ hp_star_mem)
  have hfix_upgrade : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ closure U_open, H₂ t p = p →
      ∃ u_β : DomainCkHolderSpace 4 β ⟨Ω, hΩ.isOpen⟩ ℝ,
        (∀ z : closure Ω, p.1 z = u_β z) ∧
        ConvexOn ℝ Ω u_β.toAmbientFun ∧
        (∀ z (hz : z ∈ frontier Ω), u_β ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
        (∀ x (hx : x ∈ Ω),
          mongeAmpereDet u_β.toAmbientFun x = (S_w t p.1 ⟨x, subset_closure hx⟩)⁻¹) ∧
        (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u_β.toAmbientFun x ∧
          mongeAmpereDet u_β.toAmbientFun x ≤ Lam_ap) ∧
        (∀ r ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ r u_β.toAmbientFun x‖ ≤ M_ap) ∧
        (∀ z ∈ frontier Ω, Tendsto (fun x ↦ (mongeAmpereDet u_β.toAmbientFun x)⁻¹)
          (nhdsWithin z Ω) (𝓝 ((1 - t) + t * ψ z))) ∧
        (∀ x ∈ Ω, nonDivergenceOp (mongeAmpereCofactor u_β.toAmbientFun) 0 0
          (fun y ↦ (mongeAmpereDet u_β.toAmbientFun y)⁻¹) x =
            t * F_rhs x (u_β.toAmbientFun x) (∇ u_β.toAmbientFun x)
              (fderiv ℝ (∇ u_β.toAmbientFun) x)) := by
    intro t ht p hp hfix
    have hpK := hcl_sub hp
    have hv_eq_fix : p.1 = incl_4γ_3γ (S_MA p.2) := (congrArg Prod.fst hfix).symm
    have hw_eq_fix : p.2 = incl_2β_2γ (S_w t p.1) := (congrArg Prod.snd hfix).symm
    obtain ⟨hg_eq, _, _, hu_conv, hu_bdry, hu_det, _⟩ :=
      hS_MA_spec p.2 hpK.2.1 hpK.2.2.1
    obtain ⟨_, hw_bdry, hw_pde, _⟩ :=
      hS_w_spec t ht p.1 hpK.1 hpK.2.2.2.1 hpK.2.2.2.2
    obtain ⟨u_β, huβ_eq, h1, h2, h3, h4, h5, h6, h7⟩ :=
      fixed_point_upgrade hΩ hβ hβ1 hMφ hlam_ap hlamLam_ap hφ_cont hφ_cd hφ_bdd F_rhs hApriori
        ht p.1 p.2 (S_MA p.2) (S_w t p.1)
        (fun z ↦ by
          rw [hv_eq_fix]
          dsimp only [incl_4γ_3γ]
          exact DomainCkHolderSpace.inclusionOrderL_apply hΩ.isBounded hΩ.convex hγ1.le
            (S_MA p.2) z)
        (fun z ↦ by
          rw [hw_eq_fix]
          dsimp only [incl_2β_2γ]
          exact DomainCkHolderSpace.inclusionExponentL_apply hΩ.isBounded hγβ.le (S_w t p.1) z)
        hpK.2.2.1 hu_conv hu_bdry
        (fun x hx ↦ by rw [hu_det x hx, hg_eq]) hw_bdry hw_pde
    refine ⟨u_β, fun z ↦ ?_, h1, h2, h3, h4, h5, h6, h7⟩
    rw [hv_eq_fix]
    dsimp only [incl_4γ_3γ]
    rw [DomainCkHolderSpace.inclusionOrderL_apply hΩ.isBounded hΩ.convex hγ1.le (S_MA p.2) z,
      huβ_eq z]
  have hH₂_bdry : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ frontier U_open, H₂ t p ≠ p := by
    intro t ht p hp hfix
    have hp_notU : p ∉ U_open := by
      have h := hp.2; rwa [hU_open.interior_eq] at h
    obtain ⟨u_β, hu_eq, hu_conv, hu_bdry, hu_det, hap_det, hap_c3, _, _⟩ :=
      hfix_upgrade t ht p hp.1 hfix
    have hpK := hcl_sub hp.1
    obtain ⟨_, hw_bdry_v, hw_pde_v, _⟩ :=
      hS_w_spec t ht p.1 hpK.1 hpK.2.2.2.1 hpK.2.2.2.2
    exact hp_notU (hap_mem t ht p u_β (S_w t p.1) (congrArg Prod.snd hfix).symm hu_eq
      (fun z ↦ (hpK.2.2.1 z).1) hu_conv hu_bdry hu_det hap_det hap_c3 hw_bdry_v hw_pde_v)
  obtain ⟨p, hpU, hp_fix⟩ := leraySchauder_continuation_two_stage hU_open hp_star_mem
    hH₁_cont hH₁_cpt hH₂_cont hH₂_cpt hH₁_zero hH_match hH₁_bdry hH₂_bdry
  obtain ⟨u_β, _, hu_conv, hu_bdry, _, hap_det, hap_c3, hu_tend, hu_pde⟩ :=
    hfix_upgrade 1 ⟨zero_le_one, le_rfl⟩ p (subset_closure hpU) hp_fix
  refine ⟨u_β.toAmbientFun, u_β.continuousOn_closure, u_β.contDiffOn, hu_conv,
    ⟨‖u_β‖₊, u_β.holderOnWith_iteratedFDeriv⟩, hap_c3, hap_det,
    fun z hz ↦ by
      rw [u_β.toAmbientFun_of_mem (frontier_subset_closure hz), DomainCkHolderSpace.toFun_eq_coe,
        hu_bdry z hz],
    fun z hz ↦ by simpa only [sub_self, zero_add, one_mul] using hu_tend z hz,
    fun x hx ↦ by simpa only [one_mul] using hu_pde x hx⟩

/-- Classical `C^{4,β}` Leray–Schauder continuation for fourth-order Monge–Ampère second boundary
value problems on bounded uniformly convex `C⁵` domains `Ω ⊆ ℝⁿ` (`n : ℕ`), proved under
standard Lean axioms. -/
public theorem mongeAmpere_sbvp_leraySchauder_continuation_c4beta
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1)
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ} {Mφ Mψ cψ lam_ap Lam_ap M_ap : ℝ}
    (hMφ : 0 ≤ Mφ) (hMψ : 0 ≤ Mψ) (_hcψ : 0 < cψ)
    (hlam_ap : 0 < lam_ap) (hlamLam_ap : lam_ap ≤ Lam_ap) (hM_ap : 0 < M_ap)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ m ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ)
    (hψ_cont : ContinuousOn ψ (closure Ω)) (hψ_cd : ContDiffOn ℝ 3 ψ Ω)
    (hψ_bdd : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m ψ x‖ ≤ Mψ)
    (_hψ_pos : ∀ z ∈ frontier Ω, cψ ≤ ψ z)
    (F_rhs : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ)
    (hF_bdd : ∀ {δ₁ δ₂ R : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → 0 ≤ R →
      ∃ KF : ℝ, 0 ≤ KF ∧
        ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
          ContinuousOn v (closure Ω) → ContDiffOn ℝ 3 v Ω → ConvexOn ℝ Ω v →
          (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m v x‖ ≤ R) →
          (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet v x ∧ mongeAmpereDet v x ≤ δ₂) →
          (∀ x ∈ Ω, |F_rhs x (v x) (∇ v x) (fderiv ℝ (∇ v) x)| ≤ KF) ∧
            HolderOnWith KF.toNNReal β
              (fun x ↦ F_rhs x (v x) (∇ v x) (fderiv ℝ (∇ v) x)) Ω)
    (hF_cont : ∀ {δ₁ δ₂ R : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → 0 ≤ R →
      ∀ (v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (v_lim : EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ j, ContinuousOn (v j) (closure Ω) ∧ ContDiffOn ℝ 3 (v j) Ω ∧ ConvexOn ℝ Ω (v j) ∧
          (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m (v j) x‖ ≤ R) ∧
          (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet (v j) x ∧ mongeAmpereDet (v j) x ≤ δ₂)) →
        ContinuousOn v_lim (closure Ω) → ContDiffOn ℝ 3 v_lim Ω → ConvexOn ℝ Ω v_lim →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m v_lim x‖ ≤ R) →
        (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet v_lim x ∧ mongeAmpereDet v_lim x ≤ δ₂) →
        (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ m ≤ 2, ∀ x ∈ Ω,
          ‖iteratedFDeriv ℝ m (v j) x - iteratedFDeriv ℝ m v_lim x‖ ≤ ε) →
        ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ x ∈ Ω,
          |F_rhs x (v j x) (∇ (v j) x) (fderiv ℝ (∇ (v j)) x) -
            F_rhs x (v_lim x) (∇ v_lim x) (fderiv ℝ (∇ v_lim) x)| ≤ ε)
    (hApriori : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω → ConvexOn ℝ Ω u →
      (∃ K : ℝ≥0, HolderOnWith K β (iteratedFDeriv ℝ 4 u) Ω) →
      (∃ c C : ℝ, 0 < c ∧ ∀ x ∈ Ω, c ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ C) →
      Set.EqOn u φ (frontier Ω) →
      (∀ z ∈ frontier Ω, Filter.Tendsto (fun x ↦ (mongeAmpereDet u x)⁻¹)
        (nhdsWithin z Ω) (nhds ((1 - t) + t * ψ z))) →
      (∀ x ∈ Ω, nonDivergenceOp (mongeAmpereCofactor u) 0 0
        (fun y ↦ (mongeAmpereDet u y)⁻¹) x = t * F_rhs x (u x) (∇ u x) (fderiv ℝ (∇ u) x)) →
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam_ap) ∧
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m u x‖ ≤ M_ap)) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 4 u Ω ∧ ConvexOn ℝ Ω u ∧
      (∃ K : ℝ≥0, HolderOnWith K β (iteratedFDeriv ℝ 4 u) Ω) ∧
      (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m u x‖ ≤ M_ap) ∧
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam_ap) ∧
      Set.EqOn u φ (frontier Ω) ∧
      (∀ z ∈ frontier Ω, Filter.Tendsto (fun x ↦ (mongeAmpereDet u x)⁻¹)
        (nhdsWithin z Ω) (nhds (ψ z))) ∧
      (∀ x ∈ Ω, nonDivergenceOp (mongeAmpereCofactor u) 0 0
        (fun y ↦ (mongeAmpereDet u y)⁻¹) x = F_rhs x (u x) (∇ u x) (fderiv ℝ (∇ u) x)) := by
  rcases n with _ | m
  · exact absurd hΩ.dim_pos (Nat.not_lt_zero 0)
  · exact mongeAmpere_sbvp_leraySchauder_continuation_c4beta_succ hΩ hβ hβ1 hMφ hMψ
      hlam_ap hlamLam_ap hM_ap hφ_cont hφ_cd hφ_bdd hψ_cont hψ_cd hψ_bdd F_rhs hF_bdd hF_cont
      hApriori

end ContinuationProof

end PaperLib.Analysis.PDE.MongeAmpere.Sb

end
