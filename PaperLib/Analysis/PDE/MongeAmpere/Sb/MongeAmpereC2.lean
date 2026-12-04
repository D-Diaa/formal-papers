/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.BoundaryMixed
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# Global `C²` A Priori Estimates and Uniform Ellipticity for Monge–Ampère Solutions

This module completes the classical Caffarelli–Nirenberg–Spruck (1984) global second-derivative
a priori estimates for convex solutions of `mongeAmpereDet u = g` (`0 < c_g ≤ g ≤ C_g`) with
Dirichlet boundary data `u = φ` on a bounded uniformly convex `C⁴` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`):

* `exists_mongeAmpere_boundary_c2_bound`: full boundary second-derivative bound (`n = 1` and
  `n ≥ 2`) combining `TangentialLower`, `mongeAmpere_boundary_mixed_bound`, and
  `det_schur_complement_bound`.
* `exists_mongeAmpere_c2_bound`: global `C²` a priori bound (`∀ m ≤ 2, ‖iteratedFDeriv ℝ m u x‖
  ≤ M₂`) and uniform ellipticity for both `mongeAmpereHessian u` and `mongeAmpereCofactor u`.
* `exists_mongeAmpere_c2_bound_of_g_bounds`: corollary stated directly in terms of derivative
  bounds on `g` (`‖iteratedFDeriv ℝ 1 g x‖ ≤ K_g`, `‖iteratedFDeriv ℝ 2 g x‖ ≤ K_g`).
-/

public section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass det_mongeAmpereHessian
  dotProduct_mongeAmpereHessian_mulVec isUniformlyConvexDomainOfClass_iff mongeAmpereCofactor
  mongeAmpereDet mongeAmpereHessian mongeAmpereHessian_apply
  mongeAmpereHessian_posSemidef_of_convexOn uniformlyEllipticOn_hessian_and_cofactor_of_bounds)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix Metric Set Topology
open scoped Gradient Matrix RealInnerProductSpace

section GlobalC2

/-- Helper extracting uniform positive bounds on `ρ` and `∇ ρ` over `closure Ω` and `frontier Ω`
from `IsUniformlyConvexDomainOfClass 4 Ω`. -/
private lemma defining_function_bounds {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 4 Ω) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
      (c_ρ M_ρ c_grad M_grad R : ℝ),
      IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 4 ρ W ∧ 0 < c_ρ ∧ c_ρ ≤ M_ρ ∧
      0 < c_grad ∧ c_grad ≤ M_grad ∧ 0 < R ∧
      closure Ω ⊆ closedBall 0 R ∧
      (∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) ∧
      (∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0) ∧
      (∀ x ∈ W, ∀ v, c_ρ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ) ∧
      (∀ m ≤ 4, ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ) ∧
      (∀ x ∈ frontier Ω, c_grad ≤ ‖∇ ρ x‖ ∧ ‖∇ ρ x‖ ≤ M_grad) := by
  rw [isUniformlyConvexDomainOfClass_iff] at hΩ
  obtain ⟨hn, hΩ_open, hΩ_bdd, hΩ_ne, hΩ_conv, W, ρ, c_ρ, hW_open, hW_cl, hρ_cd2, hρ_cd4,
    hc_ρ, hΩ_eq, hfr_ρ, hρ_lo⟩ := hΩ
  have hcl_comp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hfr_comp : IsCompact (frontier Ω) := hcl_comp.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  have hfr_ne : (frontier Ω).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hcl : IsClosed Ω := closure_subset_iff_isClosed.1 fun x hx ↦ by
      by_contra hnx
      have hfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ_open.interior_eq]⟩
      rw [hemp] at hfr; exact hfr
    have hclopen : IsClopen Ω := ⟨hcl, hΩ_open⟩
    have huniv : Ω = univ := isClopen_iff.1 hclopen |>.resolve_left hΩ_ne.ne_empty
    rw [huniv] at hΩ_bdd
    obtain ⟨r, hr⟩ := hΩ_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    have hmem : ((max r 0 + 1) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin n)) r := hr (mem_univ _)
    have he1 : ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ = 1 := by simp
    simp only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, he1,
      mul_one] at hmem
    have hnn : 0 ≤ max r 0 + 1 := by linarith [le_max_right r 0]
    rw [abs_of_nonneg hnn] at hmem
    linarith [le_max_left r 0]
  obtain ⟨R0, hR0⟩ := hΩ_bdd.isCompact_closure.isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max R0 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_sub : closure Ω ⊆ closedBall 0 R :=
    hR0.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hcont_m : ∀ m ≤ 4, ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ m ρ x‖) (closure Ω) := fun m hm ↦
    ((hρ_cd4.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm) hW_open.uniqueDiffOn).congr
      fun z hz ↦ (iteratedFDerivWithin_of_isOpen m hW_open hz).symm).norm.mono hW_cl
  have hex_m : ∀ m ≤ 4, ∃ M : ℝ, ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M := fun m hm ↦ by
    obtain ⟨x_m, _, hmax⟩ := hcl_comp.exists_isMaxOn (hΩ_ne.mono subset_closure) (hcont_m m hm)
    exact ⟨‖iteratedFDeriv ℝ m ρ x_m‖, fun x hx ↦ hmax hx⟩
  obtain ⟨M0, hM0⟩ := hex_m 0 (by norm_num)
  obtain ⟨M1, hM1⟩ := hex_m 1 (by norm_num)
  obtain ⟨M2, hM2⟩ := hex_m 2 (by norm_num)
  obtain ⟨M3, hM3⟩ := hex_m 3 (by norm_num)
  obtain ⟨M4, hM4⟩ := hex_m 4 le_rfl
  let M_ρ : ℝ := max c_ρ (max M0 (max M1 (max M2 (max M3 M4))))
  have hMρ_ge : c_ρ ≤ M_ρ := le_max_left _ _
  have hMρ_all : ∀ m ≤ 4, ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ := fun m hm x hx ↦ by
    interval_cases m
    · exact (hM0 x hx).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact (hM1 x hx).trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_max_right _ _))
    · exact (hM2 x hx).trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_max_right _ _)) (le_max_right _ _))
    · exact (hM3 x hx).trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _)
        (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
    · exact (hM4 x hx).trans (le_trans (le_trans (le_trans (le_trans (le_max_right _ _)
        (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
  have hgrad_cont : ContinuousOn (fun x ↦ ‖∇ ρ x‖) (frontier Ω) := by
    have hf_c : ContinuousOn (fderiv ℝ ρ) (closure Ω) :=
      (hρ_cd2.fderiv_of_isOpen (m := 1) hW_open le_rfl).continuousOn.mono hW_cl
    have hg_c : ContinuousOn (fun x ↦ ∇ ρ x) (closure Ω) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn hf_c
    exact hg_c.norm.mono frontier_subset_closure
  obtain ⟨x_lo, hx_lo, hmin⟩ := hfr_comp.exists_isMinOn hfr_ne hgrad_cont
  obtain ⟨x_hi, hx_hi, hmax⟩ := hfr_comp.exists_isMaxOn hfr_ne hgrad_cont
  have hlo_pos : 0 < ‖∇ ρ x_lo‖ := norm_pos_iff.2 (hfr_ρ x_lo hx_lo).2
  exact ⟨W, ρ, c_ρ, M_ρ, ‖∇ ρ x_lo‖, ‖∇ ρ x_hi‖, R, hW_open, hW_cl, hρ_cd4, hc_ρ, hMρ_ge,
    hlo_pos, hmin hx_hi, hR_pos, hR_sub, hΩ_eq, hfr_ρ, hρ_lo, hMρ_all,
    fun x hx ↦ ⟨hmin hx, hmax hx⟩⟩

/-- Affine-isometry transfer of domain, defining function, solution, and boundary-data hypotheses
to normalized coordinates `y ↦ x₀ + Q y` with `Q e₀ = -(‖∇ ρ x₀‖⁻¹ • ∇ ρ x₀)`. -/
private lemma normalized_domain_transfer {n : ℕ} (hn : 2 ≤ n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ u φ g : EuclideanSpace ℝ (Fin n) → ℝ}
    {D1u : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {D2u : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {c_ρ M_ρ c_grad M_grad c_g C_g K_g1 M₁ Mφ : ℝ}
    (hc_ρ : 0 < c_ρ) (hc_grad : 0 < c_grad) (hgrad_le : c_grad ≤ M_grad)
    (hc_g : 0 < c_g) (hKg1 : 0 ≤ K_g1) (hM₁ : 0 ≤ M₁)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω)
    (hW_open : IsOpen W) (hW_cl : closure Ω ⊆ W) (hρ_cd : ContDiffOn ℝ 4 ρ W)
    (hΩ_eq : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr_ρ : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hgrad_bnd : ∀ x ∈ frontier Ω, c_grad ≤ ‖∇ ρ x‖ ∧ ‖∇ ρ x‖ ≤ M_grad)
    (hρ_lo : ∀ x ∈ W, ∀ v, c_ρ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hρ_bdd : ∀ m ≤ 4, ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 3 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hD1u_c : ContinuousOn D1u (closure Ω)) (hD1u_eq : ∀ x ∈ Ω, D1u x = fderiv ℝ u x)
    (hD2u_c : ContinuousOn D2u (closure Ω)) (hD2u_eq : ∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x)
    (hD1u_bdd : ∀ x ∈ closure Ω, ‖D1u x‖ ≤ M₁)
    (hg_cd : ContDiffOn ℝ 1 g Ω) (hg_ge : ∀ x ∈ Ω, c_g ≤ g x) (hg_le : ∀ x ∈ Ω, g x ≤ C_g)
    (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    (hlog_g1 : ∀ x ∈ Ω, ‖fderiv ℝ (fun y ↦ Real.log (g y)) x‖ ≤ K_g1)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 4 φ Ω)
    (hφ_bdd : ∀ m ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ)
    (hbdry : EqOn u φ (frontier Ω))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ : Q (EuclideanSpace.single ⟨0, by omega⟩ 1) = -(‖∇ ρ x₀‖⁻¹ • ∇ ρ x₀)) :
    let T : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
      Q.toHomeomorph.trans (Homeomorph.addLeft x₀)
    let Ω' : Set (EuclideanSpace ℝ (Fin n)) := T ⁻¹' Ω
    let W' : Set (EuclideanSpace ℝ (Fin n)) := T ⁻¹' W
    let ρ' : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖∇ ρ x₀‖⁻¹ * ρ (x₀ + Q y)
    let u' : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ u (x₀ + Q y)
    let φ' : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ φ (x₀ + Q y)
    let g' : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ g (x₀ + Q y)
    let compQ1 : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)) ℝ).flip Q.toContinuousLinearMap
    let compQ2 :
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      ((ContinuousLinearMap.compL ℝ _ _ _).flip Q.toContinuousLinearMap).comp
        ((ContinuousLinearMap.compL ℝ _ _ _) compQ1)
    let D1u' := fun y ↦ compQ1 (D1u (x₀ + Q y))
    let D2u' := fun y ↦ compQ2 (D2u (x₀ + Q y))
    IsOpen Ω' ∧ Bornology.IsBounded Ω' ∧ Convex ℝ Ω' ∧
    IsOpen W' ∧ closure Ω' ⊆ W' ∧ ContDiffOn ℝ 4 ρ' W' ∧
    (∀ y ∈ W', y ∈ Ω' ↔ ρ' y < 0) ∧
    (∀ y ∈ frontier Ω', ρ' y = 0 ∧ ∇ ρ' y ≠ 0) ∧
    (∀ y ∈ frontier Ω', c_grad / M_grad ≤ ‖∇ ρ' y‖) ∧
    (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier Ω' ∧
    (∀ w, fderiv ℝ ρ' 0 w = -w ⟨0, by omega⟩) ∧
    (∀ y ∈ W', ∀ w, (c_ρ / M_grad) * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ') y w, w⟫_ℝ) ∧
    (∀ m ≤ 4, ∀ y ∈ Ω', ‖iteratedFDeriv ℝ m ρ' y‖ ≤ max (c_ρ / M_grad) (M_ρ / c_grad)) ∧
    ContinuousOn u' (closure Ω') ∧ ContDiffOn ℝ 3 u' Ω' ∧ ConvexOn ℝ Ω' u' ∧
    ContinuousOn D1u' (closure Ω') ∧ (∀ y ∈ Ω', D1u' y = fderiv ℝ u' y) ∧
    ContinuousOn D2u' (closure Ω') ∧ (∀ y ∈ Ω', D2u' y = fderiv ℝ (fderiv ℝ u') y) ∧
    (∀ y ∈ closure Ω', ‖D1u' y‖ ≤ M₁) ∧
    ContDiffOn ℝ 1 g' Ω' ∧ (∀ y ∈ Ω', c_g ≤ g' y ∧ g' y ≤ C_g) ∧
    (∀ y ∈ Ω', mongeAmpereDet u' y = g' y) ∧
    (∀ y ∈ Ω', ‖fderiv ℝ (fun z ↦ Real.log (g' z)) y‖ ≤ K_g1) ∧
    ContinuousOn φ' (closure Ω') ∧ ContDiffOn ℝ 4 φ' Ω' ∧
    (∀ m ≤ 4, ∀ y ∈ Ω', ‖iteratedFDeriv ℝ m φ' y‖ ≤ Mφ) ∧
    EqOn u' φ' (frontier Ω') := by
  have hn0 : 0 < n := by omega
  have hMgrad_pos : 0 < M_grad := lt_of_lt_of_le hc_grad hgrad_le
  let c_ρ' : ℝ := c_ρ / M_grad
  let M_ρ' : ℝ := max c_ρ' (M_ρ / c_grad)
  let c_grad' : ℝ := c_grad / M_grad
  let i₀ : Fin n := ⟨0, hn0⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  have hgx_lo : c_grad ≤ ‖∇ ρ x₀‖ := (hgrad_bnd x₀ hx₀).1
  have hgx_hi : ‖∇ ρ x₀‖ ≤ M_grad := (hgrad_bnd x₀ hx₀).2
  have hgx_pos : 0 < ‖∇ ρ x₀‖ := lt_of_lt_of_le hc_grad hgx_lo
  let ν : EuclideanSpace ℝ (Fin n) := -(‖∇ ρ x₀‖⁻¹ • ∇ ρ x₀)
  intro T Ω' W' ρ' u' φ' g' compQ1 compQ2 D1u' D2u'
  have hcl_eq : closure Ω' = T ⁻¹' closure Ω := (T.preimage_closure Ω).symm
  have hfr_eq : frontier Ω' = T ⁻¹' frontier Ω := (T.preimage_frontier Ω).symm
  have hT_cd : ContDiff ℝ 4 (fun y ↦ x₀ + Q y) :=
    contDiff_const.add Q.toContinuousLinearMap.contDiff
  have hT_cont : Continuous (fun y ↦ x₀ + Q y) := hT_cd.continuous
  have hΩ'_open : IsOpen Ω' := hΩ_open.preimage T.continuous
  have hW'_open : IsOpen W' := hW_open.preimage T.continuous
  have hΩ'_bdd : Bornology.IsBounded Ω' := by
    obtain ⟨r, hr⟩ := hΩ_bdd.subset_closedBall x₀
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨r, fun y hy ↦ ?_⟩
    have h : T y ∈ closedBall x₀ r := hr hy
    simp only [mem_closedBall, dist_eq_norm, sub_zero] at h ⊢
    change ‖x₀ + Q y - x₀‖ ≤ r at h
    have hsub : x₀ + Q y - x₀ = Q y := by abel
    rw [hsub, Q.norm_map] at h
    exact h
  have hΩ'_conv : Convex ℝ Ω' := fun a ha b hb s t hs ht hst ↦ by
    have hlin : x₀ + Q (s • a + t • b) = s • (x₀ + Q a) + t • (x₀ + Q b) := by
      rw [map_add, map_smul, map_smul, smul_add, smul_add]
      have hx0 : s • x₀ + t • x₀ = x₀ := by rw [← add_smul, hst, one_smul]
      calc x₀ + (s • Q a + t • Q b) = (s • x₀ + t • x₀) + (s • Q a + t • Q b) := by rw [hx0]
        _ = (s • x₀ + s • Q a) + (t • x₀ + t • Q b) := by abel
    change x₀ + Q (s • a + t • b) ∈ Ω; rw [hlin]; exact hΩ_conv ha hb hs ht hst
  have hW'_cl : closure Ω' ⊆ W' := by rw [hcl_eq]; exact preimage_mono hW_cl
  have hρ'_cd : ContDiffOn ℝ 4 ρ' W' :=
    contDiffOn_const.mul (hρ_cd.comp hT_cd.contDiffOn fun _ hy ↦ hy)
  have h0_fr' : (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier Ω' := by
    rw [hfr_eq, mem_preimage]; change x₀ + Q 0 ∈ frontier Ω; simp [hx₀]
  have hgrad_ρ' : ∀ y ∈ W', ∇ ρ' y = ‖∇ ρ x₀‖⁻¹ • Q.symm (∇ ρ (x₀ + Q y)) := fun y hy ↦ by
    have hρ_diff : DifferentiableAt ℝ ρ (x₀ + Q y) :=
      (hρ_cd.contDiffAt (hW_open.mem_nhds hy)).differentiableAt (by norm_num)
    have hcomp_diff : DifferentiableAt ℝ (fun z ↦ ρ (x₀ + Q z)) y :=
      hρ_diff.comp y (Q.toContinuousLinearMap.differentiableAt.const_add x₀)
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply,
      fderiv_const_mul hcomp_diff _, smul_apply, smul_eq_mul,
      fderiv_comp_affineIsometry Q hρ_diff, ContinuousLinearMap.comp_apply,
      real_inner_smul_left, ← Q.inner_map_map (Q.symm _) w, LinearIsometryEquiv.apply_symm_apply]
    change ‖∇ ρ x₀‖⁻¹ * (fderiv ℝ ρ (x₀ + Q y)) (Q w) = ‖∇ ρ x₀‖⁻¹ * ⟪∇ ρ (x₀ + Q y), Q w⟫_ℝ
    congr 1; rw [gradient]; exact (InnerProductSpace.toDual_symm_apply).symm
  have hρ'_lo : ∀ y ∈ W', ∀ w, c_ρ' * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ') y w, w⟫_ℝ := fun y hy w ↦ by
    rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left]
    have hρ_at : ContDiffAt ℝ 2 ρ (x₀ + Q y) :=
      (hρ_cd.of_le (by norm_num)).contDiffAt (hW_open.mem_nhds hy)
    have hcomp_cd : ContDiffAt ℝ 2 (fun z ↦ ρ (x₀ + Q z)) y :=
      hρ_at.comp y (hT_cd.of_le (by norm_num)).contDiffAt
    have hev : fderiv ℝ ρ' =ᶠ[𝓝 y]
        fun z ↦ ‖∇ ρ x₀‖⁻¹ • fderiv ℝ (fun t ↦ ρ (x₀ + Q t)) z := by
      filter_upwards [hcomp_cd.eventually (by norm_num)] with z hz
      exact fderiv_const_mul (hz.differentiableAt two_ne_zero) _
    have hD1_diff := (hcomp_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hsm : (fun z ↦ ‖∇ ρ x₀‖⁻¹ • fderiv ℝ (fun t ↦ ρ (x₀ + Q t)) z) =
        ‖∇ ρ x₀‖⁻¹ • fderiv ℝ (fun t ↦ ρ (x₀ + Q t)) := rfl
    rw [hev.fderiv_eq (𝕜 := ℝ), hsm, (hD1_diff.hasFDerivAt.const_smul ‖∇ ρ x₀‖⁻¹).fderiv,
      smul_apply, smul_apply, smul_eq_mul, fderiv_fderiv_comp_affineIsometry Q hρ_at]
    have hlo := hρ_lo (x₀ + Q y) hy (Q w)
    rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left, Q.norm_map] at hlo
    calc c_ρ' * ‖w‖ ^ 2 = M_grad⁻¹ * (c_ρ * ‖w‖ ^ 2) := by dsimp [c_ρ']; ring
      _ ≤ ‖∇ ρ x₀‖⁻¹ * (c_ρ * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hgx_pos hgx_hi) (by positivity)
      _ ≤ ‖∇ ρ x₀‖⁻¹ * fderiv ℝ (fderiv ℝ ρ) (x₀ + Q y) (Q w) (Q w) :=
          mul_le_mul_of_nonneg_left hlo (inv_nonneg.2 hgx_pos.le)
  refine ⟨hΩ'_open, hΩ'_bdd, hΩ'_conv, hW'_open, hW'_cl, hρ'_cd, ?_, ?_, ?_, h0_fr', ?_, hρ'_lo,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy; dsimp [Ω', ρ']
    rw [mul_neg_iff]
    have hp : 0 < ‖∇ ρ x₀‖⁻¹ := inv_pos.2 hgx_pos
    constructor
    · intro h; exact Or.inl ⟨hp, (hΩ_eq _ hy).1 h⟩
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact (hΩ_eq _ hy).2 h
      · exact absurd h (not_lt.2 hp.le)
  · intro y hy
    have hyf : x₀ + Q y ∈ frontier Ω := by rw [hfr_eq] at hy; exact hy
    refine ⟨by dsimp [ρ']; rw [(hfr_ρ _ hyf).1, mul_zero], ?_⟩
    rw [hgrad_ρ' y (hW_cl (frontier_subset_closure hyf))]
    intro h0
    have := smul_eq_zero.1 h0
    rcases this with hinv | hqs
    · exact (inv_pos.2 hgx_pos).ne' hinv
    · exact (hfr_ρ _ hyf).2 (Q.symm.injective (by simpa using hqs))
  · intro y hy
    have hyf : x₀ + Q y ∈ frontier Ω := by rw [hfr_eq] at hy; exact hy
    rw [hgrad_ρ' y (hW_cl (frontier_subset_closure hyf)), norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hgx_pos), Q.symm.norm_map]
    calc c_grad' = c_grad / M_grad := rfl
      _ ≤ ‖∇ ρ (x₀ + Q y)‖ / M_grad :=
        div_le_div_of_nonneg_right (hgrad_bnd _ hyf).1 hMgrad_pos.le
      _ ≤ ‖∇ ρ (x₀ + Q y)‖ / ‖∇ ρ x₀‖ :=
          div_le_div_of_nonneg_left (norm_nonneg _) hgx_pos hgx_hi
      _ = ‖∇ ρ x₀‖⁻¹ * ‖∇ ρ (x₀ + Q y)‖ := by ring
  · intro w
    have hρ_diff : DifferentiableAt ℝ ρ (x₀ + Q 0) :=
      (hρ_cd.contDiffAt (hW_open.mem_nhds (hW_cl (frontier_subset_closure
        (by simpa using hx₀))))).differentiableAt (by norm_num)
    have hcomp_diff : DifferentiableAt ℝ (fun z ↦ ρ (x₀ + Q z)) 0 :=
      hρ_diff.comp 0 (Q.toContinuousLinearMap.differentiableAt.const_add x₀)
    rw [fderiv_const_mul hcomp_diff _, smul_apply, smul_eq_mul,
      fderiv_comp_affineIsometry Q hρ_diff, ContinuousLinearMap.comp_apply, map_zero, add_zero,
      ← InnerProductSpace.toDual_symm_apply (E := EuclideanSpace ℝ (Fin n)), ← gradient]
    have hgrad_eq : ∇ ρ x₀ = -(‖∇ ρ x₀‖ • ν) := by
      dsimp [ν]; rw [smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hgx_pos.ne', one_smul]
    have hQ' : Q e₀ = ν := hQ
    have hQv : ⟪∇ ρ x₀, Q w⟫_ℝ = -‖∇ ρ x₀‖ * w i₀ :=
      calc ⟪∇ ρ x₀, Q w⟫_ℝ = ⟪-(‖∇ ρ x₀‖ • ν), Q w⟫_ℝ := congrArg (fun a ↦ ⟪a, Q w⟫_ℝ) hgrad_eq
        _ = -(‖∇ ρ x₀‖ * ⟪Q e₀, Q w⟫_ℝ) := by rw [← hQ', inner_neg_left, real_inner_smul_left]
        _ = -(‖∇ ρ x₀‖ * ⟪e₀, w⟫_ℝ) := by rw [Q.inner_map_map]
        _ = -‖∇ ρ x₀‖ * w i₀ := by simp [e₀, EuclideanSpace.inner_single_left]
    change ‖∇ ρ x₀‖⁻¹ * ⟪∇ ρ x₀, Q w⟫_ℝ = -w i₀
    rw [hQv]; field_simp [hgx_pos.ne']
  · intro m hm y hy
    have hcm : iteratedFDeriv ℝ m ρ' y =
        ‖∇ ρ x₀‖⁻¹ • iteratedFDeriv ℝ m (fun z ↦ ρ (x₀ + Q z)) y := by
      change iteratedFDeriv ℝ m (‖∇ ρ x₀‖⁻¹ • fun z ↦ ρ (x₀ + Q z)) y = _
      exact iteratedFDeriv_const_smul_apply' (a := ‖∇ ρ x₀‖⁻¹)
        (((hρ_cd.comp hT_cd.contDiffOn fun _ h ↦ h).contDiffAt
          (hW'_open.mem_nhds (hW'_cl (subset_closure hy)))).of_le (by norm_cast))
    rw [hcm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hgx_pos),
      norm_iteratedFDeriv_comp_affineIsometry]
    calc ‖∇ ρ x₀‖⁻¹ * ‖iteratedFDeriv ℝ m ρ (x₀ + Q y)‖
        ≤ c_grad⁻¹ * M_ρ := mul_le_mul (inv_anti₀ hc_grad hgx_lo)
            (hρ_bdd m hm (x₀ + Q y) (subset_closure hy)) (norm_nonneg _) (inv_nonneg.2 hc_grad.le)
      _ = M_ρ / c_grad := by ring
      _ ≤ M_ρ' := le_max_right _ _
  · exact hu_cont.comp hT_cont.continuousOn fun y hy ↦ by rw [hcl_eq] at hy; exact hy
  · exact hu_cd.comp (hT_cd.of_le (by norm_num)).contDiffOn fun _ hy ↦ hy
  · refine ⟨hΩ'_conv, fun a ha b hb s t hs ht hst ↦ ?_⟩
    have hlin : x₀ + Q (s • a + t • b) = s • (x₀ + Q a) + t • (x₀ + Q b) := by
      rw [map_add, map_smul, map_smul, smul_add, smul_add]
      have hx0 : s • x₀ + t • x₀ = x₀ := by rw [← add_smul, hst, one_smul]
      calc x₀ + (s • Q a + t • Q b) = (s • x₀ + t • x₀) + (s • Q a + t • Q b) := by rw [hx0]
        _ = (s • x₀ + s • Q a) + (t • x₀ + t • Q b) := by abel
    dsimp [u']; rw [hlin]; exact hu_conv.2 ha hb hs ht hst
  · exact compQ1.continuous.comp_continuousOn
      (hD1u_c.comp hT_cont.continuousOn fun y hy ↦ by rw [hcl_eq] at hy; exact hy)
  · intro y hy
    have hy' : x₀ + Q y ∈ Ω := hy
    change (D1u (x₀ + Q y)).comp Q.toContinuousLinearMap = fderiv ℝ (fun z ↦ u (x₀ + Q z)) y
    rw [hD1u_eq _ hy', fderiv_comp_affineIsometry Q
      ((hu_cd.contDiffAt (hΩ_open.mem_nhds hy')).differentiableAt (by norm_num))]
  · exact compQ2.continuous.comp_continuousOn
      (hD2u_c.comp hT_cont.continuousOn fun y hy ↦ by rw [hcl_eq] at hy; exact hy)
  · intro y hy; ext w₁ w₂
    have hy' : x₀ + Q y ∈ Ω := hy
    change D2u (x₀ + Q y) (Q w₁) (Q w₂) = fderiv ℝ (fderiv ℝ fun z ↦ u (x₀ + Q z)) y w₁ w₂
    rw [hD2u_eq _ hy', fderiv_fderiv_comp_affineIsometry Q
      ((hu_cd.of_le (by norm_num)).contDiffAt (hΩ_open.mem_nhds hy'))]
  · intro y hy
    rw [hcl_eq] at hy
    refine ContinuousLinearMap.opNorm_le_bound _ hM₁ fun w ↦ ?_
    change ‖D1u (x₀ + Q y) (Q w)‖ ≤ M₁ * ‖w‖
    calc ‖D1u (x₀ + Q y) (Q w)‖ ≤ ‖D1u (x₀ + Q y)‖ * ‖Q w‖ := (D1u _).le_opNorm _
      _ = ‖D1u (x₀ + Q y)‖ * ‖w‖ := by rw [Q.norm_map]
      _ ≤ M₁ * ‖w‖ := mul_le_mul_of_nonneg_right (hD1u_bdd _ hy) (norm_nonneg _)
  · exact hg_cd.comp (hT_cd.of_le (by norm_num)).contDiffOn fun _ hy ↦ hy
  · intro y hy; exact ⟨hg_ge _ hy, hg_le _ hy⟩
  · intro y hy
    have hy' : x₀ + Q y ∈ Ω := hy
    dsimp only [u', g']
    rw [mongeAmpereDet_comp_affineIsometry Q ((hu_cd.of_le (by norm_num)).contDiffAt
      (hΩ_open.mem_nhds hy')), hdet _ hy']
  · intro y hy
    have hlg : DifferentiableAt ℝ (fun z ↦ Real.log (g z)) (x₀ + Q y) :=
      ((hg_cd.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt one_ne_zero).log
        (lt_of_lt_of_le hc_g (hg_ge _ hy)).ne'
    rw [fderiv_comp_affineIsometry Q hlg]
    refine ContinuousLinearMap.opNorm_le_bound _ hKg1 fun w ↦ ?_
    calc ‖fderiv ℝ (fun z ↦ Real.log (g z)) (x₀ + Q y) (Q w)‖
        ≤ ‖fderiv ℝ (fun z ↦ Real.log (g z)) (x₀ + Q y)‖ * ‖Q w‖ := (fderiv _ _ _).le_opNorm _
      _ = ‖fderiv ℝ (fun z ↦ Real.log (g z)) (x₀ + Q y)‖ * ‖w‖ := by rw [Q.norm_map]
      _ ≤ K_g1 * ‖w‖ := mul_le_mul_of_nonneg_right (hlog_g1 _ hy) (norm_nonneg _)
  · exact hφ_cont.comp hT_cont.continuousOn fun y hy ↦ by rw [hcl_eq] at hy; exact hy
  · exact hφ_cd.comp hT_cd.contDiffOn fun _ hy ↦ hy
  · intro m hm y hy
    rw [norm_iteratedFDeriv_comp_affineIsometry]; exact hφ_bdd m hm _ hy
  · intro y hy; rw [hfr_eq] at hy; exact hbdry hy

/-- Combine tangential lower/upper bounds, mixed bounds, and `det ≤ C_g` at `0 ∈ closure Ω'`
into the full quadratic-form upper bound `D2u' 0 z z ≤ (C_norm + 2 n C_mix + C_tan) ‖z‖²`. -/
private lemma combine_hessian_bounds_at_zero {n : ℕ} (hn : 2 ≤ n)
    {Ω' : Set (EuclideanSpace ℝ (Fin n))} {u' g' : EuclideanSpace ℝ (Fin n) → ℝ}
    {D2u' : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {C_g c_star C_mix C_tan : ℝ}
    (hCg_pos : 0 < C_g) (hc_star : 0 < c_star) (hCmix_nn : 0 ≤ C_mix) (hCtan_nn : 0 ≤ C_tan)
    (hΩ'_open : IsOpen Ω') (h0_cl' : (0 : EuclideanSpace ℝ (Fin n)) ∈ closure Ω')
    (hu'_cd : ContDiffOn ℝ 3 u' Ω') (hD2u'_c : ContinuousOn D2u' (closure Ω'))
    (hD2u'_eq : ∀ y ∈ Ω', D2u' y = fderiv ℝ (fderiv ℝ u') y)
    (hg'_le : ∀ y ∈ Ω', g' y ≤ C_g) (hdet' : ∀ y ∈ Ω', mongeAmpereDet u' y = g' y)
    (hmix : ∀ p : Fin n, p ≠ ⟨0, by omega⟩ →
      |D2u' 0 (EuclideanSpace.single ⟨0, by omega⟩ 1) (EuclideanSpace.single p 1)| ≤ C_mix)
    (htan_ub : ∀ w : EuclideanSpace ℝ (Fin n), w ⟨0, by omega⟩ = 0 →
      D2u' 0 w w ≤ C_tan * ‖w‖ ^ 2)
    (htan_lb : ∀ w : EuclideanSpace ℝ (Fin n), w ⟨0, by omega⟩ = 0 →
      c_star * ‖w‖ ^ 2 ≤ D2u' 0 w w)
    (z : EuclideanSpace ℝ (Fin n)) :
    D2u' 0 z z ≤
      (C_g / c_star ^ (n - 1) + ((n - 1 : ℕ) : ℝ) * C_mix ^ 2 / c_star +
        2 * (n : ℝ) * C_mix + C_tan) * ‖z‖ ^ 2 := by
  have hn0 : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn0⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  let C_norm : ℝ := C_g / c_star ^ (n - 1) + ((n - 1 : ℕ) : ℝ) * C_mix ^ 2 / c_star
  let H : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ D2u' 0 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hH_symm_cl : ∀ a b, D2u' 0 a b = D2u' 0 b a := by
    obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.1 h0_cl'
    intro a b
    have hev : ∀ x y, Tendsto (fun k ↦ D2u' (seq k) x y) atTop (𝓝 (D2u' 0 x y)) := fun x y ↦ by
      let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ y).comp (ContinuousLinearMap.apply ℝ _ x)
      exact (ev.continuous.tendsto (D2u' 0)).comp ((hD2u'_c 0 h0_cl').tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun k ↦ subset_closure (hseq k)⟩))
    refine tendsto_nhds_unique (hev a b) ((hev b a).congr fun k ↦ ?_)
    rw [hD2u'_eq _ (hseq k)]
    exact ((hu'_cd.contDiffAt (hΩ'_open.mem_nhds (hseq k))).isSymmSndFDerivAt
      (by norm_num)).eq b a
  have hH_symm : H.IsSymm := by ext i j; exact hH_symm_cl _ _
  have hH_det_le : H.det ≤ C_g := by
    obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.1 h0_cl'
    have hM_tend : Tendsto (fun k ↦ Matrix.of fun i j : Fin n ↦
        D2u' (seq k) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) atTop (𝓝 H) := by
      refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
      let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
          (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1))
      exact (ev.continuous.tendsto (D2u' 0)).comp ((hD2u'_c 0 h0_cl').tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun k ↦ subset_closure (hseq k)⟩))
    refine le_of_tendsto ((continuous_id.matrix_det.tendsto H).comp hM_tend)
      (Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_def, id_eq]
    have heq : (Matrix.of fun i j : Fin n ↦
        D2u' (seq k) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        mongeAmpereHessian u' (seq k) := by
      ext i j
      simp only [Matrix.of_apply, mongeAmpereHessian_apply]
      rw [hD2u'_eq _ (hseq k)]
    rw [heq, det_mongeAmpereHessian, hdet' _ (hseq k)]
    exact hg'_le _ (hseq k)
  have hH_quad : ∀ w : EuclideanSpace ℝ (Fin n),
      dotProduct (WithLp.ofLp w) (H *ᵥ WithLp.ofLp w) = D2u' 0 w w := fun w ↦ by
    have hw_exp : w = ∑ i : Fin n, w i • EuclideanSpace.single i 1 := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw_exp]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      dotProduct, Matrix.mulVec, H, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hH_symm_cl]; ring
  have h00_le : D2u' 0 e₀ e₀ ≤ C_norm :=
    det_schur_complement_bound hn hc_star hCmix_nn hCg_pos.le hH_symm hH_det_le
      (fun p hp ↦ hmix p hp) (fun w hw0 ↦ by rw [hH_quad w]; exact htan_lb w hw0)
  let z₀ : ℝ := z i₀
  let z_τ : EuclideanSpace ℝ (Fin n) := z - z₀ • e₀
  have hz_τ0 : z_τ i₀ = 0 := by simp [z_τ, z₀, e₀]
  have hz_eq : z = z₀ • e₀ + z_τ := by dsimp [z_τ]; abel
  have hz0_abs : |z₀| ≤ ‖z‖ := PiLp.norm_apply_le z i₀
  have hz_τ_norm : ‖z_τ‖ ≤ ‖z‖ := by
    have hsq : ‖z_τ‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hk : k = i₀
      · subst hk; rw [hz_τ0, norm_zero, zero_pow two_ne_zero]; positivity
      · simp [z_τ, e₀, hk]
    exact le_of_sq_le_sq hsq (norm_nonneg z)
  have hmix_z : |D2u' 0 e₀ z_τ| ≤ (n : ℝ) * C_mix * ‖z‖ := by
    have hexp : z_τ = ∑ p ∈ Finset.univ.erase i₀, z_τ p • EuclideanSpace.single p 1 := by
      ext k
      by_cases hk : k = i₀
      · subst hk; simp [hz_τ0, Finset.sum_apply, Pi.single_apply]
      · simp [Finset.sum_apply, Pi.single_apply, hk]
    conv_lhs => rw [hexp]
    rw [map_sum]
    calc |∑ p ∈ Finset.univ.erase i₀, D2u' 0 e₀ (z_τ p • EuclideanSpace.single p 1)|
        ≤ ∑ p ∈ Finset.univ.erase i₀, |D2u' 0 e₀ (z_τ p • EuclideanSpace.single p 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ Finset.univ.erase i₀, C_mix * ‖z‖ := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rw [map_smul, smul_eq_mul, abs_mul]
          have hpn : p ≠ i₀ := Finset.ne_of_mem_erase hp
          have hzp : |z_τ p| ≤ ‖z‖ := (PiLp.norm_apply_le z_τ p).trans hz_τ_norm
          calc |z_τ p| * |D2u' 0 e₀ (EuclideanSpace.single p 1)|
              ≤ ‖z‖ * C_mix := mul_le_mul hzp (hmix p hpn) (abs_nonneg _) (norm_nonneg _)
            _ = C_mix * ‖z‖ := mul_comm _ _
      _ = ((Finset.univ.erase i₀).card : ℝ) * (C_mix * ‖z‖) := by simp [Finset.sum_const]
      _ ≤ (n : ℝ) * (C_mix * ‖z‖) := by
          have hc : ((Finset.univ.erase i₀).card : ℝ) ≤ (n : ℝ) := by
            have : (Finset.univ.erase i₀).card ≤ n := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              omega
            exact Nat.cast_le.2 this
          exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (n : ℝ) * C_mix * ‖z‖ := by ring
  have hD2_exp : D2u' 0 z z = z₀ ^ 2 * D2u' 0 e₀ e₀ + 2 * z₀ * D2u' 0 e₀ z_τ + D2u' 0 z_τ z_τ := by
    conv_lhs => rw [hz_eq]
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hH_symm_cl z_τ e₀]; ring
  have hCnorm_nn : 0 ≤ C_norm := by positivity
  have ht1 : z₀ ^ 2 * D2u' 0 e₀ e₀ ≤ C_norm * ‖z‖ ^ 2 := by
    have h0_sq : z₀ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← sq_abs z₀]; exact pow_le_pow_left₀ (abs_nonneg _) hz0_abs 2
    calc z₀ ^ 2 * D2u' 0 e₀ e₀ ≤ z₀ ^ 2 * C_norm := mul_le_mul_of_nonneg_left h00_le (sq_nonneg _)
      _ ≤ ‖z‖ ^ 2 * C_norm := mul_le_mul_of_nonneg_right h0_sq hCnorm_nn
      _ = C_norm * ‖z‖ ^ 2 := mul_comm _ _
  have ht2 : 2 * z₀ * D2u' 0 e₀ z_τ ≤ 2 * (n : ℝ) * C_mix * ‖z‖ ^ 2 :=
    calc 2 * z₀ * D2u' 0 e₀ z_τ ≤ |2 * z₀ * D2u' 0 e₀ z_τ| := le_abs_self _
      _ = 2 * |z₀| * |D2u' 0 e₀ z_τ| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * ‖z‖ * ((n : ℝ) * C_mix * ‖z‖) := by
          have : 2 * |z₀| ≤ 2 * ‖z‖ := by linarith only [hz0_abs]
          exact mul_le_mul this hmix_z (abs_nonneg _) (by positivity)
      _ = 2 * (n : ℝ) * C_mix * ‖z‖ ^ 2 := by ring
  have ht3 : D2u' 0 z_τ z_τ ≤ C_tan * ‖z‖ ^ 2 :=
    (htan_ub z_τ hz_τ0).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_τ_norm 2) hCtan_nn)
  rw [hD2_exp]
  dsimp only [C_norm] at ht1
  linarith only [ht1, ht2, ht3]

/-- Boundary second-derivative upper bound at a single boundary point `x₀ ∈ frontier Ω` for `n ≥ 2`
using affine-isometry normalization, `TangentialLower`, `mongeAmpere_boundary_mixed_bound`, and
`det_schur_complement_bound`. -/
private lemma boundary_c2_at_point_ge_two {n : ℕ} (hn : 2 ≤ n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ u φ g : EuclideanSpace ℝ (Fin n) → ℝ}
    {D1u : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {D2u : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {c_ρ M_ρ c_grad M_grad c_g C_g K_g1 M₁ Mφ c_star : ℝ}
    (hc_ρ : 0 < c_ρ) (hc_grad : 0 < c_grad) (hgrad_le : c_grad ≤ M_grad)
    (hc_g : 0 < c_g) (hCg : c_g ≤ C_g) (hKg1 : 0 ≤ K_g1) (hM₁ : 0 ≤ M₁) (hMφ : 0 ≤ Mφ)
    (hc_star : 0 < c_star)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω)
    (hW_open : IsOpen W) (hW_cl : closure Ω ⊆ W) (hρ_cd : ContDiffOn ℝ 4 ρ W)
    (hΩ_eq : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hfr_ρ : ∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0)
    (hgrad_bnd : ∀ x ∈ frontier Ω, c_grad ≤ ‖∇ ρ x‖ ∧ ‖∇ ρ x‖ ≤ M_grad)
    (hρ_lo : ∀ x ∈ W, ∀ v, c_ρ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hρ_bdd : ∀ m ≤ 4, ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ m ρ x‖ ≤ M_ρ)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 3 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hD1u_c : ContinuousOn D1u (closure Ω)) (hD1u_eq : ∀ x ∈ Ω, D1u x = fderiv ℝ u x)
    (hD2u_c : ContinuousOn D2u (closure Ω)) (hD2u_eq : ∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x)
    (hD1u_bdd : ∀ x ∈ closure Ω, ‖D1u x‖ ≤ M₁)
    (hg_cd : ContDiffOn ℝ 1 g Ω) (hg_ge : ∀ x ∈ Ω, c_g ≤ g x) (hg_le : ∀ x ∈ Ω, g x ≤ C_g)
    (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    (hlog_g1 : ∀ x ∈ Ω, ‖fderiv ℝ (fun y ↦ Real.log (g y)) x‖ ≤ K_g1)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 4 φ Ω)
    (hφ_bdd : ∀ m ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ)
    (hbdry : EqOn u φ (frontier Ω))
    (hc_star_spec : ∀ {Ω' W' : Set (EuclideanSpace ℝ (Fin n))}
      {ρ' u' φ' : EuclideanSpace ℝ (Fin n) → ℝ}
      {D1u' : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
      {D2u' : EuclideanSpace ℝ (Fin n) →
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)},
      IsOpen Ω' → Bornology.IsBounded Ω' → Convex ℝ Ω' →
      IsOpen W' → closure Ω' ⊆ W' → ContDiffOn ℝ 4 ρ' W' →
      (∀ x ∈ W', x ∈ Ω' ↔ ρ' x < 0) →
      (∀ x ∈ frontier Ω', ρ' x = 0) →
      (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier Ω' →
      (∀ v, fderiv ℝ ρ' 0 v = -v ⟨0, by omega⟩) →
      (∀ x ∈ closure Ω', ∀ v, (c_ρ / M_grad) * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ ρ') x v v) →
      (∀ m ≤ 4, ∀ x ∈ Ω', ‖iteratedFDeriv ℝ m ρ' x‖ ≤ max (c_ρ / M_grad) (M_ρ / c_grad)) →
      ContinuousOn u' (closure Ω') → ContDiffOn ℝ 2 u' Ω' → ConvexOn ℝ Ω' u' →
      ContinuousOn D1u' (closure Ω') → (∀ x ∈ Ω', D1u' x = fderiv ℝ u' x) →
      ContinuousOn D2u' (closure Ω') → (∀ x ∈ Ω', D2u' x = fderiv ℝ (fderiv ℝ u') x) →
      ‖D1u' 0‖ ≤ M₁ →
      (∀ x ∈ Ω', c_g ≤ mongeAmpereDet u' x) →
      ContinuousOn φ' (closure Ω') → ContDiffOn ℝ 4 φ' Ω' →
      (∀ m ≤ 4, ∀ x ∈ Ω', ‖iteratedFDeriv ℝ m φ' x‖ ≤ Mφ) →
      EqOn u' φ' (frontier Ω') →
      c_star ≤ D2u' 0 (EuclideanSpace.single ⟨1, hn⟩ 1) (EuclideanSpace.single ⟨1, hn⟩ 1))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω)
    (v : EuclideanSpace ℝ (Fin n)) :
    let c_ρ' : ℝ := c_ρ / M_grad
    let M_ρ' : ℝ := max c_ρ' (M_ρ / c_grad)
    let c_grad' : ℝ := c_grad / M_grad
    let A₂ : ℝ := ((M₁ + Mφ) / c_grad') * (M_ρ' / 2 + (3 / 2) * M_ρ' ^ 2)
    let K_W : ℝ := (1 + 2 * M_ρ' / c_ρ') * K_g1 * (C_g ^ ((n : ℝ)⁻¹) / (n : ℝ)) +
      Mφ * (1 + 2 * M_ρ' + 2 * M_ρ' / c_ρ')
    let C_mix : ℝ := (K_W + 2 * A₂ + 1) / c_ρ' + Mφ
    let C_tan : ℝ := Mφ + (M₁ + Mφ) * M_ρ'
    let C_norm : ℝ := C_g / c_star ^ (n - 1) + ((n - 1 : ℕ) : ℝ) * C_mix ^ 2 / c_star
    D2u x₀ v v ≤ (C_norm + 2 * (n : ℝ) * C_mix + C_tan) * ‖v‖ ^ 2 := by
  have hn0 : 0 < n := by omega
  have hMgrad_pos : 0 < M_grad := lt_of_lt_of_le hc_grad hgrad_le
  have hCg_pos : 0 < C_g := lt_of_lt_of_le hc_g hCg
  intro c_ρ' M_ρ' c_grad' A₂ K_W C_mix C_tan C_norm
  have hc_ρ'_pos : 0 < c_ρ' := div_pos hc_ρ hMgrad_pos
  have hM_ρ'_ge : c_ρ' ≤ M_ρ' := le_max_left _ _
  have hM_ρ'_pos : 0 < M_ρ' := lt_of_lt_of_le hc_ρ'_pos hM_ρ'_ge
  have hc_grad'_pos : 0 < c_grad' := div_pos hc_grad hMgrad_pos
  have hCmix_nn : 0 ≤ C_mix := by positivity
  let i₀ : Fin n := ⟨0, hn0⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  have hgx_lo : c_grad ≤ ‖∇ ρ x₀‖ := (hgrad_bnd x₀ hx₀).1
  have hgx_hi : ‖∇ ρ x₀‖ ≤ M_grad := (hgrad_bnd x₀ hx₀).2
  have hgx_pos : 0 < ‖∇ ρ x₀‖ := lt_of_lt_of_le hc_grad hgx_lo
  let ν : EuclideanSpace ℝ (Fin n) := -(‖∇ ρ x₀‖⁻¹ • ∇ ρ x₀)
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hgx_pos),
      inv_mul_cancel₀ hgx_pos.ne']
  have htransfer := fun Q hQ ↦ normalized_domain_transfer hn hc_ρ hc_grad hgrad_le hc_g hKg1 hM₁
    hΩ_open hΩ_bdd hΩ_conv hW_open hW_cl hρ_cd hΩ_eq hfr_ρ hgrad_bnd hρ_lo hρ_bdd
    hu_cont hu_cd hu_conv hD1u_c hD1u_eq hD2u_c hD2u_eq hD1u_bdd hg_cd hg_ge hg_le hdet
    hlog_g1 hφ_cont hφ_cd hφ_bdd hbdry hx₀ Q hQ
  -- Pick a single linear isometry `Q` with `Q e₀ = ν`.
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_map_unit hn0 hν_norm
  let T : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Q.toHomeomorph.trans (Homeomorph.addLeft x₀)
  let Ω' : Set (EuclideanSpace ℝ (Fin n)) := T ⁻¹' Ω
  let W' : Set (EuclideanSpace ℝ (Fin n)) := T ⁻¹' W
  let ρ' : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖∇ ρ x₀‖⁻¹ * ρ (x₀ + Q y)
  let u' : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ u (x₀ + Q y)
  let φ' : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ φ (x₀ + Q y)
  let g' : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ g (x₀ + Q y)
  let compQ1 : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) ℝ).flip Q.toContinuousLinearMap
  let compQ2 :
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ _ _ _).flip Q.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ _ _ _) compQ1)
  let D1u' := fun y ↦ compQ1 (D1u (x₀ + Q y))
  let D2u' := fun y ↦ compQ2 (D2u (x₀ + Q y))
  obtain ⟨hΩ'_open, hΩ'_bdd, hΩ'_conv, hW'_open, hW'_cl, hρ'_cd, hΩ'_eq, hfr_ρ', hgrad'_lb,
    h0_fr', hgrad0', hρ'_lo, hρ'_bdd, hu'_cont, hu'_cd, hu'_conv, hD1u'_c, hD1u'_eq, hD2u'_c,
    hD2u'_eq, hD1u'_bdd, hg'_cd, hg'_bnd, hdet', hlog_g1', hφ'_cont, hφ'_cd, hφ'_bdd, hbdry'⟩ :=
    htransfer Q hQ
  have h0_cl' : (0 : EuclideanSpace ℝ (Fin n)) ∈ closure Ω' := frontier_subset_closure h0_fr'
  -- Step 1: Mixed bounds `|D2u' 0 e₀ e_p| ≤ C_mix` for all `p ≠ i₀`.
  have hmix : ∀ p : Fin n, p ≠ i₀ → |D2u' 0 e₀ (EuclideanSpace.single p 1)| ≤ C_mix := fun p hp ↦
    mongeAmpere_boundary_mixed_bound hn hc_ρ'_pos hM_ρ'_ge hc_grad'_pos hCg_pos hKg1 hM₁ hMφ
      hΩ'_open hΩ'_bdd hΩ'_conv hW'_open hW'_cl hρ'_cd hΩ'_eq hfr_ρ' hgrad'_lb h0_fr' hgrad0'
      hρ'_lo hρ'_bdd hu'_cont hu'_cd hu'_conv hD1u'_c hD1u'_eq hD2u'_c hD2u'_eq hD1u'_bdd
      hg'_cd (fun y hy ↦ lt_of_lt_of_le hc_g (hg'_bnd y hy).1) (fun y hy ↦ (hg'_bnd y hy).2)
      hdet' hlog_g1' hφ'_cont hφ'_cd hφ'_bdd hbdry' p hp
  -- Step 2: Tangential upper bound `D2u' 0 w w ≤ C_tan * ‖w‖ ^ 2` for `w i₀ = 0`.
  have htan_ub : ∀ w : EuclideanSpace ℝ (Fin n), w i₀ = 0 → D2u' 0 w w ≤ C_tan * ‖w‖ ^ 2 := by
    obtain ⟨D1φ', D2φ', _, hD1φ'_c, hD1φ'_eq, hD1φ'_bdd, hD2φ'_c, hD2φ'_eq, hD2φ'_bdd, _, _, _, _,
      _⟩ := exists_closure_taylor_four_of_contDiffOn hΩ'_open hΩ'_conv hφ'_cont hφ'_cd hφ'_bdd
    have hρ'_lo0 : ∀ w, c_ρ' * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ ρ') 0 w w := fun w ↦ by
      have := hρ'_lo 0 (hW'_cl h0_cl') w
      rwa [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left] at this
    have hD2ρ'0_le : ‖iteratedFDeriv ℝ 2 ρ' 0‖ ≤ M_ρ' := by
      have hcont : ContinuousOn (fun z ↦ ‖iteratedFDeriv ℝ 2 ρ' z‖) (closure Ω') :=
        ((hρ'_cd.continuousOn_iteratedFDerivWithin (by norm_num) hW'_open.uniqueDiffOn).congr
          fun z hz ↦ (iteratedFDerivWithin_of_isOpen 2 hW'_open hz).symm).norm.mono hW'_cl
      obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.1 h0_cl'
      exact le_of_tendsto ((hcont 0 h0_cl').tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hlim, Eventually.of_forall fun k ↦ subset_closure (hseq k)⟩))
        (Eventually.of_forall fun k ↦ hρ'_bdd 2 (by norm_num) (seq k) (hseq k))
    intro w hw0
    have hbt := (boundary_tangential_grad_and_hessian hn0 hΩ'_open hΩ'_conv hW'_open hW'_cl
      (hρ'_cd.of_le (by norm_num)) hc_ρ'_pos hΩ'_eq (fun y hy ↦ (hfr_ρ' y hy).1) h0_fr' hgrad0'
      hρ'_lo0 hu'_cont (hu'_cd.of_le (by norm_num)) hD1u'_c hD1u'_eq hD2u'_c hD2u'_eq
      hφ'_cont (hφ'_cd.of_le (by norm_num)) hD1φ'_c hD1φ'_eq hD2φ'_c hD2φ'_eq hbdry' hw0).2
    rw [hbt]
    have hμ : |D1u' 0 e₀ - D1φ' 0 e₀| ≤ M₁ + Mφ := by
      have he0n : ‖e₀‖ = 1 := by simp [e₀]
      have h1 : |D1u' 0 e₀| ≤ M₁ :=
        calc |D1u' 0 e₀| = ‖D1u' 0 e₀‖ := rfl
          _ ≤ ‖D1u' 0‖ * ‖e₀‖ := (D1u' 0).le_opNorm _
          _ ≤ M₁ * 1 := by
              rw [he0n]; exact mul_le_mul_of_nonneg_right (hD1u'_bdd 0 h0_cl') zero_le_one
          _ = M₁ := mul_one _
      have h2 : |D1φ' 0 e₀| ≤ Mφ :=
        calc |D1φ' 0 e₀| = ‖D1φ' 0 e₀‖ := rfl
          _ ≤ ‖D1φ' 0‖ * ‖e₀‖ := (D1φ' 0).le_opNorm _
          _ ≤ Mφ * 1 := by
              rw [he0n]; exact mul_le_mul_of_nonneg_right (hD1φ'_bdd 0 h0_cl') zero_le_one
          _ = Mφ := mul_one _
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have h1 : D2φ' 0 w w ≤ Mφ * ‖w‖ ^ 2 :=
      calc D2φ' 0 w w ≤ ‖D2φ' 0 w w‖ := le_abs_self _
        _ ≤ ‖D2φ' 0 w‖ * ‖w‖ := (D2φ' 0 w).le_opNorm _
        _ ≤ (‖D2φ' 0‖ * ‖w‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right ((D2φ' 0).le_opNorm _) (norm_nonneg _)
        _ ≤ (Mφ * ‖w‖) * ‖w‖ := by have := hD2φ'_bdd 0 h0_cl'; gcongr
        _ = Mφ * ‖w‖ ^ 2 := by ring
    have h2 : |fderiv ℝ (fderiv ℝ ρ') 0 w w| ≤ M_ρ' * ‖w‖ ^ 2 :=
      calc |fderiv ℝ (fderiv ℝ ρ') 0 w w|
          ≤ ‖iteratedFDeriv ℝ 2 ρ' 0‖ * ‖w‖ * ‖w‖ := abs_fderiv_fderiv_le
        _ ≤ M_ρ' * ‖w‖ * ‖w‖ := by gcongr
        _ = M_ρ' * ‖w‖ ^ 2 := by ring
    have h3 : -(D1u' 0 e₀ - D1φ' 0 e₀) * fderiv ℝ (fderiv ℝ ρ') 0 w w ≤
        (M₁ + Mφ) * M_ρ' * ‖w‖ ^ 2 :=
      calc -(D1u' 0 e₀ - D1φ' 0 e₀) * fderiv ℝ (fderiv ℝ ρ') 0 w w
          ≤ |-(D1u' 0 e₀ - D1φ' 0 e₀) * fderiv ℝ (fderiv ℝ ρ') 0 w w| := le_abs_self _
        _ = |D1u' 0 e₀ - D1φ' 0 e₀| * |fderiv ℝ (fderiv ℝ ρ') 0 w w| := by rw [abs_mul, abs_neg]
        _ ≤ (M₁ + Mφ) * (M_ρ' * ‖w‖ ^ 2) := mul_le_mul hμ h2 (abs_nonneg _) (by positivity)
        _ = (M₁ + Mφ) * M_ρ' * ‖w‖ ^ 2 := by ring
    calc D2φ' 0 w w - (D1u' 0 e₀ - D1φ' 0 e₀) * fderiv ℝ (fderiv ℝ ρ') 0 w w
        = D2φ' 0 w w + -(D1u' 0 e₀ - D1φ' 0 e₀) * fderiv ℝ (fderiv ℝ ρ') 0 w w := by ring
      _ ≤ Mφ * ‖w‖ ^ 2 + (M₁ + Mφ) * M_ρ' * ‖w‖ ^ 2 := add_le_add h1 h3
      _ = C_tan * ‖w‖ ^ 2 := by dsimp [C_tan]; ring
  -- Step 3: Tangential lower bound `c_star * ‖w‖ ^ 2 ≤ D2u' 0 w w` for `w i₀ = 0` via rotation.
  have htan_lb : ∀ w : EuclideanSpace ℝ (Fin n), w i₀ = 0 → c_star * ‖w‖ ^ 2 ≤ D2u' 0 w w := by
    intro w hw0
    by_cases hwz : w = 0
    · simp [hwz]
    · have hwn_pos : 0 < ‖w‖ := norm_pos_iff.2 hwz
      let ξ : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • Q w
      have hξ_norm : ‖ξ‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hwn_pos), Q.norm_map,
          inv_mul_cancel₀ hwn_pos.ne']
      have horth : ⟪ν, ξ⟫_ℝ = 0 := by
        dsimp [ξ]; rw [← hQ, real_inner_smul_right, Q.inner_map_map]
        have : ⟪e₀, w⟫_ℝ = 0 := by simp [e₀, EuclideanSpace.inner_single_left, hw0]
        rw [this, mul_zero]
      obtain ⟨Q₁, hQ₁0, hQ₁1⟩ := exists_linearIsometryEquiv_map_unit_pair hn hν_norm hξ_norm horth
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, h10, h11, h12, h13, h14, h15, h16, h17, h18,
        h19, h20, h21, _, h23, h24, _, h26, h27, h28, h29⟩ := htransfer Q₁ hQ₁0
      have hlb := hc_star_spec h1 h2 h3 h4 h5 h6 h7 (fun y hy ↦ (h8 y hy).1) h10 h11
        (fun y hy u_v ↦ by
          have := h12 y (h5 hy) u_v
          rwa [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left] at this)
        h13 h14 (h15.of_le (by norm_num)) h16 h17 h18 h19 h20
        (h21 0 (frontier_subset_closure h10))
        (fun y hy ↦ by rw [h24 y hy]; exact (h23 y hy).1) h26 h27 h28 h29
      change c_star ≤ D2u (x₀ + Q₁ 0) (Q₁ (EuclideanSpace.single ⟨1, hn⟩ 1))
        (Q₁ (EuclideanSpace.single ⟨1, hn⟩ 1)) at hlb
      rw [map_zero, add_zero, hQ₁1] at hlb
      change c_star ≤ D2u x₀ (‖w‖⁻¹ • Q w) (‖w‖⁻¹ • Q w) at hlb
      simp only [map_smul, smul_apply, smul_eq_mul] at hlb
      change c_star * ‖w‖ ^ 2 ≤ D2u (x₀ + Q 0) (Q w) (Q w)
      rw [map_zero, add_zero]
      have hmul := mul_le_mul_of_nonneg_right hlb (sq_nonneg ‖w‖)
      have hsimp : ‖w‖⁻¹ * (‖w‖⁻¹ * D2u x₀ (Q w) (Q w)) * ‖w‖ ^ 2 = D2u x₀ (Q w) (Q w) := by
        field_simp [hwn_pos.ne']
      linarith only [hmul, hsimp]
  -- Step 4–5: Combine tangential, mixed, and determinant bounds at `0` on `z := Q.symm v`.
  let z : EuclideanSpace ℝ (Fin n) := Q.symm v
  have hz_norm : ‖z‖ = ‖v‖ := Q.symm.norm_map v
  have hD2_eq : D2u x₀ v v = D2u' 0 z z := by
    change D2u x₀ v v = D2u (x₀ + Q 0) (Q (Q.symm v)) (Q (Q.symm v))
    rw [map_zero, add_zero, LinearIsometryEquiv.apply_symm_apply]
  have hCtan_nn : 0 ≤ C_tan := by positivity
  rw [hD2_eq, ← hz_norm]
  exact combine_hessian_bounds_at_zero hn hCg_pos hc_star hCmix_nn hCtan_nn hΩ'_open h0_cl'
    hu'_cd hD2u'_c hD2u'_eq (fun y hy ↦ (hg'_bnd y hy).2) hdet' hmix htan_ub htan_lb z

/-- **Global boundary `C²` a priori bound** on a uniformly convex `C⁴` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`):
every classical convex `C³` solution `u` of `mongeAmpereDet u = g` (`0 < c_g ≤ g ≤ C_g`,
`‖∇(log g)‖ ≤ K_g1`) with `u = φ` on `frontier Ω` obeys `D2u x₀ v v ≤ M_bdry * ‖v‖²` for all
`x₀ ∈ frontier Ω` and `v ∈ ℝⁿ`. -/
theorem exists_mongeAmpere_boundary_c2_bound {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 4 Ω)
    {c_g C_g K_g1 Mφ : ℝ} (hc_g : 0 < c_g) (hCg : c_g ≤ C_g) (hKg1 : 0 ≤ K_g1) (hMφ : 0 ≤ Mφ) :
    ∃ M_bdry > 0, ∀ {u φ g : EuclideanSpace ℝ (Fin n) → ℝ}
      {D1u : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
      {D2u : EuclideanSpace ℝ (Fin n) →
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)},
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 3 u Ω → ConvexOn ℝ Ω u →
      ContinuousOn D1u (closure Ω) → (∀ x ∈ Ω, D1u x = fderiv ℝ u x) →
      ContinuousOn D2u (closure Ω) → (∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x) →
      ContDiffOn ℝ 1 g Ω → (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
      (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
      (∀ x ∈ Ω, ‖fderiv ℝ (fun y ↦ Real.log (g y)) x‖ ≤ K_g1) →
      ContinuousOn φ (closure Ω) → ContDiffOn ℝ 4 φ Ω →
      (∀ m ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
      EqOn u φ (frontier Ω) →
      ∀ x₀ ∈ frontier Ω, ∀ v : EuclideanSpace ℝ (Fin n), D2u x₀ v v ≤ M_bdry * ‖v‖ ^ 2 := by
  have hn : 0 < n := hΩ.dim_pos
  have hCg_pos : 0 < C_g := lt_of_lt_of_le hc_g hCg
  obtain ⟨W, ρ, c_ρ, M_ρ, c_grad, M_grad, _, hW_open, hW_cl, hρ_cd4, hc_ρ, _, hc_grad,
    hgrad_le, _, _, hΩ_eq, hfr_ρ, hρ_lo, hρ_bdd, hgrad_bnd⟩ := defining_function_bounds hΩ
  have hΩ_open : IsOpen Ω := hΩ.isOpen
  have hΩ_bdd : Bornology.IsBounded Ω := hΩ.isBounded
  have hΩ_conv : Convex ℝ Ω := hΩ.convex
  by_cases hn1 : n = 1
  · refine ⟨C_g, hCg_pos, fun {u φ g D1u D2u} _hu_cont _hu_cd _hu_conv _hD1u_c _hD1u_eq hD2u_c
        hD2u_eq _hg_cd hg_bnd hdet _ _ _ _ _ x₀ hx₀ v ↦ ?_⟩
    let i₀ : Fin n := ⟨0, hn⟩
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
    have h00_le : D2u x₀ e₀ e₀ ≤ C_g := by
      obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.1 (frontier_subset_closure hx₀)
      let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ e₀).comp (ContinuousLinearMap.apply ℝ _ e₀)
      have ht := (ev.continuous.tendsto (D2u x₀)).comp
        ((hD2u_c x₀ (frontier_subset_closure hx₀)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun k ↦ subset_closure (hseq k)⟩))
      refine le_of_tendsto ht (Eventually.of_forall fun k ↦ ?_)
      change D2u (seq k) e₀ e₀ ≤ C_g
      rw [hD2u_eq _ (hseq k)]
      have hdet_eq : fderiv ℝ (fderiv ℝ u) (seq k) e₀ e₀ = mongeAmpereDet u (seq k) := by
        rw [← det_mongeAmpereHessian]
        have huniq : ∀ j : Fin n, j = i₀ := fun j ↦ by ext; dsimp [i₀]; omega
        rw [Matrix.det_apply']
        have hperm : (Finset.univ : Finset (Equiv.Perm (Fin n))) = {1} := by
          ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Equiv.ext fun j ↦ by rw [huniq (σ j), huniq j]; rfl
        rw [hperm, Finset.sum_singleton, Equiv.Perm.sign_one]
        have hf1 : (Finset.univ : Finset (Fin n)) = {i₀} := by
          ext j; simp [huniq j]
        rw [hf1, Finset.prod_singleton]
        simp [mongeAmpereHessian_apply, e₀]
      rw [hdet_eq, hdet _ (hseq k)]
      exact (hg_bnd _ (hseq k)).2
    have hv_eq : v = v i₀ • e₀ := by
      ext j
      have hj : j = i₀ := by ext; dsimp [i₀]; omega
      subst hj; simp [e₀]
    have hv_norm_sq : ‖v‖ ^ 2 = (v i₀) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hf1 : (Finset.univ : Finset (Fin n)) = {i₀} := by
        ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; dsimp [i₀]; omega
      rw [hf1, Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
    rw [hv_norm_sq]
    conv_lhs => rw [hv_eq]
    simp only [map_smul, smul_apply, smul_eq_mul]
    calc v i₀ * (v i₀ * D2u x₀ e₀ e₀) = (v i₀) ^ 2 * D2u x₀ e₀ e₀ := by ring
      _ ≤ (v i₀) ^ 2 * C_g := mul_le_mul_of_nonneg_left h00_le (sq_nonneg _)
      _ = C_g * (v i₀) ^ 2 := mul_comm _ _
  · have hn2 : 2 ≤ n := by omega
    have hMgrad_pos : 0 < M_grad := lt_of_lt_of_le hc_grad hgrad_le
    let M₁ : ℝ := Mφ + ((Mφ + C_g ^ (n : ℝ)⁻¹ + 1) / c_ρ) * max M_ρ 0
    have hM₁_nn : 0 ≤ M₁ := by positivity
    let c_ρ' : ℝ := c_ρ / M_grad
    let M_ρ' : ℝ := max c_ρ' (M_ρ / c_grad)
    have hc_ρ'_pos : 0 < c_ρ' := div_pos hc_ρ hMgrad_pos
    obtain ⟨c_star, hc_star, hc_star_spec⟩ := exists_mongeAmpere_boundary_tangential_lower hn2
      hc_ρ'_pos (le_max_left _ _) hc_g hM₁_nn hMφ
    let c_grad' : ℝ := c_grad / M_grad
    let A₂ : ℝ := ((M₁ + Mφ) / c_grad') * (M_ρ' / 2 + (3 / 2) * M_ρ' ^ 2)
    let K_W : ℝ := (1 + 2 * M_ρ' / c_ρ') * K_g1 * (C_g ^ ((n : ℝ)⁻¹) / (n : ℝ)) +
      Mφ * (1 + 2 * M_ρ' + 2 * M_ρ' / c_ρ')
    let C_mix : ℝ := (K_W + 2 * A₂ + 1) / c_ρ' + Mφ
    let C_tan : ℝ := Mφ + (M₁ + Mφ) * M_ρ'
    let C_norm : ℝ := C_g / c_star ^ (n - 1) + ((n - 1 : ℕ) : ℝ) * C_mix ^ 2 / c_star
    refine ⟨C_norm + 2 * (n : ℝ) * C_mix + C_tan, by positivity, ?_⟩
    intro u φ g D1u D2u hu_cont hu_cd hu_conv hD1u_c hD1u_eq hD2u_c hD2u_eq hg_cd hg_bnd hdet
      hlog_g1 hφ_cont hφ_cd hφ_bdd hbdry x₀ hx₀ v
    have hD1u_Ω : ∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ M₁ :=
      mongeAmpere_c1_bound hn hΩ_open hΩ_bdd hΩ_conv hW_cl (hρ_cd4.of_le (by norm_num)) hc_ρ
        (fun x hx ↦ (hfr_ρ x hx).1)
        (fun x hx ↦ by
          have h1 := hρ_bdd 1 (by norm_num) x (subset_closure hx)
          rwa [show ‖fderiv ℝ ρ x‖ = ‖iteratedFDeriv ℝ 1 ρ x‖ from by
            rw [← (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).norm_map];
            congr 1; ext w; simp [iteratedFDeriv_one_apply]])
        hρ_lo hφ_cont (hφ_cd.of_le (by norm_num)) hMφ
        (fun x hx ↦ by
          have h1 := hφ_bdd 1 (by norm_num) x hx
          rwa [show ‖fderiv ℝ φ x‖ = ‖iteratedFDeriv ℝ 1 φ x‖ from by
            rw [← (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).norm_map];
            congr 1; ext w; simp [iteratedFDeriv_one_apply]])
        hMφ
        (fun x hx w ↦
          calc |fderiv ℝ (fderiv ℝ φ) x w w|
              ≤ ‖iteratedFDeriv ℝ 2 φ x‖ * ‖w‖ * ‖w‖ := abs_fderiv_fderiv_le
            _ ≤ Mφ * ‖w‖ * ‖w‖ := by have := hφ_bdd 2 (by norm_num) x hx; gcongr
            _ = Mφ * ‖w‖ ^ 2 := by ring)
        hu_cont (hu_cd.of_le (by norm_num)) hu_conv (fun x hx ↦ hbdry hx) hCg_pos.le
        (fun x hx ↦ by rw [hdet x hx]; exact (hg_bnd x hx).2)
    have hD1u_cl : ∀ x ∈ closure Ω, ‖D1u x‖ ≤ M₁ := fun x hx ↦ by
      obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.1 hx
      refine le_of_tendsto ((hD1u_c.norm x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hlim, Eventually.of_forall fun k ↦ subset_closure (hseq k)⟩))
        (Eventually.of_forall fun k ↦ by
          change ‖D1u (seq k)‖ ≤ M₁
          rw [hD1u_eq _ (hseq k)]; exact hD1u_Ω _ (hseq k))
    exact boundary_c2_at_point_ge_two hn2 hc_ρ hc_grad hgrad_le hc_g hCg hKg1 hM₁_nn hMφ
      hc_star hΩ_open hΩ_bdd hΩ_conv hW_open hW_cl hρ_cd4 hΩ_eq hfr_ρ hgrad_bnd hρ_lo hρ_bdd
      hu_cont hu_cd hu_conv hD1u_c hD1u_eq hD2u_c hD2u_eq hD1u_cl hg_cd
      (fun x hx ↦ (hg_bnd x hx).1) (fun x hx ↦ (hg_bnd x hx).2) hdet hlog_g1
      hφ_cont hφ_cd hφ_bdd hbdry hc_star_spec hx₀ v

/-- **Global `C²` a priori bound and uniform ellipticity** on a uniformly convex `C⁴` domain
`Ω ⊆ ℝⁿ` (`n ≥ 1`): every classical convex `C⁴` solution `u` of `mongeAmpereDet u = g`
(`0 < c_g ≤ g ≤ C_g`, `‖∇(log g)‖ ≤ K_g1`, `D²(log g)(v, v) ≥ -K_g2 ‖v‖²`) with `u = φ` on
`frontier Ω` obeys uniform global `C⁰`, `C¹`, `C²` bounds (`∀ m ≤ 2, ‖iteratedFDeriv ℝ m u x‖ ≤ M₂`)
and uniform ellipticity for both `mongeAmpereHessian u` and `mongeAmpereCofactor u`. -/
theorem exists_mongeAmpere_c2_bound {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 4 Ω)
    {c_g C_g K_g1 K_g2 Mφ : ℝ}
    (hc_g : 0 < c_g) (hCg : c_g ≤ C_g) (hKg1 : 0 ≤ K_g1) (hKg2 : 0 ≤ K_g2) (hMφ : 0 ≤ Mφ) :
    ∃ (M₂ lam_H Lam_H lam_U Lam_U : ℝ),
      0 < M₂ ∧ 0 < lam_H ∧ lam_H ≤ Lam_H ∧ 0 < lam_U ∧ lam_U ≤ Lam_U ∧
      ∀ {u φ g : EuclideanSpace ℝ (Fin n) → ℝ}
        {D1u : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
        {D2u : EuclideanSpace ℝ (Fin n) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω → ConvexOn ℝ Ω u →
        ContinuousOn D1u (closure Ω) → (∀ x ∈ Ω, D1u x = fderiv ℝ u x) →
        ContinuousOn D2u (closure Ω) → (∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x) →
        ContDiffOn ℝ 2 g Ω → (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
        (∀ x ∈ Ω, ‖fderiv ℝ (fun y ↦ Real.log (g y)) x‖ ≤ K_g1) →
        (∀ x ∈ Ω, ∀ v, -K_g2 * ‖v‖ ^ 2 ≤
          fderiv ℝ (fderiv ℝ (fun y ↦ Real.log (g y))) x v v) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 4 φ Ω →
        (∀ m ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        EqOn u φ (frontier Ω) →
        (∀ m ≤ 2, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m u x‖ ≤ M₂) ∧
        UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H ∧
        UniformlyEllipticOn Ω (mongeAmpereCofactor u) lam_U Lam_U := by
  have hn : 0 < n := hΩ.dim_pos
  have hCg_pos : 0 < C_g := lt_of_lt_of_le hc_g hCg
  obtain ⟨W, ρ, c_ρ, M_ρ, _, _, R, hW_open, hW_cl, hρ_cd4, hc_ρ, hM_ρ, _, _, hR_pos, hR_sub,
    _, hfr_ρ, hρ_lo, hρ_bdd, _⟩ := defining_function_bounds hΩ
  have hΩ_open : IsOpen Ω := hΩ.isOpen
  have hΩ_bdd : Bornology.IsBounded Ω := hΩ.isBounded
  have hΩ_conv : Convex ℝ Ω := hΩ.convex
  obtain ⟨M_bdry, hMbdry_pos, hbdry_c2⟩ :=
    exists_mongeAmpere_boundary_c2_bound hΩ hc_g hCg hKg1 hMφ
  let B : ℝ := (K_g2 + 1) / (2 * (n : ℝ) * C_g ^ (-((n : ℝ)⁻¹)))
  let M0 : ℝ := Mφ + ((Mφ + C_g ^ (n : ℝ)⁻¹ + 1) / c_ρ) * M_ρ
  let M1 : ℝ := Mφ + ((Mφ + C_g ^ (n : ℝ)⁻¹ + 1) / c_ρ) * max M_ρ 0
  let M2_raw : ℝ := M_bdry + B * R ^ 2
  let M₂ : ℝ := max (max M0 M1) (max M2_raw (max c_g 1))
  have hM2_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hcg_le : c_g ≤ M₂ ^ n := by
    have h1 : (1 : ℝ) ≤ M₂ := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : c_g ≤ M₂ := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))
    calc c_g ≤ M₂ := h2
      _ = M₂ ^ 1 := (pow_one M₂).symm
      _ ≤ M₂ ^ n := pow_le_pow_right₀ h1 hn
  let lam_H : ℝ := c_g / M₂ ^ (n - 1)
  let lam_U : ℝ := c_g / M₂
  have hlamH_pos : 0 < lam_H := div_pos hc_g (pow_pos hM2_pos (n - 1))
  have hlamU_pos : 0 < lam_U := div_pos hc_g hM2_pos
  have hMpow_eq : M₂ * M₂ ^ (n - 1) = M₂ ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hlamH_le : lam_H ≤ M₂ :=
    (div_le_iff₀ (pow_pos hM2_pos (n - 1))).2 (by rw [hMpow_eq]; exact hcg_le)
  have hlamU_le : lam_U ≤ M₂ ^ (n - 1) :=
    (div_le_iff₀ hM2_pos).2 (by rw [mul_comm, hMpow_eq]; exact hcg_le)
  refine ⟨M₂, lam_H, M₂, lam_U, M₂ ^ (n - 1), hM2_pos, hlamH_pos, hlamH_le, hlamU_pos,
    hlamU_le, ?_⟩
  intro u φ g D1u D2u hu_cont hu_cd hu_conv hD1u_c hD1u_eq hD2u_c hD2u_eq hg_cd hg_bnd hdet
    hlog_g1 hlog_g2 hφ_cont hφ_cd hφ_bdd hbdry
  have hMρ_nn : 0 ≤ M_ρ := lt_of_lt_of_le hc_ρ hM_ρ |>.le
  have hφ_cl0 : ∀ x ∈ closure Ω, |φ x| ≤ Mφ := fun x hx ↦ by
    obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.1 hx
    refine le_of_tendsto ((hφ_cont.norm x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim, Eventually.of_forall fun k ↦ subset_closure (hseq k)⟩))
      (Eventually.of_forall fun k ↦ by
        simpa [iteratedFDeriv_zero_eq_comp] using hφ_bdd 0 (by norm_num) (seq k) (hseq k))
  have hρ_cl0 : ∀ x ∈ closure Ω, |ρ x| ≤ M_ρ := fun x hx ↦ by
    simpa [iteratedFDeriv_zero_eq_comp] using hρ_bdd 0 (by norm_num) x hx
  have hφ_hess : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      |fderiv ℝ (fderiv ℝ φ) x v v| ≤ Mφ * ‖v‖ ^ 2 := fun x hx v ↦
    calc |fderiv ℝ (fderiv ℝ φ) x v v|
        ≤ ‖iteratedFDeriv ℝ 2 φ x‖ * ‖v‖ * ‖v‖ := abs_fderiv_fderiv_le
      _ ≤ Mφ * ‖v‖ * ‖v‖ := by have := hφ_bdd 2 (by norm_num) x hx; gcongr
      _ = Mφ * ‖v‖ ^ 2 := by ring
  have hc0 : ∀ x ∈ Ω, |u x| ≤ M0 := fun x hx ↦
    mongeAmpere_c0_bound hn hΩ_open hΩ_bdd hΩ_conv hW_cl (hρ_cd4.of_le (by norm_num)) hc_ρ
      (fun z hz ↦ (hfr_ρ z hz).1) hρ_cl0 hρ_lo hφ_cont (hφ_cd.of_le (by norm_num)) hφ_cl0
      hMφ hφ_hess hu_cont (hu_cd.of_le (by norm_num)) hu_conv (fun z hz ↦ hbdry hz)
      hCg_pos.le (fun z hz ↦ by rw [hdet z hz]; exact (hg_bnd z hz).2) x (subset_closure hx)
  have hc1 : ∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ M1 :=
    mongeAmpere_c1_bound hn hΩ_open hΩ_bdd hΩ_conv hW_cl (hρ_cd4.of_le (by norm_num)) hc_ρ
      (fun z hz ↦ (hfr_ρ z hz).1)
      (fun z hz ↦ by
        have h1 := hρ_bdd 1 (by norm_num) z (subset_closure hz)
        rwa [show ‖fderiv ℝ ρ z‖ = ‖iteratedFDeriv ℝ 1 ρ z‖ from by
          rw [← (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).norm_map];
          congr 1; ext w; simp [iteratedFDeriv_one_apply]])
      hρ_lo hφ_cont (hφ_cd.of_le (by norm_num)) hMφ
      (fun z hz ↦ by
        have h1 := hφ_bdd 1 (by norm_num) z hz
        rwa [show ‖fderiv ℝ φ z‖ = ‖iteratedFDeriv ℝ 1 φ z‖ from by
          rw [← (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).norm_map];
          congr 1; ext w; simp [iteratedFDeriv_one_apply]])
      hMφ hφ_hess hu_cont (hu_cd.of_le (by norm_num)) hu_conv (fun z hz ↦ hbdry hz)
      hCg_pos.le (fun z hz ↦ by rw [hdet z hz]; exact (hg_bnd z hz).2)
  have hc2_dir : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fderiv ℝ u) x v v ≤ M2_raw * ‖v‖ ^ 2 := fun x hx v ↦ by
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
      let w : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
      have hw_norm : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hvn), inv_mul_cancel₀ hvn.ne']
      let H_ww : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ D2u y w w
      have hH_cont : ContinuousOn H_ww (closure Ω) :=
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ _ w)).continuous
          |>.comp_continuousOn hD2u_c
      have hle := mongeAmpere_interior_c2_le_boundary hn hΩ_open hΩ_bdd hR_sub hu_conv hu_cd hg_cd
        (fun z hz ↦ lt_of_lt_of_le hc_g (hg_bnd z hz).1) hCg_pos (fun z hz ↦ (hg_bnd z hz).2)
        hKg2 hdet w
        (fun z hz ↦ by simpa [hw_norm] using hlog_g2 z hz w)
        hH_cont (fun z hz ↦ by dsimp [H_ww]; rw [hD2u_eq z hz])
        (fun z hz ↦ by
          simpa [H_ww, hw_norm] using hbdry_c2 hu_cont (hu_cd.of_le (by norm_num)) hu_conv hD1u_c
            hD1u_eq hD2u_c hD2u_eq (hg_cd.of_le (by norm_num)) hg_bnd hdet hlog_g1 hφ_cont hφ_cd
            hφ_bdd hbdry z hz w)
        x (subset_closure hx)
      dsimp [H_ww] at hle
      rw [hD2u_eq x hx] at hle
      simp only [w, map_smul, smul_apply, smul_eq_mul] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)
      have hsimp : ‖v‖⁻¹ * (‖v‖⁻¹ * fderiv ℝ (fderiv ℝ u) x v v) * ‖v‖ ^ 2 =
          fderiv ℝ (fderiv ℝ u) x v v := by field_simp [hvn.ne']
      linarith only [hmul, hsimp]
  have hM2raw_nn : 0 ≤ M2_raw := by
    have hB_nn : 0 ≤ B := div_nonneg (by positivity) (by
      have : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have : 0 < C_g ^ (-((n : ℝ)⁻¹)) := Real.rpow_pos_of_pos hCg_pos _
      positivity)
    positivity
  have hhess_le : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₂ := fun x hx ↦ by
    have hM_le : M2_raw ≤ M₂ := le_trans (le_max_left _ _) (le_max_right _ _)
    refine ContinuousMultilinearMap.opNorm_le_bound hM2_pos.le fun m ↦ ?_
    have hm_eq : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
    rw [hm_eq, iteratedFDeriv_two_apply]
    have hsymm : ∀ a b, fderiv ℝ (fderiv ℝ u) x a b = fderiv ℝ (fderiv ℝ u) x b a := fun a b ↦
      (((hu_cd.of_le (show (2 : WithTop ℕ∞) ≤ 4 by norm_num)).contDiffAt
        (hΩ_open.mem_nhds hx)).isSymmSndFDerivAt (by norm_num)).eq a b
    have hpsd : ∀ a, 0 ≤ fderiv ℝ (fderiv ℝ u) x a a := fun a ↦ by
      rw [← dotProduct_mongeAmpereHessian_mulVec]
      have hpd := mongeAmpereHessian_posSemidef_of_convexOn hΩ_open hu_conv
        (hu_cd.of_le (by norm_num)) hx
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.1 hpd).2 (WithLp.ofLp a)
    have habs := psd_bilinear_abs_le (fderiv ℝ (fderiv ℝ u) x) hM2raw_nn hsymm hpsd
      (hc2_dir x hx) (m 0) (m 1)
    simp only [Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    calc |fderiv ℝ (fderiv ℝ u) x (m 0) (m 1)| ≤ M2_raw * ‖m 0‖ * ‖m 1‖ := habs
      _ ≤ M₂ * ‖m 0‖ * ‖m 1‖ := by gcongr
      _ = M₂ * (‖m 0‖ * ‖m 1‖) := by ring
  have hiter : ∀ m ≤ 2, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m u x‖ ≤ M₂ := fun m hm x hx ↦ by
    interval_cases m
    · have h0 : ‖iteratedFDeriv ℝ 0 u x‖ = |u x| := by simp [iteratedFDeriv_zero_eq_comp]
      rw [h0]; exact (hc0 x hx).trans (le_trans (le_max_left _ _) (le_max_left _ _))
    · have h1 : ‖iteratedFDeriv ℝ 1 u x‖ = ‖fderiv ℝ u x‖ := by
        rw [← (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).norm_map]
        congr 1; ext w; simp [iteratedFDeriv_one_apply]
      rw [h1]; exact (hc1 x hx).trans (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact hhess_le x hx
  have hell := uniformlyEllipticOn_hessian_and_cofactor_of_bounds hn hc_g hM2_pos hcg_le
    (fun x hx ↦ mongeAmpereHessian_posSemidef_of_convexOn hΩ_open hu_conv
      (hu_cd.of_le (by norm_num)) hx)
    (fun x hx ↦ by rw [hdet x hx]; exact (hg_bnd x hx).1)
    hhess_le
  exact ⟨hiter, hell.1, hell.2⟩

/-- Corollary of `exists_mongeAmpere_c2_bound` expressed directly in terms of derivative bounds
on `g` (`‖iteratedFDeriv ℝ 1 g x‖ ≤ K_g`, `‖iteratedFDeriv ℝ 2 g x‖ ≤ K_g`) instead of `log g`. -/
theorem exists_mongeAmpere_c2_bound_of_g_bounds {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 4 Ω)
    {c_g C_g K_g Mφ : ℝ}
    (hc_g : 0 < c_g) (hCg : c_g ≤ C_g) (hKg : 0 ≤ K_g) (hMφ : 0 ≤ Mφ) :
    ∃ (M₂ lam_H Lam_H lam_U Lam_U : ℝ),
      0 < M₂ ∧ 0 < lam_H ∧ lam_H ≤ Lam_H ∧ 0 < lam_U ∧ lam_U ≤ Lam_U ∧
      ∀ {u φ g : EuclideanSpace ℝ (Fin n) → ℝ}
        {D1u : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
        {D2u : EuclideanSpace ℝ (Fin n) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω → ConvexOn ℝ Ω u →
        ContinuousOn D1u (closure Ω) → (∀ x ∈ Ω, D1u x = fderiv ℝ u x) →
        ContinuousOn D2u (closure Ω) → (∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x) →
        ContDiffOn ℝ 2 g Ω → (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ K_g) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K_g) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 4 φ Ω →
        (∀ m ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        EqOn u φ (frontier Ω) →
        (∀ m ≤ 2, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m u x‖ ≤ M₂) ∧
        UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H ∧
        UniformlyEllipticOn Ω (mongeAmpereCofactor u) lam_U Lam_U := by
  let K_g1 : ℝ := K_g / c_g
  let K_g2 : ℝ := K_g / c_g + (K_g / c_g) ^ 2
  have hKg1_nn : 0 ≤ K_g1 := div_nonneg hKg hc_g.le
  have hKg2_nn : 0 ≤ K_g2 := by positivity
  obtain ⟨M₂, lam_H, Lam_H, lam_U, Lam_U, hM₂, hlH, hlH_le, hlU, hlU_le, hspec⟩ :=
    exists_mongeAmpere_c2_bound (K_g1 := K_g1) (K_g2 := K_g2) hΩ hc_g hCg hKg1_nn hKg2_nn hMφ
  refine ⟨M₂, lam_H, Lam_H, lam_U, Lam_U, hM₂, hlH, hlH_le, hlU, hlU_le, ?_⟩
  intro u φ g D1u D2u hu_cont hu_cd hu_conv hD1u_c hD1u_eq hD2u_c hD2u_eq hg_cd hg_bnd hdet
    hg1 hg2 hφ_cont hφ_cd hφ_bdd hbdry
  have hΩ_open : IsOpen Ω := hΩ.isOpen
  have hlog1 : ∀ x ∈ Ω,
      fderiv ℝ (fun y ↦ Real.log (g y)) x = (g x)⁻¹ • fderiv ℝ g x := fun x hx ↦ by
    have hgd := ((hg_cd.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt
    have hgp : g x ≠ 0 := (lt_of_lt_of_le hc_g (hg_bnd x hx).1).ne'
    have hcomp := (Real.hasDerivAt_log hgp).comp_hasFDerivAt x hgd
    exact hcomp.fderiv
  have hg1_norm : ∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ K_g := fun x hx ↦ by
    have h := hg1 x hx
    rwa [show ‖fderiv ℝ g x‖ = ‖iteratedFDeriv ℝ 1 g x‖ from by
      rw [← (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).norm_map];
      congr 1; ext w; simp [iteratedFDeriv_one_apply]]
  refine hspec hu_cont hu_cd hu_conv hD1u_c hD1u_eq hD2u_c hD2u_eq hg_cd hg_bnd hdet
    (fun x hx ↦ ?_) (fun x hx v ↦ ?_) hφ_cont hφ_cd hφ_bdd hbdry
  · rw [hlog1 x hx, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (lt_of_lt_of_le hc_g (hg_bnd x hx).1))]
    calc (g x)⁻¹ * ‖fderiv ℝ g x‖ ≤ c_g⁻¹ * K_g :=
          mul_le_mul (inv_anti₀ hc_g (hg_bnd x hx).1) (hg1_norm x hx) (norm_nonneg _)
            (inv_nonneg.2 hc_g.le)
      _ = K_g1 := by dsimp [K_g1]; ring
  · have hgp : 0 < g x := lt_of_lt_of_le hc_g (hg_bnd x hx).1
    have hev : fderiv ℝ (fun y ↦ Real.log (g y)) =ᶠ[𝓝 x] fun y ↦ (g y)⁻¹ • fderiv ℝ g y := by
      filter_upwards [hΩ_open.mem_nhds hx] with y hy; exact hlog1 y hy
    rw [hev.fderiv_eq (𝕜 := ℝ)]
    have hgd := ((hg_cd.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt
    have hinv_d : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-(g x ^ 2)⁻¹) • fderiv ℝ g x) x := by
      have h := (hasDerivAt_inv hgp.ne').comp_hasFDerivAt x hgd
      refine h.congr_fderiv ?_
      ext w; simp [smul_apply, smul_eq_mul]
    have hdg_d := (((hg_cd.fderiv_of_isOpen (m := 1) hΩ_open le_rfl).contDiffAt
      (hΩ_open.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    have hsmul := hinv_d.smul hdg_d
    have hfun_eq : (fun y ↦ (g y)⁻¹ • fderiv ℝ g y) = (fun y ↦ (g y)⁻¹) • fderiv ℝ g := rfl
    rw [hfun_eq, hsmul.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    have h1 : |fderiv ℝ (fderiv ℝ g) x v v| ≤ K_g * ‖v‖ ^ 2 :=
      calc |fderiv ℝ (fderiv ℝ g) x v v|
          ≤ ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖ * ‖v‖ := abs_fderiv_fderiv_le
        _ ≤ K_g * ‖v‖ * ‖v‖ := by have := hg2 x hx; gcongr
        _ = K_g * ‖v‖ ^ 2 := by ring
    have h2 : |fderiv ℝ g x v| ≤ K_g * ‖v‖ :=
      calc |fderiv ℝ g x v| ≤ ‖fderiv ℝ g x‖ * ‖v‖ := (fderiv ℝ g x).le_opNorm v
        _ ≤ K_g * ‖v‖ := mul_le_mul_of_nonneg_right (hg1_norm x hx) (norm_nonneg _)
    have ht1 : -(K_g / c_g) * ‖v‖ ^ 2 ≤ (g x)⁻¹ * fderiv ℝ (fderiv ℝ g) x v v := by
      have hab : |(g x)⁻¹ * fderiv ℝ (fderiv ℝ g) x v v| ≤ (K_g / c_g) * ‖v‖ ^ 2 := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hgp)]
        calc (g x)⁻¹ * |fderiv ℝ (fderiv ℝ g) x v v|
            ≤ c_g⁻¹ * (K_g * ‖v‖ ^ 2) :=
                mul_le_mul (inv_anti₀ hc_g (hg_bnd x hx).1) h1 (abs_nonneg _) (inv_nonneg.2 hc_g.le)
          _ = (K_g / c_g) * ‖v‖ ^ 2 := by ring
      linarith only [(abs_le.1 hab).1]
    have ht2 : -((K_g / c_g) ^ 2) * ‖v‖ ^ 2 ≤
        -((g x ^ 2)⁻¹ * (fderiv ℝ g x v) * (fderiv ℝ g x v)) := by
      have hsq : (fderiv ℝ g x v) ^ 2 ≤ (K_g * ‖v‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hgx_sq : c_g ^ 2 ≤ g x ^ 2 := pow_le_pow_left₀ hc_g.le (hg_bnd x hx).1 2
      have hbound : (g x ^ 2)⁻¹ * (fderiv ℝ g x v) ^ 2 ≤ (K_g / c_g) ^ 2 * ‖v‖ ^ 2 :=
        calc (g x ^ 2)⁻¹ * (fderiv ℝ g x v) ^ 2
            ≤ (c_g ^ 2)⁻¹ * (K_g * ‖v‖) ^ 2 :=
                mul_le_mul (inv_anti₀ (pow_pos hc_g 2) hgx_sq) hsq (sq_nonneg _) (by positivity)
          _ = (K_g / c_g) ^ 2 * ‖v‖ ^ 2 := by ring
      have hsqeq : (fderiv ℝ g x v) * (fderiv ℝ g x v) = (fderiv ℝ g x v) ^ 2 := by ring
      linarith only [hbound, hsqeq]
    dsimp [K_g2]
    linarith only [ht1, ht2]

end GlobalC2

end TauCeti.PDE

end
