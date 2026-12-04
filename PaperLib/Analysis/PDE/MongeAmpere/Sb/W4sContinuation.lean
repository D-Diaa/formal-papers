/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.PDE.MongeAmpere
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain

import PaperLib.Analysis.PDE.MongeAmpere.Sb.Continuation
import PaperLib.Analysis.PDE.MongeAmpere.Sb.W4sMaSolver
import PaperLib.Analysis.PDE.MongeAmpere.Sb.W4sPiola
import PaperLib.Analysis.PDE.MongeAmpere.Sb.W4sSolver
import PaperLib.Analysis.PDE.MongeAmpere.Sb.W4sWeakDiv
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Single-Stage Leray–Schauder Continuation for `W^{4,s}` Monge–Ampère SBVPs

Proves `TauCeti.PDE.mongeAmpere_sbvp_leraySchauder_continuation_w4p_impl`, the complete standard
Lean axioms
implementation of `mongeAmpere_sbvp_leraySchauder_continuation_w4p` in `BoundaryRegularity.lean`.

Using the smooth clamping ramp `compWkp` (`W4sRamp.lean`), the compact `W^{2,s} → C^{3,γ}`
Monge–Ampère operator `S_MA` (`W4sMaSolver.lean`), and the continuous linearized cofactor
`W^{2,s}` solver `S_w` (`W4sSolver.lean`), the homotopy `T t wW = S_w t (S_MA (compWkp wW))` on an
open elliptic/bounded domain `U_open ⊆ W^{2,s}(Ω)` satisfies `T 0 wW = oneW` identically and
passes through `leraySchauder_continuation_of_open` to yield a `W^{4,s}(Ω)` convex solution at
in both strong `L^s` and weak divergence form.
-/

public section

noncomputable section

open PaperLib.PDE (DomainCkHolderSpace IsUniformlyConvexDomainOfClass dense_open_in_closure
  det_mongeAmpereHessian mongeAmpereCofactor mongeAmpereCofactor_def mongeAmpereDet
  mongeAmpereHessian mongeAmpereHessian_apply mongeAmpereHessian_posSemidef_of_convexOn
  uniformlyEllipticOn_hessian_and_cofactor_of_bounds weak_div_identity_of_strong_pde_det_inv)
open Bornology Filter InnerProductSpace Matrix MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti.PDE

/-! ## Section 1: Holder Open/Closed Boxes -/

section Helpers

private lemma isOpen_holderSpace_eval_gt_sb {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_cpt : IsCompact (closure Ω)) (a : ℝ) :
    IsOpen {f : HolderSpace α (closure Ω) ℝ | ∀ z : closure Ω, a < f z} := by
  rw [Metric.isOpen_iff]
  intro f hf
  by_cases hne : (closure Ω).Nonempty
  · let _ : CompactSpace (closure Ω) := isCompact_iff_compactSpace.1 hΩ_cpt
    obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMinOn
      (⟨⟨hne.some, hne.some_mem⟩, mem_univ _⟩) f.continuous.continuousOn
    have hgap : 0 < f z₀ - a := sub_pos.2 (hf z₀)
    refine ⟨(f z₀ - a) / 2, half_pos hgap, fun g hg z ↦ ?_⟩
    have hd : ‖g - f‖ < (f z₀ - a) / 2 := by simpa only [mem_ball, dist_eq_norm] using hg
    have hdiff : |g z - f z| < (f z₀ - a) / 2 := by
      simpa only [HolderSpace.sub_apply, Real.norm_eq_abs] using
        ((g - f).norm_apply_le z).trans_lt hd
    have hmin : f z₀ ≤ f z := hz₀ (mem_univ z)
    linarith [(abs_le.1 hdiff.le).1, hdiff]
  · refine ⟨1, one_pos, fun _ _ z ↦ (hne ⟨z.1, z.2⟩).elim⟩

private lemma isOpen_holderSpace_eval_lt_sb {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_cpt : IsCompact (closure Ω)) (b : ℝ) :
    IsOpen {f : HolderSpace α (closure Ω) ℝ | ∀ z : closure Ω, f z < b} := by
  rw [Metric.isOpen_iff]
  intro f hf
  by_cases hne : (closure Ω).Nonempty
  · let _ : CompactSpace (closure Ω) := isCompact_iff_compactSpace.1 hΩ_cpt
    obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMaxOn
      (⟨⟨hne.some, hne.some_mem⟩, mem_univ _⟩) f.continuous.continuousOn
    have hgap : 0 < b - f z₀ := sub_pos.2 (hf z₀)
    refine ⟨(b - f z₀) / 2, half_pos hgap, fun g hg z ↦ ?_⟩
    have hd : ‖g - f‖ < (b - f z₀) / 2 := by simpa only [mem_ball, dist_eq_norm] using hg
    have hdiff : |g z - f z| < (b - f z₀) / 2 := by
      simpa only [HolderSpace.sub_apply, Real.norm_eq_abs] using
        ((g - f).norm_apply_le z).trans_lt hd
    have hmax : f z ≤ f z₀ := hz₀ (mem_univ z)
    linarith [(abs_le.1 hdiff.le).2, hdiff]
  · refine ⟨1, one_pos, fun _ _ z ↦ (hne ⟨z.1, z.2⟩).elim⟩

private lemma isClosed_holderSpace_eval_ge_sb {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (a : ℝ) :
    IsClosed {f : HolderSpace α (closure Ω) ℝ | ∀ z : closure Ω, a ≤ f z} := by
  have heq : {f : HolderSpace α (closure Ω) ℝ | ∀ z : closure Ω, a ≤ f z} =
      ⋂ z : closure Ω, {f | a ≤ f z} := by ext f; simp
  rw [heq]
  refine isClosed_iInter fun z ↦ isClosed_le continuous_const ?_
  exact (HolderSpace.evalCLM z).continuous.congr fun f ↦ HolderSpace.evalCLM_apply z f

private lemma isClosed_holderSpace_eval_le_sb {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (b : ℝ) :
    IsClosed {f : HolderSpace α (closure Ω) ℝ | ∀ z : closure Ω, f z ≤ b} := by
  have heq : {f : HolderSpace α (closure Ω) ℝ | ∀ z : closure Ω, f z ≤ b} =
      ⋂ z : closure Ω, {f | f z ≤ b} := by ext f; simp
  rw [heq]
  refine isClosed_iInter fun z ↦ isClosed_le ?_ continuous_const
  exact (HolderSpace.evalCLM z).continuous.congr fun f ↦ HolderSpace.evalCLM_apply z f

end Helpers

/-! ## Section 2: Base Solution and Independent `W^{2,s}` A Priori Bound -/

section BaseAndApriori

private lemma base_w4s_solution_sb {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    {φ ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mφ Mψ lam_ap Lam_ap M_ap : ℝ}
    (hMφ : 0 ≤ Mφ) (hMψ : 0 ≤ Mψ)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ)
    (hψ_cd : ContDiffOn ℝ 3 ψ Ω)
    (hψ_bdd : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j ψ x‖ ≤ Mψ)
    (G : (EuclideanSpace ℝ (Fin (m + 1)) → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (hApriori : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 3 u Ω → ConvexOn ℝ Ω u →
      (∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4,
        (Wkp.value 4 uW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω] u) →
      (∃ c C : ℝ, 0 < c ∧
        ∀ x ∈ Ω, c ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ C) →
      EqOn u φ (frontier Ω) →
      (Wkp.value 2 wW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
        (fun x ↦ (mongeAmpereDet u x)⁻¹) →
      (∀ z ∈ frontier Ω, Tendsto (fun x ↦ (mongeAmpereDet u x)⁻¹)
        (nhdsWithin z Ω) (𝓝 ((1 - t) + t * ψ z))) →
      strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω]
        (fun x ↦ t * G u x) →
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam_ap) ∧
        (∀ r ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ r u x‖ ≤ M_ap)) :
    ∃ (oneW ψW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
      (Wkp.value 2 oneW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
        (fun _ ↦ (1 : ℝ)) ∧
      (Wkp.value 2 ψW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω] ψ ∧
      lam_ap ≤ 1 ∧ 1 ≤ Lam_ap := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  let Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨Ω, hΩ.isOpen⟩
  obtain ⟨oneW, honeW_ae, -⟩ :=
    exists_wkp_of_contDiffOn_three_sb hΩ.isOpen hΩ.isBounded hs_top
      zero_le_one (contDiffOn_const : ContDiffOn ℝ 3 (fun _ ↦ (1 : ℝ)) Ω)
      fun j _ _ _ ↦ by
        rcases eq_or_ne j 0 with rfl | hj0
        · simp [norm_iteratedFDeriv_zero]
        · simp [iteratedFDeriv_const_of_ne hj0]
  obtain ⟨ψW, hψW_ae, -⟩ := exists_wkp_of_contDiffOn_three_sb hΩ.isOpen hΩ.isBounded hs_top
    hMψ hψ_cd hψ_bdd
  let β₀ : ℝ≥0 := 1 / 2
  have hβ₀ : 0 < β₀ := by norm_num
  have hβ₀1 : β₀ < 1 := by norm_num
  obtain ⟨one2, hone2⟩ := exists_const_domainCk (k := 2) hΩ.isOpen hΩ.convex hβ₀ (1 : ℝ)
  obtain ⟨u_star, ⟨hconv, hbdry, hdet⟩, -⟩ :=
    existsUnique_mongeAmpere_dirichlet_c4alpha hΩ hβ₀ hβ₀1 hMφ hφ_cont hφ_cd hφ_bdd
      one2 one_pos fun _ _ ↦ by rw [hone2]
  have hdet1 : ∀ x ∈ Ω, mongeAmpereDet u_star.toAmbientFun x = 1 := fun x hx ↦ by
    rw [hdet x hx, hone2]
  have hu_mem : ∀ i ≤ 4,
      MemLp (iteratedFDeriv ℝ i u_star.toAmbientFun) s (volume.restrict Ω) := fun i hi ↦
    MemLp.of_bound ((ContinuousOn.continuousOn_iteratedFDeriv u_star.contDiffOn hΩ.isOpen
      (by exact_mod_cast hi)).aestronglyMeasurable hΩ.isOpen.measurableSet) ‖u_star‖
      ((ae_restrict_mem hΩ.isOpen.measurableSet).mono fun x hx ↦
        u_star.norm_iteratedFDeriv_apply_le hi hx)
  obtain ⟨uW_star, huW_star_ae⟩ := Wkp.exists_value_ae_eq_of_contDiffOn
    (mu := volume) (Omega := Omega) (p := s) 4 u_star.contDiffOn hu_mem
  have hpde0 : strongNonDivergenceOp (mongeAmpereCofactor u_star.toAmbientFun) 0 0 oneW
      =ᵐ[volume.restrict Ω] fun x ↦ 0 * G u_star.toAmbientFun x := by
    have hgrad1 : (Wkp.iteratedGradient 1 oneW : EuclideanSpace ℝ (Fin (m + 1)) → _)
        =ᵐ[volume.restrict Ω] 0 := by
      have hae := Wkp.iteratedGradient_ae_eq_of_contDiffOn (mu := volume) (Omega := Omega)
        (p := s) 1 oneW contDiffOn_const honeW_ae
      filter_upwards [hae] with x hx
      rw [hx, iteratedGradientChain_succ, iteratedGradientChain_zero]
      simp
    filter_upwards [hgrad1] with x hx
    rw [strongNonDivergenceOp_apply, hx]
    simp
  have hap := hApriori 0 ⟨le_rfl, zero_le_one⟩ u_star.toAmbientFun oneW
    u_star.continuousOn_closure (u_star.contDiffOn.of_le (by norm_num)) hconv
    ⟨uW_star, huW_star_ae⟩
    ⟨1, 1, one_pos, fun x hx ↦ by rw [hdet1 x hx]; exact ⟨le_rfl, le_rfl⟩⟩
    (fun z hz ↦ by
      rw [u_star.toAmbientFun_of_mem (frontier_subset_closure hz),
        DomainCkHolderSpace.toFun_eq_coe, hbdry z hz])
    (by
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet, honeW_ae] with x hx h1
      rw [h1, hdet1 x hx, inv_one])
    (fun z _ ↦ by
      have hev : (fun x ↦ (mongeAmpereDet u_star.toAmbientFun x)⁻¹) =ᶠ[nhdsWithin z Ω]
          fun _ ↦ ((1 - 0) + 0 * ψ z : ℝ) :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ by
          dsimp only; rw [hdet1 x hx]; norm_num
      exact tendsto_const_nhds.congr' hev.symm)
    hpde0
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  have h1 := hap.1 x₀ hx₀
  rw [hdet1 x₀ hx₀] at h1
  exact ⟨oneW, ψW, honeW_ae, hψW_ae, h1.1, h1.2⟩

private lemma apriori_w2s_norm_bound_sb {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : ((m + 1 : ℕ) : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {lam_ap Lam_ap M_ap : ℝ}
    (hlam_ap : 0 < lam_ap) (hlamLam_ap : lam_ap ≤ Lam_ap) (hM_ap : 0 < M_ap)
    (oneW ψW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2)
    (G : (EuclideanSpace ℝ (Fin (m + 1)) → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (hG_bdd : ∀ {δ₁ δ₂ R : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → 0 ≤ R →
      ∃ KG : ℝ, 0 ≤ KG ∧
        ∀ v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
          ContinuousOn v (closure Ω) → ContDiffOn ℝ 3 v Ω → ConvexOn ℝ Ω v →
          (∀ r ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ r v x‖ ≤ R) →
          (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet v x ∧ mongeAmpereDet v x ≤ δ₂) →
          MemLp (G v) s (volume.restrict Ω) ∧
            eLpNorm (G v) s (volume.restrict Ω) ≤ ENNReal.ofReal KG) :
    ∃ M_w_ap : ℝ, 0 ≤ M_w_ap ∧
      ∀ {γ : ℝ≥0} (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        ∀ (v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
          (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
          ConvexOn ℝ Ω v.toAmbientFun →
          (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet v.toAmbientFun x ∧
            mongeAmpereDet v.toAmbientFun x ≤ Lam_ap) →
          (∀ r ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ r v.toAmbientFun x‖ ≤ M_ap) →
          HasZeroDirichletTrace (wW - ((1 - t) • oneW + t • ψW)) →
          strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 wW
            =ᵐ[volume.restrict Ω] (fun x ↦ t * G v.toAmbientFun x) →
          ‖wW‖ ≤ M_w_ap := by
  let Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨Ω, hΩ.isOpen⟩
  have hs_gt1 : 1 < s := lt_of_le_of_lt (by exact_mod_cast Nat.succ_pos m) hs
  have hΩ_c11 : IsC11Domain (Nat.succ_pos m) Ω :=
    hΩ.isC11Domain (by norm_num : (3 : WithTop ℕ∞) ≤ 5)
  let β₀ : ℝ≥0 := 1 / 2
  have hβ₀ : 0 < β₀ := by norm_num
  have hβ₀1 : β₀ ≤ 1 := by norm_num
  let M_u2_ap : ℝ :=
    (3 : ℝ) * M_ap + M_ap * ((Metric.diam Ω).toNNReal ^ ((1 : ℝ) - β₀) : ℝ)
  have hMu2_ap_nn : 0 ≤ M_u2_ap := by positivity
  obtain ⟨KG_ap, hKGap_nn, hKGap⟩ := hG_bdd hlam_ap hlamLam_ap hM_ap.le
  obtain ⟨_, _, C_cz_ap, _, _, _, hCcz_ap_pos, _, _, hCZ_ap, _⟩ :=
    PaperLib.PDE.linearizedCofactor_dirichlet_w2p_existsUnique hΩ_c11 hs_gt1 hs_top hβ₀
      hlam_ap hMu2_ap_nn
  let M_w_ap : ℝ := C_cz_ap * (KG_ap + (‖oneW‖ + ‖ψW‖))
  refine ⟨M_w_ap, by positivity, fun t ht v wW hv_conv hv_det hv_c3 hw_tr hw_pde ↦ ?_⟩
  have hloc := localCkHolder_of_contDiffOn_succ_bound (k := 2) (γ := β₀) (B := M_ap.toNNReal)
    hΩ.isOpen hΩ.convex hΩ.isBounded hβ₀1 v.contDiffOn fun r hr x hx ↦
      (hv_c3 r hr x hx).trans (Real.le_coe_toNNReal M_ap)
  obtain ⟨u₂, hu₂_eq, hu₂_norm⟩ :=
    exists_domainCkHolder_of_localCkHolder hΩ.isOpen hΩ.convex hβ₀ hloc
  have hu₂_norm' : ‖u₂‖ ≤ M_u2_ap := by
    refine hu₂_norm.trans (le_of_eq ?_)
    rw [NNReal.coe_mul, Real.coe_toNNReal M_ap hM_ap.le]
    dsimp only [M_u2_ap]; push_cast; ring
  have hu₂_ev : ∀ x ∈ Ω, u₂.toAmbientFun =ᶠ[𝓝 x] v.toAmbientFun := fun x hx ↦
    Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
      rw [u₂.toAmbientFun_of_mem (subset_closure hy), DomainCkHolderSpace.toFun_eq_coe,
        hu₂_eq y hy]
  have hu₂_conv : ConvexOn ℝ Ω u₂.toAmbientFun :=
    hv_conv.congr fun x hx ↦ ((hu₂_ev x hx).self_of_nhds).symm
  have hu₂_hess : ∀ x ∈ Ω, mongeAmpereHessian u₂.toAmbientFun x =
      mongeAmpereHessian v.toAmbientFun x := fun x hx ↦ by
    ext i j
    rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, (hu₂_ev x hx).fderiv.fderiv_eq]
  have hu₂_det : ∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u₂.toAmbientFun x := fun x hx ↦ by
    rw [← det_mongeAmpereHessian, hu₂_hess x hx, det_mongeAmpereHessian]
    exact (hv_det x hx).1
  obtain ⟨hG_mem, hG_eLp⟩ :=
    hKGap v.toAmbientFun v.continuousOn_closure v.contDiffOn hv_conv hv_c3 hv_det
  let G_lp : Lp ℝ s (volume.restrict Ω) := hG_mem.toLp (G v.toAmbientFun)
  have hGlp_norm : ‖G_lp‖ ≤ KG_ap := by
    rw [Lp.norm_def, eLpNorm_congr_ae hG_mem.coeFn_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hG_eLp).trans_eq
      (ENNReal.toReal_ofReal hKGap_nn)
  let f_t : Lp ℝ s (volume.restrict Ω) := t • G_lp
  let g_b : Wkp volume Omega s 2 := (1 - t) • oneW + t • ψW
  have hft_norm : ‖f_t‖ ≤ KG_ap := by
    dsimp only [f_t]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans (by simpa using hGlp_norm)
  have hgb_norm : ‖g_b‖ ≤ ‖oneW‖ + ‖ψW‖ := by
    calc ‖(1 - t) • oneW + t • ψW‖
        ≤ ‖(1 - t) • oneW‖ + ‖t • ψW‖ := norm_add_le _ _
      _ = (1 - t) * ‖oneW‖ + t * ‖ψW‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_nonneg ht.1]
      _ ≤ 1 * ‖oneW‖ + 1 * ‖ψW‖ := add_le_add
          (mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))
      _ = ‖oneW‖ + ‖ψW‖ := by ring
  have hw_pde_u₂ : strongNonDivergenceOp (mongeAmpereCofactor u₂.toAmbientFun) 0 0 wW
      =ᵐ[volume.restrict Ω] (f_t : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet, hw_pde, Lp.coeFn_smul t G_lp,
      hG_mem.coeFn_toLp] with x hx h1 h2 h3
    rw [strongNonDivergenceOp_apply] at h1 ⊢
    rw [mongeAmpereCofactor_def, hu₂_hess x hx, ← mongeAmpereCofactor_def, h1, h2,
      Pi.smul_apply, smul_eq_mul, h3]
  have hbound := (hCZ_ap u₂ f_t g_b hu₂_conv hu₂_norm' hu₂_det).2 wW hw_tr hw_pde_u₂
  exact hbound.trans (mul_le_mul_of_nonneg_left (add_le_add hft_norm hgb_norm) hCcz_ap_pos.le)

end BaseAndApriori

/-! ## Section 3: Main Leray–Schauder Continuation Theorem (`W^{4,s}`, `s > n`) -/

section ContinuationProof

private lemma comp_cont_of_lip_sb {E : Type*} [NormedAddCommGroup E]
    (compWkp : E → E) (C_lip : ℝ) (hClip_nn : 0 ≤ C_lip)
    (hcomp_lip : ∀ u v,
      ‖compWkp u - compWkp v‖ ≤ C_lip * (1 + ‖u‖ + ‖v‖ + ‖u‖ ^ 2) * ‖u - v‖) :
    Continuous compWkp := by
  rw [continuous_iff_seqContinuous]
  intro seq a hlim
  rw [Metric.tendsto_atTop]
  intro ε hε
  let L_a : ℝ := max (C_lip * (1 + (‖a‖ + 1) + ‖a‖ + (‖a‖ + 1) ^ 2)) 1
  have hLa_pos : 0 < L_a := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hlim 1 zero_lt_one
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hlim (ε / (2 * L_a)) (by positivity)
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hdk1 : ‖seq k - a‖ < 1 := by
    simpa [dist_eq_norm] using hN₁ k ((le_max_left N₁ N₂).trans hk)
  have hk_norm : ‖seq k‖ ≤ ‖a‖ + 1 := by
    have h := norm_add_le (seq k - a) a
    simp only [sub_add_cancel] at h
    linarith
  have hdk2 : ‖seq k - a‖ < ε / (2 * L_a) := by
    simpa [dist_eq_norm] using hN₂ k ((le_max_right N₁ N₂).trans hk)
  rw [dist_eq_norm]
  calc ‖compWkp (seq k) - compWkp a‖
      ≤ C_lip * (1 + ‖seq k‖ + ‖a‖ + ‖seq k‖ ^ 2) * ‖seq k - a‖ :=
        hcomp_lip (seq k) a
    _ ≤ L_a * ‖seq k - a‖ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg a, norm_nonneg (seq k)])
          hClip_nn).trans (le_max_left _ _)) (norm_nonneg _)
    _ < L_a * (ε / (2 * L_a)) := mul_lt_mul_of_pos_left hdk2 hLa_pos
    _ = ε / 2 := by field_simp [hLa_pos.ne']
    _ < ε := half_lt_self hε

private lemma fix_upgrade_sb {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : ((m + 1 : ℕ) : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {φ ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {lam_ap Lam_ap M_ap : ℝ} (hlam_ap : 0 < lam_ap)
    {γ : ℝ≥0} {v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ}
    {uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4}
    {wW oneW ψW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2}
    (M_hol :
      Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 →L[ℝ] HolderSpace (1 / 2 : ℝ≥0) (closure Ω) ℝ)
    (hMhol_ae : ∀ w : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2,
      ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, M_hol w ⟨x, subset_closure hx⟩ =
        (Wkp.value 2 w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)
    (hMone_eq : ∀ z : closure Ω, M_hol oneW z = 1)
    (hMψ_eq : ∀ z : closure Ω, M_hol ψW z = ψ z.1)
    (G : (EuclideanSpace ℝ (Fin (m + 1)) → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (hApriori : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      (w : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 3 u Ω → ConvexOn ℝ Ω u →
      (∃ uW' : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4,
        (Wkp.value 4 uW' : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω] u) →
      (∃ c C : ℝ, 0 < c ∧
        ∀ x ∈ Ω, c ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ C) →
      EqOn u φ (frontier Ω) →
      (Wkp.value 2 w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
        (fun x ↦ (mongeAmpereDet u x)⁻¹) →
      (∀ z ∈ frontier Ω, Tendsto (fun x ↦ (mongeAmpereDet u x)⁻¹)
        (nhdsWithin z Ω) (𝓝 ((1 - t) + t * ψ z))) →
      strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 w =ᵐ[volume.restrict Ω]
        (fun x ↦ t * G u x) →
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam_ap) ∧
        (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ M_ap))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hv_conv : ConvexOn ℝ Ω v.toAmbientFun)
    (hv_bdry : ∀ z (hz : z ∈ frontier Ω), v ⟨z, frontier_subset_closure hz⟩ = φ z)
    (hv_det : ∀ x (hx : x ∈ Ω),
      mongeAmpereDet v.toAmbientFun x = (M_hol wW ⟨x, subset_closure hx⟩)⁻¹)
    (hv_det_cl : ∀ z : closure Ω,
      lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).det ∧
        (hessMatrix3 hΩ.isOpen v z).det ≤ 2 * Lam_ap)
    (huW_ae : (Wkp.value 4 uW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
      v.toAmbientFun)
    (hw_tr : HasZeroDirichletTrace (wW - ((1 - t) • oneW + t • ψW)))
    (hw_pde : strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 wW
      =ᵐ[volume.restrict Ω] (fun x ↦ t * G v.toAmbientFun x)) :
    EqOn v.toAmbientFun φ (frontier Ω) ∧
    (Wkp.value 2 wW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
      (fun x ↦ (mongeAmpereDet v.toAmbientFun x)⁻¹) ∧
    (∀ z ∈ frontier Ω, Tendsto (fun x ↦ (mongeAmpereDet v.toAmbientFun x)⁻¹)
      (nhdsWithin z Ω) (𝓝 ((1 - t) + t * ψ z))) ∧
    (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet v.toAmbientFun x ∧
      mongeAmpereDet v.toAmbientFun x ≤ Lam_ap) ∧
    (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j v.toAmbientFun x‖ ≤ M_ap) ∧
    (∀ z : closure Ω, 1 / Lam_ap ≤ M_hol wW z ∧ M_hol wW z ≤ 1 / lam_ap) := by
  have hv_bdry' : EqOn v.toAmbientFun φ (frontier Ω) := fun z hz ↦ by
    rw [v.toAmbientFun_of_mem (frontier_subset_closure hz), DomainCkHolderSpace.toFun_eq_coe,
      hv_bdry z hz]
  have hw_ae_det : (Wkp.value 2 wW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      =ᵐ[volume.restrict Ω] (fun x ↦ (mongeAmpereDet v.toAmbientFun x)⁻¹) := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet,
      ae_restrict_of_ae (hMhol_ae wW)] with x hx hMx
    rw [hv_det x hx, inv_inv, hMx hx]
  have hv_tend_bdry : ∀ z ∈ frontier Ω,
      Tendsto (fun x ↦ (mongeAmpereDet v.toAmbientFun x)⁻¹)
        (nhdsWithin z Ω) (𝓝 ((1 - t) + t * ψ z)) := by
    intro z hz
    have hdiff_zero : M_hol (wW - ((1 - t) • oneW + t • ψW))
        ⟨z, frontier_subset_closure hz⟩ = 0 :=
      wkp_holderEmbeddingL_eq_zero_frontier_sb (Nat.succ_pos m) hΩ.isOpen hΩ.isBounded
        hΩ.convex hs hs_top M_hol hMhol_ae hw_tr z hz
    have hMw_z : M_hol wW ⟨z, frontier_subset_closure hz⟩ = (1 - t) + t * ψ z := by
      have hev : (M_hol (wW - ((1 - t) • oneW + t • ψW))) ⟨z, frontier_subset_closure hz⟩ =
          (M_hol wW - ((1 - t) • M_hol oneW + t • M_hol ψW))
            ⟨z, frontier_subset_closure hz⟩ := by
        rw [M_hol.map_sub, map_add, map_smul, map_smul]
      rw [hdiff_zero, HolderSpace.sub_apply, eq_comm, sub_eq_zero, HolderSpace.add_apply,
        HolderSpace.smul_apply, HolderSpace.smul_apply, smul_eq_mul, smul_eq_mul,
        hMone_eq, hMψ_eq, mul_one] at hev
      exact hev
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hdel⟩ :=
      Metric.tendsto_nhds_nhds.1 ((M_hol wW).continuous.tendsto ⟨z, frontier_subset_closure hz⟩)
        ε hε
    refine ⟨δ, hδ, fun {x} _ hxdist ↦ ?_⟩
    rw [hv_det x ‹_›, inv_inv, ← hMw_z]
    exact hdel hxdist
  have hap := hApriori t ht v.toAmbientFun wW
    v.continuousOn_closure v.contDiffOn hv_conv ⟨uW, huW_ae⟩
    ⟨lam_ap / 2, 2 * Lam_ap, half_pos hlam_ap, fun x hx ↦ by
      have hd := hv_det_cl ⟨x, subset_closure hx⟩
      rwa [hessMatrix3_eq_mongeAmpereHessian hΩ.isOpen _ hx, det_mongeAmpereHessian] at hd⟩
    hv_bdry' hw_ae_det hv_tend_bdry hw_pde
  have hM_ap_bnd : ∀ z : closure Ω, 1 / Lam_ap ≤ M_hol wW z ∧ M_hol wW z ≤ 1 / lam_ap := by
    have h_int : ∀ x (hx : x ∈ Ω),
        1 / Lam_ap ≤ M_hol wW ⟨x, subset_closure hx⟩ ∧
          M_hol wW ⟨x, subset_closure hx⟩ ≤ 1 / lam_ap := fun x hx ↦ by
      have hd := hap.1 x hx
      have hMx_eq : M_hol wW ⟨x, subset_closure hx⟩ = (mongeAmpereDet v.toAmbientFun x)⁻¹ := by
        rw [hv_det x hx, inv_inv]
      rw [hMx_eq, one_div, one_div]
      exact ⟨inv_anti₀ (hlam_ap.trans_le hd.1) hd.2, inv_anti₀ hlam_ap hd.1⟩
    have hcont : Continuous (fun z : closure Ω ↦ M_hol wW z) := (M_hol wW).continuous
    have hmem : ∀ z : closure Ω, z ∈ closure {y : closure Ω | y.1 ∈ Ω} := fun z ↦ by
      rw [(dense_open_in_closure Ω).closure_eq]; exact mem_univ z
    exact fun z ↦ ⟨closure_minimal (fun y hy ↦ (h_int y.1 hy).1)
      (isClosed_le continuous_const hcont) (hmem z),
      closure_minimal (fun y hy ↦ (h_int y.1 hy).2)
        (isClosed_le hcont continuous_const) (hmem z)⟩
  exact ⟨hv_bdry', hw_ae_det, hv_tend_bdry, hap.1, hap.2, hM_ap_bnd⟩

private lemma t_cpt_sb {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] {γ : ℝ≥0} {R_v lam_H_box lam_ap Lam_ap : ℝ}
    {K_MA : Set (DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ)} (hKMA_cpt : IsCompact K_MA)
    (S_w : ℝ → DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ → Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2)
    (hS_w_cont : ∀ {t_s : ℕ → ℝ} {v_s : ℕ → DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ}
      {t₀ : ℝ} {v₀ : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ},
      (∀ k, t_s k ∈ Icc (0 : ℝ) 1 ∧ ‖v_s k‖ ≤ R_v ∧
        (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
          lam_H_box / 2 ≤ (hessMatrix3 hΩ.isOpen (v_s k) z).toQuadraticForm' ξ) ∧
        (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen (v_s k) z).det ∧
          (hessMatrix3 hΩ.isOpen (v_s k) z).det ≤ 2 * Lam_ap)) →
      t₀ ∈ Icc (0 : ℝ) 1 → ‖v₀‖ ≤ R_v →
      (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
        lam_H_box / 2 ≤ (hessMatrix3 hΩ.isOpen v₀ z).toQuadraticForm' ξ) →
      (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v₀ z).det ∧
        (hessMatrix3 hΩ.isOpen v₀ z).det ≤ 2 * Lam_ap) →
      Tendsto t_s atTop (𝓝 t₀) → Tendsto v_s atTop (𝓝 v₀) →
      Tendsto (fun k ↦ S_w (t_s k) (v_s k)) atTop (𝓝 (S_w t₀ v₀)))
    {U_open : Set (Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2)}
    {T : ℝ → Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 → Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2}
    {F : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 → DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ}
    (hTF : ∀ t wW, T t wW = S_w t (F wW))
    (hF_box : ∀ wW ∈ closure U_open,
      F wW ∈ K_MA ∧ ‖F wW‖ ≤ R_v ∧
      (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
        lam_H_box / 2 ≤ (hessMatrix3 hΩ.isOpen (F wW) z).toQuadraticForm' ξ) ∧
      (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen (F wW) z).det ∧
        (hessMatrix3 hΩ.isOpen (F wW) z).det ≤ 2 * Lam_ap)) :
    IsCompact (closure ((Function.uncurry T) '' (Icc (0 : ℝ) 1 ×ˢ closure U_open))) := by
  let K_v : Set (DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ) :=
    K_MA ∩ {v | ‖v‖ ≤ R_v ∧
      (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
        lam_H_box / 2 ≤ (hessMatrix3 hΩ.isOpen v z).toQuadraticForm' ξ) ∧
      (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).det ∧
        (hessMatrix3 hΩ.isOpen v z).det ≤ 2 * Lam_ap)}
  have hKv_closed : IsClosed {v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ | ‖v‖ ≤ R_v ∧
      (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
        lam_H_box / 2 ≤ (hessMatrix3 hΩ.isOpen v z).toQuadraticForm' ξ) ∧
      (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).det ∧
        (hessMatrix3 hΩ.isOpen v z).det ≤ 2 * Lam_ap)} := by
    have heq : {v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ | ‖v‖ ≤ R_v ∧
        (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
          lam_H_box / 2 ≤ (hessMatrix3 hΩ.isOpen v z).toQuadraticForm' ξ) ∧
        (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).det ∧
          (hessMatrix3 hΩ.isOpen v z).det ≤ 2 * Lam_ap)} =
        ({v | ‖v‖ ≤ R_v} ∩ {v | ∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))),
          ‖ξ‖ = 1 → lam_H_box / 2 ≤ (hessMatrix3 hΩ.isOpen v z).toQuadraticForm' ξ}) ∩
        ({v | ∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).det} ∩
          {v | ∀ z : closure Ω, (hessMatrix3 hΩ.isOpen v z).det ≤ 2 * Lam_ap}) := by
      ext v
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun z ↦ (h3 z).1, fun z ↦ (h3 z).2⟩,
        fun ⟨⟨h1, h2⟩, h3a, h3b⟩ ↦ ⟨h1, h2, fun z ↦ ⟨h3a z, h3b z⟩⟩⟩
    rw [heq]
    exact ((isClosed_Iic.preimage continuous_norm).inter
      (isClosed_hessMatrix3_quad_ge hΩ.isOpen (lam_H_box / 2))).inter
      ((isClosed_hessMatrix3_det_ge hΩ.isOpen (lam_ap / 2)).inter
        (isClosed_hessMatrix3_det_le hΩ.isOpen (2 * Lam_ap)))
  have hSw_cont_on : ContinuousOn (Function.uncurry S_w) (Icc (0 : ℝ) 1 ×ˢ K_v) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro seq a hlim
    have hval : Tendsto (fun k ↦ (seq k).1) atTop (𝓝 a.1) := tendsto_subtype_rng.1 hlim
    exact hS_w_cont
      (fun k ↦ ⟨(seq k).2.1, (seq k).2.2.2.1, (seq k).2.2.2.2.1, (seq k).2.2.2.2.2⟩)
      a.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2
      (continuous_fst.continuousAt.tendsto.comp hval)
      (continuous_snd.continuousAt.tendsto.comp hval)
  have himg_cpt : IsCompact ((Function.uncurry S_w) '' (Icc (0 : ℝ) 1 ×ˢ K_v)) :=
    (isCompact_Icc.prod (hKMA_cpt.inter_right hKv_closed)).image_of_continuousOn hSw_cont_on
  have hsub : (Function.uncurry T) '' (Icc (0 : ℝ) 1 ×ˢ closure U_open) ⊆
      (Function.uncurry S_w) '' (Icc (0 : ℝ) 1 ×ˢ K_v) := by
    rintro _ ⟨⟨t, wW⟩, ⟨ht, hwW⟩, rfl⟩
    obtain ⟨hK, hn, hq, hd⟩ := hF_box wW hwW
    exact ⟨(t, F wW), ⟨ht, hK, hn, hq, hd⟩, (hTF t wW).symm⟩
  exact himg_cpt.of_isClosed_subset isClosed_closure (closure_minimal hsub himg_cpt.isClosed)

private lemma hess_box_bounds_sb {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {γ : ℝ≥0} {lam_ap Lam_ap R_v : ℝ} (hlam_ap : 0 < lam_ap) (hLam_ap : 0 < Lam_ap)
    {v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ} {f : closure Ω → ℝ}
    (hf_bnd : ∀ z : closure Ω, 1 / (2 * Lam_ap) ≤ f z ∧ f z ≤ 2 / lam_ap)
    (hv_norm : ‖v‖ ≤ R_v) (hv_conv : ConvexOn ℝ Ω v.toAmbientFun)
    (hv_det : ∀ x (hx : x ∈ Ω), mongeAmpereDet v.toAmbientFun x = (f ⟨x, subset_closure hx⟩)⁻¹) :
    let M_box_v : ℝ := max R_v (max (lam_ap / 2) 1)
    let lam_H_box : ℝ := (lam_ap / 2) / M_box_v ^ m
    (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
      lam_H_box / 2 ≤ (hessMatrix3 hΩ.isOpen v z).toQuadraticForm' ξ) ∧
    (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).det ∧
      (hessMatrix3 hΩ.isOpen v z).det ≤ 2 * Lam_ap) := by
  let M_box_v : ℝ := max R_v (max (lam_ap / 2) 1)
  have hMbox_ge1 : 1 ≤ M_box_v := le_trans (le_max_right _ _) (le_max_right _ _)
  have hMbox_pos : 0 < M_box_v := lt_of_lt_of_le zero_lt_one hMbox_ge1
  have hv_det_cl : ∀ z : closure Ω,
      lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).det ∧
        (hessMatrix3 hΩ.isOpen v z).det ≤ 2 * Lam_ap := by
    refine hessMatrix3_det_bounds_of_interior hΩ.isOpen v fun x hx ↦ ?_
    rw [hv_det x hx]
    obtain ⟨hlo, hhi⟩ := hf_bnd ⟨x, subset_closure hx⟩
    have ha_cl : 0 < 1 / (2 * Lam_ap) := by positivity
    have hpos : 0 < f ⟨x, subset_closure hx⟩ := lt_of_lt_of_le ha_cl hlo
    refine ⟨?_, ?_⟩
    · simpa [inv_div] using inv_anti₀ hpos hhi
    · simpa [inv_div] using inv_anti₀ ha_cl hlo
  have hlam_box_pow : lam_ap / 2 ≤ M_box_v ^ (m + 1) :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans
      (le_self_pow₀ hMbox_ge1 (Nat.succ_ne_zero m))
  have hell := (uniformlyEllipticOn_hessian_and_cofactor_of_bounds hΩ.dim_pos
    (half_pos hlam_ap) hMbox_pos hlam_box_pow
    (fun x hx ↦ mongeAmpereHessian_posSemidef_of_convexOn hΩ.isOpen hv_conv
      (v.contDiffOn.of_le (by norm_num)) hx)
    (fun x hx ↦ by
      have hd := (hv_det_cl ⟨x, subset_closure hx⟩).1
      rwa [hessMatrix3_eq_mongeAmpereHessian hΩ.isOpen _ hx, det_mongeAmpereHessian] at hd)
    (fun x hx ↦ (v.norm_iteratedFDeriv_apply_le (i := 2) (by omega) hx).trans
      (hv_norm.trans (le_max_left _ _)))).1
  refine ⟨fun z ξ hξ ↦ ?_, hv_det_cl⟩
  have hq := hessMatrix3_quad_lower_of_interior hΩ.isOpen v
    (by simpa only [Nat.add_sub_cancel] using hell) z ξ hξ
  dsimp only
  exact (half_le_self (by positivity)).trans hq

private lemma w4s_final_solution_sb {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (_hs : ((m + 1 : ℕ) : ℝ≥0∞) < s) (_hs_top : s ≠ ⊤)
    {φ ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {lam_ap Lam_ap M_ap a_cl b_cl : ℝ}
    (hlam_ap : 0 < lam_ap) (_hlamLam_ap : lam_ap ≤ Lam_ap) (_hM_ap : 0 < M_ap)
    (_ha_cl : 0 < a_cl) (_hab_cl : a_cl ≤ b_cl)
    {γ : ℝ≥0} (v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
    (uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4) (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2)
    (M_hol : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 →L[ℝ] HolderSpace (1 / 2 : ℝ≥0) (closure Ω) ℝ)
    (_hMhol_ae : ∀ w : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2,
      ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, M_hol w ⟨x, subset_closure hx⟩ =
        (Wkp.value 2 w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)
    (_hw_bnd : ∀ z : closure Ω, a_cl ≤ M_hol wW z ∧ M_hol wW z ≤ b_cl)
    (_hv_det : ∀ x (hx : x ∈ Ω),
      mongeAmpereDet v.toAmbientFun x = (M_hol wW ⟨x, subset_closure hx⟩)⁻¹)
    (G : (EuclideanSpace ℝ (Fin (m + 1)) → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (_hG_bdd : ∀ {δ₁ δ₂ R : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → 0 ≤ R →
      ∃ KG : ℝ, 0 ≤ KG ∧
        ∀ u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
          ContinuousOn u (closure Ω) → ContDiffOn ℝ 3 u Ω → ConvexOn ℝ Ω u →
          (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ R) →
          (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ δ₂) →
          MemLp (G u) s (volume.restrict Ω) ∧
            eLpNorm (G u) s (volume.restrict Ω) ≤ ENNReal.ofReal KG)
    (hv_conv : ConvexOn ℝ Ω v.toAmbientFun)
    (huW_ae : (Wkp.value 4 uW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
      v.toAmbientFun)
    (hv_bdry : EqOn v.toAmbientFun φ (frontier Ω))
    (hw_ae : (Wkp.value 2 wW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
      (fun x ↦ (mongeAmpereDet v.toAmbientFun x)⁻¹))
    (hv_tend : ∀ z ∈ frontier Ω, Tendsto (fun x ↦ (mongeAmpereDet v.toAmbientFun x)⁻¹)
      (nhdsWithin z Ω) (𝓝 ((1 - (1 : ℝ)) + 1 * ψ z)))
    (hw_pde : strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 wW
      =ᵐ[volume.restrict Ω] (fun x ↦ (1 : ℝ) * G v.toAmbientFun x))
    (hap_det : ∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet v.toAmbientFun x ∧
      mongeAmpereDet v.toAmbientFun x ≤ Lam_ap)
    (hap_c3 : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j v.toAmbientFun x‖ ≤ M_ap) :
    ∃ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      (uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4)
      (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
      ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 3 u Ω ∧ ConvexOn ℝ Ω u ∧
      (Wkp.value 4 uW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω] u ∧
      (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ M_ap) ∧
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam_ap) ∧
      EqOn u φ (frontier Ω) ∧
      (Wkp.value 2 wW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
        (fun x ↦ (mongeAmpereDet u x)⁻¹) ∧
      (∀ z ∈ frontier Ω, Tendsto (fun x ↦ (mongeAmpereDet u x)⁻¹)
        (nhdsWithin z Ω) (𝓝 (ψ z))) ∧
      strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω] G u ∧
      (∀ η : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
        ∫ x in Ω, ⟪(mongeAmpereCofactor u x).toEuclideanLin
          (∇ (fun y ↦ (mongeAmpereDet u y)⁻¹) x), ∇ η x⟫_ℝ = - ∫ x in Ω, G u x * η x) := by
  let u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := v.toAmbientFun
  have hv_tend_1 : ∀ z ∈ frontier Ω,
      Tendsto (fun x ↦ (mongeAmpereDet u x)⁻¹) (nhdsWithin z Ω) (𝓝 (ψ z)) :=
    fun z hz ↦ by simpa only [sub_self, zero_add, one_mul] using hv_tend z hz
  have hw_pde_1 : strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW
      =ᵐ[volume.restrict Ω] G u := by
    filter_upwards [hw_pde] with x hx
    change strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW x = 1 * G u x at hx
    rwa [one_mul] at hx
  have hdet_pos : ∀ x ∈ Ω, 0 < mongeAmpereDet u x := fun x hx ↦ hlam_ap.trans_le (hap_det x hx).1
  have hweak : ∀ η : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
      ∫ x in Ω, ⟪(mongeAmpereCofactor u x).toEuclideanLin
        (∇ (fun y ↦ (mongeAmpereDet u y)⁻¹) x), ∇ η x⟫_ℝ = - ∫ x in Ω, G u x * η x :=
    fun η hη hη_supp hη_sub ↦
      weak_div_identity_of_strong_pde_det_inv hΩ.isOpen v.contDiffOn hdet_pos wW hw_ae
        hw_pde_1 η (hη.of_le (by norm_num)) hη_supp hη_sub
  exact ⟨u, uW, wW, v.continuousOn_closure, v.contDiffOn, hv_conv, huW_ae, hap_c3, hap_det,
    hv_bdry, hw_ae, hv_tend_1, hw_pde_1, hweak⟩

private lemma isOpen_u_box_sb {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩo : IsOpen Ω) (hΩ_cpt : IsCompact (closure Ω))
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (R_w_open a_cl b_cl : ℝ)
    (M_hol : Wkp volume ⟨Ω, hΩo⟩ s 2 →L[ℝ] HolderSpace (1 / 2 : ℝ≥0) (closure Ω) ℝ) :
    IsOpen {wW : Wkp volume ⟨Ω, hΩo⟩ s 2 |
      ‖wW‖ < R_w_open ∧ ∀ z : closure Ω, a_cl < M_hol wW z ∧ M_hol wW z < b_cl} := by
  let S₁ : Set (Wkp volume ⟨Ω, hΩo⟩ s 2) := {wW | ‖wW‖ < R_w_open}
  let S₂ : Set (Wkp volume ⟨Ω, hΩo⟩ s 2) := M_hol ⁻¹'
    {f : HolderSpace (1 / 2 : ℝ≥0) (closure Ω) ℝ | ∀ z : closure Ω, a_cl < f z}
  let S₃ : Set (Wkp volume ⟨Ω, hΩo⟩ s 2) := M_hol ⁻¹'
    {f : HolderSpace (1 / 2 : ℝ≥0) (closure Ω) ℝ | ∀ z : closure Ω, f z < b_cl}
  have heq : {wW : Wkp volume ⟨Ω, hΩo⟩ s 2 |
      ‖wW‖ < R_w_open ∧ ∀ z : closure Ω, a_cl < M_hol wW z ∧ M_hol wW z < b_cl} =
      S₁ ∩ S₂ ∩ S₃ := by
    ext wW; simp only [S₁, S₂, S₃, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun z ↦ (h2 z).1⟩, fun z ↦ (h2 z).2⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun z ↦ ⟨h2 z, h3 z⟩⟩⟩
  rw [heq]
  exact ((isOpen_Iio.preimage continuous_norm).inter
    ((isOpen_holderSpace_eval_gt_sb hΩ_cpt a_cl).preimage M_hol.continuous)).inter
    ((isOpen_holderSpace_eval_lt_sb hΩ_cpt b_cl).preimage M_hol.continuous)

private lemma isClosed_kw_box_sb {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩo : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (R_w_open a_cl b_cl : ℝ)
    (M_hol : Wkp volume ⟨Ω, hΩo⟩ s 2 →L[ℝ] HolderSpace (1 / 2 : ℝ≥0) (closure Ω) ℝ) :
    IsClosed {wW : Wkp volume ⟨Ω, hΩo⟩ s 2 |
      ‖wW‖ ≤ R_w_open ∧ ∀ z : closure Ω, a_cl ≤ M_hol wW z ∧ M_hol wW z ≤ b_cl} := by
  let S₁ : Set (Wkp volume ⟨Ω, hΩo⟩ s 2) := {wW | ‖wW‖ ≤ R_w_open}
  let S₂ : Set (Wkp volume ⟨Ω, hΩo⟩ s 2) := M_hol ⁻¹'
    {f : HolderSpace (1 / 2 : ℝ≥0) (closure Ω) ℝ | ∀ z : closure Ω, a_cl ≤ f z}
  let S₃ : Set (Wkp volume ⟨Ω, hΩo⟩ s 2) := M_hol ⁻¹'
    {f : HolderSpace (1 / 2 : ℝ≥0) (closure Ω) ℝ | ∀ z : closure Ω, f z ≤ b_cl}
  have heq : {wW : Wkp volume ⟨Ω, hΩo⟩ s 2 |
      ‖wW‖ ≤ R_w_open ∧ ∀ z : closure Ω, a_cl ≤ M_hol wW z ∧ M_hol wW z ≤ b_cl} =
      S₁ ∩ S₂ ∩ S₃ := by
    ext wW; simp only [S₁, S₂, S₃, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun z ↦ (h2 z).1⟩, fun z ↦ (h2 z).2⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun z ↦ ⟨h2 z, h3 z⟩⟩⟩
  rw [heq]
  exact ((isClosed_Iic.preimage continuous_norm).inter
    ((isClosed_holderSpace_eval_ge_sb a_cl).preimage M_hol.continuous)).inter
    ((isClosed_holderSpace_eval_le_sb b_cl).preimage M_hol.continuous)

private lemma comp_of_cl_sb {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩo : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] {lam_ap Lam_ap R_w_open C_comp : ℝ}
    (hlam_ap : 0 < lam_ap) (hLam_ap : 0 < Lam_ap) (hCcomp_nn : 0 ≤ C_comp)
    (M_hol : Wkp volume ⟨Ω, hΩo⟩ s 2 →L[ℝ] HolderSpace (1 / 2 : ℝ≥0) (closure Ω) ℝ)
    (compWkp : Wkp volume ⟨Ω, hΩo⟩ s 2 → Wkp volume ⟨Ω, hΩo⟩ s 2)
    (hMhol_ae : ∀ w : Wkp volume ⟨Ω, hΩo⟩ s 2,
      ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, M_hol w ⟨x, subset_closure hx⟩ =
        (Wkp.value 2 w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)
    (hcomp_ae : ∀ w : Wkp volume ⟨Ω, hΩo⟩ s 2,
      (Wkp.value 2 (compWkp w) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
        fun x ↦ smoothClamp (1 / (2 * Lam_ap)) (2 / lam_ap)
          ((Wkp.value 2 w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x))
    (hcomp_norm : ∀ w, ‖compWkp w‖ ≤ C_comp * (1 + ‖w‖ + ‖w‖ ^ 2))
    {wW : Wkp volume ⟨Ω, hΩo⟩ s 2}
    (hw_norm : ‖wW‖ ≤ R_w_open)
    (hw_bnd : ∀ z : closure Ω, 1 / (2 * Lam_ap) ≤ M_hol wW z ∧ M_hol wW z ≤ 2 / lam_ap) :
    ‖compWkp wW‖ ≤ C_comp * (1 + R_w_open + R_w_open ^ 2) ∧
    (∀ z : closure Ω, M_hol (compWkp wW) z = M_hol wW z) ∧
    (∀ z : closure Ω, 1 / (4 * Lam_ap) ≤ M_hol (compWkp wW) z ∧
      M_hol (compWkp wW) z ≤ 4 / lam_ap) := by
  have ha_cl : 0 < 1 / (2 * Lam_ap) := by positivity
  have hb_cl : 0 < 2 / lam_ap := by positivity
  have hcn : ‖compWkp wW‖ ≤ C_comp * (1 + R_w_open + R_w_open ^ 2) := (hcomp_norm wW).trans
    (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg wW]) hCcomp_nn)
  have hMeq : ∀ z : closure Ω, M_hol (compWkp wW) z = M_hol wW z := fun z ↦ by
    have hae : ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
        M_hol (compWkp wW) ⟨x, subset_closure hx⟩ = M_hol wW ⟨x, subset_closure hx⟩ := by
      filter_upwards [hMhol_ae (compWkp wW),
        (ae_restrict_iff' hΩo.measurableSet).mp (hcomp_ae wW), hMhol_ae wW]
        with x h1 h2 h3 hx
      rw [h1 hx, h2 hx, ← h3 hx]
      exact smoothClamp_eq_self ha_cl hb_cl (hw_bnd ⟨x, subset_closure hx⟩).1
        (hw_bnd ⟨x, subset_closure hx⟩).2
    exact congrFun (IsOpen.ext_closure_of_ae_eq hΩo (μ := volume)
      (M_hol (compWkp wW)).continuous (M_hol wW).continuous hae) z
  have h4a : 1 / (4 * Lam_ap) ≤ 1 / (2 * Lam_ap) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have h4b : 2 / lam_ap ≤ 4 / lam_ap := by
    rw [div_le_div_iff₀ hlam_ap hlam_ap]; linarith
  refine ⟨hcn, hMeq, fun z ↦ ?_⟩
  rw [hMeq z]
  exact ⟨h4a.trans (hw_bnd z).1, (hw_bnd z).2.trans h4b⟩

private lemma t_cont_sb {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩo : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] {γ : ℝ≥0}
    {R_w_comp lam_ap Lam_ap R_v lam_H_box : ℝ}
    (M_hol : Wkp volume ⟨Ω, hΩo⟩ s 2 →L[ℝ] HolderSpace (1 / 2 : ℝ≥0) (closure Ω) ℝ)
    (compWkp : Wkp volume ⟨Ω, hΩo⟩ s 2 → Wkp volume ⟨Ω, hΩo⟩ s 2)
    (hcomp_cont : Continuous compWkp)
    (S_MA : Wkp volume ⟨Ω, hΩo⟩ s 2 → DomainCkHolderSpace 3 γ ⟨Ω, hΩo⟩ ℝ)
    (hS_MA_cont : ∀ {w_s : ℕ → Wkp volume ⟨Ω, hΩo⟩ s 2} {w₀ : Wkp volume ⟨Ω, hΩo⟩ s 2},
      (∀ k, ‖w_s k‖ ≤ R_w_comp ∧
        (∀ z : closure Ω, 1 / (4 * Lam_ap) ≤ M_hol (w_s k) z ∧
          M_hol (w_s k) z ≤ 4 / lam_ap)) →
      ‖w₀‖ ≤ R_w_comp →
      (∀ z : closure Ω, 1 / (4 * Lam_ap) ≤ M_hol w₀ z ∧ M_hol w₀ z ≤ 4 / lam_ap) →
      Tendsto w_s atTop (𝓝 w₀) → Tendsto (fun k ↦ S_MA (w_s k)) atTop (𝓝 (S_MA w₀)))
    (S_w : ℝ → DomainCkHolderSpace 3 γ ⟨Ω, hΩo⟩ ℝ → Wkp volume ⟨Ω, hΩo⟩ s 2)
    (hS_w_cont : ∀ {t_s : ℕ → ℝ} {v_s : ℕ → DomainCkHolderSpace 3 γ ⟨Ω, hΩo⟩ ℝ}
      {t₀ : ℝ} {v₀ : DomainCkHolderSpace 3 γ ⟨Ω, hΩo⟩ ℝ},
      (∀ k, t_s k ∈ Icc (0 : ℝ) 1 ∧ ‖v_s k‖ ≤ R_v ∧
        (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
          lam_H_box / 2 ≤ (hessMatrix3 hΩo (v_s k) z).toQuadraticForm' ξ) ∧
        (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩo (v_s k) z).det ∧
          (hessMatrix3 hΩo (v_s k) z).det ≤ 2 * Lam_ap)) →
      t₀ ∈ Icc (0 : ℝ) 1 → ‖v₀‖ ≤ R_v →
      (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
        lam_H_box / 2 ≤ (hessMatrix3 hΩo v₀ z).toQuadraticForm' ξ) →
      (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩo v₀ z).det ∧
        (hessMatrix3 hΩo v₀ z).det ≤ 2 * Lam_ap) →
      Tendsto t_s atTop (𝓝 t₀) → Tendsto v_s atTop (𝓝 v₀) →
      Tendsto (fun k ↦ S_w (t_s k) (v_s k)) atTop (𝓝 (S_w t₀ v₀)))
    {U_open : Set (Wkp volume ⟨Ω, hΩo⟩ s 2)}
    (hcomp_cl : ∀ {wW}, wW ∈ closure U_open →
      ‖compWkp wW‖ ≤ R_w_comp ∧
      (∀ z : closure Ω, 1 / (4 * Lam_ap) ≤ M_hol (compWkp wW) z ∧
        M_hol (compWkp wW) z ≤ 4 / lam_ap))
    (hv_box_cl : ∀ {wW}, wW ∈ closure U_open →
      ‖S_MA (compWkp wW)‖ ≤ R_v ∧
      (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
        lam_H_box / 2 ≤ (hessMatrix3 hΩo (S_MA (compWkp wW)) z).toQuadraticForm' ξ) ∧
      (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩo (S_MA (compWkp wW)) z).det ∧
        (hessMatrix3 hΩo (S_MA (compWkp wW)) z).det ≤ 2 * Lam_ap)) :
    ContinuousOn (Function.uncurry fun t wW ↦ S_w t (S_MA (compWkp wW)))
      (Icc (0 : ℝ) 1 ×ˢ closure U_open) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro seq a hlim
  have hval : Tendsto (fun k ↦ (seq k).1) atTop (𝓝 a.1) := tendsto_subtype_rng.1 hlim
  have ht_tend : Tendsto (fun k ↦ (seq k).1.1) atTop (𝓝 a.1.1) :=
    continuous_fst.continuousAt.tendsto.comp hval
  have hw_tend : Tendsto (fun k ↦ (seq k).1.2) atTop (𝓝 a.1.2) :=
    continuous_snd.continuousAt.tendsto.comp hval
  have hcomp_tend : Tendsto (fun k ↦ compWkp (seq k).1.2) atTop (𝓝 (compWkp a.1.2)) :=
    (hcomp_cont.tendsto a.1.2).comp hw_tend
  have hv_tend : Tendsto (fun k ↦ S_MA (compWkp (seq k).1.2)) atTop
      (𝓝 (S_MA (compWkp a.1.2))) :=
    hS_MA_cont (fun k ↦ hcomp_cl (seq k).2.2) (hcomp_cl a.2.2).1 (hcomp_cl a.2.2).2 hcomp_tend
  exact hS_w_cont
    (fun k ↦ ⟨(seq k).2.1, (hv_box_cl (seq k).2.2).1,
      (hv_box_cl (seq k).2.2).2.1, (hv_box_cl (seq k).2.2).2.2⟩)
    a.2.1 (hv_box_cl a.2.2).1 (hv_box_cl a.2.2).2.1 (hv_box_cl a.2.2).2.2 ht_tend hv_tend

private lemma fix_upgrade_cl_sb {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : ((m + 1 : ℕ) : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {φ ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {lam_ap Lam_ap M_ap R_w_comp R_v lam_H_box : ℝ} (hlam_ap : 0 < lam_ap)
    {γ : ℝ≥0}
    (M_hol : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 →L[ℝ] HolderSpace (1 / 2 : ℝ≥0) (closure Ω) ℝ)
    (compWkp : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 → Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2)
    (S_MA : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 → DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
    (uW_of : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 → Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4)
    (S_w : ℝ → DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ → Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2)
    (oneW ψW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2)
    (hMhol_ae : ∀ w : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2,
      ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, M_hol w ⟨x, subset_closure hx⟩ =
        (Wkp.value 2 w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)
    (hMone_eq : ∀ z : closure Ω, M_hol oneW z = 1)
    (hMψ_eq : ∀ z : closure Ω, M_hol ψW z = ψ z.1)
    (G : (EuclideanSpace ℝ (Fin (m + 1)) → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (hApriori : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      (w : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 3 u Ω → ConvexOn ℝ Ω u →
      (∃ uW' : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4,
        (Wkp.value 4 uW' : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω] u) →
      (∃ c C : ℝ, 0 < c ∧
        ∀ x ∈ Ω, c ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ C) →
      EqOn u φ (frontier Ω) →
      (Wkp.value 2 w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
        (fun x ↦ (mongeAmpereDet u x)⁻¹) →
      (∀ z ∈ frontier Ω, Tendsto (fun x ↦ (mongeAmpereDet u x)⁻¹)
        (nhdsWithin z Ω) (𝓝 ((1 - t) + t * ψ z))) →
      strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 w =ᵐ[volume.restrict Ω]
        (fun x ↦ t * G u x) →
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam_ap) ∧
        (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ M_ap))
    {K_MA : Set (DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ)}
    (hS_MA : ∀ w : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2,
      ‖w‖ ≤ R_w_comp →
      (∀ z : closure Ω, 1 / (4 * Lam_ap) ≤ M_hol w z ∧ M_hol w z ≤ 4 / lam_ap) →
      S_MA w ∈ K_MA ∧ ConvexOn ℝ Ω (S_MA w).toAmbientFun ∧
      (∀ z (hz : z ∈ frontier Ω), S_MA w ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
      (∀ x (hx : x ∈ Ω), mongeAmpereDet (S_MA w).toAmbientFun x =
        (M_hol w ⟨x, subset_closure hx⟩)⁻¹) ∧
      (Wkp.value 4 (uW_of w) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
        (S_MA w).toAmbientFun)
    (hS_w : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ,
      ‖v‖ ≤ R_v →
      (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
        lam_H_box / 2 ≤ (hessMatrix3 hΩ.isOpen v z).toQuadraticForm' ξ) →
      (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).det ∧
        (hessMatrix3 hΩ.isOpen v z).det ≤ 2 * Lam_ap) →
      HasZeroDirichletTrace (S_w t v - ((1 - t) • oneW + t • ψW)) ∧
      strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 (S_w t v)
        =ᵐ[volume.restrict Ω] (fun x ↦ t * G v.toAmbientFun x) ∧
      (t = 0 → S_w t v = oneW))
    {U_open : Set (Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2)}
    (hcomp_cl : ∀ {wW}, wW ∈ closure U_open →
      ‖compWkp wW‖ ≤ R_w_comp ∧
      (∀ z : closure Ω, M_hol (compWkp wW) z = M_hol wW z) ∧
      (∀ z : closure Ω, 1 / (4 * Lam_ap) ≤ M_hol (compWkp wW) z ∧
        M_hol (compWkp wW) z ≤ 4 / lam_ap))
    (hv_box_cl : ∀ {wW}, wW ∈ closure U_open →
      S_MA (compWkp wW) ∈ K_MA ∧ ‖S_MA (compWkp wW)‖ ≤ R_v ∧
      (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
        lam_H_box / 2 ≤ (hessMatrix3 hΩ.isOpen (S_MA (compWkp wW)) z).toQuadraticForm' ξ) ∧
      (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen (S_MA (compWkp wW)) z).det ∧
        (hessMatrix3 hΩ.isOpen (S_MA (compWkp wW)) z).det ≤ 2 * Lam_ap))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2}
    (hwW : wW ∈ closure U_open) (hfix : S_w t (S_MA (compWkp wW)) = wW) :
    let v := S_MA (compWkp wW)
    let uW := uW_of (compWkp wW)
    ConvexOn ℝ Ω v.toAmbientFun ∧
    (Wkp.value 4 uW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω] v.toAmbientFun ∧
    EqOn v.toAmbientFun φ (frontier Ω) ∧
    (Wkp.value 2 wW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
      (fun x ↦ (mongeAmpereDet v.toAmbientFun x)⁻¹) ∧
    (∀ z ∈ frontier Ω, Tendsto (fun x ↦ (mongeAmpereDet v.toAmbientFun x)⁻¹)
      (nhdsWithin z Ω) (𝓝 ((1 - t) + t * ψ z))) ∧
    strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 wW
      =ᵐ[volume.restrict Ω] (fun x ↦ t * G v.toAmbientFun x) ∧
    (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet v.toAmbientFun x ∧
      mongeAmpereDet v.toAmbientFun x ≤ Lam_ap) ∧
    (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j v.toAmbientFun x‖ ≤ M_ap) ∧
    (∀ z : closure Ω, 1 / Lam_ap ≤ M_hol wW z ∧ M_hol wW z ≤ 1 / lam_ap) := by
  obtain ⟨hcn, hMeq, h4bnd⟩ := hcomp_cl hwW
  obtain ⟨_, hv_conv, hv_bdry, hv_det, huW_ae⟩ := hS_MA (compWkp wW) hcn h4bnd
  obtain ⟨_, hv_norm, hv_quad, hv_det_cl⟩ := hv_box_cl hwW
  obtain ⟨hw_tr, hw_pde, _⟩ := hS_w t ht (S_MA (compWkp wW)) hv_norm hv_quad hv_det_cl
  rw [hfix] at hw_tr hw_pde
  have hv_det' : ∀ x (hx : x ∈ Ω),
      mongeAmpereDet (S_MA (compWkp wW)).toAmbientFun x =
        (M_hol wW ⟨x, subset_closure hx⟩)⁻¹ := fun x hx ↦ by
    rw [hv_det x hx, hMeq ⟨x, subset_closure hx⟩]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fix_upgrade_sb hΩ hs hs_top hlam_ap M_hol hMhol_ae
    hMone_eq hMψ_eq G hApriori ht hv_conv hv_bdry hv_det' hv_det_cl huW_ae hw_tr hw_pde
  exact ⟨hv_conv, huW_ae, h1, h2, h3, hw_pde, h4, h5, h6⟩

private lemma t_bdry_sb {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] {lam_ap Lam_ap M_ap R_w_open M_w_ap R_v lam_H_box : ℝ}
    (hlam_ap : 0 < lam_ap) (hLam_ap : 0 < Lam_ap)
    {γ : ℝ≥0}
    (M_hol : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 →L[ℝ] HolderSpace (1 / 2 : ℝ≥0) (closure Ω) ℝ)
    (compWkp : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 → Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2)
    (S_MA : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 → DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
    (S_w : ℝ → DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ → Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2)
    (oneW ψW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2)
    (G : (EuclideanSpace ℝ (Fin (m + 1)) → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (hRw_eq : R_w_open = max M_w_ap ‖oneW‖ + 1)
    (hMw_ap : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
      (w : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
      ConvexOn ℝ Ω v.toAmbientFun →
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet v.toAmbientFun x ∧
        mongeAmpereDet v.toAmbientFun x ≤ Lam_ap) →
      (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j v.toAmbientFun x‖ ≤ M_ap) →
      HasZeroDirichletTrace (w - ((1 - t) • oneW + t • ψW)) →
      strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 w
        =ᵐ[volume.restrict Ω] (fun x ↦ t * G v.toAmbientFun x) →
      ‖w‖ ≤ M_w_ap)
    {K_MA : Set (DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ)}
    (hS_w : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ,
      ‖v‖ ≤ R_v →
      (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
        lam_H_box / 2 ≤ (hessMatrix3 hΩ.isOpen v z).toQuadraticForm' ξ) →
      (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).det ∧
        (hessMatrix3 hΩ.isOpen v z).det ≤ 2 * Lam_ap) →
      HasZeroDirichletTrace (S_w t v - ((1 - t) • oneW + t • ψW)) ∧
      strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 (S_w t v)
        =ᵐ[volume.restrict Ω] (fun x ↦ t * G v.toAmbientFun x) ∧
      (t = 0 → S_w t v = oneW))
    {U_open : Set (Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2)}
    (hU_def : U_open = {wW | ‖wW‖ < R_w_open ∧
      ∀ z : closure Ω, 1 / (2 * Lam_ap) < M_hol wW z ∧ M_hol wW z < 2 / lam_ap})
    (hU_open : IsOpen U_open)
    (hv_box_cl : ∀ {wW}, wW ∈ closure U_open →
      S_MA (compWkp wW) ∈ K_MA ∧ ‖S_MA (compWkp wW)‖ ≤ R_v ∧
      (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
        lam_H_box / 2 ≤ (hessMatrix3 hΩ.isOpen (S_MA (compWkp wW)) z).toQuadraticForm' ξ) ∧
      (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen (S_MA (compWkp wW)) z).det ∧
        (hessMatrix3 hΩ.isOpen (S_MA (compWkp wW)) z).det ≤ 2 * Lam_ap))
    (hfix_up : ∀ t ∈ Icc (0 : ℝ) 1, ∀ wW ∈ closure U_open, S_w t (S_MA (compWkp wW)) = wW →
      ConvexOn ℝ Ω (S_MA (compWkp wW)).toAmbientFun ∧
      strongNonDivergenceOp (mongeAmpereCofactor (S_MA (compWkp wW)).toAmbientFun) 0 0 wW
        =ᵐ[volume.restrict Ω] (fun x ↦ t * G (S_MA (compWkp wW)).toAmbientFun x) ∧
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet (S_MA (compWkp wW)).toAmbientFun x ∧
        mongeAmpereDet (S_MA (compWkp wW)).toAmbientFun x ≤ Lam_ap) ∧
      (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j (S_MA (compWkp wW)).toAmbientFun x‖ ≤ M_ap) ∧
      (∀ z : closure Ω, 1 / Lam_ap ≤ M_hol wW z ∧ M_hol wW z ≤ 1 / lam_ap)) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ wW ∈ frontier U_open, S_w t (S_MA (compWkp wW)) ≠ wW := by
  intro t ht wW hwW hfix
  have hwW_notU : wW ∉ U_open := by
    have h := hwW.2; rwa [hU_open.interior_eq] at h
  obtain ⟨hv_conv, hw_pde', hap_det, hap_c3, hM_ap_bnd⟩ := hfix_up t ht wW hwW.1 hfix
  obtain ⟨_, hv_norm, hv_quad, hv_det_cl⟩ := hv_box_cl hwW.1
  obtain ⟨hw_tr, _, _⟩ := hS_w t ht (S_MA (compWkp wW)) hv_norm hv_quad hv_det_cl
  rw [hfix] at hw_tr
  have hw_norm_ap : ‖wW‖ ≤ M_w_ap :=
    hMw_ap t ht (S_MA (compWkp wW)) wW hv_conv hap_det hap_c3 hw_tr hw_pde'
  have hwW_inU : wW ∈ U_open := by
    rw [hU_def]
    refine ⟨hw_norm_ap.trans_lt (by rw [hRw_eq]; exact (le_max_left _ _).trans_lt (lt_add_one _)),
      fun z ↦ ?_⟩
    have hz := hM_ap_bnd z
    have hlo : 1 / (2 * Lam_ap) < 1 / Lam_ap := by
      rw [div_lt_div_iff₀ (by positivity) hLam_ap]; linarith
    have hhi : 1 / lam_ap < 2 / lam_ap := by
      rw [div_lt_div_iff₀ hlam_ap hlam_ap]; linarith
    exact ⟨hlo.trans_le hz.1, hz.2.trans_lt hhi⟩
  exact hwW_notU hwW_inU

private lemma ls_box_solve_sb {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : ((m + 1 : ℕ) : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {φ ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {lam_ap Lam_ap M_ap : ℝ}
    (hlam_ap : 0 < lam_ap) (hlamLam_ap : lam_ap ≤ Lam_ap) (hM_ap : 0 < M_ap)
    (hLam_ap : 0 < Lam_ap) (hψ_cont : ContinuousOn ψ (closure Ω))
    (G : (EuclideanSpace ℝ (Fin (m + 1)) → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (hG_bdd : ∀ {δ₁ δ₂ R : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → 0 ≤ R →
      ∃ KG : ℝ, 0 ≤ KG ∧
        ∀ v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
          ContinuousOn v (closure Ω) → ContDiffOn ℝ 3 v Ω → ConvexOn ℝ Ω v →
          (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j v x‖ ≤ R) →
          (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet v x ∧ mongeAmpereDet v x ≤ δ₂) →
          MemLp (G v) s (volume.restrict Ω) ∧
            eLpNorm (G v) s (volume.restrict Ω) ≤ ENNReal.ofReal KG)
    (oneW ψW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2)
    (honeW_ae : (Wkp.value 2 oneW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      =ᵐ[volume.restrict Ω] fun _ ↦ 1)
    (hψW_ae : (Wkp.value 2 ψW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      =ᵐ[volume.restrict Ω] ψ)
    {M_w_ap R_w_open a_cl b_cl C_comp C_lip R_w_comp R_v lam_H_box : ℝ}
    (ha_cl : 0 < a_cl) (ha_lt_1 : a_cl < 1) (h1_lt_b : 1 < b_cl)
    (ha_def : a_cl = 1 / (2 * Lam_ap)) (hb_def : b_cl = 2 / lam_ap)
    (hRw_eq : R_w_open = max M_w_ap ‖oneW‖ + 1)
    (hCcomp_nn : 0 ≤ C_comp) (hClip_nn : 0 ≤ C_lip)
    (hRw_comp_eq : R_w_comp = C_comp * (1 + R_w_open + R_w_open ^ 2))
    (hlamH_def : lam_H_box = (lam_ap / 2) / (max R_v (max (lam_ap / 2) 1)) ^ m)
    (hMw_ap : ∀ t ∈ Icc (0 : ℝ) 1, ∀ {γ : ℝ≥0}
      (v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
      (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
      ConvexOn ℝ Ω v.toAmbientFun →
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet v.toAmbientFun x ∧
        mongeAmpereDet v.toAmbientFun x ≤ Lam_ap) →
      (∀ r ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ r v.toAmbientFun x‖ ≤ M_ap) →
      HasZeroDirichletTrace (wW - ((1 - t) • oneW + t • ψW)) →
      strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 wW
        =ᵐ[volume.restrict Ω] (fun x ↦ t * G v.toAmbientFun x) →
      ‖wW‖ ≤ M_w_ap)
    (hApriori : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 3 u Ω → ConvexOn ℝ Ω u →
      (∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4,
        (Wkp.value 4 uW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω] u) →
      (∃ c C : ℝ, 0 < c ∧
        ∀ x ∈ Ω, c ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ C) →
      EqOn u φ (frontier Ω) →
      (Wkp.value 2 wW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
        (fun x ↦ (mongeAmpereDet u x)⁻¹) →
      (∀ z ∈ frontier Ω, Tendsto (fun x ↦ (mongeAmpereDet u x)⁻¹)
        (nhdsWithin z Ω) (𝓝 ((1 - t) + t * ψ z))) →
      strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω]
        (fun x ↦ t * G u x) →
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam_ap) ∧
        (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ M_ap))
    (M_hol : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 →L[ℝ] HolderSpace (1 / 2 : ℝ≥0) (closure Ω) ℝ)
    (compWkp : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 → Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2)
    (hMhol_ae : ∀ w : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2,
      ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, M_hol w ⟨x, subset_closure hx⟩ =
        (Wkp.value 2 w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)
    (hcomp_ae : ∀ w : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2,
      (Wkp.value 2 (compWkp w) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
        =ᵐ[volume.restrict Ω] fun x ↦ smoothClamp a_cl b_cl
          ((Wkp.value 2 w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x))
    (hcomp_norm : ∀ w : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2,
      ‖compWkp w‖ ≤ C_comp * (1 + ‖w‖ + ‖w‖ ^ 2))
    (hcomp_lip : ∀ w₁ w₂ : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2,
      ‖compWkp w₁ - compWkp w₂‖ ≤
        C_lip * (1 + ‖w₁‖ + ‖w₂‖ + ‖w₁‖ ^ 2) * ‖w₁ - w₂‖)
    {γ : ℝ≥0} {K_MA : Set (DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ)}
    (S_MA : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 → DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
    (uW_of : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 → Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4)
    (hKMA_cpt : IsCompact K_MA)
    (hKMA_norm : ∀ v ∈ K_MA, ‖v‖ ≤ R_v)
    (hS_MA : ∀ w : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2,
      ‖w‖ ≤ R_w_comp →
      (∀ z : closure Ω, 1 / (4 * Lam_ap) ≤ M_hol w z ∧ M_hol w z ≤ 4 / lam_ap) →
      S_MA w ∈ K_MA ∧ ConvexOn ℝ Ω (S_MA w).toAmbientFun ∧
      (∀ z (hz : z ∈ frontier Ω), S_MA w ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
      (∀ x (hx : x ∈ Ω), mongeAmpereDet (S_MA w).toAmbientFun x =
        (M_hol w ⟨x, subset_closure hx⟩)⁻¹) ∧
      (Wkp.value 4 (uW_of w) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
        (S_MA w).toAmbientFun)
    (hS_MA_cont : ∀ {w_seq : ℕ → Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2}
      {w : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2},
      (∀ k, ‖w_seq k‖ ≤ R_w_comp ∧
        (∀ z : closure Ω, 1 / (4 * Lam_ap) ≤ M_hol (w_seq k) z ∧
          M_hol (w_seq k) z ≤ 4 / lam_ap)) →
      ‖w‖ ≤ R_w_comp →
      (∀ z : closure Ω, 1 / (4 * Lam_ap) ≤ M_hol w z ∧ M_hol w z ≤ 4 / lam_ap) →
      Tendsto w_seq atTop (𝓝 w) →
      Tendsto (fun k ↦ S_MA (w_seq k)) atTop (𝓝 (S_MA w)))
    (S_w : ℝ → DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ → Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2)
    (hS_w : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ,
      ‖v‖ ≤ R_v →
      (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
        lam_H_box / 2 ≤ (hessMatrix3 hΩ.isOpen v z).toQuadraticForm' ξ) →
      (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).det ∧
        (hessMatrix3 hΩ.isOpen v z).det ≤ 2 * Lam_ap) →
      HasZeroDirichletTrace (S_w t v - ((1 - t) • oneW + t • ψW)) ∧
      strongNonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 (S_w t v)
        =ᵐ[volume.restrict Ω] (fun x ↦ t * G v.toAmbientFun x) ∧
      (t = 0 → S_w t v = oneW))
    (hS_w_cont : ∀ {t_seq : ℕ → ℝ} {t : ℝ}
      {v_seq : ℕ → DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ}
      {v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ},
      (∀ k, t_seq k ∈ Icc (0 : ℝ) 1 ∧ ‖v_seq k‖ ≤ R_v ∧
        (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
          lam_H_box / 2 ≤ (hessMatrix3 hΩ.isOpen (v_seq k) z).toQuadraticForm' ξ) ∧
        (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen (v_seq k) z).det ∧
          (hessMatrix3 hΩ.isOpen (v_seq k) z).det ≤ 2 * Lam_ap)) →
      t ∈ Icc (0 : ℝ) 1 → ‖v‖ ≤ R_v →
      (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
        lam_H_box / 2 ≤ (hessMatrix3 hΩ.isOpen v z).toQuadraticForm' ξ) →
      (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).det ∧
        (hessMatrix3 hΩ.isOpen v z).det ≤ 2 * Lam_ap) →
      Tendsto t_seq atTop (𝓝 t) → Tendsto v_seq atTop (𝓝 v) →
      Tendsto (fun k ↦ S_w (t_seq k) (v_seq k)) atTop (𝓝 (S_w t v))) :
    ∃ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      (uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4)
      (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
      ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 3 u Ω ∧ ConvexOn ℝ Ω u ∧
      (Wkp.value 4 uW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω] u ∧
      (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ M_ap) ∧
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam_ap) ∧
      EqOn u φ (frontier Ω) ∧
      (Wkp.value 2 wW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
        (fun x ↦ (mongeAmpereDet u x)⁻¹) ∧
      (∀ z ∈ frontier Ω, Tendsto (fun x ↦ (mongeAmpereDet u x)⁻¹)
        (nhdsWithin z Ω) (𝓝 (ψ z))) ∧
      strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω] G u ∧
      (∀ η : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
        ∫ x in Ω, ⟪(mongeAmpereCofactor u x).toEuclideanLin
          (∇ (fun y ↦ (mongeAmpereDet u y)⁻¹) x), ∇ η x⟫_ℝ =
          - ∫ x in Ω, G u x * η x) := by
  have hMone_eq : ∀ z : closure Ω, M_hol oneW z = 1 := fun z ↦ by
    have hae : ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
        M_hol oneW ⟨x, subset_closure hx⟩ = 1 := by
      filter_upwards [hMhol_ae oneW, (ae_restrict_iff' hΩ.isOpen.measurableSet).mp honeW_ae]
        with x h1 h2 hx
      rw [h1 hx, h2 hx]
    exact congrFun (IsOpen.ext_closure_of_ae_eq hΩ.isOpen (μ := volume) (M_hol oneW).continuous
      continuous_const hae) z
  have hMψ_eq : ∀ z : closure Ω, M_hol ψW z = ψ z.1 := fun z ↦ by
    have hae : ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
        M_hol ψW ⟨x, subset_closure hx⟩ = ψ x := by
      filter_upwards [hMhol_ae ψW, (ae_restrict_iff' hΩ.isOpen.measurableSet).mp hψW_ae]
        with x h1 h2 hx
      rw [h1 hx, h2 hx]
    exact congrFun (IsOpen.ext_closure_of_ae_eq hΩ.isOpen (μ := volume) (M_hol ψW).continuous
      (continuousOn_iff_continuous_domRestrict.1 hψ_cont) hae) z
  let U_open : Set (Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2) :=
    {wW | ‖wW‖ < R_w_open ∧ ∀ z : closure Ω, a_cl < M_hol wW z ∧ M_hol wW z < b_cl}
  have hU_open : IsOpen U_open := isOpen_u_box_sb hΩ.isOpen hΩ.isCompact_closure R_w_open a_cl b_cl
    M_hol
  let K_w_closed : Set (Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2) :=
    {wW | ‖wW‖ ≤ R_w_open ∧ ∀ z : closure Ω, a_cl ≤ M_hol wW z ∧ M_hol wW z ≤ b_cl}
  have hKw_closed : IsClosed K_w_closed := isClosed_kw_box_sb hΩ.isOpen R_w_open a_cl b_cl M_hol
  have hclU_sub : closure U_open ⊆ K_w_closed := closure_minimal
    (fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, fun z ↦ ⟨(h2 z).1.le, (h2 z).2.le⟩⟩) hKw_closed
  have honeW_mem : oneW ∈ U_open := ⟨lt_of_le_of_lt (le_max_right M_w_ap ‖oneW‖)
    (by rw [hRw_eq]; exact lt_add_one _), fun z ↦ by rw [hMone_eq z]; exact ⟨ha_lt_1, h1_lt_b⟩⟩
  have hcomp_of_cl : ∀ {wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2}, wW ∈ closure U_open →
      ‖compWkp wW‖ ≤ R_w_comp ∧
      (∀ z : closure Ω, M_hol (compWkp wW) z = M_hol wW z) ∧
      (∀ z : closure Ω, 1 / (4 * Lam_ap) ≤ M_hol (compWkp wW) z ∧
        M_hol (compWkp wW) z ≤ 4 / lam_ap) := fun {wW} hwW ↦ by
    subst ha_def hb_def hRw_comp_eq
    exact comp_of_cl_sb hΩ.isOpen hlam_ap hLam_ap hCcomp_nn M_hol compWkp hMhol_ae hcomp_ae
      hcomp_norm (hclU_sub hwW).1 (hclU_sub hwW).2
  have hv_box_of_cl : ∀ {wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2}, wW ∈ closure U_open →
      let v := S_MA (compWkp wW)
      v ∈ K_MA ∧ ‖v‖ ≤ R_v ∧
      (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
        lam_H_box / 2 ≤ (hessMatrix3 hΩ.isOpen v z).toQuadraticForm' ξ) ∧
      (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).det ∧
        (hessMatrix3 hΩ.isOpen v z).det ≤ 2 * Lam_ap) := fun {wW} hwW ↦ by
    obtain ⟨hcn, hMeq, h4bnd⟩ := hcomp_of_cl hwW
    obtain ⟨hv_K, hv_conv, _, hv_det, _⟩ := hS_MA (compWkp wW) hcn h4bnd
    have hv_norm : ‖S_MA (compWkp wW)‖ ≤ R_v := hKMA_norm _ hv_K
    have hbox := hess_box_bounds_sb hΩ hlam_ap hLam_ap (by
      subst ha_def hb_def; exact (hclU_sub hwW).2) hv_norm hv_conv
      fun x hx ↦ by rw [hv_det x hx, hMeq ⟨x, subset_closure hx⟩]
    exact ⟨hv_K, hv_norm, fun z ξ hξ ↦ by rw [hlamH_def]; exact hbox.1 z ξ hξ, hbox.2⟩
  let T : ℝ → Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 → Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 :=
    fun t wW ↦ S_w t (S_MA (compWkp wW))
  have hT_zero : ∀ wW ∈ closure U_open, T 0 wW = oneW := fun wW hwW ↦ by
    obtain ⟨_, hv_norm, hv_quad, hv_det_cl⟩ := hv_box_of_cl hwW
    exact (hS_w 0 ⟨le_rfl, zero_le_one⟩ (S_MA (compWkp wW)) hv_norm hv_quad hv_det_cl).2.2 rfl
  have hcomp_cont : Continuous compWkp :=
    comp_cont_of_lip_sb compWkp C_lip hClip_nn hcomp_lip
  have hT_cont : ContinuousOn (Function.uncurry T) (Icc (0 : ℝ) 1 ×ˢ closure U_open) :=
    t_cont_sb hΩ.isOpen M_hol compWkp hcomp_cont S_MA hS_MA_cont S_w hS_w_cont
      (fun hwW ↦ ⟨(hcomp_of_cl hwW).1, (hcomp_of_cl hwW).2.2⟩)
      fun hwW ↦ ⟨(hv_box_of_cl hwW).2.1, (hv_box_of_cl hwW).2.2.1, (hv_box_of_cl hwW).2.2.2⟩
  have hT_cpt :
      IsCompact (closure ((Function.uncurry T) '' (Icc (0 : ℝ) 1 ×ˢ closure U_open))) :=
    t_cpt_sb hΩ hKMA_cpt S_w hS_w_cont (fun _ _ ↦ rfl) fun _ hwW ↦ hv_box_of_cl hwW
  have hfix_upgrade := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2) (hwW : wW ∈ closure U_open)
      (hfix : S_w t (S_MA (compWkp wW)) = wW) ↦
    fix_upgrade_cl_sb hΩ hs hs_top hlam_ap M_hol compWkp S_MA uW_of S_w oneW ψW hMhol_ae
      hMone_eq hMψ_eq G hApriori hS_MA hS_w hcomp_of_cl hv_box_of_cl ht hwW hfix
  have hT_bdry : ∀ t ∈ Icc (0 : ℝ) 1, ∀ wW ∈ frontier U_open, T t wW ≠ wW :=
    t_bdry_sb hΩ hlam_ap hLam_ap M_hol compWkp S_MA S_w oneW ψW G hRw_eq
      (fun t ht v w hv hd hc hz hp ↦ hMw_ap t ht v w hv hd hc hz hp) hS_w
      (by subst ha_def hb_def; rfl) hU_open hv_box_of_cl fun t ht wW hwW hfix ↦ by
        obtain ⟨h1, _, _, _, _, h6, h7, h8, h9⟩ := hfix_upgrade t ht wW hwW hfix
        exact ⟨h1, h6, h7, h8, h9⟩
  obtain ⟨wW, hwW_U, hfix⟩ :=
    leraySchauder_continuation_of_open hU_open honeW_mem hT_cont hT_cpt hT_zero hT_bdry
  obtain ⟨hv_conv, huW_ae, hv_bdry, hw_ae, hv_tend, hw_pde, hap_det, hap_c3, _⟩ :=
    hfix_upgrade 1 ⟨zero_le_one, le_rfl⟩ wW (subset_closure hwW_U) hfix
  obtain ⟨hcn, hMeq, h4bnd⟩ := hcomp_of_cl (subset_closure hwW_U)
  obtain ⟨_, _, _, hv_det, _⟩ := hS_MA (compWkp wW) hcn h4bnd
  exact w4s_final_solution_sb hΩ hs hs_top hlam_ap hlamLam_ap hM_ap ha_cl
    ((ha_lt_1.trans h1_lt_b).le) (S_MA (compWkp wW)) (uW_of (compWkp wW)) wW M_hol hMhol_ae
    (by subst ha_def hb_def; exact (hclU_sub (subset_closure hwW_U)).2)
    (fun x hx ↦ by rw [hv_det x hx, hMeq ⟨x, subset_closure hx⟩])
    G hG_bdd hv_conv huW_ae hv_bdry hw_ae hv_tend hw_pde hap_det hap_c3

private theorem mongeAmpere_sbvp_leraySchauder_continuation_w4p_succ {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : ((m + 1 : ℕ) : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {φ ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mφ Mψ cψ lam_ap Lam_ap M_ap : ℝ}
    (hMφ : 0 ≤ Mφ) (hMψ : 0 ≤ Mψ) (_hcψ : 0 < cψ)
    (hlam_ap : 0 < lam_ap) (hlamLam_ap : lam_ap ≤ Lam_ap) (hM_ap : 0 < M_ap)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ)
    (hψ_cont : ContinuousOn ψ (closure Ω)) (hψ_cd : ContDiffOn ℝ 3 ψ Ω)
    (hψ_bdd : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j ψ x‖ ≤ Mψ)
    (_hψ_pos : ∀ z ∈ frontier Ω, cψ ≤ ψ z)
    (G : (EuclideanSpace ℝ (Fin (m + 1)) → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (hG_bdd : ∀ {δ₁ δ₂ R : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → 0 ≤ R →
      ∃ KG : ℝ, 0 ≤ KG ∧
        ∀ v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
          ContinuousOn v (closure Ω) → ContDiffOn ℝ 3 v Ω → ConvexOn ℝ Ω v →
          (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j v x‖ ≤ R) →
          (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet v x ∧ mongeAmpereDet v x ≤ δ₂) →
          MemLp (G v) s (volume.restrict Ω) ∧
            eLpNorm (G v) s (volume.restrict Ω) ≤ ENNReal.ofReal KG)
    (hG_cont : ∀ {δ₁ δ₂ R : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → 0 ≤ R →
      ∀ (v : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
        (v_lim : EuclideanSpace ℝ (Fin (m + 1)) → ℝ),
        (∀ j, ContinuousOn (v j) (closure Ω) ∧ ContDiffOn ℝ 3 (v j) Ω ∧
          ConvexOn ℝ Ω (v j) ∧
          (∀ j' ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j' (v j) x‖ ≤ R) ∧
          (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet (v j) x ∧ mongeAmpereDet (v j) x ≤ δ₂)) →
        ContinuousOn v_lim (closure Ω) → ContDiffOn ℝ 3 v_lim Ω → ConvexOn ℝ Ω v_lim →
        (∀ j' ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j' v_lim x‖ ≤ R) →
        (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet v_lim x ∧ mongeAmpereDet v_lim x ≤ δ₂) →
        (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ j' ≤ 3, ∀ x ∈ Ω,
          ‖iteratedFDeriv ℝ j' (v j) x - iteratedFDeriv ℝ j' v_lim x‖ ≤ ε) →
        Tendsto (fun j ↦ eLpNorm (fun x ↦ G (v j) x - G v_lim x) s (volume.restrict Ω))
          atTop (𝓝 0))
    (hApriori : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 3 u Ω → ConvexOn ℝ Ω u →
      (∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4,
        (Wkp.value 4 uW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω] u) →
      (∃ c C : ℝ, 0 < c ∧
        ∀ x ∈ Ω, c ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ C) →
      EqOn u φ (frontier Ω) →
      (Wkp.value 2 wW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
        (fun x ↦ (mongeAmpereDet u x)⁻¹) →
      (∀ z ∈ frontier Ω, Tendsto (fun x ↦ (mongeAmpereDet u x)⁻¹)
        (nhdsWithin z Ω) (𝓝 ((1 - t) + t * ψ z))) →
      strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω]
        (fun x ↦ t * G u x) →
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam_ap) ∧
        (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ M_ap)) :
    ∃ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      (uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4)
      (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
      ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 3 u Ω ∧ ConvexOn ℝ Ω u ∧
      (Wkp.value 4 uW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω] u ∧
      (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ M_ap) ∧
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam_ap) ∧
      EqOn u φ (frontier Ω) ∧
      (Wkp.value 2 wW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
        (fun x ↦ (mongeAmpereDet u x)⁻¹) ∧
      (∀ z ∈ frontier Ω, Tendsto (fun x ↦ (mongeAmpereDet u x)⁻¹)
        (nhdsWithin z Ω) (𝓝 (ψ z))) ∧
      strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω] G u ∧
      (∀ η : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
        ∫ x in Ω, ⟪(mongeAmpereCofactor u x).toEuclideanLin
          (∇ (fun y ↦ (mongeAmpereDet u y)⁻¹) x), ∇ η x⟫_ℝ =
          - ∫ x in Ω, G u x * η x) := by
  have hLam_ap : 0 < Lam_ap := lt_of_lt_of_le hlam_ap hlamLam_ap
  obtain ⟨oneW, ψW, honeW_ae, hψW_ae, hlam_le_1, h1_le_Lam⟩ :=
    base_w4s_solution_sb hΩ hs_top hMφ hMψ hφ_cont hφ_cd hφ_bdd hψ_cd hψ_bdd G hApriori
  obtain ⟨M_w_ap, _, hMw_ap⟩ :=
    apriori_w2s_norm_bound_sb hΩ hs hs_top hlam_ap hlamLam_ap hM_ap oneW ψW G hG_bdd
  let R_w_open : ℝ := max M_w_ap ‖oneW‖ + 1
  let a_cl : ℝ := 1 / (2 * Lam_ap)
  let b_cl : ℝ := 2 / lam_ap
  have ha_cl : 0 < a_cl := by positivity
  have ha_lt_1 : a_cl < 1 := by
    dsimp only [a_cl]; rw [div_lt_one (by positivity)]; linarith
  have h1_lt_b : 1 < b_cl := by
    dsimp only [b_cl]; rw [lt_div_iff₀ hlam_ap]; linarith
  have hab_cl : a_cl ≤ b_cl := (ha_lt_1.trans h1_lt_b).le
  obtain ⟨M_Φ, hMΦ, hΦ_bnd⟩ := exists_smoothClamp_c3_bounds ha_cl hab_cl
  obtain ⟨M_hol, compWkp, C_comp, C_lip, -, hCcomp_nn, hClip_nn, hMhol_ae, hcomp_ae,
      hcomp_norm, hcomp_lip⟩ :=
    exists_wkp2_comp_smooth_sb (Nat.succ_pos m) hΩ.isOpen hΩ.isBounded hΩ.convex hs hs_top
      (smoothClamp a_cl b_cl) contDiff_smoothClamp hMΦ hΦ_bnd
  let R_w_comp : ℝ := C_comp * (1 + R_w_open + R_w_open ^ 2)
  have hRw_comp_nn : 0 ≤ R_w_comp := by positivity
  have hc_w4 : (0 : ℝ) < 1 / (4 * Lam_ap) := by positivity
  have hcC_w4 : 1 / (4 * Lam_ap) ≤ 4 / lam_ap := by
    rw [div_le_div_iff₀ (by positivity) hlam_ap]
    nlinarith
  obtain ⟨θ, γ, K_MA, S_MA, uW_of, hγ, hγθ, hθ1, hKMA_cpt, hS_MA, hS_MA_cont⟩ :=
    PaperLib.PDE.exists_S_MA_wkp_operator hΩ hs hs_top hMφ hc_w4 hcC_w4 hRw_comp_nn
      hφ_cont hφ_cd hφ_bdd M_hol hMhol_ae
  have hγ1 : γ < 1 := hγθ.trans hθ1
  obtain ⟨R_v_raw, hKMA_sub⟩ :=
    hKMA_cpt.isBounded.subset_closedBall (0 : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
  let R_v : ℝ := max R_v_raw 1
  have hRv_ge1 : 1 ≤ R_v := le_max_right _ _
  have hRv_nn : 0 ≤ R_v := zero_le_one.trans hRv_ge1
  have hKMA_norm : ∀ v ∈ K_MA, ‖v‖ ≤ R_v := fun v hv ↦
    (by simpa [mem_closedBall, dist_zero_right] using hKMA_sub hv : ‖v‖ ≤ R_v_raw).trans
      (le_max_left _ _)
  let M_box_v : ℝ := max R_v (max (lam_ap / 2) 1)
  have hMbox_pos : 0 < M_box_v :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  let lam_H_box : ℝ := (lam_ap / 2) / M_box_v ^ m
  have hlamH_box : 0 < lam_H_box := div_pos (half_pos hlam_ap) (pow_pos hMbox_pos m)
  let incl : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ :=
    DomainCkHolderSpace.inclusionOrderL (k := 2) hΩ.isBounded hΩ.convex hγ1.le
  have hs_gt1 : 1 < s := lt_of_le_of_lt (by exact_mod_cast Nat.succ_pos m) hs
  obtain ⟨_, _, _, _, S_lin, _, _, _, _, _, hS_lin, _, hS_lin_cont⟩ :=
    PaperLib.PDE.exists_linearizedCofactor_dirichlet_w2p_solver
      (hΩ.isC11Domain (by norm_num : (3 : WithTop ℕ∞) ≤ 5)) hs_gt1 hs_top hγ
      (half_pos hlam_ap) (mul_nonneg (norm_nonneg incl) hRv_nn)
  obtain ⟨_, _, hKGb⟩ := hG_bdd (δ₁ := lam_ap / 2) (δ₂ := 2 * Lam_ap) (R := R_v)
    (half_pos hlam_ap) (by linarith) hRv_nn
  have hev : ∀ (v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ) x, x ∈ Ω →
      (incl v).toAmbientFun =ᶠ[𝓝 x] v.toAmbientFun := fun v x hx ↦
    Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
      rw [(incl v).toAmbientFun_of_mem (subset_closure hy),
        v.toAmbientFun_of_mem (subset_closure hy),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe]
      exact DomainCkHolderSpace.inclusionOrderL_apply hΩ.isBounded hΩ.convex hγ1.le v
        ⟨y, subset_closure hy⟩
  have hhess : ∀ (v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ) x, x ∈ Ω →
      mongeAmpereHessian (incl v).toAmbientFun x = mongeAmpereHessian v.toAmbientFun x :=
    fun v x hx ↦ by ext i j; rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply,
      (hev v x hx).fderiv.fderiv_eq]
  have hv_adm : ∀ v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ, ‖v‖ ≤ R_v →
      (∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
        lam_H_box / 2 ≤ (hessMatrix3 hΩ.isOpen v z).toQuadraticForm' ξ) →
      (∀ z : closure Ω, lam_ap / 2 ≤ (hessMatrix3 hΩ.isOpen v z).det ∧
        (hessMatrix3 hΩ.isOpen v z).det ≤ 2 * Lam_ap) →
      ConvexOn ℝ Ω v.toAmbientFun ∧
      (∀ x ∈ Ω, lam_ap / 2 ≤ mongeAmpereDet v.toAmbientFun x ∧
        mongeAmpereDet v.toAmbientFun x ≤ 2 * Lam_ap) ∧
      ConvexOn ℝ Ω (incl v).toAmbientFun ∧ ‖incl v‖ ≤ ‖incl‖ * R_v ∧
      (∀ x ∈ Ω, lam_ap / 2 ≤ mongeAmpereDet (incl v).toAmbientFun x) ∧
      MemLp (G v.toAmbientFun) s (volume.restrict Ω) := fun v hvn hvq hvd ↦ by
    have hc : ConvexOn ℝ Ω v.toAmbientFun := convexOn_of_hessMatrix3_quad_nonneg hΩ.isOpen
      hΩ.convex v fun z ξ hξ ↦ (half_pos hlamH_box).le.trans (hvq z ξ hξ)
    have hd : ∀ x ∈ Ω, lam_ap / 2 ≤ mongeAmpereDet v.toAmbientFun x ∧
        mongeAmpereDet v.toAmbientFun x ≤ 2 * Lam_ap := fun x hx ↦ by
      have h := hvd ⟨x, subset_closure hx⟩
      rwa [hessMatrix3_eq_mongeAmpereHessian hΩ.isOpen v hx, det_mongeAmpereHessian] at h
    refine ⟨hc, hd, hc.congr fun x hx ↦ ((hev v x hx).self_of_nhds).symm,
      (incl.le_opNorm v).trans (mul_le_mul_of_nonneg_left hvn (norm_nonneg _)), fun x hx ↦ by
        rw [← det_mongeAmpereHessian, hhess v x hx, det_mongeAmpereHessian]; exact (hd x hx).1,
      (hKGb v.toAmbientFun v.continuousOn_closure v.contDiffOn hc
        (fun r hr x hx ↦ (v.norm_iteratedFDeriv_apply_le hr hx).trans hvn) hd).1⟩
  let G_lp : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ → Lp ℝ s (volume.restrict Ω) := fun v ↦ by
    classical exact if h : MemLp (G v.toAmbientFun) s (volume.restrict Ω) then h.toLp _ else 0
  have hGlp_ae : ∀ {v}, MemLp (G v.toAmbientFun) s (volume.restrict Ω) →
      (G_lp v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω] G v.toAmbientFun :=
    fun h ↦ by dsimp only [G_lp]; simp only [h, ↓reduceDIte]; exact h.coeFn_toLp
  let S_w : ℝ → DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ → Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 :=
    fun t v ↦ S_lin (incl v) (t • G_lp v) ((1 - t) • oneW + t • ψW)
  refine ls_box_solve_sb hΩ hs hs_top hlam_ap hlamLam_ap hM_ap hLam_ap hψ_cont G hG_bdd
    oneW ψW honeW_ae hψW_ae ha_cl ha_lt_1 h1_lt_b rfl rfl rfl hCcomp_nn hClip_nn rfl rfl
    (fun t ht {γ'} v w hv hd hc hz hp ↦ hMw_ap t ht v w hv hd hc hz hp)
    hApriori M_hol compWkp hMhol_ae hcomp_ae hcomp_norm hcomp_lip S_MA uW_of
    hKMA_cpt hKMA_norm hS_MA hS_MA_cont S_w ?_ ?_
  · intro t _ v hvn hvq hvd
    obtain ⟨_, _, hc2, hn2, hd2, hGm⟩ := hv_adm v hvn hvq hvd
    obtain ⟨_, htr, hpde, huniq⟩ :=
      hS_lin (incl v) (t • G_lp v) ((1 - t) • oneW + t • ψW) hc2 hn2 hd2
    refine ⟨htr, ?_, fun ht0 ↦ (huniq oneW ?_ ?_).symm⟩
    · filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet, hpde, Lp.coeFn_smul t (G_lp v),
        hGlp_ae hGm] with x hx h1 h2 h3
      rw [strongNonDivergenceOp_apply] at h1 ⊢
      rw [mongeAmpereCofactor_def, hhess v x hx, ← mongeAmpereCofactor_def] at h1
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
    · simp only [ht0, sub_zero, one_smul, zero_smul, add_zero, sub_self]
      exact hasZeroDirichletTrace_zero
    · filter_upwards [strongNonDivergenceOp_ae_eq_mul_of_value_ae_eq_const
        (mongeAmpereCofactor (incl v).toAmbientFun) 0 0 oneW 1 honeW_ae,
        Lp.coeFn_zero ℝ s (volume.restrict Ω)] with x hx hz
      simp only [ht0, zero_smul, hz, hx, Pi.zero_apply, zero_mul]
  · intro t_seq t v_seq v hsm _ hvn hvq hvd htt hvt
    obtain ⟨hc, hd, hc2, hn2, hd2, hGm⟩ := hv_adm v hvn hvq hvd
    have heLp := hG_cont (δ₁ := lam_ap / 2) (δ₂ := 2 * Lam_ap) (R := R_v) (half_pos hlam_ap)
      (by linarith) hRv_nn (fun k ↦ (v_seq k).toAmbientFun) v.toAmbientFun
      (fun k ↦ let a := hv_adm (v_seq k) (hsm k).2.1 (hsm k).2.2.1 (hsm k).2.2.2
        ⟨(v_seq k).continuousOn_closure, (v_seq k).contDiffOn, a.1,
          fun r hr x hx ↦ ((v_seq k).norm_iteratedFDeriv_apply_le hr hx).trans (hsm k).2.1, a.2.1⟩)
      v.continuousOn_closure v.contDiffOn hc
      (fun r hr x hx ↦ (v.norm_iteratedFDeriv_apply_le hr hx).trans hvn) hd fun η hη ↦ by
        obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 hvt η hη
        exact ⟨J, fun j hj r hr x hx ↦ (norm_iteratedFDeriv_sub_le hΩ.isOpen (v_seq j) v hr
          hx).trans (by simpa [dist_eq_norm] using (hJ j hj).le)⟩
    have hGlp_t : Tendsto (fun k ↦ G_lp (v_seq k)) atTop (𝓝 (G_lp v)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnr : ∀ k, ‖G_lp (v_seq k) - G_lp v‖ = (eLpNorm (fun x ↦ G (v_seq k).toAmbientFun x -
          G v.toAmbientFun x) s (volume.restrict Ω)).toReal := fun k ↦ by
        rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (G_lp (v_seq k)) (G_lp v),
          hGlp_ae (hv_adm (v_seq k) (hsm k).2.1 (hsm k).2.2.1 (hsm k).2.2.2).2.2.2.2.2,
          hGlp_ae hGm] with x h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]
      simp_rw [hnr]
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp heLp
    exact hS_lin_cont (fun k ↦ let a := hv_adm (v_seq k) (hsm k).2.1 (hsm k).2.2.1 (hsm k).2.2.2
        ⟨a.2.2.1, a.2.2.2.1, a.2.2.2.2.1⟩) hc2 hn2 hd2
      (incl.continuous.continuousAt.tendsto.comp hvt) (htt.smul hGlp_t)
      (((tendsto_const_nhds.sub htt).smul_const oneW).add (htt.smul_const ψW))

theorem mongeAmpere_sbvp_leraySchauder_continuation_w4p_impl
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ} {Mφ Mψ cψ lam_ap Lam_ap M_ap : ℝ}
    (hMφ : 0 ≤ Mφ) (hMψ : 0 ≤ Mψ) (hcψ : 0 < cψ)
    (hlam_ap : 0 < lam_ap) (hlamLam_ap : lam_ap ≤ Lam_ap) (hM_ap : 0 < M_ap)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ m ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ)
    (hψ_cont : ContinuousOn ψ (closure Ω)) (hψ_cd : ContDiffOn ℝ 3 ψ Ω)
    (hψ_bdd : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m ψ x‖ ≤ Mψ)
    (hψ_pos : ∀ z ∈ frontier Ω, cψ ≤ ψ z)
    (G : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hG_bdd : ∀ {δ₁ δ₂ R : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → 0 ≤ R →
      ∃ KG : ℝ, 0 ≤ KG ∧
        ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
          ContinuousOn v (closure Ω) → ContDiffOn ℝ 3 v Ω → ConvexOn ℝ Ω v →
          (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m v x‖ ≤ R) →
          (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet v x ∧ mongeAmpereDet v x ≤ δ₂) →
          MemLp (G v) s (volume.restrict Ω) ∧
            eLpNorm (G v) s (volume.restrict Ω) ≤ ENNReal.ofReal KG)
    (hG_cont : ∀ {δ₁ δ₂ R : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → 0 ≤ R →
      ∀ (v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
        (v_lim : EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ j, ContinuousOn (v j) (closure Ω) ∧ ContDiffOn ℝ 3 (v j) Ω ∧
          ConvexOn ℝ Ω (v j) ∧
          (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m (v j) x‖ ≤ R) ∧
          (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet (v j) x ∧ mongeAmpereDet (v j) x ≤ δ₂)) →
        ContinuousOn v_lim (closure Ω) → ContDiffOn ℝ 3 v_lim Ω → ConvexOn ℝ Ω v_lim →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m v_lim x‖ ≤ R) →
        (∀ x ∈ Ω, δ₁ ≤ mongeAmpereDet v_lim x ∧ mongeAmpereDet v_lim x ≤ δ₂) →
        (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ m ≤ 3, ∀ x ∈ Ω,
          ‖iteratedFDeriv ℝ m (v j) x - iteratedFDeriv ℝ m v_lim x‖ ≤ ε) →
        Tendsto (fun j ↦ eLpNorm (fun x ↦ G (v j) x - G v_lim x) s (volume.restrict Ω))
          atTop (𝓝 0))
    (hApriori : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 3 u Ω → ConvexOn ℝ Ω u →
      (∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4,
        (Wkp.value 4 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u) →
      (∃ c C : ℝ, 0 < c ∧
        ∀ x ∈ Ω, c ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ C) →
      EqOn u φ (frontier Ω) →
      (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
        (fun x ↦ (mongeAmpereDet u x)⁻¹) →
      (∀ z ∈ frontier Ω, Tendsto (fun x ↦ (mongeAmpereDet u x)⁻¹)
        (nhdsWithin z Ω) (𝓝 ((1 - t) + t * ψ z))) →
      strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω]
        (fun x ↦ t * G u x) →
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam_ap) ∧
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m u x‖ ≤ M_ap)) :
    ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4)
      (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
      ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 3 u Ω ∧ ConvexOn ℝ Ω u ∧
      (Wkp.value 4 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u ∧
      (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m u x‖ ≤ M_ap) ∧
      (∀ x ∈ Ω, lam_ap ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam_ap) ∧
      Set.EqOn u φ (frontier Ω) ∧
      (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
        (fun x ↦ (mongeAmpereDet u x)⁻¹) ∧
      (∀ z ∈ frontier Ω, Filter.Tendsto (fun x ↦ (mongeAmpereDet u x)⁻¹)
        (nhdsWithin z Ω) (nhds (ψ z))) ∧
      strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω] G u ∧
      (∀ η : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
        ∫ x in Ω, ⟪(mongeAmpereCofactor u x).toEuclideanLin
          (∇ (fun y ↦ (mongeAmpereDet u y)⁻¹) x), ∇ η x⟫_ℝ =
          - ∫ x in Ω, G u x * η x) := by
  rcases n with _ | m
  · exact absurd hΩ.dim_pos (Nat.not_lt_zero 0)
  · exact mongeAmpere_sbvp_leraySchauder_continuation_w4p_succ hΩ hs hs_top hMφ hMψ hcψ
      hlam_ap hlamLam_ap hM_ap hφ_cont hφ_cd hφ_bdd hψ_cont hψ_cd hψ_bdd hψ_pos G hG_bdd
      hG_cont hApriori

end ContinuationProof

end TauCeti.PDE

end
