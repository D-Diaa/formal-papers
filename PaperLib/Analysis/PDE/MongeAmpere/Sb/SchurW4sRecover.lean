/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.SmoothW2sApprox
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.LocalW4sPatch
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ChartW4sPatch

import TauCeti.Analysis.Sobolev.Wkp.Gluing

/-!
# Global `W^{4,s}` (`s > n`) Recovery from Local Interior and Chart Patches

This module proves `mongeAmpere_global_w4p_regularity_sb`, establishing the global `W^{4,s}(Ω)`
a priori regularity estimate for `TauCeti.PDE.mongeAmpere_global_w4p_regularity`:

1. Combines `exists_interior_w4s_patch` (at points of `Ω`) and `exists_boundary_w4s_patch`
   (at points of `frontier Ω`) to extract a finite compact subcover of `closure Ω` yielding a
   uniform open cover `V : Fin K → Opens (Euc m)` of `Ω` with `V i ≤ ⟨Ω, hΩ.isOpen⟩`.
2. Glues the smooth-approximation `W^{4,s}(V i)` pieces (`w_i k`) along `Ω` via
   `Wkp.exists_glue`, verifies `CauchySeq (fun k ↦ w_Ω (σ k))` via `Wkp.ext_of_restrictL_eq`,
   and passes to the `W^{4,s}(Ω)` limit `uW` representing `u` with `‖uW‖ ≤ C`.
-/

public section

noncomputable section

open PaperLib.PDE (DomainCkHolderSpace IsUniformlyConvexDomainOfClass
  exists_mongeAmpere_w2s_approx_solutions mongeAmpereDet mongeAmpereHessian)
open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace TauCeti.PDE

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

private lemma exists_w4s_patch_cover {m : ℕ}
    {Ω : Set (Euc m)} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : ((m + 1 : ℕ) : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {θ' : ℝ≥0} (hθ' : 0 < θ') (hθ'1 : θ' < 1)
    {lam Lam M₃ lam_H Lam_H K_g1 K_g2Lp Mφ : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM₃ : 0 ≤ M₃)
    (hlamH : 0 < lam_H) (hLamH : lam_H ≤ Lam_H)
    (hKg1 : 0 ≤ K_g1) (hKg2 : 0 ≤ K_g2Lp) (hMφ : 0 ≤ Mφ) :
    ∃ (ι : Type) (_ : Fintype ι) (V : ι → Opens (Euc m)) (C_p : ι → ℝ),
      (∀ i, V i ≤ ⟨Ω, hΩ.isOpen⟩) ∧
      (⟨Ω, hΩ.isOpen⟩ ≤ ⨆ i, V i) ∧
      (∀ i, 0 < C_p i) ∧
      (∀ i,
        ∀ {φ : Euc m → ℝ}
          {u_seq : ℕ → DomainCkHolderSpace 4 θ' ⟨Ω, hΩ.isOpen⟩ ℝ}
          {g : ℕ → Euc m → ℝ} {g_cl : Euc m → ℝ}
          {Dg_cl : Euc m → (Euc m →L[ℝ] ℝ)} {u : Euc m → ℝ} {σ : ℕ → ℕ},
          StrictMono σ →
          ContinuousOn φ (closure Ω) → ContDiffOn ℝ 5 φ Ω →
          (∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) →
          (∀ k, ContDiff ℝ ∞ (g k)) →
          (∀ k, ∀ x ∈ closure Ω, lam / 2 ≤ g k x ∧ g k x ≤ Lam + lam / 2) →
          (∀ k, ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ 1 (g k) x‖ ≤ K_g1) →
          (∀ k, lpNorm (iteratedFDeriv ℝ 2 (g k)) s (volume.restrict Ω) ≤ K_g2Lp) →
          (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x ∈ closure Ω,
            |g k x - g_cl x| ≤ ε ∧ ‖fderiv ℝ (g k) x - Dg_cl x‖ ≤ ε) →
          (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
            lpNorm (iteratedFDeriv ℝ 2 (g k - g j)) s (volume.restrict Ω) ≤ ε) →
          (∀ k, (∀ z (hz : z ∈ frontier Ω),
              (u_seq k) ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
            (∀ x ∈ Ω, mongeAmpereDet (u_seq k).toAmbientFun x = g k x) ∧
            (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j (u_seq k).toAmbientFun x‖ ≤ M₃) ∧
            UniformlyEllipticOn Ω (mongeAmpereHessian (u_seq k).toAmbientFun) lam_H Lam_H) →
          (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≤ 3, ∀ x ∈ Ω,
            ‖iteratedFDeriv ℝ j (u_seq (σ k)).toAmbientFun x - iteratedFDeriv ℝ j u x‖ ≤ ε) →
          ∃ w_lp : ℕ → Wkp volume (V i) s 4,
            (∀ k, (Wkp.value 4 (w_lp k) : Euc m → ℝ)
              =ᵐ[volume.restrict (V i : Set (Euc m))] (u_seq k).toAmbientFun) ∧
            (∀ k, ‖w_lp k‖ ≤ C_p i) ∧
            CauchySeq (fun k ↦ w_lp (σ k))) := by
  have hpoint : ∀ x : closure Ω,
      ∃ (U W : Opens (Euc m)) (C_p : ℝ),
        W ≤ ⟨Ω, hΩ.isOpen⟩ ∧ (U : Set (Euc m)) ∩ Ω = W ∧
        x.1 ∈ U ∧ 0 < C_p ∧
        ∀ {φ : Euc m → ℝ}
          {u_seq : ℕ → DomainCkHolderSpace 4 θ' ⟨Ω, hΩ.isOpen⟩ ℝ}
          {g : ℕ → Euc m → ℝ} {g_cl : Euc m → ℝ}
          {Dg_cl : Euc m → (Euc m →L[ℝ] ℝ)} {u : Euc m → ℝ} {σ : ℕ → ℕ},
          StrictMono σ →
          ContinuousOn φ (closure Ω) → ContDiffOn ℝ 5 φ Ω →
          (∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) →
          (∀ k, ContDiff ℝ ∞ (g k)) →
          (∀ k, ∀ x ∈ closure Ω, lam / 2 ≤ g k x ∧ g k x ≤ Lam + lam / 2) →
          (∀ k, ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ 1 (g k) x‖ ≤ K_g1) →
          (∀ k, lpNorm (iteratedFDeriv ℝ 2 (g k)) s (volume.restrict Ω) ≤ K_g2Lp) →
          (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x ∈ closure Ω,
            |g k x - g_cl x| ≤ ε ∧ ‖fderiv ℝ (g k) x - Dg_cl x‖ ≤ ε) →
          (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
            lpNorm (iteratedFDeriv ℝ 2 (g k - g j)) s (volume.restrict Ω) ≤ ε) →
          (∀ k, (∀ z (hz : z ∈ frontier Ω),
              (u_seq k) ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
            (∀ x ∈ Ω, mongeAmpereDet (u_seq k).toAmbientFun x = g k x) ∧
            (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j (u_seq k).toAmbientFun x‖ ≤ M₃) ∧
            UniformlyEllipticOn Ω (mongeAmpereHessian (u_seq k).toAmbientFun) lam_H Lam_H) →
          (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≤ 3, ∀ x ∈ Ω,
            ‖iteratedFDeriv ℝ j (u_seq (σ k)).toAmbientFun x - iteratedFDeriv ℝ j u x‖ ≤ ε) →
          ∃ w_lp : ℕ → Wkp volume W s 4,
            (∀ k, (Wkp.value 4 (w_lp k) : Euc m → ℝ)
              =ᵐ[volume.restrict (W : Set (Euc m))] (u_seq k).toAmbientFun) ∧
            (∀ k, ‖w_lp k‖ ≤ C_p) ∧
            CauchySeq (fun k ↦ w_lp (σ k)) := by
    intro ⟨x, hx⟩
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨V, C_int, hVΩ, hxV, hCint, hpatch⟩ := exists_interior_w4s_patch hΩ hs hs_top
        hθ' hθ'1 hlam hlamLam hM₃ hlamH hLamH hKg1 hKg2 hMφ hxΩ
      exact ⟨V, V, C_int, hVΩ, Set.inter_eq_left.2 hVΩ, hxV, hCint, hpatch⟩
    · have hxfr : x ∈ frontier Ω := by rw [hΩ.isOpen.frontier_eq]; exact ⟨hx, hxΩ⟩
      exact exists_boundary_w4s_patch hΩ hs hs_top hθ' hθ'1 hlam hlamLam hM₃ hlamH hLamH
        hKg1 hKg2 hMφ hxfr
  choose U W C_p hWΩ hUW hxU hCp hpatch using hpoint
  have hcomp : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hsub : closure Ω ⊆ ⋃ x : closure Ω, (U x : Set (Euc m)) := fun y hy ↦
    Set.mem_iUnion.2 ⟨⟨y, hy⟩, hxU ⟨y, hy⟩⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun x : closure Ω ↦ (U x : Set (Euc m)))
    (fun x ↦ (U x).isOpen) hsub
  refine ⟨↥t, inferInstance, fun i ↦ W i.1, fun i ↦ C_p i.1, fun i ↦ hWΩ i.1, ?_,
    fun i ↦ hCp i.1, fun i ↦ hpatch i.1⟩
  intro y hy
  have hy_cov := ht (subset_closure hy)
  simp only [Set.mem_iUnion, exists_prop] at hy_cov
  obtain ⟨x, hxt, hyU⟩ := hy_cov
  rw [Opens.mem_iSup]
  refine ⟨⟨x, hxt⟩, ?_⟩
  change y ∈ (W x : Set (Euc m))
  rw [← hUW x]
  exact ⟨hyU, hy⟩

/-- Global `W^{4,s}` (`s > n`) Monge–Ampère regularity proved by smooth `W^{2,s}` approximation,
interior/boundary-chart Schur `W^{4,s}` patches, and Sobolev gluing. -/
theorem mongeAmpere_global_w4p_regularity_sb
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {lam Lam Mg Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMg : 0 ≤ Mg) (hMφ : 0 ≤ Mφ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ} (gW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        (Wkp.value 2 gW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] mongeAmpereDet u →
        ‖gW‖ ≤ Mg →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 5 φ Ω →
        (∀ m ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        ContDiffOn ℝ 3 u Ω ∧ (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m u x‖ ≤ C) ∧
          ∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4,
            (Wkp.value 4 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u ∧
            ‖uW‖ ≤ C := by
  rcases n with _ | m
  · exact absurd hΩ.dim_pos (Nat.lt_irrefl 0)
  obtain ⟨θ, M₃, lam_H, Lam_H, K_g1, _K_g1_hol, K_g2Lp, hθ, hθ1, hM₃, hlamH, hLamH,
    hKg1, _hKg1hol, hKg2, happrox⟩ :=
    exists_mongeAmpere_w2s_approx_solutions hΩ hs hs_top hlam hlamLam hMg hMφ
  let θ' : ℝ≥0 := θ / 2
  have hθ' : 0 < θ' := half_pos hθ
  have hθ'1 : θ' < 1 := (NNReal.half_lt_self hθ.ne').trans hθ1
  obtain ⟨ι, hιfin, V, C_p, hVΩ, hcov, hCp_pos, hpatch⟩ := exists_w4s_patch_cover hΩ hs hs_top
    hθ' hθ'1 hlam hlamLam hM₃.le hlamH hLamH hKg1 hKg2 hMφ
  let C : ℝ := max M₃ (∑ i : ι, C_p i) + 1
  have hC_pos : 0 < C := add_pos_of_nonneg_of_pos (le_max_of_le_left hM₃.le) zero_lt_one
  refine ⟨C, hC_pos, fun {u φ} gW hu_cont hu_cd hu_conv hdet hg_ae hg_norm
      hφ_cont hφ_cd hφ_bdd hfr ↦ ?_⟩
  obtain ⟨hu_cd3, hu_b3, g, g_cl, Dg_cl, u_seq, σ, hσ, _hg_cl_c, _hg_cl_eq, _hg_cl_bnd,
    _hDg_cl_c, hg_cd, hg_bnd, hg_d1, _hg_hol, hg_lp2, hg_unif, hg_cauchy, hu_props, hu_conv⟩ :=
    happrox gW hu_cont hu_cd hu_conv hdet hg_ae hg_norm hφ_cont hφ_cd hφ_bdd hfr
  refine ⟨hu_cd3, fun j hj x hx ↦ (hu_b3 j hj x hx).trans
    ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)), ?_⟩
  have hpiece : ∀ i : ι, ∃ w_lp : ℕ → Wkp volume (V i) s 4,
      (∀ k, (Wkp.value 4 (w_lp k) : Euc m → ℝ)
        =ᵐ[volume.restrict (V i : Set (Euc m))] (u_seq k).toAmbientFun) ∧
      (∀ k, ‖w_lp k‖ ≤ C_p i) ∧ CauchySeq (fun k ↦ w_lp (σ k)) := fun i ↦
    hpatch i hσ hφ_cont hφ_cd hφ_bdd hg_cd hg_bnd hg_d1 hg_lp2 hg_unif hg_cauchy
      (fun k ↦ ⟨(hu_props k).2.1, (hu_props k).2.2.1, (hu_props k).2.2.2.1,
        (hu_props k).2.2.2.2.2⟩) hu_conv
  choose w_i hw_ae hw_norm hw_cau using hpiece
  have hglue : ∀ k : ℕ, ∃ v : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4,
      (Wkp.value 4 v : Euc m → ℝ) =ᵐ[volume.restrict Ω] (u_seq k).toAmbientFun ∧
      (∀ i : ι, Wkp.restrictL (hVΩ i) 4 v = w_i i k) ∧
      ‖v‖ ≤ ∑ i : ι, C_p i := fun k ↦ by
    obtain ⟨v, hv_ae, hv_res, hv_norm⟩ :=
      Wkp.exists_glue hVΩ hcov 4 (fun i ↦ w_i i k) (fun i ↦ hw_ae i k)
    refine ⟨v, hv_ae, hv_res, hv_norm.trans ?_⟩
    exact Finset.sum_le_sum fun i _ ↦ hw_norm i k
  choose w_Ω hwΩ_ae hwΩ_res hwΩ_norm using hglue
  have hwΩ_cau : CauchySeq (fun k ↦ w_Ω (σ k)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let K_cnt : ℝ := (Fintype.card ι : ℝ) + 1
    have hK_pos : 0 < K_cnt := by positivity
    have hεi : ∀ i : ι, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N, ‖w_i i (σ k) - w_i i (σ j)‖ < ε / K_cnt :=
      fun i ↦ by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hw_cau i) (ε / K_cnt) (div_pos hε hK_pos)
        exact ⟨N, fun k hk j hj ↦ by simpa [dist_eq_norm] using hN k hk j hj⟩
    choose N_i hN_i using hεi
    let N : ℕ := Finset.univ.sup N_i
    refine ⟨N, fun k hk j hj ↦ ?_⟩
    have hsub_ae : ∀ i : ι, (Wkp.value 4 (w_i i (σ k) - w_i i (σ j)) : Euc m → ℝ)
        =ᵐ[volume.restrict (V i : Set (Euc m))]
        ((u_seq (σ k)).toAmbientFun - (u_seq (σ j)).toAmbientFun) := fun i ↦ by
      have hsub_val : (Wkp.value 4 (w_i i (σ k) - w_i i (σ j)) : Euc m → ℝ)
          =ᵐ[volume.restrict (V i : Set (Euc m))]
          ((Wkp.value 4 (w_i i (σ k)) : Euc m → ℝ) - (Wkp.value 4 (w_i i (σ j)) : Euc m → ℝ)) := by
        simpa only [← Wkp.valueL_apply, map_sub] using
          Lp.coeFn_sub (Wkp.value 4 (w_i i (σ k))) (Wkp.value 4 (w_i i (σ j)))
      filter_upwards [hsub_val, hw_ae i (σ k), hw_ae i (σ j)] with x hx hk_ae hj_ae
      simp only [hx, Pi.sub_apply, hk_ae, hj_ae]
    obtain ⟨d, _, hd_res, hd_norm⟩ :=
      Wkp.exists_glue hVΩ hcov 4 (fun i ↦ w_i i (σ k) - w_i i (σ j)) hsub_ae
    have hdw : w_Ω (σ k) - w_Ω (σ j) = d := by
      refine Wkp.ext_of_restrictL_eq hVΩ hcov 4 fun i ↦ ?_
      rw [map_sub, hwΩ_res (σ k) i, hwΩ_res (σ j) i, hd_res i]
    rw [dist_eq_norm, hdw]
    calc ‖d‖ ≤ ∑ i : ι, ‖w_i i (σ k) - w_i i (σ j)‖ := hd_norm
      _ ≤ ∑ _i : ι, (ε / K_cnt) := Finset.sum_le_sum fun i _ ↦
          (hN_i i k (hk.trans' (Finset.le_sup (Finset.mem_univ i)))
            j (hj.trans' (Finset.le_sup (Finset.mem_univ i)))).le
      _ = (Fintype.card ι : ℝ) * (ε / K_cnt) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ < K_cnt * (ε / K_cnt) := by
          exact mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hK_pos)
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  obtain ⟨uW, huW_tend⟩ := cauchySeq_tendsto_of_complete hwΩ_cau
  have huW_norm : ‖uW‖ ≤ C := by
    have hCsum : ∑ i : ι, C_p i ≤ C :=
      (le_max_right M₃ _).trans (le_add_of_nonneg_right zero_le_one)
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp huW_tend)
      (Eventually.of_forall fun k ↦ (hwΩ_norm (σ k)).trans hCsum)
  refine ⟨uW, ?_, huW_norm⟩
  have hval_tend : Tendsto (fun k ↦ Wkp.value 4 (w_Ω (σ k))) atTop (𝓝 (Wkp.value 4 uW)) := by
    simp_rw [← Wkp.valueL_apply]
    exact (Wkp.valueL 4).continuous.continuousAt.tendsto.comp huW_tend
  let _ : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hΩ.isBounded.measure_lt_top⟩
  have hu_memLp : MemLp u s (volume.restrict Ω) := by
    refine MemLp.of_bound
      (hu_cd3.continuousOn.aestronglyMeasurable hΩ.isOpen.measurableSet) M₃ ?_
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
    have hb0 := hu_b3 0 (Nat.zero_le 3) x hx
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hb0
  let uLp : Lp ℝ s (volume.restrict Ω) := hu_memLp.toLp u
  have hu_lp_tend : Tendsto (fun k ↦ Wkp.value 4 (w_Ω (σ k))) atTop (𝓝 uLp) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let volΩ : ℝ := ((volume.restrict Ω Set.univ) ^ (1 / s.toReal)).toReal + 1
    have hvol_pos : 0 < volΩ := by positivity
    obtain ⟨N, hN⟩ := hu_conv (ε / volΩ) (div_pos hε hvol_pos)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub_ae : ((Wkp.value 4 (w_Ω (σ k)) - uLp : Lp ℝ s (volume.restrict Ω)) : Euc m → ℝ)
        =ᵐ[volume.restrict Ω] fun x ↦ (u_seq (σ k)).toAmbientFun x - u x := by
      filter_upwards [Lp.coeFn_sub (Wkp.value 4 (w_Ω (σ k))) uLp, hwΩ_ae (σ k),
        hu_memLp.coeFn_toLp] with x h1 h2 h3
      dsimp only [uLp] at h1 ⊢
      simp only [h1, Pi.sub_apply, h2, h3]
    have hpt : ∀ᵐ x ∂volume.restrict Ω,
        ‖((Wkp.value 4 (w_Ω (σ k)) - uLp : Lp ℝ s (volume.restrict Ω)) : Euc m → ℝ) x‖ ≤
          ε / volΩ := by
      filter_upwards [hsub_ae, ae_restrict_mem hΩ.isOpen.measurableSet] with x hx_eq hxΩ
      rw [hx_eq, Real.norm_eq_abs]
      have h0 := hN k hk 0 (Nat.zero_le 3) x hxΩ
      have hck0 : ContDiffAt ℝ 0 (u_seq (σ k)).toAmbientFun x :=
        ((u_seq (σ k)).contDiffOn.of_le (by norm_num)).contDiffAt (hΩ.isOpen.mem_nhds hxΩ)
      have hcu0 : ContDiffAt ℝ 0 u x :=
        (hu_cd3.of_le (by norm_num)).contDiffAt (hΩ.isOpen.mem_nhds hxΩ)
      rwa [← iteratedFDeriv_sub_apply hck0 hcu0, norm_iteratedFDeriv_zero,
        Real.norm_eq_abs, Pi.sub_apply] at h0
    have hel : eLpNorm ((Wkp.value 4 (w_Ω (σ k)) - uLp : Lp ℝ s (volume.restrict Ω)) : Euc m → ℝ)
        s (volume.restrict Ω) ≤ ENNReal.ofReal (ε / volΩ) *
          (volume.restrict Ω Set.univ) ^ (1 / s.toReal) := by
      rw [mul_comm, one_div]
      exact eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable _) hpt
    have hn_le : ‖Wkp.value 4 (w_Ω (σ k)) - uLp‖ ≤
        (ε / volΩ) * ((volume.restrict Ω Set.univ) ^ (1 / s.toReal)).toReal := by
      rw [Lp.norm_def]
      refine (ENNReal.toReal_mono ?_ hel).trans_eq ?_
      · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg
          (by positivity) ?_)
        rw [Measure.restrict_apply_univ]
        exact hΩ.isBounded.measure_lt_top.ne
      · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hε.le hvol_pos.le)]
    refine hn_le.trans_lt ?_
    calc (ε / volΩ) * ((volume.restrict Ω Set.univ) ^ (1 / s.toReal)).toReal
        < (ε / volΩ) * volΩ := mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hvol_pos)
      _ = ε := div_mul_cancel₀ ε hvol_pos.ne'
  have heq_Lp : Wkp.value 4 uW = uLp := tendsto_nhds_unique hval_tend hu_lp_tend
  rw [heq_Lp]
  exact hu_memLp.coeFn_toLp

end TauCeti.PDE

end
