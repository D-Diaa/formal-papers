/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.BoundaryHolderLp
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.DirichletExistence
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.SchurBootstrap

import PaperLib.Analysis.Sobolev.ConvexW2sApprox

/-!
# Smooth `W^{2,s}` (`s > n`) Monge–Ampère Approximation and `C^3` Subsequence Extraction

For a classical convex `C^2(Ω) ∩ C^0(closure Ω)` solution `u` of the real Monge–Ampère Dirichlet
problem on a bounded uniformly convex `C^5` domain `Ω ⊆ ℝ^{m+1}` with
`mongeAmpereDet u ∈ [lam, Lam]` represented in `W^{2,s}(Ω)` (`m + 1 < s < ∞`) and `C^5` boundary
data `φ`, this module constructs a sequence of `C^{4,θ/2}(closure Ω)` classical solutions to smooth
approximations and extracts a `C^3(closure Ω)` convergent subsequence under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.PDE.exists_mongeAmpere_w2s_approx_solutions`: produces universal constants
  `(θ, M₃, lam_H, Lam_H, K_g1, K_g1_hol, K_g2Lp)` and, for each triple `(u, φ, gW)`, smooth
  `C^∞` right-hand sides `g k` with uniform `C^{1,θ}` and `W^{2,s}` bounds, classical convex
  `C^{4,θ/2}` solutions `u_seq k` with uniform `C^{3,θ}` and ellipticity bounds, and a strictly
  increasing subsequence `σ` along which `u_seq (σ k)` converges to `u` in `C^3(Ω)`.

## References

* L. Caffarelli, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear second order
  elliptic equations, III: Functions of the eigenvalues of the Hessian*, Acta Math. 155 (1985),
  261–301, `doi:10.1007/bf02392544`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, `doi:10.1007/978-3-642-61798-0`.
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Classics in Applied Mathematics, Vol. 69,
  SIAM, 2011, `doi:10.1137/1.9781611972030`.
-/

noncomputable section

open PaperLib.Sobolev (exists_smooth_w2s_approx_of_bounds)
open TauCeti (Wkp)
open TauCeti.PDE
open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal

namespace PaperLib.PDE

private lemma exists_domainCkHolder_from_c5_bound_lp {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {θ : ℝ≥0} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {Mφ : ℝ} (_hMφ : 0 ≤ Mφ) :
    ∃ Mφ₃ : ℝ≥0,
      ∀ {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 5 φ Ω →
        (∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) →
        ∃ φ₃ : DomainCkHolderSpace 3 θ ⟨Ω, hΩ.isOpen⟩ ℝ,
          (∀ x (hx : x ∈ closure Ω), φ₃ ⟨x, hx⟩ = φ x) ∧ ‖φ₃‖₊ ≤ Mφ₃ := by
  let B : ℝ≥0 := Mφ.toNNReal
  let K : ℝ≥0 := B * (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - θ)
  let Mφ₃ : ℝ≥0 := ((4 : ℝ) * (B : ℝ) + (K : ℝ)).toNNReal
  refine ⟨Mφ₃, fun {φ} hφ_cont hφ_cd hφ_bdd ↦ ?_⟩
  have hloc : LocalCkHolder 3 θ B K φ Ω :=
    localCkHolder_of_contDiffOn_succ_bound hΩ.isOpen hΩ.convex hΩ.isBounded hθ1
      (hφ_cd.of_le (by norm_num))
      fun r hr x hx ↦ (hφ_bdd r (by omega) x hx).trans (Real.le_coe_toNNReal _)
  obtain ⟨φ₃, hφ3_eq, hφ3_norm⟩ :=
    exists_domainCkHolder_of_localCkHolder hΩ.isOpen hΩ.convex hθ hloc
  have hcl : EqOn φ₃.toAmbientFun φ (closure Ω) := by
    intro x hx
    have hF : Continuous (fun z : closure Ω ↦ φ₃.toAmbientFun z.1) :=
      continuousOn_iff_continuous_domRestrict.1 φ₃.continuousOn_closure
    have hG : Continuous (fun z : closure Ω ↦ φ z.1) :=
      continuousOn_iff_continuous_domRestrict.1 hφ_cont
    have hcl_s : IsClosed {z : closure Ω | φ₃.toAmbientFun z.1 = φ z.1} := isClosed_eq hF hG
    have hsub : {z : closure Ω | z.1 ∈ Ω} ⊆ {z : closure Ω | φ₃.toAmbientFun z.1 = φ z.1} :=
      fun z hz ↦ by
        change φ₃.toAmbientFun z.1 = φ z.1
        rw [φ₃.toAmbientFun_of_mem (subset_closure hz), DomainCkHolderSpace.toFun_eq_coe,
          hφ3_eq z.1 hz]
    have hmem : (⟨x, hx⟩ : closure Ω) ∈ closure {z : closure Ω | z.1 ∈ Ω} := by
      rw [(dense_open_in_closure Ω).closure_eq]
      exact mem_univ _
    exact closure_minimal hsub hcl_s hmem
  refine ⟨φ₃, fun x hx ↦ ?_, ?_⟩
  · have h := hcl hx
    rwa [φ₃.toAmbientFun_of_mem hx, DomainCkHolderSpace.toFun_eq_coe] at h
  · rw [← NNReal.coe_le_coe, coe_nnNorm]
    have h4 : ((3 + 1 : ℕ) : ℝ) * (B : ℝ) + (K : ℝ) = (4 : ℝ) * (B : ℝ) + (K : ℝ) := by norm_num
    rw [h4] at hφ3_norm
    exact hφ3_norm.trans (Real.le_coe_toNNReal _)

/-- **Smooth `C^{4,θ/2}` approximation sequence and `C³(closure Ω)` limit to `u`**:
given `u, φ, gW` satisfying the hypotheses of `mongeAmpere_global_w4p_regularity`, constructs:
- universal constants `(θ, M₃, lam_H, Lam_H, K_g1, K_g1_hol, K_g2Lp)` independent of `(u, φ, gW)`,
- smooth RHS `g : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ` and smooth convex Dirichlet solutions
  `u_seq : ℕ → DomainCkHolderSpace 4 (θ / 2) ⟨Ω, hΩ.isOpen⟩ ℝ`,
- a strictly increasing subsequence `σ : ℕ → ℕ` such that `u_seq (σ k)` converges uniformly with
  derivatives through order `3` on `closure Ω` to `u`, hence `ContDiffOn ℝ 3 u Ω` and
  `∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ M₃`. -/
public theorem exists_mongeAmpere_w2s_approx_solutions {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : ((m + 1 : ℕ) : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {lam Lam Mg Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMg : 0 ≤ Mg) (hMφ : 0 ≤ Mφ) :
    ∃ (θ : ℝ≥0) (M₃ lam_H Lam_H K_g1 K_g1_hol K_g2Lp : ℝ),
      0 < θ ∧ θ < 1 ∧ 0 < M₃ ∧ 0 < lam_H ∧ lam_H ≤ Lam_H ∧
      0 ≤ K_g1 ∧ 0 ≤ K_g1_hol ∧ 0 ≤ K_g2Lp ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (gW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        (Wkp.value 2 gW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
          mongeAmpereDet u →
        ‖gW‖ ≤ Mg →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 5 φ Ω →
        (∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        ContDiffOn ℝ 3 u Ω ∧ (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ M₃) ∧
        ∃ (g : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
          (g_cl : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
          (Dg_cl : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ))
          (u_seq : ℕ → DomainCkHolderSpace 4 (θ / 2) ⟨Ω, hΩ.isOpen⟩ ℝ)
          (σ : ℕ → ℕ),
          StrictMono σ ∧
          ContinuousOn g_cl (closure Ω) ∧ EqOn g_cl (mongeAmpereDet u) Ω ∧
          (∀ x ∈ closure Ω, lam ≤ g_cl x ∧ g_cl x ≤ Lam) ∧
          ContinuousOn Dg_cl (closure Ω) ∧
          (∀ k, ContDiff ℝ ∞ (g k)) ∧
          (∀ k, ∀ x ∈ closure Ω, lam / 2 ≤ g k x ∧ g k x ≤ Lam + lam / 2) ∧
          (∀ k, ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ 1 (g k) x‖ ≤ K_g1) ∧
          (∀ k, HolderOnWith K_g1_hol.toNNReal θ (iteratedFDeriv ℝ 1 (g k)) (closure Ω)) ∧
          (∀ k, lpNorm (iteratedFDeriv ℝ 2 (g k)) s (volume.restrict Ω) ≤ K_g2Lp) ∧
          (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x ∈ closure Ω,
            |g k x - g_cl x| ≤ ε ∧ ‖fderiv ℝ (g k) x - Dg_cl x‖ ≤ ε) ∧
          (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
            lpNorm (iteratedFDeriv ℝ 2 (g k - g j)) s (volume.restrict Ω) ≤ ε) ∧
          (∀ k, ConvexOn ℝ Ω (u_seq k).toAmbientFun ∧
            (∀ z (hz : z ∈ frontier Ω), (u_seq k) ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
            (∀ x ∈ Ω, mongeAmpereDet (u_seq k).toAmbientFun x = g k x) ∧
            (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j (u_seq k).toAmbientFun x‖ ≤ M₃) ∧
            HolderOnWith M₃.toNNReal θ (iteratedFDeriv ℝ 3 (u_seq k).toAmbientFun) Ω ∧
            UniformlyEllipticOn Ω (mongeAmpereHessian (u_seq k).toAmbientFun) lam_H Lam_H) ∧
          (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≤ 3, ∀ x ∈ Ω,
            ‖iteratedFDeriv ℝ j (u_seq (σ k)).toAmbientFun x - iteratedFDeriv ℝ j u x‖ ≤ ε) := by
  obtain ⟨αM, K_g1, K_g1_hol0, K_g2Lp, hαM_pos, hαM_lt, hKg1_nn, hKg1_hol0, hKg2_nn, happrox⟩ :=
    exists_smooth_w2s_approx_of_bounds hΩ.dim_pos hΩ.isOpen hΩ.isBounded hΩ.convex hs hs_top
      hlam hMg
  have hc_g : (0 : ℝ) < lam / 2 := half_pos hlam
  have hCg : lam / 2 ≤ Lam + lam / 2 := by linarith
  obtain ⟨γ₀, C₂, M₂, lam_H, Lam_H, _, _, hγ₀_pos, hγ₀_lt, hM₂_pos, hlamH, hLamH, _, _, hEK_lp⟩ :=
    exists_mongeAmpere_c2gamma_bound_lp hΩ hs hs_top hc_g hCg hKg1_nn hKg2_nn hMφ
  let θ : ℝ≥0 := min γ₀ αM
  have hθ_pos : 0 < θ := lt_min hγ₀_pos hαM_pos
  have hθ_lt : θ < 1 := (min_le_left _ _).trans_lt hγ₀_lt
  have hθ_le_γ : θ ≤ γ₀ := min_le_left _ _
  have hθ_le_α : θ ≤ αM := min_le_right _ _
  let diam_pow_γ : ℝ := (Metric.diam Ω) ^ ((γ₀ : ℝ) - (θ : ℝ))
  let diam_pow_α : ℝ := (Metric.diam Ω) ^ ((αM : ℝ) - (θ : ℝ))
  let C₂_θ : ℝ := (C₂ : ℝ) * max diam_pow_γ 1
  let K_g1_hol : ℝ := K_g1_hol0 * max diam_pow_α 1
  have hKg1_hol_nn : 0 ≤ K_g1_hol := mul_nonneg hKg1_hol0 (le_trans zero_le_one (le_max_right _ _))
  let M_u2θ : ℝ≥0 := ((3 : ℝ) * M₂ + C₂_θ + 1).toNNReal
  let C_g_max : ℝ := max (Lam + lam / 2) (max K_g1 K_g1_hol)
  let B_gθ : ℝ≥0 := C_g_max.toNNReal
  let K_gθ : ℝ≥0 := C_g_max.toNNReal
  obtain ⟨Mφ₃, hφ3⟩ := exists_domainCkHolder_from_c5_bound_lp hΩ hθ_pos hθ_lt.le hMφ
  obtain ⟨ι, hfin, S, hcov⟩ :=
    exists_mongeAmpere_shift_cover (k := 1) le_rfl (by omega) hΩ hθ_pos hθ_lt.le
  choose B_idx K_idx hS_idx using fun idx : ι ↦
    exists_mongeAmpere_shift_c2holder hΩ hθ_pos hθ_lt (S idx) hlamH hLamH hc_g hCg
      M_u2θ B_gθ K_gθ Mφ₃
  let B_d : ℝ≥0 := Finset.univ.sup B_idx
  let K_d : ℝ≥0 := Finset.univ.sup K_idx
  obtain ⟨M₃_cov, hM₃_cov_pos, hpatch⟩ := hcov hlamH hLamH M_u2θ M_u2θ B_d K_d B_gθ K_gθ
  let M₃ : ℝ := max M₃_cov 1
  have hM₃_pos : 0 < M₃ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let θ' : ℝ≥0 := θ / 2
  have hθ'_pos : 0 < θ' := half_pos hθ_pos
  have hθ'_lt : θ' < θ := half_lt_self hθ_pos
  have hθ'_lt1 : θ' < 1 := hθ'_lt.trans hθ_lt
  refine ⟨θ, M₃, lam_H, Lam_H, K_g1, K_g1_hol, K_g2Lp,
    hθ_pos, hθ_lt, hM₃_pos, hlamH, hLamH, hKg1_nn, hKg1_hol_nn, hKg2_nn, ?_⟩
  classical
  intro u φ gW hu_cont hu_cd hu_conv0 hdet_bnd hgW_ae hgW_norm hφ_cont hφ_cd hφ_bdd hbdry
  have hdet_cont : ContinuousOn (mongeAmpereDet u) Ω := by
    have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) Ω :=
      ((hu_cd.fderiv_of_isOpen (m := 1) hΩ.isOpen (by norm_num)).fderiv_of_isOpen (m := 0)
        hΩ.isOpen (by norm_num)).continuousOn
    have hH : ContinuousOn (mongeAmpereHessian u) Ω :=
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
        simp only [mongeAmpereHessian_apply]
        exact ((ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single j 1)).continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
            (EuclideanSpace.single i 1)).continuous.comp_continuousOn hD2))
    exact (continuous_id.matrix_det.comp_continuousOn hH).congr fun x _ ↦
      (det_mongeAmpereHessian u x).symm
  obtain ⟨g, g_cl, Dg_cl, hg_cl_c, hg_cl_eq, hg_cl_bnd, hDg_cl_c, hg_cd, hg_bnd, hg_d1, hg_hol0,
      hg_lp2, hg_unif, hg_cauchy⟩ :=
    happrox gW hdet_cont hdet_bnd hgW_ae hgW_norm
  have hg_hol : ∀ k, HolderOnWith K_g1_hol.toNNReal θ (iteratedFDeriv ℝ 1 (g k)) (closure Ω) :=
    fun k ↦ by
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      have h0 := (hg_hol0 k).dist_le hx hy
      rw [dist_eq_norm, Real.coe_toNNReal K_g1_hol0 hKg1_hol0] at h0
      rw [dist_eq_norm, Real.coe_toNNReal K_g1_hol hKg1_hol_nn]
      by_cases hxy : x = y
      · subst hxy; simp [Real.zero_rpow (NNReal.coe_ne_zero.mpr hθ_pos.ne')]
      · have hdist_pos : 0 < dist x y := dist_pos.2 hxy
        have hle_diam : dist x y ≤ Metric.diam Ω := by
          rw [← Metric.diam_closure]
          exact Metric.dist_le_diam_of_mem hΩ.isBounded.isCompact_closure.isBounded hx hy
        have hsplit :
            dist x y ^ (αM : ℝ) = dist x y ^ ((αM : ℝ) - (θ : ℝ)) * dist x y ^ (θ : ℝ) := by
          rw [← Real.rpow_add hdist_pos]
          ring_nf
        have hpow : dist x y ^ ((αM : ℝ) - (θ : ℝ)) ≤ diam_pow_α :=
          Real.rpow_le_rpow dist_nonneg hle_diam (sub_nonneg.2 hθ_le_α)
        calc ‖iteratedFDeriv ℝ 1 (g k) x - iteratedFDeriv ℝ 1 (g k) y‖
            ≤ K_g1_hol0 * dist x y ^ (αM : ℝ) := h0
          _ = K_g1_hol0 * (dist x y ^ ((αM : ℝ) - (θ : ℝ)) * dist x y ^ (θ : ℝ)) := by rw [hsplit]
          _ ≤ K_g1_hol0 * (max diam_pow_α 1 * dist x y ^ (θ : ℝ)) := by
              gcongr; exact hpow.trans (le_max_left _ _)
          _ = K_g1_hol * dist x y ^ (θ : ℝ) := by dsimp [K_g1_hol]; ring
  have hD_ex : ∀ k : ℕ, ∃ gk_dom : DomainCkHolderSpace 2 θ' ⟨Ω, hΩ.isOpen⟩ ℝ,
      (∀ x (hx : x ∈ Ω), gk_dom ⟨x, subset_closure hx⟩ = g k x) ∧
      (∀ x (hx : x ∈ Ω), lam / 2 ≤ gk_dom ⟨x, subset_closure hx⟩) := fun k ↦ by
    obtain ⟨B_k, K_k, hloc_k⟩ := exists_localCkHolder_of_contDiff_global (k := 2)
      hΩ.isBounded hθ'_lt1.le ((hg_cd k).of_le (by simp))
    obtain ⟨gk_dom, hgk_eq, _⟩ :=
      exists_domainCkHolder_of_localCkHolder hΩ.isOpen hΩ.convex hθ'_pos hloc_k
    refine ⟨gk_dom, hgk_eq, fun x hx ↦ ?_⟩
    rw [hgk_eq x hx]
    exact (hg_bnd k x (subset_closure hx)).1
  choose gk_dom hgk_dom_eq hgk_dom_low using hD_ex
  have hsol_ex : ∀ k : ℕ, ∃ uk : DomainCkHolderSpace 4 θ' ⟨Ω, hΩ.isOpen⟩ ℝ,
      ConvexOn ℝ Ω uk.toAmbientFun ∧
      (∀ z (hz : z ∈ frontier Ω), uk ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
      (∀ x ∈ Ω, mongeAmpereDet uk.toAmbientFun x = g k x) := fun k ↦ by
    obtain ⟨uk, ⟨huk_conv, huk_fr, huk_det⟩, -⟩ := existsUnique_mongeAmpere_dirichlet_c4alpha hΩ
      hθ'_pos hθ'_lt1 hMφ hφ_cont hφ_cd hφ_bdd (gk_dom k) hc_g (hgk_dom_low k)
    exact ⟨uk, huk_conv, huk_fr, fun x hx ↦ (huk_det x hx).trans (hgk_dom_eq k x hx)⟩
  choose u_seq hu_conv hu_fr hu_det using hsol_ex
  obtain ⟨φ₃, hφ3_cl, hφ3_nn⟩ := hφ3 hφ_cont hφ_cd hφ_bdd
  have hu_props : ∀ k : ℕ,
      (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j (u_seq k).toAmbientFun x‖ ≤ M₃) ∧
      HolderOnWith M₃.toNNReal θ (iteratedFDeriv ℝ 3 (u_seq k).toAmbientFun) Ω ∧
      UniformlyEllipticOn Ω (mongeAmpereHessian (u_seq k).toAmbientFun) lam_H Lam_H ∧
      ∃ v : DomainCkHolderSpace 3 θ ⟨Ω, hΩ.isOpen⟩ ℝ,
        (∀ x (hx : x ∈ closure Ω), v ⟨x, hx⟩ = (u_seq k) ⟨x, hx⟩) ∧ ‖v‖ ≤ M₃ := fun k ↦ by
    let uk := u_seq k
    have huk_c : ContinuousOn uk.toAmbientFun (closure Ω) := uk.continuousOn_closure
    have huk_cd4 : ContDiffOn ℝ 4 uk.toAmbientFun Ω := uk.contDiffOn
    let D1u : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) :=
      fun x ↦ if hx : x ∈ closure Ω then
        continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ
          (uk.iteratedFDeriv ⟨1, by omega⟩ ⟨x, hx⟩) else 0
    have hD1u_c : ContinuousOn D1u (closure Ω) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous (fun z : closure Ω ↦
          continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ
            (uk.iteratedFDeriv ⟨1, by omega⟩ z)) :=
        (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ).continuous.comp
          (uk.iteratedFDeriv ⟨1, by omega⟩).continuous
      refine hc.congr fun z ↦ ?_
      change continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ
        (uk.iteratedFDeriv ⟨1, by omega⟩ z) = D1u z.1
      cases z with
      | mk x hx =>
        have hx' : x ∈ closure Ω := hx
        simp only [D1u, hx', ↓reduceDIte]
    have hD1u_eq : ∀ x ∈ Ω, D1u x = fderiv ℝ uk.toAmbientFun x := fun x hx ↦ by
      have hx' : x ∈ closure Ω := subset_closure hx
      simp only [D1u, hx', ↓reduceDIte]
      have h1 : uk.iteratedFDeriv ⟨1, by omega⟩ ⟨x, hx'⟩ =
          iteratedFDeriv ℝ 1 uk.toAmbientFun x :=
        (uk.iteratedFDeriv_toAmbientFun_eq ⟨1, by omega⟩ hx).symm
      rw [h1]
      ext v
      simp
    let e1 : (EuclideanSpace ℝ (Fin (m + 1)) [×1]→L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) :=
      (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin (m + 1)))
        ℝ).toLinearIsometry.toContinuousLinearMap
    let e0 : (EuclideanSpace ℝ (Fin (m + 1)) [×2]→L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) [×1]→L[ℝ] ℝ) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin (m + 1)))
        ℝ).toLinearIsometry.toContinuousLinearMap
    let e2 : (EuclideanSpace ℝ (Fin (m + 1)) [×2]→L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (m + 1)))
        (EuclideanSpace ℝ (Fin (m + 1)) [×1]→L[ℝ] ℝ)
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) e1).comp e0
    let D2u : EuclideanSpace ℝ (Fin (m + 1)) →
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) :=
      fun x ↦ if hx : x ∈ closure Ω then e2 (uk.iteratedFDeriv ⟨2, by omega⟩ ⟨x, hx⟩) else 0
    have hD2u_c : ContinuousOn D2u (closure Ω) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (e2.continuous.comp (uk.iteratedFDeriv ⟨2, by omega⟩).continuous).congr fun z ↦ ?_
      change e2 (uk.iteratedFDeriv ⟨2, by omega⟩ z) = D2u z.1
      cases z with
      | mk x hx =>
        have hx' : x ∈ closure Ω := hx
        simp only [D2u, hx', ↓reduceDIte]
    have hD2u_eq : ∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ uk.toAmbientFun) x := fun x hx ↦ by
      have hx' : x ∈ closure Ω := subset_closure hx
      simp only [D2u, hx', ↓reduceDIte]
      have h2 : uk.iteratedFDeriv ⟨2, by omega⟩ ⟨x, hx'⟩ =
          iteratedFDeriv ℝ 2 uk.toAmbientFun x :=
        (uk.iteratedFDeriv_toAmbientFun_eq ⟨2, by omega⟩ hx).symm
      rw [h2]
      ext v w
      change (iteratedFDeriv ℝ 2 uk.toAmbientFun x) (Fin.cons v (Fin.snoc 0 w)) =
        fderiv ℝ (fderiv ℝ uk.toAmbientFun) x v w
      simp [iteratedFDeriv_two_apply]
    have hgk_cd2 : ContDiffOn ℝ 2 (g k) Ω := ((hg_cd k).of_le (by simp)).contDiffOn
    have hgk_bnd_Ω : ∀ x ∈ Ω, lam / 2 ≤ g k x ∧ g k x ≤ Lam + lam / 2 :=
      fun x hx ↦ hg_bnd k x (subset_closure hx)
    have hgk_d1_Ω : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 (g k) x‖ ≤ K_g1 :=
      fun x hx ↦ hg_d1 k x (subset_closure hx)
    have hgk_elp : eLpNorm (iteratedFDeriv ℝ 2 (g k)) s (volume.restrict Ω) ≤
        ENNReal.ofReal K_g2Lp := by
      have hcont2 : Continuous (iteratedFDeriv ℝ 2 (g k)) :=
        (hg_cd k).continuous_iteratedFDeriv (by simp)
      obtain ⟨B2, hB2⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
        hcont2.continuousOn
      have : IsFiniteMeasure (volume.restrict Ω) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
      have hmem2 : MemLp (iteratedFDeriv ℝ 2 (g k)) s (volume.restrict Ω) :=
        MemLp.of_bound hcont2.aestronglyMeasurable B2
          ((ae_restrict_mem hΩ.isOpen.measurableSet).mono fun x hx ↦ hB2 x (subset_closure hx))
      rw [← ENNReal.ofReal_toReal hmem2.eLpNorm_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (hg_lp2 k)
    have hgk_loc1 : LocalCkHolder 1 θ B_gθ K_gθ (g k) Ω :=
      { contDiffOn := ((hg_cd k).of_le (by simp)).contDiffOn
        norm_le := fun r hr x hx ↦ by
          rw [Real.coe_toNNReal C_g_max (by positivity)]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
          · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg
              (le_trans hc_g.le (hgk_bnd_Ω x hx).1)]
            exact (hgk_bnd_Ω x hx).2.trans (le_max_left _ _)
          · exact (hgk_d1_Ω x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
        holder := by
          refine ((hg_hol k).mono subset_closure).mono_const ?_
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal K_g1_hol hKg1_hol_nn,
            Real.coe_toNNReal C_g_max (by positivity)]
          exact (le_max_right _ _).trans (le_max_right _ _) }
    have hfr_uk : EqOn uk.toAmbientFun φ (frontier Ω) := fun z hz ↦ by
      rw [uk.toAmbientFun_of_mem (frontier_subset_closure hz), DomainCkHolderSpace.toFun_eq_coe]
      exact hu_fr k z hz
    obtain ⟨huk_c2, huk_hol, huk_ell, _⟩ := hEK_lp huk_c huk_cd4 (hu_conv k) hD1u_c hD1u_eq
      hD2u_c hD2u_eq hgk_cd2 hgk_bnd_Ω (hu_det k) hgk_d1_Ω hgk_elp hφ_cont
      (hφ_cd.of_le (by norm_num)) (fun j hj x hx ↦ hφ_bdd j (by omega) x hx) hfr_uk
    have huk_hol_θ : HolderOnWith C₂_θ.toNNReal θ (iteratedFDeriv ℝ 2 uk.toAmbientFun) Ω := by
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      have h0 := huk_hol.dist_le hx hy
      rw [dist_eq_norm, Real.coe_toNNReal C₂_θ (by positivity)]
      rw [dist_eq_norm] at h0
      by_cases hxy : x = y
      · subst hxy; simp [Real.zero_rpow (NNReal.coe_ne_zero.mpr hθ_pos.ne')]
      · have hdist_pos : 0 < dist x y := dist_pos.2 hxy
        have hle_diam : dist x y ≤ Metric.diam Ω := Metric.dist_le_diam_of_mem hΩ.isBounded hx hy
        have hsplit :
            dist x y ^ (γ₀ : ℝ) = dist x y ^ ((γ₀ : ℝ) - (θ : ℝ)) * dist x y ^ (θ : ℝ) := by
          rw [← Real.rpow_add hdist_pos]; ring_nf
        have hpow : dist x y ^ ((γ₀ : ℝ) - (θ : ℝ)) ≤ diam_pow_γ :=
          Real.rpow_le_rpow dist_nonneg hle_diam (sub_nonneg.2 hθ_le_γ)
        calc ‖iteratedFDeriv ℝ 2 uk.toAmbientFun x - iteratedFDeriv ℝ 2 uk.toAmbientFun y‖
            ≤ (C₂ : ℝ) * dist x y ^ (γ₀ : ℝ) := h0
          _ = (C₂ : ℝ) * (dist x y ^ ((γ₀ : ℝ) - (θ : ℝ)) * dist x y ^ (θ : ℝ)) := by rw [hsplit]
          _ ≤ (C₂ : ℝ) * (max diam_pow_γ 1 * dist x y ^ (θ : ℝ)) := by
              gcongr; exact hpow.trans (le_max_left _ _)
          _ = C₂_θ * dist x y ^ (θ : ℝ) := by dsimp [C₂_θ]; ring
    have hu_loc2θ : LocalCkHolder 2 θ M₂.toNNReal C₂_θ.toNNReal uk.toAmbientFun Ω :=
      { contDiffOn := huk_cd4.of_le (by norm_num)
        norm_le := fun r hr x hx ↦ (huk_c2 r hr x hx).trans (Real.le_coe_toNNReal _)
        holder := huk_hol_θ }
    obtain ⟨u₂θ, hu2θ_eq, hu2θ_norm⟩ :=
      exists_domainCkHolder_of_localCkHolder hΩ.isOpen hΩ.convex hθ_pos hu_loc2θ
    have hu2θ_cl : ∀ x (hx : x ∈ closure Ω), u₂θ ⟨x, hx⟩ = uk ⟨x, hx⟩ := by
      have hF : Continuous (fun z : closure Ω ↦ u₂θ.toAmbientFun z.1) :=
        continuousOn_iff_continuous_domRestrict.1 u₂θ.continuousOn_closure
      have hG : Continuous (fun z : closure Ω ↦ uk.toAmbientFun z.1) :=
        continuousOn_iff_continuous_domRestrict.1 uk.continuousOn_closure
      have hcl_s : IsClosed {z : closure Ω | u₂θ.toAmbientFun z.1 = uk.toAmbientFun z.1} :=
        isClosed_eq hF hG
      have hsub : {z : closure Ω | z.1 ∈ Ω} ⊆
          {z : closure Ω | u₂θ.toAmbientFun z.1 = uk.toAmbientFun z.1} := fun z hz ↦ by
        change u₂θ.toAmbientFun z.1 = uk.toAmbientFun z.1
        rw [u₂θ.toAmbientFun_of_mem (subset_closure hz), DomainCkHolderSpace.toFun_eq_coe,
          hu2θ_eq z.1 hz]
      have hmem : ∀ z : closure Ω, z ∈ closure {w : closure Ω | w.1 ∈ Ω} := fun z ↦ by
        rw [(dense_open_in_closure Ω).closure_eq]; exact mem_univ _
      intro x hx
      have h : u₂θ.toAmbientFun x = uk.toAmbientFun x :=
        closure_minimal hsub hcl_s (hmem ⟨x, hx⟩)
      rwa [u₂θ.toAmbientFun_of_mem hx, uk.toAmbientFun_of_mem hx,
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe] at h
    have hu2θ_nn : ‖u₂θ‖₊ ≤ M_u2θ := by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      have h3 : ((2 + 1 : ℕ) : ℝ) * (M₂.toNNReal : ℝ) + (C₂_θ.toNNReal : ℝ) =
          (3 : ℝ) * M₂ + C₂_θ := by
        rw [Real.coe_toNNReal _ hM₂_pos.le, Real.coe_toNNReal _ (by positivity)]; norm_num
      rw [h3] at hu2θ_norm
      exact hu2θ_norm.trans ((by linarith : (3 : ℝ) * M₂ + C₂_θ ≤ (3 : ℝ) * M₂ + C₂_θ + 1).trans
        (Real.le_coe_toNNReal _))
    have hu2θ_eq_amb : EqOn u₂θ.toAmbientFun uk.toAmbientFun Ω := fun x hx ↦ by
      rw [u₂θ.toAmbientFun_of_mem (subset_closure hx), uk.toAmbientFun_of_mem (subset_closure hx),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
        hu2θ_cl x (subset_closure hx)]
    have hu2θ_cd3 : ContDiffOn ℝ 3 u₂θ.toAmbientFun Ω :=
      (huk_cd4.of_le (by norm_num)).congr hu2θ_eq_amb
    have hu2θ_hess : ∀ x ∈ Ω, mongeAmpereHessian u₂θ.toAmbientFun x =
        mongeAmpereHessian uk.toAmbientFun x := fun x hx ↦ by
      have hev : u₂θ.toAmbientFun =ᶠ[𝓝 x] uk.toAmbientFun :=
        Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ hu2θ_eq_amb hy
      ext i j
      rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, hev.fderiv.fderiv_eq]
    have hu2θ_ell : UniformlyEllipticOn Ω (mongeAmpereHessian u₂θ.toAmbientFun) lam_H Lam_H := by
      rw [uniformlyEllipticOn_iff] at huk_ell ⊢
      exact ⟨huk_ell.1, huk_ell.2.1, fun x hx ↦ by rw [hu2θ_hess x hx]; exact huk_ell.2.2 hx⟩
    have hu2θ_det : ∀ x ∈ Ω, mongeAmpereDet u₂θ.toAmbientFun x = g k x := fun x hx ↦ by
      rw [← det_mongeAmpereHessian, hu2θ_hess x hx, det_mongeAmpereHessian, hu_det k x hx]
    have hu2θ_bdry : ∀ z (hz : z ∈ frontier Ω),
        u₂θ ⟨z, frontier_subset_closure hz⟩ = φ₃ ⟨z, frontier_subset_closure hz⟩ := fun z hz ↦ by
      rw [hu2θ_cl z (frontier_subset_closure hz), hu_fr k z hz,
        hφ3_cl z (frontier_subset_closure hz)]
    have hu2θ_loc : LocalCkHolder 2 θ M_u2θ M_u2θ u₂θ.toAmbientFun Ω :=
      (LocalCkHolder.of_domainCkHolder u₂θ).mono Subset.rfl hu2θ_nn hu2θ_nn
    have hdir : ∀ idx : ι, LocalCkHolder 2 θ B_d K_d
        (fun x ↦ fderiv ℝ u₂θ.toAmbientFun x ((S idx).X x)) Ω := fun idx ↦
      (hS_idx idx hu2θ_nn hφ3_nn hu2θ_cd3 hu2θ_ell hgk_loc1 hgk_bnd_Ω hu2θ_det hu2θ_bdry).mono
        Subset.rfl (Finset.le_sup (f := B_idx) (Finset.mem_univ idx))
        (Finset.le_sup (f := K_idx) (Finset.mem_univ idx))
    obtain ⟨v, hv_eq, hv_norm⟩ := hpatch hu2θ_ell hu2θ_loc hgk_loc1 hu2θ_det hdir
    have hv_cl : ∀ x (hx : x ∈ closure Ω), v ⟨x, hx⟩ = uk ⟨x, hx⟩ := by
      have hF : Continuous (fun z : closure Ω ↦ v.toAmbientFun z.1) :=
        continuousOn_iff_continuous_domRestrict.1 v.continuousOn_closure
      have hG : Continuous (fun z : closure Ω ↦ uk.toAmbientFun z.1) :=
        continuousOn_iff_continuous_domRestrict.1 uk.continuousOn_closure
      have hcl_s : IsClosed {z : closure Ω | v.toAmbientFun z.1 = uk.toAmbientFun z.1} :=
        isClosed_eq hF hG
      have hsub : {z : closure Ω | z.1 ∈ Ω} ⊆
          {z : closure Ω | v.toAmbientFun z.1 = uk.toAmbientFun z.1} := fun z hz ↦ by
        change v.toAmbientFun z.1 = uk.toAmbientFun z.1
        rw [v.toAmbientFun_of_mem (subset_closure hz), uk.toAmbientFun_of_mem (subset_closure hz),
          DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
          hv_eq z.1 hz, u₂θ.toAmbientFun_of_mem (subset_closure hz),
          DomainCkHolderSpace.toFun_eq_coe, hu2θ_cl z.1 (subset_closure hz)]
      have hmem : ∀ z : closure Ω, z ∈ closure {w : closure Ω | w.1 ∈ Ω} := fun z ↦ by
        rw [(dense_open_in_closure Ω).closure_eq]; exact mem_univ _
      intro x hx
      have h : v.toAmbientFun x = uk.toAmbientFun x :=
        closure_minimal hsub hcl_s (hmem ⟨x, hx⟩)
      rwa [v.toAmbientFun_of_mem hx, uk.toAmbientFun_of_mem hx,
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe] at h
    have hv_norm3 : ‖v‖ ≤ M₃ := hv_norm.trans (le_max_left _ _)
    have hv_eq_amb : EqOn v.toAmbientFun uk.toAmbientFun Ω := fun x hx ↦ by
      rw [v.toAmbientFun_of_mem (subset_closure hx), uk.toAmbientFun_of_mem (subset_closure hx),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
        hv_cl x (subset_closure hx)]
    have heq_iter : ∀ j : ℕ, ∀ x ∈ Ω,
        iteratedFDeriv ℝ j uk.toAmbientFun x = iteratedFDeriv ℝ j v.toAmbientFun x := fun j x hx ↦
      (Filter.EventuallyEq.iteratedFDeriv ℝ
        (Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ (hv_eq_amb hy).symm)
        j).self_of_nhds
    refine ⟨fun j hj x hx ↦ ?_, ?_, huk_ell, v, hv_cl, hv_norm3⟩
    · rw [heq_iter j x hx]
      exact (v.norm_iteratedFDeriv_apply_le hj hx).trans hv_norm3
    · refine (holderOnWith_congr v.holderOnWith_iteratedFDeriv (fun x hx ↦ ?_)).mono_const ?_
      · change iteratedFDeriv ℝ 3 (u_seq k).toAmbientFun x = iteratedFDeriv ℝ 3 v.toAmbientFun x
        exact heq_iter 3 x hx
      · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M₃ hM₃_pos.le]
        exact hv_norm3
  choose hu_b3 hu_h3 hu_ell v hv_cl hv_norm3 using hu_props
  let incl : DomainCkHolderSpace 3 θ ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 3 θ' ⟨Ω, hΩ.isOpen⟩ ℝ :=
    DomainCkHolderSpace.inclusionExponentL hΩ.isBounded hθ'_lt.le
  obtain ⟨K₀, hK₀_cpt, hK₀_nhds⟩ := DomainCkHolderSpace.isCompactOperator_inclusionExponentL
    (k := 3) (U := ⟨Ω, hΩ.isOpen⟩) (F := ℝ) hΩ.isBounded hΩ.convex hθ'_lt
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.mem_nhds_iff.1 hK₀_nhds
  let c_sc : ℝ := 2 * (M₃ + 1) / ε₀
  have hc_sc_pos : 0 < c_sc := by positivity
  have hcpt_img :
      IsCompact ((fun f : DomainCkHolderSpace 3 θ' ⟨Ω, hΩ.isOpen⟩ ℝ ↦ c_sc • f) '' K₀) :=
    hK₀_cpt.image (continuous_const.smul continuous_id)
  have hmem_img : ∀ k : ℕ, incl (v k) ∈
      (fun f : DomainCkHolderSpace 3 θ' ⟨Ω, hΩ.isOpen⟩ ℝ ↦ c_sc • f) '' K₀ := fun k ↦ by
    have hball : c_sc⁻¹ • v k ∈ ball (0 : DomainCkHolderSpace 3 θ ⟨Ω, hΩ.isOpen⟩ ℝ) ε₀ := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc_sc_pos.le)]
      have h1 : c_sc⁻¹ * ‖v k‖ ≤ c_sc⁻¹ * M₃ :=
        mul_le_mul_of_nonneg_left (hv_norm3 k) (inv_nonneg.2 hc_sc_pos.le)
      have h2 : c_sc⁻¹ * M₃ < ε₀ := by
        have heq : c_sc⁻¹ * M₃ = ε₀ * (M₃ / (2 * (M₃ + 1))) := by
          dsimp only [c_sc]; field_simp [hε₀_pos.ne']
        rw [heq]
        refine mul_lt_of_lt_one_right hε₀_pos ?_
        rw [div_lt_one (by linarith)]
        linarith
      exact h1.trans_lt h2
    refine ⟨incl (c_sc⁻¹ • v k), hε₀_sub hball, ?_⟩
    dsimp only
    rw [map_smul, smul_smul, mul_inv_cancel₀ hc_sc_pos.ne', one_smul]
  obtain ⟨v_lim, -, σ, hσ, hv_lim_tend⟩ := hcpt_img.tendsto_subseq hmem_img
  have hv_lim_pt : ∀ x (hx : x ∈ closure Ω),
      Tendsto (fun k ↦ (u_seq (σ k)) ⟨x, hx⟩) atTop (𝓝 (v_lim ⟨x, hx⟩)) := fun x hx ↦ by
    refine (tendsto_eval_of_tendsto_domainCk hΩ.isOpen hv_lim_tend ⟨x, hx⟩).congr fun k ↦ ?_
    change incl (v (σ k)) ⟨x, hx⟩ = (u_seq (σ k)) ⟨x, hx⟩
    rw [DomainCkHolderSpace.inclusionExponentL_apply, hv_cl]
  have hv_lim_conv : ConvexOn ℝ Ω v_lim.toAmbientFun := by
    refine ⟨hΩ.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hxcl : x ∈ closure Ω := subset_closure hx
    have hycl : y ∈ closure Ω := subset_closure hy
    have hzcl : a • x + b • y ∈ closure Ω := subset_closure (hΩ.convex hx hy ha hb hab)
    have hconv_k : ∀ k : ℕ,
        (u_seq (σ k)) ⟨a • x + b • y, hzcl⟩ ≤
          a * (u_seq (σ k)) ⟨x, hxcl⟩ + b * (u_seq (σ k)) ⟨y, hycl⟩ := fun k ↦ by
      simpa only [(u_seq (σ k)).toAmbientFun_of_mem hzcl,
        (u_seq (σ k)).toAmbientFun_of_mem hxcl, (u_seq (σ k)).toAmbientFun_of_mem hycl,
        DomainCkHolderSpace.toFun_eq_coe, smul_eq_mul] using (hu_conv (σ k)).2 hx hy ha hb hab
    have hlim_l : Tendsto (fun k ↦ (u_seq (σ k)) ⟨a • x + b • y, hzcl⟩) atTop
        (𝓝 (v_lim.toAmbientFun (a • x + b • y))) := by
      rw [v_lim.toAmbientFun_of_mem hzcl, DomainCkHolderSpace.toFun_eq_coe]
      exact hv_lim_pt _ hzcl
    have hlim_r : Tendsto (fun k ↦ a * (u_seq (σ k)) ⟨x, hxcl⟩ + b * (u_seq (σ k)) ⟨y, hycl⟩) atTop
        (𝓝 (a * v_lim.toAmbientFun x + b * v_lim.toAmbientFun y)) := by
      rw [v_lim.toAmbientFun_of_mem hxcl, v_lim.toAmbientFun_of_mem hycl,
        DomainCkHolderSpace.toFun_eq_coe]
      exact (tendsto_const_nhds.mul (hv_lim_pt x hxcl)).add
        (tendsto_const_nhds.mul (hv_lim_pt y hycl))
    exact le_of_tendsto_of_tendsto hlim_l hlim_r (Eventually.of_forall hconv_k)
  have hv_lim_fr : Set.EqOn v_lim.toAmbientFun u (frontier Ω) := fun z hz ↦ by
    have hzcl : z ∈ closure Ω := frontier_subset_closure hz
    have h1 : Tendsto (fun k ↦ (u_seq (σ k)) ⟨z, hzcl⟩) atTop (𝓝 (φ z)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (hu_fr (σ k) z hz).symm)
    have h2 := hv_lim_pt z hzcl
    have h3 : v_lim ⟨z, hzcl⟩ = φ z := tendsto_nhds_unique h2 h1
    rw [v_lim.toAmbientFun_of_mem hzcl, DomainCkHolderSpace.toFun_eq_coe, h3, ← hbdry hz]
  have hv_lim_det : ∀ x ∈ Ω, mongeAmpereDet v_lim.toAmbientFun x = mongeAmpereDet u x := by
    intro x hx
    have hdiff2 : Tendsto (fun k ↦ iteratedFDeriv ℝ 2 (u_seq (σ k)).toAmbientFun x) atTop
        (𝓝 (iteratedFDeriv ℝ 2 v_lim.toAmbientFun x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hv_lim_tend) ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [dist_eq_norm]
      have heq_amb : EqOn (u_seq (σ k)).toAmbientFun (v (σ k)).toAmbientFun Ω := fun y hy ↦ by
        rw [(u_seq (σ k)).toAmbientFun_of_mem (subset_closure hy),
          (v (σ k)).toAmbientFun_of_mem (subset_closure hy),
          DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
          hv_cl (σ k) y (subset_closure hy)]
      have hev_amb : (u_seq (σ k)).toAmbientFun =ᶠ[𝓝 x] (v (σ k)).toAmbientFun :=
        Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ heq_amb hy
      have hev_incl : (incl (v (σ k))).toAmbientFun =ᶠ[𝓝 x] (v (σ k)).toAmbientFun :=
        Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
          rw [(incl (v (σ k))).toAmbientFun_of_mem (subset_closure hy),
            (v (σ k)).toAmbientFun_of_mem (subset_closure hy),
            DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
            DomainCkHolderSpace.inclusionExponentL_apply]
      have hfd_eq : iteratedFDeriv ℝ 2 (u_seq (σ k)).toAmbientFun x -
          iteratedFDeriv ℝ 2 v_lim.toAmbientFun x =
          iteratedFDeriv ℝ 2 (incl (v (σ k)) - v_lim).toAmbientFun x := by
        have h1 := hev_amb.iteratedFDeriv ℝ 2
        have h2 := hev_incl.iteratedFDeriv ℝ 2
        rw [h1.eq_of_nhds, ← h2.eq_of_nhds]
        have hev_sub : (incl (v (σ k)) - v_lim).toAmbientFun =ᶠ[𝓝 x]
            (incl (v (σ k))).toAmbientFun - v_lim.toAmbientFun :=
          Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
            have hycl : y ∈ closure Ω := subset_closure hy
            change (incl (v (σ k)) - v_lim).toAmbientFun y =
              (incl (v (σ k))).toAmbientFun y - v_lim.toAmbientFun y
            rw [(incl (v (σ k)) - v_lim).toAmbientFun_of_mem hycl,
              (incl (v (σ k))).toAmbientFun_of_mem hycl,
              v_lim.toAmbientFun_of_mem hycl,
              DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
              DomainCkHolderSpace.toFun_eq_coe,
              sub_eq_add_neg, ← neg_one_smul ℝ v_lim, DomainCkHolderSpace.coe_add,
              DomainCkHolderSpace.coe_smul]
            simp [sub_eq_add_neg]
        rw [(hev_sub.iteratedFDeriv ℝ 2).eq_of_nhds]
        exact (fun_iteratedFDeriv_sub_apply
          ((incl (v (σ k))).contDiffOn.contDiffAt (hΩ.isOpen.mem_nhds hx) |>.of_le (by norm_num))
          ((v_lim.contDiffOn.contDiffAt (hΩ.isOpen.mem_nhds hx)).of_le (by norm_num))).symm
      rw [hfd_eq]
      exact ((incl (v (σ k)) - v_lim).norm_iteratedFDeriv_apply_le (by omega) hx).trans_lt
        (by simpa [dist_eq_norm] using hN k hk)
    have hdet_tend : Tendsto (fun k ↦ mongeAmpereDet (u_seq (σ k)).toAmbientFun x) atTop
        (𝓝 (mongeAmpereDet v_lim.toAmbientFun x)) := by
      rw [← det_mongeAmpereHessian]
      have hm_tend : Tendsto (fun k ↦ mongeAmpereHessian (u_seq (σ k)).toAmbientFun x) atTop
          (𝓝 (mongeAmpereHessian v_lim.toAmbientFun x)) := by
        refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
        simp only [mongeAmpereHessian_apply]
        have hev_h : ∀ f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
            fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
              iteratedFDeriv ℝ 2 f x
                ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := fun f ↦ by
          simp [iteratedFDeriv_two_apply]
        simp_rw [hev_h]
        exact ((ContinuousMultilinearMap.apply ℝ
          (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin (m + 1))) ℝ
          ![EuclideanSpace.single i 1,
            EuclideanSpace.single j 1]).continuous.continuousAt.tendsto.comp hdiff2)
      exact (continuous_id.matrix_det.continuousAt.tendsto.comp hm_tend).congr fun k ↦
        det_mongeAmpereHessian _ _
    have hg_tend : Tendsto (fun k ↦ g (σ k) x) atTop (𝓝 (g_cl x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hg_unif (ε / 2) (half_pos hε)
      exact ⟨N, fun k hk ↦ by
        rw [Real.dist_eq]
        exact ((hN (σ k) (hk.trans (hσ.id_le k)) x (subset_closure hx)).1).trans_lt
          (half_lt_self hε)⟩
    have hg_tend' : Tendsto (fun k ↦ mongeAmpereDet (u_seq (σ k)).toAmbientFun x) atTop
        (𝓝 (g_cl x)) := hg_tend.congr fun k ↦ (hu_det (σ k) x hx).symm
    rw [tendsto_nhds_unique hdet_tend hg_tend', hg_cl_eq hx]
  have hv_eq_u_cl : Set.EqOn v_lim.toAmbientFun u (closure Ω) :=
    mongeAmpere_dirichlet_unique hΩ.dim_pos hΩ.isOpen hΩ.isBounded
      v_lim.continuousOn_closure hu_cont (v_lim.contDiffOn.of_le (by norm_num)) hu_cd
      hv_lim_conv hu_conv0 hv_lim_fr hv_lim_det
  have hv_eq_u_Ω : Set.EqOn v_lim.toAmbientFun u Ω :=
    fun x hx ↦ hv_eq_u_cl (subset_closure hx)
  have hu_cd3 : ContDiffOn ℝ 3 u Ω := v_lim.contDiffOn.congr fun x hx ↦ (hv_eq_u_Ω hx).symm
  have hu_conv_c3 : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≤ 3, ∀ x ∈ Ω,
      ‖iteratedFDeriv ℝ j (u_seq (σ k)).toAmbientFun x - iteratedFDeriv ℝ j u x‖ ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hv_lim_tend) ε hε
    refine ⟨N, fun k hk j hj x hx ↦ ?_⟩
    have heq_amb : EqOn (u_seq (σ k)).toAmbientFun (v (σ k)).toAmbientFun Ω := fun y hy ↦ by
      rw [(u_seq (σ k)).toAmbientFun_of_mem (subset_closure hy),
        (v (σ k)).toAmbientFun_of_mem (subset_closure hy),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
        hv_cl (σ k) y (subset_closure hy)]
    have hev_amb : (u_seq (σ k)).toAmbientFun =ᶠ[𝓝 x] (v (σ k)).toAmbientFun :=
      Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ heq_amb hy
    have hev_incl : (incl (v (σ k))).toAmbientFun =ᶠ[𝓝 x] (v (σ k)).toAmbientFun :=
      Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
        rw [(incl (v (σ k))).toAmbientFun_of_mem (subset_closure hy),
          (v (σ k)).toAmbientFun_of_mem (subset_closure hy),
          DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
          DomainCkHolderSpace.inclusionExponentL_apply]
    have hev_u : v_lim.toAmbientFun =ᶠ[𝓝 x] u :=
      Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ hv_eq_u_Ω hy
    have hfd_eq : iteratedFDeriv ℝ j (u_seq (σ k)).toAmbientFun x - iteratedFDeriv ℝ j u x =
        iteratedFDeriv ℝ j (incl (v (σ k)) - v_lim).toAmbientFun x := by
      rw [(hev_amb.iteratedFDeriv ℝ j).eq_of_nhds, ← (hev_incl.iteratedFDeriv ℝ j).eq_of_nhds,
        ← (hev_u.iteratedFDeriv ℝ j).eq_of_nhds]
      have hev_sub : (incl (v (σ k)) - v_lim).toAmbientFun =ᶠ[𝓝 x]
          (incl (v (σ k))).toAmbientFun - v_lim.toAmbientFun :=
        Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
          have hycl : y ∈ closure Ω := subset_closure hy
          change (incl (v (σ k)) - v_lim).toAmbientFun y =
            (incl (v (σ k))).toAmbientFun y - v_lim.toAmbientFun y
          rw [(incl (v (σ k)) - v_lim).toAmbientFun_of_mem hycl,
            (incl (v (σ k))).toAmbientFun_of_mem hycl,
            v_lim.toAmbientFun_of_mem hycl,
            DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
            DomainCkHolderSpace.toFun_eq_coe,
            sub_eq_add_neg, ← neg_one_smul ℝ v_lim, DomainCkHolderSpace.coe_add,
            DomainCkHolderSpace.coe_smul]
          simp [sub_eq_add_neg]
      rw [(hev_sub.iteratedFDeriv ℝ j).eq_of_nhds]
      exact (fun_iteratedFDeriv_sub_apply
        ((incl (v (σ k))).contDiffOn.contDiffAt (hΩ.isOpen.mem_nhds hx) |>.of_le
          (by exact_mod_cast hj))
        ((v_lim.contDiffOn.contDiffAt (hΩ.isOpen.mem_nhds hx)).of_le
          (by exact_mod_cast hj))).symm
    rw [hfd_eq]
    exact ((incl (v (σ k)) - v_lim).norm_iteratedFDeriv_apply_le hj hx).trans
      (by simpa [dist_eq_norm] using (hN k hk).le)
  have hu_b3_lim : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ M₃ := fun j hj x hx ↦ by
    have htend : Tendsto (fun k ↦ ‖iteratedFDeriv ℝ j (u_seq (σ k)).toAmbientFun x‖) atTop
        (𝓝 ‖iteratedFDeriv ℝ j u x‖) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hu_conv_c3 (ε / 2) (half_pos hε)
      exact ⟨N, fun k hk ↦ by
        rw [Real.dist_eq]
        exact (abs_norm_sub_norm_le _ _).trans_lt
          ((hN k hk j hj x hx).trans_lt (half_lt_self hε))⟩
    exact le_of_tendsto htend (Eventually.of_forall fun k ↦ hu_b3 (σ k) j hj x hx)
  refine ⟨hu_cd3, hu_b3_lim, g, g_cl, Dg_cl, u_seq, σ, hσ, hg_cl_c, hg_cl_eq, hg_cl_bnd,
    hDg_cl_c, hg_cd, hg_bnd, hg_d1, hg_hol, hg_lp2, hg_unif, hg_cauchy,
    fun k ↦ ⟨hu_conv k, hu_fr k, hu_det k, hu_b3 k, hu_h3 k, hu_ell k⟩, hu_conv_c3⟩

end PaperLib.PDE

end
