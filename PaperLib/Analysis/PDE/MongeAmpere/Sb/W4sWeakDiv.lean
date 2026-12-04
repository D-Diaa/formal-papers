/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain

import PaperLib.Analysis.PDE.MongeAmpere.Sb.W4sPiola
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Exponent
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weak Divergence Form of `W^{2,s}` Strong Cofactor PDEs

Proves weak divergence-form integration-by-parts identities for strong `W^{2,s}(Ω)` solutions of
cofactor non-divergence PDEs on arbitrary open sets `Ω ⊆ ℝⁿ` (`1 ≤ s ≤ ∞`), under standard Lean
axioms:

* `PaperLib.PDE.weak_div_identity_of_strong_pde`: if `u ∈ C³(Ω)` and `wW ∈ W^{2,s}(Ω)` satisfy
  `strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW = f` a.e. on `Ω`, then against every
  compactly supported `C¹` test function `η` with `tsupport η ⊆ Ω`,
  `∫ Ω, ⟪cof(D²u) (∇_weak wW), ∇η⟫ = - ∫ Ω, f * η`.
* `PaperLib.PDE.weak_div_identity_of_strong_pde_det_inv`: specialization when `det D²u > 0` on
  `Ω` and `wW` agrees a.e. with `(mongeAmpereDet u)⁻¹`, replacing the weak gradient with the
  classical gradient `∇ (fun y ↦ (mongeAmpereDet u y)⁻¹)`.
-/

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace Topology
open TauCeti (Wkp iteratedGradientChain_zero)
open TauCeti.PDE (nonDivergenceOp_apply piola_ibp_c3_sb strongNonDivergenceOp
  strongNonDivergenceOp_ae_eq_nonDivergenceOp_of_contDiffOn strongNonDivergenceOp_apply)
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

private lemma contDiffOn_one_mongeAmpereDet_inv {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu3 : ContDiffOn ℝ 3 u Ω)
    (hpos : ∀ y ∈ Ω, 0 < mongeAmpereDet u y) :
    ContDiffOn ℝ 1 (fun y ↦ (mongeAmpereDet u y)⁻¹) Ω := by
  have hH_cd : ∀ i j : Fin n, ContDiffOn ℝ 1 (fun y ↦ mongeAmpereHessian u y i j) Ω :=
    fun i j ↦ by
      have h2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ u)) Ω := fun z hz ↦ by
        have hz3 : ContDiffAt ℝ (1 + 2 : ℕ) u z := by
          simpa using hu3.contDiffAt (hΩo.mem_nhds hz)
        exact ((hz3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
          le_rfl).contDiffWithinAt
      have hcomp :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).contDiff.comp_contDiffOn
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
            (EuclideanSpace.single i 1)).contDiff.comp_contDiffOn h2)
      exact hcomp.congr fun y _ ↦ mongeAmpereHessian_apply u y i j
  have hdet_eq : mongeAmpereDet u = fun y ↦
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ k : Fin n,
        mongeAmpereHessian u y (σ k) k := funext fun y ↦ by
    rw [← det_mongeAmpereHessian, Matrix.det_apply]
  have hdet_cd : ContDiffOn ℝ 1 (mongeAmpereDet u) Ω := by
    rw [hdet_eq]
    refine ContDiffOn.sum fun σ _ ↦ ?_
    have hprod : ContDiffOn ℝ 1 (fun y ↦ ∏ k : Fin n, mongeAmpereHessian u y (σ k) k) Ω :=
      contDiffOn_prod fun k _ ↦ hH_cd (σ k) k
    simpa only [Units.smul_def, zsmul_eq_mul] using contDiffOn_const.mul hprod
  exact hdet_cd.inv fun y hy ↦ (hpos y hy).ne'

private lemma strongNonDivergenceOp_sub_zero_ae {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u v : Wkp volume Omega p 2) :
    strongNonDivergenceOp a 0 0 (u - v) =ᵐ[volume.restrict Omega]
      fun x ↦ strongNonDivergenceOp a 0 0 u x - strongNonDivergenceOp a 0 0 v x := by
  have hh := ((Wkp.iteratedGradientL_apply 1 (u - v)).symm.trans
    ((Wkp.iteratedGradientL (mu := volume) (Omega := Omega) (p := p) 1).map_sub u v)).trans
    (congrArg₂ (· - ·) (Wkp.iteratedGradientL_apply 1 u) (Wkp.iteratedGradientL_apply 1 v))
  filter_upwards [Lp.coeFn_sub (Wkp.iteratedGradient 1 u)
    (Wkp.iteratedGradient 1 v)] with x hxh
  rw [strongNonDivergenceOp_apply, strongNonDivergenceOp_apply, strongNonDivergenceOp_apply,
    hh, hxh]
  simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero, Pi.sub_apply,
    sub_apply, inner_sub_left, mul_sub, Finset.sum_sub_distrib]

private lemma lp_strongNonDivergenceOp_zero_sub
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)]
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha_cont : ContinuousOn a Ω) (ha_bnd : ∀ x ∈ Ω, ∀ i j : Fin n, |a x i j| ≤ M)
    (w : Wkp volume ⟨Ω, hΩo⟩ s 2) :
    ∃ Lw : Lp ℝ s (volume.restrict Ω),
      (Lw : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
        strongNonDivergenceOp a 0 0 w ∧
      ‖Lw‖ ≤ (n : ℝ) ^ 2 * M * ‖w‖ := by
  have hmeas : AEStronglyMeasurable (strongNonDivergenceOp a 0 0 w) (volume.restrict Ω) := by
    have heq : strongNonDivergenceOp a 0 0 w = fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
        a x i j * ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ := by ext x; simp [strongNonDivergenceOp_apply]
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        (((continuous_apply_apply i j).comp_continuousOn ha_cont).aestronglyMeasurable
          hΩo.measurableSet).mul
          (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace.single i 1)).continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 w))).inner
            aestronglyMeasurable_const)
  have hpt : ∀ᵐ x ∂volume.restrict Ω,
      ‖strongNonDivergenceOp a 0 0 w x‖ ≤
        ((n : ℝ) ^ 2 * M) * ‖Wkp.iteratedGradient 1 w x‖ :=
    (ae_restrict_mem hΩo.measurableSet).mono fun x hx ↦ by
      rw [strongNonDivergenceOp_apply]
      simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero]
      calc ‖∑ i : Fin n, ∑ j : Fin n, a x i j *
              ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
                EuclideanSpace.single j 1⟫_ℝ‖
          ≤ ∑ i : Fin n, ∑ j : Fin n, ‖a x i j *
              ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
                EuclideanSpace.single j 1⟫_ℝ‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, M * ‖Wkp.iteratedGradient 1 w x‖ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              have hin : |⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
                  EuclideanSpace.single j 1⟫_ℝ| ≤ ‖Wkp.iteratedGradient 1 w x‖ := by
                have h1 := abs_real_inner_le_norm
                  (Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1))
                  (EuclideanSpace.single j (1 : ℝ))
                have h2 : ‖Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1)‖ ≤
                    ‖Wkp.iteratedGradient 1 w x‖ := by
                  have hk := (Wkp.iteratedGradient 1 w x).le_opNorm
                    (EuclideanSpace.single i (1 : ℝ))
                  simpa only [PiLp.norm_single, norm_one, mul_one] using hk
                have h3 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
                linarith [mul_le_mul_of_nonneg_right h2
                    (norm_nonneg (EuclideanSpace.single j (1 : ℝ))),
                  show ‖Wkp.iteratedGradient 1 w x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ =
                    ‖Wkp.iteratedGradient 1 w x‖ by rw [h3, mul_one]]
              exact mul_le_mul (ha_bnd x hx i j) hin (abs_nonneg _) hM
        _ = ((n : ℝ) ^ 2 * M) * ‖Wkp.iteratedGradient 1 w x‖ := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hmem : MemLp (strongNonDivergenceOp a 0 0 w) s (volume.restrict Ω) :=
    ((Lp.memLp (Wkp.iteratedGradient 1 w)).norm.const_mul ((n : ℝ) ^ 2 * M)).of_le hmeas
      (hpt.mono fun x hx ↦ hx.trans_eq (Real.norm_of_nonneg (by positivity)).symm)
  refine ⟨hmem.toLp _, hmem.coeFn_toLp, ?_⟩
  have hnorm_lp : ‖hmem.toLp _‖ ≤ ((n : ℝ) ^ 2 * M) * ‖Wkp.iteratedGradient 1 w‖ :=
    Lp.norm_le_mul_norm_of_ae_le_mul
      (by filter_upwards [hmem.coeFn_toLp, hpt] with x h1 h2; rwa [h1])
  exact hnorm_lp.trans (mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 1 w)
    (by positivity))

private lemma continuousOn_mongeAmpereCofactor_entry {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu2 : ContDiffOn ℝ 2 u Ω) (i j : Fin n) :
    ContinuousOn (fun x ↦ mongeAmpereCofactor u x i j) Ω := by
  have hH_cont : ∀ p q : Fin n, ContinuousOn (fun x ↦ mongeAmpereHessian u x p q) Ω :=
    fun p q x hx ↦ by
      have hcd : ContDiffAt ℝ 2 u x := hu2.contDiffAt (hΩo.mem_nhds hx)
      have hc2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) x :=
        (hcd.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
      have hcomp : ContinuousAt (fun y ↦ fderiv ℝ (fderiv ℝ u) y
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) x :=
        (hc2.clm_apply continuousAt_const).clm_apply continuousAt_const
      simpa only [mongeAmpereHessian_apply] using hcomp.continuousWithinAt
  have hrew : (fun x ↦ mongeAmpereCofactor u x i j) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin n,
          (if σ k = j then (Pi.single i (1 : ℝ) k) else mongeAmpereHessian u x (σ k) k) := by
    funext x
    rw [mongeAmpereCofactor_apply, Matrix.adjugate_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases hk : σ k = j <;> simp [Matrix.updateRow_apply, hk]
  rw [hrew]
  refine continuousOn_finsetSum _ fun σ _ ↦ continuousOn_const.mul (continuousOn_finsetProd _
    fun k _ ↦ ?_)
  by_cases hk : σ k = j
  · simpa [hk] using continuousOn_const
  · simpa [hk] using hH_cont (σ k) k

private lemma exists_bounded_open_cover_of_compact_subset {n : ℕ}
    {Ω K : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ G₀ C₀ : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen G₀ ∧ Bornology.IsBounded G₀ ∧ IsCompact C₀ ∧ K ⊆ G₀ ∧ G₀ ⊆ C₀ ∧ C₀ ⊆ Ω := by
  have hex : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ Ω := fun x hx ↦ by
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hΩo.mem_nhds (hKΩ hx))
    exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hsub⟩
  choose! r hr_pos hr_sub using hex
  obtain ⟨t, htK, ht_fin, ht_sub⟩ := hK.elim_finite_subcover_image
    (fun x _ ↦ isOpen_ball) fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, mem_ball_self (hr_pos x hx)⟩
  have hC₀_cpt : IsCompact (⋃ x ∈ t, closedBall x (r x)) :=
    ht_fin.isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _
  have hG₀C₀ : (⋃ x ∈ t, ball x (r x)) ⊆ ⋃ x ∈ t, closedBall x (r x) :=
    iUnion₂_mono fun _ _ ↦ ball_subset_closedBall
  refine ⟨⋃ x ∈ t, ball x (r x), ⋃ x ∈ t, closedBall x (r x),
    isOpen_biUnion fun _ _ ↦ isOpen_ball,
    hC₀_cpt.isBounded.subset hG₀C₀, hC₀_cpt, ht_sub, hG₀C₀,
    iUnion₂_subset fun x hx ↦ hr_sub x (htK hx)⟩

/-- Weak divergence identity for a `W^{2,s}(Ω)` strong solution of a cofactor PDE on an
arbitrary open set `Ω ⊆ ℝⁿ` (`1 ≤ s ≤ ∞`): if `u ∈ C³(Ω)` and `wW ∈ W^{2,s}(Ω)` satisfy
`strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW = f` a.e. on `Ω`, then against every
`η ∈ C¹_c(Ω)` the weak gradient `Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW)` satisfies
`∫ Ω, ⟪(mongeAmpereCofactor u x).toEuclideanLin (∇_weak wW x), ∇ η x⟫ = - ∫ Ω, f * η`. -/
public theorem weak_div_identity_of_strong_pde {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)]
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 3 u Ω)
    (wW : Wkp volume ⟨Ω, hΩo⟩ s 2)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hpde : strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω] f) :
    ∀ η : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 η → HasCompactSupport η → tsupport η ⊆ Ω →
      ∫ x in Ω, ⟪(mongeAmpereCofactor u x).toEuclideanLin
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) x), ∇ η x⟫_ℝ =
        - ∫ x in Ω, f x * η x := by
  have hcof_cont : ∀ i j, ContinuousOn (fun x ↦ mongeAmpereCofactor u x i j) Ω :=
    continuousOn_mongeAmpereCofactor_entry hΩo (hu_cd.of_le (by norm_num))
  have hcof_mat_cont : ContinuousOn (mongeAmpereCofactor u) Ω :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ hcof_cont i j
  intro η hη hη_supp hη_sub
  let K : Set (EuclideanSpace ℝ (Fin n)) := tsupport η
  have hK : IsCompact K := hη_supp.isCompact
  have hgrad_η_cont : Continuous (∇ η) := (hη.gradient_right (m := 0) le_rfl).continuous
  have hη_zero : ∀ x ∉ K, η x = 0 := fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hgrad_η_zero : ∀ x ∉ K, ∇ η x = 0 := fun x hx ↦ by
    have hev : η =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem ((isClosed_tsupport (f := η)).isOpen_compl.mem_nhds hx)
        fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
    simp [gradient, hev.fderiv_eq]
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · have hη0 : ∀ x, η x = 0 := fun x ↦ hη_zero x (by simp [hKe])
    have hg0 : ∀ x, ∇ η x = 0 := fun x ↦ hgrad_η_zero x (by simp [hKe])
    simp [hη0, hg0]
  obtain ⟨G₀, C₀, hG₀o, hG₀b, hC₀_cpt, hKG₀, hG₀C₀, hC₀Ω⟩ :=
    exists_bounded_open_cover_of_compact_subset hΩo hK hη_sub
  have hG₀Ω : G₀ ⊆ Ω := hG₀C₀.trans hC₀Ω
  have hC₀ne : C₀.Nonempty := hKne.mono (hKG₀.trans hG₀C₀)
  have hex_cof : ∃ M_cof ≥ 0, ∀ x ∈ C₀, ∀ i j : Fin n,
      |mongeAmpereCofactor u x i j| ≤ M_cof := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ⟨0, le_rfl, fun _ _ i ↦ i.elim0⟩
    · have : Nonempty (Fin n × Fin n) := ⟨⟨⟨0, hn_pos⟩, ⟨0, hn_pos⟩⟩⟩
      have hbd_entry : ∀ p : Fin n × Fin n, ∃ x₀ ∈ C₀,
          ∀ x ∈ C₀, |mongeAmpereCofactor u x p.1 p.2| ≤ |mongeAmpereCofactor u x₀ p.1 p.2| :=
        fun p ↦ hC₀_cpt.exists_isMaxOn hC₀ne ((hcof_cont p.1 p.2).mono hC₀Ω).abs
      choose x₀ _ hx₀_max using hbd_entry
      let M_cof : ℝ := Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin n × Fin n ↦ |mongeAmpereCofactor u (x₀ p) p.1 p.2|)
      refine ⟨max M_cof 0, le_max_right _ _, fun x hx i j ↦ ?_⟩
      exact (hx₀_max (i, j) x hx).trans
        ((Finset.le_sup' (f := fun p : Fin n × Fin n ↦ |mongeAmpereCofactor u (x₀ p) p.1 p.2|)
          (Finset.mem_univ (i, j))).trans (le_max_left _ _))
  obtain ⟨M_cof, hMcof, hcof_C₀⟩ := hex_cof
  have hcof_bnd : ∀ x ∈ G₀, ∀ i j : Fin n, |mongeAmpereCofactor u x i j| ≤ M_cof :=
    fun x hx i j ↦ hcof_C₀ x (hG₀C₀ hx) i j
  have hex_bd : ∀ {F : EuclideanSpace ℝ (Fin n) → ℝ}, ContinuousOn F K →
      ∃ C ≥ 0, ∀ x ∈ K, |F x| ≤ C := fun {F} hFc ↦ by
    obtain ⟨x₀, _, hmax⟩ := hK.exists_isMaxOn hKne hFc.abs
    exact ⟨|F x₀|, abs_nonneg _, fun x hx ↦ hmax hx⟩
  obtain ⟨C_η, hCη_nn, hCη⟩ := hex_bd hη.continuous.continuousOn
  obtain ⟨C_gη, hCgη_nn, hCgη⟩ := hex_bd hgrad_η_cont.norm.continuousOn
  have hη_glob : ∀ x, |η x| ≤ C_η := fun x ↦ by
    by_cases hx : x ∈ K
    · exact hCη x hx
    · rw [hη_zero x hx, abs_zero]; exact hCη_nn
  have hgη_glob : ∀ x, ‖∇ η x‖ ≤ C_gη := fun x ↦ by
    by_cases hx : x ∈ K
    · simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hCgη x hx
    · rw [hgrad_η_zero x hx, norm_zero]; exact hCgη_nn
  have hset_eq : ∀ {F : EuclideanSpace ℝ (Fin n) → ℝ}, (∀ x ∉ K, F x = 0) →
      ∫ x in Ω, F x = ∫ x in G₀, F x := fun {F} hzero ↦ by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hzero x (fun h ↦ hx (hη_sub h)),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hzero x (fun h ↦ hx (hKG₀ h))]
  let p : ℝ≥0∞ := if s = ⊤ then 2 else s
  have hp_top : p ≠ ⊤ := by dsimp [p]; split_ifs <;> simp_all
  have hp_le : p ≤ s := by
    dsimp [p]; split_ifs with hs'
    · subst hs'; exact le_top
    · exact le_rfl
  have : Fact (1 ≤ p) := ⟨by
    dsimp [p]; split_ifs
    · norm_num
    · exact Fact.out⟩
  have : IsFiniteMeasure (volume.restrict G₀) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hG₀b.measure_lt_top⟩
  let G0 : Opens (EuclideanSpace ℝ (Fin n)) := ⟨G₀, hG₀o⟩
  have hG0_le : G0 ≤ ⟨Ω, hΩo⟩ := hG₀Ω
  let wG : Wkp volume G0 p 2 := Wkp.ofExponentLEL hp_le 2 (Wkp.restrictL hG0_le 2 wW)
  have hwG_grad :
      (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wG) : EuclideanSpace ℝ (Fin n) → _)
        =ᵐ[volume.restrict G₀]
      (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) : EuclideanSpace ℝ (Fin n) → _) := by
    have hlow : Wkp.lowerOrder 1 wG =
        Wkp.ofExponentLEL hp_le 1 (Wkp.restrictL hG0_le 1 (Wkp.lowerOrder 1 wW)) := by
      dsimp only [wG]
      rw [Wkp.lowerOrder_ofExponentLEL, Wkp.lowerOrder_restrictL]
    rw [hlow]
    exact (Wkp.iteratedGradient_ofExponentLEL_ae hp_le 0 _).trans
      (Wkp.iteratedGradient_restrictL_ae hG0_le 0 (Wkp.lowerOrder 1 wW))
  have hwG_pde : strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wG
      =ᵐ[volume.restrict G₀] f := by
    have h1 := (Wkp.iteratedGradient_ofExponentLEL_ae hp_le 1
      (Wkp.restrictL hG0_le 2 wW)).trans (Wkp.iteratedGradient_restrictL_ae hG0_le 1 wW)
    have h2 : strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict G₀] f :=
      ae_restrict_of_ae_restrict_of_subset hG₀Ω hpde
    filter_upwards [h1, h2] with x hx1 hx2
    rw [strongNonDivergenceOp_apply] at hx2 ⊢
    simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero] at hx2 ⊢
    rw [← hx2]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hx1]
  obtain ⟨vseq, fseq, hf_cd, hvf_ae, hv_tend⟩ :=
    TauCeti.Wkp.exists_contDiffOn_approximation (mu := volume) (Omega := G0) hp_top 2 wG
  have hv_norm_tend : Tendsto (fun k ↦ ‖vseq k - wG‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hv_tend
  have hibp : ∀ k,
      ∫ x in G₀, η x * (mongeAmpereCofactor u x * mongeAmpereHessian (fseq k) x).trace =
        - ∫ x in G₀, WithLp.ofLp (∇ η x) ⬝ᵥ
          (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ (fseq k) x)) := fun k ↦
    piola_ibp_c3_sb hG₀o hG₀Ω hu_cd ((hf_cd k).of_le (by norm_num))
      hη hη_supp hKG₀
  have hLHS_id : ∀ k,
      ∫ x in G₀, η x * (mongeAmpereCofactor u x * mongeAmpereHessian (fseq k) x).trace =
        ∫ x in G₀, η x * strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 (vseq k) x := by
    intro k
    refine setIntegral_congr_ae hG₀o.measurableSet ?_
    have hnd := strongNonDivergenceOp_ae_eq_nonDivergenceOp_of_contDiffOn (mongeAmpereCofactor u)
      0 0 (vseq k) ((hf_cd k).of_le (by norm_num)) (hvf_ae k)
    filter_upwards [(ae_restrict_iff' hG₀o.measurableSet).mp hnd] with x hx hxG
    rw [hx hxG, nonDivergenceOp_apply]
    simp only [Pi.zero_apply, map_zero, zero_mul, add_zero]
    have hsym :=
      (mongeAmpereHessian_isSymm (((hf_cd k).of_le (by norm_num)).contDiffAt
        (hG₀o.mem_nhds hxG))).eq
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, mongeAmpereHessian_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : mongeAmpereHessian (fseq k) x j i = mongeAmpereHessian (fseq k) x i j := by
      simpa only [Matrix.transpose_apply] using
        congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hsym
    rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply] at hij
    rw [hij]
  obtain ⟨LwG, hLwG_ae, -⟩ := lp_strongNonDivergenceOp_zero_sub hG₀o hMcof
    (hcof_mat_cont.mono hG₀Ω) hcof_bnd wG
  have hf_mem : MemLp f p (volume.restrict G₀) :=
    (Lp.memLp LwG).ae_eq (hLwG_ae.trans hwG_pde)
  let μ_meas : ℝ := ((volume.restrict G₀) univ ^ (1 - 1 / p.toReal)).toReal
  have hμ_nn : 0 ≤ μ_meas := ENNReal.toReal_nonneg
  have hLHS_lim : Tendsto
      (fun k ↦ ∫ x in G₀, η x * strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 (vseq k) x)
      atTop (𝓝 (∫ x in G₀, f x * η x)) := by
    have hf_eq : ∫ x in G₀, f x * η x = ∫ x in G₀, η x * f x :=
      setIntegral_congr_fun hG₀o.measurableSet fun x _ ↦ mul_comm _ _
    rw [hf_eq, Metric.tendsto_atTop]
    intro ε hε
    let D : ℝ := max (C_η * μ_meas * ((n : ℝ) ^ 2 * M_cof)) 1
    have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hv_norm_tend (ε / (2 * D)) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨Lk, hLk_ae, hLk_norm⟩ := lp_strongNonDivergenceOp_zero_sub hG₀o hMcof
      (hcof_mat_cont.mono hG₀Ω) hcof_bnd (vseq k - wG)
    have hsub_ae : (fun x ↦ strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 (vseq k) x - f x)
        =ᵐ[volume.restrict G₀] Lk := by
      filter_upwards [strongNonDivergenceOp_sub_zero_ae (mongeAmpereCofactor u) (vseq k) wG,
        hwG_pde, hLk_ae] with x h1 h2 h3
      rw [h3, h1, h2]
    have hsub_mem : MemLp (fun x ↦ η x * (strongNonDivergenceOp (mongeAmpereCofactor u) 0 0
        (vseq k) x - f x)) p (volume.restrict G₀) := by
      have hLm : MemLp (fun x ↦ strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 (vseq k) x -
          f x) p (volume.restrict G₀) := (Lp.memLp Lk).ae_eq hsub_ae.symm
      exact (hLm.const_mul C_η).of_le
        ((hη.continuous.aestronglyMeasurable.restrict).mul hLm.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hCη_nn]
          exact mul_le_mul_of_nonneg_right (hη_glob x) (abs_nonneg _))
    have hfn_mem : MemLp (fun x ↦ η x * f x) p (volume.restrict G₀) :=
      (hf_mem.const_mul C_η).of_le
        ((hη.continuous.aestronglyMeasurable.restrict).mul hf_mem.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hCη_nn]
          exact mul_le_mul_of_nonneg_right (hη_glob x) (abs_nonneg _))
    have hfk_mem : MemLp (fun x ↦ η x * strongNonDivergenceOp (mongeAmpereCofactor u) 0 0
        (vseq k) x) p (volume.restrict G₀) := by
      have heq : (fun x ↦ η x * strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 (vseq k) x) =
          fun x ↦ η x * (strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 (vseq k) x - f x) +
            η x * f x := by funext x; ring
      rw [heq]
      exact hsub_mem.add hfn_mem
    have hfk_int : Integrable (fun x ↦ η x * strongNonDivergenceOp (mongeAmpereCofactor u) 0 0
        (vseq k) x) (volume.restrict G₀) := hfk_mem.integrable Fact.out
    have hfn_int : Integrable (fun x ↦ η x * f x) (volume.restrict G₀) :=
      hfn_mem.integrable Fact.out
    have hsub_int : Integrable (fun x ↦ η x * (strongNonDivergenceOp (mongeAmpereCofactor u) 0 0
        (vseq k) x - f x)) (volume.restrict G₀) := hsub_mem.integrable Fact.out
    rw [Real.dist_eq, ← integral_sub hfk_int hfn_int]
    have hrew : (fun x ↦ η x * strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 (vseq k) x -
          η x * f x) =
        fun x ↦ η x * (strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 (vseq k) x - f x) := by
      funext x; ring
    rw [hrew]
    have h1 := norm_integral_le_integral_norm (μ := volume.restrict G₀)
      (fun x ↦ η x * (strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 (vseq k) x - f x))
    have h2 : ∫ x in G₀, ‖η x * (strongNonDivergenceOp (mongeAmpereCofactor u) 0 0
        (vseq k) x - f x)‖ ≤ C_η * ∫ x in G₀, ‖Lk x‖ := by
      rw [← integral_const_mul C_η]
      refine integral_mono_ae hsub_int.norm
        (((Lp.memLp Lk).integrable Fact.out).norm.const_mul _) ?_
      filter_upwards [hsub_ae] with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, ← hx]
      exact mul_le_mul_of_nonneg_right (hη_glob x) (abs_nonneg _)
    have h3 : ∫ x in G₀, ‖Lk x‖ ≤ μ_meas * ‖Lk‖ := Lp.integral_norm_le_mul_norm Lk
    have hdk : ‖vseq k - wG‖ < ε / (2 * D) := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hN k hk
    have h4 : C_η * (μ_meas * ‖Lk‖) ≤ D * ‖vseq k - wG‖ := by
      calc C_η * (μ_meas * ‖Lk‖)
          ≤ C_η * (μ_meas * ((n : ℝ) ^ 2 * M_cof * ‖vseq k - wG‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLk_norm hμ_nn) hCη_nn
        _ = (C_η * μ_meas * ((n : ℝ) ^ 2 * M_cof)) * ‖vseq k - wG‖ := by ring
        _ ≤ D * ‖vseq k - wG‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have h5 : D * ‖vseq k - wG‖ < ε / 2 := by
      calc D * ‖vseq k - wG‖ < D * (ε / (2 * D)) := mul_lt_mul_of_pos_left hdk hD_pos
        _ = ε / 2 := by field_simp [hD_pos.ne']
    have h23 : C_η * ∫ x in G₀, ‖Lk x‖ ≤ C_η * (μ_meas * ‖Lk‖) :=
      mul_le_mul_of_nonneg_left h3 hCη_nn
    rw [Real.norm_eq_abs] at h1
    exact (h1.trans (h2.trans (h23.trans h4))).trans_lt (h5.trans (half_lt_self hε))
  let B_cof : ℝ := (n : ℝ) ^ 2 * M_cof
  have hBcof_nn : 0 ≤ B_cof := by positivity
  have hmat_bnd : ∀ x ∈ G₀, ∀ v : EuclideanSpace ℝ (Fin n),
      ‖(mongeAmpereCofactor u x).toEuclideanLin v‖ ≤ B_cof * ‖v‖ := fun x hx v ↦ by
    have h1 : ‖(mongeAmpereCofactor u x).toEuclideanLin v‖ ^ 2 ≤ (B_cof * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have heq : ∀ i : Fin n,
          ‖((mongeAmpereCofactor u x).toEuclideanLin v) i‖ ^ 2 =
            (∑ j, mongeAmpereCofactor u x i j * v j) ^ 2 := fun i ↦ by
        rw [Real.norm_eq_abs, sq_abs]; rfl
      simp_rw [heq]
      have hrow : ∀ i : Fin n,
          (∑ j, mongeAmpereCofactor u x i j * v.ofLp j) ^ 2 ≤
            ((n : ℝ) * M_cof * ‖v‖) ^ 2 := fun i ↦ by
        have ha : |∑ j, mongeAmpereCofactor u x i j * v.ofLp j| ≤
            (n : ℝ) * M_cof * ‖v‖ := by
          calc |∑ j, mongeAmpereCofactor u x i j * v.ofLp j|
              ≤ ∑ j, |mongeAmpereCofactor u x i j * v.ofLp j| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin n, M_cof * ‖v‖ := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul]
                exact mul_le_mul (hcof_bnd x hx i j)
                  (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j)
                  (abs_nonneg _) hMcof
            _ = (n : ℝ) * M_cof * ‖v‖ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ha 2
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp [sq_nonneg]
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        calc ∑ i : Fin n, (∑ j, mongeAmpereCofactor u x i j * v j) ^ 2
            ≤ ∑ _i : Fin n, ((n : ℝ) * M_cof * ‖v‖) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ hrow i
          _ = (n : ℝ) * ((n : ℝ) * M_cof * ‖v‖) ^ 2 := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) * M_cof * ‖v‖) ^ 2 :=
              mul_le_mul_of_nonneg_right (le_self_pow₀ hn1 (by omega)) (sq_nonneg _)
          _ = (B_cof * ‖v‖) ^ 2 := by dsimp only [B_cof]; ring
    exact le_of_sq_le_sq h1 (by positivity)
  have hRHS_eq : ∀ k,
      ∫ x in G₀, WithLp.ofLp (∇ η x) ⬝ᵥ
          (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ (fseq k) x)) =
        ∫ x in G₀, ⟪(mongeAmpereCofactor u x).toEuclideanLin
          (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (vseq k)) x), ∇ η x⟫_ℝ := fun k ↦ by
    have hpt : (fun x ↦ WithLp.ofLp (∇ η x) ⬝ᵥ
          (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ (fseq k) x))) =
        fun x ↦ ⟪(mongeAmpereCofactor u x).toEuclideanLin (∇ (fseq k) x), ∇ η x⟫_ℝ := by
      funext x
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct_comm]
    rw [hpt]
    refine setIntegral_congr_ae hG₀o.measurableSet ?_
    have hval1 : (Wkp.value 1 (Wkp.lowerOrder 1 (vseq k)) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict G₀] fseq k := by
      rw [Wkp.value_one, Wkp.value_lowerOrder_one]; exact hvf_ae k
    have hae := Wkp.iteratedGradient_ae_eq_of_contDiffOn (mu := volume) (Omega := G0)
      (p := p) 0 (Wkp.lowerOrder 1 (vseq k)) ((hf_cd k).of_le (by norm_num)) hval1
    filter_upwards [(ae_restrict_iff' hG₀o.measurableSet).mp hae] with x hx hxG
    rw [hx hxG, iteratedGradientChain_zero]
  have hmem_rhs : ∀ g : Wkp volume G0 p 2,
      MemLp (fun x ↦ ⟪(mongeAmpereCofactor u x).toEuclideanLin
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 g) x), ∇ η x⟫_ℝ) p (volume.restrict G₀) := by
    intro g
    let Vg := Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 g)
    have hmeas : AEStronglyMeasurable (fun x ↦ ⟪(mongeAmpereCofactor u x).toEuclideanLin
        (Vg x), ∇ η x⟫_ℝ) (volume.restrict G₀) := by
      have hlin : AEStronglyMeasurable (fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
          mongeAmpereCofactor u x i j * Vg x j * (∇ η x) i) (volume.restrict G₀) := by
        refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
          Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
        have ha : AEStronglyMeasurable (fun x ↦ mongeAmpereCofactor u x i j)
            (volume.restrict G₀) :=
          ((hcof_cont i j).mono hG₀Ω).aestronglyMeasurable hG₀o.measurableSet
        have hv : AEStronglyMeasurable (fun x ↦ Vg x j) (volume.restrict G₀) :=
          (EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable Vg)
        have hηi : AEStronglyMeasurable (fun x ↦ (∇ η x) i) (volume.restrict G₀) :=
          ((EuclideanSpace.proj i).continuous.comp hgrad_η_cont).aestronglyMeasurable.restrict
        exact (ha.mul hv).mul hηi
      refine hlin.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        WithLp.ofLp_toLp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    refine ((Lp.memLp Vg).norm.const_mul (B_cof * C_gη)).of_le hmeas ?_
    refine (ae_restrict_mem hG₀o.measurableSet).mono fun x hx ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hBcof_nn hCgη_nn)
      (norm_nonneg _))]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖(mongeAmpereCofactor u x).toEuclideanLin (Vg x)‖ * ‖∇ η x‖
        ≤ (B_cof * ‖Vg x‖) * C_gη :=
          mul_le_mul (hmat_bnd x hx (Vg x)) (hgη_glob x) (norm_nonneg _)
            (mul_nonneg hBcof_nn (norm_nonneg _))
      _ = B_cof * C_gη * ‖Vg x‖ := by ring
  have hRHS_lim : Tendsto
      (fun k ↦ ∫ x in G₀, ⟪(mongeAmpereCofactor u x).toEuclideanLin
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (vseq k)) x), ∇ η x⟫_ℝ)
      atTop
      (𝓝 (∫ x in G₀, ⟪(mongeAmpereCofactor u x).toEuclideanLin
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wG) x), ∇ η x⟫_ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let D : ℝ := max (B_cof * C_gη * μ_meas) 1
    have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hv_norm_tend (ε / (2 * D)) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    let dW := Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (vseq k - wG))
    have hd_ae : (dW : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[volume.restrict G₀] fun x ↦
          Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (vseq k)) x -
            Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wG) x := by
      have heq : dW = Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (vseq k)) -
          Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wG) := by
        dsimp only [dW]
        simp only [← Wkp.iteratedGradientL_apply, ← Wkp.lowerOrderL_apply, map_sub]
      rw [heq]
      exact Lp.coeFn_sub _ _
    have hk_int := (hmem_rhs (vseq k)).integrable Fact.out
    have hw_int := (hmem_rhs wG).integrable Fact.out
    have hdiff_int := hk_int.sub hw_int
    rw [Real.dist_eq, ← integral_sub hk_int hw_int]
    have h1 := norm_integral_le_integral_norm (μ := volume.restrict G₀)
      (fun x ↦ ⟪(mongeAmpereCofactor u x).toEuclideanLin
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (vseq k)) x), ∇ η x⟫_ℝ -
        ⟪(mongeAmpereCofactor u x).toEuclideanLin
          (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wG) x), ∇ η x⟫_ℝ)
    have h2 : ∫ x in G₀, ‖⟪(mongeAmpereCofactor u x).toEuclideanLin
          (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (vseq k)) x), ∇ η x⟫_ℝ -
          ⟪(mongeAmpereCofactor u x).toEuclideanLin
            (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wG) x), ∇ η x⟫_ℝ‖ ≤
        (B_cof * C_gη) * ∫ x in G₀, ‖dW x‖ := by
      rw [← integral_const_mul (B_cof * C_gη)]
      refine integral_mono_ae hdiff_int.norm
        (((Lp.memLp dW).integrable Fact.out).norm.const_mul _) ?_
      filter_upwards [ae_restrict_mem hG₀o.measurableSet, hd_ae] with x hx hdx
      rw [Real.norm_eq_abs, ← inner_sub_left, ← map_sub, ← hdx]
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc ‖(mongeAmpereCofactor u x).toEuclideanLin (dW x)‖ * ‖∇ η x‖
          ≤ (B_cof * ‖dW x‖) * C_gη :=
            mul_le_mul (hmat_bnd x hx (dW x)) (hgη_glob x) (norm_nonneg _)
              (mul_nonneg hBcof_nn (norm_nonneg _))
        _ = B_cof * C_gη * ‖dW x‖ := by ring
    have h3 : ∫ x in G₀, ‖dW x‖ ≤ μ_meas * ‖dW‖ := Lp.integral_norm_le_mul_norm dW
    have hdW_le : ‖dW‖ ≤ ‖vseq k - wG‖ :=
      (Wkp.norm_iteratedGradient_le 0 (Wkp.lowerOrder 1 (vseq k - wG))).trans
        (Wkp.norm_lowerOrder_le 1 (vseq k - wG))
    have hdk : ‖vseq k - wG‖ < ε / (2 * D) := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hN k hk
    have h4 : (B_cof * C_gη) * (μ_meas * ‖dW‖) ≤ D * ‖vseq k - wG‖ := by
      calc (B_cof * C_gη) * (μ_meas * ‖dW‖)
          ≤ (B_cof * C_gη) * (μ_meas * ‖vseq k - wG‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdW_le hμ_nn)
              (mul_nonneg hBcof_nn hCgη_nn)
        _ = (B_cof * C_gη * μ_meas) * ‖vseq k - wG‖ := by ring
        _ ≤ D * ‖vseq k - wG‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have h5 : D * ‖vseq k - wG‖ < ε / 2 := by
      calc D * ‖vseq k - wG‖ < D * (ε / (2 * D)) := mul_lt_mul_of_pos_left hdk hD_pos
        _ = ε / 2 := by field_simp [hD_pos.ne']
    have h23 : (B_cof * C_gη) * ∫ x in G₀, ‖dW x‖ ≤ (B_cof * C_gη) * (μ_meas * ‖dW‖) :=
      mul_le_mul_of_nonneg_left h3 (mul_nonneg hBcof_nn hCgη_nn)
    rw [Real.norm_eq_abs] at h1
    exact (h1.trans (h2.trans (h23.trans h4))).trans_lt (h5.trans (half_lt_self hε))
  have hL : Tendsto (fun k ↦ ∫ x in G₀, η x * (mongeAmpereCofactor u x *
        mongeAmpereHessian (fseq k) x).trace) atTop (𝓝 (∫ x in G₀, f x * η x)) :=
    hLHS_lim.congr fun k ↦ (hLHS_id k).symm
  have hR : Tendsto (fun k ↦ ∫ x in G₀, η x * (mongeAmpereCofactor u x *
        mongeAmpereHessian (fseq k) x).trace) atTop
      (𝓝 (-∫ x in G₀, ⟪(mongeAmpereCofactor u x).toEuclideanLin
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wG) x), ∇ η x⟫_ℝ)) :=
    hRHS_lim.neg.congr fun k ↦ by rw [← hRHS_eq k, ← hibp k]
  have heq_lim := tendsto_nhds_unique hL hR
  have hRHS_restrict :
      ∫ x in Ω, ⟪(mongeAmpereCofactor u x).toEuclideanLin
          (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) x), ∇ η x⟫_ℝ =
        ∫ x in G₀, ⟪(mongeAmpereCofactor u x).toEuclideanLin
          (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wG) x), ∇ η x⟫_ℝ := by
    rw [hset_eq fun x hx ↦ by rw [hgrad_η_zero x hx, inner_zero_right]]
    refine setIntegral_congr_ae hG₀o.measurableSet ?_
    filter_upwards [(ae_restrict_iff' hG₀o.measurableSet).mp hwG_grad] with x hx hxG
    rw [hx hxG]
  have hLHS_restrict : ∫ x in Ω, f x * η x = ∫ x in G₀, f x * η x :=
    hset_eq fun x hx ↦ by rw [hη_zero x hx, mul_zero]
  rw [hRHS_restrict, hLHS_restrict]
  linarith

/-- Specialization of `PaperLib.PDE.weak_div_identity_of_strong_pde` when `mongeAmpereDet u > 0`
on `Ω` and `wW` agrees a.e. on `Ω` with `(mongeAmpereDet u)⁻¹`, replacing the weak gradient of `wW`
by the classical gradient `∇ (fun y ↦ (mongeAmpereDet u y)⁻¹)`. -/
public theorem weak_div_identity_of_strong_pde_det_inv {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)]
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 3 u Ω)
    (hdet_pos : ∀ x ∈ Ω, 0 < mongeAmpereDet u x)
    (wW : Wkp volume ⟨Ω, hΩo⟩ s 2)
    (hw_det : (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
      fun y ↦ (mongeAmpereDet u y)⁻¹)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hpde : strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω] f) :
    ∀ η : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 η → HasCompactSupport η → tsupport η ⊆ Ω →
      ∫ x in Ω, ⟪(mongeAmpereCofactor u x).toEuclideanLin
        (∇ (fun y ↦ (mongeAmpereDet u y)⁻¹) x), ∇ η x⟫_ℝ =
        - ∫ x in Ω, f x * η x := by
  have hg_cd : ContDiffOn ℝ 1 (fun y ↦ (mongeAmpereDet u y)⁻¹) Ω :=
    contDiffOn_one_mongeAmpereDet_inv hΩo hu_cd hdet_pos
  have hval1 : (Wkp.value 1 (Wkp.lowerOrder 1 wW) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict Ω] fun y ↦ (mongeAmpereDet u y)⁻¹ := by
    rw [Wkp.value_one, Wkp.value_lowerOrder_one]; exact hw_det
  have hg_grad_ae :
      (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict Ω]
        ∇ (fun y ↦ (mongeAmpereDet u y)⁻¹) := by
    filter_upwards [Wkp.iteratedGradient_ae_eq_of_contDiffOn (mu := volume) (Omega := ⟨Ω, hΩo⟩)
      (p := s) 0 (Wkp.lowerOrder 1 wW) hg_cd hval1] with x hx
    rw [hx, iteratedGradientChain_zero]
  intro η hη hη_supp hη_sub
  have hcongr :
      ∫ x in Ω, ⟪(mongeAmpereCofactor u x).toEuclideanLin
          (∇ (fun y ↦ (mongeAmpereDet u y)⁻¹) x), ∇ η x⟫_ℝ =
        ∫ x in Ω, ⟪(mongeAmpereCofactor u x).toEuclideanLin
          (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wW) x), ∇ η x⟫_ℝ := by
    refine setIntegral_congr_ae hΩo.measurableSet ?_
    filter_upwards [(ae_restrict_iff' hΩo.measurableSet).mp hg_grad_ae] with x hx hxΩ
    rw [hx hxΩ]
  rw [hcongr]
  exact weak_div_identity_of_strong_pde hΩo hu_cd wW hpde η hη hη_supp hη_sub

end PaperLib.PDE

end
