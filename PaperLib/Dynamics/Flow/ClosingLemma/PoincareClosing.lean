/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.ClosingLemma.PoincareSection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Pugh's $C^1$ Closing Lemma for Nonperiodic Nonwandering Orbits (`dim M ≥ 2`)

This module proves Pugh's $C^1$ closing lemma for complete $C^\infty$ vector fields at a
nonperiodic nonwandering point `p` with precompact orbit on a boundaryless manifold of dimension
`≥ 2` (`Dynamics.ClosingLemma.exists_c1_closing_perturbation_of_nonperiodic`).

## Main declarations

* `Dynamics.ClosingLemma.exists_c1_closing_perturbation_of_nonperiodic`.
-/

@[expose] public section

noncomputable section

open Metric Set Function Filter ContinuousLinearMap
open scoped Manifold Topology ContDiff

namespace Dynamics.ClosingLemma

/-! ### 0. Triangle inequality for $C^1$-closeness and numeric bound helper -/

section C1Triangle

private lemma isOpen_extend_target_pc {E' H M : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] (I : ModelWithCorners ℝ E' H) [I.Boundaryless]
    [TopologicalSpace M]
    (e : OpenPartialHomeomorph M H) : IsOpen (e.extend I).target := by
  rw [e.extend_target, I.range_eq_univ, inter_univ]
  exact e.open_target.preimage I.continuous_symm

/-- Triangle inequality for `IsC1CloseOnChart` on a `C^2` chart `e` with `S ⊆ e.source`. -/
theorem isC1CloseOnChart_trans
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 2 M)
    {S : Set M} (hS_sub : S ⊆ e.source) {ε₁ ε₂ : ℝ}
    {f g h : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)))
    (hg : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, g y⟩ : TangentBundle I M)))
    (hh : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, h y⟩ : TangentBundle I M)))
    (h1 : IsC1CloseOnChart I e S ε₁ f g) (h2 : IsC1CloseOnChart I e S ε₂ g h) :
    IsC1CloseOnChart I e S (ε₁ + ε₂) f h := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_cast
  have : IsManifold I 1 M := IsManifold.of_le h12
  have h22 : ((1 : ℕ∞) : ℕ∞ω) + 1 ≤ 2 := by norm_cast
  have hwf_c1 : ContDiffOn ℝ 1 (chartVecField e f) (e.extend I).target :=
    contDiffOn_chartVecField le_rfl h22 he hf
  have hwg_c1 : ContDiffOn ℝ 1 (chartVecField e g) (e.extend I).target :=
    contDiffOn_chartVecField le_rfl h22 he hg
  have hwh_c1 : ContDiffOn ℝ 1 (chartVecField e h) (e.extend I).target :=
    contDiffOn_chartVecField le_rfl h22 he hh
  have hopen : IsOpen (e.extend I).target := isOpen_extend_target_pc I e
  rw [isC1CloseOnChart_def]
  obtain ⟨h1_nn, h1_bd⟩ := (isC1CloseOnChart_def _ _ _ _ _).1 h1
  obtain ⟨h2_nn, h2_bd⟩ := (isC1CloseOnChart_def _ _ _ _ _).1 h2
  refine ⟨add_nonneg h1_nn h2_nn, fun z hz ↦ ?_⟩
  obtain ⟨h0_1, h1_1⟩ := h1_bd z hz
  obtain ⟨h0_2, h1_2⟩ := h2_bd z hz
  obtain ⟨x, hxS, rfl⟩ := hz
  have hz_tgt : e.extend I x ∈ (e.extend I).target :=
    (e.extend I).map_source (by rw [e.extend_source]; exact hS_sub hxS)
  have hnhds := hopen.mem_nhds hz_tgt
  have hf_d : DifferentiableAt ℝ (chartVecField e f) (e.extend I x) :=
    ((hwf_c1 _ hz_tgt).differentiableWithinAt one_ne_zero).differentiableAt hnhds
  have hg_d : DifferentiableAt ℝ (chartVecField e g) (e.extend I x) :=
    ((hwg_c1 _ hz_tgt).differentiableWithinAt one_ne_zero).differentiableAt hnhds
  have hh_d : DifferentiableAt ℝ (chartVecField e h) (e.extend I x) :=
    ((hwh_c1 _ hz_tgt).differentiableWithinAt one_ne_zero).differentiableAt hnhds
  refine ⟨?_, ?_⟩
  · calc ‖chartVecField e h (e.extend I x) - chartVecField e f (e.extend I x)‖
        = ‖(chartVecField e h (e.extend I x) - chartVecField e g (e.extend I x)) +
            (chartVecField e g (e.extend I x) - chartVecField e f (e.extend I x))‖ := by
          congr 1; abel
      _ ≤ ‖chartVecField e h (e.extend I x) - chartVecField e g (e.extend I x)‖ +
            ‖chartVecField e g (e.extend I x) - chartVecField e f (e.extend I x)‖ :=
          norm_add_le _ _
      _ ≤ ε₂ + ε₁ := add_le_add h0_2 h0_1
      _ = ε₁ + ε₂ := add_comm _ _
  · have hsum : (fun y ↦ chartVecField e h y - chartVecField e f y) =
        (fun y ↦ chartVecField e h y - chartVecField e g y) +
          (fun y ↦ chartVecField e g y - chartVecField e f y) := by
      ext y; simp only [Pi.add_apply]; abel
    have hfd : fderiv ℝ (fun y ↦ chartVecField e h y - chartVecField e f y) (e.extend I x) =
        fderiv ℝ (fun y ↦ chartVecField e h y - chartVecField e g y) (e.extend I x) +
          fderiv ℝ (fun y ↦ chartVecField e g y - chartVecField e f y) (e.extend I x) := by
      rw [hsum]
      exact fderiv_add (hh_d.sub hg_d) (hg_d.sub hf_d)
    rw [hfd]
    exact (norm_add_le _ _).trans ((add_le_add h1_2 h1_1).trans_eq (add_comm _ _))

/-- Triangle inequality for `IsC1Close` on a family of `C^2` charts `(Ψ, K_Ψ)` with
`K_Ψ i ⊆ (Ψ i).source`. -/
theorem isC1Close_trans
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    {ι : Type*} {Ψ : ι → OpenPartialHomeomorph M H}
    (hΨ : ∀ i, Ψ i ∈ IsManifold.maximalAtlas I 2 M)
    {K_Ψ : ι → Set M} (hK_sub : ∀ i, K_Ψ i ⊆ (Ψ i).source)
    {ε₁ ε₂ : ℝ} {f g h : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)))
    (hg : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, g y⟩ : TangentBundle I M)))
    (hh : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, h y⟩ : TangentBundle I M)))
    (h1 : IsC1Close I Ψ K_Ψ ε₁ f g) (h2 : IsC1Close I Ψ K_Ψ ε₂ g h) :
    IsC1Close I Ψ K_Ψ (ε₁ + ε₂) f h := by
  rw [isC1Close_def]
  obtain ⟨h1_nn, h1_bd⟩ := (isC1Close_def _ _ _ _ _).1 h1
  obtain ⟨h2_nn, h2_bd⟩ := (isC1Close_def _ _ _ _ _).1 h2
  exact ⟨add_nonneg h1_nn h2_nn, fun i ↦
    isC1CloseOnChart_trans (hΨ i) (hK_sub i) hf hg hh (h1_bd i) (h2_bd i)⟩

private lemma closing_c1_error_bound
    {τ_box C_atlas B_φ B_φ_inv B_D_k B_DD_k B_inv_k B_D_max B_DD_max B_inv_max
      K_M0 C₁ C₂ C_ρ R_ret denom_η η_ctrl δ : ℝ}
    (hτ_box : 0 < τ_box) (hC_atlas : 0 < C_atlas)
    (hB_φ : 0 ≤ B_φ) (hB_φ_inv : 0 ≤ B_φ_inv)
    (hC₁_nn : 0 ≤ C₁) (hC₂_nn : 0 ≤ C₂) (hC_ρ : 0 < C_ρ) (hR_ret : 0 < R_ret)
    (hη_pos : 0 < η_ctrl) (hδ : 0 < δ)
    (hBD : B_D_k ≤ B_D_max) (hBDD : B_DD_k ≤ B_DD_max) (hBinv : B_inv_k ≤ B_inv_max)
    (hK1 : B_D_max * (C₁ / τ_box) ≤ K_M0)
    (hK2 : B_DD_max * (C₁ / τ_box) +
      B_φ * B_inv_max * (C₂ / τ_box ^ 2 + 2 * (C₁ / τ_box) ^ 2 * η_ctrl) ≤ K_M0)
    (hM0 : K_M0 * (2 * (C_ρ * R_ret)) ≤ δ / (4 * C_atlas))
    (hη_bd : η_ctrl ≤ δ / denom_η)
    (hdenom : denom_η = 4 * C_atlas * (2 * (C₁ / τ_box) * B_φ * (B_φ_inv + 1) + 1)) :
    max (B_D_k * (C₁ / τ_box) * (2 * (C_ρ * R_ret)))
      ((B_DD_k * (C₁ / τ_box) +
          B_φ * B_inv_k * (C₂ / τ_box ^ 2 + 2 * (C₁ / τ_box) ^ 2 * η_ctrl)) *
          (2 * (C_ρ * R_ret)) +
        2 * (C₁ / τ_box) * B_φ * (B_φ_inv + 1) * η_ctrl) ≤ δ / (2 * C_atlas) := by
  have hM0_nn : 0 ≤ 2 * (C_ρ * R_ret) := by positivity
  refine max_le ?_ ?_
  · have h_term : B_D_k * (C₁ / τ_box) ≤ K_M0 :=
      (mul_le_mul_of_nonneg_right hBD (by positivity)).trans hK1
    calc B_D_k * (C₁ / τ_box) * (2 * (C_ρ * R_ret))
        ≤ K_M0 * (2 * (C_ρ * R_ret)) := mul_le_mul_of_nonneg_right h_term hM0_nn
      _ ≤ δ / (4 * C_atlas) := hM0
      _ ≤ δ / (2 * C_atlas) := div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith)
  · have h1 : B_DD_k * (C₁ / τ_box) ≤ B_DD_max * (C₁ / τ_box) :=
      mul_le_mul_of_nonneg_right hBDD (by positivity)
    have h2 : B_φ * B_inv_k * (C₂ / τ_box ^ 2 + 2 * (C₁ / τ_box) ^ 2 * η_ctrl) ≤
        B_φ * B_inv_max * (C₂ / τ_box ^ 2 + 2 * (C₁ / τ_box) ^ 2 * η_ctrl) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBinv hB_φ) (by positivity)
    have h_term1 : B_DD_k * (C₁ / τ_box) +
        B_φ * B_inv_k * (C₂ / τ_box ^ 2 + 2 * (C₁ / τ_box) ^ 2 * η_ctrl) ≤ K_M0 :=
      (add_le_add h1 h2).trans hK2
    have h_mul1 := (mul_le_mul_of_nonneg_right h_term1 hM0_nn).trans hM0
    have h_term2 :
        2 * (C₁ / τ_box) * B_φ * (B_φ_inv + 1) * η_ctrl ≤ δ / (4 * C_atlas) := by
      have h_le : 2 * (C₁ / τ_box) * B_φ * (B_φ_inv + 1) ≤
          2 * (C₁ / τ_box) * B_φ * (B_φ_inv + 1) + 1 := by linarith
      have h_a_pos : 0 < 2 * (C₁ / τ_box) * B_φ * (B_φ_inv + 1) + 1 := by positivity
      have h_denom_pos : 0 < denom_η := by rw [hdenom]; positivity
      refine (mul_le_mul h_le hη_bd hη_pos.le (by positivity)).trans_eq ?_
      rw [hdenom]
      field_simp [hC_atlas.ne', h_a_pos.ne']
    exact (add_le_add h_mul1 h_term2).trans_eq (by ring)

end C1Triangle

/-! ### 1. Disjointness of extended orbit flowboxes and return-arc analysis -/

section ClosingHelpers

private lemma exists_disjoint_flowbox_radii
    {E_perp E' : Type*} [NormedAddCommGroup E_perp] [NormedSpace ℝ E_perp]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {N : ℕ} {τ_box : ℝ} (hτ_box : 0 < τ_box)
    (Φ : Fin (N + 1) → OpenPartialHomeomorph (ℝ × E_perp) M)
    (R_box : Fin (N + 1) → ℝ) (hR_box : ∀ k, 0 < R_box k)
    (hΦ_src : ∀ k,
      (Φ k).source = Ioo (-τ_box / 8) (9 * τ_box / 8) ×ˢ ball (0 : E_perp) (R_box k))
    (hΦ_cd : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × E_perp) I ∞ (Φ k) (Φ k).source)
    (h_orb_disj : ∀ j k : Fin (N + 1), j ≠ k →
      ∀ t₁ ∈ Icc (-τ_box / 16) (17 * τ_box / 16),
      ∀ t₂ ∈ Icc (τ_box / 4) (3 * τ_box / 4),
        Φ k (t₁, (0 : E_perp)) ≠ Φ j (t₂, (0 : E_perp))) :
    ∃ r_disj > (0 : ℝ),
      (∀ k : Fin (N + 1), r_disj ≤ R_box k / 2) ∧
      (∀ j k : Fin (N + 1), j ≠ k →
        Disjoint
          (Φ k '' (Ioo (-τ_box / 16) (τ_box + τ_box / 16) ×ˢ closedBall (0 : E_perp) r_disj))
          (Φ j '' (Icc (τ_box / 4) (3 * τ_box / 4) ×ˢ closedBall (0 : E_perp) r_disj))) := by
  classical
  let I₁ : Set ℝ := Icc (-τ_box / 16) (17 * τ_box / 16)
  let I₂ : Set ℝ := Icc (τ_box / 4) (3 * τ_box / 4)
  have hI₁_src : ∀ k : Fin (N + 1), ∀ t ∈ I₁, (t, (0 : E_perp)) ∈ (Φ k).source :=
    fun k t ht ↦ by
      rw [hΦ_src k]
      exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_ball_self (hR_box k)⟩
  have hI₂_src : ∀ j : Fin (N + 1), ∀ t ∈ I₂, (t, (0 : E_perp)) ∈ (Φ j).source :=
    fun j t ht ↦ by
      rw [hΦ_src j]
      exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_ball_self (hR_box j)⟩
  have h_pair : ∀ p : Fin (N + 1) × Fin (N + 1),
      ∃ r_p > (0 : ℝ), p.1 ≠ p.2 →
        Disjoint
          (Φ p.2 '' (I₁ ×ˢ closedBall (0 : E_perp) r_p))
          (Φ p.1 '' (I₂ ×ˢ closedBall (0 : E_perp) r_p)) := by
    rintro ⟨j, k⟩
    by_cases hjk : j = k
    · exact ⟨1, one_pos, fun hne ↦ absurd hjk hne⟩
    · have h_pt : ∀ q : (I₁ ×ˢ I₂), ∃ (A_q B_q : Set ℝ) (U_q V_q : Set M) (r_q : ℝ),
          IsOpen A_q ∧ IsOpen B_q ∧ IsOpen U_q ∧ IsOpen V_q ∧
          q.1.1 ∈ A_q ∧ q.1.2 ∈ B_q ∧ 0 < r_q ∧
          Disjoint U_q V_q ∧
          MapsTo (Φ k) (A_q ×ˢ closedBall (0 : E_perp) r_q) U_q ∧
          MapsTo (Φ j) (B_q ×ˢ closedBall (0 : E_perp) r_q) V_q :=
        fun ⟨⟨t₁, t₂⟩, ht⟩ ↦ by
        have hne : Φ k (t₁, (0 : E_perp)) ≠ Φ j (t₂, (0 : E_perp)) :=
          h_orb_disj j k hjk t₁ ht.1 t₂ ht.2
        obtain ⟨U_q, V_q, hU_open, hV_open, h1U, h2V, hdisj⟩ := t2_separation hne
        have hk_cont : ContinuousAt (Φ k) (t₁, 0) :=
          (hΦ_cd k).continuousOn.continuousAt ((Φ k).open_source.mem_nhds (hI₁_src k t₁ ht.1))
        have hj_cont : ContinuousAt (Φ j) (t₂, 0) :=
          (hΦ_cd j).continuousOn.continuousAt ((Φ j).open_source.mem_nhds (hI₂_src j t₂ ht.2))
        have hpre1 : (Φ k) ⁻¹' U_q ∈ 𝓝 (t₁, (0 : E_perp)) :=
          hk_cont.preimage_mem_nhds (hU_open.mem_nhds h1U)
        have hpre2 : (Φ j) ⁻¹' V_q ∈ 𝓝 (t₂, (0 : E_perp)) :=
          hj_cont.preimage_mem_nhds (hV_open.mem_nhds h2V)
        rw [nhds_prod_eq] at hpre1 hpre2
        obtain ⟨A_0, hA_0, C_0, hC_0, hprod1⟩ := mem_prod_iff.1 hpre1
        obtain ⟨B_0, hB_0, D_0, hD_0, hprod2⟩ := mem_prod_iff.1 hpre2
        obtain ⟨δ₁, hδ₁, hA_sub⟩ := Metric.mem_nhds_iff.1 hA_0
        obtain ⟨r₁, hr₁, hC_sub⟩ := Metric.mem_nhds_iff.1 hC_0
        obtain ⟨δ₂, hδ₂, hB_sub⟩ := Metric.mem_nhds_iff.1 hB_0
        obtain ⟨r₂, hr₂, hD_sub⟩ := Metric.mem_nhds_iff.1 hD_0
        let r_q : ℝ := min r₁ r₂ / 2
        refine ⟨ball t₁ δ₁, ball t₂ δ₂, U_q, V_q, r_q,
          isOpen_ball, isOpen_ball, hU_open, hV_open,
          mem_ball_self hδ₁, mem_ball_self hδ₂, by positivity, hdisj, ?_, ?_⟩
        · rintro ⟨s, y⟩ ⟨hs, hy⟩
          exact hprod1 ⟨hA_sub hs, hC_sub (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by
            dsimp [r_q]; linarith [min_le_left r₁ r₂, lt_min hr₁ hr₂])))⟩
        · rintro ⟨s, y⟩ ⟨hs, hy⟩
          exact hprod2 ⟨hB_sub hs, hD_sub (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by
            dsimp [r_q]; linarith [min_le_right r₁ r₂, lt_min hr₁ hr₂])))⟩
      choose A_pt B_pt U_pt V_pt r_pt hA_o hB_o _ _ h1A h2B hr_pos hdisj hm1 hm2 using h_pt
      have hK_comp : IsCompact (I₁ ×ˢ I₂) := isCompact_Icc.prod isCompact_Icc
      obtain ⟨S_fin, hS_cov⟩ := hK_comp.elim_finite_subcover
        (fun q : (I₁ ×ˢ I₂) ↦ A_pt q ×ˢ B_pt q)
        (fun q ↦ (hA_o q).prod (hB_o q))
        fun ⟨t₁, t₂⟩ ht ↦ mem_iUnion.2 ⟨⟨(t₁, t₂), ht⟩, ⟨h1A _, h2B _⟩⟩
      have h_mem0 : ((0 : ℝ), τ_box / 2) ∈ I₁ ×ˢ I₂ :=
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      obtain ⟨q₀, hq₀_mem, _⟩ := mem_iUnion₂.1 (hS_cov h_mem0)
      have hS_ne : S_fin.Nonempty := ⟨q₀, hq₀_mem⟩
      let r_p : ℝ := S_fin.inf' hS_ne r_pt
      have hr_p : 0 < r_p := (Finset.lt_inf'_iff hS_ne).2 fun q _ ↦ hr_pos q
      refine ⟨r_p, hr_p, fun _ ↦ ?_⟩
      rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
      rintro x
        ⟨⟨⟨t₁, y₁⟩, ⟨ht₁, hy₁⟩, rfl⟩,
          ⟨⟨t₂, y₂⟩, ⟨ht₂, hy₂⟩, hxy⟩⟩
      obtain ⟨q, hq_mem, ht_in⟩ :=
        mem_iUnion₂.1 (hS_cov (show (t₁, t₂) ∈ I₁ ×ˢ I₂ from ⟨ht₁, ht₂⟩))
      have hr_le : r_p ≤ r_pt q := Finset.inf'_le r_pt hq_mem
      have hy₁' : y₁ ∈ closedBall (0 : E_perp) (r_pt q) :=
        closedBall_subset_closedBall hr_le hy₁
      have hy₂' : y₂ ∈ closedBall (0 : E_perp) (r_pt q) :=
        closedBall_subset_closedBall hr_le hy₂
      have hU : Φ k (t₁, y₁) ∈ U_pt q := hm1 q ⟨ht_in.1, hy₁'⟩
      have hV : Φ j (t₂, y₂) ∈ V_pt q := hm2 q ⟨ht_in.2, hy₂'⟩
      change Φ j (t₂, y₂) = Φ k (t₁, y₁) at hxy
      rw [← hxy] at hU
      exact (hdisj q).notMem_of_mem_left hU hV
  choose r_pair hr_pair_pos hr_pair_disj using h_pair
  let r_box_half : ℝ := Finset.univ.inf' Finset.univ_nonempty fun k : Fin (N + 1) ↦ R_box k / 2
  let r_pair_min : ℝ := Finset.univ.inf' Finset.univ_nonempty r_pair
  have hr_box_half : 0 < r_box_half :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun k _ ↦ half_pos (hR_box k)
  have hr_pair_min : 0 < r_pair_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun p _ ↦ hr_pair_pos p
  let r_disj : ℝ := min r_box_half r_pair_min
  refine ⟨r_disj, lt_min hr_box_half hr_pair_min, fun k ↦ ?_, fun j k hjk ↦ ?_⟩
  · exact (min_le_left _ _).trans
      (Finset.inf'_le (fun k : Fin (N + 1) ↦ R_box k / 2) (Finset.mem_univ k))
  · have hr_le : r_disj ≤ r_pair (j, k) :=
      (min_le_right _ _).trans (Finset.inf'_le r_pair (Finset.mem_univ (j, k)))
    have hsub₁ : Ioo (-τ_box / 16) (τ_box + τ_box / 16) ×ˢ closedBall (0 : E_perp) r_disj ⊆
        I₁ ×ˢ closedBall (0 : E_perp) (r_pair (j, k)) := prod_mono
      (fun t ht ↦ ⟨ht.1.le, by linarith [ht.2]⟩) (closedBall_subset_closedBall hr_le)
    have hsub₂ : I₂ ×ˢ closedBall (0 : E_perp) r_disj ⊆
        I₂ ×ˢ closedBall (0 : E_perp) (r_pair (j, k)) :=
      prod_mono Subset.rfl (closedBall_subset_closedBall hr_le)
    exact (hr_pair_disj (j, k) hjk).mono (image_mono hsub₁) (image_mono hsub₂)

private lemma perturbed_flow_through_boxes
    {E_perp E' : Type*} [NormedAddCommGroup E_perp] [NormedSpace ℝ E_perp]
    [FiniteDimensional ℝ E_perp]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [BoundarylessManifold I M]
    {N : ℕ} {τ_box : ℝ} (hτ_box : 0 < τ_box)
    (Φ : Fin (N + 1) → OpenPartialHomeomorph (ℝ × E_perp) M)
    (hΦ : ∀ k, (Φ k).MDifferentiable 𝓘(ℝ, ℝ × E_perp) I)
    {h : Fin (N + 1) → (E_perp → E_perp)} {η : ℝ} (hd : ∀ k, Differentiable ℝ (h k))
    (hη : ∀ k y, ‖fderiv ℝ (h k) y - ContinuousLinearMap.id ℝ E_perp‖ ≤ η)
    (hη1 : η < 1)
    {K_box : Fin (N + 1) → Set E_perp} (hK_conv : ∀ k, Convex ℝ (K_box k))
    (hK_supp : ∀ k, ∀ z ∉ K_box k, h k z = z)
    (hsub_open : ∀ k, Ioo (-τ_box / 16) (τ_box + τ_box / 16) ×ˢ K_box k ⊆ (Φ k).source)
    (hdisj_ext : ∀ j k : Fin (N + 1), j ≠ k →
      Disjoint (Φ k '' (Ioo (-τ_box / 16) (τ_box + τ_box / 16) ×ˢ K_box k))
        (Φ j '' (Icc (τ_box / 4) (3 * τ_box / 4) ×ˢ K_box j)))
    {f : (x : M) → TangentSpace I x}
    (hX : ∀ k, ∀ p ∈ (Φ k).source,
      mfderiv 𝓘(ℝ, ℝ × E_perp) I (Φ k) p ((1 : ℝ), (0 : E_perp)) = f (Φ k p))
    {g_cd : ContMDiff I I.tangent 1
      (fun x : M ↦ (⟨x, multiTransferFlowboxPerturbation (fun _ ↦ τ_box) Φ h f x⟩ :
        TangentBundle I M))}
    (hgc : TauCeti.IsCompleteVectorField
      (multiTransferFlowboxPerturbation (fun _ ↦ τ_box) Φ h f))
    {P_tr : Fin N → E_perp → E_perp} {σ_raw : Fin N → E_perp → ℝ} {R_P : ℝ}
    (hσ_bd : ∀ k : Fin N, ∀ z ∈ ball (0 : E_perp) R_P,
      |σ_raw k z| < τ_box / (16 * (N + 1 : ℝ)))
    (hlink : ∀ k : Fin N, ∀ z ∈ ball (0 : E_perp) R_P,
      Φ k.castSucc (τ_box, z) = Φ k.succ (σ_raw k z, P_tr k z))
    {y : Fin (N + 1) → E_perp} (hy_mem : ∀ k, y k ∈ K_box k)
    (h_hy_ball : ∀ k, h k (y k) ∈ ball (0 : E_perp) R_P)
    (h_step : ∀ k : Fin N, P_tr k (h k.castSucc (y k.castSucc)) = y k.succ) :
    ∃ T_boxes > (0 : ℝ),
      TauCeti.globalFlow (multiTransferFlowboxPerturbation (fun _ ↦ τ_box) Φ h f) g_cd hgc
        T_boxes (Φ 0 (0, y 0)) =
        Φ (Fin.last N) (τ_box, h (Fin.last N) (y (Fin.last N))) := by
  have h1inf : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  have : IsManifold I 1 M := IsManifold.of_le h1inf
  let g := multiTransferFlowboxPerturbation (fun _ ↦ τ_box) Φ h f
  let ψ := TauCeti.globalFlow g g_cd hgc
  let T_reach : Fin (N + 1) → ℝ := Fin.induction τ_box
    (fun k t ↦ t + (τ_box - σ_raw k (h k.castSucc (y k.castSucc))))
  have h_reach : ∀ k : Fin (N + 1),
      0 < T_reach k ∧ ψ (T_reach k) (Φ 0 (0, y 0)) = Φ k (τ_box, h k (y k)) := by
    intro k
    induction k using Fin.induction with
    | zero =>
      refine ⟨hτ_box, ?_⟩
      change TauCeti.globalFlow g g_cd hgc τ_box (Φ 0 (0, y 0)) = Φ 0 (τ_box, h 0 (y 0))
      have heq := globalFlow_multiTransferFlowboxPerturbation_eq (fun _ ↦ hτ_box) hΦ hd
        (fun k ↦ hη k) (fun _ ↦ hη1) hK_supp hX (g_cd := g_cd) hgc 0 (hy_mem 0) (hK_conv 0)
        (by positivity : 0 < τ_box / 16) (by simpa only [neg_div] using hsub_open 0)
        (fun j hj ↦ by simpa only [neg_div] using hdisj_ext j 0 hj) ⟨hτ_box.le, le_rfl⟩
      simpa only [flowboxHomotopy_self hτ_box (h 0)] using heq
    | succ k ih =>
      obtain ⟨ih_pos, ih_eq⟩ := ih
      have hσ_abs : |σ_raw k (h k.castSucc (y k.castSucc))| < τ_box / 16 := by
        have h1 := hσ_bd k (h k.castSucc (y k.castSucc)) (h_hy_ball k.castSucc)
        have h2 : τ_box / (16 * (N + 1 : ℝ)) ≤ τ_box / 16 :=
          div_le_div_of_nonneg_left hτ_box.le (by positivity) (by linarith)
        exact h1.trans_le h2
      have hσ_lt : -(τ_box / 16) < σ_raw k (h k.castSucc (y k.castSucc)) := by
        rw [abs_lt] at hσ_abs; linarith
      have hσ_hi : σ_raw k (h k.castSucc (y k.castSucc)) ≤ τ_box / 4 := by
        rw [abs_lt] at hσ_abs; linarith
      have hT_succ_eq : T_reach k.succ =
          T_reach k.castSucc + (τ_box - σ_raw k (h k.castSucc (y k.castSucc))) :=
        Fin.induction_succ _ _ k
      refine ⟨?_, ?_⟩
      · rw [hT_succ_eq]; linarith
      · rw [hT_succ_eq, add_comm (T_reach k.castSucc), Flow.map_add, ih_eq,
          hlink k (h k.castSucc (y k.castSucc)) (h_hy_ball k.castSucc), h_step k]
        exact globalFlow_multiTransferFlowboxPerturbation_segment_eq (fun _ ↦ hτ_box) hΦ hd
          (fun j ↦ hη j) (fun _ ↦ hη1) hK_supp hX (g_cd := g_cd) hgc k.succ (hy_mem k.succ)
          (hK_conv k.succ) (by positivity : 0 < τ_box / 16)
          (by simpa only [neg_div] using hsub_open k.succ)
          (fun j hj ↦ by simpa only [neg_div] using hdisj_ext j k.succ hj) hσ_lt hσ_hi
  exact ⟨T_reach (Fin.last N), (h_reach (Fin.last N)).1, (h_reach (Fin.last N)).2⟩

private lemma unperturbed_return_avoids_boxes
    {E_perp : Type*} [NormedAddCommGroup E_perp] [NormedSpace ℝ E_perp]
    {M : Type*} [TopologicalSpace M]
    (φ : Flow ℝ M) {N : ℕ} {τ_box : ℝ} (hτ_box : 0 < τ_box)
    (Φ : Fin (N + 1) → OpenPartialHomeomorph (ℝ × E_perp) M)
    (R_box : Fin (N + 1) → ℝ)
    (hΦ_src : ∀ k,
      (Φ k).source = Ioo (-τ_box / 8) (9 * τ_box / 8) ×ˢ ball (0 : E_perp) (R_box k))
    (hΦ_flow : ∀ k, ∀ t ∈ Ioo (-τ_box / 8) (9 * τ_box / 8),
      ∀ y ∈ ball (0 : E_perp) (R_box k), Φ k (t, y) = φ t (Φ k (0, y)))
    {P_tr : Fin N → E_perp → E_perp} {σ_raw : Fin N → E_perp → ℝ} {R_P : ℝ}
    (hR_P_le : ∀ k, R_P ≤ R_box k)
    (hσ_bd : ∀ k : Fin N, ∀ z ∈ ball (0 : E_perp) R_P,
      |σ_raw k z| < τ_box / (16 * (N + 1 : ℝ)))
    (hlink : ∀ k : Fin N, ∀ z ∈ ball (0 : E_perp) R_P,
      P_tr k z ∈ ball (0 : E_perp) (R_box k.succ) ∧
      (σ_raw k z, P_tr k z) ∈ (Φ k.succ).source ∧
      Φ k.castSucc (τ_box, z) = Φ k.succ (σ_raw k z, P_tr k z))
    (T : E_perp ≃L[ℝ] E_perp) {R_ret : ℝ}
    (h_F_in_RP : ∀ z : E_perp, ‖T.symm z‖ < R_ret → ∀ k : Fin (N + 1),
      Fin.induction id (fun j f ↦ P_tr j ∘ f) k z ∈ ball (0 : E_perp) R_P)
    {x_nw : M} {T_nw : ℝ} {m : ℕ} {t_seq : Fin m → ℝ} {a_seq : Fin m → E_perp}
    (ht_strict : StrictMono t_seq)
    (ht_in_Icc : ∀ i : Fin m, t_seq i ∈ Icc 0 T_nw)
    (ht_sep : ∀ i j : Fin m, i < j → (N + 3 : ℝ) * τ_box < t_seq j - t_seq i)
    (ha_lt : ∀ i : Fin m, ‖T.symm (a_seq i)‖ < R_ret)
    (ha_eq : ∀ i : Fin m, φ (t_seq i) x_nw = Φ 0 (0, a_seq i))
    (h_complete : ∀ t ∈ Icc 0 T_nw, ∀ z : E_perp, ‖T.symm z‖ < R_ret →
      φ t x_nw = Φ 0 (0, z) → ∃ l : Fin m, t_seq l = t)
    {i j : Fin m} (hij : i < j)
    (h_no_mid : ∀ l : Fin m, i < l → l < j →
      (4 / 5 : ℝ) * ‖T.symm (a_seq j - a_seq i)‖ <
        ‖T.symm (a_seq l - (1 / 2 : ℝ) • (a_seq i + a_seq j))‖)
    {y : Fin (N + 1) → E_perp} {ρ_box : Fin (N + 1) → ℝ}
    (h_pull : ∀ k : Fin (N + 1), ∀ x ∈ closedBall (y k) (ρ_box k), ∃ a : E_perp,
      Fin.induction id (fun j f ↦ P_tr j ∘ f) k a = x ∧
      ‖T.symm (a - (1 / 2 : ℝ) • (a_seq i + a_seq j))‖ ≤
        (4 / 5 : ℝ) * ‖T.symm (a_seq j - a_seq i)‖)
    (h_in_Rret : ∀ x : E_perp,
      ‖T.symm (x - (1 / 2 : ℝ) • (a_seq i + a_seq j))‖ ≤
        (4 / 5 : ℝ) * ‖T.symm (a_seq j - a_seq i)‖ → ‖T.symm x‖ < R_ret) :
    let F_map : Fin (N + 1) → E_perp → E_perp := Fin.induction id (fun k f ↦ P_tr k ∘ f)
    let t_exit : ℝ := τ_box + poincareEntryTime τ_box P_tr σ_raw (Fin.last N) (a_seq i)
    let T_rest : ℝ := (t_seq j - t_seq i) - t_exit
    0 < T_rest ∧
    φ T_rest (Φ (Fin.last N) (τ_box, F_map (Fin.last N) (a_seq i))) = Φ 0 (0, a_seq j) ∧
    ∀ s ∈ Icc 0 T_rest, ∀ k : Fin (N + 1),
      φ s (Φ (Fin.last N) (τ_box, F_map (Fin.last N) (a_seq i))) ∉
        Φ k '' (Icc (τ_box / 4) (3 * τ_box / 4) ×ˢ closedBall (y k) (ρ_box k)) := by
  intro F_map t_exit T_rest
  obtain ⟨h_last_eq, h_last_bd⟩ := poincareEntryTime_spec φ hτ_box Φ R_box hΦ_src hΦ_flow
    hR_P_le hσ_bd hlink (h_F_in_RP (a_seq i) (ha_lt i)) (Fin.last N)
  have h_exit_bd : |poincareEntryTime τ_box P_tr σ_raw (Fin.last N) (a_seq i) -
      (N : ℝ) * τ_box| ≤ (N : ℝ) * (τ_box / (16 * (N + 1 : ℝ))) := by
    simpa [Fin.val_last] using h_last_bd
  have h_N_frac : (N : ℝ) * (τ_box / (16 * (N + 1 : ℝ))) < τ_box / 16 := by
    have h1 : (N : ℝ) / (N + 1 : ℝ) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    calc (N : ℝ) * (τ_box / (16 * (N + 1 : ℝ)))
        = ((N : ℝ) / (N + 1 : ℝ)) * (τ_box / 16) := by field_simp
      _ < 1 * (τ_box / 16) := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = τ_box / 16 := one_mul _
  have h_entry_abs : |poincareEntryTime τ_box P_tr σ_raw (Fin.last N) (a_seq i) -
      (N : ℝ) * τ_box| < τ_box / 16 := h_exit_bd.trans_lt h_N_frac
  have h_entry_bounds : (N : ℝ) * τ_box - τ_box / 16 <
        poincareEntryTime τ_box P_tr σ_raw (Fin.last N) (a_seq i) ∧
      poincareEntryTime τ_box P_tr σ_raw (Fin.last N) (a_seq i) <
        (N : ℝ) * τ_box + τ_box / 16 := by
    have h_abs := abs_lt.1 h_entry_abs
    exact ⟨by linarith [h_abs.1], by linarith [h_abs.2]⟩
  have h_t_sep := ht_sep i j hij
  have hT_rest_pos : 0 < T_rest := by
    dsimp only [T_rest, t_exit]; linarith [h_entry_bounds.2]
  have h_exit_pt : Φ (Fin.last N) (τ_box, F_map (Fin.last N) (a_seq i)) =
      φ t_exit (Φ 0 (0, a_seq i)) := by
    have hτ_in : τ_box ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) := ⟨by linarith, by linarith⟩
    have hF_in_box : F_map (Fin.last N) (a_seq i) ∈ ball (0 : E_perp) (R_box (Fin.last N)) :=
      ball_subset_ball (hR_P_le (Fin.last N)) (h_F_in_RP (a_seq i) (ha_lt i) (Fin.last N))
    rw [hΦ_flow (Fin.last N) τ_box hτ_in _ hF_in_box, h_last_eq, ← Flow.map_add]
  have h_return_eq : φ T_rest (Φ (Fin.last N) (τ_box, F_map (Fin.last N) (a_seq i))) =
      Φ 0 (0, a_seq j) := by
    rw [h_exit_pt, ← Flow.map_add, show T_rest + t_exit = t_seq j - t_seq i by
      dsimp only [T_rest]; ring, ← ha_eq i, ← Flow.map_add,
      show (t_seq j - t_seq i) + t_seq i = t_seq j by ring, ha_eq j]
  refine ⟨hT_rest_pos, h_return_eq, fun s hs k hmem ↦ ?_⟩
  obtain ⟨⟨t_box, x⟩, ⟨ht_box, hx_ball⟩, h_eq_M⟩ := hmem
  obtain ⟨a, ha_F, ha_ell⟩ := h_pull k x hx_ball
  have ha_R : ‖T.symm a‖ < R_ret := h_in_Rret a ha_ell
  obtain ⟨hk_eq, hk_bd⟩ := poincareEntryTime_spec φ hτ_box Φ R_box hΦ_src hΦ_flow
    hR_P_le hσ_bd hlink (h_F_in_RP a ha_R) k
  have hk_frac : (k : ℝ) * (τ_box / (16 * (N + 1 : ℝ))) < τ_box / 16 := by
    have h1 : (k : ℝ) / (N + 1 : ℝ) < 1 :=
      (div_lt_one (by positivity)).2
        (by exact_mod_cast Nat.lt_succ_of_le (Nat.le_of_lt_succ k.isLt))
    calc (k : ℝ) * (τ_box / (16 * (N + 1 : ℝ)))
        = ((k : ℝ) / (N + 1 : ℝ)) * (τ_box / 16) := by field_simp
      _ < 1 * (τ_box / 16) := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = τ_box / 16 := one_mul _
  have hk_bounds :
      (k : ℝ) * τ_box - τ_box / 16 < poincareEntryTime τ_box P_tr σ_raw k a ∧
      poincareEntryTime τ_box P_tr σ_raw k a < (k : ℝ) * τ_box + τ_box / 16 := by
    have h_abs := abs_lt.1 (hk_bd.trans_lt hk_frac)
    exact ⟨by linarith [h_abs.1], by linarith [h_abs.2]⟩
  let t_box_a : ℝ := t_box + poincareEntryTime τ_box P_tr σ_raw k a
  have h_tbox_a_low : τ_box / 8 < t_box_a := by
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h_mul_nn : 0 ≤ (k : ℝ) * τ_box := mul_nonneg hk_nn hτ_box.le
    dsimp only [t_box_a]; linarith [ht_box.1, hk_bounds.1]
  have h_tbox_a_hi : t_box_a < (N : ℝ) * τ_box + 13 * τ_box / 16 := by
    have hk_le : (k : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have h_mul_le : (k : ℝ) * τ_box ≤ (N : ℝ) * τ_box :=
      mul_le_mul_of_nonneg_right hk_le hτ_box.le
    dsimp only [t_box_a]; linarith [ht_box.2, hk_bounds.2]
  have h_rhs_eq : Φ k (t_box, x) = φ t_box_a (Φ 0 (0, a)) := by
    have ht_in : t_box ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) :=
      ⟨by linarith [ht_box.1], by linarith [ht_box.2]⟩
    have hx_box : x ∈ ball (0 : E_perp) (R_box k) := by
      rw [← ha_F]
      exact ball_subset_ball (hR_P_le k) (h_F_in_RP a ha_R k)
    rw [hΦ_flow k t_box ht_in x hx_box, ← ha_F, hk_eq, ← Flow.map_add]
  let t_hit : ℝ := t_seq i + t_exit + s - t_box_a
  have ht_hit_low : t_seq i < t_hit := by
    have h_diff : t_box_a < t_exit := by
      dsimp only [t_exit]; linarith [h_entry_bounds.1]
    dsimp only [t_hit]; linarith [hs.1]
  have ht_hit_hi : t_hit < t_seq j := by
    dsimp only [t_hit]; linarith [hs.2, show T_rest = (t_seq j - t_seq i) - t_exit from rfl]
  have ht_hit_Icc : t_hit ∈ Icc 0 T_nw :=
    ⟨(ht_in_Icc i).1.trans ht_hit_low.le, ht_hit_hi.le.trans (ht_in_Icc j).2⟩
  have hφ_hit : φ t_hit x_nw = Φ 0 (0, a) := by
    have h_lhs : φ (t_seq i + t_exit + s) x_nw = Φ k (t_box, x) := by
      rw [show t_seq i + t_exit + s = s + (t_exit + t_seq i) by ring, Flow.map_add,
        Flow.map_add, ha_eq i, ← h_exit_pt, h_eq_M]
    calc φ t_hit x_nw
        = φ (-t_box_a + (t_seq i + t_exit + s)) x_nw := by dsimp only [t_hit]; ring_nf
      _ = φ (-t_box_a) (φ (t_seq i + t_exit + s) x_nw) := Flow.map_add _ _ _ _
      _ = φ (-t_box_a) (Φ k (t_box, x)) := by rw [h_lhs]
      _ = φ (-t_box_a) (φ t_box_a (Φ 0 (0, a))) := by rw [h_rhs_eq]
      _ = φ (-t_box_a + t_box_a) (Φ 0 (0, a)) := (Flow.map_add _ _ _ _).symm
      _ = Φ 0 (0, a) := by simp [Flow.map_zero_apply]
  obtain ⟨l, hl_eq⟩ := h_complete t_hit ht_hit_Icc a ha_R hφ_hit
  have hil : i < l := ht_strict.lt_iff_lt.1 (hl_eq.symm ▸ ht_hit_low)
  have hlj : l < j := ht_strict.lt_iff_lt.1 (hl_eq.symm ▸ ht_hit_hi)
  have ha_l_eq : a_seq l = a := by
    have h_eq0 : Φ 0 (0, a_seq l) = Φ 0 (0, a) := by rw [← ha_eq l, hl_eq, hφ_hit]
    have h0_in : (0 : ℝ) ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) := ⟨by linarith, by linarith⟩
    have hsrc1 : (0, a_seq l) ∈ (Φ 0).source := by
      rw [hΦ_src 0]; exact ⟨h0_in, ball_subset_ball (hR_P_le 0) (h_F_in_RP _ (ha_lt l) 0)⟩
    have hsrc2 : (0, a) ∈ (Φ 0).source := by
      rw [hΦ_src 0]; exact ⟨h0_in, ball_subset_ball (hR_P_le 0) (h_F_in_RP _ ha_R 0)⟩
    exact congrArg Prod.snd ((Φ 0).injOn hsrc1 hsrc2 h_eq0)
  have h_contra := h_no_mid l hil hlj
  rw [ha_l_eq] at h_contra
  linarith

end ClosingHelpers

/-! ### 2. Main closing theorem for nonperiodic nonwandering orbits (`dim M ≥ 2`) -/

/-- **Pugh's $C^1$ Closing Lemma (nonperiodic `dim M ≥ 2` case)**:
given a complete $C^\infty$ vector field `f` on a boundaryless $C^\infty$ manifold `M` of model
dimension `≥ 2`, a finite `C^2` chart family `(Ψ, K_Ψ)`, a nonwandering point `p` that is
nonperiodic (`∀ t > 0, φ t p ≠ p`) with compact orbit closure `closure (Set.range (φ · p))`,
and any `δ > 0`, there exists a localization horizon `T_loc ≥ 0` (independent of the open
neighborhood `U`) such that for every open neighborhood `U` of `φ([-T_loc, T_loc], p)`, there
exist a complete $C^\infty$ vector field `g'` satisfying `IsC1Close I Ψ K_Ψ δ f g'`, `g' = f`
outside `U`, and a period `P > 0` for `p` under the flow of `g'`. -/
theorem exists_c1_closing_perturbation_of_nonperiodic
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    (hdim : 2 ≤ Module.finrank ℝ E')
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [BoundarylessManifold I M]
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    (hfc : TauCeti.IsCompleteVectorField f)
    {κ : Type*} [Finite κ]
    (Ψ : κ → OpenPartialHomeomorph M H) (hΨ : ∀ j, Ψ j ∈ IsManifold.maximalAtlas I 2 M)
    (K_Ψ : κ → Set M) (hK_Ψ_comp : ∀ j, IsCompact (K_Ψ j))
    (hK_Ψ_sub : ∀ j, K_Ψ j ⊆ (Ψ j).source)
    {p : M}
    (hnonper : ∀ t > (0 : ℝ), TauCeti.globalFlow f
      (hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hfc t p ≠ p)
    (hnw : IsNonwandering
      (TauCeti.globalFlow f (hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hfc) p)
    (hK_p : IsCompact (closure (Set.range (fun t : ℝ ↦ TauCeti.globalFlow f
      (hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hfc t p))))
    {δ : ℝ} (hδ : 0 < δ) :
    let h1inf : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
    let φ := TauCeti.globalFlow f (hf.of_le h1inf) hfc
    ∃ T_loc ≥ (0 : ℝ), ∀ U : Set M, IsOpen U →
      (∀ t ∈ Icc (-T_loc) T_loc, φ t p ∈ U) →
      ∃ (g' : (x : M) → TangentSpace I x)
        (hg' : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, g' x⟩ : TangentBundle I M)))
        (hgc' : TauCeti.IsCompleteVectorField g'),
        IsC1Close I Ψ K_Ψ δ f g' ∧
        (∀ y ∉ U, g' y = f y) ∧
        ∃ P > (0 : ℝ),
          (∀ t : ℝ, TauCeti.globalFlow g' (hg'.of_le h1inf) hgc' (t + P) p =
            TauCeti.globalFlow g' (hg'.of_le h1inf) hgc' t p) ∧
          TauCeti.globalFlow g' (hg'.of_le h1inf) hgc' P p = p := by
  classical
  intro h1inf φ
  have h2inf : (2 : ℕ∞ω) ≤ ∞ := by simp
  have : IsManifold I 1 M := IsManifold.of_le h1inf
  have : IsManifold I 2 M := IsManifold.of_le h2inf
  have hf1 : ContMDiff I I.tangent 1
      (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)) := hf.of_le h1inf
  let d_perp : ℕ := Module.finrank ℝ E' - 1
  have hd_pos : 0 < d_perp := by omega
  have hne_d : NeZero d_perp := ⟨hd_pos.ne'⟩
  let E_perp := EuclideanSpace ℝ (Fin d_perp)
  obtain ⟨m_cov, e_cov, K_cov, L_cov, τ₀, C_atlas, B_φ, B_φ_inv, B_f,
    he_cov, hK_cov_comp, hL_cov_comp, hKL_cov, hLe_cov, hτ₀, hC_atlas,
    hB_φ, hB_φ_inv, hB_f, hcov_Kp, hstep_cov, hB_bounds, hB_f_bd, hC_atlas_bd⟩ :=
    exists_finite_flow_chart_cover hf hfc hK_p Ψ hΨ K_Ψ hK_Ψ_comp hK_Ψ_sub
  obtain ⟨τ_box, hτ_box_eq⟩ : ∃ x : ℝ, x = (4 / 5 : ℝ) * τ₀ := ⟨_, rfl⟩
  have hτ_box : 0 < τ_box := by rw [hτ_box_eq]; positivity
  let C₁ : ℝ := transitionBumpDerivBound
  let C₂ : ℝ := transitionBumpSecondDerivBound
  have hC₁_nn : 0 ≤ C₁ := transitionBumpDerivBound_nonneg
  have hC₂_nn : 0 ≤ C₂ := transitionBumpSecondDerivBound_nonneg
  obtain ⟨denom_η, hdenom_eq⟩ : ∃ x : ℝ,
      x = 4 * C_atlas * (2 * (C₁ / τ_box) * B_φ * (B_φ_inv + 1) + 1) := ⟨_, rfl⟩
  have hdenom_pos : 0 < denom_η := by rw [hdenom_eq]; positivity
  obtain ⟨η_ctrl, hη_eq⟩ : ∃ x : ℝ, x = min (1 / 4 : ℝ) (δ / denom_η) := ⟨_, rfl⟩
  have hη_pos : 0 < η_ctrl := by rw [hη_eq]; exact lt_min (by norm_num) (div_pos hδ hdenom_pos)
  have hη_le : η_ctrl ≤ 1 / 4 := by rw [hη_eq]; exact min_le_left _ _
  have hη_bd : η_ctrl ≤ δ / denom_η := by rw [hη_eq]; exact min_le_right _ _
  have hη_half : η_ctrl ≤ 1 / 2 := hη_le.trans (by norm_num)
  have hη_lt1 : η_ctrl < 1 := hη_le.trans_lt (by norm_num)
  let N : ℕ := pughStepCount d_perp (η_ctrl / 2)
  let T_loc : ℝ := (N + 3 : ℝ) * τ_box
  refine ⟨T_loc, by positivity, fun U hU_open hU_cov ↦ ?_⟩
  let p_orb : Fin (N + 1) → M := fun k ↦ φ ((k : ℝ) * τ_box) p
  have hp_orb_Kp : ∀ k : Fin (N + 1), p_orb k ∈ closure (Set.range (fun t : ℝ ↦ φ t p)) :=
    fun k ↦ subset_closure ⟨(k : ℝ) * τ_box, rfl⟩
  choose a_idx ha_idx using fun k : Fin (N + 1) ↦ hcov_Kp (p_orb k) (hp_orb_Kp k)
  have hstep_box : ∀ a : Fin m_cov, ∀ t ∈ Icc (-τ_box / 4) (5 * τ_box / 4),
      ∀ y ∈ K_cov a, φ t y ∈ interior (L_cov a) := fun a t ht y hy ↦
    hstep_cov a t ⟨by rw [hτ_box_eq] at ht; linarith [ht.1],
      by rw [hτ_box_eq] at ht; linarith [ht.2]⟩ y hy
  have hB_box : ∀ a : Fin m_cov, ∀ t ∈ Icc (-τ_box / 4) (5 * τ_box / 4),
      ∀ z ∈ (e_cov a).extend I '' K_cov a,
        ‖fderiv ℝ (fun w : E' ↦
          (e_cov a).extend I (φ t ((e_cov a).extend I |>.symm w))) z‖ ≤ B_φ ∧
        ‖fderiv ℝ (fun w : E' ↦ (e_cov a).extend I (φ (-t) ((e_cov a).extend I |>.symm w)))
          ((e_cov a).extend I (φ t ((e_cov a).extend I |>.symm z)))‖ ≤ B_φ_inv :=
    fun a t ht z hz ↦ hB_bounds a t ⟨by rw [hτ_box_eq] at ht; linarith [ht.1],
      by rw [hτ_box_eq] at ht; linarith [ht.2]⟩ z hz
  have h_arc_sub : ∀ k : Fin (N + 1), ∀ t ∈ Icc (-τ_box / 4) (5 * τ_box / 4),
      φ t (p_orb k) ∈ U := fun k t ht ↦ by
    rw [← Flow.map_add]
    have h_in_T : t + (k : ℝ) * τ_box ∈ Icc (-T_loc) T_loc := by
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk_le : (k : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      have hk_mul_nn : 0 ≤ (k : ℝ) * τ_box := mul_nonneg hk_nn hτ_box.le
      have hk_mul_le : (k : ℝ) * τ_box ≤ (N : ℝ) * τ_box :=
        mul_le_mul_of_nonneg_right hk_le hτ_box.le
      dsimp only [T_loc]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hU_cov _ h_in_T
  have h_arc_inj : ∀ k : Fin (N + 1), ∀ t₁ ∈ Icc (-τ_box / 4) (5 * τ_box / 4),
      ∀ t₂ ∈ Icc (-τ_box / 4) (5 * τ_box / 4), t₁ ≠ t₂ →
        φ t₁ (p_orb k) ≠ φ t₂ (p_orb k) := fun k t₁ _ t₂ _ hne heq ↦ by
    have h_diff_ne :
        ∀ a b : ℝ, a < b → φ a (p_orb k) ≠ φ b (p_orb k) := fun a b hab heq_ab ↦ by
      have h1 : φ (b - a) p = p := by
        have h_ab : φ ((k : ℝ) * τ_box + a) p = φ ((k : ℝ) * τ_box + b) p := by
          simpa only [p_orb, ← Flow.map_add, add_comm] using heq_ab
        have h_back := congrArg (φ (-((k : ℝ) * τ_box + a))) h_ab
        rw [← Flow.map_add, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at h_back
        have heq_t : -((k : ℝ) * τ_box + a) + ((k : ℝ) * τ_box + b) = b - a := by ring
        rw [heq_t] at h_back
        exact h_back.symm
      exact hnonper (b - a) (sub_pos.2 hab) h1
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact h_diff_ne t₁ t₂ hlt heq
    · exact hne rfl
    · exact h_diff_ne t₂ t₁ hgt heq.symm
  have h_ex_fb : ∀ k : Fin (N + 1),
      ∃ (Q : E_perp →ₗᵢ[ℝ] E') (Φ_k : OpenPartialHomeomorph (ℝ × E_perp) M)
        (R_box B_D B_DD B_inv : ℝ),
        0 < R_box ∧ 0 ≤ B_D ∧ 0 ≤ B_DD ∧ 0 ≤ B_inv ∧
        Φ_k.source = Ioo (-τ_box / 8) (9 * τ_box / 8) ×ˢ ball (0 : E_perp) R_box ∧
        ContMDiffOn 𝓘(ℝ, ℝ × E_perp) I ∞ Φ_k Φ_k.source ∧
        ContMDiffOn I 𝓘(ℝ, ℝ × E_perp) ∞ Φ_k.symm Φ_k.target ∧
        (∀ t ∈ Ioo (-τ_box / 8) (9 * τ_box / 8), ∀ y ∈ ball (0 : E_perp) R_box,
          Φ_k (t, y) = φ t (((e_cov (a_idx k)).extend I).symm
            ((e_cov (a_idx k)).extend I (p_orb k) + Q y))) ∧
        (∀ q ∈ Φ_k.source,
          mfderiv 𝓘(ℝ, ℝ × E_perp) I Φ_k q ((1 : ℝ), (0 : E_perp)) = f (Φ_k q)) ∧
        Φ_k '' (Icc (-τ_box / 16) (17 * τ_box / 16) ×ˢ closedBall (0 : E_perp) (R_box / 2)) ⊆
          U ∩ interior (L_cov (a_idx k)) ∧
        (∀ q ∈ Icc (τ_box / 4) (3 * τ_box / 4) ×ˢ closedBall (0 : E_perp) (R_box / 2),
          ‖fderiv ℝ (fun y : E_perp ↦ (e_cov (a_idx k)).extend I (Φ_k (q.1, y))) q.2‖ ≤
            B_φ ∧
          ‖(ContinuousLinearMap.snd ℝ ℝ E_perp).comp
            (fderiv ℝ (fun z : E' ↦ Φ_k.symm (((e_cov (a_idx k)).extend I).symm z))
              ((e_cov (a_idx k)).extend I (Φ_k q)))‖ ≤ B_φ_inv + 1 ∧
          ‖fderiv ℝ (fun p : ℝ × E_perp ↦
            (e_cov (a_idx k)).extend I (Φ_k p)) q‖ ≤ B_D ∧
          ‖fderiv ℝ (fun z : E' ↦
            fderiv ℝ (fun p : ℝ × E_perp ↦ (e_cov (a_idx k)).extend I (Φ_k p))
              (Φ_k.symm (((e_cov (a_idx k)).extend I).symm z)))
            ((e_cov (a_idx k)).extend I (Φ_k q))‖ ≤ B_DD ∧
          ‖fderiv ℝ (fun z : E' ↦ Φ_k.symm (((e_cov (a_idx k)).extend I).symm z))
            ((e_cov (a_idx k)).extend I (Φ_k q))‖ ≤ B_inv) := fun k ↦ by
    obtain ⟨Q, Φ_k, R_box, B_D, B_DD, B_inv, hR, hBD, hBDD, hBinv, hsrc, hcd, hinv,
      hflow, hf_str, hsub_U, hder⟩ := exists_flowbox_around_arc hf hfc (he_cov (a_idx k))
        (hKL_cov (a_idx k)) (hLe_cov (a_idx k)) hτ_box (hstep_box (a_idx k)) hB_φ hB_φ_inv
        (hB_box (a_idx k)) (ha_idx k)
        (fderiv_flow_orbit_ne_zero hf hfc hnonper ((k : ℝ) * τ_box)) hU_open
        (h_arc_sub k) (h_arc_inj k)
    exact ⟨Q, Φ_k, R_box, B_D, B_DD, B_inv, hR, hBD, hBDD, hBinv, hsrc, hcd, hinv,
      fun t ht y hy ↦ hflow t ht y hy, hf_str, hsub_U, hder⟩
  choose Q Φ_fb R_box B_D B_DD B_inv hR_box hB_D hB_DD hB_inv hΦ_src hΦ_cd hΦ_inv
    hΦ_expr hΦ_f hΦ_sub_U hΦ_deriv using h_ex_fb
  have hΦ_flow : ∀ k : Fin (N + 1), ∀ t ∈ Ioo (-τ_box / 8) (9 * τ_box / 8),
      ∀ y ∈ ball (0 : E_perp) (R_box k), Φ_fb k (t, y) = φ t (Φ_fb k (0, y)) := by
    intro k t ht y hy
    have h0_in : (0 : ℝ) ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) := ⟨by linarith, by linarith⟩
    rw [hΦ_expr k t ht y hy, hΦ_expr k 0 h0_in y hy, Flow.map_zero_apply]
  have hΦ_zero : ∀ k : Fin (N + 1), ∀ t ∈ Ioo (-τ_box / 8) (9 * τ_box / 8),
      Φ_fb k (t, (0 : E_perp)) = φ t (p_orb k) := by
    intro k t ht
    rw [hΦ_expr k t ht 0 (mem_ball_self (hR_box k)), map_zero, add_zero]
    have hp_src : p_orb k ∈ ((e_cov (a_idx k)).extend I).source := by
      rw [(e_cov (a_idx k)).extend_source]
      exact hLe_cov (a_idx k) (interior_subset (hKL_cov (a_idx k) (interior_subset (ha_idx k))))
    rw [((e_cov (a_idx k)).extend I).left_inv hp_src]
  have hΦ_p : Φ_fb 0 (0, (0 : E_perp)) = p := by
    rw [hΦ_zero 0 0 ⟨by linarith, by linarith⟩]
    simp [p_orb, Flow.map_zero_apply]
  have hΦ_link : ∀ k : Fin N, Φ_fb k.castSucc (τ_box, (0 : E_perp)) = Φ_fb k.succ (0, 0) :=
    fun k ↦ by
      rw [hΦ_zero k.castSucc τ_box ⟨by linarith, by linarith⟩,
        hΦ_zero k.succ 0 ⟨by linarith, by linarith⟩, Flow.map_zero_apply]
      dsimp only [p_orb]
      rw [← Flow.map_add]
      congr 1
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      ring
  have h_orb_disj : ∀ j k : Fin (N + 1), j ≠ k →
      ∀ t₁ ∈ Icc (-τ_box / 16) (17 * τ_box / 16),
      ∀ t₂ ∈ Icc (τ_box / 4) (3 * τ_box / 4),
        Φ_fb k (t₁, (0 : E_perp)) ≠ Φ_fb j (t₂, (0 : E_perp)) := by
    intro j k hjk t₁ ht₁ t₂ ht₂ heq
    have ht₁_in : t₁ ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) :=
      ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
    have ht₂_in : t₂ ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) :=
      ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
    rw [hΦ_zero k t₁ ht₁_in, hΦ_zero j t₂ ht₂_in] at heq
    dsimp only [p_orb] at heq
    rw [← Flow.map_add, ← Flow.map_add] at heq
    have hne_time : t₁ + (k : ℝ) * τ_box ≠ t₂ + (j : ℝ) * τ_box := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
      · have h_le : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
        linarith [ht₁.1, ht₂.2, mul_le_mul_of_nonneg_right h_le hτ_box.le]
      · have h_le : (k : ℝ) + 1 ≤ j := by exact_mod_cast hgt
        linarith [ht₁.2, ht₂.1, mul_le_mul_of_nonneg_right h_le hτ_box.le]
    have h_diff_ne : ∀ a b : ℝ, a < b → φ a p ≠ φ b p := fun a b hab h_ab ↦ by
      have h1 : φ (b - a) p = p := by
        have h_back := congrArg (φ (-a)) h_ab
        rw [← Flow.map_add, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at h_back
        simpa [sub_eq_neg_add] using h_back.symm
      exact hnonper (b - a) (sub_pos.2 hab) h1
    rcases lt_trichotomy (t₁ + (k : ℝ) * τ_box) (t₂ + (j : ℝ) * τ_box)
      with hlt | h_eq | hgt
    · exact h_diff_ne _ _ hlt heq
    · exact hne_time h_eq
    · exact h_diff_ne _ _ hgt heq.symm
  obtain ⟨r_disj, hr_disj, hr_disj_le, hdisj_r⟩ :=
    exists_disjoint_flowbox_radii hτ_box Φ_fb R_box hR_box hΦ_src hΦ_cd h_orb_disj
  obtain ⟨P_tr, σ_raw, A_tr, R_P, hR_P, hR_P_le_box, hP_tr_cd, hP_tr0, hP_tr_deriv,
    _, _, hσ_bd, hlink_P⟩ :=
    exists_poincare_section_transitions φ hτ_box Φ_fb R_box hR_box hΦ_src hΦ_cd hΦ_inv
      hΦ_flow hΦ_link
  let F_map : Fin (N + 1) → E_perp → E_perp := Fin.induction id (fun k f ↦ P_tr k ∘ f)
  obtain ⟨T_bal, R_dom, C_ρ, hR_dom, hC_ρ, h_nl_lift⟩ :=
    @exists_nonlinear_pugh_closing_maps d_perp hne_d η_ctrl hη_pos hη_le P_tr A_tr R_P hR_P
      hP_tr_cd hP_tr0 hP_tr_deriv
  let e₀ := e_cov (a_idx 0)
  have he₀_inf : e₀ ∈ IsManifold.maximalAtlas I ∞ M := he_cov (a_idx 0)
  have he₀_1 : e₀ ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le h1inf he₀_inf
  have h_p_src : p_orb 0 ∈ (e_cov (a_idx 0)).source :=
    hLe_cov (a_idx 0) (interior_subset (hKL_cov (a_idx 0) (interior_subset (ha_idx 0))))
  have hp_orb0 : p_orb 0 = p := by simp [p_orb, Flow.map_zero_apply]
  have hp_e₀ : p ∈ e₀.source := hp_orb0 ▸ h_p_src
  let V_χ_pre : Set (ℝ × E_perp) :=
    Ioo (-τ_box / 16) (τ_box / 8) ×ˢ ball (0 : E_perp) r_disj
  have hV_χ_pre_open : IsOpen V_χ_pre := isOpen_Ioo.prod isOpen_ball
  have hV_χ_pre_sub : V_χ_pre ⊆ (Φ_fb 0).source := fun ⟨t, y⟩ ⟨ht, hy⟩ ↦ by
    rw [hΦ_src 0]
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      ball_subset_ball ((hr_disj_le 0).trans (half_le_self (hR_box 0).le)) hy⟩
  let V_χ : Set M := U ∩ (Φ_fb 0 '' V_χ_pre)
  have hΦ₀_img_eq :
      (Φ_fb 0 '' V_χ_pre) = (Φ_fb 0).target ∩ (Φ_fb 0).symm ⁻¹' V_χ_pre := by
    ext x; constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(Φ_fb 0).map_source (hV_χ_pre_sub hq), ?_⟩
      change (Φ_fb 0).symm ((Φ_fb 0) q) ∈ V_χ_pre
      rwa [(Φ_fb 0).left_inv (hV_χ_pre_sub hq)]
    · rintro ⟨hx, hmem⟩
      exact ⟨(Φ_fb 0).symm x, hmem, (Φ_fb 0).right_inv hx⟩
  have hV_χ_open : IsOpen V_χ := by
    refine hU_open.inter ?_
    rw [hΦ₀_img_eq]
    exact (Φ_fb 0).continuousOn_symm.isOpen_inter_preimage (Φ_fb 0).open_target hV_χ_pre_open
  have hp_V_χ : p ∈ V_χ := by
    have hT_loc_nn : 0 ≤ T_loc := by positivity
    have h0_in_U : p ∈ U := by
      simpa only [Flow.map_zero_apply] using hU_cov 0 ⟨neg_nonpos.2 hT_loc_nn, hT_loc_nn⟩
    refine ⟨h0_in_U, ?_⟩
    rw [← hΦ_p]
    exact ⟨(0, 0), ⟨⟨by linarith, by linarith⟩, mem_ball_self hr_disj⟩, rfl⟩
  have h_tgt_eq_img : (e₀.extend I).target = I '' e₀.target := by
    rw [e₀.extend_target, I.range_eq_univ, inter_univ, I.image_eq, I.range_eq_univ, inter_univ]
  have hz_tgt_p : e₀.extend I p ∈ (e₀.extend I).target :=
    (e₀.extend I).map_source (by rw [e₀.extend_source]; exact hp_e₀)
  have h_tgt_e₀ : (e₀.extend I).target ∈ 𝓝 (e₀.extend I p) := by
    have h_open_tgt : IsOpen (e₀.extend I).target := by
      rw [e₀.extend_target, I.range_eq_univ, inter_univ]
      exact e₀.open_target.preimage I.continuous_symm
    exact h_open_tgt.mem_nhds hz_tgt_p
  have hsymm_cont_e₀ : ContinuousAt (e₀.extend I).symm (e₀.extend I p) := by
    have hcont : ContinuousOn (e₀.extend I).symm (e₀.extend I).target := by
      rw [h_tgt_eq_img]
      exact (contMDiffOn_extend_symm he₀_1).continuousOn
    exact hcont.continuousAt h_tgt_e₀
  have hsymm_p_e₀ : (e₀.extend I).symm (e₀.extend I p) = p :=
    (e₀.extend I).left_inv (by rw [e₀.extend_source]; exact hp_e₀)
  have h_pre_V_χ : (e₀.extend I).symm ⁻¹' V_χ ∈ 𝓝 (e₀.extend I p) :=
    hsymm_cont_e₀.preimage_mem_nhds (by rw [hsymm_p_e₀]; exact hV_χ_open.mem_nhds hp_V_χ)
  obtain ⟨r_χ_ball, hr_χ_ball, hr_χ_sub⟩ :=
    Metric.mem_nhds_iff.1 (Filter.inter_mem h_tgt_e₀ h_pre_V_χ)
  let r_χ : ℝ := r_χ_ball / 2
  have hr_χ : 0 < r_χ := half_pos hr_χ_ball
  have h_ball_sub_χ : closedBall (e₀.extend I p) r_χ ⊆
      (e₀.extend I).target ∩ (e₀.extend I).symm ⁻¹' V_χ :=
    (closedBall_subset_ball (half_lt_self hr_χ_ball)).trans hr_χ_sub
  let K_χ : Set M := (e₀.extend I).symm '' closedBall (e₀.extend I p) r_χ
  obtain ⟨r_push, hr_push, hr_push_lt, h_conj_push⟩ :=
    exists_conjVectorField_by_radialPush he₀_inf hp_e₀ hr_χ
      (h_ball_sub_χ.trans inter_subset_left) hf Ψ hΨ K_Ψ hK_Ψ_comp hK_Ψ_sub (half_pos hδ)
  obtain ⟨W_ret, hW_open, hp_W, hW_noret⟩ :=
    exists_nhds_no_short_return φ hnonper (a := τ_box / 16) (b := T_loc) (by positivity)
  have hF_cont0 : ∀ k : Fin (N + 1), ContinuousAt (F_map k) 0 ∧ F_map k 0 = 0 := fun k ↦ by
    induction k using Fin.induction with
    | zero => exact ⟨continuousAt_id, rfl⟩
    | succ k ih =>
      have hP_cont : ContinuousAt (P_tr k) 0 := (hP_tr_deriv k).continuousAt
      have hc : ContinuousAt (P_tr k ∘ F_map k.castSucc) 0 :=
        ContinuousAt.comp (by simpa only [ih.2] using hP_cont) ih.1
      have heq : F_map k.succ = P_tr k ∘ F_map k.castSucc := Fin.induction_succ _ _ k
      rw [heq]
      exact ⟨hc, by simp [ih.2, hP_tr0 k]⟩
  let r_targ : ℝ := min R_P (r_disj / 2)
  have hr_targ : 0 < r_targ := lt_min hR_P (half_pos hr_disj)
  have h_F_nhds : ∀ k : Fin (N + 1),
      F_map k ⁻¹' ball (0 : E_perp) r_targ ∈ 𝓝 (0 : E_perp) :=
    fun k ↦ (hF_cont0 k).1.preimage_mem_nhds
      (isOpen_ball.mem_nhds (by rw [(hF_cont0 k).2]; exact mem_ball_self hr_targ))
  have hΦ₀_W_nhds : (fun z : E_perp ↦ Φ_fb 0 (0, z)) ⁻¹' W_ret ∈ 𝓝 (0 : E_perp) := by
    have h_at : ContinuousAt (fun z : E_perp ↦ Φ_fb 0 (0, z)) 0 := by
      have h0_src : ((0 : ℝ), (0 : E_perp)) ∈ (Φ_fb 0).source := by
        rw [hΦ_src 0]; exact ⟨⟨by linarith, by linarith⟩, mem_ball_self (hR_box 0)⟩
      have h_pair : ContinuousAt (fun z : E_perp ↦ ((0 : ℝ), z)) 0 :=
        continuousAt_const.prodMk continuousAt_id
      exact ((hΦ_cd 0).continuousOn.continuousAt
        ((Φ_fb 0).open_source.mem_nhds h0_src)).comp h_pair
    exact h_at.preimage_mem_nhds (by
      have heq0 : Φ_fb 0 (0, (0 : E_perp)) = p := hΦ_p
      exact hW_open.mem_nhds (by simpa only [heq0] using hp_W))
  have hΦ₀_e₀_nhds : (fun z : E_perp ↦ e₀.extend I (Φ_fb 0 (0, z))) ⁻¹'
      ball (e₀.extend I p) r_push ∈ 𝓝 (0 : E_perp) := by
    have h_at : ContinuousAt (fun z : E_perp ↦ e₀.extend I (Φ_fb 0 (0, z))) 0 := by
      have h0_src : ((0 : ℝ), (0 : E_perp)) ∈ (Φ_fb 0).source := by
        rw [hΦ_src 0]; exact ⟨⟨by linarith, by linarith⟩, mem_ball_self (hR_box 0)⟩
      have hcont_e₀ : ContinuousAt (e₀.extend I) p := by
        have hce : ContinuousOn (e₀.extend I) e₀.source := by
          simpa only [e₀.extend_source] using
            (e₀.contMDiffOn_extend (I := I) he₀_1).continuousOn
        exact hce.continuousAt (e₀.open_source.mem_nhds hp_e₀)
      have hΦ_at : ContinuousAt (fun z : E_perp ↦ Φ_fb 0 (0, z)) 0 :=
        ((hΦ_cd 0).continuousOn.continuousAt ((Φ_fb 0).open_source.mem_nhds h0_src)).comp
          (continuousAt_const.prodMk continuousAt_id)
      exact hcont_e₀.comp_of_eq hΦ_at hΦ_p
    exact h_at.preimage_mem_nhds (by
      have heq0 : e₀.extend I (Φ_fb 0 (0, (0 : E_perp))) = e₀.extend I p := by rw [hΦ_p]
      exact isOpen_ball.mem_nhds (by rw [heq0]; exact mem_ball_self hr_push))
  have h_small_0 : ∃ r_small > (0 : ℝ), r_small ≤ r_disj ∧
      (∀ z ∈ ball (0 : E_perp) r_small, ∀ k : Fin (N + 1),
        F_map k z ∈ ball (0 : E_perp) r_targ) ∧
      (∀ z ∈ ball (0 : E_perp) r_small, Φ_fb 0 (0, z) ∈ W_ret) ∧
      (∀ z ∈ ball (0 : E_perp) r_small,
        ‖e₀.extend I p - e₀.extend I (Φ_fb 0 (0, z))‖ < r_push) := by
    have h_all : (⋂ k : Fin (N + 1), F_map k ⁻¹' ball (0 : E_perp) r_targ) ∩
        ((fun z : E_perp ↦ Φ_fb 0 (0, z)) ⁻¹' W_ret) ∩
        ((fun z : E_perp ↦ e₀.extend I (Φ_fb 0 (0, z))) ⁻¹'
          ball (e₀.extend I p) r_push) ∈ 𝓝 (0 : E_perp) :=
      Filter.inter_mem (Filter.inter_mem
        (Filter.iInter_mem.2 fun k ↦ h_F_nhds k) hΦ₀_W_nhds) hΦ₀_e₀_nhds
    obtain ⟨r_s0, hr_s0, hr_sub⟩ := Metric.mem_nhds_iff.1 h_all
    let r_small : ℝ := min r_s0 r_disj
    refine ⟨r_small, lt_min hr_s0 hr_disj, min_le_right _ _, fun z hz k ↦ ?_,
      fun z hz ↦ (hr_sub (ball_subset_ball (min_le_left _ _) hz)).1.2, fun z hz ↦ ?_⟩
    · exact mem_iInter.1 (hr_sub (ball_subset_ball (min_le_left _ _) hz)).1.1 k
    · rw [← dist_eq_norm, dist_comm]
      exact (hr_sub (ball_subset_ball (min_le_left _ _) hz)).2
  obtain ⟨r_small, hr_small, hr_small_disj, h_small_F, h_small_W, h_small_push⟩ := h_small_0
  have h_small_RP : ∀ z ∈ ball (0 : E_perp) r_small, ∀ k : Fin (N + 1),
      F_map k z ∈ ball (0 : E_perp) R_P := fun z hz k ↦
    ball_subset_ball (min_le_left _ _) (h_small_F z hz k)
  obtain ⟨B_D_max, hB_D_max_eq⟩ :
      ∃ x : ℝ, x = Finset.univ.sup' Finset.univ_nonempty B_D := ⟨_, rfl⟩
  obtain ⟨B_DD_max, hB_DD_max_eq⟩ :
      ∃ x : ℝ, x = Finset.univ.sup' Finset.univ_nonempty B_DD := ⟨_, rfl⟩
  obtain ⟨B_inv_max, hB_inv_max_eq⟩ :
      ∃ x : ℝ, x = Finset.univ.sup' Finset.univ_nonempty B_inv := ⟨_, rfl⟩
  obtain ⟨K_M0, hK_M0_eq⟩ : ∃ x : ℝ, x = 1 +
      max (B_D_max * (C₁ / τ_box))
        (B_DD_max * (C₁ / τ_box) + B_φ * B_inv_max *
          (C₂ / τ_box ^ 2 + 2 * (C₁ / τ_box) ^ 2 * η_ctrl)) := ⟨_, rfl⟩
  have hK_M0_pos : 0 < K_M0 := by
    have hBD_nn : 0 ≤ B_D_max :=
      (hB_D 0).trans (hB_D_max_eq ▸ Finset.le_sup' B_D (Finset.mem_univ 0))
    have hBDD_nn : 0 ≤ B_DD_max :=
      (hB_DD 0).trans (hB_DD_max_eq ▸ Finset.le_sup' B_DD (Finset.mem_univ 0))
    have hBinv_nn : 0 ≤ B_inv_max :=
      (hB_inv 0).trans (hB_inv_max_eq ▸ Finset.le_sup' B_inv (Finset.mem_univ 0))
    rw [hK_M0_eq]; positivity
  obtain ⟨T_op_norm, hT_op_eq⟩ :
      ∃ x : ℝ, x = ‖(T_bal : E_perp →L[ℝ] E_perp)‖ + 1 := ⟨_, rfl⟩
  have hT_op_pos : 0 < T_op_norm := by rw [hT_op_eq]; positivity
  obtain ⟨R_c1, hR_c1_eq⟩ : ∃ x : ℝ, x = δ / (16 * C_atlas * K_M0 * C_ρ) := ⟨_, rfl⟩
  obtain ⟨R_geo, hR_geo_eq⟩ : ∃ x : ℝ, x = min (min R_dom (r_disj / (4 * C_ρ)))
      (min (R_P / (4 * C_ρ)) (r_small / T_op_norm)) := ⟨_, rfl⟩
  obtain ⟨R_ret, hR_ret_eq⟩ : ∃ x : ℝ, x = min R_c1 R_geo := ⟨_, rfl⟩
  have hR_ret_pos : 0 < R_ret := by
    have hR_c1_pos : 0 < R_c1 := by rw [hR_c1_eq]; positivity
    have hR_geo_pos : 0 < R_geo := by rw [hR_geo_eq]; positivity
    rw [hR_ret_eq]; exact lt_min hR_c1_pos hR_geo_pos
  have hR_ret_dom : R_ret ≤ R_dom := by
    rw [hR_ret_eq, hR_geo_eq]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hR_ret_small :
      ∀ z : E_perp, ‖T_bal.symm z‖ < R_ret → z ∈ ball (0 : E_perp) r_small :=
    fun z hz ↦ by
      have h1 : R_ret ≤ r_small / T_op_norm := by
        rw [hR_ret_eq, hR_geo_eq]
        exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [mem_ball, dist_zero_right]
      calc ‖z‖ = ‖T_bal (T_bal.symm z)‖ := by simp
        _ ≤ ‖(T_bal : E_perp →L[ℝ] E_perp)‖ * ‖T_bal.symm z‖ :=
            (T_bal : E_perp →L[ℝ] E_perp).le_opNorm _
        _ ≤ T_op_norm * ‖T_bal.symm z‖ :=
            mul_le_mul_of_nonneg_right (by rw [hT_op_eq]; exact le_add_of_nonneg_right zero_le_one)
              (norm_nonneg _)
        _ < T_op_norm * R_ret := mul_lt_mul_of_pos_left hz hT_op_pos
        _ ≤ T_op_norm * (r_small / T_op_norm) := mul_le_mul_of_nonneg_left h1 hT_op_pos.le
        _ = r_small := by field_simp [hT_op_pos.ne']
  have hR_ret_M0 : K_M0 * (2 * (C_ρ * R_ret)) ≤ δ / (4 * C_atlas) := by
    have h1 : R_ret ≤ R_c1 := by rw [hR_ret_eq]; exact min_le_left _ _
    have h2 : K_M0 * (2 * (C_ρ * R_ret)) ≤ K_M0 * (2 * (C_ρ * R_c1)) := by gcongr
    have h3 : K_M0 * (2 * (C_ρ * R_c1)) = δ / (8 * C_atlas) := by
      rw [hR_c1_eq]; field_simp [hC_atlas.ne', hK_M0_pos.ne', hC_ρ.ne']; ring
    have h4 : δ / (8 * C_atlas) ≤ δ / (4 * C_atlas) := by
      rw [show δ / (4 * C_atlas) = 2 * (δ / (8 * C_atlas)) by ring]
      exact le_mul_of_one_le_left (div_pos hδ (by positivity : 0 < 8 * C_atlas)).le one_le_two
    exact (h2.trans_eq h3).trans h4
  have h_dom_sub : ∀ z : E_perp, ‖T_bal.symm z‖ < R_ret →
      z ∈ ball (0 : E_perp) (R_box 0) ∧ Φ_fb 0 (0, z) ∈ W_ret := fun z hz ↦ by
    have hzs := hR_ret_small z hz
    exact ⟨ball_subset_ball (hR_P_le_box 0) (h_small_RP z hzs 0), h_small_W z hzs⟩
  have hT_sep_le : τ_box / 16 ≤ T_loc := by
    dsimp only [T_loc]
    calc τ_box / 16 ≤ 3 * τ_box := by linarith only [hτ_box]
      _ ≤ ((N : ℝ) + 3) * τ_box :=
        mul_le_mul_of_nonneg_right
          (by linarith only [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) hτ_box.le
  obtain ⟨x_nw, T_nw, m, hm_ge2, t_seq, a_seq, hT_nw_pos, ht_strict, _, _,
    ht_in_Icc, ht_sep, ha_ret, ha_0_bd, ha_last_bd, h_complete⟩ :=
    exists_poincare_return_hits φ hnw hτ_box hT_sep_le hW_noret
      (Φ_fb 0) (hR_box 0) (hΦ_src 0) (hΦ_flow 0) hΦ_p T_bal hR_ret_pos h_dom_sub
  by_cases h_inj : Function.Injective a_seq
  · have h_hne : ∃ p₀ q₀ : Fin m, p₀ < q₀ ∧ a_seq p₀ ≠ a_seq q₀ ∧
        ‖T_bal.symm (a_seq p₀)‖ ≤ R_ret / 100 ∧
        ‖T_bal.symm (a_seq q₀)‖ ≤ R_ret / 100 := by
      let i₀ : Fin m := ⟨0, by omega⟩
      let j₀ : Fin m := ⟨m - 1, by omega⟩
      have hij₀ : i₀ < j₀ := by change 0 < m - 1; omega
      exact ⟨i₀, j₀, hij₀, fun heq ↦ hij₀.ne (h_inj heq), ha_0_bd, ha_last_bd⟩
    obtain ⟨i, j, hij, haij, _, h_in_Rret, h_no_mid⟩ :=
      exists_weighted_clean_closest_pair T_bal hR_ret_pos a_seq (fun k ↦ (ha_ret k).1) h_hne
    have hr_pos : 0 < ‖T_bal.symm (a_seq j - a_seq i)‖ := by
      rw [norm_pos_iff, map_sub, sub_ne_zero]
      exact fun heq ↦ haij (T_bal.symm.injective heq.symm)
    obtain ⟨y, ρ_box, h_push, hy0, hP_step, hh_last, hρ_pos, hρ_bd, hh_cd, hh_fd, hh_bij,
      hh_supp, hh_disp, h_pull⟩ :=
      h_nl_lift hR_ret_pos hR_ret_dom (a_seq i) (a_seq j) hr_pos (ha_ret i).1 (ha_ret j).1
    let K_box : Fin (N + 1) → Set E_perp := fun k ↦ closedBall (y k) (ρ_box k)
    have hK_box_comp : ∀ k, IsCompact (K_box k) := fun k ↦ isCompact_closedBall _ _
    have hK_box_conv : ∀ k, Convex ℝ (K_box k) := fun k ↦ convex_closedBall _ _
    have h_in_Rret_symm : ∀ x : E_perp,
        ‖T_bal.symm (x - (1 / 2 : ℝ) • (a_seq i + a_seq j))‖ ≤
          (4 / 5 : ℝ) * ‖T_bal.symm (a_seq j - a_seq i)‖ → ‖T_bal.symm x‖ < R_ret := by
      intro x hx; exact h_in_Rret x hx
    have h_pull_symm : ∀ k : Fin (N + 1), ∀ x ∈ K_box k, ∃ a : E_perp,
        F_map k a = x ∧
        ‖T_bal.symm (a - (1 / 2 : ℝ) • (a_seq i + a_seq j))‖ ≤
          (4 / 5 : ℝ) * ‖T_bal.symm (a_seq j - a_seq i)‖ := h_pull
    have hK_box_sub_disj : ∀ k, K_box k ⊆ closedBall (0 : E_perp) r_disj := fun k x hx ↦ by
      obtain ⟨a, ha_F, ha_ell⟩ := h_pull_symm k x hx
      have ha_R := h_in_Rret_symm a ha_ell
      have ha_sm := hR_ret_small a ha_R
      have hx_bd := mem_ball.1 (h_small_F a ha_sm k)
      rw [ha_F, dist_zero_right] at hx_bd
      exact mem_closedBall_zero_iff.2 (hx_bd.le.trans ((min_le_right _ _).trans
        (half_le_self hr_disj.le)))
    have hK_box_sub_RP : ∀ k, K_box k ⊆ ball (0 : E_perp) R_P := fun k x hx ↦ by
      obtain ⟨a, ha_F, ha_ell⟩ := h_pull_symm k x hx
      rw [← ha_F]
      exact h_small_RP a (hR_ret_small a (h_in_Rret_symm a ha_ell)) k
    have hK_box_sub_half : ∀ k, K_box k ⊆ closedBall (0 : E_perp) (R_box k / 2) := fun k ↦
      (hK_box_sub_disj k).trans (closedBall_subset_closedBall (hr_disj_le k))
    have hsub_K : ∀ k, Icc (τ_box / 4) (3 * τ_box / 4) ×ˢ K_box k ⊆ (Φ_fb k).source :=
      fun k q hq ↦ by
        rw [hΦ_src k]
        refine ⟨⟨by linarith only [hτ_box, hq.1.1], by linarith only [hτ_box, hq.1.2]⟩,
          closedBall_subset_ball (half_lt_self (hR_box k)) (hK_box_sub_half k hq.2)⟩
    have hsub_open :
        ∀ k, Ioo (-τ_box / 16) (τ_box + τ_box / 16) ×ˢ K_box k ⊆ (Φ_fb k).source :=
      fun k q hq ↦ by
        rw [hΦ_src k]
        refine ⟨⟨by linarith only [hτ_box, hq.1.1], by linarith only [hτ_box, hq.1.2]⟩,
          closedBall_subset_ball (half_lt_self (hR_box k)) (hK_box_sub_half k hq.2)⟩
    have hdisj_ext : ∀ j k : Fin (N + 1), j ≠ k →
        Disjoint (Φ_fb k '' (Ioo (-τ_box / 16) (τ_box + τ_box / 16) ×ˢ K_box k))
          (Φ_fb j '' (Icc (τ_box / 4) (3 * τ_box / 4) ×ˢ K_box j)) := fun j k hjk ↦
      (hdisj_r j k hjk).mono (image_mono (prod_mono Subset.rfl (hK_box_sub_disj k)))
        (image_mono (prod_mono Subset.rfl (hK_box_sub_disj j)))
    have hdisj_K : Pairwise fun a b : Fin (N + 1) ↦
        Disjoint (Φ_fb a '' (Icc (τ_box / 4) (3 * τ_box / 4) ×ˢ K_box a))
          (Φ_fb b '' (Icc (τ_box / 4) (3 * τ_box / 4) ×ˢ K_box b)) := fun a b hab ↦
      (hdisj_ext b a hab.symm).mono_left (image_mono (prod_mono
        (Icc_subset_Ioo (by linarith only [hτ_box]) (by linarith only [hτ_box])) Subset.rfl))
    let g := multiTransferFlowboxPerturbation (fun _ : Fin (N + 1) ↦ τ_box) Φ_fb h_push f
    have hΦ_md : ∀ k, (Φ_fb k).MDifferentiable 𝓘(ℝ, ℝ × E_perp) I := fun k ↦
      ⟨fun q hq ↦ ((hΦ_cd k) q hq).mdifferentiableWithinAt (by positivity),
       fun w hw ↦ ((hΦ_inv k) w hw).mdifferentiableWithinAt (by positivity)⟩
    have hh_diff : ∀ k, Differentiable ℝ (h_push k) := fun k ↦
      ((hh_cd k).of_le (by simp)).differentiable one_ne_zero
    have hg_cd : ContMDiff I I.tangent ∞
        (fun x : M ↦ (⟨x, g x⟩ : TangentBundle I M)) :=
      contMDiff_multiTransferFlowboxPerturbation_infty (fun _ ↦ hτ_box) hΦ_cd hΦ_inv hh_cd
        hh_fd (fun _ ↦ hη_lt1) hK_box_comp hh_supp hsub_K hdisj_K hf hΦ_f
    have hgc : TauCeti.IsCompleteVectorField g :=
      isCompleteVectorField_multiTransferFlowboxPerturbation (fun _ ↦ hτ_box) hΦ_md hh_diff
        hh_fd (fun _ ↦ hη_lt1) hK_box_comp hh_supp hsub_K hf1 hfc hΦ_f (hg_cd.of_le h1inf)
    have hS_cov_L : ∀ k, Φ_fb k '' (Icc (τ_box / 4) (3 * τ_box / 4) ×ˢ K_box k) ⊆
        L_cov (a_idx k) := fun k x ⟨q, hq, hqx⟩ ↦ by
      have h_mem : x ∈ U ∩ interior (L_cov (a_idx k)) :=
        hΦ_sub_U k ⟨q, ⟨⟨by linarith only [hτ_box, hq.1.1],
          by linarith only [hτ_box, hq.1.2]⟩, hK_box_sub_half k hq.2⟩, hqx⟩
      exact interior_subset h_mem.2
    have hS_cov_U : ∀ k, Φ_fb k '' (Icc (τ_box / 4) (3 * τ_box / 4) ×ˢ K_box k) ⊆ U :=
      fun k x ⟨q, hq, hqx⟩ ↦
        (hΦ_sub_U k ⟨q, ⟨⟨by linarith only [hτ_box, hq.1.1],
          by linarith only [hτ_box, hq.1.2]⟩, hK_box_sub_half k hq.2⟩, hqx⟩).1
    have h_M0_bd :
        ∀ k : Fin (N + 1), ∀ z : E_perp, ‖h_push k z - z‖ ≤ 2 * (C_ρ * R_ret) :=
      fun k z ↦ (hh_disp k z).trans (mul_le_mul_of_nonneg_left (hρ_bd k) zero_le_two)
    have h_chart_c1 : ∀ k : Fin (N + 1), IsC1CloseOnChart I (e_cov (a_idx k)) (L_cov (a_idx k))
        (δ / (2 * C_atlas)) f
        (transferFlowboxPerturbation τ_box (Φ_fb k) (h_push k) f) := fun k ↦ by
      have hsep := isC1CloseOnChart_transferFlowboxPerturbation_separated hτ_box (hK_box_comp k)
        (hsub_K k) ((hΦ_cd k).of_le (by simp)) ((hΦ_inv k).of_le (by simp))
        (IsManifold.maximalAtlas_subset_of_le h2inf (he_cov (a_idx k)))
        ((hS_cov_L k).trans (hLe_cov (a_idx k))) (hΦ_f k)
        hB_φ (by linarith only [hB_φ_inv]) (hB_D k) (hB_DD k) (hB_inv k)
        (fun q hq ↦ (hΦ_deriv k q ⟨hq.1, hK_box_sub_half k hq.2⟩).1)
        (fun q hq ↦ (hΦ_deriv k q ⟨hq.1, hK_box_sub_half k hq.2⟩).2.1)
        (fun q hq ↦ (hΦ_deriv k q ⟨hq.1, hK_box_sub_half k hq.2⟩).2.2.1)
        (fun q hq ↦ (hΦ_deriv k q ⟨hq.1, hK_box_sub_half k hq.2⟩).2.2.2.1)
        (fun q hq ↦ (hΦ_deriv k q ⟨hq.1, hK_box_sub_half k hq.2⟩).2.2.2.2)
        ((hh_cd k).of_le (by simp)) (hh_fd k) hη_half (hh_supp k) (h_M0_bd k)
        (hLe_cov (a_idx k))
      exact hsep.mono Subset.rfl (closing_c1_error_bound hτ_box hC_atlas hB_φ hB_φ_inv
        hC₁_nn hC₂_nn hC_ρ hR_ret_pos hη_pos hδ
        (hB_D_max_eq ▸ Finset.le_sup' B_D (Finset.mem_univ k))
        (hB_DD_max_eq ▸ Finset.le_sup' B_DD (Finset.mem_univ k))
        (hB_inv_max_eq ▸ Finset.le_sup' B_inv (Finset.mem_univ k))
        (by rw [hK_M0_eq]; exact (le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one))
        (by rw [hK_M0_eq]; exact (le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one))
        hR_ret_M0 hη_bd hdenom_eq)
    have hg_c1 : IsC1Close I Ψ K_Ψ (δ / 2) f g :=
      isC1Close_multiTransferFlowboxPerturbation_of_disjoint (fun _ ↦ hτ_box) hΦ_cd hΦ_inv
        hh_cd hh_fd (fun _ ↦ hη_lt1) hK_box_comp hh_supp hsub_K hdisj_K hf hΦ_f e_cov L_cov
        a_idx hS_cov_L Ψ hΨ K_Ψ hK_Ψ_sub (half_pos hδ).le hC_atlas_bd
        (ε_k := fun _ ↦ δ / (2 * C_atlas)) h_chart_c1 fun _ ↦ le_of_eq (by
          calc C_atlas * (δ / (2 * C_atlas))
              = (C_atlas / C_atlas) * (δ / 2) := by ring
            _ = δ / 2 := by rw [div_self hC_atlas.ne', one_mul])
    have hg_out_U : ∀ z ∉ U, g z = f z := fun z hzU ↦ by
      dsimp only [g]
      rw [multiTransferFlowboxPerturbation_def, Finset.sum_eq_zero (fun k _ ↦ ?_), add_zero]
      have hzS : z ∉ Φ_fb k '' (Icc (τ_box / 4) (3 * τ_box / 4) ×ˢ K_box k) :=
        fun hm ↦ hzU (hS_cov_U k hm)
      rw [transferFlowboxPerturbation_eq_of_notMem_support hτ_box (hΦ_md k) (hh_diff k)
        (hh_fd k) hη_lt1 (hh_supp k) (hΦ_f k) hzS, sub_self]
    have hg_on_Kχ : ∀ z ∈ K_χ, g z = f z := fun z hzK ↦ by
      obtain ⟨w, hw, rfl⟩ := hzK
      have hz_V : (e₀.extend I).symm w ∈ V_χ := (h_ball_sub_χ hw).2
      obtain ⟨_, ⟨t₀, y₀⟩, ⟨ht₀, hy₀⟩, h_eq0⟩ := hz_V
      dsimp only [g]
      rw [multiTransferFlowboxPerturbation_def, Finset.sum_eq_zero (fun k _ ↦ ?_), add_zero]
      have h_not : (e₀.extend I).symm w ∉
          Φ_fb k '' (Icc (τ_box / 4) (3 * τ_box / 4) ×ˢ K_box k) := by
        intro hmem
        by_cases hk0 : k = 0
        · subst hk0
          obtain ⟨⟨t₁, y₁⟩, ⟨ht₁, hy₁⟩, h_eq1⟩ := hmem
          have hsrc0 : (t₀, y₀) ∈ (Φ_fb 0).source := hV_χ_pre_sub ⟨ht₀, hy₀⟩
          have hsrc1 : (t₁, y₁) ∈ (Φ_fb 0).source := hsub_K 0 ⟨ht₁, hy₁⟩
          have ht_eq : t₀ = t₁ :=
            congrArg Prod.fst ((Φ_fb 0).injOn hsrc0 hsrc1 (h_eq0.trans h_eq1.symm))
          have ht₀' : t₀ < τ_box / 8 := ht₀.2
          have ht₁' : τ_box / 4 ≤ t₁ := ht₁.1
          linarith only [hτ_box, ht_eq, ht₀', ht₁']
        · have h_in_ext : (e₀.extend I).symm w ∈
              Φ_fb 0 ''
                (Ioo (-τ_box / 16) (τ_box + τ_box / 16) ×ˢ closedBall (0 : E_perp) r_disj) :=
            ⟨(t₀, y₀), ⟨⟨ht₀.1, by linarith only [hτ_box, ht₀.2]⟩,
              mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hy₀).le⟩, h_eq0⟩
          have h_in_k : (e₀.extend I).symm w ∈ Φ_fb k ''
              (Icc (τ_box / 4) (3 * τ_box / 4) ×ˢ closedBall (0 : E_perp) r_disj) := by
            obtain ⟨q, hq, hqq⟩ := hmem
            exact ⟨q, ⟨hq.1, hK_box_sub_disj k hq.2⟩, hqq⟩
          exact (hdisj_r k 0 hk0).notMem_of_mem_left h_in_ext h_in_k
      rw [transferFlowboxPerturbation_eq_of_notMem_support hτ_box (hΦ_md k) (hh_diff k)
        (hh_fd k) hη_lt1 (hh_supp k) (hΦ_f k) h_not, sub_self]
    have hy_mem :
        ∀ k : Fin (N + 1), y k ∈ K_box k := fun k ↦ mem_closedBall_self (hρ_pos k).le
    have h_hy_ball : ∀ k : Fin (N + 1), h_push k (y k) ∈ ball (0 : E_perp) R_P := fun k ↦ by
      have h_in_K : h_push k (y k) ∈ K_box k := by
        by_contra hnot
        have heq := (hh_bij k).injective (hh_supp k _ hnot)
        rw [heq] at hnot
        exact hnot (hy_mem k)
      exact hK_box_sub_RP k h_in_K
    obtain ⟨T_boxes, hT_boxes_pos, h_seg1⟩ :=
      perturbed_flow_through_boxes hτ_box Φ_fb hΦ_md hh_diff hh_fd hη_lt1 hK_box_conv
        hh_supp hsub_open hdisj_ext hΦ_f hgc hσ_bd (fun k z hz ↦ (hlink_P k z hz).2.2)
        hy_mem h_hy_ball hP_step
    rw [hy0, hh_last] at h_seg1
    let t_exit_i : ℝ := τ_box + poincareEntryTime τ_box P_tr σ_raw (Fin.last N) (a_seq i)
    let T_rest : ℝ := (t_seq j - t_seq i) - t_exit_i
    obtain ⟨hT_rest_pos, h_ret_eq, h_avoids⟩ :=
      unperturbed_return_avoids_boxes φ hτ_box Φ_fb R_box hΦ_src hΦ_flow hR_P_le_box hσ_bd
        hlink_P T_bal (fun z hz ↦ h_small_RP z (hR_ret_small z hz))
        ht_strict ht_in_Icc ht_sep (fun l ↦ (ha_ret l).1) (fun l ↦ (ha_ret l).2) h_complete
        hij h_no_mid h_pull_symm h_in_Rret_symm
    have h_seg2 : TauCeti.globalFlow g (hg_cd.of_le h1inf) hgc T_rest
        (Φ_fb (Fin.last N) (τ_box, F_map (Fin.last N) (a_seq i))) = Φ_fb 0 (0, a_seq j) := by
      have h_avoids' : ∀ s ∈ Icc 0 T_rest, ∀ k,
          TauCeti.globalFlow f hf1 hfc s
            (Φ_fb (Fin.last N) (τ_box, F_map (Fin.last N) (a_seq i))) ∉
              Φ_fb k '' (Icc (τ_box / 4) (3 * τ_box / 4) ×ˢ K_box k) := h_avoids
      have h_eq_unp := globalFlow_multiTransferFlowboxPerturbation_eq_globalFlow_of_disjoint
        (τ := fun _ ↦ τ_box) (K := K_box) (fun _ ↦ hτ_box) hΦ_md hh_diff
        (fun k x ↦ hh_fd k x) (fun _ ↦ hη_lt1) hK_box_comp hh_supp hsub_K hf1 hfc hΦ_f
        (g_cd := hg_cd.of_le h1inf) hgc hT_rest_pos.le h_avoids'
      exact h_eq_unp.trans h_ret_eq
    let q₀ : M := Φ_fb 0 (0, a_seq j)
    let P_per : ℝ := T_rest + T_boxes
    have hP_pos : 0 < P_per := add_pos hT_rest_pos hT_boxes_pos
    have hq₀_per : ∀ t : ℝ,
        TauCeti.globalFlow g (hg_cd.of_le h1inf) hgc (t + P_per) q₀ =
        TauCeti.globalFlow g (hg_cd.of_le h1inf) hgc t q₀ := fun t ↦ by
      have h_ret : TauCeti.globalFlow g (hg_cd.of_le h1inf) hgc P_per q₀ = q₀ := by
        dsimp only [P_per]
        rw [Flow.map_add, h_seg1, h_seg2]
      rw [Flow.map_add, h_ret]
    have hq₀_small := hR_ret_small (a_seq j) (ha_ret j).1
    have hq₀_e₀ : q₀ ∈ e₀.source := by
      have h_mem : q₀ ∈ U ∩ interior (L_cov (a_idx 0)) :=
        hΦ_sub_U 0 ⟨(0, a_seq j),
          ⟨⟨by linarith only [hτ_box], by linarith only [hτ_box]⟩,
          mem_closedBall_zero_iff.2 ((mem_ball_zero_iff.1 hq₀_small).le.trans
            (hr_small_disj.trans (hr_disj_le 0)))⟩, rfl⟩
      exact hLe_cov (a_idx 0) (interior_subset h_mem.2)
    have hq₀_push : ‖e₀.extend I p - e₀.extend I q₀‖ < r_push :=
      h_small_push (a_seq j) hq₀_small
    obtain ⟨g', hg', hgc', hg'_c1, hg'_out, h_per_p, h_per_P⟩ :=
      h_conj_push hg_cd hgc hg_on_Kχ hq₀_e₀ hq₀_push hq₀_per
    refine ⟨g', hg', hgc',
      (isC1Close_trans hΨ hK_Ψ_sub hf1 (hg_cd.of_le h1inf) (hg'.of_le h1inf) hg_c1 hg'_c1).mono
        (add_halves δ).le,
      fun z hzU ↦ ?_, P_per, hP_pos, h_per_p, h_per_P⟩
    have hz_Kχ : z ∉ K_χ := fun ⟨w, hw, hzw⟩ ↦ by
      have hV : (e₀.extend I).symm w ∈ V_χ := (h_ball_sub_χ hw).2
      rw [hzw] at hV
      exact hzU hV.1
    rw [hg'_out z hz_Kχ, hg_out_U z hzU]
  · rw [Function.Injective] at h_inj
    push Not at h_inj
    obtain ⟨i, j, h_aij, hne_ij⟩ := h_inj
    have h_pair_ord : ∃ i' j' : Fin m, i' < j' ∧ a_seq i' = a_seq j' := by
      rcases lt_or_gt_of_ne hne_ij with hlt | hgt
      · exact ⟨i, j, hlt, h_aij⟩
      · exact ⟨j, i, hgt, h_aij.symm⟩
    obtain ⟨i', j', hij', haij'⟩ := h_pair_ord
    let q₀ : M := Φ_fb 0 (0, a_seq i')
    let P_per : ℝ := t_seq j' - t_seq i'
    have hP_pos : 0 < P_per := sub_pos.2 (ht_strict hij')
    have hq₀_per : ∀ t : ℝ, φ (t + P_per) q₀ = φ t q₀ := fun t ↦ by
      have h_ret : φ P_per q₀ = q₀ := by
        calc φ P_per q₀ = φ (t_seq j' - t_seq i') (φ (t_seq i') x_nw) := by
              rw [(ha_ret i').2]
          _ = φ (t_seq j') x_nw := by rw [← Flow.map_add]; congr 1; ring
          _ = Φ_fb 0 (0, a_seq j') := (ha_ret j').2
          _ = q₀ := by dsimp [q₀]; rw [haij']
      rw [Flow.map_add, h_ret]
    have hq₀_small := hR_ret_small (a_seq i') (ha_ret i').1
    have hq₀_e₀ : q₀ ∈ e₀.source := by
      have h_mem : q₀ ∈ U ∩ interior (L_cov (a_idx 0)) :=
        hΦ_sub_U 0 ⟨(0, a_seq i'),
          ⟨⟨by linarith only [hτ_box], by linarith only [hτ_box]⟩,
          mem_closedBall_zero_iff.2 ((mem_ball_zero_iff.1 hq₀_small).le.trans
            (hr_small_disj.trans (hr_disj_le 0)))⟩, rfl⟩
      exact hLe_cov (a_idx 0) (interior_subset h_mem.2)
    have hq₀_push : ‖e₀.extend I p - e₀.extend I q₀‖ < r_push :=
      h_small_push (a_seq i') hq₀_small
    obtain ⟨g', hg', hgc', hg'_c1, hg'_out, h_per_p, h_per_P⟩ :=
      h_conj_push hf hfc (fun _ _ ↦ rfl) hq₀_e₀ hq₀_push hq₀_per
    refine ⟨g', hg', hgc', hg'_c1.mono (half_le_self hδ.le), fun z hzU ↦ ?_,
      P_per, hP_pos, h_per_p, h_per_P⟩
    have hz_Kχ : z ∉ K_χ := fun ⟨w, hw, hzw⟩ ↦ by
      have hV : (e₀.extend I).symm w ∈ V_χ := (h_ball_sub_χ hw).2
      rw [hzw] at hV
      exact hzU hV.1
    exact hg'_out z hz_Kχ

end Dynamics.ClosingLemma
