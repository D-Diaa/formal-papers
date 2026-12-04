module

public import PaperLib.Analysis.PDE.MongeAmpere.SavinDomain

import PaperLib.Analysis.PDE.MongeAmpere.SavinStrict
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Convex.MongeAmpere.Comparison

/-!
# Boundary Barrier and Ray Convexity Estimates

This module provides geometric and barrier helpers used in the proof of the non-tangential
boundary `C^{1, β}` gradient estimate (`BoundaryHolder.lean`):

* `convexOn_closure_of_continuousOn_of_convexOn`: extends convexity of a continuous function
  from `Ω` to `closure Ω`.
* `det_diag_rankOne`: determinant of `σ I + (M₁ - σ) (e₁ ⊗ e₁)` for unit `e₁`.
* `exists_uniform_boundary_curve_point`: uniform-radius boundary graph point along any unit
  tangent direction at `z₀ ∈ frontier Ω`.
* `convex_ray_bound_from_upper_point`: convexity ray estimate at a cone point `x ∈ Ω` from an
  upper point `p_* ∈ closure Ω`.
* `exists_coercive_cap_point_of_det_le`: diagonal rank-one lower barrier comparison on the slab
  `{q ∈ Ω | ⟪q - z₀, e₁⟫ < H₁}` showing that when the tangent quadratic form `Q` is coercive on
  `e₁^⊥`, there exists a cap point `p_* ∈ closure Ω` at height `H₁` with `v p_* ≤ c₂ δ₀ H₁`.
-/

public section

noncomputable section

namespace TauCeti.PDE.MongeAmpere

open Filter InnerProductSpace MeasureTheory Measure Metric Module Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

section BoundaryBarrierHelpers

/-- A function continuous on `closure Ω` and convex on `Ω` is convex on `closure Ω`. -/
theorem convexOn_closure_of_continuousOn_of_convexOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩc : Convex ℝ Ω) (hv_c : ContinuousOn v (closure Ω)) (hv_conv : ConvexOn ℝ Ω v) :
    ConvexOn ℝ (closure Ω) v := by
  let E := EuclideanSpace ℝ (Fin n)
  refine ⟨hΩc.closure, fun a ha b hb s₁ s₂ hs₁ hs₂ hsum ↦ ?_⟩
  have hnb : ((𝓝[Ω] a) ×ˢ (𝓝[Ω] b)).NeBot :=
    (mem_closure_iff_nhdsWithin_neBot.1 ha).prod (mem_closure_iff_nhdsWithin_neBot.1 hb)
  have hta : Tendsto (fun p : E × E ↦ p.1) ((𝓝[Ω] a) ×ˢ (𝓝[Ω] b)) (𝓝[closure Ω] a) :=
    (tendsto_id.mono_left (nhdsWithin_mono a subset_closure)).comp tendsto_fst
  have htb : Tendsto (fun p : E × E ↦ p.2) ((𝓝[Ω] a) ×ˢ (𝓝[Ω] b)) (𝓝[closure Ω] b) :=
    (tendsto_id.mono_left (nhdsWithin_mono b subset_closure)).comp tendsto_snd
  have ht_comb : Tendsto (fun p : E × E ↦ s₁ • p.1 + s₂ • p.2) ((𝓝[Ω] a) ×ˢ (𝓝[Ω] b))
      (𝓝[closure Ω] (s₁ • a + s₂ • b)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).comp tendsto_fst).const_smul s₁).add
        (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).comp tendsto_snd).const_smul s₂)
    · filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
      exact subset_closure (hΩc hp.1 hp.2 hs₁ hs₂ hsum)
  have hl : Tendsto (fun p : E × E ↦ v (s₁ • p.1 + s₂ • p.2)) ((𝓝[Ω] a) ×ˢ (𝓝[Ω] b))
      (𝓝 (v (s₁ • a + s₂ • b))) :=
    Tendsto.comp (hv_c (s₁ • a + s₂ • b) (hΩc.closure ha hb hs₁ hs₂ hsum)) ht_comb
  have hr : Tendsto (fun p : E × E ↦ s₁ * v p.1 + s₂ * v p.2) ((𝓝[Ω] a) ×ˢ (𝓝[Ω] b))
      (𝓝 (s₁ * v a + s₂ * v b)) :=
    ((Tendsto.comp (hv_c a ha) hta).const_mul s₁).add ((Tendsto.comp (hv_c b hb) htb).const_mul s₂)
  simp only [smul_eq_mul]
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
  change v (s₁ • p.1 + s₂ • p.2) ≤ s₁ * v p.1 + s₂ * v p.2
  simpa only [smul_eq_mul] using hv_conv.2 hp.1 hp.2 hs₁ hs₂ hsum

/-- Determinant of the rank-one perturbation `σ • id + (M₁ - σ) • (⟪·, e₁⟫ e₁)` for unit `e₁`. -/
theorem det_diag_rankOne {n : ℕ} (hn : 0 < n)
    {e₁ : EuclideanSpace ℝ (Fin n)} (he₁ : ‖e₁‖ = 1) (M₁ σ : ℝ) :
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
        (M₁ - σ) • ContinuousLinearMap.smulRight
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) e₁) e₁
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det = M₁ * σ ^ (n - 1) := by
  intro L
  let E := EuclideanSpace ℝ (Fin n)
  set i₀ : Fin n := ⟨0, hn⟩
  set e₀ : E := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by
    rw [show e₀ = EuclideanSpace.basisFun (Fin n) ℝ i₀ from
      (EuclideanSpace.basisFun_apply (Fin n) ℝ i₀).symm]
    exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i₀
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_map_unit he₀ he₁
  let b : OrthonormalBasis (Fin n) ℝ E := (EuclideanSpace.basisFun (Fin n) ℝ).map R
  have hb0 : b i₀ = e₁ := by
    rw [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply]; exact hR
  have hL_apply : ∀ v : E, L v = σ • v + ((M₁ - σ) * ⟪v, e₁⟫_ℝ) • e₁ := fun v ↦ by
    simp only [L, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_comm e₁ v, smul_smul]
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis (L : E →ₗ[ℝ] E) =
      Matrix.diagonal (fun i : Fin n ↦ if i = i₀ then M₁ else σ) := by
    ext i j
    rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply,
      OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, Matrix.diagonal_apply]
    by_cases hj : j = i₀
    · subst hj
      have hLb : L (b i₀) = M₁ • b i₀ := by
        rw [hb0, hL_apply e₁, real_inner_self_eq_norm_sq, he₁, one_pow, mul_one, ← add_smul]
        congr 1; ring
      rw [hLb, real_inner_smul_right]
      by_cases hij : i = i₀
      · subst hij; simp [b.orthonormal.1 i₀]
      · simp [hij, b.orthonormal.2 hij]
    · have hj_orth : ⟪b j, e₁⟫_ℝ = 0 := by rw [← hb0]; exact b.orthonormal.2 hj
      have hLb : L (b j) = σ • b j := by
        rw [hL_apply (b j), hj_orth, mul_zero, zero_smul, add_zero]
      rw [hLb, real_inner_smul_right]
      by_cases hij : i = j
      · subst hij; simp [hj, b.orthonormal.1 i]
      · simp [hij, b.orthonormal.2 hij]
  rw [← LinearMap.det_toMatrix b.toBasis, hmat, Matrix.det_diagonal,
    Finset.prod_ite, Finset.filter_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Finset.prod_const, Finset.card_singleton, pow_one]
  have hcard : (Finset.univ.filter (fun i : Fin n ↦ ¬i = i₀)).card = n - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin]
  rw [hcard]

/-- Uniform-radius boundary curve point along any unit tangent direction `v ⊥ ∇ ρ z₀` at
`z₀ ∈ frontier Ω`: for every `s ∈ (0, s_unif)`, there exists `t ∈ (0, (M_H / c_g) s²)` with
`z₀ + s • v + t • e₁ ∈ frontier Ω`, where `s_unif` depends only on `(c_g, M_H, δ_W)`. -/
theorem exists_uniform_boundary_curve_point {n : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {c c_g M_H δ_W : ℝ}
    (hΩo : IsOpen Ω) (hWo : IsOpen W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hc : 0 < c) (hcg_pos : 0 < c_g) (hMH_pos : 0 < M_H) (hδW_pos : 0 < δ_W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    (hhessρ : ∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n),
      c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    {z₀ : EuclideanSpace ℝ (Fin n)} (hρz₀ : ρ z₀ = 0) (hcg : c_g ≤ ‖∇ ρ z₀‖)
    (hball : closedBall z₀ δ_W ⊆ W)
    (hHb : ∀ y ∈ closedBall z₀ δ_W, ‖fderiv ℝ (∇ ρ) y‖ ≤ M_H)
    {v : EuclideanSpace ℝ (Fin n)} (hv_norm : ‖v‖ = 1) (hv_orth : ⟪v, ∇ ρ z₀⟫_ℝ = 0)
    {s : ℝ} (hs_pos : 0 < s)
    (hs_lt : s < min (min δ_W (c_g / (4 * M_H)) / 2)
      (Real.sqrt (min δ_W (c_g / (4 * M_H)) * c_g / (2 * M_H)))) :
    ∃ t ∈ Ioo (0 : ℝ) ((M_H / c_g) * s ^ 2),
      z₀ + s • v + t • (-(‖∇ ρ z₀‖⁻¹ • ∇ ρ z₀)) ∈ frontier Ω := by
  set g₀ := ∇ ρ z₀
  set e₁ := -(‖g₀‖⁻¹ • g₀)
  have hg₀_pos : 0 < ‖g₀‖ := lt_of_lt_of_le hcg_pos hcg
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp only [e₁]
    rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg₀_pos.ne']
  have hv_e1 : ⟪v, e₁⟫_ℝ = 0 := by
    dsimp only [e₁]; rw [inner_neg_right, real_inner_smul_right, hv_orth, mul_zero, neg_zero]
  have hinner_g₀ : ∀ w : EuclideanSpace ℝ (Fin n), ⟪g₀, w⟫_ℝ = -(‖g₀‖ * ⟪w, e₁⟫_ℝ) := fun w ↦ by
    dsimp only [e₁]; rw [inner_neg_right, real_inner_smul_right, real_inner_comm]
    field_simp [hg₀_pos.ne']
  set δ₀ : ℝ := min δ_W (c_g / (4 * M_H))
  have hδ₀_pos : 0 < δ₀ := lt_min hδW_pos (by positivity)
  have hδ₀_δW : δ₀ ≤ δ_W := min_le_left _ _
  have hδ₀_cg : δ₀ ≤ c_g / (4 * M_H) := min_le_right _ _
  set T : ℝ := (M_H / c_g) * s ^ 2
  have hT_pos : 0 < T := by positivity
  have hs_le : s ≤ δ₀ / 2 := hs_lt.le.trans (min_le_left _ _)
  have hT_le : T ≤ δ₀ / 2 := by
    have h1 : s ≤ Real.sqrt (δ₀ * c_g / (2 * M_H)) := hs_lt.le.trans (min_le_right _ _)
    have h2 : s ^ 2 ≤ δ₀ * c_g / (2 * M_H) := by
      calc s ^ 2 ≤ (Real.sqrt (δ₀ * c_g / (2 * M_H))) ^ 2 :=
            pow_le_pow_left₀ hs_pos.le h1 2
        _ = δ₀ * c_g / (2 * M_H) := Real.sq_sqrt (by positivity)
    dsimp only [T]
    have h3 : (M_H / c_g) * (δ₀ * c_g / (2 * M_H)) = δ₀ / 2 := by
      field_simp [hcg_pos.ne', hMH_pos.ne']
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq h3
  have hball_pt : ∀ t ∈ Icc (0 : ℝ) T, z₀ + s • v + t • e₁ ∈ closedBall z₀ δ₀ := fun t ht ↦ by
    rw [mem_closedBall, dist_eq_norm, add_assoc, add_sub_cancel_left]
    calc ‖s • v + t • e₁‖ ≤ ‖s • v‖ + ‖t • e₁‖ := norm_add_le _ _
      _ = s + t := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs_pos.le, Real.norm_of_nonneg ht.1,
            hv_norm, he₁_norm, mul_one, mul_one]
      _ ≤ δ₀ := by linarith [ht.2]
  have hρ0_pos : 0 < ρ (z₀ + s • v) := by
    have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, z₀ + τ • (s • v) ∈ closedBall z₀ δ_W := fun τ hτ ↦ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1,
        norm_smul, Real.norm_of_nonneg hs_pos.le, hv_norm, mul_one]
      linarith [hτ.2, hs_le, hδ₀_δW, mul_le_of_le_one_left hs_pos.le hτ.2]
    obtain ⟨⟨ξ, hξ, hEq⟩, -⟩ := taylor_segment_of_contDiffOn_three hWo hρ3 (x := z₀)
      (y := z₀ + s • v) (fun τ hτ ↦ by rw [add_sub_cancel_left]; exact hball (hseg τ hτ))
    rw [add_sub_cancel_left, hρz₀, sub_zero, real_inner_smul_right, real_inner_comm, hv_orth,
      mul_zero, sub_zero] at hEq
    have hlo := hhessρ _ (hball (hseg ξ (Ioo_subset_Icc_self hξ))) (s • v)
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le, hv_norm, mul_one] at hlo
    have hsp : 0 < c * s ^ 2 := by positivity
    linarith
  have hρT_neg : ρ (z₀ + s • v + T • e₁) < 0 := by
    set w := s • v + T • e₁
    have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, z₀ + τ • w ∈ closedBall z₀ δ_W := fun τ hτ ↦ by
      have hw_le : ‖w‖ ≤ δ₀ := by
        have := mem_closedBall.1 (hball_pt T ⟨hT_pos.le, le_rfl⟩)
        simpa only [dist_eq_norm, add_assoc, add_sub_cancel_left] using this
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
      exact ((mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans hw_le).trans hδ₀_δW
    obtain ⟨⟨ξ, hξ, hEq⟩, -⟩ := taylor_segment_of_contDiffOn_three hWo hρ3 (x := z₀)
      (y := z₀ + w) (fun τ hτ ↦ by rw [add_sub_cancel_left]; exact hball (hseg τ hτ))
    rw [add_sub_cancel_left, hρz₀, sub_zero, hinner_g₀ w, sub_neg_eq_add] at hEq
    have hw_e1 : ⟪w, e₁⟫_ℝ = T := by
      dsimp only [w]
      rw [inner_add_left, real_inner_smul_left, hv_e1, mul_zero, zero_add,
        real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm]; ring
    have hw_sq : ‖w‖ ^ 2 = s ^ 2 + T ^ 2 := by
      dsimp only [w]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs_pos.le,
        Real.norm_of_nonneg hT_pos.le, hv_norm, he₁_norm, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, hv_e1, mul_zero, mul_zero, mul_zero, add_zero]
    have hHb' := hHb _ (hseg ξ (Ioo_subset_Icc_self hξ))
    have hquad : ⟪fderiv ℝ (∇ ρ) (z₀ + ξ • w) w, w⟫_ℝ ≤ M_H * ‖w‖ ^ 2 := by
      calc ⟪fderiv ℝ (∇ ρ) (z₀ + ξ • w) w, w⟫_ℝ
          ≤ |⟪fderiv ℝ (∇ ρ) (z₀ + ξ • w) w, w⟫_ℝ| := le_abs_self _
        _ ≤ ‖fderiv ℝ (∇ ρ) (z₀ + ξ • w) w‖ * ‖w‖ := abs_real_inner_le_norm _ _
        _ ≤ (M_H * ‖w‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hHb' (norm_nonneg _))) (norm_nonneg _)
        _ = M_H * ‖w‖ ^ 2 := by ring
    have hT_small : M_H * T ≤ c_g / 2 := by
      have h2 : M_H * δ₀ ≤ c_g / 4 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M_H)).1 hδ₀_cg; linarith
      nlinarith [hT_le, hMH_pos]
    have hterm1 : (M_H / 2) * s ^ 2 = (c_g / 2) * T := by
      dsimp only [T]; field_simp [hcg_pos.ne']
    have hterm2 : (M_H / 2) * T ^ 2 ≤ (c_g / 4) * T := by nlinarith [hT_pos, hT_small]
    have hge : c_g * T ≤ ‖g₀‖ * T := mul_le_mul_of_nonneg_right hcg hT_pos.le
    rw [hw_e1] at hEq
    have hlt : ρ (z₀ + w) < 0 := by
      nlinarith [hw_sq, hEq, hquad, hterm1, hterm2, hge, hcg_pos, hT_pos]
    simpa only [w, add_assoc] using hlt
  set φ_t : ℝ → ℝ := fun t ↦ ρ (z₀ + s • v + t • e₁)
  have hφ_cont : ContinuousOn φ_t (Icc 0 T) := fun t ht ↦ by
    have hlin : Continuous (fun τ : ℝ ↦ z₀ + s • v + τ • e₁) := by fun_prop
    have hρc : ContinuousAt ρ (z₀ + s • v + t • e₁) :=
      hρ3.continuousOn.continuousAt
        (hWo.mem_nhds (hball (closedBall_subset_closedBall hδ₀_δW (hball_pt t ht))))
    exact (ContinuousAt.comp (g := ρ) (f := fun τ : ℝ ↦ z₀ + s • v + τ • e₁)
      hρc hlin.continuousAt).continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Icc (φ_t T) (φ_t 0) :=
    ⟨hρT_neg.le, by simpa only [φ_t, zero_smul, add_zero] using hρ0_pos.le⟩
  obtain ⟨t, ht_Icc, ht_zero⟩ := intermediate_value_Icc' hT_pos.le hφ_cont h0_mem
  have ht_ne0 : t ≠ 0 := by
    intro h0; rw [h0] at ht_zero
    simp only [φ_t, zero_smul, add_zero] at ht_zero; linarith
  have ht_neT : t ≠ T := by
    intro hT; rw [hT] at ht_zero; linarith
  have ht_Ioo : t ∈ Ioo 0 T := ⟨lt_of_le_of_ne ht_Icc.1 ht_ne0.symm, lt_of_le_of_ne ht_Icc.2 ht_neT⟩
  set p := z₀ + s • v + t • e₁
  have hp_ball : p ∈ closedBall z₀ δ₀ := hball_pt t ht_Icc
  have hp_W : p ∈ W := hball (closedBall_subset_closedBall hδ₀_δW hp_ball)
  have hp_notΩ : p ∉ Ω := by
    rw [hsign p hp_W]; exact not_lt.2 ht_zero.ge
  have hp_cl : p ∈ closure Ω := by
    have hgrad_diff : ‖∇ ρ p - ∇ ρ z₀‖ ≤ M_H * ‖p - z₀‖ := by
      have hconv : Convex ℝ (closedBall z₀ δ_W) := convex_closedBall z₀ δ_W
      have hd_all : ∀ y ∈ closedBall z₀ δ_W, DifferentiableAt ℝ (∇ ρ) y := fun y hy ↦
        (((hρ3.contDiffAt (hWo.mem_nhds (hball hy))).of_le (m := 2)
          (by norm_num)).eventually_differentiableAt_gradient le_rfl).self_of_nhds
      exact Convex.norm_image_sub_le_of_norm_fderiv_le hd_all hHb hconv
        (mem_closedBall_self hδW_pos.le) (closedBall_subset_closedBall hδ₀_δW hp_ball)
    have hdir_p : ⟪∇ ρ p, e₁⟫_ℝ < 0 := by
      have h1 : ⟪∇ ρ z₀, e₁⟫_ℝ = -‖g₀‖ := by
        rw [hinner_g₀ e₁, real_inner_self_eq_norm_sq, he₁_norm]; ring
      have h2 : |⟪∇ ρ p - ∇ ρ z₀, e₁⟫_ℝ| ≤ c_g / 4 := by
        calc |⟪∇ ρ p - ∇ ρ z₀, e₁⟫_ℝ|
            ≤ ‖∇ ρ p - ∇ ρ z₀‖ * ‖e₁‖ := abs_real_inner_le_norm _ _
          _ ≤ (M_H * ‖p - z₀‖) * 1 := by
              rw [he₁_norm]; exact mul_le_mul_of_nonneg_right hgrad_diff zero_le_one
          _ ≤ M_H * δ₀ := by
              rw [mul_one]
              have hp_d : ‖p - z₀‖ ≤ δ₀ := by
                simpa [dist_eq_norm] using mem_closedBall.1 hp_ball
              exact mul_le_mul_of_nonneg_left hp_d hMH_pos.le
          _ ≤ c_g / 4 := by
              have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M_H)).1 hδ₀_cg; linarith
      have hdecomp : ⟪∇ ρ p, e₁⟫_ℝ = ⟪∇ ρ z₀, e₁⟫_ℝ + ⟪∇ ρ p - ∇ ρ z₀, e₁⟫_ℝ := by
        rw [inner_sub_left]; ring
      linarith [(abs_le.1 h2).2]
    have hd_p : HasDerivAt (fun τ : ℝ ↦ ρ (p + τ • e₁)) ⟪∇ ρ p, e₁⟫_ℝ 0 := by
      have hρd := (hρ3.contDiffAt (hWo.mem_nhds hp_W)).differentiableAt (by norm_num)
      have hl : HasDerivAt (fun τ : ℝ ↦ p + τ • e₁) e₁ 0 := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_add p
      have hρf : HasFDerivAt ρ ((InnerProductSpace.toDual ℝ _) (∇ ρ p)) (p + (0 : ℝ) • e₁) := by
        simpa only [zero_smul, add_zero] using hρd.hasGradientAt.hasFDerivAt
      have hcomp := hρf.comp_hasDerivAt 0 hl
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
    have hslope : Tendsto (fun τ : ℝ ↦ (ρ (p + τ • e₁) - ρ p) / τ) (𝓝[>] 0)
        (𝓝 ⟪∇ ρ p, e₁⟫_ℝ) := by
      simpa only [smul_eq_mul, zero_add, zero_smul, add_zero, div_eq_inv_mul] using
        hd_p.tendsto_slope_zero_right
    have hev_neg : ∀ᶠ τ : ℝ in 𝓝[>] 0, ρ (p + τ • e₁) < 0 := by
      filter_upwards [hslope.eventually (gt_mem_nhds hdir_p), self_mem_nhdsWithin] with τ hτ hτpos
      rw [show ρ p = 0 from ht_zero, sub_zero, div_lt_iff₀ hτpos] at hτ
      linarith
    have hev_W : ∀ᶠ τ : ℝ in 𝓝[>] 0, p + τ • e₁ ∈ W := by
      have hcont : ContinuousAt (fun τ : ℝ ↦ p + τ • e₁) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      exact (hcont.eventually (by simpa using hWo.mem_nhds hp_W)).filter_mono nhdsWithin_le_nhds
    have hev_Ω : ∀ᶠ τ : ℝ in 𝓝[>] 0, p + τ • e₁ ∈ Ω := by
      filter_upwards [hev_W, hev_neg] with τ hWτ hnegτ
      exact (hsign _ hWτ).2 hnegτ
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨τ, hτΩ, hτIoo⟩ := (hev_Ω.and (Ioo_mem_nhdsGT hε)).exists
    refine ⟨p + τ • e₁, hτΩ, ?_⟩
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hτIoo.1.le,
      he₁_norm, mul_one]
    exact hτIoo.2
  exact ⟨t, ht_Ioo, hp_cl, by rwa [hΩo.interior_eq]⟩

/-- Convexity ray bound from an upper point `p_* ∈ closure Ω` at height `H = ⟪p_* - z₀, e₁⟫`
through a cone point `x ∈ Ω` at height `h = ⟪x - z₀, e₁⟫ ≤ min (H / 2) (c_g / M_H)`. -/
theorem convex_ray_bound_from_upper_point {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {z₀ e₁ p_star x : EuclideanSpace ℝ (Fin n)} {c M_g c_g M_H C_b M_c : ℝ}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hv_conv : ConvexOn ℝ (closure Ω) v)
    (hv_nonneg : ∀ y ∈ closure Ω, 0 ≤ v y)
    (hv_fr_quad : ∀ z ∈ frontier Ω, v z ≤ C_b * ‖z - z₀‖ ^ 2)
    (he₁ : ‖e₁‖ = 1) (hc : 0 < c) (hMg : 0 < M_g) (hcg : 0 < c_g) (hMH : 0 < M_H) (hCb : 0 ≤ C_b)
    (_hMc : 0 ≤ M_c)
    (hquad_lo : ∀ y ∈ closure Ω, (c / (2 * M_g)) * ‖y - z₀‖ ^ 2 ≤ ⟪y - z₀, e₁⟫_ℝ)
    (hfr_hi : ∀ z ∈ frontier Ω, ⟪z - z₀, e₁⟫_ℝ ≤ (M_H / (2 * c_g)) * ‖z - z₀‖ ^ 2)
    (hp_cl : p_star ∈ closure Ω) (hxΩ : x ∈ Ω)
    (hh_pos : 0 < ⟪x - z₀, e₁⟫_ℝ)
    (hh_le_H : ⟪x - z₀, e₁⟫_ℝ ≤ ⟪p_star - z₀, e₁⟫_ℝ / 2)
    (hh_le_cg : ⟪x - z₀, e₁⟫_ℝ ≤ c_g / M_H)
    (hx'_le : ‖(x - z₀) - ⟪x - z₀, e₁⟫_ℝ • e₁‖ ≤ M_c * ⟪x - z₀, e₁⟫_ℝ) :
    let h := ⟪x - z₀, e₁⟫_ℝ
    let H := ⟪p_star - z₀, e₁⟫_ℝ
    v x ≤ (h / H) * v p_star +
      (16 * C_b * (2 * M_g / c)) * (h ^ 2 / H) + (16 * C_b * M_c ^ 2) * h ^ 2 := by
  intro h H
  have hH_pos : 0 < H := by linarith
  set u_dir := x - p_star
  have hu_ne : u_dir ≠ 0 := by
    intro h0
    have hEq : x = p_star := sub_eq_zero.1 h0
    have : h = H := by dsimp only [h, H]; rw [hEq]
    linarith
  obtain ⟨s, hs_pos, hfr_opp, _⟩ := exists_ray_hit_frontier hΩo hΩb hxΩ hu_ne
  set z_opp := x + s • u_dir
  set t_star : ℝ := 1 + s
  have ht_gt1 : 1 < t_star := by dsimp only [t_star]; linarith
  have ht_pos : 0 < t_star := by linarith
  have hz_eq : z_opp = p_star + t_star • (x - p_star) := by
    dsimp only [z_opp, t_star, u_dir]; module
  have hz_x1 : ⟪z_opp - z₀, e₁⟫_ℝ = H - t_star * (H - h) := by
    have hsub : z_opp - z₀ = (p_star - z₀) + t_star • ((x - z₀) - (p_star - z₀)) := by
      rw [hz_eq]; module
    rw [hsub]
    simp only [h, H, inner_add_left, inner_sub_left, real_inner_smul_left]
    ring
  have hz_x1_nn : 0 ≤ ⟪z_opp - z₀, e₁⟫_ℝ :=
    le_trans (by positivity) (hquad_lo z_opp (frontier_subset_closure hfr_opp))
  have ht_le : t_star ≤ H / (H - h) := by
    rw [le_div_iff₀ (by linarith : 0 < H - h)]; linarith
  have ht_le2 : t_star ≤ 2 := by
    refine ht_le.trans ?_
    rw [div_le_iff₀ (by linarith : 0 < H - h)]; linarith
  have hs_le : s ≤ 2 * h / H := by
    have h1 : s ≤ h / (H - h) := by
      rw [le_div_iff₀ (by linarith : 0 < H - h)]
      have : (1 + s) * (H - h) ≤ H := by
        simpa only [t_star] using (le_div_iff₀ (by linarith : 0 < H - h)).1 ht_le
      linarith
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by linarith : 0 < H - h) hH_pos]
    nlinarith
  have hz_x1_lt : ⟪z_opp - z₀, e₁⟫_ℝ < h := by
    rw [hz_x1]; nlinarith [ht_gt1, show (0 : ℝ) < H - h by linarith]
  set p' := (p_star - z₀) - H • e₁
  set x' := (x - z₀) - h • e₁
  set z' := (z_opp - z₀) - ⟪z_opp - z₀, e₁⟫_ℝ • e₁
  have hz'_eq : z' = (-s) • p' + t_star • x' := by
    dsimp only [z', p', x']
    have hsub : z_opp - z₀ = (1 - t_star) • (p_star - z₀) + t_star • (x - z₀) := by
      rw [hz_eq]; module
    have h1mt : 1 - t_star = -s := by dsimp only [t_star]; ring
    rw [hz_x1, hsub, h1mt]
    have hcoeff : H - t_star * (H - h) = (-s) * H + t_star * h := by dsimp only [t_star]; ring
    rw [hcoeff]; module
  have hp'_norm : ‖p'‖ ≤ Real.sqrt (2 * M_g / c) * Real.sqrt H := by
    have hpyth : ‖p_star - z₀‖ ^ 2 = H ^ 2 + ‖p'‖ ^ 2 := by
      have hid : p_star - z₀ = H • e₁ + p' := by dsimp only [p']; abel
      have hpo : ⟪p', e₁⟫_ℝ = 0 := by
        dsimp only [p', H]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁]; ring
      conv_lhs => rw [hid]
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hH_pos.le, he₁, mul_one,
        real_inner_smul_left, real_inner_comm p' e₁, hpo, mul_zero, mul_zero, add_zero]
    have hp_sq : ‖p'‖ ^ 2 ≤ (2 * M_g / c) * H := by
      have hlo := hquad_lo p_star hp_cl
      have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 2 * M_g / c)
      have hcancel : (2 * M_g / c) * (c / (2 * M_g)) = 1 := by field_simp [hc.ne', hMg.ne']
      rw [← mul_assoc, hcancel, one_mul] at hmul
      nlinarith [sq_nonneg H]
    calc ‖p'‖ = Real.sqrt (‖p'‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((2 * M_g / c) * H) := Real.sqrt_le_sqrt hp_sq
      _ = Real.sqrt (2 * M_g / c) * Real.sqrt H := Real.sqrt_mul (by positivity) H
  have hz'_norm : ‖z'‖ ≤ (2 * Real.sqrt (2 * M_g / c)) * (h / Real.sqrt H) + (2 * M_c) * h := by
    rw [hz'_eq]
    calc ‖(-s) • p' + t_star • x'‖
        ≤ ‖(-s) • p'‖ + ‖t_star • x'‖ := norm_add_le _ _
      _ = s * ‖p'‖ + t_star * ‖x'‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs_pos,
            Real.norm_of_nonneg ht_pos.le]
      _ ≤ (2 * h / H) * (Real.sqrt (2 * M_g / c) * Real.sqrt H) + 2 * (M_c * h) :=
          add_le_add (mul_le_mul hs_le hp'_norm (norm_nonneg _) (by positivity))
            (mul_le_mul ht_le2 hx'_le (norm_nonneg _) (by norm_num))
      _ = (2 * Real.sqrt (2 * M_g / c)) * (h / Real.sqrt H) + (2 * M_c) * h := by
          have hsq : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hH_pos.le
          have hne : Real.sqrt H ≠ 0 := (Real.sqrt_pos.2 hH_pos).ne'
          have h1 : (2 * h / H) * (Real.sqrt (2 * M_g / c) * Real.sqrt H) =
              (2 * Real.sqrt (2 * M_g / c)) * (h / Real.sqrt H) := by
            calc (2 * h / H) * (Real.sqrt (2 * M_g / c) * Real.sqrt H)
                = (2 * h / (Real.sqrt H * Real.sqrt H)) *
                    (Real.sqrt (2 * M_g / c) * Real.sqrt H) := by rw [hsq]
              _ = (2 * Real.sqrt (2 * M_g / c)) * (h / Real.sqrt H) := by field_simp [hne]
          linarith
  have hz_norm_sq : ‖z_opp - z₀‖ ^ 2 ≤ 2 * ‖z'‖ ^ 2 := by
    have hpyth : ‖z_opp - z₀‖ ^ 2 = ⟪z_opp - z₀, e₁⟫_ℝ ^ 2 + ‖z'‖ ^ 2 := by
      have hid : z_opp - z₀ = ⟪z_opp - z₀, e₁⟫_ℝ • e₁ + z' := by dsimp only [z']; abel
      have hzo : ⟪z', e₁⟫_ℝ = 0 := by
        dsimp only [z']
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁]; ring
      conv_lhs => rw [hid]
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hz_x1_nn, he₁, mul_one,
        real_inner_smul_left, real_inner_comm z' e₁, hzo, mul_zero, mul_zero, add_zero]
    have hhi := hfr_hi z_opp hfr_opp
    have hsq_le : ⟪z_opp - z₀, e₁⟫_ℝ ^ 2 ≤ (1 / 2) * ‖z_opp - z₀‖ ^ 2 := by
      have h1 : ⟪z_opp - z₀, e₁⟫_ℝ * (M_H / (2 * c_g)) ≤ 1 / 2 := by
        have hlt : ⟪z_opp - z₀, e₁⟫_ℝ ≤ c_g / M_H := hz_x1_lt.le.trans hh_le_cg
        calc ⟪z_opp - z₀, e₁⟫_ℝ * (M_H / (2 * c_g))
            ≤ (c_g / M_H) * (M_H / (2 * c_g)) :=
              mul_le_mul_of_nonneg_right hlt (by positivity)
          _ = 1 / 2 := by field_simp [hcg.ne', hMH.ne']
      calc ⟪z_opp - z₀, e₁⟫_ℝ ^ 2 = ⟪z_opp - z₀, e₁⟫_ℝ * ⟪z_opp - z₀, e₁⟫_ℝ := sq _
        _ ≤ ⟪z_opp - z₀, e₁⟫_ℝ * ((M_H / (2 * c_g)) * ‖z_opp - z₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hhi hz_x1_nn
        _ = (⟪z_opp - z₀, e₁⟫_ℝ * (M_H / (2 * c_g))) * ‖z_opp - z₀‖ ^ 2 := by ring
        _ ≤ (1 / 2) * ‖z_opp - z₀‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    linarith
  have hv_zopp : v z_opp ≤ (16 * C_b * (2 * M_g / c)) * (h ^ 2 / H) +
      (16 * C_b * M_c ^ 2) * h ^ 2 := by
    have hsq_ab : ‖z'‖ ^ 2 ≤ 8 * (2 * M_g / c) * (h ^ 2 / H) + 8 * M_c ^ 2 * h ^ 2 := by
      have h1 : ‖z'‖ ^ 2 ≤
          ((2 * Real.sqrt (2 * M_g / c)) * (h / Real.sqrt H) + (2 * M_c) * h) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hz'_norm 2
      have h2 : ((2 * Real.sqrt (2 * M_g / c)) * (h / Real.sqrt H) + (2 * M_c) * h) ^ 2 ≤
          2 * ((2 * Real.sqrt (2 * M_g / c)) * (h / Real.sqrt H)) ^ 2 +
            2 * ((2 * M_c) * h) ^ 2 := by
        nlinarith [sq_nonneg ((2 * Real.sqrt (2 * M_g / c)) * (h / Real.sqrt H) - (2 * M_c) * h)]
      have h3 : ((2 * Real.sqrt (2 * M_g / c)) * (h / Real.sqrt H)) ^ 2 =
          4 * (2 * M_g / c) * (h ^ 2 / H) := by
        rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hH_pos.le]
        ring
      linarith [h1, h2, h3]
    calc v z_opp ≤ C_b * ‖z_opp - z₀‖ ^ 2 := hv_fr_quad z_opp hfr_opp
      _ ≤ C_b * (2 * ‖z'‖ ^ 2) := mul_le_mul_of_nonneg_left hz_norm_sq hCb
      _ ≤ C_b * (2 * (8 * (2 * M_g / c) * (h ^ 2 / H) + 8 * M_c ^ 2 * h ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_ab zero_le_two) hCb
      _ = (16 * C_b * (2 * M_g / c)) * (h ^ 2 / H) + (16 * C_b * M_c ^ 2) * h ^ 2 := by ring
  have hx_comb : x = (1 - t_star⁻¹) • p_star + t_star⁻¹ • z_opp := by
    rw [hz_eq, smul_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    module
  have h1m_le : 1 - t_star⁻¹ ≤ h / H := by
    have hHh : 0 < H - h := by linarith
    have hinv : (H - h) / H ≤ t_star⁻¹ := by
      rw [div_le_iff₀ hH_pos]
      have hmul := mul_le_mul_of_nonneg_left ht_le (by positivity : (0 : ℝ) ≤ (H - h) * t_star⁻¹)
      have hL : (H - h) * t_star⁻¹ * t_star = H - h := by
        rw [mul_assoc, inv_mul_cancel₀ ht_pos.ne', mul_one]
      have hR : (H - h) * t_star⁻¹ * (H / (H - h)) = t_star⁻¹ * H := by
        field_simp [hHh.ne']
      linarith
    have hsub : (H - h) / H = 1 - h / H := by field_simp [hH_pos.ne']
    linarith
  have hcv := hv_conv.2 hp_cl (frontier_subset_closure hfr_opp)
    (sub_nonneg.2 (inv_le_one_of_one_le₀ ht_gt1.le)) (inv_nonneg.2 ht_pos.le) (by ring)
  rw [← hx_comb] at hcv
  simp only [smul_eq_mul] at hcv
  have hterm1 : (1 - t_star⁻¹) * v p_star ≤ (h / H) * v p_star :=
    mul_le_mul_of_nonneg_right h1m_le (hv_nonneg p_star hp_cl)
  have hterm2 : t_star⁻¹ * v z_opp ≤ v z_opp := by
    calc t_star⁻¹ * v z_opp ≤ 1 * v z_opp :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ ht_gt1.le)
            (hv_nonneg z_opp (frontier_subset_closure hfr_opp))
      _ = v z_opp := one_mul _
  linarith

/-- Analytic properties of the diagonal rank-one barrier `B` on an open convex set `Ω_1`:
orthogonal decomposition formula, `C²` smoothness, gradient, Hessian, convexity, and constant
Monge–Ampère determinant `M₁ * σ ^ (n - 1)`. -/
private lemma diagonal_barrier_props {n : ℕ} (hn_pos : 0 < n)
    {Ω_1 : Set (EuclideanSpace ℝ (Fin n))} (hΩ1_open : IsOpen Ω_1) (hΩ1_conv : Convex ℝ Ω_1)
    {z₀ e₁ : EuclideanSpace ℝ (Fin n)} (he₁ : ‖e₁‖ = 1)
    {α σ M₁ H_1 : ℝ} (hσ_pos : 0 < σ) (hM1_pos : 0 < M₁) :
    let B : EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
      (α - M₁ * H_1 / 2) * ⟪q - z₀, e₁⟫_ℝ + (σ / 2) * ‖q - z₀‖ ^ 2 +
        ((M₁ - σ) / 2) * ⟪q - z₀, e₁⟫_ℝ ^ 2
    (∀ q, B q = α * ⟪q - z₀, e₁⟫_ℝ + (σ / 2) * ‖(q - z₀) - ⟪q - z₀, e₁⟫_ℝ • e₁‖ ^ 2 +
      (M₁ / 2) * (⟪q - z₀, e₁⟫_ℝ - H_1) * ⟪q - z₀, e₁⟫_ℝ) ∧
    ContDiff ℝ 2 B ∧
    ConvexOn ℝ Ω_1 B ∧
    ∀ q, (fderiv ℝ (∇ B) q).det = M₁ * σ ^ (n - 1) := by
  intro B
  let E := EuclideanSpace ℝ (Fin n)
  have hB_alt : ∀ q : E,
      B q = α * ⟪q - z₀, e₁⟫_ℝ + (σ / 2) * ‖(q - z₀) - ⟪q - z₀, e₁⟫_ℝ • e₁‖ ^ 2 +
        (M₁ / 2) * (⟪q - z₀, e₁⟫_ℝ - H_1) * ⟪q - z₀, e₁⟫_ℝ := fun q ↦ by
    set q' := (q - z₀) - ⟪q - z₀, e₁⟫_ℝ • e₁
    have hpyth : ‖q'‖ ^ 2 = ‖q - z₀‖ ^ 2 - ⟪q - z₀, e₁⟫_ℝ ^ 2 := by
      have hid : q - z₀ = ⟪q - z₀, e₁⟫_ℝ • e₁ + q' := by dsimp only [q']; abel
      have ho : ⟪q', e₁⟫_ℝ = 0 := by
        dsimp only [q']
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁]; ring
      have h1 : ‖q - z₀‖ ^ 2 = ⟪q - z₀, e₁⟫_ℝ ^ 2 + ‖q'‖ ^ 2 := by
        conv_lhs => rw [hid]
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, he₁, mul_one, sq_abs,
          real_inner_smul_left, real_inner_comm q' e₁, ho, mul_zero, mul_zero, add_zero]
      linarith
    dsimp only [B]; rw [hpyth]; ring
  have hB_cd : ContDiff ℝ 2 B := by
    have hfn : B = fun q ↦
        (α - M₁ * H_1 / 2) * ⟪q - z₀, e₁⟫_ℝ + (σ / 2) * ⟪q - z₀, q - z₀⟫_ℝ +
          ((M₁ - σ) / 2) * ⟪q - z₀, e₁⟫_ℝ ^ 2 := by
      ext q; simp only [B, real_inner_self_eq_norm_sq]
    rw [hfn]
    have hx1c : ContDiff ℝ 2 (fun q : E ↦ ⟪q - z₀, e₁⟫_ℝ) :=
      (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
    have hsqc : ContDiff ℝ 2 (fun q : E ↦ ⟪q - z₀, q - z₀⟫_ℝ) :=
      (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
    exact ((contDiff_const.mul hx1c).add (contDiff_const.mul hsqc)).add
      (contDiff_const.mul (hx1c.pow 2))
  have hx1_fderiv : ∀ q : E,
      HasFDerivAt (fun p : E ↦ ⟪p - z₀, e₁⟫_ℝ) ((InnerProductSpace.toDual ℝ E) e₁) q := fun q ↦ by
    have hsub : HasFDerivAt (fun p : E ↦ p - z₀) (ContinuousLinearMap.id ℝ E) q :=
      (hasFDerivAt_id q).sub_const z₀
    have hfn : (fun p : E ↦ ⟪p - z₀, e₁⟫_ℝ) =
        ((InnerProductSpace.toDual ℝ E) e₁) ∘ (fun p : E ↦ p - z₀) := by
      ext p; simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [hfn]
    exact (((InnerProductSpace.toDual ℝ E) e₁).hasFDerivAt.comp q hsub).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  have hB_grad : ∀ q : E,
      ∇ B q = (α - M₁ * H_1 / 2) • e₁ + σ • (q - z₀) +
        ((M₁ - σ) * ⟪q - z₀, e₁⟫_ℝ) • e₁ := fun q ↦ by
    have hsub : HasFDerivAt (fun p : E ↦ p - z₀) (ContinuousLinearMap.id ℝ E) q :=
      (hasFDerivAt_id q).sub_const z₀
    have hx1 := hx1_fderiv q
    have hsq : HasFDerivAt (fun p : E ↦ ‖p - z₀‖ ^ 2)
        ((2 : ℝ) • (InnerProductSpace.toDual ℝ E) (q - z₀)) q := by
      have hfn : (fun p : E ↦ ‖p - z₀‖ ^ 2) = fun p ↦ ⟪p - z₀, p - z₀⟫_ℝ := by
        ext p; exact (real_inner_self_eq_norm_sq _).symm
      rw [hfn]
      refine (hsub.inner ℝ hsub).congr_fderiv ?_
      ext w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, ContinuousLinearMap.id_apply, smul_apply,
        InnerProductSpace.toDual_apply_apply, real_inner_comm (q - z₀) w, smul_eq_mul]
      ring
    have hx1sq : HasFDerivAt (fun p : E ↦ ⟪p - z₀, e₁⟫_ℝ ^ 2)
        ((2 * ⟪q - z₀, e₁⟫_ℝ) • (InnerProductSpace.toDual ℝ E) e₁) q := by
      refine ((hasDerivAt_pow 2 ⟪q - z₀, e₁⟫_ℝ).comp_hasFDerivAt q hx1).congr_fderiv ?_
      ext w
      simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      ring
    have hall := ((hx1.const_mul (α - M₁ * H_1 / 2)).add (hsq.const_mul (σ / 2))).add
      (hx1sq.const_mul ((M₁ - σ) / 2))
    have hfd : HasFDerivAt B ((InnerProductSpace.toDual ℝ E)
        ((α - M₁ * H_1 / 2) • e₁ + σ • (q - z₀) +
          ((M₁ - σ) * ⟪q - z₀, e₁⟫_ℝ) • e₁)) q := by
      refine hall.congr_fderiv ?_
      ext w
      simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, inner_add_left,
        real_inner_smul_left, smul_eq_mul]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.2 hfd).gradient
  have hB_hess : ∀ q : E, fderiv ℝ (∇ B) q =
      σ • ContinuousLinearMap.id ℝ E +
        (M₁ - σ) • ContinuousLinearMap.smulRight ((InnerProductSpace.toDual ℝ E) e₁) e₁ :=
    fun q ↦ by
      have hfn : ∇ B = fun p : E ↦ (α - M₁ * H_1 / 2) • e₁ + σ • (p - z₀) +
          ((M₁ - σ) * ⟪p - z₀, e₁⟫_ℝ) • e₁ := funext hB_grad
      rw [hfn]
      have hsub : HasFDerivAt (fun p : E ↦ p - z₀) (ContinuousLinearMap.id ℝ E) q :=
        (hasFDerivAt_id q).sub_const z₀
      have h1 : HasFDerivAt (fun p : E ↦ σ • (p - z₀)) (σ • ContinuousLinearMap.id ℝ E) q :=
        hsub.const_smul σ
      have h2 : HasFDerivAt (fun p : E ↦ ((M₁ - σ) * ⟪p - z₀, e₁⟫_ℝ) • e₁)
          ((M₁ - σ) • ContinuousLinearMap.smulRight
            ((InnerProductSpace.toDual ℝ E) e₁) e₁) q := by
        refine (((hx1_fderiv q).const_mul (M₁ - σ)).smul_const e₁).congr_fderiv ?_
        ext w
        simp only [smul_apply, ContinuousLinearMap.smulRight_apply,
          InnerProductSpace.toDual_apply_apply, smul_eq_mul, smul_smul]
      exact ((h1.const_add ((α - M₁ * H_1 / 2) • e₁)).add h2).fderiv
  have hB_conv : ConvexOn ℝ Ω_1 B :=
    convexOn_of_hessian_nonneg hΩ1_open hΩ1_conv hB_cd.contDiffOn fun q _ w ↦ by
      let w' : E := w
      change 0 ≤ ⟪fderiv ℝ (∇ B) q w', w'⟫_ℝ
      rw [hB_hess q]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_left,
        real_inner_smul_left, real_inner_comm w' e₁]
      have hid : (ContinuousLinearMap.id ℝ E) w' = w' := rfl
      have hdual : ((InnerProductSpace.toDual ℝ E) e₁) w' = ⟪w', e₁⟫_ℝ := by
        change ⟪e₁, w'⟫_ℝ = ⟪w', e₁⟫_ℝ; exact real_inner_comm w' e₁
      rw [hid, hdual, real_inner_self_eq_norm_sq]
      have hcs : ⟪w', e₁⟫_ℝ ^ 2 ≤ ‖w'‖ ^ 2 := by
        have h1 : |⟪w', e₁⟫_ℝ| ≤ ‖w'‖ := by
          calc |⟪w', e₁⟫_ℝ| ≤ ‖w'‖ * ‖e₁‖ := abs_real_inner_le_norm _ _
            _ = ‖w'‖ := by rw [he₁, mul_one]
        nlinarith [sq_abs ⟪w', e₁⟫_ℝ, abs_nonneg ⟪w', e₁⟫_ℝ, norm_nonneg w']
      have hrew : σ * ‖w'‖ ^ 2 + (M₁ - σ) * (⟪w', e₁⟫_ℝ * ⟪w', e₁⟫_ℝ) =
          σ * (‖w'‖ ^ 2 - ⟪w', e₁⟫_ℝ ^ 2) + M₁ * ⟪w', e₁⟫_ℝ ^ 2 := by ring
      rw [hrew]
      nlinarith [hcs, hσ_pos, hM1_pos, sq_nonneg ⟪w', e₁⟫_ℝ]
  have hB_det : ∀ q : E, (fderiv ℝ (∇ B) q).det = M₁ * σ ^ (n - 1) := fun q ↦ by
    rw [hB_hess q]
    exact det_diag_rankOne hn_pos he₁ M₁ σ
  exact ⟨hB_alt, hB_cd, hB_conv, hB_det⟩

/-- Case B diagonal barrier comparison: when the normalized convex function `v ≥ 0` satisfies
`v(z₀) = 0`, `det D²v ≤ Lam` on `Ω`, no positive slope `α > 0` supports `v` globally on
`closure Ω`, and `v(z) ≥ (δ₀ / 2) ‖z'‖² - C_Q ‖z - z₀‖³` on `frontier Ω`, there exists a point
`p_* ∈ closure Ω` on the cap `{⟪q - z₀, e₁⟫ = H₁}` with `v p_* ≤ c₂ δ₀ H₁`. -/
theorem exists_coercive_cap_point_of_det_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {v Q : EuclideanSpace ℝ (Fin n) → ℝ}
    {z₀ e₁ : EuclideanSpace ℝ (Fin n)}
    {c M_g c_g M_H Lam C_Q c_r c_H1 δ₀ : ℝ}
    (hn : 2 ≤ n) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    (hz₀_cl : z₀ ∈ closure Ω) (he₁ : ‖e₁‖ = 1)
    (hc : 0 < c) (hMg : 0 < M_g) (hcg : 0 < c_g) (hMH : 0 < M_H) (hLam : 0 < Lam)
    (hCQ : 0 < C_Q) (hcr : 0 < c_r) (hcr_cg : c_r ≤ c_g / M_H) (hcr_CQ : c_r ≤ 1 / (8 * C_Q))
    (hcH1_pos : 0 < c_H1) (hcH1_1 : c_H1 ≤ (c / (2 * M_g)) * c_r ^ 2)
    (hcH1_2 : c_H1 ≤ (c_g / (8 * M_H)) * (1 / 8 : ℝ) ^ (n - 1) / Lam)
    (hδ₀_pos : 0 < δ₀) (hδ₀_le1 : δ₀ ≤ 1)
    (hquad_lo : ∀ y ∈ closure Ω, (c / (2 * M_g)) * ‖y - z₀‖ ^ 2 ≤ ⟪y - z₀, e₁⟫_ℝ)
    (hfr_hi : ∀ z ∈ frontier Ω, ⟪z - z₀, e₁⟫_ℝ ≤ (M_H / (2 * c_g)) * ‖z - z₀‖ ^ 2)
    (hv_cont : ContinuousOn v (closure Ω)) (hv_cd : ContDiffOn ℝ 2 v Ω)
    (hv_conv_Ω : ConvexOn ℝ Ω v) (hv_z₀ : v z₀ = 0)
    (hv_det : ∀ y ∈ Ω, (fderiv ℝ (∇ v) y).det ≤ Lam)
    (hQ_tay : ∀ z ∈ frontier Ω,
      |v z - Q ((z - z₀) - ⟪z - z₀, e₁⟫_ℝ • e₁)| ≤ C_Q * ‖z - z₀‖ ^ 3)
    (hQ_coerc : ∀ w : EuclideanSpace ℝ (Fin n), ⟪w, e₁⟫_ℝ = 0 → (δ₀ / 2) * ‖w‖ ^ 2 ≤ Q w)
    (hno_pos_slope : ∀ ε : ℝ, 0 < ε → ∃ q ∈ closure Ω, v q < ε * ⟪q - z₀, e₁⟫_ℝ) :
    let H_1 := c_H1 * δ₀ ^ n
    let c_2 := c_g / (8 * M_H) + (M_g / c) * (1 / 8)
    ∃ p_star ∈ closure Ω, ⟪p_star - z₀, e₁⟫_ℝ = H_1 ∧ v p_star ≤ c_2 * δ₀ * H_1 := by
  intro H_1 c_2
  let E := EuclideanSpace ℝ (Fin n)
  have hn_pos : 0 < n := by omega
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
  have hclo_pos : 0 < c / (2 * M_g) := by positivity
  have hH1_pos : 0 < H_1 := by positivity
  by_contra hno
  push Not at hno
  set α : ℝ := (c_g / (8 * M_H)) * δ₀
  set σ : ℝ := (1 / 8) * δ₀
  set M₁ : ℝ := Lam / σ ^ (n - 1)
  have hα_pos : 0 < α := by positivity
  have hσ_pos : 0 < σ := by positivity
  have hM1_pos : 0 < M₁ := by positivity
  have hM1_H1_le : M₁ * H_1 ≤ α := by
    have hσ_pow : σ ^ (n - 1) = (1 / 8 : ℝ) ^ (n - 1) * δ₀ ^ (n - 1) := by
      dsimp only [σ]; rw [mul_pow]
    have hpow_n : δ₀ ^ n = δ₀ * δ₀ ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    dsimp only [M₁, H_1, α]
    rw [hσ_pow, hpow_n]
    calc Lam / ((1 / 8 : ℝ) ^ (n - 1) * δ₀ ^ (n - 1)) * (c_H1 * (δ₀ * δ₀ ^ (n - 1)))
        = (Lam / ((1 / 8 : ℝ) ^ (n - 1) * δ₀ ^ (n - 1)) * (δ₀ * δ₀ ^ (n - 1))) * c_H1 := by ring
      _ ≤ (Lam / ((1 / 8 : ℝ) ^ (n - 1) * δ₀ ^ (n - 1)) * (δ₀ * δ₀ ^ (n - 1))) *
            ((c_g / (8 * M_H)) * (1 / 8 : ℝ) ^ (n - 1) / Lam) :=
          mul_le_mul_of_nonneg_left hcH1_2 (by positivity)
      _ = (c_g / (8 * M_H)) * δ₀ := by
          field_simp [hLam.ne', (pow_ne_zero (n - 1) hδ₀_pos.ne')]
  set Ω_1 : Set E := Ω ∩ {q : E | ⟪q - z₀, e₁⟫_ℝ < H_1}
  have hΩ1_open : IsOpen Ω_1 :=
    hΩo.inter (isOpen_lt ((continuous_id.sub continuous_const).inner continuous_const)
      continuous_const)
  have hΩ1_sub : Ω_1 ⊆ Ω := fun _ hq ↦ hq.1
  have hΩ1_bdd : Bornology.IsBounded Ω_1 := hΩb.subset hΩ1_sub
  have hΩ1_conv : Convex ℝ Ω_1 := by
    refine hΩc.inter fun a ha b hb s₁ s₂ hs₁ hs₂ hsum ↦ ?_
    have hid : s₁ • a + s₂ • b - z₀ = s₁ • (a - z₀) + s₂ • (b - z₀) := by
      have : z₀ = (s₁ + s₂) • z₀ := by rw [hsum, one_smul]
      conv_lhs => rw [this]
      module
    change ⟪s₁ • a + s₂ • b - z₀, e₁⟫_ℝ < H_1
    rw [hid, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases eq_or_lt_of_le hs₁ with rfl | hs₁p
    · simp only [zero_mul, zero_add] at hsum ⊢; rw [hsum, one_mul]; exact hb
    · rcases eq_or_lt_of_le hs₂ with rfl | hs₂p
      · simp only [add_zero, zero_mul] at hsum ⊢; rw [hsum, one_mul]; exact ha
      · have hlt := add_lt_add (mul_lt_mul_of_pos_left ha hs₁p) (mul_lt_mul_of_pos_left hb hs₂p)
        have hH : s₁ * H_1 + s₂ * H_1 = H_1 := by rw [← add_mul, hsum, one_mul]
        linarith only [hlt, hH]
  set B : E → ℝ := fun q ↦
    (α - M₁ * H_1 / 2) * ⟪q - z₀, e₁⟫_ℝ + (σ / 2) * ‖q - z₀‖ ^ 2 +
      ((M₁ - σ) / 2) * ⟪q - z₀, e₁⟫_ℝ ^ 2
  have hB_props :=
    diagonal_barrier_props hn_pos hΩ1_open hΩ1_conv (z₀ := z₀) he₁ hσ_pos hM1_pos (α := α)
      (H_1 := H_1)
  have hB_alt : ∀ q : E, B q = α * ⟪q - z₀, e₁⟫_ℝ +
      (σ / 2) * ‖(q - z₀) - ⟪q - z₀, e₁⟫_ℝ • e₁‖ ^ 2 +
      (M₁ / 2) * (⟪q - z₀, e₁⟫_ℝ - H_1) * ⟪q - z₀, e₁⟫_ℝ := hB_props.1
  have hB_cd : ContDiff ℝ 2 B := hB_props.2.1
  have hB_conv : ConvexOn ℝ Ω_1 B := hB_props.2.2.1
  have hB_det_raw : ∀ q : E, (fderiv ℝ (∇ B) q).det = M₁ * σ ^ (n - 1) := hB_props.2.2.2
  have hB_det : ∀ q : E, (fderiv ℝ (∇ B) q).det = Lam := fun q ↦ by
    rw [hB_det_raw q]
    dsimp only [M₁]
    exact div_mul_cancel₀ Lam (pow_ne_zero (n - 1) hσ_pos.ne')
  -- Boundary comparison `B q ≤ v q` on `frontier Ω_1`.
  have hfr_le : ∀ q ∈ frontier Ω_1, B q ≤ v q := fun q hq ↦ by
    have hq_cl : q ∈ closure Ω := closure_mono hΩ1_sub hq.1
    have hq_x1_le : ⟪q - z₀, e₁⟫_ℝ ≤ H_1 := by
      have hcl : closure Ω_1 ⊆ {p | ⟪p - z₀, e₁⟫_ℝ ≤ H_1} :=
        closure_minimal (fun _ hp ↦ show ⟪_ - z₀, e₁⟫_ℝ ≤ H_1 from le_of_lt hp.2)
          (isClosed_le ((continuous_id.sub continuous_const).inner continuous_const)
            continuous_const)
      exact hcl hq.1
    have hq_x1_nn : 0 ≤ ⟪q - z₀, e₁⟫_ℝ := le_trans (by positivity) (hquad_lo q hq_cl)
    have hq_not : q ∉ Ω_1 := by rw [← hΩ1_open.interior_eq]; exact hq.2
    by_cases hqΩ : q ∈ Ω
    · have hq_eq : ⟪q - z₀, e₁⟫_ℝ = H_1 :=
        le_antisymm hq_x1_le (not_lt.1 fun hlt ↦ hq_not ⟨hqΩ, hlt⟩)
      have hv_gt := hno q hq_cl hq_eq
      rw [hB_alt q, hq_eq, sub_self, mul_zero, zero_mul, add_zero]
      have hq'_sq : ‖(q - z₀) - H_1 • e₁‖ ^ 2 ≤ (2 * M_g / c) * H_1 := by
        have hlo := hquad_lo q hq_cl
        rw [hq_eq] at hlo
        have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 2 * M_g / c)
        have hcan : (2 * M_g / c) * (c / (2 * M_g)) = 1 := by field_simp [hc.ne', hMg.ne']
        rw [← mul_assoc, hcan, one_mul] at hmul
        have hpyth : ‖(q - z₀) - H_1 • e₁‖ ^ 2 ≤ ‖q - z₀‖ ^ 2 := by
          set q' := (q - z₀) - H_1 • e₁
          have hid : q - z₀ = H_1 • e₁ + q' := by dsimp only [q']; abel
          have ho : ⟪q', e₁⟫_ℝ = 0 := by
            dsimp only [q']
            rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁, hq_eq]; ring
          have h1 : ‖q - z₀‖ ^ 2 = H_1 ^ 2 + ‖q'‖ ^ 2 := by
            conv_lhs => rw [hid]
            rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hH1_pos.le, he₁, mul_one,
              real_inner_smul_left, real_inner_comm q' e₁, ho, mul_zero, mul_zero, add_zero]
          linarith only [h1, sq_nonneg H_1]
        exact hpyth.trans hmul
      have hB_le : α * H_1 + (σ / 2) * ‖(q - z₀) - H_1 • e₁‖ ^ 2 ≤ c_2 * δ₀ * H_1 := by
        have h1 := mul_le_mul_of_nonneg_left hq'_sq (by positivity : 0 ≤ σ / 2)
        have h2 : α * H_1 + (σ / 2) * ((2 * M_g / c) * H_1) = c_2 * δ₀ * H_1 := by
          dsimp only [α, σ, c_2]; ring
        linarith only [h1, h2]
      linarith only [hB_le, hv_gt]
    · have hq_fr : q ∈ frontier Ω := ⟨hq_cl, by rwa [hΩo.interior_eq]⟩
      have hq_norm_le : ‖q - z₀‖ ≤ c_r * δ₀ := by
        have hlo := hquad_lo q hq_cl
        have h1 : (c / (2 * M_g)) * ‖q - z₀‖ ^ 2 ≤ (c / (2 * M_g)) * (c_r * δ₀) ^ 2 := by
          have hdn : δ₀ ^ n ≤ δ₀ ^ 2 := pow_le_pow_of_le_one hδ₀_pos.le hδ₀_le1 hn
          have hH1_le : H_1 ≤ (c / (2 * M_g)) * (c_r * δ₀) ^ 2 := by
            calc H_1 = c_H1 * δ₀ ^ n := rfl
              _ ≤ ((c / (2 * M_g)) * c_r ^ 2) * δ₀ ^ 2 :=
                  mul_le_mul hcH1_1 hdn (pow_nonneg hδ₀_pos.le n) (by positivity)
              _ = (c / (2 * M_g)) * (c_r * δ₀) ^ 2 := by ring
          exact hlo.trans (hq_x1_le.trans hH1_le)
        have h2 : ‖q - z₀‖ ^ 2 ≤ (c_r * δ₀) ^ 2 := le_of_mul_le_mul_left h1 hclo_pos
        nlinarith only [h2, norm_nonneg (q - z₀), show (0 : ℝ) ≤ c_r * δ₀ by positivity]
      have hq_le_cg : ‖q - z₀‖ ≤ c_g / M_H :=
        hq_norm_le.trans ((mul_le_of_le_one_right hcr.le hδ₀_le1).trans hcr_cg)
      have hq_le_CQ : ‖q - z₀‖ ≤ δ₀ / (8 * C_Q) :=
        hq_norm_le.trans (by
          calc c_r * δ₀ ≤ (1 / (8 * C_Q)) * δ₀ := mul_le_mul_of_nonneg_right hcr_CQ hδ₀_pos.le
            _ = δ₀ / (8 * C_Q) := by ring)
      set q' := (q - z₀) - ⟪q - z₀, e₁⟫_ℝ • e₁
      have hq'_orth : ⟪q', e₁⟫_ℝ = 0 := by
        dsimp only [q']
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁]; ring
      have hpyth : ‖q - z₀‖ ^ 2 = ⟪q - z₀, e₁⟫_ℝ ^ 2 + ‖q'‖ ^ 2 := by
        have hid : q - z₀ = ⟪q - z₀, e₁⟫_ℝ • e₁ + q' := by dsimp only [q']; abel
        conv_lhs => rw [hid]
        rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hq_x1_nn, he₁, mul_one,
          real_inner_smul_left, real_inner_comm q' e₁, hq'_orth, mul_zero, mul_zero, add_zero]
      have hq'_ge : (1 / 2) * ‖q - z₀‖ ^ 2 ≤ ‖q'‖ ^ 2 := by
        have hhi := hfr_hi q hq_fr
        have hx1_half : ⟪q - z₀, e₁⟫_ℝ ≤ (1 / 2) * ‖q - z₀‖ := by
          calc ⟪q - z₀, e₁⟫_ℝ ≤ (M_H / (2 * c_g)) * ‖q - z₀‖ ^ 2 := hhi
            _ = ((M_H / (2 * c_g)) * ‖q - z₀‖) * ‖q - z₀‖ := by ring
            _ ≤ ((M_H / (2 * c_g)) * (c_g / M_H)) * ‖q - z₀‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le_cg
                  (by positivity)) (norm_nonneg _)
            _ = (1 / 2) * ‖q - z₀‖ := by field_simp [hcg.ne', hMH.ne']
        have hx1_sq : ⟪q - z₀, e₁⟫_ℝ ^ 2 ≤ (1 / 4) * ‖q - z₀‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ hq_x1_nn hx1_half 2
          linarith only [h1, show ((1 / 2) * ‖q - z₀‖) ^ 2 = (1 / 4) * ‖q - z₀‖ ^ 2 by ring]
        linarith only [hpyth, hx1_sq, sq_nonneg ‖q - z₀‖]
      have hvq_ge : (δ₀ / 8) * ‖q - z₀‖ ^ 2 ≤ v q := by
        have htay := (abs_le.1 (hQ_tay q hq_fr)).1
        have hQc := hQ_coerc q' hq'_orth
        have hQ_lo : (δ₀ / 4) * ‖q - z₀‖ ^ 2 ≤ Q q' := by
          calc (δ₀ / 4) * ‖q - z₀‖ ^ 2 = (δ₀ / 2) * ((1 / 2) * ‖q - z₀‖ ^ 2) := by ring
            _ ≤ (δ₀ / 2) * ‖q'‖ ^ 2 := mul_le_mul_of_nonneg_left hq'_ge (by positivity)
            _ ≤ Q q' := hQc
        have herr : C_Q * ‖q - z₀‖ ^ 3 ≤ (δ₀ / 8) * ‖q - z₀‖ ^ 2 := by
          calc C_Q * ‖q - z₀‖ ^ 3 = (C_Q * ‖q - z₀‖) * ‖q - z₀‖ ^ 2 := by ring
            _ ≤ (C_Q * (δ₀ / (8 * C_Q))) * ‖q - z₀‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le_CQ hCQ.le)
                  (sq_nonneg _)
            _ = (δ₀ / 8) * ‖q - z₀‖ ^ 2 := by field_simp [hCQ.ne']
        linarith only [htay, hQ_lo, herr]
      have hq'_le_norm : ‖q'‖ ^ 2 ≤ ‖q - z₀‖ ^ 2 := by
        linarith only [hpyth, sq_nonneg ⟪q - z₀, e₁⟫_ℝ]
      have hx1_term : α * ⟪q - z₀, e₁⟫_ℝ ≤ (δ₀ / 16) * ‖q - z₀‖ ^ 2 := by
        have hhi := hfr_hi q hq_fr
        calc α * ⟪q - z₀, e₁⟫_ℝ
            ≤ ((c_g / (8 * M_H)) * δ₀) * ((M_H / (2 * c_g)) * ‖q - z₀‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hhi hα_pos.le
          _ = (δ₀ / 16) * ‖q - z₀‖ ^ 2 := by field_simp [hcg.ne', hMH.ne']; ring
      have hq'_term : (σ / 2) * ‖q'‖ ^ 2 ≤ (δ₀ / 16) * ‖q - z₀‖ ^ 2 := by
        calc (σ / 2) * ‖q'‖ ^ 2 ≤ (σ / 2) * ‖q - z₀‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hq'_le_norm (by positivity)
          _ = (δ₀ / 16) * ‖q - z₀‖ ^ 2 := by dsimp only [σ]; ring
      have hneg_term : (M₁ / 2) * (⟪q - z₀, e₁⟫_ℝ - H_1) * ⟪q - z₀, e₁⟫_ℝ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 hq_x1_le)) hq_x1_nn
      rw [hB_alt q]
      change α * ⟪q - z₀, e₁⟫_ℝ + (σ / 2) * ‖q'‖ ^ 2 +
        (M₁ / 2) * (⟪q - z₀, e₁⟫_ℝ - H_1) * ⟪q - z₀, e₁⟫_ℝ ≤ v q
      linarith only [hx1_term, hq'_term, hneg_term, hvq_ge]
  -- Monge–Ampère comparison on `Ω_1`.
  classical
  have hMA_le :
      mongeAmpereMeasure volume (fun q ↦ if q ∈ Ω_1 then (v q : EReal) else ⊤) ≤
      mongeAmpereMeasure volume (fun q ↦ if q ∈ Ω_1 then (B q : EReal) else ⊤) := by
    have hd_v : DifferentiableOn ℝ v Ω_1 := fun q hq ↦
      ((hv_cd.contDiffAt (hΩo.mem_nhds hq.1)).differentiableAt two_ne_zero).differentiableWithinAt
    have hd2_v : DifferentiableOn ℝ (∇ v) Ω_1 := fun q hq ↦
      (((hv_cd.contDiffAt (hΩo.mem_nhds hq.1)).eventually_differentiableAt_gradient
        le_rfl).self_of_nhds).differentiableWithinAt
    have hd_B : DifferentiableOn ℝ B Ω_1 :=
      (hB_cd.differentiable two_ne_zero).differentiableOn
    have hd2_B : DifferentiableOn ℝ (∇ B) Ω_1 := fun q _ ↦
      ((hB_cd.contDiffAt.eventually_differentiableAt_gradient
        le_rfl).self_of_nhds).differentiableWithinAt
    rw [mongeAmpereMeasure_ite_eq_withDensity_det volume hΩ1_open
          (hv_conv_Ω.subset hΩ1_sub hΩ1_conv) hd_v hd2_v,
      mongeAmpereMeasure_ite_eq_withDensity_det volume hΩ1_open hB_conv hd_B hd2_B]
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [withDensity_apply _ hs, withDensity_apply _ hs]
    refine setLIntegral_mono_ae' hs ?_
    filter_upwards [ae_restrict_mem hΩ1_open.measurableSet] with q hq _
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hB_det q]; exact hv_det q hq.1
  have hB_le_v_Ω1 : ∀ q ∈ Ω_1, (α / 2) * ⟪q - z₀, e₁⟫_ℝ ≤ v q := fun q hq ↦ by
    have hcomp := le_of_mongeAmpereMeasure_le_of_le_frontier volume hΩ1_open hΩ1_bdd
      (hv_conv_Ω.subset hΩ1_sub hΩ1_conv) hB_conv
      (hv_cont.mono (closure_mono hΩ1_sub)) hB_cd.continuous.continuousOn hMA_le hfr_le hq
    have hBq_ge : (α / 2) * ⟪q - z₀, e₁⟫_ℝ ≤ B q := by
      have hq_x1_nn : 0 ≤ ⟪q - z₀, e₁⟫_ℝ :=
        le_trans (by positivity) (hquad_lo q (subset_closure hq.1))
      have h1 : B q = (α - M₁ * H_1 / 2) * ⟪q - z₀, e₁⟫_ℝ +
          (σ / 2) * ‖(q - z₀) - ⟪q - z₀, e₁⟫_ℝ • e₁‖ ^ 2 +
          (M₁ / 2) * ⟪q - z₀, e₁⟫_ℝ ^ 2 := by
        rw [hB_alt q]; ring
      rw [h1]
      nlinarith only [sq_nonneg ‖(q - z₀) - ⟪q - z₀, e₁⟫_ℝ • e₁‖,
        sq_nonneg ⟪q - z₀, e₁⟫_ℝ, hM1_H1_le, hq_x1_nn, hσ_pos, hM1_pos]
    exact hBq_ge.trans hcomp
  -- Extend `(α / 2) * x₁(q) ≤ v(q)` to all `q ∈ closure Ω`, contradicting `hno_pos_slope`.
  have hv_all : ∀ q ∈ closure Ω, (α / 2) * ⟪q - z₀, e₁⟫_ℝ ≤ v q := by
    have hv_Ω : ∀ q ∈ Ω, (α / 2) * ⟪q - z₀, e₁⟫_ℝ ≤ v q := fun q hq ↦ by
      by_cases hlt : ⟪q - z₀, e₁⟫_ℝ < H_1
      · exact hB_le_v_Ω1 q ⟨hq, hlt⟩
      · push Not at hlt
        have hqx1_pos : 0 < ⟪q - z₀, e₁⟫_ℝ := lt_of_lt_of_le hH1_pos hlt
        set τ : ℝ := (H_1 / 2) / ⟪q - z₀, e₁⟫_ℝ
        have hτ_pos : 0 < τ := by positivity
        have hτ_le : τ ≤ 1 / 2 := by
          dsimp only [τ]; rw [div_le_iff₀ hqx1_pos]; linarith
        have hnb : (𝓝[Ω] z₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz₀_cl
        have ht_pt : Tendsto (fun z : E ↦ (1 - τ) • z + τ • q) (𝓝[Ω] z₀)
            (𝓝 ((1 - τ) • z₀ + τ • q)) :=
          ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_smul (1 - τ)).add
            tendsto_const_nhds
        have ht_x1 : Tendsto (fun z : E ↦ ⟪(1 - τ) • z + τ • q - z₀, e₁⟫_ℝ) (𝓝[Ω] z₀)
            (𝓝 (H_1 / 2)) := by
          have hlim : ⟪(1 - τ) • z₀ + τ • q - z₀, e₁⟫_ℝ = H_1 / 2 := by
            have hid : (1 - τ) • z₀ + τ • q - z₀ = τ • (q - z₀) := by module
            rw [hid, real_inner_smul_left]
            dsimp only [τ]; exact div_mul_cancel₀ _ hqx1_pos.ne'
          rw [← hlim]
          exact (ht_pt.sub tendsto_const_nhds).inner tendsto_const_nhds
        have hev_Ω1 : ∀ᶠ z in 𝓝[Ω] z₀, (1 - τ) • z + τ • q ∈ Ω_1 := by
          filter_upwards [self_mem_nhdsWithin,
            ht_x1.eventually (gt_mem_nhds (half_lt_self hH1_pos))] with z hzΩ hzx1
          exact ⟨hΩc hzΩ hq (by linarith) hτ_pos.le (by ring), hzx1⟩
        have hl : Tendsto (fun z : E ↦ (α / 2) * ⟪(1 - τ) • z + τ • q - z₀, e₁⟫_ℝ)
            (𝓝[Ω] z₀) (𝓝 ((α / 2) * (H_1 / 2))) :=
          ht_x1.const_mul (α / 2)
        have hr : Tendsto (fun z : E ↦ (1 - τ) * v z + τ * v q) (𝓝[Ω] z₀)
            (𝓝 (τ * v q)) := by
          have h1 := ((hv_cont z₀ hz₀_cl).mono_left
            (nhdsWithin_mono z₀ subset_closure)).const_mul (1 - τ)
          simpa [hv_z₀] using h1.add tendsto_const_nhds
        have hineq : (α / 2) * (H_1 / 2) ≤ τ * v q := by
          refine le_of_tendsto_of_tendsto hl hr ?_
          filter_upwards [self_mem_nhdsWithin, hev_Ω1] with z hzΩ hzΩ1
          have h1 := hB_le_v_Ω1 _ hzΩ1
          have h2 := hv_conv_Ω.2 hzΩ hq (by linarith : (0 : ℝ) ≤ 1 - τ) hτ_pos.le (by ring)
          simp only [smul_eq_mul] at h2
          exact h1.trans h2
        have hEq : (α / 2) * (H_1 / 2) = τ * ((α / 2) * ⟪q - z₀, e₁⟫_ℝ) := by
          dsimp only [τ]; field_simp [hqx1_pos.ne']
        rw [hEq] at hineq
        exact le_of_mul_le_mul_left hineq hτ_pos
    intro q hq
    have hnb : (𝓝[Ω] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hq
    have hl : Tendsto (fun z : E ↦ (α / 2) * ⟪z - z₀, e₁⟫_ℝ) (𝓝[Ω] q)
        (𝓝 ((α / 2) * ⟪q - z₀, e₁⟫_ℝ)) :=
      (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub tendsto_const_nhds).inner
        tendsto_const_nhds).const_mul (α / 2)
    have hr : Tendsto v (𝓝[Ω] q) (𝓝 (v q)) :=
      (hv_cont q hq).mono_left (nhdsWithin_mono q subset_closure)
    refine le_of_tendsto_of_tendsto hl hr ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hv_Ω z hz
  obtain ⟨q, hq_cl, hq_lt⟩ := hno_pos_slope (α / 2) (half_pos hα_pos)
  linarith [hv_all q hq_cl]

end BoundaryBarrierHelpers

end TauCeti.PDE.MongeAmpere
