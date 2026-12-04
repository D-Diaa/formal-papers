/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.C11BoundaryCalculus
public import Mathlib.Analysis.Convex.Gauge

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# `C^{1,1}` Regularity and Hessian Coercivity of Squared Minkowski Gauges

Minkowski-gauge analysis for bounded uniformly convex `C^{1,1}` domains `Ωs ⊆ ℝⁿ` (`n ≥ 1`):
supporting half-space intersection and convexity of geometrically uniformly convex `C¹` domains,
uniform radial transversality `r ≤ ⟪ξ, ν ξ⟫_ℝ ≤ R` when `0 ∈ Ωs`, local `C^{1,1}` radial cone
charts `(s, x') ↦ s • X x'`, global `C^{1,1}` regularity of `F(z) = (1/2) * gauge Ωs z ^ 2` with
globally Lipschitz gradient `∇ F`, boundary gradient formula `∇ F ξ = ⟪ξ, ν ξ⟫_ℝ⁻¹ • ν ξ`,
Lebesgue-nullness of the positive cone `{0} ∪ {t • ξ | t > 0, ξ ∈ N}` over a `μHE[n - 1]`-null
boundary set `N`, and almost-everywhere uniform Hessian coercivity
`c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ F) z v, v⟫_ℝ`.

## Main declarations

* `TauCeti.PDE.IsUniformlyConvexC1Domain.closure_eq_iInter_halfSpace`,
  `TauCeti.PDE.IsUniformlyConvexC1Domain.convex`,
  `TauCeti.PDE.IsUniformlyConvexC11Domain.convex`
* `TauCeti.PDE.contDiffOn_gauge_compl_zero_of_origin_mem`,
  `TauCeti.PDE.contDiff_half_gauge_sq_of_origin_mem`,
  `TauCeti.PDE.gradient_half_gauge_sq_mem_frontier_of_origin_mem`,
  `TauCeti.PDE.exists_lipschitzWith_gradient_half_gauge_sq_of_origin_mem`,
  `TauCeti.PDE.volume_posCone_eq_zero_of_hausdorff_null`,
  `TauCeti.PDE.ae_hessian_lower_bound_half_gauge_sq_of_origin_mem`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

/-! ### Section 1: Supporting half-spaces and convexity of uniformly convex `C¹` domains -/

section GeometricConvexity

variable {n : ℕ}

private def coord0CLM_aux (hn : 0 < n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

private def sliceEmbedLI (hn : 0 < n) :
    EuclideanSpace ℝ (Fin (n - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x' := WithLp.toLp 2 fun i : Fin n ↦ if hi : i.1 = 0 then 0 else x' ⟨i.1 - 1, by omega⟩
  map_add' _ _ := by ext i; dsimp; split_ifs <;> simp
  map_smul' _ _ := by ext i; dsimp; split_ifs <;> simp
  norm_map' x' := by
    let y : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i : Fin n ↦ if hi : i.1 = 0 then 0 else x' ⟨i.1 - 1, by omega⟩
    change ‖y‖ = ‖x'‖
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hsq : ‖y‖ ^ 2 = ‖x'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp [y]
    nlinarith [norm_nonneg y, norm_nonneg x']

private def sliceProjCLM (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  (EuclideanSpace.equiv (Fin (n - 1)) ℝ).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun j : Fin (n - 1) ↦
      ContinuousLinearMap.proj (R := ℝ) ⟨j.1 + 1, by omega⟩).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap)

private lemma sliceProj_sliceEmbed (hn : 0 < n) (x' : EuclideanSpace ℝ (Fin (n - 1))) :
    sliceProjCLM hn (sliceEmbedLI hn x') = x' := by
  ext j; simp [sliceProjCLM, sliceEmbedLI]

private lemma sliceEmbed_sliceProj {hn : 0 < n} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ⟨0, hn⟩ = 0) : sliceEmbedLI hn (sliceProjCLM hn y) = y := by
  ext ⟨k, hk⟩; rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simpa [sliceEmbedLI] using hy.symm
  · simp [sliceEmbedLI, sliceProjCLM, hk0.ne', Nat.sub_add_cancel hk0]

private lemma lipschitzWith_sliceProjCLM (hn : 0 < n) : LipschitzWith 1 (sliceProjCLM hn) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    have hsq : ‖sliceProjCLM hn (a - b)‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      change ∑ i : Fin m, ‖(a - b) i.succ‖ ^ 2 ≤
        ‖(a - b) 0‖ ^ 2 + ∑ i : Fin m, ‖(a - b) i.succ‖ ^ 2
      linarith [sq_nonneg ‖(a - b) 0‖]
    nlinarith [norm_nonneg (sliceProjCLM hn (a - b)), norm_nonneg (a - b)]

private lemma eq_or_eq_neg_of_unit_orth_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (horth : ∀ τ : E, ⟪τ, v⟫_ℝ = 0 → ⟪u, τ⟫_ℝ = 0) : u = v ∨ u = -v := by
  have hτu : ⟪u, u - ⟪u, v⟫_ℝ • v⟫_ℝ = 0 := horth _ (by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]; ring)
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at hτu
  rcases mul_eq_zero.mp (by nlinarith : (⟪u, v⟫_ℝ - 1) * (⟪u, v⟫_ℝ + 1) = 0) with h1 | hm1
  · left; exact sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      rw [norm_sub_sq_real, hu, hv]; linarith
  · right; exact eq_neg_of_add_eq_zero_left <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      rw [norm_add_sq_real, hu, hv]; linarith

private lemma deriv_eq_zero_of_nonneg_nhds_aux {f : ℝ → ℝ} {d : ℝ} (hf0 : f 0 = 0)
    (hd : HasDerivAt f d 0) (hge : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ f t) : d = 0 := by
  refine le_antisymm (le_of_tendsto hd.tendsto_slope_zero_left ?_)
    (ge_of_tendsto hd.tendsto_slope_zero_right ?_)
  · filter_upwards [nhdsWithin_le_nhds hge, self_mem_nhdsWithin] with t ht ht0
    simpa [hf0, smul_eq_mul] using mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht0.out.le) ht
  · filter_upwards [nhdsWithin_le_nhds hge, self_mem_nhdsWithin] with t ht ht0
    simpa [hf0, smul_eq_mul] using mul_nonneg (inv_nonneg.mpr ht0.out.le) ht

/-- Every geometrically uniformly convex `C¹` domain has closure equal to the intersection of its
supporting closed half-spaces `{y | ⟪ν x, y - x⟫_ℝ ≤ 0}` over `x ∈ frontier Ω`. -/
theorem IsUniformlyConvexC1Domain.closure_eq_iInter_halfSpace {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexC1Domain hn Ω) :
    closure Ω = ⋂ x ∈ frontier Ω, {y : EuclideanSpace ℝ (Fin n) |
      ⟪c1OutwardNormal hn Ω x, y - x⟫_ℝ ≤ 0} := by
  obtain ⟨hC1, κ, hκ, hunif⟩ := (isUniformlyConvexC1Domain_iff hn Ω).mp hΩ
  refine Subset.antisymm (fun y hy ↦ mem_iInter₂.mpr fun x hx ↦ ?_) fun y hy ↦ ?_
  · change ⟪c1OutwardNormal hn Ω x, y - x⟫_ℝ ≤ 0
    nlinarith [hunif x hx y hy, sq_nonneg ‖y - x‖]
  · by_contra hy_not
    obtain ⟨x₀, hx₀_cl, hx₀_min⟩ := hC1.isCompact_closure.exists_isMinOn
      hC1.nonempty.closure ((continuous_const.sub continuous_id).norm.pow 2 |>.continuousOn
        (s := closure Ω) (f := fun x ↦ ‖y - x‖ ^ 2))
    have hyx₀_pos : 0 < ‖y - x₀‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hy_not (h ▸ hx₀_cl))
    have hx₀_notΩ : x₀ ∉ Ω := fun hx₀Ω ↦ by
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hC1.isOpen x₀ hx₀Ω
      let ε := min (1 / 2) (r / (2 * ‖y - x₀‖))
      have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
      have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hxε_mem : x₀ + ε • (y - x₀) ∈ closure Ω := subset_closure <| hr_sub <| by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε_pos.le]
        calc ε * ‖y - x₀‖ ≤ (r / (2 * ‖y - x₀‖)) * ‖y - x₀‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hyx₀_pos.le
          _ < r := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hyx₀_pos.ne']; linarith
      have hmin : ‖y - x₀‖ ^ 2 ≤ ‖y - (x₀ + ε • (y - x₀))‖ ^ 2 := hx₀_min hxε_mem
      have hdiff : y - (x₀ + ε • (y - x₀)) = (1 - ε) • (y - x₀) := by
        rw [sub_smul, one_smul]; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith), mul_pow] at hmin
      nlinarith [sq_pos_of_pos hyx₀_pos, show (1 - ε) ^ 2 < 1 by nlinarith]
    have hx₀_fr : x₀ ∈ frontier Ω := ⟨hx₀_cl, by rwa [hC1.isOpen.interior_eq]⟩
    let u := ‖y - x₀‖⁻¹ • (y - x₀)
    have hu_n : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hyx₀_pos.le),
        inv_mul_cancel₀ hyx₀_pos.ne']
    have horth : ∀ τ, ⟪τ, c1OutwardNormal hn Ω x₀⟫_ℝ = 0 → ⟪u, τ⟫_ℝ = 0 := fun τ hτ ↦ by
      obtain ⟨γ, hγ0, hγd, hγf⟩ := exists_c1_boundary_curve hC1 hx₀_fr hτ
      have hderiv : HasDerivAt (fun s : ℝ ↦ ‖y - γ s‖ ^ 2 - ‖y - x₀‖ ^ 2)
          (-2 * ⟪y - x₀, τ⟫_ℝ) 0 :=
        ((hγd.const_sub y).norm_sq.sub_const _).congr_deriv (by rw [hγ0, inner_neg_right]; ring)
      have h0 := deriv_eq_zero_of_nonneg_nhds_aux (by simp [hγ0]) hderiv
        (hγf.mono fun s hs ↦ sub_nonneg.mpr (hx₀_min (frontier_subset_closure hs)))
      simp [u, real_inner_smul_left, show ⟪y - x₀, τ⟫_ℝ = 0 by linarith]
    rcases eq_or_eq_neg_of_unit_orth_aux hu_n (norm_c1OutwardNormal hC1 hx₀_fr) horth with
      heq | hneg
    · have hle : ⟪c1OutwardNormal hn Ω x₀, y - x₀⟫_ℝ ≤ 0 := mem_iInter₂.mp hy x₀ hx₀_fr
      have hyx₀_eq : y - x₀ = ‖y - x₀‖ • c1OutwardNormal hn Ω x₀ := by
        rw [← heq, smul_smul, mul_inv_cancel₀ hyx₀_pos.ne', one_smul]
      rw [hyx₀_eq, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_c1OutwardNormal hC1 hx₀_fr] at hle
      linarith
    · obtain ⟨ε, hε, hspec⟩ := (isBoundaryOutwardNormal_iff.mp
        (isBoundaryOutwardNormal_c1OutwardNormal hC1)).2 x₀ hx₀_fr
      let t := min (ε / 2) (‖y - x₀‖ / 2)
      have ht_pos : 0 < t := lt_min (half_pos hε) (half_pos hyx₀_pos)
      have ht_lt : t < ‖y - x₀‖ := (min_le_right _ _).trans_lt (half_lt_self hyx₀_pos)
      have ht_ε : t ∈ Ioo 0 ε := ⟨ht_pos, (min_le_left _ _).trans_lt (half_lt_self hε)⟩
      have hmin : ‖y - x₀‖ ^ 2 ≤ ‖y - (x₀ - t • c1OutwardNormal hn Ω x₀)‖ ^ 2 :=
        hx₀_min (subset_closure (hspec t ht_ε).1)
      have hν_eq : c1OutwardNormal hn Ω x₀ = -u := by rw [hneg, neg_neg]
      have hdiff : y - (x₀ - t • c1OutwardNormal hn Ω x₀) = (1 - t / ‖y - x₀‖) • (y - x₀) := by
        rw [hν_eq, smul_neg, sub_neg_eq_add,
          show y - (x₀ + t • u) = (y - x₀) - t • u by abel,
          show t • u = (t / ‖y - x₀‖) • (y - x₀) by simp [u, smul_smul, div_eq_mul_inv],
          sub_smul, one_smul]
      have hdiv_pos : 0 < t / ‖y - x₀‖ := div_pos ht_pos hyx₀_pos
      have hdiv_lt : t / ‖y - x₀‖ < 1 := (div_lt_one hyx₀_pos).mpr ht_lt
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith), mul_pow] at hmin
      nlinarith [sq_pos_of_pos hyx₀_pos, show (1 - t / ‖y - x₀‖) ^ 2 < 1 by nlinarith]

/-- Every geometrically uniformly convex bounded `C¹` domain is convex
(`prop:c11-uniformly-convex-is-convex`). -/
theorem IsUniformlyConvexC1Domain.convex {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexC1Domain hn Ω) :
    Convex ℝ Ω := by
  have hconv_cl : Convex ℝ (closure Ω) := by
    rw [hΩ.closure_eq_iInter_halfSpace]
    refine convex_iInter₂ fun x _ y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_
    change ⟪c1OutwardNormal hn Ω x, (a • y₁ + b • y₂) - x⟫_ℝ ≤ 0
    have hsplit : (a • y₁ + b • y₂) - x = a • (y₁ - x) + b • (y₂ - x) := by
      calc (a • y₁ + b • y₂) - x = (a • y₁ + b • y₂) - (a + b) • x := by rw [hab, one_smul]
        _ = a • (y₁ - x) + b • (y₂ - x) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hsplit, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hy₁)
      (mul_nonpos_of_nonneg_of_nonpos hb hy₂)
  rw [← ((isUniformlyConvexC1Domain_iff hn Ω).mp hΩ).1.interior_closure_eq]
  exact hconv_cl.interior

/-- Every uniformly convex bounded `C^{1,1}` domain is convex. -/
theorem IsUniformlyConvexC11Domain.convex {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexC11Domain hn Ω) :
    Convex ℝ Ω := hΩ.isUniformlyConvexC1Domain.convex

end GeometricConvexity

/-! ### Section 2: Radial transversality, cone charts, and `C^{1,1}` regularity of `gauge ^ 2` -/

section MinkowskiGaugeRegularity

variable {n : ℕ}

private lemma radial_transversality_bounds {hn : 0 < n} {Ωs : Set (EuclideanSpace ℝ (Fin n))}
    (hΩs : IsUniformlyConvexC11Domain hn Ωs) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ωs) :
    ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧ closedBall 0 r ⊆ Ωs ∧ closure Ωs ⊆ closedBall 0 R ∧
      ∀ ξ ∈ frontier Ωs, r ≤ ⟪ξ, c1OutwardNormal hn Ωs ξ⟫_ℝ ∧ ‖ξ‖ ≤ R := by
  obtain ⟨h11, κ, hκ, hunif⟩ := (isUniformlyConvexC11Domain_iff hn Ωs).mp hΩs
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp h11.isOpen 0 h0
  let r := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hcb_r : closedBall 0 r ⊆ Ωs :=
    (closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
  obtain ⟨R₀, hR₀⟩ := h11.isCompact_closure.isBounded.subset_closedBall 0
  let R := max R₀ r
  have hcb_R : closure Ωs ⊆ closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  refine ⟨r, R, hr_pos, le_max_right _ _, hcb_r, hcb_R, fun ξ hξ ↦ ⟨?_,
    by simpa [mem_closedBall_zero_iff] using hcb_R (frontier_subset_closure hξ)⟩⟩
  have hν_n : ‖c1OutwardNormal hn Ωs ξ‖ = 1 := norm_c1OutwardNormal h11.isC1Domain hξ
  have hz_mem : r • c1OutwardNormal hn Ωs ξ ∈ closure Ωs := subset_closure <| hcb_r <| by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le, hν_n, mul_one]
  have hle0 : ⟪c1OutwardNormal hn Ωs ξ, r • c1OutwardNormal hn Ωs ξ - ξ⟫_ℝ ≤ 0 := by
    nlinarith [hunif ξ hξ _ hz_mem, sq_nonneg ‖r • c1OutwardNormal hn Ωs ξ - ξ‖]
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν_n,
    real_inner_comm] at hle0
  linarith

private lemma cone_map_hasFDerivAt {m : ℕ} {V : Set (EuclideanSpace ℝ (Fin m))}
    {X : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hV : IsOpen V) (hX_cd : ContDiffOn ℝ 1 X V)
    {s : ℝ} {x' : EuclideanSpace ℝ (Fin m)} (hx' : x' ∈ V) :
    HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ p.1 • X p.2)
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m))).smulRight (X x') +
        s • (fderiv ℝ X x').comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m))))
      (s, x') := by
  have hdX : HasFDerivAt X (fderiv ℝ X x') x' :=
    ((hX_cd.contDiffAt (hV.mem_nhds hx')).differentiableAt one_ne_zero).hasFDerivAt
  exact ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m))).hasFDerivAt.smul
    (hdX.comp (s, x') (ContinuousLinearMap.snd ℝ ℝ _).hasFDerivAt)).congr_fderiv (add_comm _ _)

private lemma cone_fderiv_bijective {hn : 0 < n} {Ωs : Set (EuclideanSpace ℝ (Fin n))}
    {ξ : EuclideanSpace ℝ (Fin n)} (htrans : 0 < ⟪ξ, c1OutwardNormal hn Ωs ξ⟫_ℝ)
    {L : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hinj : Function.Injective L)
    (hrange : LinearMap.range L.toLinearMap =
      {τ : EuclideanSpace ℝ (Fin n) | ⟪τ, c1OutwardNormal hn Ωs ξ⟫_ℝ = 0})
    {t : ℝ} (ht : 0 < t) :
    Function.Bijective
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (n - 1)))).smulRight ξ +
        t • L.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (n - 1))))) := by
  set D := (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (n - 1)))).smulRight ξ +
    t • L.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (n - 1))))
  refine ⟨?_, fun w ↦ ?_⟩
  · rw [show Function.Injective D ↔ Function.Injective D.toLinearMap from Iff.rfl,
      ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨a, h⟩ h0; change a • ξ + t • L h = 0 at h0
    have hLh_orth : ⟪L h, c1OutwardNormal hn Ωs ξ⟫_ℝ = 0 := by
      have hmem : L h ∈ (LinearMap.range L.toLinearMap : Set _) := ⟨h, rfl⟩; rwa [hrange] at hmem
    have hinner := congrArg (fun w ↦ ⟪w, c1OutwardNormal hn Ωs ξ⟫_ℝ) h0
    simp only [inner_add_left, real_inner_smul_left, hLh_orth, mul_zero, add_zero,
      inner_zero_left] at hinner
    have ha0 : a = 0 := (mul_eq_zero.mp hinner).resolve_right htrans.ne'
    subst ha0; simp only [zero_smul, zero_add, smul_eq_zero] at h0
    have hh0 : h = 0 := hinj (by rw [h0.resolve_left ht.ne', map_zero]); subst hh0; rfl
  · let a := ⟪w, c1OutwardNormal hn Ωs ξ⟫_ℝ / ⟪ξ, c1OutwardNormal hn Ωs ξ⟫_ℝ
    have hτ_mem : w - a • ξ ∈ (LinearMap.range L.toLinearMap : Set _) := by
      rw [hrange]; change ⟪w - a • ξ, c1OutwardNormal hn Ωs ξ⟫_ℝ = 0
      simp only [a, inner_sub_left, real_inner_smul_left]; field_simp [htrans.ne']; ring
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hτ_mem
    refine ⟨(a, t⁻¹ • v), ?_⟩; change a • ξ + t • L (t⁻¹ • v) = w
    rw [map_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    change a • ξ + L.toLinearMap v = w; rw [hv]; abel

private lemma exists_local_cone_diffeo {hn : 0 < n} {Ωs : Set (EuclideanSpace ℝ (Fin n))}
    (hΩs : IsUniformlyConvexC11Domain hn Ωs) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ωs)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ frontier Ωs) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {V : Set (EuclideanSpace ℝ (Fin (n - 1)))} {x₀' : EuclideanSpace ℝ (Fin (n - 1))}
    {X : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    (hV : IsOpen V) (hx₀' : x₀' ∈ V) (hX_maps : MapsTo X V (frontier Ωs))
    (hX_eq : X x₀' = ξ) (hX_cd : ContDiffOn ℝ 1 X V)
    (hinj : Function.Injective (fderiv ℝ X x₀'))
    (hrange : LinearMap.range (fderiv ℝ X x₀').toLinearMap =
      {τ : EuclideanSpace ℝ (Fin n) | ⟪τ, c1OutwardNormal hn Ωs ξ⟫_ℝ = 0}) :
    ∃ Θ : OpenPartialHomeomorph
        (ℝ × EuclideanSpace ℝ (Fin (n - 1))) (EuclideanSpace ℝ (Fin n)),
      (Θ : _ → _) = (fun p ↦ p.1 • X p.2) ∧ (t₀, x₀') ∈ Θ.source ∧
      Θ.source ⊆ Ioi (0 : ℝ) ×ˢ V ∧ ContDiffOn ℝ 1 Θ.symm Θ.target ∧
      ∀ z ∈ Θ.target, gauge Ωs z = (Θ.symm z).1 := by
  have h11 : IsC11Domain hn Ωs := ((isUniformlyConvexC11Domain_iff hn Ωs).mp hΩs).1
  obtain ⟨r, _, hr_pos, _, _, _, hbounds⟩ := radial_transversality_bounds hΩs h0
  have htrans : 0 < ⟪ξ, c1OutwardNormal hn Ωs ξ⟫_ℝ := lt_of_lt_of_le hr_pos (hbounds ξ hξ).1
  let S : Set (ℝ × EuclideanSpace ℝ (Fin (n - 1))) := Ioi (0 : ℝ) ×ˢ V
  have hpt_S : (t₀, x₀') ∈ S := ⟨ht₀, hx₀'⟩
  let Ψc := fun p : ℝ × EuclideanSpace ℝ (Fin (n - 1)) ↦ p.1 • X p.2
  have hΨc_cd : ContDiffOn ℝ 1 Ψc S :=
    contDiffOn_fst.smul (hX_cd.comp contDiffOn_snd fun p hp ↦ hp.2)
  have hfd_pt : HasFDerivAt Ψc
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (n - 1)))).smulRight ξ +
        t₀ • (fderiv ℝ X x₀').comp (ContinuousLinearMap.snd ℝ ℝ _)) (t₀, x₀') := by
    rw [← hX_eq]; exact cone_map_hasFDerivAt hV hX_cd hx₀'
  have hbij := cone_fderiv_bijective htrans hinj hrange ht₀
  let e : (ℝ × EuclideanSpace ℝ (Fin (n - 1))) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hbij.1)
      (LinearMap.range_eq_top.mpr hbij.2)
  have he_eq : (e : _ →L[ℝ] _) = fderiv ℝ Ψc (t₀, x₀') := hfd_pt.fderiv.symm
  obtain ⟨Θ, hΘ_fn, hΘ_mem, hΘ_sub, hΘ_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΨc_cd (isOpen_Ioi.prod hV) hpt_S le_rfl he_eq
  refine ⟨Θ, hΘ_fn, hΘ_mem, hΘ_sub, hΘ_symm, fun z hz ↦ ?_⟩
  have hpS : Θ.symm z ∈ S := hΘ_sub (Θ.map_target hz)
  have hz_eq : z = (Θ.symm z).1 • X (Θ.symm z).2 := by
    have h1 := Θ.right_inv hz; rw [hΘ_fn] at h1; exact h1.symm
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior Ωs := by rwa [h11.isOpen.interior_eq]
  have hgX : gauge Ωs (X (Θ.symm z).2) = 1 :=
    (gauge_eq_one_iff_mem_frontier hΩs.convex (mem_interior_iff_mem_nhds.mp h0_int)).mpr
      (hX_maps hpS.2)
  nth_rw 1 [hz_eq]; rw [gauge_smul_of_nonneg hpS.1.le, smul_eq_mul, hgX, mul_one]

private lemma exists_local_c11_slice_chart {hn : 0 < n} {Ωs : Set (EuclideanSpace ℝ (Fin n))}
    (h11 : IsC11Domain hn Ωs) {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ frontier Ωs) :
    ∃ (Up : Set (EuclideanSpace ℝ (Fin n))) (Vp : Set (EuclideanSpace ℝ (Fin (n - 1))))
      (Xp : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n))
      (Φp : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - 1))) (Kp : ℝ≥0) (Mp : ℝ),
      IsOpen Up ∧ p ∈ Up ∧ IsOpen Vp ∧ Φp p ∈ Vp ∧ MapsTo Xp Vp (frontier Ωs) ∧
      ContDiffOn ℝ 1 Xp Vp ∧ LipschitzOnWith Kp Φp Up ∧ LipschitzOnWith Kp Xp Vp ∧
      (∀ y' ∈ Vp, ‖Xp y'‖ ≤ Mp) ∧
      (∀ z ∈ Up ∩ frontier Ωs, Φp z ∈ Vp ∧ Xp (Φp z) = z) ∧
      Function.Injective (fderiv ℝ Xp (Φp p)) ∧
      LinearMap.range (fderiv ℝ Xp (Φp p)).toLinearMap =
        {τ : EuclideanSpace ℝ (Fin n) | ⟪τ, c1OutwardNormal hn Ωs p⟫_ℝ = 0} := by
  rcases (isC11Domain_iff hn Ωs).mp h11 with ⟨hopen, _, _, hcharts⟩
  obtain ⟨U, Vfl, Φ, Ψ, _, hU, hVfl, hpU, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, _, _, hchart⟩ :=
    hcharts p hp
  let ι := (sliceEmbedLI hn).toContinuousLinearMap
  have hcl_iff : ∀ z ∈ U, z ∈ closure Ωs ↔ 0 ≤ Φ z ⟨0, hn⟩ := fun z hzU ↦ by
    refine ⟨fun hzcl ↦ ?_, fun hge ↦ _root_.mem_closure_iff.mpr fun W hW hzW ↦ ?_⟩
    · by_contra hlt; push Not at hlt
      let W := U ∩ (fun w ↦ Φ w ⟨0, hn⟩) ⁻¹' Iio 0
      have hW : IsOpen W := ((coord0CLM_aux hn).continuous.comp_continuousOn
        hΦcd.continuousOn).isOpen_inter_preimage hU isOpen_Iio
      obtain ⟨w, hwW, hwΩ⟩ := _root_.mem_closure_iff.mp hzcl W hW ⟨hzU, hlt⟩
      linarith [(hchart w hwW.1).mp hwΩ, show Φ w ⟨0, hn⟩ < 0 from hwW.2]
    · have hΨ_c := hΨcd.continuousOn.continuousAt (hVfl.mem_nhds (hΦUV hzU))
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp <|
        Filter.inter_mem (hVfl.mem_nhds (hΦUV hzU))
          (hΨ_c.preimage_mem_nhds ((hW.inter hU).mem_nhds (by rw [hL hzU]; exact ⟨hzW, hzU⟩)))
      let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
      let y₁ := Φ z + (ε / 2) • e0
      have hy₁B : y₁ ∈ ball (Φ z) ε := by
        dsimp only [y₁]; rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (half_pos hε).le]
        have he0 : ‖e0‖ = 1 := by simp [e0]
        rw [he0, mul_one]; exact half_lt_self hε
      obtain ⟨hy₁V, hΨy₁W, hΨy₁U⟩ := hball hy₁B
      refine ⟨Ψ y₁, hΨy₁W, (hchart (Ψ y₁) hΨy₁U).mpr ?_⟩
      rw [hR hy₁V]; have : y₁ ⟨0, hn⟩ = Φ z ⟨0, hn⟩ + ε / 2 := by simp [y₁, e0]
      linarith
  have hfr_iff : ∀ z ∈ U, z ∈ frontier Ωs ↔ Φ z ⟨0, hn⟩ = 0 := fun z hzU ↦ by
    rw [frontier, Set.mem_sdiff, hopen.interior_eq, hcl_iff z hzU, hchart z hzU, not_lt]
    exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hVfl (Φ p) (hΦUV hpU)
  have hcV : closedBall (Φ p) (r₁ / 2) ⊆ Vfl :=
    (closedBall_subset_ball (half_lt_self hr₁_pos)).trans hr₁_sub
  have hbV : ball (Φ p) (r₁ / 2) ⊆ Vfl := ball_subset_closedBall.trans hcV
  obtain ⟨MΨ, hMΨ⟩ := (isCompact_closedBall (Φ p) (r₁ / 2)).exists_bound_of_continuousOn
    ((hΨcd.continuousOn_fderiv_of_isOpen hVfl le_rfl).mono hcV)
  obtain ⟨MΨ0, hMΨ0⟩ := (isCompact_closedBall (Φ p) (r₁ / 2)).exists_bound_of_continuousOn
    (hΨcd.continuousOn.mono hcV)
  have hΨ_lip : LipschitzOnWith (max MΨ 0).toNNReal Ψ (ball (Φ p) (r₁ / 2)) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy ↦ (hΨcd.contDiffAt (hVfl.mem_nhds (hbV hy))).differentiableAt one_ne_zero)
      (fun y hy ↦ by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_max_right _ _), coe_nnNorm]
        exact (hMΨ y (ball_subset_closedBall hy)).trans (le_max_left _ _))
      (convex_ball (Φ p) (r₁ / 2))
  have hpre_open : IsOpen (U ∩ Φ ⁻¹' ball (Φ p) (r₁ / 2)) :=
    isOpen_iff_mem_nhds.mpr fun _ ⟨hxU, hxB⟩ ↦ Filter.inter_mem (hU.mem_nhds hxU)
      ((hΦcd.continuousOn.continuousAt (hU.mem_nhds hxU)).preimage_mem_nhds
        (isOpen_ball.mem_nhds hxB))
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hpre_open p
    ⟨hpU, by rw [mem_preimage, mem_ball, dist_self]; exact half_pos hr₁_pos⟩
  have hcU : closedBall p (r₂ / 2) ⊆ U ∩ Φ ⁻¹' ball (Φ p) (r₁ / 2) :=
    (closedBall_subset_ball (half_lt_self hr₂_pos)).trans hr₂_sub
  let Up := ball p (r₂ / 2)
  have hbU : Up ⊆ U := fun x hx ↦ (hcU (ball_subset_closedBall hx)).1
  obtain ⟨MΦ, hMΦ⟩ := (isCompact_closedBall p (r₂ / 2)).exists_bound_of_continuousOn
    ((hΦcd.continuousOn_fderiv_of_isOpen hU le_rfl).mono (fun x hx ↦ (hcU hx).1))
  have hΦ_lip : LipschitzOnWith (max MΦ 0).toNNReal Φ Up :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hΦcd.contDiffAt (hU.mem_nhds (hbU hx))).differentiableAt one_ne_zero)
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_max_right _ _), coe_nnNorm]
        exact (hMΦ x (ball_subset_closedBall hx)).trans (le_max_left _ _))
      (convex_ball p (r₂ / 2))
  let Vp := ι ⁻¹' ball (Φ p) (r₁ / 2)
  let Xp := fun y' ↦ Ψ (ι y')
  let Φp := sliceProjCLM hn ∘ Φ
  let Kp : ℝ≥0 := max (max MΦ 0).toNNReal (max MΨ 0).toNNReal
  have hVp_open : IsOpen Vp := isOpen_ball.preimage ι.continuous
  have hι_p : ι (Φp p) = Φ p := sliceEmbed_sliceProj ((hfr_iff p hpU).mp hp)
  have hp_Vp : Φp p ∈ Vp := by
    rw [mem_preimage, hι_p, mem_ball, dist_self]; exact half_pos hr₁_pos
  have hXp_maps : MapsTo Xp Vp (frontier Ωs) := fun y' hy' ↦
    (hfr_iff _ (hΨVU (hbV hy'))).mpr (by rw [hR (hbV hy')]; simp [ι, sliceEmbedLI])
  have hXp_cd : ContDiffOn ℝ 1 Xp Vp := fun y' hy' ↦
    ((hΨcd.contDiffAt (hVfl.mem_nhds (hbV hy'))).comp y' ι.contDiff.contDiffAt).contDiffWithinAt
  have hfd_x₀ : fderiv ℝ Xp (Φp p) = (fderiv ℝ Ψ (Φ p)).comp ι := by
    have h1 := (((hΨcd.contDiffAt (hVfl.mem_nhds (hbV hp_Vp))).differentiableAt
      one_ne_zero).hasFDerivAt.comp (Φp p) ι.hasFDerivAt).fderiv
    rwa [hι_p] at h1
  have hΦ_d := ((hΦcd.contDiffAt (hU.mem_nhds hpU)).differentiableAt one_ne_zero).hasFDerivAt
  have hΨ_d := ((hΨcd.contDiffAt (hVfl.mem_nhds (hΦUV hpU))).differentiableAt
    one_ne_zero).hasFDerivAt
  have hcomp1 : (fderiv ℝ Ψ (Φ p)).comp (fderiv ℝ Φ p) = ContinuousLinearMap.id ℝ _ :=
    ((hΨ_d.comp p hΦ_d).congr_of_eventuallyEq
      (Eventually.mono (hU.mem_nhds hpU) fun w hw ↦ (hL hw).symm)).unique (hasFDerivAt_id p)
  have hcomp2 : (fderiv ℝ Φ p).comp (fderiv ℝ Ψ (Φ p)) = ContinuousLinearMap.id ℝ _ := by
    have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ (Ψ (Φ p))) (Ψ (Φ p)) := by rwa [hL hpU]
    have h := ((hΦ'.comp (Φ p) hΨ_d).congr_of_eventuallyEq
      (Eventually.mono (hVfl.mem_nhds (hΦUV hpU)) fun y hy ↦ (hR hy).symm)).unique
      (hasFDerivAt_id (Φ p))
    rwa [hL hpU] at h
  have h0_fd : fderiv ℝ (fun w ↦ Φ w ⟨0, hn⟩) p = (coord0CLM_aux hn).comp (fderiv ℝ Φ p) :=
    ((coord0CLM_aux hn).hasFDerivAt.comp p hΦ_d).fderiv
  have hg_ne : ∇ (fun w ↦ Φ w ⟨0, hn⟩) p ≠ 0 := fun hg0 ↦ by
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have hinner : ⟪∇ (fun w ↦ Φ w ⟨0, hn⟩) p, fderiv ℝ Ψ (Φ p) e0⟫_ℝ = 1 := by
      rw [inner_gradient_left, h0_fd, ContinuousLinearMap.comp_apply]
      have hv : fderiv ℝ Φ p (fderiv ℝ Ψ (Φ p) e0) = e0 := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T ↦ T e0) hcomp2
      rw [hv]; change e0 ⟨0, hn⟩ = 1; simp [e0]
    rw [hg0, inner_zero_left] at hinner; exact zero_ne_one hinner
  have hν_eq := c1OutwardNormal_eq_of_chart hopen hU hVfl hΦUV hΨVU hL hR hΦcd hΨcd hchart hpU hp
  have hinj : Function.Injective (fderiv ℝ Xp (Φp p)) := fun v₁ v₂ hv ↦ by
    rw [hfd_x₀] at hv
    have h1 := congrArg (fderiv ℝ Φ p) hv
    have hc1 := congrArg (fun T ↦ T (ι v₁)) hcomp2
    have hc2 := congrArg (fun T ↦ T (ι v₂)) hcomp2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 hc1 hc2
    rw [← sliceProj_sliceEmbed hn v₁, ← sliceProj_sliceEmbed hn v₂]
    exact congrArg (sliceProjCLM hn) (by rw [← hc1, ← hc2, h1] : ι v₁ = ι v₂)
  have hrange : LinearMap.range (fderiv ℝ Xp (Φp p)).toLinearMap =
      {τ : EuclideanSpace ℝ (Fin n) | ⟪τ, c1OutwardNormal hn Ωs p⟫_ℝ = 0} := by
    ext τ; constructor
    · rintro ⟨v, rfl⟩; change ⟪fderiv ℝ Xp (Φp p) v, c1OutwardNormal hn Ωs p⟫_ℝ = 0
      rw [hfd_x₀, ContinuousLinearMap.comp_apply]
      have himg : fderiv ℝ Φ p (fderiv ℝ Ψ (Φ p) (ι v)) = ι v := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T ↦ T (ι v)) hcomp2
      have hg0 : ⟪∇ (fun w ↦ Φ w ⟨0, hn⟩) p, fderiv ℝ Ψ (Φ p) (ι v)⟫_ℝ = 0 := by
        rw [inner_gradient_left, h0_fd, ContinuousLinearMap.comp_apply, himg]
        change (ι v) ⟨0, hn⟩ = 0; simp [ι, sliceEmbedLI]
      rw [hν_eq, real_inner_comm, inner_neg_left, real_inner_smul_left, hg0, mul_zero, neg_zero]
    · intro hτ; change ⟪τ, c1OutwardNormal hn Ωs p⟫_ℝ = 0 at hτ
      have hτg : ⟪∇ (fun w ↦ Φ w ⟨0, hn⟩) p, τ⟫_ℝ = 0 := by
        rw [hν_eq, real_inner_comm, inner_neg_left, real_inner_smul_left, neg_eq_zero,
          mul_eq_zero] at hτ
        exact hτ.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hg_ne))
      have hw0 : (fderiv ℝ Φ p τ) ⟨0, hn⟩ = 0 := by
        change ((coord0CLM_aux hn).comp (fderiv ℝ Φ p)) τ = 0
        rwa [← h0_fd, ← inner_gradient_left]
      refine ⟨sliceProjCLM hn (fderiv ℝ Φ p τ), ?_⟩
      change fderiv ℝ Xp (Φp p) (sliceProjCLM hn (fderiv ℝ Φ p τ)) = τ
      rw [hfd_x₀, ContinuousLinearMap.comp_apply]
      change fderiv ℝ Ψ (Φ p) (sliceEmbedLI hn (sliceProjCLM hn (fderiv ℝ Φ p τ))) = τ
      rw [sliceEmbed_sliceProj hw0]
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T ↦ T τ) hcomp1
  have hproj_lip := lipschitzWith_sliceProjCLM hn
  refine ⟨Up, Vp, Xp, Φp, Kp, max MΨ0 0, isOpen_ball, mem_ball_self (half_pos hr₂_pos),
    hVp_open, hp_Vp, hXp_maps, hXp_cd,
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_,
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_,
    fun y' hy' ↦ (hMΨ0 _ (ball_subset_closedBall hy')).trans (le_max_left _ _),
    fun z ⟨hzUp, hzf⟩ ↦ ?_, hinj, hrange⟩
  · have hp1 : dist (Φp a) (Φp b) ≤ dist (Φ a) (Φ b) := by
      simpa [Φp] using hproj_lip.dist_le_mul (Φ a) (Φ b)
    exact (hp1.trans (hΦ_lip.dist_le_mul a ha b hb)).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg)
  · have h1 : dist (Xp a) (Xp b) ≤ ((max MΨ 0).toNNReal : ℝ) * dist a b := by
      simpa [Xp, ι, LinearIsometry.coe_toContinuousLinearMap,
        (sliceEmbedLI hn).dist_map a b] using hΨ_lip.dist_le_mul (ι a) ha (ι b) hb
    exact h1.trans (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (le_max_right _ _)) dist_nonneg)
  · have hzB : Φ z ∈ ball (Φ p) (r₁ / 2) := (hcU (ball_subset_closedBall hzUp)).2
    have h0 : Φ z ⟨0, hn⟩ = 0 := (hfr_iff z (hbU hzUp)).mp hzf
    refine ⟨?_, ?_⟩
    · dsimp only [Vp, Φp, Function.comp_def, ι]
      rwa [mem_preimage, LinearIsometry.coe_toContinuousLinearMap, sliceEmbed_sliceProj h0]
    · dsimp only [Xp, Φp, Function.comp_def, ι]
      rw [LinearIsometry.coe_toContinuousLinearMap, sliceEmbed_sliceProj h0, hL (hbU hzUp)]

private lemma gauge_upper_lower_bounds {hn : 0 < n} {Ωs : Set (EuclideanSpace ℝ (Fin n))}
    (hΩs : IsUniformlyConvexC11Domain hn Ωs) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ωs) :
    ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧
      ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ / R ≤ gauge Ωs z ∧ gauge Ωs z ≤ ‖z‖ / r := by
  have h11 : IsC11Domain hn Ωs := ((isUniformlyConvexC11Domain_iff hn Ωs).mp hΩs).1
  obtain ⟨r, R, hr_pos, hrR, hcb_r, hcb_R, _⟩ := radial_transversality_bounds hΩs h0
  have hR_pos : 0 < R := lt_of_lt_of_le hr_pos hrR
  have habs : Absorbent ℝ Ωs := absorbent_nhds_zero (h11.isOpen.mem_nhds h0)
  refine ⟨r, R, hr_pos, hrR, fun z ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [gauge_zero]
  · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    refine ⟨le_csInf (habs.gauge_set_nonempty (x := z)) ?_, ?_⟩
    · rintro t ⟨ht_pos, w, hw, rfl⟩
      have hwR : ‖w‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hcb_R (subset_closure hw)
      rw [div_le_iff₀ hR_pos, norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact mul_le_mul_of_nonneg_left hwR ht_pos.le
    · have hmem : (‖z‖ / r)⁻¹ • z ∈ Ωs := hcb_r <| by
        rw [mem_closedBall_zero_iff, norm_smul, inv_div,
          Real.norm_of_nonneg (div_pos hr_pos hnz).le]
        field_simp [hnz.ne']; exact le_rfl
      have hpos : 0 < ‖z‖ / r := div_pos hnz hr_pos
      exact gauge_le_of_mem hpos.le ((Set.mem_smul_set_iff_inv_smul_mem₀ hpos.ne' _ _).mpr hmem)

private lemma exists_ray_hit_frontier {hn : 0 < n} {Ωs : Set (EuclideanSpace ℝ (Fin n))}
    (hΩs : IsUniformlyConvexC11Domain hn Ωs) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ωs)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    ∃ (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)),
      0 < t ∧ ξ ∈ frontier Ωs ∧ z = t • ξ ∧ t = gauge Ωs z := by
  have h11 : IsC11Domain hn Ωs := ((isUniformlyConvexC11Domain_iff hn Ωs).mp hΩs).1
  obtain ⟨r, R, hr_pos, hrR, hg_bounds⟩ := gauge_upper_lower_bounds hΩs h0
  have hgz_pos : 0 < gauge Ωs z :=
    lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hz) (lt_of_lt_of_le hr_pos hrR)) (hg_bounds z).1
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior Ωs := by rwa [h11.isOpen.interior_eq]
  have hgξ : gauge Ωs ((gauge Ωs z)⁻¹ • z) = 1 := by
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hgz_pos.le), smul_eq_mul, inv_mul_cancel₀ hgz_pos.ne']
  exact ⟨gauge Ωs z, (gauge Ωs z)⁻¹ • z, hgz_pos,
    (gauge_eq_one_iff_mem_frontier hΩs.convex (mem_interior_iff_mem_nhds.mp h0_int)).mp hgξ,
    by rw [smul_smul, mul_inv_cancel₀ hgz_pos.ne', one_smul], rfl⟩

/-- On a uniformly convex `C^{1,1}` domain `Ωs` containing `0`, `gauge Ωs` is `C¹` on `{0}ᶜ`. -/
theorem contDiffOn_gauge_compl_zero_of_origin_mem {hn : 0 < n}
    {Ωs : Set (EuclideanSpace ℝ (Fin n))} (hΩs : IsUniformlyConvexC11Domain hn Ωs)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ωs) :
    ContDiffOn ℝ 1 (gauge Ωs) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
  have h11 : IsC11Domain hn Ωs := ((isUniformlyConvexC11Domain_iff hn Ωs).mp hΩs).1
  intro z hz
  obtain ⟨t₀, ξ, ht₀, hξ, hz_eq, _⟩ :=
    exists_ray_hit_frontier hΩs h0 (mem_compl_singleton_iff.mp hz)
  obtain ⟨_, V, X, Φp, _, _, _, hξ_Up, hV, hx₀', hX_maps, hX_cd, _, _, _, hinv, hinj, hrange⟩ :=
    exists_local_c11_slice_chart h11 hξ
  have hX_eq : X (Φp ξ) = ξ := (hinv ξ ⟨hξ_Up, hξ⟩).2
  obtain ⟨Θ, hΘ_fn, hΘ_mem, _, hΘ_symm, hΘ_gauge⟩ :=
    exists_local_cone_diffeo hΩs h0 hξ ht₀ hV hx₀' hX_maps hX_eq hX_cd hinj hrange
  have hz_tgt : z ∈ Θ.target := by
    have h1 := Θ.map_source hΘ_mem; rw [hΘ_fn] at h1; dsimp only at h1; rwa [hX_eq, ← hz_eq] at h1
  have hcd_at : ContDiffAt ℝ 1 (fun w ↦ (Θ.symm w).1) z :=
    contDiffAt_fst.comp z (hΘ_symm.contDiffAt (Θ.open_target.mem_nhds hz_tgt))
  exact (hcd_at.congr_of_eventuallyEq
    (Eventually.mono (Θ.open_target.mem_nhds hz_tgt) hΘ_gauge)).contDiffWithinAt

private lemma fderiv_half_gauge_sq_smul {Ωs : Set (EuclideanSpace ℝ (Fin n))}
    (hdiff : Differentiable ℝ (fun z ↦ (1 / 2 : ℝ) * gauge Ωs z ^ 2))
    {t : ℝ} (ht : 0 < t) (w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * gauge Ωs z ^ 2) (t • w) =
      t • fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * gauge Ωs z ^ 2) w := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (1 / 2 : ℝ) * gauge Ωs z ^ 2
  have hscale : ∀ u, F (t • u) = t ^ 2 * F u := fun u ↦ by
    simp only [F, gauge_smul_of_nonneg ht.le, smul_eq_mul]; ring
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hd_lhs : HasFDerivAt (F ∘ L) ((fderiv ℝ F (L w)).comp L) w :=
    (hdiff (L w)).hasFDerivAt.comp w L.hasFDerivAt
  have hd_rhs : HasFDerivAt (fun u ↦ t ^ 2 * F u) (t ^ 2 • fderiv ℝ F w) w :=
    (hdiff w).hasFDerivAt.const_mul (t ^ 2)
  have heq : (fderiv ℝ F (t • w)).comp L = t ^ 2 • fderiv ℝ F w := by
    simpa [L] using (hd_lhs.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (hscale u).symm)).unique hd_rhs
  have hcomp : (fderiv ℝ F (t • w)).comp L = t • fderiv ℝ F (t • w) := by ext v; simp [L]
  rw [hcomp] at heq
  have hmul := congrArg (fun T ↦ t⁻¹ • T) heq
  change t⁻¹ • (t • fderiv ℝ F (t • w)) = t⁻¹ • (t ^ 2 • fderiv ℝ F w) at hmul
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, smul_smul,
    show t⁻¹ * t ^ 2 = t by field_simp [ht.ne']] at hmul

/-- On a uniformly convex `C^{1,1}` domain `Ωs` containing `0`, `F(z) = (1/2) * gauge Ωs z ^ 2`
is globally `C¹` on `ℝⁿ`. -/
theorem contDiff_half_gauge_sq_of_origin_mem {hn : 0 < n}
    {Ωs : Set (EuclideanSpace ℝ (Fin n))} (hΩs : IsUniformlyConvexC11Domain hn Ωs)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ωs) :
    ContDiff ℝ 1 (fun z ↦ (1 / 2 : ℝ) * gauge Ωs z ^ 2) := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (1 / 2 : ℝ) * gauge Ωs z ^ 2
  obtain ⟨r, _, hr_pos, _, hg_bounds⟩ := gauge_upper_lower_bounds hΩs h0
  have hF_le : ∀ z, |F z| ≤ (1 / (2 * r ^ 2)) * ‖z‖ ^ 2 := fun z ↦ by
    have hg0 : 0 ≤ gauge Ωs z := gauge_nonneg z
    have hgle : gauge Ωs z ≤ ‖z‖ / r := (hg_bounds z).2
    rw [abs_of_nonneg (by positivity : 0 ≤ F z)]
    calc (1 / 2 : ℝ) * gauge Ωs z ^ 2 ≤ (1 / 2 : ℝ) * (‖z‖ / r) ^ 2 := by gcongr
      _ = (1 / (2 * r ^ 2)) * ‖z‖ ^ 2 := by ring
  have hd0 : HasFDerivAt F (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    have hden : 0 < 1 / (2 * r ^ 2) + 1 := by positivity
    filter_upwards [Metric.ball_mem_nhds 0 (div_pos hε hden)] with z hz
    rw [mem_ball_zero_iff] at hz
    simp only [zero_add, show F 0 = 0 by simp [F, gauge_zero], sub_zero, zero_apply,
      Real.norm_eq_abs]
    calc |F z| ≤ ((1 / (2 * r ^ 2)) * ‖z‖) * ‖z‖ := by linarith [hF_le z]
      _ ≤ ε * ‖z‖ := mul_le_mul_of_nonneg_right
          (by have h1 := (lt_div_iff₀ hden).mp hz; nlinarith [norm_nonneg z]) (norm_nonneg z)
  have hcd_compl : ContDiffOn ℝ 1 F ({0}ᶜ) :=
    contDiffOn_const.mul ((contDiffOn_gauge_compl_zero_of_origin_mem hΩs h0).pow 2)
  have hdiff : Differentiable ℝ F := fun z ↦ by
    rcases eq_or_ne z 0 with rfl | hz
    · exact hd0.differentiableAt
    · exact (hcd_compl.contDiffAt
        (isOpen_compl_singleton.mem_nhds hz)).differentiableAt one_ne_zero
  refine contDiff_one_iff_fderiv.mpr ⟨hdiff, continuous_iff_continuousAt.mpr fun z ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · rw [ContinuousAt, hd0.fderiv, Metric.tendsto_nhds]
    have hsph_sub : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ {0}ᶜ := fun u hu h0 ↦ by
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hu; exact zero_ne_one hu
    obtain ⟨M, hM⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_bound_of_continuousOn
        ((hcd_compl.continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl).mono hsph_sub)
    let C := max M 0
    have hbd : ∀ w, ‖fderiv ℝ F w‖ ≤ C * ‖w‖ := fun w ↦ by
      rcases eq_or_ne w 0 with rfl | hw
      · simp [hd0.fderiv]
      · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
        have hu_sph : ‖w‖⁻¹ • w ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw.le),
            inv_mul_cancel₀ hnw.ne']
        nth_rw 1 [show w = ‖w‖ • (‖w‖⁻¹ • w) by rw [smul_smul, mul_inv_cancel₀ hnw.ne', one_smul]]
        rw [fderiv_half_gauge_sq_smul hdiff hnw, norm_smul, Real.norm_of_nonneg hnw.le, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM _ hu_sph).trans (le_max_left _ _)) hnw.le
    intro ε hε
    have hC1_pos : 0 < C + 1 := by have : 0 ≤ C := le_max_right _ _; positivity
    filter_upwards [Metric.ball_mem_nhds 0 (div_pos hε hC1_pos)] with w hw
    rw [mem_ball_zero_iff] at hw; rw [dist_zero_right]
    calc ‖fderiv ℝ F w‖ ≤ C * ‖w‖ := hbd w
      _ < (C + 1) * (ε / (C + 1)) := by have : 0 ≤ C := le_max_right _ _; nlinarith [norm_nonneg w]
      _ = ε := mul_div_cancel₀ ε hC1_pos.ne'
  · exact (hcd_compl.continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl).continuousAt
      (isOpen_compl_singleton.mem_nhds hz)

/-- Boundary and ray gradient formulas for `F(z) = (1/2) * gauge Ωs z ^ 2` at `ξ ∈ frontier Ωs`
and `t > 0`. -/
theorem gradient_half_gauge_sq_mem_frontier_of_origin_mem {hn : 0 < n}
    {Ωs : Set (EuclideanSpace ℝ (Fin n))} (hΩs : IsUniformlyConvexC11Domain hn Ωs)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ωs) :
    (∀ ξ ∈ frontier Ωs,
      ∇ (fun z ↦ (1 / 2 : ℝ) * gauge Ωs z ^ 2) ξ =
        (⟪ξ, c1OutwardNormal hn Ωs ξ⟫_ℝ)⁻¹ • c1OutwardNormal hn Ωs ξ) ∧
    (∀ ξ ∈ frontier Ωs, ∀ t : ℝ, 0 < t →
      ∇ (fun z ↦ (1 / 2 : ℝ) * gauge Ωs z ^ 2) (t • ξ) =
        t • ((⟪ξ, c1OutwardNormal hn Ωs ξ⟫_ℝ)⁻¹ • c1OutwardNormal hn Ωs ξ)) := by
  have h11 : IsC11Domain hn Ωs := ((isUniformlyConvexC11Domain_iff hn Ωs).mp hΩs).1
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (1 / 2 : ℝ) * gauge Ωs z ^ 2
  have hF_diff : Differentiable ℝ F :=
    (contDiff_half_gauge_sq_of_origin_mem hΩs h0).differentiable one_ne_zero
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior Ωs := by rwa [h11.isOpen.interior_eq]
  have hhom_grad : ∀ (t : ℝ), 0 < t → ∀ w : EuclideanSpace ℝ (Fin n),
      ∇ F (t • w) = t • ∇ F w := fun t ht w ↦ by
    rw [gradient, gradient, fderiv_half_gauge_sq_smul hF_diff ht w, map_smul]
  have hbdry : ∀ ξ ∈ frontier Ωs,
      ∇ F ξ = (⟪ξ, c1OutwardNormal hn Ωs ξ⟫_ℝ)⁻¹ •
        c1OutwardNormal hn Ωs ξ := fun ξ hξ ↦ by
    have hC1 := h11.isC1Domain
    have hν_n : ‖c1OutwardNormal hn Ωs ξ‖ = 1 := norm_c1OutwardNormal hC1 hξ
    have horth : ∀ τ, ⟪τ, c1OutwardNormal hn Ωs ξ⟫_ℝ = 0 →
        ⟪∇ F ξ, τ⟫_ℝ = 0 := fun τ hτ ↦ by
      obtain ⟨γ, hγ0, hγd, hγf⟩ := exists_c1_boundary_curve hC1 hξ hτ
      have hf0 : HasFDerivAt F (fderiv ℝ F ξ) (γ 0) := by
        rw [hγ0]; exact (hF_diff ξ).hasFDerivAt
      have hcomp : HasDerivAt (F ∘ γ) ⟪∇ F ξ, τ⟫_ℝ 0 :=
        (hf0.comp_hasDerivAt 0 hγd).congr_deriv (by rw [← inner_gradient_left])
      have hev : (F ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 / 2 : ℝ) := hγf.mono fun s hs ↦ by
        have hg1 : gauge Ωs (γ s) = 1 :=
          (gauge_eq_one_iff_mem_frontier hΩs.convex (mem_interior_iff_mem_nhds.mp h0_int)).mpr hs
        dsimp only [Function.comp_def, F]; rw [hg1]; ring
      exact (hcomp.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const 0 (1 / 2))
    let w := ∇ F ξ - ⟪∇ F ξ, c1OutwardNormal hn Ωs ξ⟫_ℝ • c1OutwardNormal hn Ωs ξ
    have hw_orth : ⟪w, c1OutwardNormal hn Ωs ξ⟫_ℝ = 0 := by
      simp only [w, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_n]; ring
    have hw0 : w = 0 := inner_self_eq_zero.mp <| by
      have h1 := horth w hw_orth
      have hcomm : ⟪c1OutwardNormal hn Ωs ξ, w⟫_ℝ = 0 := by rwa [real_inner_comm]
      calc ⟪w, w⟫_ℝ = ⟪∇ F ξ, w⟫_ℝ -
            ⟪∇ F ξ, c1OutwardNormal hn Ωs ξ⟫_ℝ * ⟪c1OutwardNormal hn Ωs ξ, w⟫_ℝ := by
              simp only [w]; rw [inner_sub_left, real_inner_smul_left]
        _ = 0 := by rw [h1, hcomm]; ring
    have hg_col : ∇ F ξ =
        ⟪∇ F ξ, c1OutwardNormal hn Ωs ξ⟫_ℝ • c1OutwardNormal hn Ωs ξ := sub_eq_zero.mp hw0
    have hgξ1 : gauge Ωs ξ = 1 :=
      (gauge_eq_one_iff_mem_frontier hΩs.convex (mem_interior_iff_mem_nhds.mp h0_int)).mpr hξ
    have heuler : ⟪∇ F ξ, ξ⟫_ℝ = 1 := by
      have hd1 : HasFDerivAt F (fderiv ℝ F ξ) ((1 : ℝ) • ξ) := by
        simpa using (hF_diff ξ).hasFDerivAt
      have hcomp : HasDerivAt (F ∘ fun s : ℝ ↦ s • ξ) ⟪∇ F ξ, ξ⟫_ℝ 1 :=
        (hd1.comp_hasDerivAt 1 (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const ξ)).congr_deriv
          (by rw [← inner_gradient_left])
      have hev : (F ∘ fun s : ℝ ↦ s • ξ) =ᶠ[𝓝 (1 : ℝ)] fun s ↦ (1 / 2 : ℝ) * s ^ 2 := by
        filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs
        dsimp only [Function.comp_def, F]
        rw [gauge_smul_of_nonneg hs.le, smul_eq_mul, hgξ1, mul_one]
      exact (hcomp.congr_of_eventuallyEq hev.symm).unique
        (((hasDerivAt_pow 2 (1 : ℝ)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring))
    have hcomm_ξ : ⟪c1OutwardNormal hn Ωs ξ, ξ⟫_ℝ = ⟪ξ, c1OutwardNormal hn Ωs ξ⟫_ℝ :=
      real_inner_comm _ _
    rw [hg_col, real_inner_smul_left, hcomm_ξ] at heuler
    rwa [eq_inv_of_mul_eq_one_left heuler] at hg_col
  exact ⟨hbdry, fun ξ hξ t ht ↦ by rw [hhom_grad t ht ξ, hbdry ξ hξ]⟩

private lemma lipschitzOnWith_inv_smul_of_lb {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} {d : E → ℝ} {v : E → F}
    {Kd Kv : ℝ≥0} {d₀ Mv : ℝ} (hd₀ : 0 < d₀) (hMv : 0 ≤ Mv)
    (hd_lb : ∀ x ∈ s, d₀ ≤ d x) (hv_bd : ∀ x ∈ s, ‖v x‖ ≤ Mv)
    (hd_lip : LipschitzOnWith Kd d s) (hv_lip : LipschitzOnWith Kv v s) :
    LipschitzOnWith (d₀⁻¹ ^ 2 * (Kd : ℝ) * Mv + d₀⁻¹ * (Kv : ℝ)).toNNReal
      (fun x ↦ (d x)⁻¹ • v x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hsplit : (d x)⁻¹ • v x - (d y)⁻¹ • v y =
      ((d x)⁻¹ - (d y)⁻¹) • v x + (d y)⁻¹ • (v x - v y) := by rw [sub_smul, smul_sub]; abel
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, hsplit]
  have hdx := hd_lb x hx; have hdy := hd_lb y hy
  have hdx_pos : 0 < d x := lt_of_lt_of_le hd₀ hdx
  have hdy_pos : 0 < d y := lt_of_lt_of_le hd₀ hdy
  have hinv_eq : (d x)⁻¹ - (d y)⁻¹ = (d y - d x) / (d x * d y) := by
    field_simp [hdx_pos.ne', hdy_pos.ne']
  have hinv : |(d x)⁻¹ - (d y)⁻¹| ≤ d₀⁻¹ ^ 2 * (Kd : ℝ) * dist x y := by
    rw [hinv_eq, abs_div, abs_of_pos (mul_pos hdx_pos hdy_pos), div_eq_mul_inv]
    have h1 : |d y - d x| ≤ (Kd : ℝ) * dist x y := by
      rw [← Real.dist_eq, dist_comm]; exact hd_lip.dist_le_mul x hx y hy
    have h2 : (d x * d y)⁻¹ ≤ d₀⁻¹ ^ 2 := by
      rw [sq, ← mul_inv]
      exact inv_anti₀ (mul_pos hd₀ hd₀) (mul_le_mul hdx hdy hd₀.le hdx_pos.le)
    exact (mul_le_mul h1 h2 (inv_nonneg.mpr (mul_pos hdx_pos hdy_pos).le) (by positivity)).trans_eq
      (by ring)
  have ht1 : ‖((d x)⁻¹ - (d y)⁻¹) • v x‖ ≤ d₀⁻¹ ^ 2 * (Kd : ℝ) * Mv * dist x y := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hinv (hv_bd x hx) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have ht2 : ‖(d y)⁻¹ • (v x - v y)‖ ≤ d₀⁻¹ * (Kv : ℝ) * dist x y := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdy_pos.le)]
    have hvl : ‖v x - v y‖ ≤ (Kv : ℝ) * dist x y := by
      rw [← dist_eq_norm]; exact hv_lip.dist_le_mul x hx y hy
    exact (mul_le_mul (inv_anti₀ hd₀ hdy) hvl (norm_nonneg _)
      (inv_nonneg.mpr hd₀.le)).trans_eq (by ring)
  exact (norm_add_le _ _).trans (by linarith)

/-- Global Lipschitz continuity of `∇ F` on `ℝⁿ` for `F(z) = (1/2) * gauge Ωs z ^ 2`
when `Ωs` is a uniformly convex `C^{1,1}` domain containing `0`. -/
theorem exists_lipschitzWith_gradient_half_gauge_sq_of_origin_mem {hn : 0 < n}
    {Ωs : Set (EuclideanSpace ℝ (Fin n))} (hΩs : IsUniformlyConvexC11Domain hn Ωs)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ωs) :
    ∃ K : ℝ≥0, LipschitzWith K (∇ (fun z ↦ (1 / 2 : ℝ) * gauge Ωs z ^ 2)) := by
  have h11 : IsC11Domain hn Ωs := ((isUniformlyConvexC11Domain_iff hn Ωs).mp hΩs).1
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (1 / 2 : ℝ) * gauge Ωs z ^ 2
  have hF_diff : Differentiable ℝ F :=
    (contDiff_half_gauge_sq_of_origin_mem hΩs h0).differentiable one_ne_zero
  obtain ⟨r, R, hr_pos, hrR, _, _, hbounds⟩ := radial_transversality_bounds hΩs h0
  have hR_pos : 0 < R := lt_of_lt_of_le hr_pos hrR
  obtain ⟨_, hray⟩ := gradient_half_gauge_sq_mem_frontier_of_origin_mem hΩs h0
  obtain ⟨Kν, hKν⟩ := exists_lipschitzOnWith_c1OutwardNormal h11
  have hC1 := h11.isC1Domain
  let A := fun ξ ↦ (⟪ξ, c1OutwardNormal hn Ωs ξ⟫_ℝ)⁻¹ • c1OutwardNormal hn Ωs ξ
  have hA_bd : ∀ ξ ∈ frontier Ωs, ‖A ξ‖ ≤ r⁻¹ := fun ξ hξ ↦ by
    have htr : r ≤ ⟪ξ, c1OutwardNormal hn Ωs ξ⟫_ℝ := (hbounds ξ hξ).1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (lt_of_lt_of_le hr_pos htr).le),
      norm_c1OutwardNormal hC1 hξ, mul_one]
    exact inv_anti₀ hr_pos htr
  have hd_lip : LipschitzOnWith (1 + R * (Kν : ℝ)).toNNReal
      (fun ξ ↦ ⟪ξ, c1OutwardNormal hn Ωs ξ⟫_ℝ) (frontier Ωs) :=
    LipschitzOnWith.of_dist_le_mul fun ξ₁ hξ₁ ξ₂ hξ₂ ↦ by
      have hdiff_in : ⟪ξ₁, c1OutwardNormal hn Ωs ξ₁⟫_ℝ - ⟪ξ₂, c1OutwardNormal hn Ωs ξ₂⟫_ℝ =
          ⟪ξ₁ - ξ₂, c1OutwardNormal hn Ωs ξ₁⟫_ℝ +
            ⟪ξ₂, c1OutwardNormal hn Ωs ξ₁ - c1OutwardNormal hn Ωs ξ₂⟫_ℝ := by
        rw [inner_sub_left, inner_sub_right]; ring
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, hdiff_in]
      have h1 : |⟪ξ₁ - ξ₂, c1OutwardNormal hn Ωs ξ₁⟫_ℝ| ≤ dist ξ₁ ξ₂ :=
        (abs_real_inner_le_norm _ _).trans_eq
          (by rw [norm_c1OutwardNormal hC1 hξ₁, mul_one, dist_eq_norm])
      have hν_d : ‖c1OutwardNormal hn Ωs ξ₁ - c1OutwardNormal hn Ωs ξ₂‖ ≤
          (Kν : ℝ) * dist ξ₁ ξ₂ := by
        rw [← dist_eq_norm]; exact hKν.dist_le_mul ξ₁ hξ₁ ξ₂ hξ₂
      have h2 : |⟪ξ₂, c1OutwardNormal hn Ωs ξ₁ - c1OutwardNormal hn Ωs ξ₂⟫_ℝ| ≤
          R * ((Kν : ℝ) * dist ξ₁ ξ₂) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hbounds ξ₂ hξ₂).2 hν_d (norm_nonneg _) hR_pos.le)
      exact (abs_add_le _ _).trans (by linarith)
  obtain ⟨KA, hA_lip⟩ : ∃ KA : ℝ≥0, LipschitzOnWith KA A (frontier Ωs) :=
    ⟨_, lipschitzOnWith_inv_smul_of_lb hr_pos zero_le_one (fun ξ hξ ↦ (hbounds ξ hξ).1)
      (fun ξ hξ ↦ (norm_c1OutwardNormal hC1 hξ).le) hd_lip hKν⟩
  have habs : Absorbent ℝ Ωs := absorbent_nhds_zero (h11.isOpen.mem_nhds h0)
  obtain ⟨r₁, R₁, hr₁_pos, hr₁R₁, hg_bd1⟩ := gauge_upper_lower_bounds hΩs h0
  have hg_lip : LipschitzWith (1 / r₁).toNNReal (gauge Ωs) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm, abs_le]
      have hsub : ∀ u v, gauge Ωs u ≤ gauge Ωs v + (1 / r₁) * ‖u - v‖ := fun u v ↦
        calc gauge Ωs u = gauge Ωs ((u - v) + v) := by rw [sub_add_cancel]
          _ ≤ gauge Ωs (u - v) + gauge Ωs v := gauge_add_le hΩs.convex habs _ _
          _ ≤ ‖u - v‖ / r₁ + gauge Ωs v := by linarith [(hg_bd1 (u - v)).2]
          _ = gauge Ωs v + (1 / r₁) * ‖u - v‖ := by ring
      have h1 := hsub x y; have h2 := hsub y x; rw [norm_sub_rev] at h2
      exact ⟨by linarith, by linarith⟩
  let Ann : Set (EuclideanSpace ℝ (Fin n)) := {z | (1 / 2 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le hr₁_pos hr₁R₁
  let g_min : ℝ := 1 / (2 * R₁)
  have hg_min_pos : 0 < g_min := by positivity
  have hg_Ann_lb : ∀ z ∈ Ann, g_min ≤ gauge Ωs z := fun z hz ↦
    (by dsimp only [g_min]; ring : g_min = (1 / 2 : ℝ) / R₁).trans_le <|
      (div_le_div_of_nonneg_right hz.1 hR₁_pos.le).trans (hg_bd1 z).1
  have hg_Ann_ub : ∀ z ∈ Ann, gauge Ωs z ≤ 1 / r₁ := fun z hz ↦
    (hg_bd1 z).2.trans (div_le_div_of_nonneg_right hz.2 hr₁_pos.le)
  let πΩ := fun z ↦ (gauge Ωs z)⁻¹ • z
  have hπΩ_maps : MapsTo πΩ Ann (frontier Ωs) := fun z hz ↦ by
    have hgz_pos : 0 < gauge Ωs z := lt_of_lt_of_le hg_min_pos (hg_Ann_lb z hz)
    have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior Ωs := by rwa [h11.isOpen.interior_eq]
    refine (gauge_eq_one_iff_mem_frontier hΩs.convex (mem_interior_iff_mem_nhds.mp h0_int)).mp ?_
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hgz_pos.le), smul_eq_mul, inv_mul_cancel₀ hgz_pos.ne']
  obtain ⟨Kπ, hπΩ_lip⟩ : ∃ Kπ : ℝ≥0, LipschitzOnWith Kπ πΩ Ann :=
    ⟨_, lipschitzOnWith_inv_smul_of_lb hg_min_pos zero_le_one hg_Ann_lb (fun _ hz ↦ hz.2)
      hg_lip.lipschitzOnWith LipschitzWith.id.lipschitzOnWith⟩
  have hgrad_Ann_eq : ∀ z ∈ Ann, ∇ F z = gauge Ωs z • A (πΩ z) := fun z hz ↦ by
    have hgz_pos : 0 < gauge Ωs z := lt_of_lt_of_le hg_min_pos (hg_Ann_lb z hz)
    nth_rw 1 [show z = gauge Ωs z • πΩ z by
      dsimp only [πΩ]; rw [smul_smul, mul_inv_cancel₀ hgz_pos.ne', one_smul]]
    exact hray (πΩ z) (hπΩ_maps hz) (gauge Ωs z) hgz_pos
  have hAπ_lip : LipschitzOnWith (KA * Kπ) (A ∘ πΩ) Ann := hA_lip.comp hπΩ_lip hπΩ_maps
  let KAnn_real : ℝ := (1 / r₁) * r⁻¹ + (1 / r₁) * ((KA * Kπ : ℝ≥0) : ℝ)
  have hKAnn_nonneg : 0 ≤ KAnn_real := by dsimp only [KAnn_real]; positivity
  have hgrad_Ann_lip : LipschitzOnWith KAnn_real.toNNReal (∇ F) Ann :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [Real.coe_toNNReal _ hKAnn_nonneg, hgrad_Ann_eq x hx, hgrad_Ann_eq y hy, dist_eq_norm,
        show gauge Ωs x • A (πΩ x) - gauge Ωs y • A (πΩ y) =
          (gauge Ωs x - gauge Ωs y) • A (πΩ x) + gauge Ωs y • (A (πΩ x) - A (πΩ y)) by
          rw [sub_smul, smul_sub]; abel]
      have ht1 : ‖(gauge Ωs x - gauge Ωs y) • A (πΩ x)‖ ≤ (1 / r₁) * r⁻¹ * dist x y := by
        rw [norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
        have h1 := hg_lip.dist_le_mul x y; rw [Real.coe_toNNReal _ (by positivity)] at h1
        exact (mul_le_mul h1 (hA_bd _ (hπΩ_maps hx)) (norm_nonneg _) (by positivity)).trans_eq
          (by ring)
      have ht2 : ‖gauge Ωs y • (A (πΩ x) - A (πΩ y))‖ ≤
          (1 / r₁) * ((KA * Kπ : ℝ≥0) : ℝ) * dist x y := by
        rw [norm_smul, Real.norm_of_nonneg (gauge_nonneg y)]
        have hlip_xy : ‖A (πΩ x) - A (πΩ y)‖ ≤ ((KA * Kπ : ℝ≥0) : ℝ) * dist x y := by
          rw [← dist_eq_norm]; exact hAπ_lip.dist_le_mul x hx y hy
        exact (mul_le_mul (hg_Ann_ub y hy) hlip_xy (norm_nonneg _) (by positivity)).trans_eq
          (by ring)
      exact (norm_add_le _ _).trans (by dsimp only [KAnn_real]; linarith)
  have hhom_grad : ∀ (t : ℝ), 0 < t → ∀ w : EuclideanSpace ℝ (Fin n),
      ∇ F (t • w) = t • ∇ F w := fun t ht w ↦ by
    rw [gradient, gradient, fderiv_half_gauge_sq_smul hF_diff ht w, map_smul]
  have hgrad0 : ∇ F 0 = 0 := by
    have h2 := hhom_grad 2 two_pos 0; simp only [smul_zero] at h2
    ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h2
    simp only [PiLp.smul_apply, smul_eq_mul] at hi; simp [show (∇ F 0) i = 0 by linarith]
  have hgrad_bd : ∀ z, ‖∇ F z‖ ≤ (1 / r₁ * r⁻¹) * ‖z‖ := fun z ↦ by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [hgrad0]
    · obtain ⟨t, ξ, ht, hξ, rfl, ht_eq⟩ := exists_ray_hit_frontier hΩs h0 hz
      rw [hray ξ hξ t ht, norm_smul, Real.norm_of_nonneg ht.le]
      exact (mul_le_mul (ht_eq.trans_le (hg_bd1 (t • ξ)).2) (hA_bd ξ hξ)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
  let K_glob : ℝ := max (4 * (1 / r₁ * r⁻¹)) KAnn_real
  have hKg_nonneg : 0 ≤ K_glob := le_max_of_le_right hKAnn_nonneg
  refine ⟨K_glob.toNNReal, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.coe_toNNReal _ hKg_nonneg]
  set M := max ‖x‖ ‖y‖
  rcases (le_max_of_le_left (norm_nonneg x) : 0 ≤ M).eq_or_lt with hM0 | hM_pos
  · have hx0 : x = 0 := norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hM0.symm.le)
      (norm_nonneg x))
    have hy0 : y = 0 := norm_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hM0.symm.le)
      (norm_nonneg y))
    subst hx0 hy0; simp
  · by_cases hfar : M / 2 ≤ dist x y
    · rw [dist_eq_norm]
      calc ‖∇ F x - ∇ F y‖ ≤ ‖∇ F x‖ + ‖∇ F y‖ := norm_sub_le _ _
        _ ≤ 4 * (1 / r₁ * r⁻¹) * dist x y := by
            have : 0 ≤ 1 / r₁ * r⁻¹ := by positivity
            nlinarith [hgrad_bd x, hgrad_bd y, le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖]
        _ ≤ K_glob * dist x y := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
    · push Not at hfar
      have hM_ne : M ≠ 0 := hM_pos.ne'
      have h_mem_Ann : ∀ u, ‖u‖ ≤ M → M - dist x y ≤ ‖u‖ → M⁻¹ • u ∈ Ann := fun u hu1 hu2 ↦ by
        refine ⟨?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
          calc (1 / 2 : ℝ) = M⁻¹ * (M / 2) := by field_simp [hM_ne]
            _ ≤ M⁻¹ * ‖u‖ := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hM_pos.le)
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
          exact (inv_mul_le_one₀ hM_pos).mpr hu1
      have hx_Ann : M⁻¹ • x ∈ Ann := h_mem_Ann x (le_max_left _ _) (by
        rcases max_choice ‖x‖ ‖y‖ with hMx | hMy
        · linarith [dist_nonneg (x := x) (y := y)]
        · have hd : dist x y = ‖y - x‖ := by rw [dist_comm, dist_eq_norm]
          linarith [norm_sub_norm_le y x])
      have hy_Ann : M⁻¹ • y ∈ Ann := h_mem_Ann y (le_max_right _ _) (by
        rcases max_choice ‖x‖ ‖y‖ with hMx | hMy
        · linarith [norm_sub_norm_le x y, dist_eq_norm x y]
        · linarith [dist_nonneg (x := x) (y := y)])
      have hx_eq : x = M • (M⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hM_ne, one_smul]
      have hy_eq : y = M • (M⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ hM_ne, one_smul]
      calc dist (∇ F x) (∇ F y)
          = M * dist (∇ F (M⁻¹ • x)) (∇ F (M⁻¹ • y)) := by
              nth_rw 1 [hx_eq, hy_eq]
              rw [dist_eq_norm, hhom_grad M hM_pos, hhom_grad M hM_pos, ← smul_sub, norm_smul,
                Real.norm_of_nonneg hM_pos.le, dist_eq_norm]
        _ ≤ M * (KAnn_real * dist (M⁻¹ • x) (M⁻¹ • y)) := by
              refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
              have h := hgrad_Ann_lip.dist_le_mul _ hx_Ann _ hy_Ann
              rwa [Real.coe_toNNReal _ hKAnn_nonneg] at h
        _ = KAnn_real * dist x y := by
              rw [dist_eq_norm, ← smul_sub, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le), ← dist_eq_norm]
              field_simp [hM_ne]; ring
        _ ≤ K_glob * dist x y := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

end MinkowskiGaugeRegularity

/-! ### Section 3: Null positive cones and a.e. Hessian coercivity of `gauge ^ 2` -/

section HessianCoercivity

variable {n : ℕ}

/-- The positive cone `{0} ∪ {t • ξ | 0 < t, ξ ∈ N}` over a `μHE[n - 1]`-null subset
`N ⊆ frontier Ωs` of a bounded `C^{1,1}` domain `Ωs ⊆ ℝⁿ` (`n ≥ 1`) has Lebesgue measure zero. -/
theorem volume_posCone_eq_zero_of_hausdorff_null {hn : 0 < n}
    {Ωs N : Set (EuclideanSpace ℝ (Fin n))} (h11 : IsC11Domain hn Ωs)
    (hN_sub : N ⊆ frontier Ωs) (hN_null : μHE[n - 1] N = 0) :
    volume ({0} ∪ {z : EuclideanSpace ℝ (Fin n) |
      ∃ t > (0 : ℝ), ∃ ξ ∈ N, z = t • ξ}) = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦
      zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h)⟩
  have hloc : ∀ p ∈ frontier Ωs, ∃ (Up : Set (EuclideanSpace ℝ (Fin n)))
      (Vp : Set (EuclideanSpace ℝ (Fin (n - 1))))
      (Xp : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n))
      (Φp : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - 1))) (Kp : ℝ≥0) (Mp : ℝ),
      IsOpen Up ∧ p ∈ Up ∧ LipschitzOnWith Kp Φp Up ∧ LipschitzOnWith Kp Xp Vp ∧
      (∀ y' ∈ Vp, ‖Xp y'‖ ≤ Mp) ∧ ∀ z ∈ Up ∩ frontier Ωs, Φp z ∈ Vp ∧ Xp (Φp z) = z :=
    fun p hp ↦ by
      obtain ⟨Up, Vp, Xp, Φp, Kp, Mp, hUp, hpU, _, _, _, _, hΦl, hXl, hM, hinv, _, _⟩ :=
        exists_local_c11_slice_chart h11 hp
      exact ⟨Up, Vp, Xp, Φp, Kp, Mp, hUp, hpU, hΦl, hXl, hM, hinv⟩
  choose! Up Vp Xp Φp Kp Mp hUp_open hp_Up hΦp_lip hXp_lip hXp_bd hinv using hloc
  obtain ⟨F, hF_sub, hF_fin, hF_cover⟩ :=
    h11.isC1Domain.isCompact_frontier.elim_finite_subcover_image
      (fun p hp ↦ hUp_open p hp) fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, hp_Up x hx⟩
  refine measure_union_null (measure_singleton 0) ?_
  let S := fun (p : EuclideanSpace ℝ (Fin n)) (j : ℕ) ↦
    Icc (((j : ℝ) + 1)⁻¹) ((j : ℝ) + 1) ×ˢ ((Φp p '' (N ∩ Up p)) ∩ Vp p)
  let g := fun (p : EuclideanSpace ℝ (Fin n)) (q : ℝ × EuclideanSpace ℝ (Fin (n - 1))) ↦
    q.1 • Xp p q.2
  have hsub : {z : EuclideanSpace ℝ (Fin n) | ∃ t > (0 : ℝ), ∃ ξ ∈ N, z = t • ξ} ⊆
      ⋃ p ∈ F, ⋃ j : ℕ, g p '' S p j := by
    rintro _ ⟨t, ht, ξ, hξN, rfl⟩
    have hξ_fr : ξ ∈ frontier Ωs := hN_sub hξN
    obtain ⟨p, hpF, hξ_Up⟩ := mem_iUnion₂.mp (hF_cover hξ_fr)
    obtain ⟨j, hj1⟩ := exists_nat_gt (max t t⁻¹)
    have ht_ub : t ≤ (j : ℝ) + 1 := (le_max_left _ _).trans (hj1.le.trans (by linarith))
    have ht_lb : ((j : ℝ) + 1)⁻¹ ≤ t := (inv_le_comm₀ (by positivity) ht).mpr
      ((le_max_right _ _).trans (hj1.le.trans (by linarith)))
    obtain ⟨hΦ_Vp, hXΦ⟩ := hinv p (hF_sub hpF) ξ ⟨hξ_Up, hξ_fr⟩
    refine mem_iUnion₂.mpr ⟨p, hpF, mem_iUnion.mpr ⟨j, ⟨t, Φp p ξ⟩, ?_, ?_⟩⟩
    · exact ⟨⟨ht_lb, ht_ub⟩, ⟨ξ, ⟨hξN, hξ_Up⟩, rfl⟩, hΦ_Vp⟩
    · dsimp only [g]; rw [hXΦ]
  refine measure_mono_null hsub ((measure_biUnion_null_iff hF_fin.countable).mpr fun p hpF ↦
    measure_iUnion_null_iff.mpr fun j ↦ ?_)
  have hp := hF_sub hpF
  have hBN_HE : μHE[n - 1] (Φp p '' (N ∩ Up p)) = 0 := by
    have hNUp : μHE[n - 1] (N ∩ Up p) = 0 := measure_mono_null inter_subset_left hN_null
    have hsub_lip : LipschitzOnWith (Kp p) (Φp p) (N ∩ Up p) :=
      (hΦp_lip p hp).mono inter_subset_right
    have hle := hsub_lip.euclideanHausdorffMeasure_image_le (n - 1)
    rw [hNUp, mul_zero] at hle; exact nonpos_iff_eq_zero.mp hle
  have hBN_vol : (volume : Measure (EuclideanSpace ℝ (Fin (n - 1))))
      ((Φp p '' (N ∩ Up p)) ∩ Vp p) = 0 := by
    have hHE_vol : (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin (n - 1)))) = volume := by
      simpa [finrank_euclideanSpace_fin] using
        (euclideanHausdorffMeasure_eq_volume (V := EuclideanSpace ℝ (Fin (n - 1))))
    exact measure_mono_null inter_subset_left (by rwa [← hHE_vol])
  have hprod_null : ((volume : Measure ℝ).prod
      (volume : Measure (EuclideanSpace ℝ (Fin (n - 1))))) (S p j) = 0 := by
    rw [Measure.prod_prod, hBN_vol, mul_zero]
  let Kg : ℝ := max (Mp p) 0 + ((j : ℝ) + 1) * (Kp p : ℝ)
  have hg_lip : LipschitzOnWith Kg.toNNReal (g p) (S p j) :=
    LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ by
      have hsplit : g p q₁ - g p q₂ =
          (q₁.1 - q₂.1) • Xp p q₁.2 + q₂.1 • (Xp p q₁.2 - Xp p q₂.2) := by
        dsimp only [g]; rw [sub_smul, smul_sub]; abel
      rw [Real.coe_toNNReal _ (by dsimp only [Kg]; positivity), dist_eq_norm, hsplit]
      have hd1 : |q₁.1 - q₂.1| ≤ dist q₁ q₂ := by
        rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
      have hd2 : dist q₁.2 q₂.2 ≤ dist q₁ q₂ := by rw [Prod.dist_eq]; exact le_max_right _ _
      have ht1 : ‖(q₁.1 - q₂.1) • Xp p q₁.2‖ ≤ max (Mp p) 0 * dist q₁ q₂ := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm (max (Mp p) 0)]
        exact mul_le_mul hd1 ((hXp_bd p hp q₁.2 hq₁.2.2).trans (le_max_left _ _))
          (norm_nonneg _) dist_nonneg
      have ht2 : ‖q₂.1 • (Xp p q₁.2 - Xp p q₂.2)‖ ≤
          ((j : ℝ) + 1) * (Kp p : ℝ) * dist q₁ q₂ := by
        rw [norm_smul, Real.norm_of_nonneg (le_trans (by positivity) hq₂.1.1)]
        have hX := (hXp_lip p hp).dist_le_mul q₁.2 hq₁.2.2 q₂.2 hq₂.2.2
        rw [dist_eq_norm] at hX
        exact (mul_le_mul hq₂.1.2 (hX.trans (mul_le_mul_of_nonneg_left hd2 (Kp p).coe_nonneg))
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      exact (norm_add_le _ _).trans (by dsimp only [Kg]; linarith)
  have hdim : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (n - 1))) ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]; omega
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ)
    (volume : Measure (EuclideanSpace ℝ (Fin (n - 1))))
  exact hg_lip.addHaar_image_eq_zero _ volume hdim hprod_null

/-- Almost-everywhere uniform Hessian lower bound for `F(z) = (1/2) * gauge Ωs z ^ 2` when `Ωs`
is a uniformly convex `C^{1,1}` domain containing `0`. -/
theorem ae_hessian_lower_bound_half_gauge_sq_of_origin_mem {hn : 0 < n}
    {Ωs : Set (EuclideanSpace ℝ (Fin n))} (hΩs : IsUniformlyConvexC11Domain hn Ωs)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ωs) :
    ∃ c > 0, ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ∀ v : EuclideanSpace ℝ (Fin n),
        c * ‖v‖ ^ 2 ≤
          ⟪fderiv ℝ (∇ (fun w ↦ (1 / 2 : ℝ) * gauge Ωs w ^ 2)) z v, v⟫_ℝ := by
  have h11 : IsC11Domain hn Ωs := ((isUniformlyConvexC11Domain_iff hn Ωs).mp hΩs).1
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ (1 / 2 : ℝ) * gauge Ωs w ^ 2
  have hF_diff : Differentiable ℝ F :=
    (contDiff_half_gauge_sq_of_origin_mem hΩs h0).differentiable one_ne_zero
  obtain ⟨r, R, hr_pos, hrR, _, _, hbounds⟩ := radial_transversality_bounds hΩs h0
  have hR_pos : 0 < R := lt_of_lt_of_le hr_pos hrR
  obtain ⟨hbdry, hray⟩ := gradient_half_gauge_sq_mem_frontier_of_origin_mem hΩs h0
  obtain ⟨κ, hκ, N, hN_sub, hN_null, hgood⟩ := hΩs.exists_secondOrder_boundary_geometry_ae
  let c : ℝ := min 1 (2 * κ / R) / (R ^ 2 + 1)
  refine ⟨c, div_pos (lt_min zero_lt_one (by positivity)) (by positivity), ?_⟩
  have hbad_null := volume_posCone_eq_zero_of_hausdorff_null h11 hN_sub hN_null
  filter_upwards [compl_mem_ae_iff.mpr hbad_null] with z hz_good v
  obtain ⟨t, ξ, ht, hξ_fr, rfl, _⟩ :=
    exists_ray_hit_frontier hΩs h0 (fun h ↦ hz_good (Or.inl h))
  obtain ⟨⟨V, x₀', X, _, hV, hx₀', hX_maps, hX_eq, hX_cd, _, hνX_diff, _, hinj, hrange⟩, hcurv⟩ :=
    hgood ξ ⟨hξ_fr, fun hξN ↦ hz_good (Or.inr ⟨t, ht, ξ, hξN, rfl⟩)⟩
  obtain ⟨Θ, hΘ_fn, hΘ_mem, hΘ_sub, hΘ_symm, _⟩ :=
    exists_local_cone_diffeo hΩs h0 hξ_fr zero_lt_one hV hx₀' hX_maps hX_eq hX_cd hinj hrange
  have hξ_tgt : ξ ∈ Θ.target := by
    have h1 := Θ.map_source hΘ_mem; rw [hΘ_fn] at h1; dsimp only at h1; rwa [one_smul, hX_eq] at h1
  have hΘ_symm_ξ : Θ.symm ξ = ((1 : ℝ), x₀') := by
    have h1 := Θ.left_inv hΘ_mem; rw [hΘ_fn] at h1; dsimp only at h1; rwa [one_smul, hX_eq] at h1
  have hd_X : DifferentiableAt ℝ X x₀' :=
    (hX_cd.contDiffAt (hV.mem_nhds hx₀')).differentiableAt one_ne_zero
  have htrans_ξ : 0 < ⟪ξ, c1OutwardNormal hn Ωs ξ⟫_ℝ := lt_of_lt_of_le hr_pos (hbounds ξ hξ_fr).1
  let AX : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n) :=
    fun y' ↦ (⟪X y', (c1OutwardNormal hn Ωs ∘ X) y'⟫_ℝ)⁻¹ • (c1OutwardNormal hn Ωs ∘ X) y'
  have hd_AX : DifferentiableAt ℝ AX x₀' := by
    have hne : ⟪X x₀', (c1OutwardNormal hn Ωs ∘ X) x₀'⟫_ℝ ≠ 0 := by
      dsimp only [Function.comp_def]; rw [hX_eq]; exact htrans_ξ.ne'
    exact ((hd_X.inner ℝ hνX_diff).inv hne).smul hνX_diff
  have hd_cone_grad : DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin (n - 1)) ↦ p.1 • AX p.2) ((1 : ℝ), x₀') :=
    (differentiableAt_fst (𝕜 := ℝ)).smul
      (hd_AX.comp ((1 : ℝ), x₀') (differentiableAt_snd (𝕜 := ℝ)))
  have hd_Θsymm : DifferentiableAt ℝ Θ.symm ξ :=
    (hΘ_symm.contDiffAt (Θ.open_target.mem_nhds hξ_tgt)).differentiableAt one_ne_zero
  have hd_grad_ξ : DifferentiableAt ℝ (∇ F) ξ := by
    have hd_comp : DifferentiableAt ℝ
        ((fun p : ℝ × EuclideanSpace ℝ (Fin (n - 1)) ↦ p.1 • AX p.2) ∘ Θ.symm) ξ := by
      refine DifferentiableAt.comp ξ ?_ hd_Θsymm; rw [hΘ_symm_ξ]; exact hd_cone_grad
    refine hd_comp.congr_of_eventuallyEq ?_
    filter_upwards [Θ.open_target.mem_nhds hξ_tgt] with w hw
    have hpS : Θ.symm w ∈ Ioi (0 : ℝ) ×ˢ V := hΘ_sub (Θ.map_target hw)
    nth_rw 1 [show w = (Θ.symm w).1 • X (Θ.symm w).2 by
      have h1 := Θ.right_inv hw; rw [hΘ_fn] at h1; exact h1.symm]
    exact hray (X (Θ.symm w).2) (hX_maps hpS.2) (Θ.symm w).1 hpS.1
  set H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ (∇ F) ξ
  have hhom_grad : ∀ (s : ℝ), 0 < s → ∀ w : EuclideanSpace ℝ (Fin n),
      ∇ F (s • w) = s • ∇ F w := fun s hs w ↦ by
    rw [gradient, gradient, fderiv_half_gauge_sq_smul hF_diff hs w, map_smul]
  have hfd_tξ : fderiv ℝ (∇ F) (t • ξ) = H := by
    let Lt : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      t⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
    have hLt_eq : Lt (t • ξ) = ξ := by
      dsimp only [Lt]; rw [smul_apply, ContinuousLinearMap.id_apply, inv_smul_smul₀ ht.ne']
    have hcomp : HasFDerivAt ((∇ F) ∘ Lt) (H.comp Lt) (t • ξ) := by
      refine HasFDerivAt.comp (t • ξ) ?_ Lt.hasFDerivAt; rw [hLt_eq]; exact hd_grad_ξ.hasFDerivAt
    have hd1 : HasFDerivAt (fun u ↦ t • ∇ F (Lt u)) (t • (H.comp Lt)) (t • ξ) :=
      hcomp.const_smul t
    have heq_fn : (fun u ↦ t • ∇ F (Lt u)) = ∇ F := by
      ext u i; have h := hhom_grad t ht (t⁻¹ • u)
      rw [smul_inv_smul₀ ht.ne'] at h; dsimp only [Lt]; simp [h]
    have hHL : t • (H.comp Lt) = H := by ext u; simp [Lt, smul_smul, mul_inv_cancel₀ ht.ne']
    rw [heq_fn, hHL] at hd1; exact hd1.fderiv
  rw [hfd_tξ]
  have hsymm : ∀ u w, ⟪H u, w⟫_ℝ = ⟪u, H w⟫_ℝ :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient
      (Eventually.of_forall fun y ↦ hF_diff y) hd_grad_ξ.hasFDerivAt
  have hHξ : H ξ = ∇ F ξ := by
    have hAt : HasFDerivAt (∇ F) H ((1 : ℝ) • ξ) := by simpa using hd_grad_ξ.hasFDerivAt
    have hd1 : HasDerivAt ((∇ F) ∘ fun s : ℝ ↦ s • ξ) (H ξ) 1 :=
      hAt.comp_hasDerivAt 1 (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const ξ)
    have hev : ((∇ F) ∘ fun s : ℝ ↦ s • ξ) =ᶠ[𝓝 (1 : ℝ)] fun s ↦ s • ∇ F ξ := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs; exact hhom_grad s hs ξ
    exact (hd1.congr_of_eventuallyEq hev.symm).unique
      (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const (∇ F ξ))
  set νξ := c1OutwardNormal hn Ωs ξ
  have hbdry_ξ : ∇ F ξ = (⟪ξ, νξ⟫_ℝ)⁻¹ • νξ := hbdry ξ hξ_fr
  have hd_ξν : r ≤ ⟪ξ, νξ⟫_ℝ ∧ ‖ξ‖ ≤ R := hbounds ξ hξ_fr
  have hξν_pos : 0 < ⟪ξ, νξ⟫_ℝ := lt_of_lt_of_le hr_pos hd_ξν.1
  have hξν_le_R : ⟪ξ, νξ⟫_ℝ ≤ R :=
    (real_inner_le_norm _ _).trans
      (by rw [norm_c1OutwardNormal h11.isC1Domain hξ_fr, mul_one]; exact hd_ξν.2)
  have hHξ_ξ : ⟪H ξ, ξ⟫_ℝ = 1 := by
    have hc : ⟪νξ, ξ⟫_ℝ = ⟪ξ, νξ⟫_ℝ := real_inner_comm _ _
    rw [hHξ, hbdry_ξ, real_inner_smul_left, hc, inv_mul_cancel₀ hξν_pos.ne']
  have hHξ_orth : ∀ τ, ⟪τ, νξ⟫_ℝ = 0 → ⟪H ξ, τ⟫_ℝ = 0 := fun τ hτ ↦ by
    have hc : ⟪νξ, τ⟫_ℝ = 0 := by rw [real_inner_comm]; exact hτ
    rw [hHξ, hbdry_ξ, real_inner_smul_left, hc, mul_zero]
  have hHτ_curv : ∀ τ, ⟪τ, νξ⟫_ℝ = 0 → (2 * κ / R) * ‖τ‖ ^ 2 ≤ ⟪H τ, τ⟫_ℝ := fun τ hτ ↦ by
    obtain ⟨γ, hγ_fr, hγ_hd, hγ_d2, hγ0, hγ'0, hγ_curv⟩ := hcurv τ hτ
    have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior Ωs := by rwa [h11.isOpen.interior_eq]
    have hev_first : (fun s : ℝ ↦ ⟪∇ F (γ s), deriv γ s⟫_ℝ) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      have hevF : (F ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 / 2 : ℝ) := hγ_fr.mono fun s hs ↦ by
        have hg1 : gauge Ωs (γ s) = 1 :=
          (gauge_eq_one_iff_mem_frontier hΩs.convex (mem_interior_iff_mem_nhds.mp h0_int)).mpr hs
        dsimp only [Function.comp_def, F]; rw [hg1]; ring
      have hd_Fγ : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (F ∘ γ) ⟪∇ F (γ s), deriv γ s⟫_ℝ s :=
        hγ_hd.mono fun s hs ↦
          ((hF_diff (γ s)).hasFDerivAt.comp_hasDerivAt s hs).congr_deriv
            (by rw [← inner_gradient_left])
      filter_upwards [hd_Fγ, hevF.deriv] with s hs hds
      change ⟪∇ F (γ s), deriv γ s⟫_ℝ = 0; linarith [hs.deriv, deriv_const s (1 / 2 : ℝ)]
    have hd_gγ : HasDerivAt ((∇ F) ∘ γ) (H τ) 0 := by
      have hAt : HasFDerivAt (∇ F) H (γ 0) := by rw [hγ0]; exact hd_grad_ξ.hasFDerivAt
      exact hAt.comp_hasDerivAt 0 (by rw [← hγ'0]; exact hγ_hd.self_of_nhds)
    have hd_prod : HasDerivAt (fun s : ℝ ↦ ⟪∇ F (γ s), deriv γ s⟫_ℝ)
        (⟪∇ F ξ, deriv (deriv γ) 0⟫_ℝ + ⟪H τ, τ⟫_ℝ) 0 := by
      have h1 := HasDerivAt.inner (𝕜 := ℝ) hd_gγ hγ_d2.hasDerivAt
      dsimp only [Function.comp_def] at h1; rwa [hγ0, hγ'0] at h1
    have hsum0 : ⟪∇ F ξ, deriv (deriv γ) 0⟫_ℝ + ⟪H τ, τ⟫_ℝ = 0 :=
      (hd_prod.congr_of_eventuallyEq hev_first.symm).unique (hasDerivAt_const 0 (0 : ℝ))
    have hHτ_eq : ⟪H τ, τ⟫_ℝ = (-⟪νξ, deriv (deriv γ) 0⟫_ℝ) / ⟪ξ, νξ⟫_ℝ := by
      have h1 : ⟪H τ, τ⟫_ℝ = -⟪∇ F ξ, deriv (deriv γ) 0⟫_ℝ := by linarith
      rw [h1, hbdry_ξ, real_inner_smul_left, div_eq_inv_mul, neg_mul_eq_mul_neg]
    rw [hHτ_eq]
    calc (2 * κ / R) * ‖τ‖ ^ 2 = (2 * κ * ‖τ‖ ^ 2) / R := by ring
      _ ≤ (-⟪νξ, deriv (deriv γ) 0⟫_ℝ) / R := div_le_div_of_nonneg_right hγ_curv hR_pos.le
      _ ≤ (-⟪νξ, deriv (deriv γ) 0⟫_ℝ) / ⟪ξ, νξ⟫_ℝ :=
          div_le_div_of_nonneg_left (le_trans (by positivity) hγ_curv) hξν_pos hξν_le_R
  let a := ⟪v, νξ⟫_ℝ / ⟪ξ, νξ⟫_ℝ
  let τ := v - a • ξ
  have hτ_orth : ⟪τ, νξ⟫_ℝ = 0 := by
    simp only [τ, a, inner_sub_left, real_inner_smul_left]; field_simp [hξν_pos.ne']; ring
  have hv_split : v = a • ξ + τ := by simp [τ]
  have hquad : ⟪H v, v⟫_ℝ = a ^ 2 * ⟪H ξ, ξ⟫_ℝ + ⟪H τ, τ⟫_ℝ := by
    conv_lhs => rw [hv_split]
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    have h1 : ⟪H ξ, τ⟫_ℝ = 0 := hHξ_orth τ hτ_orth
    have h2 : ⟪H τ, ξ⟫_ℝ = 0 := by rw [hsymm τ ξ, real_inner_comm]; exact h1
    rw [h1, h2]; ring
  have hm_pos : 0 < min 1 (2 * κ / R) := lt_min zero_lt_one (by positivity)
  have hquad_lb : min 1 (2 * κ / R) * (a ^ 2 + ‖τ‖ ^ 2) ≤ ⟪H v, v⟫_ℝ := by
    rw [hquad, hHξ_ξ, mul_one]
    have hm1 : min 1 (2 * κ / R) * a ^ 2 ≤ a ^ 2 := by
      nlinarith [min_le_left 1 (2 * κ / R), sq_nonneg a]
    have hm2 : min 1 (2 * κ / R) * ‖τ‖ ^ 2 ≤ (2 * κ / R) * ‖τ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    linarith [hHτ_curv τ hτ_orth]
  have hnorm_ub : ‖v‖ ^ 2 ≤ (R ^ 2 + 1) * (a ^ 2 + ‖τ‖ ^ 2) := by
    have hv_le : ‖v‖ ≤ R * |a| + ‖τ‖ := by
      rw [hv_split]
      calc ‖a • ξ + τ‖ ≤ ‖a • ξ‖ + ‖τ‖ := norm_add_le _ _
        _ = |a| * ‖ξ‖ + ‖τ‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ R * |a| + ‖τ‖ := by nlinarith [abs_nonneg a, hd_ξν.2]
    calc ‖v‖ ^ 2 ≤ (R * |a| + ‖τ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv_le 2
      _ ≤ (R ^ 2 + 1) * (a ^ 2 + ‖τ‖ ^ 2) := by nlinarith [sq_nonneg (|a| - R * ‖τ‖), sq_abs a]
  dsimp only [c]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < R ^ 2 + 1)]
  calc min 1 (2 * κ / R) * ‖v‖ ^ 2
      ≤ (min 1 (2 * κ / R) * (a ^ 2 + ‖τ‖ ^ 2)) * (R ^ 2 + 1) := by
        nlinarith [mul_le_mul_of_nonneg_left hnorm_ub hm_pos.le]
    _ ≤ ⟪H v, v⟫_ℝ * (R ^ 2 + 1) := mul_le_mul_of_nonneg_right hquad_lb (by positivity)

end HessianCoercivity

end TauCeti.PDE
