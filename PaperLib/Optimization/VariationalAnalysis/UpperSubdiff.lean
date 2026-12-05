/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularity
public import PaperLib.Optimization.VariationalAnalysis.SymmetricSubdifferential

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Subdifferential Regularity, Upper Subdifferentials, and Lower/Upper-$C^1$/$C^2$ Functions

This module develops subdifferential regularity (Rockafellar–Wets, Definitions 7.25 and 10.29,
Corollaries 8.11 and 10.33, Theorems 8.49, 9.13, and 10.54), upper Fréchet subdifferentials and
their integration with `VariationalAnalysis.upperSubdiff` and
`VariationalAnalysis.innerUpperSubdiff` from `SymmetricSubdifferential`, difference-quotient
`liminf`/`limsup` characterizations, and lower- and upper-$C^1$/$C^2$ regularity on real normed
and inner product spaces, all proved under standard Lean axioms.

## Main declarations

- **Subdifferential (lower) regularity**: `VariationalAnalysis.IsLowerSubdiffRegularAt`,
  `VariationalAnalysis.IsLowerSubdiffRegularAt.limitingSubdiff_eq_frechetSubdiff`,
  `VariationalAnalysis.IsLowerSubdiffRegularAt.innerLimitingSubdiff_eq_innerFrechetSubdiff`,
  `VariationalAnalysis.clarkeSubdiff_eq_limitingSubdiff_of_isLowerSubdiffRegularAt`,
  `VariationalAnalysis.clarkeGradSubdiff_eq_innerLimitingSubdiff_of_isLowerSubdiffRegularAt`,
  `VariationalAnalysis.clarkeGradSubdiff_eq_innerFrechetSubdiff_of_isLowerSubdiffRegularAt`,
  `VariationalAnalysis.isNormallyRegularAt_of_eventuallyEq_nhds`,
  `VariationalAnalysis.isLowerSubdiffRegularAt_of_convex_epigraph`,
  `VariationalAnalysis.isLowerSubdiffRegularAt_coe_of_convexOn_nhds`,
  `VariationalAnalysis.isLowerSubdiffRegularAt_add_coe_of_contDiffAt`,
  `VariationalAnalysis.isLowerSubdiffRegularAt_coe_of_contDiffAt`,
  `VariationalAnalysis.isLowerSubdiffRegularAt_coe_of_hasStrictFDerivAt`.
- **Difference-quotient characterizations and upper subdifferentials**:
  `VariationalAnalysis.mem_innerFrechetSubdiff_coe_iff_liminf`,
  `VariationalAnalysis.upperFrechetSubdiff`, `VariationalAnalysis.upperFrechetSubdiff_def`,
  `VariationalAnalysis.upperFrechetSubdiff_subset_upperSubdiff`,
  `VariationalAnalysis.innerUpperFrechetSubdiff`,
  `VariationalAnalysis.innerUpperFrechetSubdiff_subset_innerUpperSubdiff`,
  `VariationalAnalysis.mem_innerUpperFrechetSubdiff_coe_iff_limsup`,
  `VariationalAnalysis.IsUpperSubdiffRegularAt`,
  `VariationalAnalysis.IsUpperSubdiffRegularAt.upperSubdiff_eq_upperFrechetSubdiff`,
  `VariationalAnalysis.IsUpperSubdiffRegularAt.innerUpperSubdiff_eq_innerUpperFrechetSubdiff`,
  `VariationalAnalysis.clarkeGradSubdiff_eq_innerUpperSubdiff_of_isUpperSubdiffRegularAt`,
  `VariationalAnalysis.clarkeGradSubdiff_eq_innerUpperFrechetSubdiff_of_isUpperSubdiffRegularAt`,
  `VariationalAnalysis.isUpperSubdiffRegularAt_coe_of_concaveOn_nhds`.
- **Lower- and upper-$C^1$ and $C^2$ functions**:
  `VariationalAnalysis.IsLowerC1At`, `VariationalAnalysis.IsUpperC1At`,
  `VariationalAnalysis.IsLowerC2On`, `VariationalAnalysis.IsUpperC2On`,
  `VariationalAnalysis.isLowerC2On_of_isWeaklyConvexOn`,
  `VariationalAnalysis.isUpperC2On_of_isWeaklyConcaveOn`,
  `VariationalAnalysis.isWeaklyConcaveOn_sInf_of_compact`,
  `VariationalAnalysis.isUpperC2On_sInf_of_compact`,
  `VariationalAnalysis.IsLowerC2On.isLowerSubdiffRegularAt`,
  `VariationalAnalysis.IsUpperC2On.isUpperSubdiffRegularAt`,
  `VariationalAnalysis.IsUpperC2On.exists_local_quadratic_upper_bound`,
  `VariationalAnalysis.IsUpperC2On.exists_compact_quadratic_upper_bound`.
- **Concrete witnesses**: `VariationalAnalysis.isUpperC2On_neg_abs`,
  `VariationalAnalysis.isUpperSubdiffRegularAt_neg_abs_zero`,
  `VariationalAnalysis.not_isLowerSubdiffRegularAt_neg_abs_zero`,
  `VariationalAnalysis.not_differentiableAt_neg_abs_zero`,
  `VariationalAnalysis.isLowerC2On_abs`,
  `VariationalAnalysis.isLowerSubdiffRegularAt_abs_zero`,
  `VariationalAnalysis.not_isUpperSubdiffRegularAt_abs_zero`.
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Epigraph and Filter Helpers -/

private lemma ereal_neg_coe (r : ℝ) : -((r : ℝ) : EReal) = ((-r : ℝ) : EReal) := rfl

private lemma ereal_neg_neg (a : EReal) : - -a = a := neg_neg a

private lemma epigraph_eq_ofPred {E : Type*} (f : E → EReal) :
    epigraph f = {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} :=
  epigraph_def f

private lemma frechetNormalCone_eq_of_eventuallyEq_nhds {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S₁ S₂ : Set E} {x : E} (h : S₁ =ᶠ[𝓝 x] S₂) :
    frechetNormalCone S₁ x = frechetNormalCone S₂ x := by
  have hx : x ∈ S₁ ↔ x ∈ S₂ := h.self_of_nhds
  have hwithin : 𝓝[S₁] x = 𝓝[S₂] x := nhdsWithin_eq_iff_eventuallyEqSet.2 h
  ext ξ
  simp only [mem_frechetNormalCone_iff, hx, hwithin]

private lemma limitingNormalCone_eq_of_eventuallyEq_nhds {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S₁ S₂ : Set E} {x : E} (h : S₁ =ᶠ[𝓝 x] S₂) :
    limitingNormalCone S₁ x = limitingNormalCone S₂ x := by
  have hmem : ∀ {A B : Set E}, A =ᶠ[𝓝 x] B →
      limitingNormalCone A x ⊆ limitingNormalCone B x := by
    intro A B hAB ξ hξ
    rw [mem_limitingNormalCone_iff] at hξ ⊢
    obtain ⟨u, η, hη, hu, hη_lim⟩ := hξ
    obtain ⟨V, hV_nhds, hV_open, hV_eq⟩ :
        ∃ V : Set E, V ∈ 𝓝 x ∧ IsOpen V ∧ ∀ y ∈ V, (y ∈ A ↔ y ∈ B) := by
      obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.1 hAB
      exact ⟨U, hU_open.mem_nhds hxU, hU_open, fun y hy ↦ hU_sub hy⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually hV_nhds)
    refine ⟨fun n ↦ u (n + N), fun n ↦ η (n + N), fun n ↦ ?_,
      hu.comp (tendsto_add_atTop_nat N), hη_lim.comp (tendsto_add_atTop_nat N)⟩
    have heq_n : A =ᶠ[𝓝 (u (n + N))] B :=
      Filter.eventually_of_mem (hV_open.mem_nhds (hN (n + N) (Nat.le_add_left N n)))
        fun y hy ↦ hV_eq y hy
    rw [← frechetNormalCone_eq_of_eventuallyEq_nhds heq_n]
    exact hη (n + N)
  exact Set.Subset.antisymm (hmem h) (hmem h.symm)

private lemma hasFDerivAt_epigraphShear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {g' : E →L[ℝ] ℝ} {x : E} (hg : HasFDerivAt g g' x) (α : ℝ) :
    HasFDerivAt (fun p : E × ℝ ↦ (p.1, p.2 + g p.1))
      ((ContinuousLinearMap.fst ℝ E ℝ).prod
        (ContinuousLinearMap.snd ℝ E ℝ + g'.comp (ContinuousLinearMap.fst ℝ E ℝ))) (x, α) :=
  (hasFDerivAt_fst (E := E) (F := ℝ) (p := (x, α))).prodMk
    ((hasFDerivAt_snd (E := E) (F := ℝ) (p := (x, α))).add
      (hg.comp (x, α) (hasFDerivAt_fst (E := E) (F := ℝ) (p := (x, α)))))

private def epigraphShearDeriv {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (g' : E →L[ℝ] ℝ) : (E × ℝ) →L[ℝ] (E × ℝ) :=
  (ContinuousLinearMap.fst ℝ E ℝ).prod
    (ContinuousLinearMap.snd ℝ E ℝ + g'.comp (ContinuousLinearMap.fst ℝ E ℝ))

private lemma epigraphShearDeriv_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (g' : E →L[ℝ] ℝ) (p : E × ℝ) :
    epigraphShearDeriv g' p = (p.1, p.2 + g' p.1) := rfl

private lemma epigraphShearDeriv_comp_neg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (g' : E →L[ℝ] ℝ) :
    (epigraphShearDeriv g').comp (epigraphShearDeriv (-g')) = ContinuousLinearMap.id ℝ (E × ℝ) := by
  refine ContinuousLinearMap.ext fun ⟨v, t⟩ ↦ ?_
  simp [epigraphShearDeriv_apply]

private lemma mem_frechetNormalCone_epigraph_add_coe_of_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {g : E → ℝ} {g' : E →L[ℝ] ℝ}
    {x : E} {α : ℝ} {Φ : (E × ℝ) →L[ℝ] ℝ} (hg : HasFDerivAt g g' x)
    (hΦ : Φ ∈ frechetNormalCone (epigraph (fun z ↦ f z + (g z : EReal))) (x, α + g x)) :
    Φ.comp (epigraphShearDeriv g') ∈ frechetNormalCone (epigraph f) (x, α) := by
  rw [mem_frechetNormalCone_iff_exists_pos] at hΦ ⊢
  obtain ⟨hx_epi, hΦ_ineq⟩ := hΦ
  have hx_f : (x, α) ∈ epigraph f := by
    rw [mem_epigraph_iff] at hx_epi ⊢
    cases hfx : f x with
    | bot => exact bot_le
    | top =>
      rw [hfx, EReal.top_add_coe] at hx_epi
      exact (EReal.coe_ne_top _ (top_le_iff.1 hx_epi)).elim
    | coe s =>
      rw [hfx, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx_epi
      exact EReal.coe_le_coe_iff.2 (by linarith)
  refine ⟨hx_f, fun ε hε ↦ ?_⟩
  let T : E × ℝ → E × ℝ := fun p ↦ (p.1, p.2 + g p.1)
  have hT : HasFDerivAt T (epigraphShearDeriv g') (x, α) := hasFDerivAt_epigraphShear hg α
  let M : ℝ := ‖epigraphShearDeriv g'‖ + 1
  have hM : 0 < M := by positivity
  let C : ℝ := ‖Φ‖ + 1
  have hC : 0 < C := by positivity
  obtain ⟨δ₁, hδ₁, hball₁⟩ := hΦ_ineq (ε / (2 * M)) (div_pos hε (by positivity))
  have hε₂ : 0 < min (ε / (2 * C)) 1 := lt_min (div_pos hε (by positivity)) one_pos
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.1 (hT.isLittleO.bound hε₂)
  refine ⟨min (δ₁ / M) δ₂, lt_min (div_pos hδ₁ hM) hδ₂, fun p hp hpnorm ↦ ?_⟩
  have hp_lt₂ : ‖p - (x, α)‖ < δ₂ := hpnorm.trans_le (min_le_right _ _)
  have hrem := hball₂ (Metric.mem_ball.2 (by rwa [dist_eq_norm]))
  have hrem1 : ‖T p - T (x, α) - epigraphShearDeriv g' (p - (x, α))‖ ≤
      (ε / (2 * C)) * ‖p - (x, α)‖ :=
    hrem.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have hrem2 : ‖T p - T (x, α) - epigraphShearDeriv g' (p - (x, α))‖ ≤ ‖p - (x, α)‖ :=
    hrem.trans (by
      simpa [Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_right (min_le_right (ε / (2 * C)) 1) (norm_nonneg (p - (x, α))))
  have hT_norm : ‖T p - T (x, α)‖ ≤ M * ‖p - (x, α)‖ := by
    have hsplit : T p - T (x, α) =
        epigraphShearDeriv g' (p - (x, α)) +
          (T p - T (x, α) - epigraphShearDeriv g' (p - (x, α))) := by abel
    rw [hsplit]
    calc ‖epigraphShearDeriv g' (p - (x, α)) +
            (T p - T (x, α) - epigraphShearDeriv g' (p - (x, α)))‖
        ≤ ‖epigraphShearDeriv g' (p - (x, α))‖ +
            ‖T p - T (x, α) - epigraphShearDeriv g' (p - (x, α))‖ := norm_add_le _ _
      _ ≤ ‖epigraphShearDeriv g'‖ * ‖p - (x, α)‖ + ‖p - (x, α)‖ :=
            add_le_add ((epigraphShearDeriv g').le_opNorm _) hrem2
      _ = M * ‖p - (x, α)‖ := by dsimp [M]; ring
  have hTp_epi : T p ∈ epigraph (fun z ↦ f z + (g z : EReal)) := by
    rw [mem_epigraph_iff] at hp ⊢
    change f p.1 + (g p.1 : EReal) ≤ ((p.2 + g p.1 : ℝ) : EReal)
    rw [EReal.coe_add]
    exact add_le_add hp le_rfl
  have hTp_lt : ‖T p - (x, α + g x)‖ < δ₁ := by
    change ‖T p - T (x, α)‖ < δ₁
    exact hT_norm.trans_lt (by
      have h1 : ‖p - (x, α)‖ < δ₁ / M := hpnorm.trans_le (min_le_left _ _)
      rwa [lt_div_iff₀ hM, mul_comm] at h1)
  have hmain := hball₁ (T p) hTp_epi hTp_lt
  have hΦ_rem :
      |Φ (T p - T (x, α) - epigraphShearDeriv g' (p - (x, α)))| ≤ (ε / 2) * ‖p - (x, α)‖ := by
    calc |Φ (T p - T (x, α) - epigraphShearDeriv g' (p - (x, α)))|
        ≤ ‖Φ‖ * ‖T p - T (x, α) - epigraphShearDeriv g' (p - (x, α))‖ := Φ.le_opNorm _
      _ ≤ ‖Φ‖ * ((ε / (2 * C)) * ‖p - (x, α)‖) := mul_le_mul_of_nonneg_left hrem1 (norm_nonneg Φ)
      _ = (‖Φ‖ / C) * ((ε / 2) * ‖p - (x, α)‖) := by
            have hC0 : C ≠ 0 := hC.ne'
            field_simp [hC0]
      _ ≤ 1 * ((ε / 2) * ‖p - (x, α)‖) := by
            gcongr; exact (div_le_one hC).2 (by dsimp [C]; linarith)
      _ = (ε / 2) * ‖p - (x, α)‖ := one_mul _
  have hΦ_eq : Φ.comp (epigraphShearDeriv g') (p - (x, α)) =
      Φ (T p - T (x, α)) - Φ (T p - T (x, α) - epigraphShearDeriv g' (p - (x, α))) := by
    simp only [ContinuousLinearMap.comp_apply, map_sub]; ring
  have hmain' : Φ (T p - T (x, α)) ≤ (ε / 2) * ‖p - (x, α)‖ := by
    calc Φ (T p - T (x, α))
        ≤ (ε / (2 * M)) * ‖T p - T (x, α)‖ := hmain
      _ ≤ (ε / (2 * M)) * (M * ‖p - (x, α)‖) := mul_le_mul_of_nonneg_left hT_norm (by positivity)
      _ = (ε / 2) * ‖p - (x, α)‖ := by field_simp [hM.ne']
  rw [hΦ_eq]
  linarith [(abs_le.1 hΦ_rem).1]

private lemma mem_frechetNormalCone_epigraph_add_coe_iff_of_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {g : E → ℝ} {g' : E →L[ℝ] ℝ}
    {x : E} {α : ℝ} {Φ : (E × ℝ) →L[ℝ] ℝ} (hg : HasFDerivAt g g' x) :
    Φ ∈ frechetNormalCone (epigraph (fun z ↦ f z + (g z : EReal))) (x, α + g x) ↔
      Φ.comp (epigraphShearDeriv g') ∈ frechetNormalCone (epigraph f) (x, α) := by
  refine ⟨mem_frechetNormalCone_epigraph_add_coe_of_hasFDerivAt hg, fun h ↦ ?_⟩
  have hfun : (fun z ↦ (f z + (g z : EReal)) + ((-g z : ℝ) : EReal)) = f := by
    ext z
    cases hfz : f z with
    | bot => simp
    | top => simp
    | coe s => rw [← EReal.coe_add, ← EReal.coe_add]; simp
  have hneg_add : α + g x + (-g x) = α := by ring
  have hcomp : Φ.comp (epigraphShearDeriv g') ∈
      frechetNormalCone (epigraph (fun z ↦ (f z + (g z : EReal)) + ((-g z : ℝ) : EReal)))
        (x, α + g x + (-g x)) := by
    rwa [hfun, hneg_add]
  have hres := mem_frechetNormalCone_epigraph_add_coe_of_hasFDerivAt
    (f := fun z ↦ f z + (g z : EReal)) (g := fun z ↦ -g z) (g' := -g')
    (x := x) (α := α + g x) (Φ := Φ.comp (epigraphShearDeriv g')) hg.neg hcomp
  rwa [ContinuousLinearMap.comp_assoc, epigraphShearDeriv_comp_neg,
    ContinuousLinearMap.comp_id] at hres

private lemma mem_limitingNormalCone_epigraph_add_coe_iff_of_continuousAt_fderiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {g : E → ℝ} {x : E} {α : ℝ}
    {Φ : (E × ℝ) →L[ℝ] ℝ} (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hcont : ContinuousAt (fderiv ℝ g) x) :
    Φ ∈ limitingNormalCone (epigraph (fun z ↦ f z + (g z : EReal))) (x, α + g x) ↔
      Φ.comp (epigraphShearDeriv (fderiv ℝ g x)) ∈ limitingNormalCone (epigraph f) (x, α) := by
  have hshear_cont : Continuous (fun L : E →L[ℝ] ℝ ↦ epigraphShearDeriv L) :=
    (ContinuousLinearMap.prodL ℝ).continuous.comp
      (continuous_const.prodMk
        (continuous_const.add
          ((ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ).flip
            (ContinuousLinearMap.fst ℝ E ℝ)).continuous))
  have hcomp_cont : Continuous (fun q : ((E × ℝ) →L[ℝ] ℝ) × ((E × ℝ) →L[ℝ] (E × ℝ)) ↦
      q.1.comp q.2) :=
    (ContinuousLinearMap.compL ℝ (E × ℝ) (E × ℝ) ℝ).continuous₂
  have hfderiv_fwd : ∀ {φ : E → EReal} {h : E → ℝ} {β : ℝ} {Ψ : (E × ℝ) →L[ℝ] ℝ},
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ h y) → ContinuousAt (fderiv ℝ h) x →
      Ψ ∈ limitingNormalCone (epigraph (fun z ↦ φ z + (h z : EReal))) (x, β + h x) →
      Ψ.comp (epigraphShearDeriv (fderiv ℝ h x)) ∈ limitingNormalCone (epigraph φ) (x, β) := by
    intro φ h β Ψ hh_diff hh_cont hΨ
    rw [mem_limitingNormalCone_iff] at hΨ ⊢
    obtain ⟨p, η, hmem, hp, hη⟩ := hΨ
    have hp1 : Tendsto (fun n ↦ (p n).1) atTop (𝓝 x) := continuous_fst.continuousAt.tendsto.comp hp
    have hp2 : Tendsto (fun n ↦ (p n).2) atTop (𝓝 (β + h x)) :=
      continuous_snd.continuousAt.tendsto.comp hp
    have hh_cont_x : ContinuousAt h x := (hh_diff.self_of_nhds).continuousAt
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hp1.eventually hh_diff)
    let p' : ℕ → E × ℝ := fun n ↦ ((p (n + N)).1, (p (n + N)).2 - h (p (n + N)).1)
    let η' : ℕ → (E × ℝ) →L[ℝ] ℝ :=
      fun n ↦ (η (n + N)).comp (epigraphShearDeriv (fderiv ℝ h (p (n + N)).1))
    refine ⟨p', η', fun n ↦ ?_, ?_, ?_⟩
    · have hdn := (hN (n + N) (Nat.le_add_left N n)).hasFDerivAt
      have hmem_n := hmem (n + N)
      have heq_p : ((p (n + N)).1, (p (n + N)).2 - h (p (n + N)).1 + h (p (n + N)).1) =
          p (n + N) := by ext <;> simp
      rw [← heq_p] at hmem_n
      exact (mem_frechetNormalCone_epigraph_add_coe_iff_of_hasFDerivAt hdn).1 hmem_n
    · have hp1' : Tendsto (fun n ↦ (p (n + N)).1) atTop (𝓝 x) :=
        hp1.comp (tendsto_add_atTop_nat N)
      have hp2' : Tendsto (fun n ↦ (p (n + N)).2) atTop (𝓝 (β + h x)) :=
        hp2.comp (tendsto_add_atTop_nat N)
      have hh_lim : Tendsto (fun n ↦ h (p (n + N)).1) atTop (𝓝 (h x)) :=
        hh_cont_x.tendsto.comp hp1'
      simpa [p'] using hp1'.prodMk_nhds (by simpa using hp2'.sub hh_lim)
    · have hη' : Tendsto (fun n ↦ η (n + N)) atTop (𝓝 Ψ) :=
        hη.comp (tendsto_add_atTop_nat N)
      have hfd' : Tendsto (fun n ↦ fderiv ℝ h (p (n + N)).1) atTop (𝓝 (fderiv ℝ h x)) :=
        hh_cont.tendsto.comp (hp1.comp (tendsto_add_atTop_nat N))
      exact hcomp_cont.continuousAt.tendsto.comp
        (hη'.prodMk_nhds (hshear_cont.continuousAt.tendsto.comp hfd'))
  refine ⟨hfderiv_fwd hdiff hcont, fun h ↦ ?_⟩
  have hneg_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ -g z) y :=
    hdiff.mono fun y hy ↦ hy.neg
  have hneg_fderiv : fderiv ℝ (fun z ↦ -g z) = fun z ↦ -fderiv ℝ g z := by
    ext z v; exact congrArg (· v) (fderiv_fun_neg (𝕜 := ℝ) (f := g) (x := z))
  have hneg_cont : ContinuousAt (fderiv ℝ (fun z ↦ -g z)) x := by
    rw [hneg_fderiv]; exact hcont.neg
  have hfun : (fun z ↦ (f z + (g z : EReal)) + ((-g z : ℝ) : EReal)) = f := by
    ext z
    cases hfz : f z with
    | bot => simp
    | top => simp
    | coe s => rw [← EReal.coe_add, ← EReal.coe_add]; simp
  have hneg_add : α + g x + (-g x) = α := by ring
  have hback := hfderiv_fwd (φ := fun z ↦ f z + (g z : EReal)) (h := fun z ↦ -g z)
    (β := α + g x) (Ψ := Φ.comp (epigraphShearDeriv (fderiv ℝ g x))) hneg_diff hneg_cont
  rw [hfun, hneg_add, hneg_fderiv, ContinuousLinearMap.comp_assoc, epigraphShearDeriv_comp_neg,
    ContinuousLinearMap.comp_id] at hback
  exact hback h

private lemma isNormallyRegularAt_epigraph_add_coe_iff_of_continuousAt_fderiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {g : E → ℝ} {x : E} {α : ℝ}
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y) (hcont : ContinuousAt (fderiv ℝ g) x) :
    IsNormallyRegularAt (epigraph (fun z ↦ f z + (g z : EReal))) (x, α + g x) ↔
      IsNormallyRegularAt (epigraph f) (x, α) := by
  have hmem_iff : (x, α + g x) ∈ epigraph (fun z ↦ f z + (g z : EReal)) ↔ (x, α) ∈ epigraph f := by
    simp only [mem_epigraph_iff]
    cases hfx : f x with
    | bot => simp
    | top => simp
    | coe s =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith
  have hdx := hdiff.self_of_nhds.hasFDerivAt
  rw [isNormallyRegularAt_iff, isNormallyRegularAt_iff, hmem_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext Ψ
    have hcomp := congrArg (fun S ↦ Ψ.comp (epigraphShearDeriv (-fderiv ℝ g x)) ∈ S) h
    simp only [eq_iff_iff] at hcomp
    rw [mem_limitingNormalCone_epigraph_add_coe_iff_of_continuousAt_fderiv hdiff hcont,
      mem_frechetNormalCone_epigraph_add_coe_iff_of_hasFDerivAt hdx,
      ContinuousLinearMap.comp_assoc,
      show (epigraphShearDeriv (-fderiv ℝ g x)).comp (epigraphShearDeriv (fderiv ℝ g x)) =
        ContinuousLinearMap.id ℝ (E × ℝ) by
          simpa using epigraphShearDeriv_comp_neg (-fderiv ℝ g x),
      ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  · ext Φ
    rw [mem_limitingNormalCone_epigraph_add_coe_iff_of_continuousAt_fderiv hdiff hcont,
      mem_frechetNormalCone_epigraph_add_coe_iff_of_hasFDerivAt hdx, h]

private lemma epigraph_add_coe_toReal {E : Type*} {f : E → EReal} {g : E → ℝ} {x : E}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) :
    (f x + (g x : EReal)).toReal = (f x).toReal + g x := by
  conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe]

/-! ### Section 1: Subdifferential (Lower) Regularity -/

section SubdiffRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An extended-real functional `f : E → EReal` is *subdifferentially regular* (lower regular,
Rockafellar–Wets Definition 7.25) at `x : E` if `f x` is finite and `epigraph f` is normally
regular at `(x, (f x).toReal)`. -/
def IsLowerSubdiffRegularAt (f : E → EReal) (x : E) : Prop :=
  f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ IsNormallyRegularAt (epigraph f) (x, (f x).toReal)

/-- Definitional unfolding of `VariationalAnalysis.IsLowerSubdiffRegularAt`. -/
theorem isLowerSubdiffRegularAt_def (f : E → EReal) (x : E) :
    IsLowerSubdiffRegularAt f x =
      (f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ IsNormallyRegularAt (epigraph f) (x, (f x).toReal)) := rfl

/-- Logical characterization of `VariationalAnalysis.IsLowerSubdiffRegularAt`. -/
@[simp, grind =]
theorem isLowerSubdiffRegularAt_iff {f : E → EReal} {x : E} :
    IsLowerSubdiffRegularAt f x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ IsNormallyRegularAt (epigraph f) (x, (f x).toReal) := Iff.rfl

/-- Finiteness (`≠ ⊥`) extracted from `IsLowerSubdiffRegularAt`. -/
theorem IsLowerSubdiffRegularAt.ne_bot {f : E → EReal} {x : E} (h : IsLowerSubdiffRegularAt f x) :
    f x ≠ ⊥ := h.1

/-- Finiteness (`≠ ⊤`) extracted from `IsLowerSubdiffRegularAt`. -/
theorem IsLowerSubdiffRegularAt.ne_top {f : E → EReal} {x : E} (h : IsLowerSubdiffRegularAt f x) :
    f x ≠ ⊤ := h.2.1

/-- Epigraphical normal regularity extracted from `IsLowerSubdiffRegularAt`. -/
theorem IsLowerSubdiffRegularAt.isNormallyRegularAt_epigraph {f : E → EReal} {x : E}
    (h : IsLowerSubdiffRegularAt f x) :
    IsNormallyRegularAt (epigraph f) (x, (f x).toReal) := h.2.2

/-- Local invariance of normal regularity under sets agreeing on a neighborhood of `x`. -/
theorem isNormallyRegularAt_of_eventuallyEq_nhds {S₁ S₂ : Set E} {x : E}
    (h : S₁ =ᶠ[𝓝 x] S₂) (hreg : IsNormallyRegularAt S₁ x) :
    IsNormallyRegularAt S₂ x := by
  rw [isNormallyRegularAt_iff] at hreg ⊢
  refine ⟨h.self_of_nhds.1 hreg.1, ?_⟩
  rw [← limitingNormalCone_eq_of_eventuallyEq_nhds h,
    ← frechetNormalCone_eq_of_eventuallyEq_nhds h, hreg.2]

/-- Subdifferential regularity forces the limiting subdifferential to coincide with the Fréchet
subdifferential (Rockafellar–Wets Corollary 8.11). -/
theorem IsLowerSubdiffRegularAt.limitingSubdiff_eq_frechetSubdiff {f : E → EReal} {x : E}
    (h : IsLowerSubdiffRegularAt f x) :
    limitingSubdiff f x = frechetSubdiff f x := by
  have hcoe : f x = (((f x).toReal : ℝ) : EReal) := (EReal.coe_toReal h.ne_top h.ne_bot).symm
  have hnorm : limitingNormalCone (epigraph f) (x, (f x).toReal) =
      frechetNormalCone (epigraph f) (x, (f x).toReal) :=
    (isNormallyRegularAt_iff.1 h.isNormallyRegularAt_epigraph).2
  ext ξ
  rw [mem_limitingSubdiff_iff_epigraphLinear_mem_limitingNormalCone hcoe,
    mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone hcoe,
    ← epigraph_eq_ofPred f, hnorm]

/-- Every extended-real functional with convex epigraph is subdifferentially regular at every point
where its value is finite. -/
theorem isLowerSubdiffRegularAt_of_convex_epigraph {f : E → EReal} {x : E}
    (hconv : Convex ℝ (epigraph f)) (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) :
    IsLowerSubdiffRegularAt f x := by
  refine ⟨hbot, htop, hconv.isNormallyRegularAt ?_⟩
  rw [mem_epigraph_iff, EReal.coe_toReal htop hbot]

/-- A real-valued function convex on a neighborhood `U ∈ 𝓝 x` is subdifferentially regular at
`x`. -/
theorem isLowerSubdiffRegularAt_coe_of_convexOn_nhds {r : E → ℝ} {U : Set E} {x : E}
    (hU : U ∈ 𝓝 x) (hconv : ConvexOn ℝ U r) :
    IsLowerSubdiffRegularAt (fun z ↦ (r z : EReal)) x := by
  let S_U : Set (E × ℝ) := {p : E × ℝ | p.1 ∈ U ∧ r p.1 ≤ p.2}
  have hS_conv : Convex ℝ S_U := by
    intro p hp q hq a b ha hb hab
    refine ⟨hconv.1 hp.1 hq.1 ha hb hab, ?_⟩
    have hsec := hconv.2 hp.1 hq.1 ha hb hab
    simp only [smul_eq_mul] at hsec ⊢
    exact hsec.trans (add_le_add (mul_le_mul_of_nonneg_left hp.2 ha)
      (mul_le_mul_of_nonneg_left hq.2 hb))
  have hxS : (x, r x) ∈ S_U := ⟨mem_of_mem_nhds hU, le_rfl⟩
  have hreg_S : IsNormallyRegularAt S_U (x, r x) := hS_conv.isNormallyRegularAt hxS
  have hev : S_U =ᶠ[𝓝 (x, r x)] epigraph (fun z ↦ (r z : EReal)) := by
    have hprod : U ×ˢ (Set.univ : Set ℝ) ∈ 𝓝 (x, r x) := by
      rw [nhds_prod_eq]; exact Filter.prod_mem_prod hU Filter.univ_mem
    exact Filter.eventually_of_mem hprod fun p hp ↦ by
      simp only [S_U, mem_epigraph_iff, mem_ofPred_eq, EReal.coe_le_coe_iff, hp.1, true_and]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
  simpa using isNormallyRegularAt_of_eventuallyEq_nhds hev hreg_S

/-- Adding a locally `C¹` real-valued function preserves subdifferential regularity. -/
theorem isLowerSubdiffRegularAt_add_coe_of_contDiffAt {f : E → EReal} {g : E → ℝ} {x : E}
    (hf : IsLowerSubdiffRegularAt f x) (hg : ContDiffAt ℝ 1 g x) :
    IsLowerSubdiffRegularAt (fun z ↦ f z + (g z : EReal)) x := by
  have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero
  have hcont : ContinuousAt (fderiv ℝ g) x := hg.continuousAt_fderiv one_ne_zero
  have hbot : f x + (g x : EReal) ≠ ⊥ := by
    rw [← EReal.coe_toReal hf.ne_top hf.ne_bot, ← EReal.coe_add]; exact EReal.coe_ne_bot _
  have htop : f x + (g x : EReal) ≠ ⊤ := by
    rw [← EReal.coe_toReal hf.ne_top hf.ne_bot, ← EReal.coe_add]; exact EReal.coe_ne_top _
  refine ⟨hbot, htop, ?_⟩
  rw [epigraph_add_coe_toReal hf.ne_bot hf.ne_top]
  exact (isNormallyRegularAt_epigraph_add_coe_iff_of_continuousAt_fderiv hdiff hcont).2
    hf.isNormallyRegularAt_epigraph

/-- Every locally `C¹` real-valued function is subdifferentially regular at `x`. -/
theorem isLowerSubdiffRegularAt_coe_of_contDiffAt {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 1 g x) :
    IsLowerSubdiffRegularAt (fun z ↦ (g z : EReal)) x := by
  have hzero : IsLowerSubdiffRegularAt (fun _ : E ↦ (0 : EReal)) x := by
    have h0 : ConvexOn ℝ (Set.univ : Set E) (fun _ : E ↦ (0 : ℝ)) := convexOn_const 0 convex_univ
    simpa using isLowerSubdiffRegularAt_coe_of_convexOn_nhds Filter.univ_mem h0
  simpa using isLowerSubdiffRegularAt_add_coe_of_contDiffAt hzero hg

/-- On a finite-dimensional real normed space, subdifferential regularity of a locally Lipschitz
function forces the Clarke subdifferential to equal the limiting (and Fréchet) subdifferential
(Rockafellar–Wets Theorem 9.13). -/
theorem clarkeSubdiff_eq_limitingSubdiff_of_isLowerSubdiffRegularAt [FiniteDimensional ℝ E]
    {f : E → ℝ} {x : E} (hf_lip : IsLocallyLipschitzAt f x)
    (hf_reg : IsLowerSubdiffRegularAt (fun z ↦ (f z : EReal)) x) :
    clarkeSubdiff f x = limitingSubdiff (fun z ↦ (f z : EReal)) x := by
  rw [clarkeSubdiff_eq_convexHull_limitingSubdiff hf_lip,
    hf_reg.limitingSubdiff_eq_frechetSubdiff, (convex_frechetSubdiff _ x).convexHull_eq]

/-- Strict differentiability at `x` implies subdifferential regularity at `x`. -/
theorem isLowerSubdiffRegularAt_coe_of_hasStrictFDerivAt {g : E → ℝ} {g' : E →L[ℝ] ℝ} {x : E}
    (hg : HasStrictFDerivAt g g' x) :
    IsLowerSubdiffRegularAt (fun z ↦ (g z : EReal)) x := by
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
  rw [EReal.toReal_coe, isNormallyRegularAt_iff]
  refine ⟨by simp [mem_epigraph_iff], ?_⟩
  refine Set.Subset.antisymm ?_ (frechetNormalCone_subset_limitingNormalCone _ _)
  intro Φ hΦ
  rw [mem_limitingNormalCone_iff] at hΦ
  obtain ⟨p, η, hmem, hp, hη⟩ := hΦ
  have hΦ_le : ∀ v : E, ∀ t : ℝ, g' v ≤ t → Φ (v, t) ≤ 0 := by
    intro v t hvt
    by_contra! hpos
    have hpos_v : 0 < Φ (v, t) := hpos
    -- Choose `c > 0` small enough that `Φ (v, t + c) > 0` while `g' v < t + c`.
    let c : ℝ := Φ (v, t) / (2 * (|Φ (0, 1)| + 1))
    have hc_pos : 0 < c := div_pos hpos_v (by positivity)
    have hΦ_vc : 0 < Φ (v, t + c) := by
      have hdecomp : (v, t + c) = (v, t) + c • (0, 1) := by ext <;> simp
      rw [hdecomp, map_add, map_smul, smul_eq_mul]
      have h1 : |c * Φ (0, 1)| ≤ Φ (v, t) / 2 := by
        rw [abs_mul, abs_of_pos hc_pos]
        have hdiv : |Φ (0, 1)| / (|Φ (0, 1)| + 1) ≤ 1 :=
          (div_le_one (by positivity)).2 (by linarith)
        have hrew : c * |Φ (0, 1)| = (Φ (v, t) / 2) * (|Φ (0, 1)| / (|Φ (0, 1)| + 1)) := by
          dsimp [c]; field_simp [(by positivity : |Φ (0, 1)| + 1 ≠ 0)]
        rw [hrew]
        exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans (mul_one _).le
      linarith [(abs_le.1 h1).1]
    -- Show `p n + s • (v, t + c) ∈ epigraph g` for all sufficiently small `s > 0` and large `n`.
    let δv : ℝ := ‖v‖ + 1
    have hδv_pos : 0 < δv := by positivity
    have hε_strict : 0 < c / (2 * δv) := div_pos hc_pos (by positivity)
    have hstrict := hg.isLittleO.bound hε_strict
    have hnhds_prod : ∀ᶠ q : E × E in 𝓝 (x, x),
        ‖g q.1 - g q.2 - g' (q.1 - q.2)‖ ≤ (c / (2 * δv)) * ‖q.1 - q.2‖ := hstrict
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hnhds_prod
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := hnhds_prod
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hP hQ)
    have hη_eval : Tendsto (fun n ↦ η n (v, t + c)) atTop (𝓝 (Φ (v, t + c))) :=
      ((ContinuousLinearMap.apply ℝ ℝ (v, t + c)).continuous.tendsto Φ).comp hη
    have hp1 : Tendsto (fun n ↦ (p n).1) atTop (𝓝 x) :=
      continuous_fst.continuousAt.tendsto.comp hp
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
      (hp1.eventually (Metric.ball_mem_nhds x (half_pos hr₁)))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
      (hη_eval.eventually (Ioi_mem_nhds (half_lt_self hΦ_vc)))
    let n : ℕ := max N₁ N₂
    have hn_ball : (p n).1 ∈ Metric.ball x (r₁ / 2) := hN₁ n (le_max_left _ _)
    have hηn_pos : Φ (v, t + c) / 2 < η n (v, t + c) := hN₂ n (le_max_right _ _)
    have hmem_n := (mem_frechetNormalCone_iff_exists_pos.1 (hmem n))
    have hpn_epi : g (p n).1 ≤ (p n).2 := by
      simpa [mem_epigraph_iff] using hmem_n.1
    let Nnorm : ℝ := ‖(v, t + c)‖ + 1
    have hNnorm_pos : 0 < Nnorm := by positivity
    obtain ⟨δ, hδ, hball_n⟩ :=
      hmem_n.2 (Φ (v, t + c) / (4 * Nnorm)) (div_pos hΦ_vc (by positivity))
    let s : ℝ := min (min (r₁ / (4 * δv)) (δ / (2 * Nnorm))) 1
    have hs_pos : 0 < s :=
      lt_min (lt_min (div_pos hr₁ (by positivity)) (div_pos hδ (by positivity))) one_pos
    let q : E × ℝ := p n + s • (v, t + c)
    have hq1_ball : q.1 ∈ Metric.ball x r₁ := by
      rw [Metric.mem_ball, dist_eq_norm] at hn_ball ⊢
      have hq1 : q.1 - x = ((p n).1 - x) + s • v := by simp [q]; abel
      calc ‖q.1 - x‖
          ≤ ‖(p n).1 - x‖ + ‖s • v‖ := hq1 ▸ norm_add_le _ _
        _ < r₁ / 2 + s * ‖v‖ := by
              rw [norm_smul, Real.norm_of_nonneg hs_pos.le]; linarith
        _ ≤ r₁ / 2 + (r₁ / (4 * δv)) * δv := by
              gcongr
              · exact (min_le_left _ _).trans (min_le_left _ _)
              · dsimp [δv]; linarith
        _ < r₁ := by
              have : (r₁ / (4 * δv)) * δv = r₁ / 4 := by field_simp [hδv_pos.ne']
              linarith
    have hp1_ball : (p n).1 ∈ Metric.ball x r₁ :=
      Metric.ball_subset_ball (by linarith) hn_ball
    have hstrict_n := hPQ (hball₁ hq1_ball).1 (hball₁ hp1_ball).2
    have hq1_sub : q.1 - (p n).1 = s • v := by simp [q]
    rw [hq1_sub, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hs_pos.le] at hstrict_n
    have hdiff_le : g q.1 - g (p n).1 - s * g' v ≤ (c / 2) * s := by
      have h1 := (abs_le.1 (by simpa [Real.norm_eq_abs] using hstrict_n)).2
      calc g q.1 - g (p n).1 - s * g' v
          ≤ c / (2 * δv) * (s * ‖v‖) := h1
        _ ≤ c / (2 * δv) * (s * δv) := by
              gcongr; dsimp [δv]; linarith
        _ = (c / 2) * s := by field_simp [hδv_pos.ne']
    have hq_epi : q ∈ epigraph (fun z ↦ (g z : EReal)) := by
      rw [mem_epigraph_iff, EReal.coe_le_coe_iff]
      have hq2 : q.2 = (p n).2 + s * (t + c) := by simp [q]
      rw [hq2]
      nlinarith
    have hq_norm : ‖q - p n‖ < δ := by
      have hqsub : q - p n = s • (v, t + c) := by simp [q]
      rw [hqsub, norm_smul, Real.norm_of_nonneg hs_pos.le]
      calc s * ‖(v, t + c)‖
          ≤ (δ / (2 * Nnorm)) * Nnorm := by
            gcongr
            · exact (min_le_left _ _).trans (min_le_right _ _)
            · dsimp [Nnorm]; linarith
        _ = δ / 2 := by field_simp [hNnorm_pos.ne']
        _ < δ := half_lt_self hδ
    have hineq := hball_n q hq_epi hq_norm
    have hqsub : q - p n = s • (v, t + c) := by simp [q]
    rw [hqsub, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hs_pos.le] at hineq
    have hrhs_le : Φ (v, t + c) / (4 * Nnorm) * (s * ‖(v, t + c)‖) ≤
        s * (Φ (v, t + c) / 4) := by
      calc Φ (v, t + c) / (4 * Nnorm) * (s * ‖(v, t + c)‖)
          ≤ Φ (v, t + c) / (4 * Nnorm) * (s * Nnorm) := by
            gcongr; dsimp [Nnorm]; linarith
        _ = s * (Φ (v, t + c) / 4) := by field_simp [hNnorm_pos.ne']
    nlinarith
  -- From `∀ v t, g' v ≤ t → Φ (v, t) ≤ 0`, deduce `Φ ∈ frechetNormalCone (epigraph g) (x, g x)`.
  have hΦ_snd_nonpos : Φ (0, 1) ≤ 0 := hΦ_le 0 1 (by simp)
  have hΦ_line : ∀ v : E, Φ (v, g' v) = 0 := fun v ↦ by
    have h1 : Φ (v, g' v) ≤ 0 := hΦ_le v (g' v) le_rfl
    have h2 : Φ (-v, g' (-v)) ≤ 0 := hΦ_le (-v) (g' (-v)) le_rfl
    have hneg : (-v, g' (-v)) = -(v, g' v) := by ext <;> simp
    rw [hneg, map_neg] at h2
    linarith
  have hΦ_formula : ∀ p : E × ℝ, Φ p = Φ (0, 1) * (p.2 - g' p.1) := fun ⟨v, t⟩ ↦ by
    have hdecomp : (v, t) = (v, g' v) + (t - g' v) • (0, 1) := by ext <;> simp
    rw [hdecomp, map_add, map_smul, hΦ_line v, zero_add, smul_eq_mul, mul_comm]
    simp
  rw [mem_frechetNormalCone_iff_exists_pos]
  refine ⟨by simp [mem_epigraph_iff], fun ε hε ↦ ?_⟩
  let C : ℝ := |Φ (0, 1)| + 1
  have hC : 0 < C := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hg.hasFDerivAt.isLittleO.bound (div_pos hε hC))
  refine ⟨δ, hδ, fun p hp hpnorm ↦ ?_⟩
  have hp1 : ‖p.1 - x‖ < δ := (norm_fst_le (p - (x, g x))).trans_lt hpnorm
  have hrem := hball (Metric.mem_ball.2 (by rwa [dist_eq_norm]))
  have hge : g p.1 ≤ p.2 := by simpa [mem_epigraph_iff] using hp
  have hdiff_ge : -(ε / C) * ‖p.1 - x‖ ≤ g p.1 - g x - g' (p.1 - x) := by
    have h1 := (abs_le.1 (by simpa [Real.norm_eq_abs] using hrem)).1
    have hlin : g' (p.1 - x) = g' p.1 - g' x := map_sub g' p.1 x
    linarith
  have hsub_ge : -(ε / C) * ‖p.1 - x‖ ≤ (p.2 - g x) - g' (p.1 - x) := by linarith
  have hΦ_val : Φ (p - (x, g x)) = Φ (0, 1) * ((p.2 - g x) - g' (p.1 - x)) := by
    exact hΦ_formula (p - (x, g x))
  rw [hΦ_val]
  have h1 : Φ (0, 1) * ((p.2 - g x) - g' (p.1 - x)) ≤
      (-Φ (0, 1)) * ((ε / C) * ‖p.1 - x‖) := by
    nlinarith
  have h2 : (-Φ (0, 1)) / C ≤ 1 := by
    rw [div_le_one hC]
    have habs : -Φ (0, 1) = |Φ (0, 1)| := (abs_of_nonpos hΦ_snd_nonpos).symm
    dsimp [C]; linarith
  have hfst : ‖p.1 - x‖ ≤ ‖p - (x, g x)‖ := norm_fst_le (p - (x, g x))
  calc Φ (0, 1) * ((p.2 - g x) - g' (p.1 - x))
      ≤ (-Φ (0, 1)) * ((ε / C) * ‖p.1 - x‖) := h1
    _ = ((-Φ (0, 1)) / C) * (ε * ‖p.1 - x‖) := by
          have hC0 : C ≠ 0 := hC.ne'
          field_simp [hC0]
    _ ≤ 1 * (ε * ‖p - (x, g x)‖) := by gcongr
    _ = ε * ‖p - (x, g x)‖ := one_mul _

end SubdiffRegularity

section InnerSubdiffRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Subdifferential regularity forces `innerLimitingSubdiff` to agree with `innerFrechetSubdiff`. -/
theorem IsLowerSubdiffRegularAt.innerLimitingSubdiff_eq_innerFrechetSubdiff {f : H → EReal} {x : H}
    (h : IsLowerSubdiffRegularAt f x) :
    innerLimitingSubdiff f x = innerFrechetSubdiff f x := by
  ext g
  rw [mem_innerLimitingSubdiff_iff, mem_innerFrechetSubdiff_iff,
    h.limitingSubdiff_eq_frechetSubdiff]

/-- On a finite-dimensional real inner product space, subdifferential regularity of a locally
Lipschitz function implies `clarkeGradSubdiff f x = innerLimitingSubdiff f x`. -/
theorem clarkeGradSubdiff_eq_innerLimitingSubdiff_of_isLowerSubdiffRegularAt [FiniteDimensional ℝ H]
    {f : H → ℝ} {x : H} (hf_lip : IsLocallyLipschitzAt f x)
    (hf_reg : IsLowerSubdiffRegularAt (fun z ↦ (f z : EReal)) x) :
    clarkeGradSubdiff f x = innerLimitingSubdiff (fun z ↦ (f z : EReal)) x := by
  rw [clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hf_lip,
    hf_reg.innerLimitingSubdiff_eq_innerFrechetSubdiff,
    (convex_innerFrechetSubdiff _ x).convexHull_eq]

/-- On a finite-dimensional real inner product space, subdifferential regularity of a locally
Lipschitz function implies `clarkeGradSubdiff f x = innerFrechetSubdiff f x`. -/
theorem clarkeGradSubdiff_eq_innerFrechetSubdiff_of_isLowerSubdiffRegularAt [FiniteDimensional ℝ H]
    {f : H → ℝ} {x : H} (hf_lip : IsLocallyLipschitzAt f x)
    (hf_reg : IsLowerSubdiffRegularAt (fun z ↦ (f z : EReal)) x) :
    clarkeGradSubdiff f x = innerFrechetSubdiff (fun z ↦ (f z : EReal)) x := by
  rw [clarkeGradSubdiff_eq_innerLimitingSubdiff_of_isLowerSubdiffRegularAt hf_lip hf_reg,
    hf_reg.innerLimitingSubdiff_eq_innerFrechetSubdiff]

end InnerSubdiffRegularity

/-! ### Section 2: Difference-Quotient Characterizations and Upper Subdifferentials -/

section UpperSubdiffDefs

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The upper Fréchet (regular) subdifferential (superdifferential) of `f : E → EReal` at `x : E`,
defined as `-frechetSubdiff (fun z ↦ -f z) x`. -/
noncomputable def upperFrechetSubdiff (f : E → EReal) (x : E) : Set (E →L[ℝ] ℝ) :=
  -frechetSubdiff (-f) x

/-- Definitional unfolding of `VariationalAnalysis.upperFrechetSubdiff`. -/
theorem upperFrechetSubdiff_def (f : E → EReal) (x : E) :
    upperFrechetSubdiff f x = -frechetSubdiff (-f) x := rfl

/-- Membership characterization for `VariationalAnalysis.upperFrechetSubdiff`. -/
@[simp, grind =]
theorem mem_upperFrechetSubdiff_iff {f : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ upperFrechetSubdiff f x ↔ -ξ ∈ frechetSubdiff (-f) x := Iff.rfl

/-- The upper Fréchet subdifferential is contained in the upper limiting subdifferential
`VariationalAnalysis.upperSubdiff`. -/
theorem upperFrechetSubdiff_subset_upperSubdiff (f : E → EReal) (x : E) :
    upperFrechetSubdiff f x ⊆ upperSubdiff f x :=
  fun _ hξ ↦ frechetSubdiff_subset_limitingSubdiff (-f) x hξ

/-- At every point `x : E`, `upperFrechetSubdiff f x` is norm-closed. -/
theorem isClosed_upperFrechetSubdiff (f : E → EReal) (x : E) :
    IsClosed (upperFrechetSubdiff f x) :=
  (isClosed_frechetSubdiff (-f) x).preimage continuous_neg

/-- At every point `x : E`, `upperFrechetSubdiff f x` is convex. -/
theorem convex_upperFrechetSubdiff (f : E → EReal) (x : E) :
    Convex ℝ (upperFrechetSubdiff f x) :=
  (convex_frechetSubdiff (-f) x).neg

end UpperSubdiffDefs

section UpperSubdiffRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An extended-real functional `f : E → EReal` is *upper subdifferentially regular* at `x : E` if
`-f` is subdifferentially regular at `x`. -/
def IsUpperSubdiffRegularAt (f : E → EReal) (x : E) : Prop :=
  IsLowerSubdiffRegularAt (-f) x

/-- Definitional unfolding of `VariationalAnalysis.IsUpperSubdiffRegularAt`. -/
theorem isUpperSubdiffRegularAt_def (f : E → EReal) (x : E) :
    IsUpperSubdiffRegularAt f x = IsLowerSubdiffRegularAt (-f) x := rfl

/-- Logical characterization of `VariationalAnalysis.IsUpperSubdiffRegularAt`. -/
@[simp, grind =]
theorem isUpperSubdiffRegularAt_iff {f : E → EReal} {x : E} :
    IsUpperSubdiffRegularAt f x ↔ IsLowerSubdiffRegularAt (-f) x := Iff.rfl

/-- Upper subdifferential regularity forces `upperSubdiff` to equal `upperFrechetSubdiff`. -/
theorem IsUpperSubdiffRegularAt.upperSubdiff_eq_upperFrechetSubdiff {f : E → EReal} {x : E}
    (h : IsUpperSubdiffRegularAt f x) :
    upperSubdiff f x = upperFrechetSubdiff f x := by
  ext ξ
  rw [mem_upperSubdiff_iff, mem_upperFrechetSubdiff_iff, h.limitingSubdiff_eq_frechetSubdiff]

/-- A real-valued function concave on a neighborhood `U ∈ 𝓝 x` is upper subdifferentially regular
at `x`. -/
theorem isUpperSubdiffRegularAt_coe_of_concaveOn_nhds {r : E → ℝ} {U : Set E} {x : E}
    (hU : U ∈ 𝓝 x) (hconc : ConcaveOn ℝ U r) :
    IsUpperSubdiffRegularAt (fun z ↦ (r z : EReal)) x := by
  rw [isUpperSubdiffRegularAt_iff]
  have hfun : -(fun z ↦ (r z : EReal)) = fun z ↦ (((-r) z : ℝ) : EReal) := by
    ext z; simp [← EReal.coe_neg]
  rw [hfun]
  exact isLowerSubdiffRegularAt_coe_of_convexOn_nhds hU hconc.neg

end UpperSubdiffRegularity

section InnerUpperSubdiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Hilbert-space upper Fréchet (regular) subdifferential of `f : H → EReal` at `x : H`,
defined as `-innerFrechetSubdiff (-f) x`. -/
noncomputable def innerUpperFrechetSubdiff (f : H → EReal) (x : H) : Set H :=
  -innerFrechetSubdiff (-f) x

/-- Definitional unfolding of `VariationalAnalysis.innerUpperFrechetSubdiff`. -/
theorem innerUpperFrechetSubdiff_def (f : H → EReal) (x : H) :
    innerUpperFrechetSubdiff f x = -innerFrechetSubdiff (-f) x := rfl

/-- Membership characterization for `VariationalAnalysis.innerUpperFrechetSubdiff`. -/
@[simp, grind =]
theorem mem_innerUpperFrechetSubdiff_iff {f : H → EReal} {x g : H} :
    g ∈ innerUpperFrechetSubdiff f x ↔ -g ∈ innerFrechetSubdiff (-f) x := Iff.rfl

/-- Containment `innerUpperFrechetSubdiff f x ⊆ innerUpperSubdiff f x`. -/
theorem innerUpperFrechetSubdiff_subset_innerUpperSubdiff (f : H → EReal) (x : H) :
    innerUpperFrechetSubdiff f x ⊆ innerUpperSubdiff f x := by
  intro g hg
  rw [mem_innerUpperSubdiff_iff_neg_mem_innerLimitingSubdiff]
  exact innerFrechetSubdiff_subset_innerLimitingSubdiff (-f) x hg

/-- At every point `x : H`, `innerUpperFrechetSubdiff f x` is norm-closed. -/
theorem isClosed_innerUpperFrechetSubdiff (f : H → EReal) (x : H) :
    IsClosed (innerUpperFrechetSubdiff f x) :=
  (isClosed_innerFrechetSubdiff (-f) x).preimage continuous_neg

/-- At every point `x : H`, `innerUpperFrechetSubdiff f x` is convex. -/
theorem convex_innerUpperFrechetSubdiff (f : H → EReal) (x : H) :
    Convex ℝ (innerUpperFrechetSubdiff f x) :=
  (convex_innerFrechetSubdiff (-f) x).neg

/-- Difference-quotient `liminf` characterization of `innerFrechetSubdiff` for real-valued
functions on a nontrivial real inner product space (Rockafellar–Wets 8.3). -/
theorem mem_innerFrechetSubdiff_coe_iff_liminf [Nontrivial H] {r : H → ℝ} {x g : H} :
    g ∈ innerFrechetSubdiff (fun z ↦ (r z : EReal)) x ↔
      (0 : EReal) ≤ Filter.liminf
        (fun y ↦ (((r y - r x - ⟪g, y - x⟫_ℝ) / ‖y - x‖ : ℝ) : EReal)) (𝓝[≠] x) := by
  have hne : (𝓝[≠] x).NeBot := by
    rw [nhdsWithin_neBot]
    intro U hU
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    let y : H := x + (δ / (2 * ‖v‖)) • v
    refine ⟨y, hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show y - x = (δ / (2 * ‖v‖)) • v by simp [y],
        norm_smul, Real.norm_of_nonneg (div_nonneg hδ.le (by positivity))]
      have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
      calc δ / (2 * ‖v‖) * ‖v‖ = δ / 2 := by field_simp [hnv.ne']
        _ < δ := half_lt_self hδ
    · simp only [mem_compl_iff, mem_singleton_iff]
      intro hyx
      have hsmul : (δ / (2 * ‖v‖)) • v = 0 := by
        have := sub_eq_zero.2 hyx; simpa [y] using this
      rcases smul_eq_zero.1 hsmul with hc | hv0
      · exact (div_pos hδ (by positivity : 0 < 2 * ‖v‖)).ne' hc
      · exact hv hv0
  let q : H → EReal := fun y ↦ (((r y - r x - ⟪g, y - x⟫_ℝ) / ‖y - x‖ : ℝ) : EReal)
  rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_coe_iff]
  constructor
  · intro h
    rw [← EReal.le_of_forall_lt_iff_le]
    intro (c : ℝ) hc
    by_cases hε : 0 < -c
    · have hev := (h (-c) hε).filter_mono (nhdsWithin_le_nhds (s := ({x}ᶜ : Set H)))
      have hev_le : ∀ᶠ y in 𝓝[≠] x, (c : EReal) ≤ q y := by
        filter_upwards [hev, self_mem_nhdsWithin (s := ({x}ᶜ : Set H))] with y hy hyne
        have hyx : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyne)
        simp only [q, innerSL_apply_apply] at hy ⊢
        rw [EReal.coe_le_coe_iff, le_div_iff₀ hyx]
        linarith
      rw [Filter.liminf_eq] at hc
      exact False.elim (not_le_of_gt hc (le_sSup hev_le))
    · push Not at hε
      exact EReal.coe_le_coe_iff.2 (by linarith)
  · intro h ε hε
    have hlt : ((-ε : ℝ) : EReal) < Filter.liminf q (𝓝[≠] x) :=
      (EReal.coe_lt_coe_iff.2 (neg_lt_zero.2 hε)).trans_le h
    have hev : ∀ᶠ y in 𝓝[≠] x, ((-ε : ℝ) : EReal) < q y :=
      Filter.eventually_lt_of_lt_liminf hlt
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with y hy
    by_cases hyx : y = x
    · subst hyx; simp
    · have hlt_y := hy hyx
      have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
      simp only [q, EReal.coe_lt_coe_iff, lt_div_iff₀ hpos] at hlt_y
      simp only [innerSL_apply_apply]
      linarith

/-- Difference-quotient `limsup` characterization of `innerUpperFrechetSubdiff` for real-valued
functions on a nontrivial real inner product space (Mordukhovich 2004). -/
theorem mem_innerUpperFrechetSubdiff_coe_iff_limsup [Nontrivial H] {r : H → ℝ} {x g : H} :
    g ∈ innerUpperFrechetSubdiff (fun z ↦ (r z : EReal)) x ↔
      Filter.limsup
        (fun y ↦ (((r y - r x - ⟪g, y - x⟫_ℝ) / ‖y - x‖ : ℝ) : EReal)) (𝓝[≠] x) ≤ (0 : EReal) := by
  have hfun : -(fun z ↦ (r z : EReal)) = fun z ↦ (((-r) z : ℝ) : EReal) := by
    ext z; simp [← EReal.coe_neg]
  rw [mem_innerUpperFrechetSubdiff_iff, hfun, mem_innerFrechetSubdiff_coe_iff_liminf]
  have hq : (fun y ↦ ((((-r) y - (-r) x - ⟪-g, y - x⟫_ℝ) / ‖y - x‖ : ℝ) : EReal)) =
      fun y ↦ -(((r y - r x - ⟪g, y - x⟫_ℝ) / ‖y - x‖ : ℝ) : EReal) := by
    ext y
    rw [ereal_neg_coe]
    congr 1
    simp only [Pi.neg_apply, inner_neg_left]
    ring
  rw [hq]
  have hlim_neg : ∀ u : H → EReal,
      Filter.liminf (fun y ↦ -u y) (𝓝[≠] x) = -Filter.limsup u (𝓝[≠] x) := fun u ↦ by
    rw [Filter.liminf_eq, Filter.limsup_eq]
    have hset : {a : EReal | ∀ᶠ y in 𝓝[≠] x, a ≤ -u y} =
        Neg.neg '' {b : EReal | ∀ᶠ y in 𝓝[≠] x, u y ≤ b} := by
      ext a
      simp only [mem_ofPred_eq, mem_image]
      constructor
      · intro ha
        refine ⟨-a, ?_, ereal_neg_neg a⟩
        exact ha.mono fun y hy ↦ by rwa [← EReal.neg_le_neg_iff, ereal_neg_neg]
      · rintro ⟨b, hb, rfl⟩
        exact hb.mono fun y hy ↦ EReal.neg_le_neg_iff.2 hy
    rw [hset]
    apply le_antisymm
    · refine sSup_le ?_
      rintro a ⟨b, hb, rfl⟩
      exact EReal.neg_le_neg_iff.2 (sInf_le hb)
    · rw [← EReal.neg_le_neg_iff, ereal_neg_neg]
      refine le_sInf fun b hb ↦ ?_
      have hneg_le : -b ≤ sSup (Neg.neg '' {b : EReal | ∀ᶠ y in 𝓝[≠] x, u y ≤ b}) :=
        le_sSup ⟨b, hb, rfl⟩
      rwa [← EReal.neg_le_neg_iff, ereal_neg_neg] at hneg_le
  rw [hlim_neg]
  exact ⟨fun h ↦ by simpa [ereal_neg_neg] using EReal.neg_le_neg_iff.2 h,
    fun h ↦ by simpa [ereal_neg_neg] using EReal.neg_le_neg_iff.2 h⟩

/-- Upper subdifferential regularity forces `innerUpperSubdiff` to equal
`innerUpperFrechetSubdiff`. -/
theorem IsUpperSubdiffRegularAt.innerUpperSubdiff_eq_innerUpperFrechetSubdiff
    {f : H → EReal} {x : H} (h : IsUpperSubdiffRegularAt f x) :
    innerUpperSubdiff f x = innerUpperFrechetSubdiff f x := by
  ext g
  rw [mem_innerUpperSubdiff_iff_neg_mem_innerLimitingSubdiff, mem_innerUpperFrechetSubdiff_iff,
    h.innerLimitingSubdiff_eq_innerFrechetSubdiff]

/-- On a finite-dimensional real inner product space, upper subdifferential regularity of a locally
Lipschitz function implies `clarkeGradSubdiff r x = innerUpperSubdiff r x`. -/
theorem clarkeGradSubdiff_eq_innerUpperSubdiff_of_isUpperSubdiffRegularAt
    [FiniteDimensional ℝ H] {r : H → ℝ} {x : H} (hr_lip : IsLocallyLipschitzAt r x)
    (hr_reg : IsUpperSubdiffRegularAt (fun z ↦ (r z : EReal)) x) :
    clarkeGradSubdiff r x = innerUpperSubdiff (fun z ↦ (r z : EReal)) x := by
  have hneg_fun : -(fun z ↦ (r z : EReal)) = fun z ↦ (((-r) z : ℝ) : EReal) := by
    ext z; simp [← EReal.coe_neg]
  have hneg_reg : IsLowerSubdiffRegularAt (fun z ↦ (((-r) z : ℝ) : EReal)) x := by
    rwa [isUpperSubdiffRegularAt_iff, hneg_fun] at hr_reg
  have hcl :=
    clarkeGradSubdiff_eq_innerLimitingSubdiff_of_isLowerSubdiffRegularAt hr_lip.neg hneg_reg
  rw [clarkeGradSubdiff_neg] at hcl
  ext g
  rw [show g ∈ clarkeGradSubdiff r x ↔ -g ∈ -clarkeGradSubdiff r x from by simp [Set.mem_neg],
    hcl, mem_innerUpperSubdiff_iff_neg_mem_innerLimitingSubdiff, hneg_fun]

/-- On a finite-dimensional real inner product space, upper subdifferential regularity of a locally
Lipschitz function implies `clarkeGradSubdiff r x = innerUpperFrechetSubdiff r x`. -/
theorem clarkeGradSubdiff_eq_innerUpperFrechetSubdiff_of_isUpperSubdiffRegularAt
    [FiniteDimensional ℝ H] {r : H → ℝ} {x : H} (hr_lip : IsLocallyLipschitzAt r x)
    (hr_reg : IsUpperSubdiffRegularAt (fun z ↦ (r z : EReal)) x) :
    clarkeGradSubdiff r x = innerUpperFrechetSubdiff (fun z ↦ (r z : EReal)) x := by
  rw [clarkeGradSubdiff_eq_innerUpperSubdiff_of_isUpperSubdiffRegularAt hr_lip hr_reg,
    hr_reg.innerUpperSubdiff_eq_innerUpperFrechetSubdiff]

end InnerUpperSubdiff

/-! ### Section 3: Lower-$C^1$/Upper-$C^1$ and Lower-$C^2$/Upper-$C^2$ Functions -/

section LowerUpperC12

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A real-valued function `r : H → ℝ` is *lower-$C^1$* at `xBar` (Rockafellar–Wets 10.29) if
near `xBar` every limiting subgradient supports `r` up to uniformly small linear error. -/
def IsLowerC1At (r : H → ℝ) (xBar : H) : Prop :=
  ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ),
    ∀ x ∈ Metric.closedBall xBar ρ, ∀ x' ∈ Metric.closedBall xBar ρ,
      ∀ g ∈ innerLimitingSubdiff (fun z ↦ (r z : EReal)) x,
        r x' - r x - ⟪g, x' - x⟫_ℝ ≥ -ε * ‖x' - x‖

/-- Definitional unfolding of `VariationalAnalysis.IsLowerC1At`. -/
theorem isLowerC1At_def (r : H → ℝ) (xBar : H) :
    IsLowerC1At r xBar =
      (∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ),
        ∀ x ∈ Metric.closedBall xBar ρ, ∀ x' ∈ Metric.closedBall xBar ρ,
          ∀ g ∈ innerLimitingSubdiff (fun z ↦ (r z : EReal)) x,
            r x' - r x - ⟪g, x' - x⟫_ℝ ≥ -ε * ‖x' - x‖) := rfl

/-- Logical characterization of `VariationalAnalysis.IsLowerC1At`. -/
@[simp, grind =]
theorem isLowerC1At_iff {r : H → ℝ} {xBar : H} :
    IsLowerC1At r xBar ↔
      ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ),
        ∀ x ∈ Metric.closedBall xBar ρ, ∀ x' ∈ Metric.closedBall xBar ρ,
          ∀ g ∈ innerLimitingSubdiff (fun z ↦ (r z : EReal)) x,
            r x' - r x - ⟪g, x' - x⟫_ℝ ≥ -ε * ‖x' - x‖ := Iff.rfl

/-- A real-valued function `r : H → ℝ` is *upper-$C^1$* at `xBar` if `-r` is lower-$C^1$ at
`xBar`. -/
def IsUpperC1At (r : H → ℝ) (xBar : H) : Prop :=
  IsLowerC1At (-r) xBar

/-- Definitional unfolding of `VariationalAnalysis.IsUpperC1At`. -/
theorem isUpperC1At_def (r : H → ℝ) (xBar : H) :
    IsUpperC1At r xBar = IsLowerC1At (-r) xBar := rfl

/-- Logical characterization of `VariationalAnalysis.IsUpperC1At`. -/
@[simp, grind =]
theorem isUpperC1At_iff {r : H → ℝ} {xBar : H} :
    IsUpperC1At r xBar ↔ IsLowerC1At (-r) xBar := Iff.rfl

/-- A real-valued function `r : H → ℝ` is *lower-$C^2$* on `O : Set H` (Rockafellar–Wets 10.33)
if `O` is open and every `xBar ∈ O` admits a neighborhood `V ⊆ O` and threshold `ρ₀ > 0` such
that `x ↦ r x + (ρ / 2) * ‖x‖ ^ 2` is convex on `V` for all `ρ > ρ₀`. -/
def IsLowerC2On (O : Set H) (r : H → ℝ) : Prop :=
  IsOpen O ∧ ∀ xBar ∈ O, ∃ V ∈ 𝓝 xBar, V ⊆ O ∧
    ∃ ρ₀ > (0 : ℝ), ∀ ρ > ρ₀, ConvexOn ℝ V (fun x ↦ r x + (ρ / 2) * ‖x‖ ^ 2)

/-- Definitional unfolding of `VariationalAnalysis.IsLowerC2On`. -/
theorem isLowerC2On_def (O : Set H) (r : H → ℝ) :
    IsLowerC2On O r =
      (IsOpen O ∧ ∀ xBar ∈ O, ∃ V ∈ 𝓝 xBar, V ⊆ O ∧
        ∃ ρ₀ > (0 : ℝ), ∀ ρ > ρ₀, ConvexOn ℝ V (fun x ↦ r x + (ρ / 2) * ‖x‖ ^ 2)) := rfl

/-- Logical characterization of `VariationalAnalysis.IsLowerC2On`. -/
@[simp, grind =]
theorem isLowerC2On_iff {O : Set H} {r : H → ℝ} :
    IsLowerC2On O r ↔
      IsOpen O ∧ ∀ xBar ∈ O, ∃ V ∈ 𝓝 xBar, V ⊆ O ∧
        ∃ ρ₀ > (0 : ℝ), ∀ ρ > ρ₀, ConvexOn ℝ V (fun x ↦ r x + (ρ / 2) * ‖x‖ ^ 2) := Iff.rfl

/-- A real-valued function `r : H → ℝ` is *upper-$C^2$* on `O : Set H` if `-r` is lower-$C^2$ on
`O`. -/
def IsUpperC2On (O : Set H) (r : H → ℝ) : Prop :=
  IsLowerC2On O (-r)

/-- Definitional unfolding of `VariationalAnalysis.IsUpperC2On`. -/
theorem isUpperC2On_def (O : Set H) (r : H → ℝ) :
    IsUpperC2On O r = IsLowerC2On O (-r) := rfl

/-- Logical characterization of `VariationalAnalysis.IsUpperC2On`. -/
@[simp, grind =]
theorem isUpperC2On_iff {O : Set H} {r : H → ℝ} :
    IsUpperC2On O r ↔ IsLowerC2On O (-r) := Iff.rfl

/-- Every `ρ₀`-weakly convex function on an open set `O` is lower-$C^2$ on `O`. -/
theorem isLowerC2On_of_isWeaklyConvexOn {ρ₀ : ℝ} {O : Set H} {r : H → ℝ}
    (hO : IsOpen O) (hr : NonsmoothOptimization.IsWeaklyConvexOn ρ₀ O r) :
    IsLowerC2On O r := by
  refine ⟨hO, fun xBar hxBar ↦ ⟨O, hO.mem_nhds hxBar, Subset.rfl, max ρ₀ 1, by positivity,
    fun ρ hρ ↦ ?_⟩⟩
  have hle : ρ₀ ≤ ρ := (le_max_left ρ₀ 1).trans hρ.le
  exact (NonsmoothOptimization.isWeaklyConvexOn_iff.1 (hr.mono hle))

/-- Every `ρ₀`-weakly concave function on an open set `O` is upper-$C^2$ on `O`. -/
theorem isUpperC2On_of_isWeaklyConcaveOn {ρ₀ : ℝ} {O : Set H} {r : H → ℝ}
    (hO : IsOpen O) (hr : NonsmoothOptimization.IsWeaklyConcaveOn ρ₀ O r) :
    IsUpperC2On O r :=
  isLowerC2On_of_isWeaklyConvexOn hO hr.neg

/-- A compact-indexed pointwise infimum of uniformly `ρ₀`-weakly concave functions on a convex set
`O` is `ρ₀`-weakly concave on `O`. -/
theorem isWeaklyConcaveOn_sInf_of_compact {ι : Type*} [TopologicalSpace ι] {T : Set ι}
    (hT_ne : T.Nonempty) (hT_comp : IsCompact T) {O : Set H} (hO_conv : Convex ℝ O)
    {p : ι → H → ℝ} {ρ₀ : ℝ}
    (hp_wc : ∀ t ∈ T, NonsmoothOptimization.IsWeaklyConcaveOn ρ₀ O (p t))
    (hp_cont : ∀ x ∈ O, ContinuousOn (fun t ↦ p t x) T) :
    NonsmoothOptimization.IsWeaklyConcaveOn ρ₀ O
      (fun x ↦ sInf ((fun t ↦ p t x) '' T)) := by
  have : Nonempty T := hT_ne.to_subtype
  have hrange : ∀ x : H, ((fun t ↦ p t x) '' T) = Set.range (fun t : T ↦ p t.1 x) := by
    intro x; ext y; simp [Set.mem_image, Set.mem_range]
  have hfun : (fun x ↦ sInf ((fun t ↦ p t x) '' T)) = fun x ↦ ⨅ t : T, p t.1 x := by
    ext x; rw [hrange x]; rfl
  rw [hfun]
  refine NonsmoothOptimization.IsWeaklyConcaveOn.iInf hO_conv (fun t ↦ hp_wc t.1 t.2) fun x hx ↦ ?_
  rw [← hrange x]
  exact (hT_comp.image_of_continuousOn (hp_cont x hx)).bddBelow

/-- A compact-indexed pointwise infimum of uniformly `ρ₀`-weakly concave functions on an open
convex set `O` is upper-$C^2$ on `O`. -/
theorem isUpperC2On_sInf_of_compact {ι : Type*} [TopologicalSpace ι] {T : Set ι}
    (hT_ne : T.Nonempty) (hT_comp : IsCompact T) {O : Set H} (hO_open : IsOpen O)
    (hO_conv : Convex ℝ O) {p : ι → H → ℝ} {ρ₀ : ℝ}
    (hp_wc : ∀ t ∈ T, NonsmoothOptimization.IsWeaklyConcaveOn ρ₀ O (p t))
    (hp_cont : ∀ x ∈ O, ContinuousOn (fun t ↦ p t x) T) :
    IsUpperC2On O (fun x ↦ sInf ((fun t ↦ p t x) '' T)) :=
  isUpperC2On_of_isWeaklyConcaveOn hO_open
    (isWeaklyConcaveOn_sInf_of_compact hT_ne hT_comp hO_conv hp_wc hp_cont)

/-- Every lower-$C^2$ function on an open set `O` is subdifferentially regular at every `xBar ∈ O`
(Rockafellar–Wets Theorem 10.33). -/
theorem IsLowerC2On.isLowerSubdiffRegularAt {O : Set H} {r : H → ℝ}
    (hr : IsLowerC2On O r) {xBar : H} (hxBar : xBar ∈ O) :
    IsLowerSubdiffRegularAt (fun z ↦ (r z : EReal)) xBar := by
  obtain ⟨_, hloc⟩ := hr
  obtain ⟨V, hV_nhds, _, ρ₀, _, hconv⟩ := hloc xBar hxBar
  let ρ : ℝ := ρ₀ + 1
  have hρ_gt : ρ₀ < ρ := by dsimp [ρ]; linarith
  have hconv_reg : IsLowerSubdiffRegularAt (fun z ↦ ((r z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) xBar :=
    isLowerSubdiffRegularAt_coe_of_convexOn_nhds hV_nhds (hconv ρ hρ_gt)
  have hquad_c1 : ContDiffAt ℝ 1 (fun z : H ↦ -((ρ / 2) * ‖z‖ ^ 2)) xBar := by
    have hnsq : ContDiff ℝ 1 (fun z : H ↦ ‖z‖ ^ 2) := (contDiff_norm_sq ℝ).of_le le_top
    exact ((contDiff_const.mul hnsq).neg).contDiffAt
  have hadd := isLowerSubdiffRegularAt_add_coe_of_contDiffAt hconv_reg hquad_c1
  have hfun : (fun z ↦ ((r z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) +
      ((-((ρ / 2) * ‖z‖ ^ 2) : ℝ) : EReal)) = fun z ↦ (r z : EReal) := by
    ext z; rw [← EReal.coe_add]; congr 1; ring
  rwa [hfun] at hadd

/-- Every upper-$C^2$ function on an open set `O` is upper subdifferentially regular at every
`xBar ∈ O`. -/
theorem IsUpperC2On.isUpperSubdiffRegularAt {O : Set H} {r : H → ℝ}
    (hr : IsUpperC2On O r) {xBar : H} (hxBar : xBar ∈ O) :
    IsUpperSubdiffRegularAt (fun z ↦ (r z : EReal)) xBar := by
  rw [isUpperSubdiffRegularAt_iff]
  have hfun : -(fun z ↦ (r z : EReal)) = fun z ↦ (((-r) z : ℝ) : EReal) := by
    ext z; simp [← EReal.coe_neg]
  rw [hfun]
  exact IsLowerC2On.isLowerSubdiffRegularAt hr hxBar

private lemma convexOn_ball_subgradient_le {q : H → ℝ} {x₀ x y g : H} {δ : ℝ}
    (hconv : ConvexOn ℝ (Metric.ball x₀ δ) q) (hx : x ∈ Metric.ball x₀ δ)
    (hy : y ∈ Metric.ball x₀ δ) (hg : g ∈ innerFrechetSubdiff (fun z ↦ (q z : EReal)) x) :
    q x + ⟪g, y - x⟫_ℝ ≤ q y := by
  by_cases hyx : y = x
  · subst hyx; simp
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
  rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_coe_iff] at hg
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hg (ε / ‖y - x‖) (div_pos hε hpos))
  let t : ℝ := min (r / (2 * ‖y - x‖)) 1
  have ht_pos : 0 < t := lt_min (div_pos hr (by positivity)) one_pos
  have ht_le : t ≤ 1 := min_le_right _ _
  let z : H := (1 - t) • x + t • y
  have hz_sub : z - x = t • (y - x) := by dsimp [z]; rw [sub_smul, one_smul, smul_sub]; abel
  have hz_ball : z ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, hz_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    calc t * ‖y - x‖ ≤ (r / (2 * ‖y - x‖)) * ‖y - x‖ := by gcongr; exact min_le_left _ _
      _ = r / 2 := by field_simp [hpos.ne']
      _ < r := half_lt_self hr
  have hfrech : q x + ⟪g, z - x⟫_ℝ - ε / ‖y - x‖ * ‖z - x‖ ≤ q z := hball hz_ball
  rw [hz_sub, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at hfrech
  have hsec := hconv.2 hx hy (sub_nonneg.2 ht_le) ht_pos.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hsec
  have hcomb : q x + t * ⟪g, y - x⟫_ℝ - (ε / ‖y - x‖) * (t * ‖y - x‖) ≤
      (1 - t) * q x + t * q y := hfrech.trans hsec
  have hsimp : (ε / ‖y - x‖) * (t * ‖y - x‖) = t * ε := by field_simp [hpos.ne']
  rw [hsimp] at hcomb
  exact le_of_mul_le_mul_left (by linarith) ht_pos

private lemma mem_innerFrechetSubdiff_add_half_norm_sq {f : H → ℝ} {x g : H} (ρ : ℝ) :
    g ∈ innerFrechetSubdiff (fun z ↦ (f z : EReal)) x ↔
      g + ρ • x ∈ innerFrechetSubdiff (fun z ↦ ((f z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) x := by
  have hq : HasFDerivAt (fun z : H ↦ (ρ / 2) * ‖z‖ ^ 2) (innerSL ℝ (ρ • x)) x := by
    refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (ρ / 2)).congr_fderiv ?_
    ext v; simp; ring
  have hfun : (fun z ↦ ((f z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) =
      fun z ↦ (f z : EReal) + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := by ext z; rw [EReal.coe_add]
  rw [mem_innerFrechetSubdiff_iff, mem_innerFrechetSubdiff_iff, hfun,
    mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hq, map_add, add_sub_cancel_right]

private lemma isLocallyLipschitzAt_of_convexOn_continuousOn_ball {q : H → ℝ} {x₀ : H} {δ : ℝ}
    (hconv : ConvexOn ℝ (Metric.ball x₀ δ) q)
    (hcont : ContinuousOn q (Metric.ball x₀ δ)) {x : H} (hx : x ∈ Metric.ball x₀ δ) :
    IsLocallyLipschitzAt q x := by
  have hx_open : IsOpen (Metric.ball x₀ δ) := Metric.isOpen_ball
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 (hx_open.mem_nhds hx)
  have hcont_x : ContinuousAt q x := hcont.continuousAt (hx_open.mem_nhds hx)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1
    (hcont_x.tendsto.eventually (Metric.ball_mem_nhds (q x) one_pos))
  let r : ℝ := min (r₁ / 2) (r₂ / 2)
  have hr : 0 < r := lt_min (half_pos hr₁) (half_pos hr₂)
  have h2r_sub : Metric.ball x (2 * r) ⊆ Metric.ball x₀ δ := fun z hz ↦
    hball₁ (Metric.mem_ball.2 ((Metric.mem_ball.1 hz).trans_le (by
      have := min_le_left (r₁ / 2) (r₂ / 2); linarith)))
  have h2r_bd : ∀ z ∈ Metric.ball x (2 * r), |q z - q x| < 1 := fun z hz ↦ by
    have hz2 : z ∈ Metric.ball x r₂ := Metric.mem_ball.2 ((Metric.mem_ball.1 hz).trans_le (by
      have := min_le_right (r₁ / 2) (r₂ / 2); linarith))
    simpa [Metric.mem_ball, Real.dist_eq] using hball₂ hz2
  refine ⟨4 / r, by positivity, Metric.ball x r, Metric.ball_mem_nhds x hr, fun y hy z hz ↦ ?_⟩
  by_cases hyz : y = z
  · subst hyz; simp
  have hstep : ∀ a b : H, a ∈ Metric.ball x r → b ∈ Metric.ball x r → a ≠ b →
      q b - q a ≤ (4 / r) * ‖b - a‖ := by
    intro a b ha hb hab
    have hab_pos : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
    let α : ℝ := r / (2 * ‖b - a‖)
    have hα_pos : 0 < α := div_pos hr (by positivity)
    let w : H := b + α • (b - a)
    have hw_ball : w ∈ Metric.ball x (2 * r) := by
      rw [Metric.mem_ball, dist_eq_norm] at hb ⊢
      have hwx : w - x = (b - x) + α • (b - a) := by dsimp [w]; abel
      calc ‖w - x‖ ≤ ‖b - x‖ + ‖α • (b - a)‖ := hwx ▸ norm_add_le _ _
        _ < r + α * ‖b - a‖ := by rw [norm_smul, Real.norm_of_nonneg hα_pos.le]; linarith
        _ = r + r / 2 := by dsimp [α]; field_simp [hab_pos.ne']
        _ < 2 * r := by linarith
    let θ : ℝ := 1 / (1 + α)
    have hθ_pos : 0 < θ := div_pos one_pos (by linarith)
    have hθ_le : θ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hb_eq : b = (1 - θ) • a + θ • w := by
      have h1 : 1 - θ = α / (1 + α) := by
        dsimp [θ]; field_simp [(by linarith : 1 + α ≠ 0)]; ring
      have h2 : θ * α = 1 - θ := by
        rw [h1]; dsimp [θ]; field_simp [(by linarith : 1 + α ≠ 0)]
      dsimp [w]; rw [smul_add, smul_smul, h2, smul_sub]; module
    have ha_2r : a ∈ Metric.ball x (2 * r) := Metric.ball_subset_ball (by linarith) ha
    have hsec := hconv.2 (h2r_sub ha_2r) (h2r_sub hw_ball) (sub_nonneg.2 hθ_le) hθ_pos.le
      (sub_add_cancel 1 θ)
    rw [← hb_eq] at hsec; simp only [smul_eq_mul] at hsec
    have hba : q b - q a ≤ θ * (q w - q a) := by linarith
    have hdiff_lt : q w - q a ≤ 2 := by
      linarith [abs_lt.1 (h2r_bd a ha_2r), abs_lt.1 (h2r_bd w hw_ball)]
    have hθ_le_inv : θ ≤ 1 / α := by
      dsimp [θ]; exact one_div_le_one_div_of_le hα_pos (by linarith)
    calc q b - q a ≤ θ * (q w - q a) := hba
      _ ≤ (1 / α) * 2 := by
            by_cases hsign : 0 ≤ q w - q a
            · exact mul_le_mul hθ_le_inv hdiff_lt hsign (div_nonneg one_pos.le hα_pos.le)
            · exact (mul_nonpos_of_nonneg_of_nonpos hθ_pos.le (le_of_not_ge hsign)).trans
                (by positivity)
      _ = (4 / r) * ‖b - a‖ := by dsimp [α]; field_simp [hr.ne', hab_pos.ne']; ring
  rw [abs_le]
  refine ⟨?_, hstep z y hz hy (Ne.symm hyz)⟩
  have h1 := hstep y z hy hz hyz; rw [norm_sub_rev] at h1; linarith

/-- Local quadratic upper bound for upper-$C^2$ functions: at any `xBar ∈ O` where `IsUpperC2On O r`
and `ContinuousOn r O`, there exist an open ball `B ⊆ O` centered at `xBar` and `ρ > 0` such that
`r y - r x - ⟪g, y - x⟫_ℝ ≤ (ρ / 2) * ‖y - x‖ ^ 2` for all `x, y ∈ B` and every
`g ∈ innerUpperSubdiff r x` (and, in finite dimension, every `g ∈ clarkeGradSubdiff r x`).
-/
theorem IsUpperC2On.exists_local_quadratic_upper_bound [FiniteDimensional ℝ H]
    {O : Set H} {r : H → ℝ} (hr : IsUpperC2On O r) (hcont : ContinuousOn r O)
    {xBar : H} (hxBar : xBar ∈ O) :
    ∃ δ > (0 : ℝ), Metric.ball xBar δ ⊆ O ∧ ∃ ρ > (0 : ℝ),
      ∀ x ∈ Metric.ball xBar δ, ∀ y ∈ Metric.ball xBar δ,
        ∀ g ∈ clarkeGradSubdiff r x,
          r y - r x - ⟪g, y - x⟫_ℝ ≤ (ρ / 2) * ‖y - x‖ ^ 2 := by
  obtain ⟨hO_open, hloc⟩ := hr
  obtain ⟨V, hV_nhds, hV_sub, ρ₀, _, hconv⟩ := hloc xBar hxBar
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.mem_nhds_iff.1 hV_nhds
  let ρ : ℝ := ρ₀ + 1
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  let q : H → ℝ := fun z ↦ (-r) z + (ρ / 2) * ‖z‖ ^ 2
  have hq_conv : ConvexOn ℝ (Metric.ball xBar δ) q :=
    (hconv ρ (by dsimp [ρ]; linarith)).subset hball_sub (convex_ball xBar δ)
  have hball_O : Metric.ball xBar δ ⊆ O := hball_sub.trans hV_sub
  have hq_cont : ContinuousOn q (Metric.ball xBar δ) :=
    (hcont.mono hball_O).neg.add (continuousOn_const.mul (continuous_norm.pow 2).continuousOn)
  refine ⟨δ, hδ, hball_O, ρ, hρ_pos, fun x hx y hy g hg ↦ ?_⟩
  have hq_lip : IsLocallyLipschitzAt q x :=
    isLocallyLipschitzAt_of_convexOn_continuousOn_ball hq_conv hq_cont hx
  have hquad_lip : IsLocallyLipschitzAt (fun z : H ↦ -((ρ / 2) * ‖z‖ ^ 2)) x := by
    have hc1 : ContDiffAt ℝ 1 (fun z : H ↦ -((ρ / 2) * ‖z‖ ^ 2)) x :=
      ((contDiff_const.mul ((contDiff_norm_sq ℝ).of_le le_top)).neg).contDiffAt
    obtain ⟨K, U, hU, hLip⟩ := hc1.exists_lipschitzOnWith
    exact ⟨(K : ℝ), K.coe_nonneg, U, hU, fun y hy z hz ↦ by
      have hed := hLip hy hz
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul K.coe_nonneg] at hed
      simpa [Real.dist_eq, dist_eq_norm] using
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg K.coe_nonneg dist_nonneg)).1 hed⟩
  have hneg_r_lip : IsLocallyLipschitzAt (-r) x := by
    have heq : (-r) = q + (fun z : H ↦ -((ρ / 2) * ‖z‖ ^ 2)) := by ext z; dsimp [q]; ring
    rw [heq]; exact hq_lip.add hquad_lip
  have hr_lip : IsLocallyLipschitzAt r x := by simpa using hneg_r_lip.neg
  have hr_reg : IsUpperSubdiffRegularAt (fun z ↦ (r z : EReal)) x :=
    IsUpperC2On.isUpperSubdiffRegularAt ⟨hO_open, hloc⟩ (hball_O hx)
  have hg_uf : g ∈ innerUpperFrechetSubdiff (fun z ↦ (r z : EReal)) x := by
    rwa [← clarkeGradSubdiff_eq_innerUpperFrechetSubdiff_of_isUpperSubdiffRegularAt hr_lip hr_reg]
  have hneg_fun : -(fun z ↦ (r z : EReal)) = fun z ↦ (((-r) z : ℝ) : EReal) := by
    ext z; simp [← EReal.coe_neg]
  have hneg_f : -g ∈ innerFrechetSubdiff (fun z ↦ (((-r) z : ℝ) : EReal)) x := by
    rwa [mem_innerUpperFrechetSubdiff_iff, hneg_fun] at hg_uf
  have hq_sub : -g + ρ • x ∈ innerFrechetSubdiff (fun z ↦ (q z : EReal)) x :=
    (mem_innerFrechetSubdiff_add_half_norm_sq ρ).1 hneg_f
  have hineq := convexOn_ball_subgradient_le hq_conv hx hy hq_sub
  dsimp [q] at hineq
  have hnorm_id : ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, y - x⟫_ℝ = ‖y - x‖ ^ 2 := by
    have h1 := norm_sub_sq_real y x
    have h2 : ⟪y, x⟫_ℝ = ⟪x, y⟫_ℝ := real_inner_comm x y
    rw [inner_sub_right, real_inner_self_eq_norm_sq]; linarith
  rw [inner_add_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real] at hineq
  nlinarith

/-- Uniform quadratic upper bound for upper-$C^2$ functions on compact subsets (Rockafellar–Wets
Theorem 10.54; Hare–Sagastizábal): if `D ⊆ O` is compact, `r` is upper-$C^2$ and locally Lipschitz
on `O`, and `r` is globally Lipschitz on `D`, then there exists a uniform `ρ > 0` such that
`r y - r x - ⟪g, y - x⟫_ℝ ≤ (ρ / 2) * ‖y - x‖ ^ 2` for all `x, y ∈ D` and every
`g ∈ clarkeGradSubdiff r x`. -/
theorem IsUpperC2On.exists_compact_quadratic_upper_bound [FiniteDimensional ℝ H]
    {O D : Set H} {r : H → ℝ} (hr : IsUpperC2On O r)
    (hlip_O : ∀ x ∈ O, IsLocallyLipschitzAt r x)
    (hD_comp : IsCompact D) (hD_sub : D ⊆ O)
    (hD_lip : ∃ L ≥ (0 : ℝ), ∀ x ∈ D, ∀ y ∈ D, |r x - r y| ≤ L * ‖x - y‖) :
    ∃ ρ > (0 : ℝ), ∀ x ∈ D, ∀ y ∈ D, ∀ g ∈ clarkeGradSubdiff r x,
      r y - r x - ⟪g, y - x⟫_ℝ ≤ (ρ / 2) * ‖y - x‖ ^ 2 := by
  classical
  have hcont_O : ContinuousOn r O := fun x hx ↦ (hlip_O x hx).continuousAt.continuousWithinAt
  have hloc_data : ∀ z : H, z ∈ D →
      ∃ δ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ K ≥ (0 : ℝ),
        Metric.ball z (2 * δ) ⊆ O ∧
        (∀ x ∈ Metric.ball z (2 * δ), ∀ y ∈ Metric.ball z (2 * δ),
          ∀ g ∈ clarkeGradSubdiff r x, r y - r x - ⟪g, y - x⟫_ℝ ≤ (ρ / 2) * ‖y - x‖ ^ 2) ∧
        (∀ x ∈ Metric.ball z (2 * δ), ∀ y ∈ Metric.ball z (2 * δ), |r x - r y| ≤ K * ‖x - y‖) := by
    intro z hz
    obtain ⟨δ₁, hδ₁, hball₁, ρ, hρ, hquad⟩ :=
      hr.exists_local_quadratic_upper_bound hcont_O (hD_sub hz)
    obtain ⟨K, hK_nonneg, U, hU_nhds, hU_lip⟩ := hlip_O z (hD_sub hz)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.1 hU_nhds
    let δ : ℝ := min δ₁ δ₂ / 2
    have hδ : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
    have h2δ_1 : Metric.ball z (2 * δ) ⊆ Metric.ball z δ₁ :=
      Metric.ball_subset_ball (by dsimp [δ]; linarith [min_le_left δ₁ δ₂])
    have h2δ_2 : Metric.ball z (2 * δ) ⊆ Metric.ball z δ₂ :=
      Metric.ball_subset_ball (by dsimp [δ]; linarith [min_le_right δ₁ δ₂])
    exact ⟨δ, hδ, ρ, hρ, K, hK_nonneg, h2δ_1.trans hball₁,
      fun x hx y hy g hg ↦ hquad x (h2δ_1 hx) y (h2δ_1 hy) g hg,
      fun x hx y hy ↦ hU_lip x (hball₂ (h2δ_2 hx)) y (hball₂ (h2δ_2 hy))⟩
  let δf : H → ℝ := fun z ↦ if hz : z ∈ D then (hloc_data z hz).choose else 1
  let ρf : H → ℝ := fun z ↦ if hz : z ∈ D then (hloc_data z hz).choose_spec.2.choose else 1
  let Kf : H → ℝ := fun z ↦
    if hz : z ∈ D then (hloc_data z hz).choose_spec.2.choose_spec.2.choose else 0
  have hcover : D ⊆ ⋃ z ∈ D, Metric.ball z (δf z) := fun z hz ↦ by
    refine mem_biUnion hz ?_
    have hpos : 0 < δf z := by
      dsimp [δf]; split_ifs; exact (hloc_data z hz).choose_spec.1
    exact Metric.mem_ball_self hpos
  obtain ⟨F, hF_sub, hF_cov⟩ := hD_comp.elim_finite_subcover_image
    (fun z _ ↦ Metric.isOpen_ball) hcover
  obtain ⟨L, hL_nonneg, hL_bound⟩ := hD_lip
  let Fs : Finset H := hF_cov.1.toFinset
  have hFs_mem : ∀ z ∈ Fs, z ∈ D := fun z hz ↦ hF_sub (by simpa [Fs] using hz)
  by_cases hFs_empty : Fs = ∅
  · refine ⟨1, one_pos, fun x hx ↦ ?_⟩
    have hx' := hF_cov.2 hx
    have hF0 : F = ∅ := by simpa [Fs] using hFs_empty
    simp [hF0] at hx'
  have hF_ne : Fs.Nonempty := Finset.nonempty_iff_ne_empty.2 hFs_empty
  let δmin : ℝ := Fs.inf' hF_ne δf
  let ρmax : ℝ := Fs.sup' hF_ne ρf
  let Kmax : ℝ := Fs.sup' hF_ne Kf
  have hδmin_pos : 0 < δmin := by
    rw [Finset.lt_inf'_iff]
    intro z hz
    have hzD : z ∈ D := hFs_mem z hz
    dsimp [δf]; split_ifs; exact (hloc_data z hzD).choose_spec.1
  have hρmax_pos : 0 < ρmax := by
    obtain ⟨z₀, hz₀⟩ := hF_ne
    have hz₀D : z₀ ∈ D := hFs_mem z₀ hz₀
    have hpos : 0 < ρf z₀ := by
      dsimp [ρf]; split_ifs; exact (hloc_data z₀ hz₀D).choose_spec.2.choose_spec.1
    exact hpos.trans_le (Finset.le_sup' ρf hz₀)
  have hKmax_nonneg : 0 ≤ Kmax := by
    obtain ⟨z₀, hz₀⟩ := hF_ne
    have hz₀D : z₀ ∈ D := hFs_mem z₀ hz₀
    have hnn : 0 ≤ Kf z₀ := by
      dsimp [Kf]; split_ifs; exact (hloc_data z₀ hz₀D).choose_spec.2.choose_spec.2.choose_spec.1
    exact hnn.trans (Finset.le_sup' Kf hz₀)
  let ρ : ℝ := max ρmax (2 * (L + Kmax) / δmin)
  have hρ_pos : 0 < ρ := hρmax_pos.trans_le (le_max_left _ _)
  refine ⟨ρ, hρ_pos, fun x hx y hy g hg ↦ ?_⟩
  obtain ⟨z, hzF, hxz⟩ := mem_iUnion₂.1 (hF_cov.2 hx)
  have hzFs : z ∈ Fs := by simpa [Fs] using hzF
  have hzD : z ∈ D := hF_sub hzF
  have hδz_eq : δf z = (hloc_data z hzD).choose := by dsimp [δf]; split_ifs; rfl
  have hρz_eq : ρf z = (hloc_data z hzD).choose_spec.2.choose := by
    dsimp [ρf]; split_ifs; rfl
  have hKz_eq : Kf z = (hloc_data z hzD).choose_spec.2.choose_spec.2.choose := by
    dsimp [Kf]; split_ifs; rfl
  have hspec := (hloc_data z hzD).choose_spec.2.choose_spec.2.choose_spec.2
  have hδz_pos : 0 < δf z := by rw [hδz_eq]; exact (hloc_data z hzD).choose_spec.1
  have hKz_nonneg : 0 ≤ Kf z := by
    rw [hKz_eq]; exact (hloc_data z hzD).choose_spec.2.choose_spec.2.choose_spec.1
  by_cases hnear : ‖y - x‖ < δf z
  · have hx2 : x ∈ Metric.ball z (2 * δf z) := Metric.ball_subset_ball (by linarith) hxz
    have hy2 : y ∈ Metric.ball z (2 * δf z) := by
      rw [Metric.mem_ball, dist_eq_norm] at hxz ⊢
      calc ‖y - z‖ = ‖(y - x) + (x - z)‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x - z‖ := norm_add_le _ _
        _ < δf z + δf z := add_lt_add hnear hxz
        _ = 2 * δf z := by ring
    have hq := hspec.2.1 x (by rwa [← hδz_eq]) y (by rwa [← hδz_eq]) g hg
    rw [← hρz_eq] at hq
    have hρz_le : ρf z ≤ ρ := (Finset.le_sup' ρf hzFs).trans (le_max_left _ _)
    exact hq.trans (by gcongr)
  · have hfar : δmin ≤ ‖y - x‖ := (Finset.inf'_le δf hzFs).trans (le_of_not_gt hnear)
    have hlip_x : IsLocallyLipschitzWithAt (Kf z) r x := by
      refine ⟨hKz_nonneg, Metric.ball z (2 * δf z),
        Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hxz),
        fun u hu v hv ↦ ?_⟩
      rw [hKz_eq]; exact hspec.2.2 u (by rwa [← hδz_eq]) v (by rwa [← hδz_eq])
    have hg_norm : ‖g‖ ≤ Kmax :=
      (hlip_x.norm_le_of_mem_clarkeGradSubdiff hg).trans (Finset.le_sup' Kf hzFs)
    have hdiff_le : r y - r x ≤ L * ‖y - x‖ := (abs_le.1 (hL_bound y hy x hx)).2
    have hinner_le : -⟪g, y - x⟫_ℝ ≤ Kmax * ‖y - x‖ := by
      calc -⟪g, y - x⟫_ℝ ≤ |⟪g, y - x⟫_ℝ| := neg_le_abs _
        _ ≤ ‖g‖ * ‖y - x‖ := abs_real_inner_le_norm g (y - x)
        _ ≤ Kmax * ‖y - x‖ := mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
    have hlin : r y - r x - ⟪g, y - x⟫_ℝ ≤ (L + Kmax) * ‖y - x‖ := by linarith
    have hρ_ge : 2 * (L + Kmax) / δmin ≤ ρ := le_max_right _ _
    have hdiv_le : (L + Kmax) / δmin ≤ ρ / 2 := by
      rw [div_le_iff₀ hδmin_pos] at hρ_ge ⊢
      linarith
    have hquad_ge : (L + Kmax) * ‖y - x‖ ≤ (ρ / 2) * ‖y - x‖ ^ 2 := by
      calc (L + Kmax) * ‖y - x‖
          = ((L + Kmax) / δmin) * (δmin * ‖y - x‖) := by field_simp [hδmin_pos.ne']
        _ ≤ (ρ / 2) * (‖y - x‖ * ‖y - x‖) :=
            mul_le_mul hdiv_le (mul_le_mul_of_nonneg_right hfar (norm_nonneg _))
              (mul_nonneg hδmin_pos.le (norm_nonneg _)) (by positivity)
        _ = (ρ / 2) * ‖y - x‖ ^ 2 := by ring
    exact hlin.trans hquad_ge

end LowerUpperC12

/-! ### Section 4: Concrete Witnesses and Separation Examples -/

section Witnesses

private lemma convexOn_univ_abs : ConvexOn ℝ (Set.univ : Set ℝ) (fun t : ℝ ↦ |t|) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    change |a * x + b * y| ≤ a * |x| + b * |y|
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])⟩

/-- `t ↦ -|t|` on `ℝ` is upper-$C^2$ on `Set.univ`. -/
theorem isUpperC2On_neg_abs : IsUpperC2On (Set.univ : Set ℝ) (fun t : ℝ ↦ -|t|) := by
  have hwc : NonsmoothOptimization.IsWeaklyConvexOn 0 (Set.univ : Set ℝ) (fun t : ℝ ↦ |t|) :=
    convexOn_univ_abs.isWeaklyConvexOn le_rfl
  have hneg : -(fun t : ℝ ↦ -|t|) = fun t : ℝ ↦ |t| := by ext t; simp
  rw [isUpperC2On_iff, hneg]
  exact isLowerC2On_of_isWeaklyConvexOn isOpen_univ hwc

/-- `t ↦ -|t|` on `ℝ` is upper subdifferentially regular at `0`. -/
theorem isUpperSubdiffRegularAt_neg_abs_zero :
    IsUpperSubdiffRegularAt (fun t : ℝ ↦ ((-|t| : ℝ) : EReal)) 0 :=
  isUpperC2On_neg_abs.isUpperSubdiffRegularAt (Set.mem_univ 0)

/-- `t ↦ -|t|` on `ℝ` is NOT subdifferentially regular at `0`: its Fréchet subdifferential is
empty whereas its limiting subdifferential contains `1` (approaching `0` from the left). -/
theorem not_isLowerSubdiffRegularAt_neg_abs_zero :
    ¬ IsLowerSubdiffRegularAt (fun t : ℝ ↦ ((-|t| : ℝ) : EReal)) 0 := by
  intro hreg
  have hneg_eq : (-(fun z : ℝ ↦ ‖z‖)) = fun t : ℝ ↦ -|t| := by ext t; simp
  have hreg' : IsLowerSubdiffRegularAt (fun z : ℝ ↦ (((-(fun z : ℝ ↦ ‖z‖)) z : ℝ) : EReal)) 0 := by
    simpa [hneg_eq] using hreg
  have hcl := clarkeSubdiff_eq_limitingSubdiff_of_isLowerSubdiffRegularAt
    ((isLocallyLipschitzWithAt_norm (E := ℝ) 0).isLocallyLipschitzAt.neg) hreg'
  rw [hreg'.limitingSubdiff_eq_frechetSubdiff] at hcl
  have hcl' : clarkeSubdiff (fun t : ℝ ↦ -|t|) 0 =
      frechetSubdiff (fun t : ℝ ↦ ((-|t| : ℝ) : EReal)) 0 := hcl
  have h0_mem : (0 : ℝ →L[ℝ] ℝ) ∈ clarkeSubdiff (fun t : ℝ ↦ -|t|) 0 := by
    rw [clarkeSubdiff_neg_abs_zero]; simp
  rw [hcl', frechetSubdiff_neg_abs_zero] at h0_mem
  exact h0_mem

/-- `t ↦ -|t|` on `ℝ` is not differentiable at `0`. -/
theorem not_differentiableAt_neg_abs_zero : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ -|t|) 0 := by
  intro hdiff
  have hneg : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
    simpa using hdiff.neg
  exact not_differentiableAt_abs_zero hneg

/-- `t ↦ |t|` on `ℝ` is lower-$C^2$ on `Set.univ`. -/
theorem isLowerC2On_abs : IsLowerC2On (Set.univ : Set ℝ) (fun t : ℝ ↦ |t|) :=
  isLowerC2On_of_isWeaklyConvexOn isOpen_univ (convexOn_univ_abs.isWeaklyConvexOn le_rfl)

/-- `t ↦ |t|` on `ℝ` is subdifferentially regular at `0`. -/
theorem isLowerSubdiffRegularAt_abs_zero :
    IsLowerSubdiffRegularAt (fun t : ℝ ↦ ((|t| : ℝ) : EReal)) 0 :=
  isLowerC2On_abs.isLowerSubdiffRegularAt (Set.mem_univ 0)

/-- `t ↦ |t|` on `ℝ` is NOT upper subdifferentially regular at `0`. -/
theorem not_isUpperSubdiffRegularAt_abs_zero :
    ¬ IsUpperSubdiffRegularAt (fun t : ℝ ↦ ((|t| : ℝ) : EReal)) 0 := by
  rw [isUpperSubdiffRegularAt_iff]
  have hfun : -(fun t : ℝ ↦ ((|t| : ℝ) : EReal)) = fun t : ℝ ↦ ((-|t| : ℝ) : EReal) := by
    ext t; simp [← EReal.coe_neg]
  rw [hfun]
  exact not_isLowerSubdiffRegularAt_neg_abs_zero

end Witnesses

end VariationalAnalysis
