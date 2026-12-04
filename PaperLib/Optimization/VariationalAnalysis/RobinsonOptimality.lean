/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.RobinsonConstraintQualification
public import PaperLib.Optimization.VariationalAnalysis.TangentSetProducts
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# First- and Second-Order KKT Optimality under Robinson's CQ

This module derives first-order primal, first-order dual Karush–Kuhn–Tucker (KKT) multiplier, and
second-order parabolic necessary optimality conditions for local minimizers of $C^1$/$C^2$
objectives on closed convex cone preimages `G ⁻¹' K` satisfying Robinson's constraint
qualification, together with concrete curvature and multiplier-failure witnesses:

1. **First- and second-order KKT optimality conditions**:
   `VariationalAnalysis.fderiv_apply_nonneg_of_isLocalMinOn_robinsonCQ`,
   `VariationalAnalysis.exists_neg_adjoint_mem_normalCone_of_isLocalMinOn_robinsonCQ`,
   `VariationalAnalysis.second_order_necessary_of_isLocalMinOn_robinsonCQ`.
2. **Non-vacuity and sharpness witnesses**:
   `VariationalAnalysis.exists_robinsonCQ_second_order_kkt_fin2`,
   `VariationalAnalysis.exists_not_robinsonCQ_no_kkt_real`.
-/

public section

open Asymptotics Filter Metric Set
open scoped Topology InnerProductSpace Gradient

namespace VariationalAnalysis

/-! ### 1. First-Order Primal, Dual KKT, and Second-Order Optimality -/

section RobinsonPrimalKKT

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma tendsto_fderiv_err_div_of_tendsto_kkt {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {g : E → W} {x₀ d : E} (hg : DifferentiableAt ℝ g x₀)
    {t : ℕ → ℝ} {w : ℕ → E} (htpos : ∀ k, 0 < t k)
    (hcurve : Tendsto (fun k ↦ x₀ + t k • w k) atTop (𝓝 x₀)) (hw : Tendsto w atTop (𝓝 d)) :
    Tendsto (fun k ↦ ‖g (x₀ + t k • w k) - (g x₀ + t k • fderiv ℝ g x₀ (w k))‖ / t k)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := ‖d‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hcurve.eventually (Asymptotics.isLittleO_iff.mp
    hg.hasFDerivAt.isLittleO (div_pos hε (by positivity : 0 < 2 * M))))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hw.norm 1 zero_lt_one
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hk1 := hN₁ k ((le_max_left N₁ N₂).trans hk)
  have hk2 := hN₂ k ((le_max_right N₁ N₂).trans hk)
  have hwk : ‖w k‖ ≤ M := by
    rw [Real.dist_eq] at hk2
    linarith [abs_sub_le_iff.mp hk2.le]
  simp only [add_sub_cancel_left] at hk1
  rw [dist_zero_right, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (htpos k).le),
    div_lt_iff₀ (htpos k), sub_add_eq_sub_sub, ← map_smul]
  calc
    ‖g (x₀ + t k • w k) - g x₀ - fderiv ℝ g x₀ (t k • w k)‖
      ≤ ε / (2 * M) * ‖t k • w k‖ := hk1
    _ = ε / (2 * M) * (t k * ‖w k‖) := by rw [norm_smul, Real.norm_of_nonneg (htpos k).le]
    _ ≤ ε / (2 * M) * (t k * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwk (htpos k).le) (by positivity)
    _ = (ε / 2) * t k := by field_simp [hM.ne']
    _ < ε * t k := mul_lt_mul_of_pos_right (half_lt_self hε) (htpos k)

/-- **First-order primal optimality under Robinson's CQ**: if `x₀` is a local minimizer of `f` on
`G ⁻¹' K` and `SatisfiesRobinsonCQ G K x₀`, then `0 ≤ fderiv ℝ f x₀ d` whenever
`fderiv ℝ G x₀ d ∈ posTangentConeAt K (G x₀)`. -/
theorem fderiv_apply_nonneg_of_isLocalMinOn_robinsonCQ
    {G : E → F} {K : Set F} (hK_closed : IsClosed K) (hK : Convex ℝ K)
    {f : E → ℝ} {x₀ : E} (hf : DifferentiableAt ℝ f x₀) (hG : ContDiffAt ℝ 1 G x₀)
    (hx₀K : G x₀ ∈ K) (hmin : IsLocalMinOn f (G ⁻¹' K) x₀)
    (hRCQ : SatisfiesRobinsonCQ G K x₀) {d : E}
    (hd : fderiv ℝ G x₀ d ∈ posTangentConeAt K (G x₀)) :
    0 ≤ fderiv ℝ f x₀ d := by
  have htan := mem_posTangentConeAt_preimage_of_satisfiesRobinsonCQ hK_closed hK hG hx₀K hRCQ hd
  rw [mem_posTangentConeAt_iff_exists_seq_pos] at htan
  obtain ⟨t, w, htpos, ht0, hw, hmem⟩ := htan
  have hcurve : Tendsto (fun k ↦ x₀ + t k • w k) atTop (𝓝 x₀) := by
    simpa using tendsto_const_nhds.add (ht0.smul hw)
  have hev : ∀ᶠ k in atTop, f x₀ ≤ f (x₀ + t k • w k) := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
    exact (hcurve.eventually hmin).mono fun k hk ↦ hk (hmem k)
  have hnorm_err := tendsto_fderiv_err_div_of_tendsto_kkt hf htpos hcurve hw
  have h0 : Tendsto (fun k ↦ (f (x₀ + t k • w k) - (f x₀ + t k • fderiv ℝ f x₀ (w k))) / t k)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hnorm_err.congr fun k ↦ ?_
    rw [norm_div, Real.norm_of_nonneg (htpos k).le]
  have hadd := h0.add (((fderiv ℝ f x₀).continuous.tendsto d).comp hw)
  rw [zero_add] at hadd
  have hlim : Tendsto (fun k ↦ (f (x₀ + t k • w k) - f x₀) / t k) atTop (𝓝 (fderiv ℝ f x₀ d)) :=
    hadd.congr' (Eventually.of_forall fun k ↦ by
      have hk : t k ≠ 0 := (htpos k).ne'
      dsimp
      field_simp [hk]
      ring)
  exact ge_of_tendsto hlim (hev.mono fun k hk ↦ div_nonneg (sub_nonneg.mpr hk) (htpos k).le)

end RobinsonPrimalKKT

section RobinsonDualKKT

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private lemma apply_nonpos_of_cone {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {C : Set W} (hcone : ∀ c : ℝ, 0 ≤ c → ∀ w ∈ C, c • w ∈ C) {ψ : StrongDual ℝ W} {u : ℝ}
    (hu : 0 < u) (hbd : ∀ w ∈ C, ψ w < u) {w : W} (hw : w ∈ C) : ψ w ≤ 0 := by
  by_contra hpos
  push Not at hpos
  let t : ℝ := (u + 1) / ψ w
  have hlt := hbd (t • w) (hcone t (div_nonneg (by linarith) hpos.le) w hw)
  rw [map_smul, smul_eq_mul, show t * ψ w = u + 1 by dsimp [t]; field_simp [hpos.ne']] at hlt
  linarith

/-- **First-order KKT multiplier rule under Robinson's CQ**: in finite-dimensional real inner
product spaces, there exists `lam : F` in the normal cone to `K` at `G x₀` satisfying
`ContinuousLinearMap.adjoint (fderiv ℝ G x₀) lam + gradient f x₀ = 0`. -/
theorem exists_neg_adjoint_mem_normalCone_of_isLocalMinOn_robinsonCQ
    {G : E → F} {K : Set F} (hK_closed : IsClosed K) (hK : Convex ℝ K)
    {f : E → ℝ} {x₀ : E} (hf : DifferentiableAt ℝ f x₀) (hG : ContDiffAt ℝ 1 G x₀)
    (hx₀K : G x₀ ∈ K) (hmin : IsLocalMinOn f (G ⁻¹' K) x₀)
    (hRCQ : SatisfiesRobinsonCQ G K x₀) :
    ∃ lam : F, (∀ k ∈ K, inner ℝ lam (k - G x₀) ≤ 0) ∧
      ContinuousLinearMap.adjoint (fderiv ℝ G x₀) lam + gradient f x₀ = 0 := by
  let A := fderiv ℝ G x₀
  let N : Set F := {lam : F | ∀ k ∈ K, ⟪lam, k - G x₀⟫_ℝ ≤ 0}
  have hN_closed : IsClosed N := by
    simp only [N, Set.ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      (isClosed_Iic (a := (0 : ℝ))).preimage
        (continuous_id.inner (continuous_const (y := k - G x₀)))
  have hN_conv : Convex ℝ N := fun lam₁ h₁ lam₂ h₂ a b _ _ _ k hk ↦ by
    show ⟪a • lam₁ + b • lam₂, k - G x₀⟫_ℝ ≤ 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [h₁ k hk, h₂ k hk]
  obtain ⟨c, hc, hmod⟩ := exists_robinson_modulus_of_satisfiesRobinsonCQ hK hx₀K hRCQ
  have hcoerc : ∀ lam ∈ N, c * ‖lam‖ ≤ ‖A.adjoint lam‖ := fun lam hlam ↦ by
    by_cases hl0 : lam = 0
    · simp [hl0]
    · have hln : 0 < ‖lam‖ := norm_pos_iff.mpr hl0
      obtain ⟨d, hd_norm, k, hkK, hdk⟩ := hmod (-((c / ‖lam‖) • lam)) (by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (div_pos hc hln).le,
          div_mul_cancel₀ _ hln.ne'])
      have hv_eq : (c / ‖lam‖) • lam = (k - G x₀) - A d := by
        have := congrArg Neg.neg hdk
        rw [neg_neg] at this
        rw [← this]
        abel
      have h1 : ⟪lam, (c / ‖lam‖) • lam⟫_ℝ = c * ‖lam‖ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
        field_simp [hln.ne']
      have h2 : ⟪lam, (k - G x₀) - A d⟫_ℝ ≤ ‖A.adjoint lam‖ := by
        rw [inner_sub_right, ← A.adjoint_inner_left]
        have hcs : -⟪A.adjoint lam, d⟫_ℝ ≤ ‖A.adjoint lam‖ * ‖d‖ := by
          simpa [inner_neg_right, norm_neg] using real_inner_le_norm (A.adjoint lam) (-d)
        nlinarith [hlam k hkK, norm_nonneg (A.adjoint lam)]
      rwa [← hv_eq, h1] at h2
  let C : Set E := A.adjoint '' N
  have hC_closed : IsClosed C := by
    rw [← isSeqClosed_iff_isClosed]
    intro u ulim hu hlim
    obtain ⟨M, -, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖u n‖ ≤ M := by
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
      let M₀ := (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩
        fun i ↦ ‖u i‖
      refine ⟨max M₀ (‖ulim‖ + 1), le_max_of_le_right (by positivity), fun n ↦ ?_⟩
      by_cases hn : n ≤ N₀
      · exact (Finset.le_sup' (fun i ↦ ‖u i‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans
          (le_max_left _ _)
      · have hdist := hN₀ n (Nat.le_of_not_ge hn)
        rw [dist_eq_norm] at hdist
        linarith [norm_sub_norm_le (u n) ulim, le_max_right M₀ (‖ulim‖ + 1)]
    choose lam hlam_mem hlam_eq using hu
    obtain ⟨lamLim, -, φ, hφ_mono, hlam_tend⟩ :=
      (isCompact_closedBall (0 : F) (M / c)).tendsto_subseq fun n ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hc, mul_comm]
        exact (hcoerc _ (hlam_mem n)).trans (by rw [hlam_eq n]; exact hM n)
    exact ⟨lamLim, hN_closed.mem_of_tendsto hlam_tend (Eventually.of_forall fun n ↦ hlam_mem (φ n)),
      tendsto_nhds_unique (((A.adjoint.continuous.tendsto lamLim).comp hlam_tend).congr fun n ↦ by
        dsimp only [Function.comp_def]; rw [← hlam_eq (φ n)]) (hlim.comp hφ_mono.tendsto_atTop)⟩
  by_contra hnot
  have hg_not : -(gradient f x₀) ∉ C := fun ⟨lam, hlamN, hlam⟩ ↦
    hnot ⟨lam, hlamN, by rw [hlam, neg_add_cancel]⟩
  obtain ⟨ψ, u, hψC, hψg⟩ :=
    geometric_hahn_banach_closed_point (hN_conv.linear_image A.adjoint.toLinearMap) hC_closed hg_not
  have h0u : (0 : ℝ) < u := by simpa using hψC 0 ⟨0, fun _ _ ↦ by simp, map_zero _⟩
  have hψ_nonpos : ∀ lam ∈ N, ψ (A.adjoint lam) ≤ 0 := fun lam hlam ↦
    apply_nonpos_of_cone (C := C) (fun t ht _ ⟨μ, hμ, heq⟩ ↦ ⟨t • μ, fun k hk ↦ by
      show ⟪t • μ, k - G x₀⟫_ℝ ≤ 0
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos ht (hμ k hk), by rw [← heq, map_smul]⟩)
      h0u hψC ⟨lam, hlam, rfl⟩
  let d : E := (InnerProductSpace.toDual ℝ E).symm ψ
  have hd_tan : A d ∈ posTangentConeAt K (G x₀) := by
    let T := posTangentConeAt K (G x₀)
    have hT_conv : Convex ℝ T := by
      rw [show T = closure {u : F | ∃ t : ℝ, 0 ≤ t ∧ ∃ k ∈ K, u = t • (k - G x₀)} from
        posTangentConeAt_eq_closure_cone_of_convex hK hx₀K]
      refine Convex.closure fun _ ⟨t₁, ht₁, k₁, hk₁, hu₁⟩ _ ⟨t₂, ht₂, k₂, hk₂, hu₂⟩ a b ha hb _ ↦ ?_
      rw [hu₁, hu₂]
      by_cases hs : a * t₁ + b * t₂ = 0
      · have h1 : a * t₁ = 0 := by nlinarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂]
        have h2 : b * t₂ = 0 := by nlinarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂]
        exact ⟨0, le_rfl, G x₀, hx₀K, by rw [smul_smul, smul_smul, h1, h2]; simp⟩
      · have hspos : 0 < a * t₁ + b * t₂ := lt_of_le_of_ne (by positivity) (Ne.symm hs)
        refine ⟨a * t₁ + b * t₂, hspos.le,
          ((a * t₁) / (a * t₁ + b * t₂)) • k₁ + ((b * t₂) / (a * t₁ + b * t₂)) • k₂,
          hK hk₁ hk₂ (div_nonneg (mul_nonneg ha ht₁) hspos.le)
            (div_nonneg (mul_nonneg hb ht₂) hspos.le) (by field_simp [hspos.ne']), ?_⟩
        simp only [smul_sub, smul_add, smul_smul]
        rw [show (a * t₁ + b * t₂) * (a * t₁ / (a * t₁ + b * t₂)) = a * t₁ by
              field_simp [hspos.ne'],
          show (a * t₁ + b * t₂) * (b * t₂ / (a * t₁ + b * t₂)) = b * t₂ by
              field_simp [hspos.ne']]
        module
    by_contra hnotT
    obtain ⟨η, a₁, hηT, hηAd⟩ :=
      geometric_hahn_banach_closed_point hT_conv (isClosed_posTangentConeAt K (G x₀)) hnotT
    have ha₁_pos : 0 < a₁ := by simpa using hηT 0 (zero_mem_posTangentConeAt_of_mem hx₀K)
    have hη_nonpos : ∀ w ∈ T, η w ≤ 0 :=
      fun w hw ↦ apply_nonpos_of_cone (fun c hc _ hw' ↦ smul_mem_posTangentConeAt hw' hc)
        ha₁_pos hηT hw
    let lam : F := (InnerProductSpace.toDual ℝ F).symm η
    have hlamN : lam ∈ N := fun k hk ↦ by
      show ⟪lam, k - G x₀⟫_ℝ ≤ 0
      rw [show ⟪lam, k - G x₀⟫_ℝ = η (k - G x₀) by
        change InnerProductSpace.toDual ℝ F lam (k - G x₀) = _; simp [lam]]
      exact hη_nonpos (k - G x₀) (sub_mem_posTangentConeAt_of_convex hK hx₀K hk)
    have hle0 : η (A d) ≤ 0 := by
      have hinner : η (A d) = ⟪lam, A d⟫_ℝ := by
        change _ = InnerProductSpace.toDual ℝ F lam (A d); simp [lam]
      rw [hinner, ← A.adjoint_inner_left, real_inner_comm,
        show ⟪d, A.adjoint lam⟫_ℝ = ψ (A.adjoint lam) by
          change InnerProductSpace.toDual ℝ E d (A.adjoint lam) = _; simp [d]]
      exact hψ_nonpos lam hlamN
    linarith
  have hf_neg : fderiv ℝ f x₀ d < 0 := by
    rw [show fderiv ℝ f x₀ d = ⟪gradient f x₀, d⟫_ℝ by
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient],
      real_inner_comm, show ⟪d, gradient f x₀⟫_ℝ = ψ (gradient f x₀) by
        change InnerProductSpace.toDual ℝ E d (gradient f x₀) = _; simp [d]]
    linarith [hψg, h0u, map_neg ψ (gradient f x₀)]
  linarith [fderiv_apply_nonneg_of_isLocalMinOn_robinsonCQ hK_closed hK hf hG hx₀K hmin hRCQ hd_tan]

end RobinsonDualKKT

section SecondOrderKKT

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
private lemma second_order_curve_isLittleO {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : E → W} {x₀ : E} (hg : ContDiffAt ℝ 2 g x₀) (d w : E) :
    (fun t : ℝ ↦ g (x₀ + t • d + (t ^ 2 / 2) • w) -
      (g x₀ + t • fderiv ℝ g x₀ d +
        (t ^ 2 / 2) • (fderiv ℝ g x₀ w + fderiv ℝ (fderiv ℝ g) x₀ d d))) =o[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ 2 := by
  let γ : ℝ → E := fun t ↦ x₀ + t • d + (t ^ 2 / 2) • w
  have hγ_cd : ContDiff ℝ 2 γ := by dsimp [γ]; fun_prop
  have hγ0 : γ 0 = x₀ := by simp [γ]
  have hγ_der : ∀ t : ℝ, HasDerivAt γ (d + t • w) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ x₀ + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add x₀
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; simp
    exact h1.add (hsq.smul_const w)
  let φ : ℝ → W := g ∘ γ
  have hφ_cd : ContDiffAt ℝ 2 φ 0 :=
    (hγ0.symm ▸ hg : ContDiffAt ℝ 2 g (γ 0)).comp 0 hγ_cd.contDiffAt
  obtain ⟨U, hU_open, h0U, hU_cd⟩ := hφ_cd.contDiffOn' le_rfl (by simp)
  rw [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hU_cd
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  have h_tay := taylor_isLittleO (convex_ball (0 : ℝ) δ) (Metric.mem_ball_self hδ)
    (hU_cd.mono hball_sub)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hδ)] at h_tay
  have hd1 : iteratedDerivWithin 1 φ (Metric.ball 0 δ) 0 = deriv φ 0 := by
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hδ),
      iteratedDeriv_one]
  have hd2 : iteratedDerivWithin 2 φ (Metric.ball 0 δ) 0 = deriv (deriv φ) 0 := by
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hδ),
      iteratedDeriv_succ, iteratedDeriv_one]
  have hφ_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt φ (fderiv ℝ g (γ t) d + t • fderiv ℝ g (γ t) w) t := by
    have hg_ev : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ g y :=
      (hg.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by norm_num)
    exact ((hγ_cd.continuous.tendsto' 0 x₀ hγ0).eventually hg_ev).mono
      fun t (ht : DifferentiableAt ℝ g (γ t)) ↦ by
        simpa [φ, map_add, map_smul] using HasFDerivAt.comp_hasDerivAt t ht.hasFDerivAt (hγ_der t)
  have hderiv_ev : deriv φ =ᶠ[𝓝 (0 : ℝ)] fun t ↦ fderiv ℝ g (γ t) d + t • fderiv ℝ g (γ t) w :=
    hφ_ev.mono fun _ ht ↦ ht.deriv
  have hdφ0 : deriv φ 0 = fderiv ℝ g x₀ d := by rw [hderiv_ev.eq_of_nhds]; simp [hγ0]
  have hddφ0 : deriv (deriv φ) 0 = fderiv ℝ g x₀ w + fderiv ℝ (fderiv ℝ g) x₀ d d := by
    have hf' : DifferentiableAt ℝ (fderiv ℝ g) x₀ :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hγ0_der : HasDerivAt γ d 0 := by simpa using hγ_der 0
    have hterm1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (γ t) d) (fderiv ℝ (fderiv ℝ g) x₀ d d) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 (ContinuousLinearMap.apply ℝ W d).hasFDerivAt
        (HasFDerivAt.comp_hasDerivAt 0
          (hγ0.symm ▸ hf'.hasFDerivAt : HasFDerivAt (fderiv ℝ g) _ (γ 0)) hγ0_der)
    have hterm2 : HasDerivAt (fun t : ℝ ↦ t • fderiv ℝ g (γ t) w) (fderiv ℝ g x₀ w) 0 := by
      have hcont : ContinuousAt (fun t : ℝ ↦ fderiv ℝ g (γ t) w) 0 :=
        (ContinuousLinearMap.apply ℝ W w).continuous.continuousAt.comp
          (hf'.continuousAt.comp_of_eq hγ_cd.continuous.continuousAt hγ0)
      have hlim : Tendsto (fun t : ℝ ↦ fderiv ℝ g (γ t) w) (𝓝[≠] (0 : ℝ))
          (𝓝 (fderiv ℝ g x₀ w)) := by
        simpa [hγ0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      rw [hasDerivAt_iff_tendsto_slope_zero]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      simp [sub_zero, smul_smul, inv_mul_cancel₀ ht]
    have hdsum : HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (γ t) d + t • fderiv ℝ g (γ t) w)
        (fderiv ℝ (fderiv ℝ g) x₀ d d + fderiv ℝ g x₀ w) 0 :=
      hterm1.add hterm2
    rw [hderiv_ev.deriv_eq, hdsum.deriv, add_comm]
  refine h_tay.congr (fun t ↦ ?_) (fun t ↦ by simp)
  dsimp only [φ]
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, hd1, hd2, hdφ0, hddφ0]
  dsimp only [γ]
  simp only [Function.comp_apply, sub_zero, Nat.factorial, Nat.cast_one, mul_one,
    Nat.cast_zero, zero_add, inv_one, one_mul, pow_one, smul_add]
  norm_num [div_eq_mul_inv, mul_comm]

/-- **Second-order necessary optimality condition under Robinson's CQ**: if `f` and `G` are $C^2$
at `x₀`, `x₀` is a local minimizer of `f` on `G ⁻¹' K`, `SatisfiesRobinsonCQ G K x₀`,
`fderiv ℝ G x₀ w + fderiv ℝ (fderiv ℝ G) x₀ d d` belongs to
`innerSecondOrderTangentSet K (G x₀) (fderiv ℝ G x₀ d)`, and `fderiv ℝ f x₀ d = 0`, then
`0 ≤ fderiv ℝ f x₀ w + fderiv ℝ (fderiv ℝ f) x₀ d d`. -/
theorem second_order_necessary_of_isLocalMinOn_robinsonCQ
    {G : E → F} {K : Set F} (hK_closed : IsClosed K) (hK : Convex ℝ K)
    {f : E → ℝ} {x₀ : E} (hf : ContDiffAt ℝ 2 f x₀) (hG : ContDiffAt ℝ 2 G x₀)
    (hx₀K : G x₀ ∈ K) (hmin : IsLocalMinOn f (G ⁻¹' K) x₀)
    (hRCQ : SatisfiesRobinsonCQ G K x₀) {d w : E}
    (hw : fderiv ℝ G x₀ w + fderiv ℝ (fderiv ℝ G) x₀ d d ∈
      innerSecondOrderTangentSet K (G x₀) (fderiv ℝ G x₀ d))
    (hf0 : fderiv ℝ f x₀ d = 0) :
    0 ≤ fderiv ℝ f x₀ w + fderiv ℝ (fderiv ℝ f) x₀ d d := by
  obtain ⟨κ, hκ, r, hr, hne, hreg⟩ :=
    exists_infDist_le_mul_infDist_of_satisfiesRobinsonCQ hK_closed hK
      (hG.of_le one_le_two) hx₀K hRCQ
  let x : ℝ → E := fun t ↦ x₀ + t • d + (t ^ 2 / 2) • w
  let hG₁ := fderiv ℝ G x₀ d
  let wG := fderiv ℝ G x₀ w + fderiv ℝ (fderiv ℝ G) x₀ d d
  have hG_tay := (second_order_curve_isLittleO hG d w).mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hG_dist : (fun t : ℝ ↦ Metric.infDist (G (x t)) K) =o[𝓝[>] (0 : ℝ)] fun t ↦ t ^ 2 := by
    have hK_tan :
        (fun t : ℝ ↦ Metric.infDist (G x₀ + t • hG₁ + (t ^ 2 / 2) • wG) K) =o[𝓝[>] 0]
          fun t ↦ t ^ 2 :=
      (mem_innerSecondOrderTangentSet_iff_isLittleO.mp hw).2
    rw [Asymptotics.isLittleO_iff] at hG_tay hK_tan ⊢
    intro c hc
    filter_upwards [hG_tay (half_pos hc), hK_tan (half_pos hc)] with t h1 h2
    have hlip := (Metric.lipschitz_infDist_pt K).dist_le_mul (G (x t))
      (G x₀ + t • hG₁ + (t ^ 2 / 2) • wG)
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm] at hlip
    rw [Real.norm_of_nonneg Metric.infDist_nonneg] at h2 ⊢
    linarith [le_abs_self (Metric.infDist (G (x t)) K -
      Metric.infDist (G x₀ + t • hG₁ + (t ^ 2 / 2) • wG) K)]
  have hx_tend : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
    have hid : Tendsto (fun t : ℝ ↦ t) (𝓝 (0 : ℝ)) (𝓝 0) := tendsto_id
    have h0 : Tendsto x (𝓝 (0 : ℝ)) (𝓝 x₀) := by
      simpa [x] using ((tendsto_const_nhds.add (hid.smul_const d)).add
        (((hid.pow 2).div_const 2).smul_const w))
    exact h0.mono_left nhdsWithin_le_nhds
  have hx_dist : (fun t : ℝ ↦ Metric.infDist (x t) (G ⁻¹' K)) =o[𝓝[>] (0 : ℝ)] fun t ↦ t ^ 2 := by
    rw [Asymptotics.isLittleO_iff] at hG_dist ⊢
    intro c hc
    filter_upwards [hx_tend.eventually (Metric.ball_mem_nhds x₀ hr),
      hG_dist (div_pos hc hκ)] with t hball ht
    rw [Real.norm_of_nonneg Metric.infDist_nonneg] at ht ⊢
    calc
      Metric.infDist (x t) (G ⁻¹' K) ≤ κ * Metric.infDist (G (x t)) K := hreg (x t) hball
      _ ≤ κ * ((c / κ) * ‖t ^ 2‖) := mul_le_mul_of_nonneg_left ht hκ.le
      _ = c * ‖t ^ 2‖ := by field_simp [hκ.ne']
  have hz_ex : ∀ t : ℝ, 0 < t → ∃ z ∈ G ⁻¹' K,
      dist (x t) z < Metric.infDist (x t) (G ⁻¹' K) + t ^ 3 := fun t ht ↦
    (Metric.infDist_lt_iff hne).mp (lt_add_of_pos_right _ (pow_pos ht 3))
  let z : ℝ → E := fun t ↦ if ht : 0 < t then (hz_ex t ht).choose else x₀
  have hzx_o : (fun t : ℝ ↦ z t - x t) =o[𝓝[>] (0 : ℝ)] fun t ↦ t ^ 2 := by
    rw [Asymptotics.isLittleO_iff] at hx_dist ⊢
    intro c hc
    filter_upwards [hx_dist (half_pos hc), Ioo_mem_nhdsGT (half_pos hc),
      self_mem_nhdsWithin] with t ht1 ht2 (ht : 0 < t)
    rw [Real.norm_of_nonneg Metric.infDist_nonneg, Real.norm_of_nonneg (sq_nonneg t)] at ht1
    rw [Real.norm_of_nonneg (sq_nonneg t)]
    have hz_dist : ‖z t - x t‖ < Metric.infDist (x t) (G ⁻¹' K) + t ^ 3 := by
      dsimp [z]
      split_ifs
      rw [norm_sub_rev, ← dist_eq_norm]
      exact (hz_ex t ht).choose_spec.2
    have ht3 : t ^ 3 ≤ (c / 2) * t ^ 2 := by
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_left ht2.2.le (sq_nonneg t)).trans_eq (mul_comm _ _)
    exact hz_dist.le.trans (by linarith)
  have hz_tend : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
    have hzx0 : Tendsto (fun t : ℝ ↦ z t - x t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      hzx_o.tendsto_zero_of_tendsto (by simpa using (tendsto_id.pow 2).mono_left nhdsWithin_le_nhds)
    simpa using hx_tend.add hzx0
  obtain ⟨Lf, Uf, hUf, hflip⟩ := (hf.of_le one_le_two).exists_lipschitzOnWith
  have hf_tay := (second_order_curve_isLittleO hf d w).mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [hf0, smul_zero, add_zero] at hf_tay
  by_contra hneg
  push Not at hneg
  let Q : ℝ := fderiv ℝ f x₀ w + fderiv ℝ (fderiv ℝ f) x₀ d d
  have hQ_pos : 0 < -Q := neg_pos.mpr hneg
  have hev_min : ∀ᶠ t in 𝓝[>] (0 : ℝ), f x₀ ≤ f (z t) := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
    filter_upwards [hz_tend.eventually hmin, self_mem_nhdsWithin] with t ht (htp : 0 < t)
    exact ht (by dsimp [z]; split_ifs; exact (hz_ex t htp).choose_spec.1)
  have hev_lip : ∀ᶠ t in 𝓝[>] (0 : ℝ), |f (z t) - f (x t)| ≤ (Lf : ℝ) * ‖z t - x t‖ := by
    filter_upwards [hz_tend.eventually hUf, hx_tend.eventually hUf] with t hzt hxt
    simpa [Real.dist_eq, dist_eq_norm] using hflip.dist_le_mul (z t) hzt (x t) hxt
  have hev_err : ∀ᶠ t in 𝓝[>] (0 : ℝ), (Lf : ℝ) * ‖z t - x t‖ ≤ (-Q / 8) * t ^ 2 := by
    filter_upwards [Asymptotics.isLittleO_iff.mp hzx_o
      (div_pos (div_pos hQ_pos (by norm_num : (0 : ℝ) < 8))
        (by positivity : (0 : ℝ) < (Lf : ℝ) + 1))] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg t)] at ht
    calc
      (Lf : ℝ) * ‖z t - x t‖ ≤ ((Lf : ℝ) + 1) * ‖z t - x t‖ := by gcongr; linarith
      _ ≤ ((Lf : ℝ) + 1) * ((-Q / 8 / ((Lf : ℝ) + 1)) * t ^ 2) := by gcongr
      _ = (-Q / 8) * t ^ 2 := by field_simp [(by positivity : (Lf : ℝ) + 1 ≠ 0)]
  obtain ⟨t, ht1, ht2, ht3, ht4, ht5⟩ := (hev_min.and (hev_lip.and (hev_err.and
    ((Asymptotics.isLittleO_iff.mp hf_tay (show 0 < -Q / 8 by positivity)).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))))).exists
  change 0 < t at ht5
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg t), smul_eq_mul,
    show t ^ 2 / 2 * Q = (1 / 2 : ℝ) * t ^ 2 * Q by ring] at ht4
  have h1 : f (x t) - f x₀ ≤ (1 / 2 : ℝ) * t ^ 2 * Q + (-Q / 8) * t ^ 2 := by
    linarith [le_abs_self (f (x t) - (f x₀ + (1 / 2 : ℝ) * t ^ 2 * Q))]
  have h2 : f (z t) - f (x t) ≤ (-Q / 8) * t ^ 2 := (le_abs_self _).trans (ht2.trans ht3)
  nlinarith [sq_pos_of_pos ht5]

end SecondOrderKKT

/-! ### 2. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive Robinson CQ, KKT multiplier, and active second-order curvature witness on
`EuclideanSpace ℝ (Fin 2)` for `G(x) = x₀² - x₁`, `K = Set.Iic 0`, and `f(x) = x₁ - x₀²`. -/
theorem exists_robinsonCQ_second_order_kkt_fin2 :
    let K : Set ℝ := Set.Iic 0
    let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 - x 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1 - x 0 ^ 2
    let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
    IsClosed K ∧ Convex ℝ K ∧ G 0 ∈ K ∧ SatisfiesRobinsonCQ G K 0 ∧
      IsLocalMinOn f (G ⁻¹' K) 0 ∧ (∀ k ∈ K, inner ℝ (1 : ℝ) (k - G 0) ≤ 0) ∧
      ContinuousLinearMap.adjoint (fderiv ℝ G 0) 1 + gradient f 0 = 0 ∧
      fderiv ℝ G 0 d ∈ posTangentConeAt K (G 0) ∧
      fderiv ℝ G 0 w + fderiv ℝ (fderiv ℝ G) 0 d d ∈
        innerSecondOrderTangentSet K (G 0) (fderiv ℝ G 0 d) ∧
      fderiv ℝ f 0 d = 0 ∧ 0 ≤ fderiv ℝ f 0 w + fderiv ℝ (fderiv ℝ f) 0 d d := by
  intro K G f d w
  let π₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  let π₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 1
  have hG_cd : ContDiff ℝ 2 G := ((π₀.contDiff (n := 2)).pow 2).sub (π₁.contDiff (n := 2))
  have hf_cd : ContDiff ℝ 2 f := (π₁.contDiff (n := 2)).sub ((π₀.contDiff (n := 2)).pow 2)
  have hsq : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2) ((2 * x 0) • π₀) x := fun x ↦ by
    simpa [pow_one, mul_comm, π₀] using π₀.hasFDerivAt.pow 2
  have hG_der : ∀ x, fderiv ℝ G x = (2 * x 0) • π₀ - π₁ := fun x ↦
    ((hsq x).fun_sub π₁.hasFDerivAt).fderiv
  have hf_der : ∀ x, fderiv ℝ f x = π₁ - (2 * x 0) • π₀ := fun x ↦
    (π₁.hasFDerivAt.fun_sub (hsq x)).fderiv
  have hG0 : fderiv ℝ G 0 = -π₁ := by simp [hG_der]
  have hf0 : fderiv ℝ f 0 = π₁ := by simp [hf_der]
  have hG2 : fderiv ℝ (fderiv ℝ G) 0 = ((2 : ℝ) • π₀).smulRight π₀ := by
    rw [show fderiv ℝ G = fun x ↦ (2 * x 0) • π₀ - π₁ from funext hG_der]
    exact (((π₀.hasFDerivAt.const_mul (2 : ℝ)).smul_const π₀).sub_const π₁).fderiv
  have hG0_val : G 0 = 0 := by simp [G]
  have hRCQ : SatisfiesRobinsonCQ G K 0 := by
    rw [satisfiesRobinsonCQ_iff]
    have huniv : ((fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        G 0 + fderiv ℝ G 0 p.1 - p.2) '' (Set.univ ×ˢ K)) = Set.univ :=
      eq_univ_iff_forall.mpr fun y ↦ ⟨(WithLp.toLp 2 ![0, -y], 0), ⟨mem_univ _, le_rfl⟩, by
        simp [hG0_val, hG0, π₁]⟩
    rw [huniv, interior_univ]
    trivial
  have hmin : IsLocalMinOn f (G ⁻¹' K) 0 := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    exact Eventually.of_forall fun z (hz : z 0 ^ 2 - z 1 ≤ 0) ↦ by
      rw [show f 0 = 0 by simp [f]]
      dsimp [f]
      linarith
  have hkkt_adj : ContinuousLinearMap.adjoint (fderiv ℝ G 0) 1 + gradient f 0 = 0 := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_zero_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      show ⟪gradient f 0, v⟫_ℝ =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradient f 0) v from rfl,
      toDual_gradient, hG0, hf0]
    simp [π₁]
  have hd_tan : fderiv ℝ G 0 d ∈ posTangentConeAt K (G 0) := by
    rw [hG0_val, hG0, show (-π₁) d = 0 by simp [π₁, d]]
    exact zero_mem_posTangentConeAt_of_mem (le_rfl : (0 : ℝ) ∈ K)
  have hw_tan : fderiv ℝ G 0 w + fderiv ℝ (fderiv ℝ G) 0 d d ∈
      innerSecondOrderTangentSet K (G 0) (fderiv ℝ G 0 d) := by
    have h0K : (0 : ℝ) ∈ K := by simp [K]
    rw [hG0_val, show fderiv ℝ G 0 d = 0 by simp [hG0, π₁, d],
      show fderiv ℝ G 0 w + fderiv ℝ (fderiv ℝ G) 0 d d = 0 by simp [hG0, hG2, π₀, π₁, d, w]]
    refine ⟨subset_closure h0K, ?_⟩
    simp [Metric.infDist_zero_of_mem h0K]
  have hfd0 : fderiv ℝ f 0 d = 0 := by simp [hf0, π₁, d]
  refine ⟨isClosed_Iic, convex_Iic 0, by simp [G, K], hRCQ, hmin,
    fun k (hk : k ≤ 0) ↦ by simpa [hG0_val] using hk, hkkt_adj, hd_tan, hw_tan, hfd0,
    second_order_necessary_of_isLocalMinOn_robinsonCQ isClosed_Iic (convex_Iic 0)
      hf_cd.contDiffAt hG_cd.contDiffAt (by simp [G]) hmin hRCQ hw_tan hfd0⟩

/-- Negative witness failing Robinson's CQ where KKT multipliers fail to exist. -/
theorem exists_not_robinsonCQ_no_kkt_real :
    let K : Set ℝ := Set.Iic 0
    let G : ℝ → ℝ := fun x ↦ x ^ 2
    let f : ℝ → ℝ := fun x ↦ x
    IsClosed K ∧ Convex ℝ K ∧ G 0 ∈ K ∧ IsLocalMinOn f (G ⁻¹' K) 0 ∧
      ¬ SatisfiesRobinsonCQ G K 0 ∧
      ¬ ∃ lam : ℝ, (∀ k ∈ K, inner ℝ lam (k - G 0) ≤ 0) ∧
        ContinuousLinearMap.adjoint (fderiv ℝ G 0) lam + gradient f 0 = 0 := by
  intro K G f
  have hG0 : fderiv ℝ G 0 = 0 := ContinuousLinearMap.ext fun v ↦ by
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L v)
      (by simpa using (hasDerivAt_pow 2 (0 : ℝ)) : HasDerivAt G 0 0).hasFDerivAt.fderiv
  have hf0 : gradient f 0 = 1 := by
    rw [gradient_eq_deriv']
    exact (hasDerivAt_id (0 : ℝ)).deriv
  refine ⟨isClosed_Iic, convex_Iic 0, by simp [G, K], ?_, ?_, ?_⟩
  · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    exact Eventually.of_forall fun y (hy : y ^ 2 ≤ 0) ↦ by
      simp [f, sq_eq_zero_iff.mp (le_antisymm hy (sq_nonneg y))]
  · rw [satisfiesRobinsonCQ_iff, show ((fun p : ℝ × ℝ ↦ G 0 + fderiv ℝ G 0 p.1 - p.2) ''
        (Set.univ ×ˢ K)) = Set.Ici 0 from by
      ext y
      simp only [G, K, hG0, mem_image, mem_prod, mem_univ, mem_Iic, true_and,
        Prod.exists, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, ne_eq, zero_apply,
        zero_add, zero_sub, mem_Ici]
      exact ⟨fun ⟨_, k, hk, h⟩ ↦ by linarith, fun hy ↦ ⟨0, -y, by linarith, by linarith⟩⟩,
      interior_Ici]
    exact notMem_Ioi.mpr le_rfl
  · rintro ⟨lam, -, hstat⟩
    rw [hG0, map_zero, zero_apply, zero_add, hf0] at hstat
    exact one_ne_zero hstat

end Witnesses

end VariationalAnalysis
