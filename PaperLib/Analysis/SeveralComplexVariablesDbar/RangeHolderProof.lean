module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.CauchyFantappie
public import PaperLib.Analysis.SeveralComplexVariablesDbar.DolbeaultForm
public import PaperLib.Analysis.SeveralComplexVariablesDbar.FiniteTypeDomain

import PaperLib.Analysis.SeveralComplexVariablesDbar.BochnerMartinelliHolder
import PaperLib.Analysis.SeveralComplexVariablesDbar.ExhaustionHardyLittlewood
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Proof of Lieb–Range Exhaustion-Kernel Hölder Regularity for $\bar\partial$

Under standard Lean axioms, assembly proving
`Complex.range_exhaustionKernel_holderRegularity_core` by combining:

1. `BochnerMartinelliHolder`: uniform $L^\infty$, $C^{0,\alpha}$ Hölder, and exhaustion-limit
   estimates for the canonical Bochner–Martinelli volume potential.
2. `ExhaustionHardyLittlewood`: exhaustion normal-family extraction, passage of interior gradient
   blow-up bounds to convex segments, Weyl regularity for uniform limits of holomorphic
   differences, and global Hardy–Littlewood Hölder regularity on domains with local `C²` defining
   functions.

## Main declarations

* `Complex.range_exhaustionKernel_holderRegularity_core`: proved under standard Lean axioms, core
  theorem proving
  `HasSuboptimalHolderDbarEstimate Ω Δ` from boundedness, pseudoconvexity, local `C²` defining
  functions, and exhaustion-kernel Hölder families at all `0 < 1 / Δ - δ`.
-/

@[expose] public section

open Bornology Filter Finset MeasureTheory Metric Set TauCeti
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology

namespace Complex

section MainAssembly

private lemma exists_holder_solution_of_pos_exp {m : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} {α c : ℝ}
    {Kvol : EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)) →
      EuclideanSpace ℂ (Fin (m + 2))}
    (hc : 0 < c)
    (hKvol : ∀ z ζ, Kvol z ζ =
      (-((c / ‖ζ - z‖ ^ (2 * (m + 2)) : ℝ) : ℂ)) • bochnerMartinelliSupport ζ z)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hdef : ∀ p ∈ frontier Ω, ∃ U r, IsDefiningFunctionAt Ω p U r)
    (hα_pos : 0 < α) (hα_lt1 : α < 1)
    {K₁ K₂ : ℝ}
    {D : ℕ → Set (EuclideanSpace ℂ (Fin (m + 2)))}
    {σ : ℕ → Measure (EuclideanSpace ℂ (Fin (m + 2)))}
    {ν : ℕ → EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2))}
    {Kbdy : ℕ → EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)) →
      EuclideanSpace ℂ (Fin (m + 2)) →L[ℂ] EuclideanSpace ℂ (Fin (m + 2))}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hB : ∀ k, HasPiecewiseC1Boundary (D k) (σ k) (ν k))
    (hcl : ∀ k, closure (D k) ⊆ Ω) (hmono : Monotone D) (hiU : (⋃ k, D k) = Ω)
    (hint : ∀ k, ∀ z ∈ D k, Integrable (fun ζ ↦ ‖Kbdy k z ζ‖) (σ k))
    (hl1 : ∀ k, ∀ z ∈ D k, (∫ ζ, ‖Kbdy k z ζ‖ ∂(σ k)) ≤ K₁)
    (hsol : ∀ k, ∀ f : DolbeaultForm (m + 2) 1, IsClosedDolbeaultFormOnClosure Ω f →
      IsDbar0SolutionOn (D k) f
        (henkinSolutionOp (D k) (σ k) (ν k) Kvol (Kbdy k)
          (fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ))))
    (hgrad : ∀ k, ∀ f : DolbeaultForm (m + 2) 1, IsClosedDolbeaultFormOnClosure Ω f →
      DifferentiableOn ℝ (henkinBoundaryOp (D k) (σ k) (ν k) (Kbdy k)
        (fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ))) (D k) ∧
      ∀ z ∈ D k, ‖fderiv ℝ (henkinBoundaryOp (D k) (σ k) (ν k) (Kbdy k)
          (fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ))) z‖ ≤
        K₂ * dolbeaultSupNormOn (closure Ω) f * infDist z (frontier (D k)) ^ (-(1 - α))) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : DolbeaultForm (m + 2) 1, IsClosedDolbeaultFormOnClosure Ω f →
      ∃ u : EuclideanSpace ℂ (Fin (m + 2)) → ℂ, IsDbar0SolutionOn Ω f u ∧
        BddAbove ((fun z ↦ ‖u z‖) '' Ω) ∧
        scalarSupNormOn Ω u ≤ C * dolbeaultSupNormOn (closure Ω) f ∧
        HolderOnWith (Real.toNNReal (C * dolbeaultSupNormOn (closure Ω) f))
          (Real.toNNReal α) u Ω := by
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_ball (0 : EuclideanSpace ℂ (Fin (m + 2)))
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  have hΩ_sub : Ω ⊆ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) R :=
    hR₀.trans (ball_subset_ball (by linarith [le_max_left R₀ 0]))
  set V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℂ (Fin (m + 2))) 1)
  have hV₁_nn : 0 ≤ V₁ := measureReal_nonneg
  let K₀ : ℝ := c * (2 * ((m + 2 : ℕ) : ℝ) * V₁ * (2 * R))
  have hK₀_nn : 0 ≤ K₀ := by positivity
  let C_BM : ℝ := c * (2 * ((m + 2 : ℕ) : ℝ)) * V₁ *
    (7 + (1 + 2 * ((m + 2 : ℕ) : ℝ) * (4 : ℝ) ^ (2 * (m + 2) - 1)) / (1 - α)) * (2 * R) ^ (1 - α)
  have hC_BM_nn : 0 ≤ C_BM := by
    have h1mα : 0 < 1 - α := sub_pos.mpr hα_lt1
    positivity
  obtain ⟨C_HL, hC_HL_nn, hHL⟩ := exists_global_holder_const_of_definingFunctions
    hΩ_open hΩ_bdd hΩ_ne hdef hα_pos hα_lt1 (K₁ := K₁) hK₂
  let C : ℝ := max (K₀ + K₁) (C_BM + C_HL) + 1
  have hC_pos : 0 < C := by positivity
  have hC_sup : K₀ + K₁ ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hC_hold : C_BM + C_HL ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  let F : EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)) :=
    fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ)
  let M : ℝ := dolbeaultSupNormOn (closure Ω) f
  have hM_nn : 0 ≤ M := dolbeaultSupNormOn_nonneg (closure Ω) f
  have hF_le : ∀ ζ ∈ closure Ω, ‖F ζ‖ ≤ M := fun ζ hζ ↦ by
    rw [norm_toLp_singleOrderEmb_bm]
    exact dolbeaultPointwiseNorm_le_dolbeaultSupNormOn (hf.bddAbove_closure hΩ_bdd) hζ
  let v : ℕ → EuclideanSpace ℂ (Fin (m + 2)) → ℂ := fun k ↦ henkinVolumeOp (D k) Kvol F
  let v_inf : EuclideanSpace ℂ (Fin (m + 2)) → ℂ := henkinVolumeOp Ω Kvol F
  let w : ℕ → EuclideanSpace ℂ (Fin (m + 2)) → ℂ :=
    fun k ↦ henkinBoundaryOp (D k) (σ k) (ν k) (Kbdy k) F
  have hD_open : ∀ k, IsOpen (D k) := fun k ↦ (hB k).isOpen
  have hD_bdd : ∀ k, Bornology.IsBounded (D k) := fun k ↦ (hB k).isBounded
  have hD_sub : ∀ k, D k ⊆ Ω := fun k ↦ hiU ▸ subset_iUnion D k
  have hw_bdd : ∀ k, ∀ z ∈ D k, ‖w k z‖ ≤ K₁ * M := fun k z hz ↦
    norm_henkinBoundaryOp_le (hB k) hM_nn
      (fun ζ hζ ↦ hF_le ζ (subset_closure (hcl k (frontier_subset_closure hζ))))
      (hint k z hz) (hl1 k z hz)
  have hw_lip : ∀ x r, 0 < r → closedBall x r ⊆ Ω →
      ∃ k₀ L, 0 ≤ L ∧ ∀ k ≥ k₀, ∀ y₁ ∈ closedBall x r, ∀ y₂ ∈ closedBall x r,
        ‖w k y₁ - w k y₂‖ ≤ L * dist y₁ y₂ := by
    intro x r hr hsub
    obtain ⟨k₀, hk₀⟩ := exists_exhaustion_index_of_isCompact hD_open hmono hiU
      (isCompact_closedBall x r) hsub
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := (isCompact_closedBall x r).exists_isMinOn
      ⟨x, mem_closedBall_self hr.le⟩ (Metric.continuous_infDist_pt (frontier (D k₀))).continuousOn
    have hd₀_pos : 0 < infDist z₀ (frontier (D k₀)) :=
      infDist_frontier_pos_of_isOpen_isBounded (hD_open k₀) (hD_bdd k₀) (hk₀ hz₀_mem)
    let L : ℝ := K₂ * M * infDist z₀ (frontier (D k₀)) ^ (-(1 - α))
    have hL_nn : 0 ≤ L := by positivity
    refine ⟨k₀, L, hL_nn, fun k hk y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    have hcl_Dk : closedBall x r ⊆ D k := hk₀.trans (hmono hk)
    rw [dist_eq_norm]
    refine Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ ((hgrad k f hf).1 z (hcl_Dk hz)).differentiableAt
        ((hD_open k).mem_nhds (hcl_Dk hz)))
      (fun z hz ↦ ?_) (convex_closedBall x r) hy₂ hy₁
    have hdist_ge : infDist z₀ (frontier (D k₀)) ≤ infDist z (frontier (D k)) :=
      (hz₀_min hz).trans (infDist_frontier_le_of_subset (hD_open k₀) (hD_bdd k₀)
        (hD_open k) (hD_bdd k) (hmono hk) (hk₀ hz))
    have hrpow : infDist z (frontier (D k)) ^ (-(1 - α)) ≤
        infDist z₀ (frontier (D k₀)) ^ (-(1 - α)) :=
      Real.rpow_le_rpow_of_nonpos hd₀_pos hdist_ge (by linarith)
    exact ((hgrad k f hf).2 z (hcl_Dk hz)).trans (mul_le_mul_of_nonneg_left hrpow (by positivity))
  obtain ⟨φ, w_inf, hφ_mono, hw_lim, hw_inf_bdd, hw_inf_cont, hw_unif⟩ :=
    exists_subseq_tendsto_of_bdd_locallyLipschitz hΩ_open hΩ_ne hmono hiU
      (mul_nonneg hK₁ hM_nn) hw_bdd hw_lip
  have hw_seg : ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ d₀ > 0, segment ℝ a b ⊆ Ω →
      (∀ z ∈ segment ℝ a b, d₀ ≤ infDist z (frontier Ω)) →
      ‖w_inf b - w_inf a‖ ≤ K₂ * M * d₀ ^ (-(1 - α)) * ‖b - a‖ :=
    fun a ha b hb d₀ hd₀ hseg hdist ↦
      norm_sub_le_on_segment_of_exhaustion_fderiv hα_lt1 (mul_nonneg hK₂ hM_nn) hΩ_open
        hD_open hD_bdd hmono hiU (fun k ↦ (hgrad k f hf).1) (fun k ↦ (hgrad k f hf).2)
        hφ_mono hw_lim ha hb hd₀ hseg hdist
  have hw_hold : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖w_inf x - w_inf y‖ ≤ C_HL * M * ‖x - y‖ ^ α :=
    hHL M w_inf hM_nn hw_inf_cont hw_inf_bdd hw_seg
  have hv_inf_bdd : ∀ z ∈ Ω, ‖v_inf z‖ ≤ K₀ * M := fun z hz ↦
    norm_henkinVolumeOp_le hΩ_open.measurableSet hM_nn
      (fun ζ hζ ↦ hF_le ζ (subset_closure hζ))
      (integrableOn_bmKernel_norm hc hKvol hΩ_bdd z)
      (integral_bmKernel_le hc hR_pos hKvol hΩ_sub (hΩ_sub hz))
  have hv_inf_hold : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖v_inf x - v_inf y‖ ≤ C_BM * M * ‖x - y‖ ^ α :=
    fun x hx y hy ↦ norm_henkinVolumeOp_bm_sub_le hc hR_pos hα_pos hα_lt1 hKvol
      hΩ_sub Subset.rfl hΩ_open.measurableSet hf hx hy
  have hv_unif : ∀ x r, 0 < r → closedBall x r ⊆ Ω →
      TendstoUniformlyOn (fun j ↦ v (φ j)) v_inf atTop (closedBall x r) := by
    intro x r hr hsub
    have hv_pt : ∀ z ∈ closedBall x r, Tendsto (fun j ↦ v (φ j) z) atTop (𝓝 (v_inf z)) :=
      fun z _ ↦
        (tendsto_henkinVolumeOp_exhaustion hc hKvol hΩ_open hΩ_bdd hD_open hmono hiU hf z).comp
          hφ_mono.tendsto_atTop
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let L_bm : ℝ := C_BM * M + 1
    have hL_pos : 0 < L_bm := by positivity
    let δ : ℝ := (ε / (3 * L_bm)) ^ (1 / α)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
    obtain ⟨t, htK, htcov⟩ := (isCompact_closedBall x r).elim_nhds_subcover (fun p ↦ ball p δ)
      (fun p _ ↦ Metric.ball_mem_nhds p hδ_pos)
    have hfin : ∀ᶠ j in atTop, ∀ p ∈ t, ‖v_inf p - v (φ j) p‖ < ε / 3 := by
      refine Filter.eventually_all_finset t |>.mpr fun p hp ↦ ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hv_pt p (htK p hp)) (ε / 3) (by positivity)
      filter_upwards [eventually_ge_atTop N] with j hj
      have hlt := hN j hj
      rwa [dist_comm, dist_eq_norm] at hlt
    filter_upwards [hfin] with j hj_fin y hy
    have hy_cov := htcov hy
    simp only [mem_iUnion, exists_prop] at hy_cov
    obtain ⟨p, hpt_mem, hyp⟩ := hy_cov
    have hyp_lt : ‖y - p‖ < δ := by simpa [mem_ball, dist_eq_norm] using hyp
    have hpow_lt : ‖y - p‖ ^ α < ε / (3 * L_bm) := by
      calc ‖y - p‖ ^ α < δ ^ α := Real.rpow_lt_rpow (norm_nonneg _) hyp_lt hα_pos
        _ = ε / (3 * L_bm) := by
            dsimp [δ]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    have hmod_le : C_BM * M * ‖y - p‖ ^ α < ε / 3 := by
      have h1 : C_BM * M * ‖y - p‖ ^ α ≤ L_bm * ‖y - p‖ ^ α :=
        mul_le_mul_of_nonneg_right (by dsimp [L_bm]; linarith) (Real.rpow_nonneg (norm_nonneg _) _)
      have h2 : L_bm * ‖y - p‖ ^ α < L_bm * (ε / (3 * L_bm)) :=
        mul_lt_mul_of_pos_left hpow_lt hL_pos
      have h3 : L_bm * (ε / (3 * L_bm)) = ε / 3 := by field_simp [hL_pos.ne']
      linarith
    have hvp_j : ‖v (φ j) p - v (φ j) y‖ ≤ C_BM * M * ‖y - p‖ ^ α := by
      rw [norm_sub_rev (v (φ j) p)]
      exact norm_henkinVolumeOp_bm_sub_le hc hR_pos hα_pos hα_lt1 hKvol
        hΩ_sub (hD_sub (φ j)) (hD_open (φ j)).measurableSet hf (hsub hy) (hsub (htK p hpt_mem))
    have hvp_inf : ‖v_inf y - v_inf p‖ ≤ C_BM * M * ‖y - p‖ ^ α :=
      hv_inf_hold y (hsub hy) p (hsub (htK p hpt_mem))
    rw [dist_eq_norm]
    calc ‖v_inf y - v (φ j) y‖ =
        ‖(v_inf y - v_inf p) + (v_inf p - v (φ j) p) + (v (φ j) p - v (φ j) y)‖ := by ring_nf
      _ ≤ ‖v_inf y - v_inf p‖ + ‖v_inf p - v (φ j) p‖ + ‖v (φ j) p - v (φ j) y‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hj_fin p hpt_mem]
      _ = ε := by ring
  let u_inf : EuclideanSpace ℂ (Fin (m + 2)) → ℂ := fun z ↦ v_inf z + w_inf z
  have hu_sol : IsDbar0SolutionOn Ω f u_inf := by
    have hloc : ∀ z₀ ∈ Ω, DifferentiableAt ℝ u_inf z₀ ∧
        ∀ I : Fin 1 ↪o Fin (m + 2), dbar0 u_inf I z₀ = f I z₀ := by
      intro z₀ hz₀
      obtain ⟨r₀, hr₀, hsub₀⟩ := Metric.isOpen_iff.mp hΩ_open z₀ hz₀
      let r : ℝ := r₀ / 2
      have hr : 0 < r := half_pos hr₀
      have hcl_sub : closedBall z₀ r ⊆ Ω :=
        (closedBall_subset_ball (half_lt_self hr₀)).trans hsub₀
      obtain ⟨k₀, hk₀⟩ := exists_exhaustion_index_of_isCompact hD_open hmono hiU
        (isCompact_closedBall z₀ r) hcl_sub
      let u₀ : EuclideanSpace ℂ (Fin (m + 2)) → ℂ :=
        henkinSolutionOp (D k₀) (σ k₀) (ν k₀) Kvol (Kbdy k₀) F
      let h : ℕ → EuclideanSpace ℂ (Fin (m + 2)) → ℂ := fun j z ↦
        henkinSolutionOp (D (φ (j + k₀))) (σ (φ (j + k₀))) (ν (φ (j + k₀))) Kvol
          (Kbdy (φ (j + k₀))) F z - u₀ z
      let h_inf : EuclideanSpace ℂ (Fin (m + 2)) → ℂ := fun z ↦ u_inf z - u₀ z
      have hh_holo : ∀ j, DifferentiableOn ℂ (h j) (ball z₀ r) := by
        intro j z hz
        have hz_cl : z ∈ closedBall z₀ r := ball_subset_closedBall hz
        have hz_k0 : z ∈ D k₀ := hk₀ hz_cl
        have hk0_le : k₀ ≤ φ (j + k₀) :=
          (Nat.le_add_left k₀ j).trans (hφ_mono.id_le (j + k₀))
        have hz_kj : z ∈ D (φ (j + k₀)) := hmono hk0_le hz_k0
        have hsol_j := hsol (φ (j + k₀)) f hf
        have hsol_0 := hsol k₀ f hf
        have hdj : DifferentiableAt ℝ (henkinSolutionOp (D (φ (j + k₀))) (σ (φ (j + k₀)))
            (ν (φ (j + k₀))) Kvol (Kbdy (φ (j + k₀))) F) z :=
          (hsol_j.1 z hz_kj).differentiableAt ((hD_open _).mem_nhds hz_kj)
        have hd0 : DifferentiableAt ℝ u₀ z :=
          (hsol_0.1 z hz_k0).differentiableAt ((hD_open k₀).mem_nhds hz_k0)
        have hdiff_h : DifferentiableAt ℝ (h j) z := hdj.sub hd0
        refine (differentiableAt_complex_of_dbar0_eq_zero hdiff_h fun I ↦ ?_).differentiableWithinAt
        have hsub_eq : h j =
            henkinSolutionOp (D (φ (j + k₀))) (σ (φ (j + k₀))) (ν (φ (j + k₀))) Kvol
              (Kbdy (φ (j + k₀))) F + (-1 : ℂ) • u₀ := by
          funext w; simp [h, sub_eq_add_neg]
        rw [hsub_eq, dbar0_add hdj (hd0.const_smul (-1 : ℂ)), dbar0_const_smul,
          hsol_j.2 I z hz_kj, hsol_0.2 I z hz_k0]
        ring
      have hh_unif : TendstoUniformlyOn h h_inf atTop (ball z₀ r) := by
        have hshift : ∀ {g : ℕ → EuclideanSpace ℂ (Fin (m + 2)) → ℂ} {g₀},
            TendstoUniformlyOn g g₀ atTop (ball z₀ r) →
            TendstoUniformlyOn (fun j ↦ g (j + k₀)) g₀ atTop (ball z₀ r) := by
          intro g g₀ hg
          rw [Metric.tendstoUniformlyOn_iff] at hg ⊢
          intro ε hε
          obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hg ε hε)
          filter_upwards [eventually_ge_atTop N] with j hj z hz
          exact hN (j + k₀) (hj.trans (Nat.le_add_right j k₀)) z hz
        have hv_u := hshift ((hv_unif z₀ r hr hcl_sub).mono ball_subset_closedBall)
        have hw_u := hshift ((hw_unif z₀ r hr hcl_sub).mono ball_subset_closedBall)
        have hsum_u : TendstoUniformlyOn (fun j z ↦ v (φ (j + k₀)) z + w (φ (j + k₀)) z)
            u_inf atTop (ball z₀ r) := by
          rw [Metric.tendstoUniformlyOn_iff] at hv_u hw_u ⊢
          intro ε hε
          filter_upwards [hv_u (ε / 2) (half_pos hε),
            hw_u (ε / 2) (half_pos hε)] with j hjv hjw z hz
          have hvz : ‖v_inf z - v (φ (j + k₀)) z‖ < ε / 2 := by
            simpa [dist_eq_norm] using hjv z hz
          have hwz : ‖w_inf z - w (φ (j + k₀)) z‖ < ε / 2 := by
            simpa [dist_eq_norm] using hjw z hz
          rw [dist_eq_norm]
          calc ‖u_inf z - (v (φ (j + k₀)) z + w (φ (j + k₀)) z)‖ =
              ‖(v_inf z - v (φ (j + k₀)) z) + (w_inf z - w (φ (j + k₀)) z)‖ := by
                dsimp [u_inf]; ring_nf
            _ ≤ ‖v_inf z - v (φ (j + k₀)) z‖ + ‖w_inf z - w (φ (j + k₀)) z‖ := norm_add_le _ _
            _ < ε / 2 + ε / 2 := add_lt_add hvz hwz
            _ = ε := add_halves ε
        rw [Metric.tendstoUniformlyOn_iff] at hsum_u ⊢
        intro ε hε
        filter_upwards [hsum_u ε hε] with j hj z hz
        have heq_diff : h_inf z - h j z = u_inf z - (v (φ (j + k₀)) z + w (φ (j + k₀)) z) := by
          simp only [h_inf, h, henkinSolutionOp_apply, v, w]; ring
        rw [dist_eq_norm, heq_diff, ← dist_eq_norm]
        exact hj z hz
      have hh_cont : ContinuousOn h_inf (ball z₀ r) := by
        have hv_cont : ContinuousOn v_inf (ball z₀ r) := fun z hz ↦ by
          refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
          let L_bm : ℝ := C_BM * M + 1
          have hL_pos : 0 < L_bm := by positivity
          refine ⟨(ε / L_bm) ^ (1 / α), Real.rpow_pos_of_pos (by positivity) _, fun y hy hyz ↦ ?_⟩
          rw [dist_eq_norm] at hyz ⊢
          have h1 := hv_inf_hold y (hcl_sub (ball_subset_closedBall hy))
            z (hcl_sub (ball_subset_closedBall hz))
          have h2 : ‖y - z‖ ^ α < ε / L_bm := by
            calc ‖y - z‖ ^ α < ((ε / L_bm) ^ (1 / α)) ^ α :=
                  Real.rpow_lt_rpow (norm_nonneg _) hyz hα_pos
              _ = ε / L_bm := by
                  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne',
                    Real.rpow_one]
          have h3 : C_BM * M * ‖y - z‖ ^ α ≤ L_bm * ‖y - z‖ ^ α :=
            mul_le_mul_of_nonneg_right (by dsimp [L_bm]; linarith)
              (Real.rpow_nonneg (norm_nonneg _) _)
          have h4 : L_bm * ‖y - z‖ ^ α < L_bm * (ε / L_bm) := mul_lt_mul_of_pos_left h2 hL_pos
          have h5 : L_bm * (ε / L_bm) = ε := mul_div_cancel₀ ε hL_pos.ne'
          linarith
        have hu0_cont : ContinuousOn u₀ (ball z₀ r) :=
          ((hsol k₀ f hf).1.mono (ball_subset_closedBall.trans hk₀)).continuousOn
        exact (hv_cont.add (hw_inf_cont.mono (ball_subset_closedBall.trans hcl_sub))).sub hu0_cont
      have hh_inf_holo : DifferentiableOn ℂ h_inf (ball z₀ r) :=
        differentiableOn_of_tendstoUniformlyOn_holomorphic isOpen_ball hh_holo hh_unif hh_cont
      have hh_at : DifferentiableAt ℂ h_inf z₀ :=
        (hh_inf_holo z₀ (mem_ball_self hr)).differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_self hr))
      have hu0_at : DifferentiableAt ℝ u₀ z₀ :=
        ((hsol k₀ f hf).1 z₀ (hk₀ (mem_closedBall_self hr.le))).differentiableAt
          ((hD_open k₀).mem_nhds (hk₀ (mem_closedBall_self hr.le)))
      have hu_eq : u_inf = u₀ + h_inf := by funext w; simp [h_inf]
      refine ⟨hu_eq ▸ hu0_at.add (hh_at.restrictScalars ℝ), fun I ↦ ?_⟩
      rw [hu_eq, dbar0_add hu0_at (hh_at.restrictScalars ℝ), (hsol k₀ f hf).2 I z₀
        (hk₀ (mem_closedBall_self hr.le))]
      have hbar0 : dbar0 h_inf I z₀ = 0 := by
        rw [dbar0_apply, dbarCoord_def, hh_at.conjWirtingerDeriv_eq_zero]
        rfl
      rw [hbar0, add_zero]
    exact ⟨fun z hz ↦ (hloc z hz).1.differentiableWithinAt, fun I z hz ↦ (hloc z hz).2 I⟩
  have hu_bdd_pt : ∀ z ∈ Ω, ‖u_inf z‖ ≤ C * M := fun z hz ↦
    calc ‖u_inf z‖ = ‖v_inf z + w_inf z‖ := rfl
      _ ≤ ‖v_inf z‖ + ‖w_inf z‖ := norm_add_le _ _
      _ ≤ K₀ * M + K₁ * M := add_le_add (hv_inf_bdd z hz) (hw_inf_bdd z hz)
      _ = (K₀ + K₁) * M := by ring
      _ ≤ C * M := mul_le_mul_of_nonneg_right hC_sup hM_nn
  have hu_hold_pt : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖u_inf x - u_inf y‖ ≤ C * M * ‖x - y‖ ^ α := fun x hx y hy ↦
    calc ‖u_inf x - u_inf y‖ = ‖(v_inf x - v_inf y) + (w_inf x - w_inf y)‖ := by
          dsimp [u_inf]; ring_nf
      _ ≤ ‖v_inf x - v_inf y‖ + ‖w_inf x - w_inf y‖ := norm_add_le _ _
      _ ≤ C_BM * M * ‖x - y‖ ^ α + C_HL * M * ‖x - y‖ ^ α :=
          add_le_add (hv_inf_hold x hx y hy) (hw_hold x hx y hy)
      _ = (C_BM + C_HL) * M * ‖x - y‖ ^ α := by ring
      _ ≤ C * M * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_hold hM_nn) (Real.rpow_nonneg (norm_nonneg _) α)
  refine ⟨u_inf, hu_sol, ⟨C * M, by rintro _ ⟨z, hz, rfl⟩; exact hu_bdd_pt z hz⟩,
    scalarSupNormOn_le (mul_nonneg hC_pos.le hM_nn) hu_bdd_pt, ?_⟩
  intro x hx y hy
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal (C * M) (mul_nonneg hC_pos.le hM_nn),
    Real.coe_toNNReal α hα_pos.le,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα_pos.le,
    ← ENNReal.ofReal_mul (mul_nonneg hC_pos.le hM_nn)]
  exact ENNReal.ofReal_le_ofReal (by simpa only [dist_eq_norm] using hu_hold_pt x hx y hy)

/-- **standard Lean axioms Core Theorem for `range_exhaustionKernel_holderRegularity`**:
establishes
`HasSuboptimalHolderDbarEstimate Ω Δ` on any bounded pseudoconvex domain `Ω ⊆ ℂ^{m+2}` with local
`C²` defining functions and exhaustion-kernel Hölder families at all `0 < 1 / Δ - δ`. -/
theorem range_exhaustionKernel_holderRegularity_core {m : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} {Δ c : ℝ}
    {Kvol : EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)) →
      EuclideanSpace ℂ (Fin (m + 2))}
    (hc : 0 < c)
    (hKvol : ∀ z ζ, Kvol z ζ =
      (-((c / ‖ζ - z‖ ^ (2 * (m + 2)) : ℝ) : ℂ)) • bochnerMartinelliSupport ζ z)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_psc : IsPseudoconvex Ω)
    (hdef : ∀ p ∈ frontier Ω, ∃ U r, IsDefiningFunctionAt Ω p U r)
    (hΔ : 1 ≤ Δ)
    (hexh : ∀ δ : ℝ, 0 < δ → 0 < 1 / Δ - δ →
      ∃ (K₁ K₂ : ℝ)
        (D : ℕ → Set (EuclideanSpace ℂ (Fin (m + 2))))
        (σ : ℕ → Measure (EuclideanSpace ℂ (Fin (m + 2))))
        (ν : ℕ → EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)))
        (Kbdy : ℕ → EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)) →
          EuclideanSpace ℂ (Fin (m + 2)) →L[ℂ] EuclideanSpace ℂ (Fin (m + 2))),
        0 ≤ K₁ ∧ 0 ≤ K₂ ∧ (∀ k, HasPiecewiseC1Boundary (D k) (σ k) (ν k)) ∧
        (∀ k, closure (D k) ⊆ Ω) ∧ Monotone D ∧ (⋃ k, D k) = Ω ∧
        (∀ k, ∀ z ∈ D k, Integrable (fun ζ ↦ ‖Kbdy k z ζ‖) (σ k)) ∧
        (∀ k, ∀ z ∈ D k, (∫ ζ, ‖Kbdy k z ζ‖ ∂(σ k)) ≤ K₁) ∧
        (∀ k, ∀ f : DolbeaultForm (m + 2) 1, IsClosedDolbeaultFormOnClosure Ω f →
          IsDbar0SolutionOn (D k) f
            (henkinSolutionOp (D k) (σ k) (ν k) Kvol (Kbdy k)
              (fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ)))) ∧
        ∀ k, ∀ f : DolbeaultForm (m + 2) 1, IsClosedDolbeaultFormOnClosure Ω f →
          DifferentiableOn ℝ (henkinBoundaryOp (D k) (σ k) (ν k) (Kbdy k)
            (fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ))) (D k) ∧
          ∀ z ∈ D k, ‖fderiv ℝ (henkinBoundaryOp (D k) (σ k) (ν k) (Kbdy k)
              (fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ))) z‖ ≤
            K₂ * dolbeaultSupNormOn (closure Ω) f *
              infDist z (frontier (D k)) ^ (-(1 - (1 / Δ - δ)))) :
    HasSuboptimalHolderDbarEstimate Ω Δ := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · intro δ _
    refine ⟨1, zero_lt_one, fun f _ ↦
      ⟨0, ⟨fun _ hx ↦ False.elim hx, fun _ _ hx ↦ False.elim hx⟩, by simp, by simp, ?_⟩⟩
    intro x hx; exact False.elim hx
  intro δ hδ
  rcases lt_or_ge 0 (1 / Δ - δ) with hpos | hnonpos
  · have hlt1 : 1 / Δ - δ < 1 := by
      have h1 : 1 / Δ ≤ 1 := div_le_one_of_le₀ hΔ (by positivity)
      linarith
    obtain ⟨K₁, K₂, D, σ, ν, Kbdy, hK₁, hK₂, hB, hcl, hmono, hiU, hint, hl1, hsol, hgrad⟩ :=
      hexh δ hδ hpos
    exact exists_holder_solution_of_pos_exp hc hKvol hΩ_bdd hΩ_psc.isOpen hΩ_ne hdef hpos hlt1
      hK₁ hK₂ hB hcl hmono hiU hint hl1 hsol hgrad
  · have hδ₀_pos : 0 < 1 / (2 * Δ) := by positivity
    have hdiff_pos : 0 < 1 / Δ - 1 / (2 * Δ) := by
      have h : 1 / Δ - 1 / (2 * Δ) = 1 / (2 * Δ) := by
        field_simp [show Δ ≠ 0 by linarith]; ring
      rw [h]; exact hδ₀_pos
    have hdiff_lt1 : 1 / Δ - 1 / (2 * Δ) < 1 := by
      have h1 : 1 / Δ ≤ 1 := div_le_one_of_le₀ hΔ (by positivity)
      linarith
    obtain ⟨K₁, K₂, D, σ, ν, Kbdy, hK₁, hK₂, hB, hcl, hmono, hiU, hint, hl1, hsol, hgrad⟩ :=
      hexh (1 / (2 * Δ)) hδ₀_pos hdiff_pos
    obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_holder_solution_of_pos_exp hc hKvol hΩ_bdd hΩ_psc.isOpen
      hΩ_ne hdef hdiff_pos hdiff_lt1 hK₁ hK₂ hB hcl hmono hiU hint hl1 hsol hgrad
    refine ⟨2 * C₀, by positivity, fun f hf ↦ ?_⟩
    obtain ⟨u, hu_sol, hu_bdd, hu_sup, _⟩ := hC₀ f hf
    let M : ℝ := dolbeaultSupNormOn (closure Ω) f
    have hM_nn : 0 ≤ M := dolbeaultSupNormOn_nonneg (closure Ω) f
    have hu_pt : ∀ z ∈ Ω, ‖u z‖ ≤ C₀ * M := fun z hz ↦
      (norm_le_scalarSupNormOn hu_bdd hz).trans hu_sup
    refine ⟨u, hu_sol, hu_bdd, hu_sup.trans (by nlinarith), ?_⟩
    rw [Real.toNNReal_of_nonpos hnonpos]
    intro x hx y hy
    rw [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, edist_dist,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal (2 * C₀ * M) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm]
    calc ‖u x - u y‖ ≤ ‖u x‖ + ‖u y‖ := norm_sub_le _ _
      _ ≤ C₀ * M + C₀ * M := add_le_add (hu_pt x hx) (hu_pt y hy)
      _ = 2 * C₀ * M := by ring

end MainAssembly

end Complex
