/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Hilbert

import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity

/-!
# Interior Denjoy--Wolff Contraction and $H^1$-Primitive Bounds on the Unit Disc

Establishes two classical function-theoretic results on the open unit disc
`Metric.ball (0 : ℂ) 1` and its Hardy Hilbert space `Complex.DiskHardySpace 2`
($H^2(\mathbb{D})$), proved under standard Lean axioms:

1. **Interior Denjoy--Wolff contraction**: if a holomorphic self-map `φ` of
   `Metric.ball (0 : ℂ) 1` fixes an interior point `β ∈ Metric.ball (0 : ℂ) 1` and is not a disc
   automorphism (`¬ Set.BijOn φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)`), then its
   iterates `φ^[n]` converge uniformly on compact subsets of `Metric.ball (0 : ℂ) 1` to the
   constant `β`. Consequently, every continuous `φ`-invariant map from `Metric.ball (0 : ℂ) 1`
   into a Hausdorff topological space is constant.
2. **Radial $H^1$-primitive bound and image boundedness**: via the radial Fundamental Theorem of
   Calculus and an elementary finite Hilbert inequality on Taylor polynomials, any holomorphic
   function `h` on `Metric.ball (0 : ℂ) 1` satisfying `deriv h z = F z ^ 2` for some
   `F : DiskHardySpace 2` obeys `‖h z - h 0‖ ≤ 4 * ‖F‖ ^ 2` on `Metric.ball (0 : ℂ) 1` and
   therefore maps `Metric.ball (0 : ℂ) 1` onto a metrically bounded set.

## Main declarations

* `Complex.DiskHardySpace.tendstoUniformlyOn_iterate_of_fixedPt_not_bijOn`:
  uniform convergence of `φ^[n]` to `β` on compact subsets of `Metric.ball (0 : ℂ) 1` for a
  non-automorphic holomorphic self-map `φ` fixing `β ∈ Metric.ball (0 : ℂ) 1`.
* `Complex.DiskHardySpace.tendsto_iterate_of_fixedPt_not_bijOn`:
  pointwise convergence `φ^[n] z → β` on `Metric.ball (0 : ℂ) 1`.
* `Complex.DiskHardySpace.eqOn_const_of_comp_eq_of_fixedPt_not_bijOn`:
  constancy of continuous `φ`-invariant functions on `Metric.ball (0 : ℂ) 1` into any Hausdorff
  space when `φ` is non-automorphic and fixes `β ∈ Metric.ball (0 : ℂ) 1`.
* `Complex.DiskHardySpace.norm_sub_apply_zero_le_four_mul_norm_sq`:
  uniform radial growth bound `‖h z - h 0‖ ≤ 4 * ‖F‖ ^ 2` on `Metric.ball (0 : ℂ) 1` whenever
  `deriv h z = F z ^ 2` for `F : DiskHardySpace 2`.
* `Complex.DiskHardySpace.isBounded_image_of_deriv_eq_sq_diskHardySpace`:
  metric boundedness of `h '' Metric.ball (0 : ℂ) 1` whenever `deriv h z = F z ^ 2` on
  `Metric.ball (0 : ℂ) 1` for `F : DiskHardySpace 2`.
-/

public section

open Filter Metric Set Topology

namespace Complex.DiskHardySpace

/-! ### Section 1: Interior Denjoy--Wolff Contraction on `Metric.ball (0 : ℂ) 1` -/

section DenjoyWolff

private lemma norm_dslope_zero_lt_one_of_not_bijOn {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hmaps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (h0 : ψ 0 = 0)
    (hnbij : ¬ BijOn ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    ‖dslope ψ 0 w‖ < 1 := by
  have hmaps_cl : MapsTo ψ (ball (0 : ℂ) 1) (closedBall (ψ 0) 1) := fun z hz ↦ by
    rw [h0]; exact ball_subset_closedBall (hmaps hz)
  have hle : ‖dslope ψ 0 w‖ ≤ 1 / 1 :=
    Complex.norm_dslope_le_div_of_mapsTo_ball hψ hmaps_cl hw
  rw [div_one] at hle
  refine lt_of_le_of_ne hle fun heq ↦ hnbij ?_
  obtain ⟨ζ, hζ_norm, haff⟩ :=
    Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hψ hmaps_cl
      ⟨w, hw, heq.trans (div_one 1).symm⟩
  rw [div_one] at hζ_norm
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (hζ_norm.symm ▸ one_ne_zero)
  have hψ_eq : ∀ z ∈ ball (0 : ℂ) 1, ψ z = z * ζ := fun z hz ↦ by
    simpa [h0, smul_eq_mul] using haff hz
  have hg_maps : MapsTo (fun z : ℂ ↦ z * ζ⁻¹) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_inv, hζ_norm, inv_one, mul_one]
    exact mem_ball_zero_iff.mp hz
  refine InvOn.bijOn ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩ hmaps hg_maps
  · rw [hψ_eq z hz, mul_assoc, mul_inv_cancel₀ hζ0, mul_one]
  · rw [hψ_eq _ (hg_maps hz), mul_assoc, inv_mul_cancel₀ hζ0, mul_one]

private lemma tendstoUniformlyOn_iterate_zero_of_fixedPt_zero {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hmaps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (h0 : ψ 0 = 0)
    (hnbij : ¬ BijOn ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    TendstoUniformlyOn (fun (n : ℕ) w ↦ ψ^[n] w) (fun _ ↦ (0 : ℂ)) atTop
      (closedBall (0 : ℂ) r) := by
  have hd_cont : ContinuousOn (dslope ψ 0) (ball (0 : ℂ) 1) :=
    (continuousOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr
      ⟨hψ.continuousOn,
        hψ.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))⟩
  have hcb_sub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr1
  obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr0.le⟩ (hd_cont.mono hcb_sub).norm
  set θ : ℝ := ‖dslope ψ 0 w₀‖
  have hθ0 : 0 ≤ θ := norm_nonneg _
  have hθ1 : θ < 1 :=
    norm_dslope_zero_lt_one_of_not_bijOn hψ hmaps h0 hnbij (hcb_sub hw₀_mem)
  have hstep : ∀ w ∈ closedBall (0 : ℂ) r,
      ψ w ∈ closedBall (0 : ℂ) r ∧ ‖ψ w‖ ≤ θ * ‖w‖ := fun w hw ↦ by
    have hmul : ψ w = w * dslope ψ 0 w := by
      simpa [h0, smul_eq_mul] using (sub_smul_dslope ψ 0 w).symm
    have hle : ‖ψ w‖ ≤ θ * ‖w‖ := by
      rw [hmul, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hw₀_max hw) (norm_nonneg w)
    exact ⟨mem_closedBall_zero_iff.mpr (by nlinarith [mem_closedBall_zero_iff.mp hw]), hle⟩
  have hit : ∀ (n : ℕ), ∀ w ∈ closedBall (0 : ℂ) r,
      ψ^[n] w ∈ closedBall (0 : ℂ) r ∧ ‖ψ^[n] w‖ ≤ θ ^ n * r := fun n ↦ by
    induction n with
    | zero => exact fun w hw ↦ ⟨hw, by simpa using mem_closedBall_zero_iff.mp hw⟩
    | succ n ih =>
      intro w hw
      obtain ⟨hmem_n, hnorm_n⟩ := ih w hw
      obtain ⟨hmem_s, hnorm_s⟩ := hstep (ψ^[n] w) hmem_n
      rw [Function.iterate_succ_apply']
      refine ⟨hmem_s, hnorm_s.trans ?_⟩
      calc θ * ‖ψ^[n] w‖ ≤ θ * (θ ^ n * r) := mul_le_mul_of_nonneg_left hnorm_n hθ0
        _ = θ ^ (n + 1) * r := by rw [pow_succ', mul_assoc]
  have hlim : Tendsto (fun n : ℕ ↦ θ ^ n * r) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const r
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [(tendsto_order.mp hlim).2 ε hε] with n hn w hw
  rw [dist_zero_left]; exact (hit n w hw).2.trans_lt hn

/-- **Interior Denjoy--Wolff contraction**: if a holomorphic self-map `φ` of
`Metric.ball (0 : ℂ) 1` fixes `β ∈ Metric.ball (0 : ℂ) 1` and is not a bijection of
`Metric.ball (0 : ℂ) 1` onto itself, then the iterates `φ^[n]` converge uniformly to the
constant `β` on every compact subset `K ⊆ Metric.ball (0 : ℂ) 1`. -/
theorem tendstoUniformlyOn_iterate_of_fixedPt_not_bijOn {φ : ℂ → ℂ} {β : ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hnbij : ¬ BijOn φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hβ : β ∈ ball (0 : ℂ) 1) (hfix : φ β = β) {K : Set ℂ}
    (hK : IsCompact K) (hKsub : K ⊆ ball (0 : ℂ) 1) :
    TendstoUniformlyOn (fun (n : ℕ) z ↦ φ^[n] z) (fun _ ↦ β) atTop K := by
  set m : ℂ → ℂ := Complex.mobiusInvolution β
  set ψ : ℂ → ℂ := m ∘ φ ∘ m
  have hβ1 : ‖β‖ < 1 := mem_ball_zero_iff.mp hβ
  have hm_diff : DifferentiableOn ℂ m (ball (0 : ℂ) 1) :=
    Complex.differentiableOn_mobiusInvolution hβ1
  have hm_maps : MapsTo m (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    Complex.mapsTo_mobiusInvolution_ball hβ
  have hm_inv : ∀ z ∈ ball (0 : ℂ) 1, m (m z) = z := fun z hz ↦
    Complex.mobiusInvolution_involutive hβ1 (mem_ball_zero_iff.mp hz).le
  have hm_bij : BijOn m (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    InvOn.bijOn ⟨hm_inv, hm_inv⟩ hm_maps hm_maps
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
    hm_diff.comp (hφ.comp hm_diff hm_maps) (hmaps.comp hm_maps)
  have hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    hm_maps.comp (hmaps.comp hm_maps)
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ, m, Function.comp_apply]
    rw [Complex.mobiusInvolution_zero_right, hfix, Complex.mobiusInvolution_self]
  have hψ_nbij : ¬ BijOn ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun hbij ↦
    hnbij ((hm_bij.comp (hbij.comp hm_bij)).congr fun z hz ↦ by
      change m (m (φ (m (m z)))) = φ z
      rw [hm_inv z hz, hm_inv (φ z) (hmaps hz)])
  have hconj : ∀ (n : ℕ), ∀ z ∈ ball (0 : ℂ) 1,
      φ^[n] z ∈ ball (0 : ℂ) 1 ∧ m (ψ^[n] (m z)) = φ^[n] z := fun n ↦ by
    induction n with
    | zero => exact fun z hz ↦ ⟨hz, hm_inv z hz⟩
    | succ n ih =>
      intro z hz
      obtain ⟨hz_n, heq_n⟩ := ih z hz
      refine ⟨by rw [Function.iterate_succ_apply']; exact hmaps hz_n, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change m (m (φ (m (ψ^[n] (m z))))) = φ (φ^[n] z)
      rw [heq_n, hm_inv _ (hmaps hz_n)]
  obtain ⟨r, hr0, hr1, hsub_r⟩ :
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ m '' K ⊆ closedBall (0 : ℂ) r := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
    · have hL_cpt : IsCompact (m '' K) :=
        hK.image_of_continuousOn (hm_diff.continuousOn.mono hKsub)
      have hL_sub : m '' K ⊆ ball (0 : ℂ) 1 :=
        image_subset_iff.mpr fun z hz ↦ hm_maps (hKsub hz)
      obtain ⟨u₀, hu₀_mem, hu₀_max⟩ :=
        hL_cpt.exists_isMaxOn (hKne.image m) continuous_norm.continuousOn
      have hu₀1 : ‖u₀‖ < 1 := mem_ball_zero_iff.mp (hL_sub hu₀_mem)
      exact ⟨max (1 / 2) ‖u₀‖, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
        max_lt (by norm_num) hu₀1,
        fun u hu ↦ mem_closedBall_zero_iff.mpr ((hu₀_max hu).trans (le_max_right _ _))⟩
  have hunif_ψ :=
    tendstoUniformlyOn_iterate_zero_of_fixedPt_zero hψ_diff hψ_maps hψ0 hψ_nbij hr0 hr1
  have hm_cont0 : ContinuousAt m 0 :=
    hm_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨δ, hδ, hδ_m⟩ := Metric.continuousAt_iff.mp hm_cont0 ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_ψ δ hδ] with n hn z hz
  have hdist_ψ : dist (ψ^[n] (m z)) 0 < δ := by
    simpa only [dist_comm] using hn (m z) (hsub_r (mem_image_of_mem m hz))
  have hm0 : m 0 = β := Complex.mobiusInvolution_zero_right β
  rw [← (hconj n z (hKsub hz)).2, ← hm0, dist_comm]; exact hδ_m hdist_ψ

/-- **Pointwise Denjoy--Wolff convergence**: if a holomorphic self-map `φ` of
`Metric.ball (0 : ℂ) 1` fixes `β ∈ Metric.ball (0 : ℂ) 1` and is not a bijection of
`Metric.ball (0 : ℂ) 1` onto itself, then `φ^[n] z → β` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem tendsto_iterate_of_fixedPt_not_bijOn {φ : ℂ → ℂ} {β : ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hnbij : ¬ BijOn φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hβ : β ∈ ball (0 : ℂ) 1) (hfix : φ β = β) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    Tendsto (fun n : ℕ ↦ φ^[n] z) atTop (𝓝 β) :=
  (tendstoUniformlyOn_iterate_of_fixedPt_not_bijOn hφ hmaps hnbij hβ hfix
    isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at (mem_singleton z)

/-- Every continuous map `g` from `Metric.ball (0 : ℂ) 1` into a Hausdorff space `E` that is
invariant under a non-automorphic holomorphic self-map `φ` fixing `β ∈ Metric.ball (0 : ℂ) 1`
is constant on `Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_const_of_comp_eq_of_fixedPt_not_bijOn {E : Type*} [TopologicalSpace E] [T2Space E]
    {φ : ℂ → ℂ} {g : ℂ → E} {β : ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hnbij : ¬ BijOn φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hβ : β ∈ ball (0 : ℂ) 1) (hfix : φ β = β)
    (hg : ContinuousOn g (ball (0 : ℂ) 1))
    (hinv : ∀ z ∈ ball (0 : ℂ) 1, g (φ z) = g z) :
    ∀ z ∈ ball (0 : ℂ) 1, g z = g β := fun z hz ↦ by
  have hit : ∀ n : ℕ, φ^[n] z ∈ ball (0 : ℂ) 1 ∧ g (φ^[n] z) = g z := fun n ↦ by
    induction n with
    | zero => exact ⟨hz, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hmaps ih.1, (hinv _ ih.1).trans ih.2⟩
  have hlim₁ : Tendsto (fun n : ℕ ↦ g (φ^[n] z)) atTop (𝓝 (g β)) :=
    (hg.continuousAt (isOpen_ball.mem_nhds hβ)).tendsto.comp
      (tendsto_iterate_of_fixedPt_not_bijOn hφ hmaps hnbij hβ hfix hz)
  have hlim₂ : Tendsto (fun n : ℕ ↦ g (φ^[n] z)) atTop (𝓝 (g z)) :=
    tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ (hit n).2.symm)
  exact tendsto_nhds_unique hlim₂ hlim₁

end DenjoyWolff

/-! ### Section 2: Boundedness of $h(\mathbb{D})$ when $h' = F^2$ for $F \in H^2(\mathbb{D})$ -/

section DerivativeSquareBound

private lemma sum_inv_sqrt_le_two_mul_sqrt (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (1 : ℝ) / Real.sqrt (m + 1 : ℝ) ≤
      2 * Real.sqrt (n + 1 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    set s₁ : ℝ := Real.sqrt (n + 1 : ℝ)
    set s₂ : ℝ := Real.sqrt ((n + 1 : ℕ) + 1 : ℝ)
    have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr (by positivity)
    have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr (by positivity)
    have hs_le : s₁ ≤ s₂ := Real.sqrt_le_sqrt (by push_cast; linarith)
    have hdiff : (s₂ - s₁) * (s₂ + s₁) = 1 := by
      calc (s₂ - s₁) * (s₂ + s₁) = s₂ ^ 2 - s₁ ^ 2 := by ring
        _ = ((n + 1 : ℕ) + 1 : ℝ) - (n + 1 : ℝ) := by
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        _ = 1 := by push_cast; ring
    have hstep : (1 / s₂) * (s₂ + s₁) ≤ 2 * (s₂ - s₁) * (s₂ + s₁) := by
      rw [mul_assoc, hdiff, mul_one, one_div_mul_eq_div, div_le_iff₀ hs₂_pos]
      linarith
    have hstep' : 1 / s₂ ≤ 2 * (s₂ - s₁) :=
      le_of_mul_le_mul_right hstep (add_pos hs₂_pos hs₁_pos)
    linarith

private lemma inv_mul_sqrt_le_two_mul_sub {x : ℝ} (hx : 1 ≤ x) :
    1 / ((x + 1) * Real.sqrt (x + 1)) ≤
      2 * (1 / Real.sqrt x - 1 / Real.sqrt (x + 1)) := by
  set s₀ : ℝ := Real.sqrt x
  set s₁ : ℝ := Real.sqrt (x + 1)
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (by linarith)
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr (by linarith)
  have hs_le : s₀ ≤ s₁ := Real.sqrt_le_sqrt (by linarith)
  have hdiff : (s₁ - s₀) * (s₁ + s₀) = 1 := by
    calc (s₁ - s₀) * (s₁ + s₀) = s₁ ^ 2 - s₀ ^ 2 := by ring
      _ = (x + 1) - x := by rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      _ = 1 := by ring
  have hsub_eq : 1 / s₀ - 1 / s₁ = 1 / (s₀ * s₁ * (s₁ + s₀)) := by
    have h1 : 1 / s₀ - 1 / s₁ = (s₁ - s₀) / (s₀ * s₁) := by
      field_simp [hs₀_pos.ne', hs₁_pos.ne']
    rw [h1, eq_div_iff (by positivity)]
    calc (s₁ - s₀) / (s₀ * s₁) * (s₀ * s₁ * (s₁ + s₀))
        = (s₁ - s₀) * (s₁ + s₀) * ((s₀ * s₁) / (s₀ * s₁)) := by ring
      _ = 1 := by rw [hdiff, div_self (mul_pos hs₀_pos hs₁_pos).ne', one_mul]
  have hden_le : s₀ * s₁ * (s₁ + s₀) ≤ 2 * ((x + 1) * s₁) := by
    have hprod : s₀ * s₁ ≤ x + 1 := by
      calc s₀ * s₁ ≤ s₁ * s₁ := mul_le_mul_of_nonneg_right hs_le hs₁_pos.le
        _ = s₁ ^ 2 := (sq s₁).symm
        _ = x + 1 := Real.sq_sqrt (by linarith)
    have hsum : s₁ + s₀ ≤ 2 * s₁ := by linarith
    calc s₀ * s₁ * (s₁ + s₀) ≤ (x + 1) * (2 * s₁) :=
          mul_le_mul hprod hsum (by positivity) (by linarith)
      _ = 2 * ((x + 1) * s₁) := by ring
  have hdiv := one_div_le_one_div_of_le (by positivity : 0 < s₀ * s₁ * (s₁ + s₀)) hden_le
  rw [← hsub_eq] at hdiv
  have htwo : 2 * (1 / (2 * ((x + 1) * s₁))) = 1 / ((x + 1) * s₁) := by
    field_simp [hs₁_pos.ne', (by linarith : x + 1 ≠ 0)]
  linarith

private lemma hilbert_inner_sum_le_four (n N : ℕ) :
    ∑ m ∈ Finset.range N,
      Real.sqrt (n + 1 : ℝ) / ((n + m + 1 : ℝ) * Real.sqrt (m + 1 : ℝ)) ≤ 4 := by
  set sn : ℝ := Real.sqrt (n + 1 : ℝ)
  have hsn_pos : 0 < sn := Real.sqrt_pos.mpr (by positivity)
  set K : ℕ := max N (n + 1) - (n + 1)
  have hN_le : N ≤ (n + 1) + K := by omega
  have hmono : ∑ m ∈ Finset.range N, sn / ((n + m + 1 : ℝ) * Real.sqrt (m + 1 : ℝ)) ≤
      ∑ m ∈ Finset.range ((n + 1) + K),
        sn / ((n + m + 1 : ℝ) * Real.sqrt (m + 1 : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_le) fun _ _ _ ↦ by positivity
  rw [Finset.sum_range_add] at hmono
  have hpart₁ :
      ∑ m ∈ Finset.range (n + 1), sn / ((n + m + 1 : ℝ) * Real.sqrt (m + 1 : ℝ)) ≤ 2 := by
    calc ∑ m ∈ Finset.range (n + 1), sn / ((n + m + 1 : ℝ) * Real.sqrt (m + 1 : ℝ))
        ≤ ∑ m ∈ Finset.range (n + 1),
            (sn / (n + 1 : ℝ)) * (1 / Real.sqrt (m + 1 : ℝ)) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [div_mul_div_comm, mul_one]
          refine div_le_div_of_nonneg_left hsn_pos.le (by positivity) ?_
          exact mul_le_mul_of_nonneg_right (by linarith : (n + 1 : ℝ) ≤ n + m + 1) (by positivity)
      _ = (sn / (n + 1 : ℝ)) * ∑ m ∈ Finset.range (n + 1), 1 / Real.sqrt (m + 1 : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (sn / (n + 1 : ℝ)) * (2 * sn) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_le_two_mul_sqrt n) (by positivity)
      _ = 2 := by
          have hsq : sn * sn = (n + 1 : ℝ) := Real.mul_self_sqrt (by positivity)
          calc (sn / (n + 1 : ℝ)) * (2 * sn) = 2 * ((sn * sn) / (n + 1 : ℝ)) := by ring
            _ = 2 := by rw [hsq, div_self (by positivity), mul_one]
  have hpart₂ : ∑ j ∈ Finset.range K,
      sn / ((n + (n + 1 + j : ℕ) + 1 : ℝ) * Real.sqrt ((n + 1 + j : ℕ) + 1 : ℝ)) ≤ 2 := by
    calc ∑ j ∈ Finset.range K,
          sn / ((n + (n + 1 + j : ℕ) + 1 : ℝ) * Real.sqrt ((n + 1 + j : ℕ) + 1 : ℝ))
        ≤ ∑ j ∈ Finset.range K,
            (2 * sn) * (1 / Real.sqrt ((n + 1 + j : ℕ) : ℝ) -
              1 / Real.sqrt ((n + 1 + (j + 1) : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          set x : ℝ := ((n + 1 + j : ℕ) : ℝ)
          have hx1 : 1 ≤ x := by
            change (1 : ℝ) ≤ ((n + 1 + j : ℕ) : ℝ)
            exact_mod_cast (by omega : 1 ≤ n + 1 + j)
          have hle1 :
              sn / ((n + (n + 1 + j : ℕ) + 1 : ℝ) * Real.sqrt ((n + 1 + j : ℕ) + 1 : ℝ)) ≤
                sn * (1 / ((x + 1) * Real.sqrt (x + 1))) := by
            rw [mul_one_div]
            refine div_le_div_of_nonneg_left hsn_pos.le (by positivity) ?_
            have hcast : ((n + 1 + j : ℕ) + 1 : ℝ) = x + 1 := rfl
            rw [hcast]
            exact mul_le_mul_of_nonneg_right
              (by dsimp only [x]; push_cast; linarith) (by positivity)
          have hle2 := mul_le_mul_of_nonneg_left (inv_mul_sqrt_le_two_mul_sub hx1) hsn_pos.le
          have hcast2 : ((n + 1 + (j + 1) : ℕ) : ℝ) = x + 1 := by
            dsimp only [x]; push_cast; ring
          rw [hcast2]; exact hle1.trans (hle2.trans_eq (by ring))
      _ = (2 * sn) * (1 / Real.sqrt ((n + 1 + 0 : ℕ) : ℝ) -
            1 / Real.sqrt ((n + 1 + K : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum,
            Finset.sum_range_sub' (fun j : ℕ ↦ 1 / Real.sqrt ((n + 1 + j : ℕ) : ℝ)) K]
      _ ≤ (2 * sn) * (1 / sn) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h0 : Real.sqrt ((n + 1 + 0 : ℕ) : ℝ) = sn := by
            dsimp only [sn]; congr 1; push_cast; ring
          rw [h0]
          linarith [show (0 : ℝ) ≤ 1 / Real.sqrt ((n + 1 + K : ℕ) : ℝ) by positivity]
      _ = 2 := by field_simp [hsn_pos.ne']
  linarith

private lemma hilbert_finite_double_sum_le (c : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, c n * c m / (n + m + 1 : ℝ) ≤
      4 * ∑ n ∈ Finset.range N, c n ^ 2 := by
  set s : ℕ → ℝ := fun k ↦ Real.sqrt (k + 1 : ℝ)
  have hs_pos : ∀ k, 0 < s k := fun k ↦ Real.sqrt_pos.mpr (by positivity)
  have hpt : ∀ n m : ℕ, c n * c m / (n + m + 1 : ℝ) ≤
      (1 / 2) * (c n ^ 2 * (s n / ((n + m + 1 : ℝ) * s m)) +
        c m ^ 2 * (s m / ((n + m + 1 : ℝ) * s n))) := fun n m ↦ by
    have hsn := hs_pos n
    have hsm := hs_pos m
    have hden : (0 : ℝ) < n + m + 1 := by positivity
    have hamgm : 2 * (c n * c m) * (s n * s m) ≤ c n ^ 2 * s n ^ 2 + c m ^ 2 * s m ^ 2 := by
      nlinarith [sq_nonneg (c n * s n - c m * s m)]
    have hdiv : c n * c m ≤ (1 / 2) * (c n ^ 2 * (s n / s m) + c m ^ 2 * (s m / s n)) := by
      have h1 : (2 * (c n * c m) * (s n * s m)) / (2 * (s n * s m)) ≤
          (c n ^ 2 * s n ^ 2 + c m ^ 2 * s m ^ 2) / (2 * (s n * s m)) :=
        div_le_div_of_nonneg_right hamgm (by positivity)
      refine (le_of_eq_of_le ?_ h1).trans_eq ?_
      · field_simp [hsn.ne', hsm.ne']
      · field_simp [hsn.ne', hsm.ne']
    calc c n * c m / (n + m + 1 : ℝ)
        ≤ ((1 / 2) * (c n ^ 2 * (s n / s m) + c m ^ 2 * (s m / s n))) / (n + m + 1 : ℝ) :=
          div_le_div_of_nonneg_right hdiv hden.le
      _ = (1 / 2) * (c n ^ 2 * (s n / ((n + m + 1 : ℝ) * s m)) +
            c m ^ 2 * (s m / ((n + m + 1 : ℝ) * s n))) := by
          field_simp [hsn.ne', hsm.ne', hden.ne']
  calc ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, c n * c m / (n + m + 1 : ℝ)
      ≤ ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (1 / 2) * (c n ^ 2 * (s n / ((n + m + 1 : ℝ) * s m)) +
            c m ^ 2 * (s m / ((n + m + 1 : ℝ) * s n))) :=
        Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun m _ ↦ hpt n m
    _ = ∑ n ∈ Finset.range N, c n ^ 2 *
          (∑ m ∈ Finset.range N, s n / ((n + m + 1 : ℝ) * s m)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hswap : ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N,
              c y ^ 2 * (s y / ((x + y + 1 : ℝ) * s x)) =
            ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
              c n ^ 2 * (s n / ((n + m + 1 : ℝ) * s m)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          rw [add_comm (m : ℝ) (n : ℝ)]
        rw [hswap]
        simp_rw [← Finset.mul_sum]
        ring
    _ ≤ ∑ n ∈ Finset.range N, c n ^ 2 * 4 :=
        Finset.sum_le_sum fun n _ ↦
          mul_le_mul_of_nonneg_left (hilbert_inner_sum_le_four n N) (sq_nonneg (c n))
    _ = 4 * ∑ n ∈ Finset.range N, c n ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ 4

private lemma integral_zero_one_pow (k : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ k = 1 / (k + 1 : ℝ) := by
  have hk_pos : (0 : ℝ) < k + 1 := by positivity
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s ^ (k + 1) / (k + 1 : ℝ)) (t ^ k) t := fun t _ ↦ by
    refine ((hasDerivAt_pow (k + 1) t).div_const (k + 1 : ℝ)).congr_deriv ?_
    push_cast
    field_simp [hk_pos.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_pow k).intervalIntegrable 0 1), one_pow, zero_pow (Nat.succ_ne_zero k),
    zero_div, sub_zero]

/-- **Radial $H^1$-primitive bound**: if `h : ℂ → ℂ` is holomorphic on `Metric.ball (0 : ℂ) 1`
and `deriv h z = F z ^ 2` on `Metric.ball (0 : ℂ) 1` for some `F : DiskHardySpace 2`, then
`‖h z - h 0‖ ≤ 4 * ‖F‖ ^ 2` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_sub_apply_zero_le_four_mul_norm_sq {h : ℂ → ℂ} {F : DiskHardySpace 2}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hderiv : ∀ z ∈ ball (0 : ℂ) 1, deriv h z = F z ^ 2) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖h z - h 0‖ ≤ 4 * ‖F‖ ^ 2 := by
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left hr0 ht.2).trans_lt hr1
  have hftc : h z - h 0 = ∫ t in (0 : ℝ)..1, z * F ((t : ℂ) * z) ^ 2 := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ h ((s : ℂ) * z)) (z * F ((t : ℂ) * z) ^ 2) t := by
      rw [uIcc_of_le zero_le_one]; intro t ht
      have hγ : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
      have hh_at : HasDerivAt h (F ((t : ℂ) * z) ^ 2) ((t : ℂ) * z) := by
        rw [← hderiv _ (hseg t ht)]
        exact (hh.differentiableAt (isOpen_ball.mem_nhds (hseg t ht))).hasDerivAt
      exact (hh_at.scomp t hγ).congr_deriv (by simp [smul_eq_mul])
    have hc_int : IntervalIntegrable (fun t : ℝ ↦ z * F ((t : ℂ) * z) ^ 2)
        MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul
        ((F.continuousOn.comp (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
          hseg).pow 2)
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_int).symm
  have hF_cont : ContinuousOn (fun t : ℝ ↦ ‖F ((t : ℂ) * z)‖ ^ 2) (Icc (0 : ℝ) 1) :=
    ((F.continuousOn.comp (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      hseg).norm).pow 2
  have hnorm_ftc : ‖h z - h 0‖ ≤ ∫ t in (0 : ℝ)..1, ‖F ((t : ℂ) * z)‖ ^ 2 := by
    rw [hftc]; refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one ?_
      (hF_cont.intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ ?_
    · exact ((continuousOn_const.mul ((F.continuousOn.comp
        (Complex.continuous_ofReal.continuousOn.mul continuousOn_const) hseg).pow 2)).norm
        ).intervalIntegrable_of_Icc zero_le_one
    · rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hr1.le
  set a : ℕ → ℂ := fun n ↦ taylorCoeffCLM 2 n F
  set Q : ℕ → ℝ → ℂ := fun N t ↦ ∑ n ∈ Finset.range N, a n * ((t : ℂ) * z) ^ n
  have hQ_bound : ∀ N : ℕ, ∫ t in (0 : ℝ)..1, ‖Q N t‖ ^ 2 ≤ 4 * ‖F‖ ^ 2 := fun N ↦ by
    set P : ℝ → ℝ := fun t ↦ ∑ n ∈ Finset.range N, ‖a n‖ * t ^ n
    have hQ_cont : Continuous (fun t : ℝ ↦ ‖Q N t‖ ^ 2) := by dsimp only [Q]; fun_prop
    have hP_cont : Continuous (fun t : ℝ ↦ P t ^ 2) := by dsimp only [P]; fun_prop
    have hQP : ∫ t in (0 : ℝ)..1, ‖Q N t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, P t ^ 2 := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (hQ_cont.intervalIntegrable 0 1) (hP_cont.intervalIntegrable 0 1) fun t ht ↦ ?_
      have hle : ‖Q N t‖ ≤ P t := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
        rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, mul_pow]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (pow_nonneg ht.1 n) (pow_le_one₀ hr0 hr1.le)) (norm_nonneg _)
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hP_int : ∫ t in (0 : ℝ)..1, P t ^ 2 =
        ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, ‖a n‖ * ‖a m‖ / (n + m + 1 : ℝ) := by
      have hexp : (fun t : ℝ ↦ P t ^ 2) = fun t : ℝ ↦
          ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, (‖a n‖ * ‖a m‖) * t ^ (n + m) := by
        ext t; dsimp only [P]; rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        rw [pow_add]; ring
      rw [hexp, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [intervalIntegral.integral_const_mul, integral_zero_one_pow, mul_one_div]
          push_cast; rw [add_assoc]
        · exact fun m _ ↦ (continuous_const.mul (continuous_pow (n + m))).intervalIntegrable 0 1
      · exact fun n _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hparseval : ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 ≤ ‖F‖ ^ 2 := by
      have hp := parseval_diskHardySpace_two F
      exact (hp.summable.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _).trans hp.tsum_eq.le
    calc ∫ t in (0 : ℝ)..1, ‖Q N t‖ ^ 2
        ≤ ∫ t in (0 : ℝ)..1, P t ^ 2 := hQP
      _ = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, ‖a n‖ * ‖a m‖ / (n + m + 1 : ℝ) := hP_int
      _ ≤ 4 * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := hilbert_finite_double_sum_le (fun n ↦ ‖a n‖) N
      _ ≤ 4 * ‖F‖ ^ 2 := mul_le_mul_of_nonneg_left hparseval (by positivity)
  have hsum : Summable (fun n : ℕ ↦ ‖a n‖ * r ^ n) :=
    summable_norm_taylorCoeff_mul_pow F hr0 hr1
  set M : ℝ := ∑' n : ℕ, ‖a n‖ * r ^ n
  set δ : ℕ → ℝ := fun N ↦ M - ∑ n ∈ Finset.range N, ‖a n‖ * r ^ n
  have hδ_lim : Tendsto (fun N : ℕ ↦ 4 * ‖F‖ ^ 2 + (2 * M + δ N) * δ N) atTop
      (𝓝 (4 * ‖F‖ ^ 2)) := by
    have h0 : Tendsto δ atTop (𝓝 0) := by
      simpa only [δ, M, sub_self] using
        (tendsto_const_nhds (x := M)).sub hsum.tendsto_sum_tsum_nat
    simpa only [add_zero, mul_zero] using (tendsto_const_nhds (x := 4 * ‖F‖ ^ 2)).add
      (((tendsto_const_nhds (x := 2 * M)).add h0).mul h0)
  refine hnorm_ftc.trans (ge_of_tendsto hδ_lim (Filter.Eventually.of_forall fun N ↦ ?_))
  have hδ_nn : 0 ≤ δ N := sub_nonneg.mpr
    (hsum.sum_le_tsum (Finset.range N) fun _ _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _))
  have hQ_cont : Continuous (fun t : ℝ ↦ ‖Q N t‖ ^ 2) := by dsimp only [Q]; fun_prop
  have hpt_err : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖F ((t : ℂ) * z)‖ ^ 2 ≤ ‖Q N t‖ ^ 2 + (2 * M + δ N) * δ N := fun t ht ↦ by
    have hQN_le : ‖Q N t‖ ≤ M := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)).trans
        (hsum.sum_le_tsum (Finset.range N) fun _ _ ↦
          mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _))
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (pow_nonneg hr0 n) (pow_le_one₀ ht.1 ht.2)) (norm_nonneg _)
    have htail_abs : Summable (fun k : ℕ ↦ ‖a (k + N)‖ * r ^ (k + N)) :=
      (summable_nat_add_iff N).mpr hsum
    have hterm_le : ∀ k : ℕ, ‖a (k + N) * ((t : ℂ) * z) ^ (k + N)‖ ≤
        ‖a (k + N)‖ * r ^ (k + N) := fun k ↦ by
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (pow_nonneg hr0 _) (pow_le_one₀ ht.1 ht.2)) (norm_nonneg _)
    have htail_norm := htail_abs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    have hdiff_eq : F ((t : ℂ) * z) - Q N t =
        ∑' k : ℕ, a (k + N) * ((t : ℂ) * z) ^ (k + N) := by
      have hser := hasSum_taylorCoeffCLM_mul_pow F (hseg t ht)
      rw [← hser.tsum_eq, sub_eq_iff_eq_add, add_comm]
      exact (hser.summable.sum_add_tsum_nat_add N).symm
    have htail_eq : ∑' k : ℕ, ‖a (k + N)‖ * r ^ (k + N) = δ N := by
      dsimp only [δ, M]; rw [eq_sub_iff_add_eq, add_comm]; exact hsum.sum_add_tsum_nat_add N
    have herr : ‖F ((t : ℂ) * z) - Q N t‖ ≤ δ N := by
      rw [hdiff_eq, ← htail_eq]
      exact (norm_tsum_le_tsum_norm htail_norm).trans (htail_norm.tsum_le_tsum hterm_le htail_abs)
    have htri : ‖F ((t : ℂ) * z)‖ ≤ ‖Q N t‖ + δ N :=
      (norm_le_insert' _ _).trans (add_le_add_right herr _)
    calc ‖F ((t : ℂ) * z)‖ ^ 2
        ≤ (‖Q N t‖ + δ N) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = ‖Q N t‖ ^ 2 + (2 * ‖Q N t‖ + δ N) * δ N := by ring
      _ ≤ ‖Q N t‖ ^ 2 + (2 * M + δ N) * δ N := by nlinarith
  have hint_mono := intervalIntegral.integral_mono_on zero_le_one
    (hF_cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one)
    ((hQ_cont.add continuous_const).intervalIntegrable 0 1) hpt_err
  dsimp only [Pi.add_apply] at hint_mono
  rw [intervalIntegral.integral_add (hQ_cont.intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1), intervalIntegral.integral_const] at hint_mono
  simp only [sub_zero, one_smul] at hint_mono; linarith [hQ_bound N]

/-- If `h : ℂ → ℂ` is holomorphic on `Metric.ball (0 : ℂ) 1` and `deriv h z = F z ^ 2` on
`Metric.ball (0 : ℂ) 1` for some `F : DiskHardySpace 2`, then the image
`h '' Metric.ball (0 : ℂ) 1` is metrically bounded in `ℂ`. -/
theorem isBounded_image_of_deriv_eq_sq_diskHardySpace {h : ℂ → ℂ} {F : DiskHardySpace 2}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hderiv : ∀ z ∈ ball (0 : ℂ) 1, deriv h z = F z ^ 2) :
    Bornology.IsBounded (h '' ball (0 : ℂ) 1) := by
  refine (isBounded_closedBall (x := h 0) (r := 4 * ‖F‖ ^ 2)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_closedBall, dist_eq_norm]
  exact norm_sub_apply_zero_le_four_mul_norm_sq hh hderiv hz

end DerivativeSquareBound

end Complex.DiskHardySpace
