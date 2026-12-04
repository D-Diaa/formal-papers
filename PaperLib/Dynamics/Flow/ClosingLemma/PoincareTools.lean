/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.ClosingLemma.FlowboxArc
public import PaperLib.Dynamics.Flow.ClosingLemma.OrbitBoxes
public import PaperLib.Dynamics.Flow.ClosingLemma.RadialConjugacy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Poincaré Section, Truncated Conjugacy, and Weighted Selection Tools

This module supplies the section-level analytical and combinatorial tools needed to lift Pugh's
linear perturbation onto a Poincaré return along a nonperiodic nonwandering orbit:

1. **Shifted flowbox segment evaluation & disjoint-arc invariance**:
   `Dynamics.ClosingLemma.globalFlow_multiTransferFlowboxPerturbation_segment_eq` evaluates the
   perturbed flow starting at a slight time offset `t₁ ∈ (-δ_t, τ/4]` inside box `k₀`, and
   `Dynamics.ClosingLemma.globalFlow_multiTransferFlowboxPerturbation_eq_globalFlow_of_disjoint`
   proves that orbit arcs avoiding all perturbation supports follow the unperturbed flow.
2. **Global bump truncation of smooth local conjugacies**:
   `Dynamics.ClosingLemma.exists_bumpTruncated_conj_of_fderiv_eq_id` truncates a smooth local
   diffeomorphism `F` with `F 0 = 0` and `DF(0) = id` into a global `C^∞` diffeomorphism `Ψ`
   with arbitrarily small `‖DΨ - id‖` that agrees with `F` near `0`.
3. **Weighted closest-pair selection**:
   `Dynamics.ClosingLemma.exists_weighted_clean_closest_pair` adapts the parallelogram
   selection lemma by minimizing
   `‖T.symm (a_j - a_i)‖ / (R - max ‖T.symm a_i‖ ‖T.symm a_j‖)` so that
   the `(4/5) r` ellipsoid around the midpoint never escapes `ball_T(0, R)`.
4. **Nonlinear Pugh closing maps**:
   `Dynamics.ClosingLemma.exists_nonlinear_pugh_closing_maps` combines the linear lift, the
   truncated conjugacies `Ψ_k`, and an affine `(19/20)` containment bound to produce `h_k`
   whose supports pull back strictly inside `ball_T(c, (4/5) r)`.

## Main declarations

* `Dynamics.ClosingLemma.globalFlow_multiTransferFlowboxPerturbation_segment_eq`
* `Dynamics.ClosingLemma.globalFlow_multiTransferFlowboxPerturbation_eq_globalFlow_of_disjoint`
* `Dynamics.ClosingLemma.exists_bumpTruncated_conj_of_fderiv_eq_id`
* `Dynamics.ClosingLemma.exists_weighted_clean_closest_pair`
* `Dynamics.ClosingLemma.exists_nonlinear_pugh_closing_maps`
-/

@[expose] public section

noncomputable section

open Metric Set Function Filter ContinuousLinearMap
open scoped Manifold Topology ContDiff

namespace Dynamics.ClosingLemma

/-! ### 1. Shifted flowbox segment evaluation & disjoint-arc invariance -/

section SegmentEval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Shifted-entry `globalFlow` evaluation across box `k₀` for `multiTransferFlowboxPerturbation`:
if `t₁ ∈ Ioo (-δ_t) (τ k₀ / 4)` and `y ∈ K k₀`, the perturbed flow starting at
`Φ k₀ (t₁, y)` reaches `Φ k₀ (τ k₀, h k₀ y)` after time `τ k₀ - t₁`. -/
theorem globalFlow_multiTransferFlowboxPerturbation_segment_eq
    [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    {ι : Type*} [Fintype ι] {τ : ι → ℝ} (hτ : ∀ k, 0 < τ k)
    {Φ : ι → OpenPartialHomeomorph (ℝ × E) M}
    (hΦ : ∀ k, (Φ k).MDifferentiable 𝓘(ℝ, ℝ × E) I)
    {h : ι → (E → E)} {η : ι → ℝ} (hd : ∀ k, Differentiable ℝ (h k))
    (hη : ∀ k y, ‖fderiv ℝ (h k) y - ContinuousLinearMap.id ℝ E‖ ≤ η k)
    (hη1 : ∀ k, η k < 1)
    {K : ι → Set E} (hK_supp : ∀ k, ∀ y ∉ K k, h k y = y)
    {X : (x : M) → TangentSpace I x}
    (hX : ∀ k, ∀ p ∈ (Φ k).source,
      mfderiv 𝓘(ℝ, ℝ × E) I (Φ k) p ((1 : ℝ), (0 : E)) = X (Φ k p))
    {g_cd : ContMDiff I I.tangent 1
      (fun x : M ↦ (⟨x, multiTransferFlowboxPerturbation τ Φ h X x⟩ : TangentBundle I M))}
    (hgc : TauCeti.IsCompleteVectorField (multiTransferFlowboxPerturbation τ Φ h X))
    (k₀ : ι) {y : E} (hy : y ∈ K k₀) (hK₀_conv : Convex ℝ (K k₀))
    {δ_t : ℝ} (hδ_t : 0 < δ_t)
    (hsub_open : Ioo (-δ_t) (τ k₀ + δ_t) ×ˢ K k₀ ⊆ (Φ k₀).source)
    (hdisj_ext : ∀ j ≠ k₀, Disjoint (Φ k₀ '' (Ioo (-δ_t) (τ k₀ + δ_t) ×ˢ K k₀))
      (Φ j '' (Icc (τ j / 4) (3 * τ j / 4) ×ˢ K j)))
    {t₁ : ℝ} (ht₁_low : -δ_t < t₁) (ht₁_hi : t₁ ≤ τ k₀ / 4) :
    TauCeti.globalFlow (multiTransferFlowboxPerturbation τ Φ h X) g_cd hgc
      (τ k₀ - t₁) (Φ k₀ (t₁, y)) =
      Φ k₀ (τ k₀, h k₀ y) := by
  have h1inf : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  have : IsManifold I 1 M := IsManifold.of_le h1inf
  let g := multiTransferFlowboxPerturbation τ Φ h X
  let γ : ℝ → M := fun s ↦ Φ k₀ (s, flowboxHomotopy (τ k₀) (h k₀) s y)
  have hhy : h k₀ y ∈ K k₀ := by
    have hh_inj : Function.Injective (h k₀) := by
      simpa only [show flowboxHomotopy (τ k₀) (h k₀) (τ k₀) = h k₀ from
        funext (flowboxHomotopy_self (hτ k₀) (h k₀))] using
        (flowboxHomotopy_bijective (τ k₀) (hd k₀) (hη k₀) (hη1 k₀) (τ k₀)).injective
    by_contra hnot
    have heq : h k₀ y = y := hh_inj (hK_supp k₀ (h k₀ y) hnot)
    rw [heq] at hnot
    exact hnot hy
  have hγ_mem : ∀ s, flowboxHomotopy (τ k₀) (h k₀) s y ∈ K k₀ := fun s ↦ by
    rw [flowboxHomotopy_def]
    exact hK₀_conv hy hhy (sub_nonneg.2 (rescaledTransitionBump_le_one (τ k₀) s))
      (rescaledTransitionBump_nonneg (τ k₀) s) (sub_add_cancel _ _)
  have hγ_int : IsMIntegralCurveOn γ g (Ioo (-δ_t) (τ k₀ + δ_t)) := by
    have hsingle := isMIntegralCurveOn_transferFlowboxPerturbation (τ k₀) (hΦ k₀) (hd k₀)
      (hη k₀) (hη1 k₀) X (y := y) (s := Ioo (-δ_t) (τ k₀ + δ_t))
      (fun s hs ↦ hsub_open ⟨hs, hγ_mem s⟩)
    intro s hs
    have heq : g (γ s) = transferFlowboxPerturbation (τ k₀) (Φ k₀) (h k₀) X (γ s) := by
      dsimp only [g, γ]
      rw [multiTransferFlowboxPerturbation_def, Finset.sum_eq_single k₀ (fun j _ hjk ↦ ?_)
        (fun hk ↦ absurd (Finset.mem_univ k₀) hk)]
      · abel
      · have hnot : Φ k₀ (s, flowboxHomotopy (τ k₀) (h k₀) s y) ∉
            Φ j '' (Icc (τ j / 4) (3 * τ j / 4) ×ˢ K j) :=
          (hdisj_ext j hjk).notMem_of_mem_left ⟨_, ⟨hs, hγ_mem s⟩, rfl⟩
        rw [transferFlowboxPerturbation_eq_of_notMem_support (hτ j) (hΦ j) (hd j) (hη j) (hη1 j)
          (hK_supp j) (hX j) hnot, sub_self]
    have hs' := hsingle s hs
    rwa [← heq] at hs'
  let γ_shift : ℝ → M := fun s ↦ γ (s + t₁)
  have hγ_shift_int :
      IsMIntegralCurveOn γ_shift g (Ioo (-δ_t - t₁) (τ k₀ + δ_t - t₁)) := by
    intro s hs
    have hs_in : s + t₁ ∈ Ioo (-δ_t) (τ k₀ + δ_t) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h_at := (hγ_int (s + t₁) hs_in).hasMFDerivAt (isOpen_Ioo.mem_nhds hs_in)
    have h_trans : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ ↦ u + t₁) s
        (ContinuousLinearMap.id ℝ ℝ) := ((hasFDerivAt_id s).add_const t₁).hasMFDerivAt
    have h_comp := h_at.comp s h_trans
    have h_comp' : HasMFDerivAt 𝓘(ℝ) I (fun u : ℝ ↦ γ (u + t₁)) s
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g (γ (s + t₁)))) :=
      h_comp.congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact h_comp'.hasMFDerivWithinAt
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ_t - t₁) (τ k₀ + δ_t - t₁) :=
    ⟨by linarith, by linarith [hτ k₀]⟩
  have ht_mem : τ k₀ - t₁ ∈ Ioo (-δ_t - t₁) (τ k₀ + δ_t - t₁) :=
    ⟨by linarith [hτ k₀], by linarith⟩
  have hγ0 : γ_shift 0 = Φ k₀ (t₁, y) := by
    simp [γ_shift, γ, flowboxHomotopy_eq_self_of_le (hτ k₀) (h k₀) ht₁_hi]
  have hmax := hγ_shift_int.eqOn_maximalIntegralCurve g_cd h0_mem hγ0 ht_mem
  rw [TauCeti.globalFlow_apply, hmax]
  simp [γ_shift, γ, flowboxHomotopy_self (hτ k₀) (h k₀)]

/-- An orbit arc of `X` on `[0, T]` avoiding every compact flowbox perturbation support coincides
with the perturbed `globalFlow` on `[0, T]`. -/
theorem globalFlow_multiTransferFlowboxPerturbation_eq_globalFlow_of_disjoint
    [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    {ι : Type*} [Fintype ι] {τ : ι → ℝ} (hτ : ∀ k, 0 < τ k)
    {Φ : ι → OpenPartialHomeomorph (ℝ × E) M}
    (hΦ : ∀ k, (Φ k).MDifferentiable 𝓘(ℝ, ℝ × E) I)
    {h : ι → (E → E)} {η : ι → ℝ} (hd : ∀ k, Differentiable ℝ (h k))
    (hη : ∀ k y, ‖fderiv ℝ (h k) y - ContinuousLinearMap.id ℝ E‖ ≤ η k)
    (hη1 : ∀ k, η k < 1)
    {K : ι → Set E} (hK_comp : ∀ k, IsCompact (K k))
    (hK_supp : ∀ k, ∀ y ∉ K k, h k y = y)
    (hsub : ∀ k, Icc (τ k / 4) (3 * τ k / 4) ×ˢ K k ⊆ (Φ k).source)
    {X : (x : M) → TangentSpace I x}
    (hX_cd : ContMDiff I I.tangent 1 (fun x : M ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXc : TauCeti.IsCompleteVectorField X)
    (hX : ∀ k, ∀ p ∈ (Φ k).source,
      mfderiv 𝓘(ℝ, ℝ × E) I (Φ k) p ((1 : ℝ), (0 : E)) = X (Φ k p))
    {g_cd : ContMDiff I I.tangent 1
      (fun x : M ↦ (⟨x, multiTransferFlowboxPerturbation τ Φ h X x⟩ : TangentBundle I M))}
    (hgc : TauCeti.IsCompleteVectorField (multiTransferFlowboxPerturbation τ Φ h X))
    {z : M} {T : ℝ} (hT : 0 ≤ T)
    (havoid : ∀ s ∈ Icc 0 T, ∀ k,
      TauCeti.globalFlow X hX_cd hXc s z ∉ Φ k '' (Icc (τ k / 4) (3 * τ k / 4) ×ˢ K k)) :
    TauCeti.globalFlow (multiTransferFlowboxPerturbation τ Φ h X) g_cd hgc T z =
      TauCeti.globalFlow X hX_cd hXc T z := by
  have h1inf : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  have : IsManifold I 1 M := IsManifold.of_le h1inf
  let g := multiTransferFlowboxPerturbation τ Φ h X
  let φ := TauCeti.globalFlow X hX_cd hXc
  let S_tot : Set M := ⋃ k : ι, Φ k '' (Icc (τ k / 4) (3 * τ k / 4) ×ˢ K k)
  have hS_closed : IsClosed S_tot :=
    (isCompact_iUnion fun k ↦
      isCompact_transferFlowboxSupport (τ k) (hK_comp k) (hsub k)).isClosed
  let V : Set ℝ := (fun s : ℝ ↦ φ s z) ⁻¹' S_totᶜ
  have hV_open : IsOpen V :=
    hS_closed.isOpen_compl.preimage (φ.continuous continuous_id continuous_const)
  have hV_sub : Icc 0 T ⊆ V := fun s hs hmem ↦ by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
    exact havoid s hs k hk
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.1 hV_open 0 (hV_sub ⟨le_rfl, hT⟩)
  obtain ⟨rT, hrT, hrT_sub⟩ := Metric.isOpen_iff.1 hV_open T (hV_sub ⟨hT, le_rfl⟩)
  let δ_v : ℝ := min r₀ rT
  have hδ_v : 0 < δ_v := lt_min hr₀ hrT
  have hIoo_sub : Ioo (-δ_v) (T + δ_v) ⊆ V := fun s hs ↦ by
    by_cases hs0 : s < 0
    · exact hr₀_sub (by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_neg hs0]
        linarith [hs.1, min_le_left r₀ rT])
    · by_cases hsT : T < s
      · exact hrT_sub (by
          rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hsT)]
          linarith [hs.2, min_le_right r₀ rT])
      · exact hV_sub ⟨not_lt.1 hs0, not_lt.1 hsT⟩
  have hγ_int : IsMIntegralCurveOn (fun s ↦ φ s z) g (Ioo (-δ_v) (T + δ_v)) := by
    have h_f_int := (TauCeti.isMIntegralCurve_globalFlow hX_cd hXc z).isMIntegralCurveOn
      (Ioo (-δ_v) (T + δ_v))
    intro s hs
    have h_notin : φ s z ∉ S_tot := hIoo_sub hs
    have h_eq : g (φ s z) = X (φ s z) := by
      dsimp only [g]
      rw [multiTransferFlowboxPerturbation_def, Finset.sum_eq_zero (fun k _ ↦ ?_), add_zero]
      have hk : φ s z ∉ Φ k '' (Icc (τ k / 4) (3 * τ k / 4) ×ˢ K k) :=
        fun hmem ↦ h_notin (mem_iUnion.2 ⟨k, hmem⟩)
      rw [transferFlowboxPerturbation_eq_of_notMem_support (hτ k) (hΦ k) (hd k) (hη k) (hη1 k)
        (hK_supp k) (hX k) hk, sub_self]
    have hs' : HasMFDerivWithinAt 𝓘(ℝ) I (fun s ↦ φ s z) (Ioo (-δ_v) (T + δ_v)) s
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X (φ s z))) := h_f_int s hs
    rwa [← h_eq] at hs'
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ_v) (T + δ_v) := ⟨neg_lt_zero.2 hδ_v, by linarith⟩
  have hT_mem : T ∈ Ioo (-δ_v) (T + δ_v) := ⟨by linarith, by linarith⟩
  have h0_eq : φ 0 z = z := Flow.map_zero_apply φ z
  rw [TauCeti.globalFlow_apply]
  exact hγ_int.eqOn_maximalIntegralCurve g_cd h0_mem h0_eq hT_mem

end SegmentEval

/-! ### 2. Global bump truncation of smooth local conjugacies -/

section BumpTruncation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Smooth global bump truncation of a local diffeomorphism**: given `F : E → E` that is
`C^∞` on `ball 0 R_F` (`0 < R_F`) with `F 0 = 0` and `fderiv ℝ F 0 = id`, and any
`ε ∈ (0, 1/4]`, there exist `r_cut ∈ (0, R_F / 2]` and a global `C^∞` diffeomorphism
`Ψ : E ≃ E` such that:
1. `Ψ 0 = 0` and `Ψ = F` on `closedBall 0 (r_cut / 2)`;
2. `Ψ x = x` for all `‖x‖ ≥ r_cut`;
3. `‖fderiv ℝ Ψ x - id‖ ≤ ε` everywhere on `E`, and
   `‖fderiv ℝ Ψ.symm y - id‖ ≤ 2 * ε`
   (whence `‖Ψ.symm x - Ψ.symm y‖ ≤ (1 + 2 * ε) * ‖x - y‖` for all `x, y ∈ E`). -/
theorem exists_bumpTruncated_conj_of_fderiv_eq_id
    {F : E → E} {R_F : ℝ} (hR_F : 0 < R_F) (hF_cd : ContDiffOn ℝ ∞ F (ball (0 : E) R_F))
    (hF_zero : F 0 = 0) (hF_deriv : HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    ∃ (r_cut : ℝ) (Ψ : E ≃ E),
      0 < r_cut ∧ r_cut ≤ R_F / 2 ∧
      ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψ.symm ∧
      Ψ 0 = 0 ∧
      (∀ x ∈ closedBall (0 : E) (r_cut / 2), Ψ x = F x) ∧
      (∀ x : E, r_cut ≤ ‖x‖ → Ψ x = x) ∧
      (∀ x : E, ‖fderiv ℝ Ψ x - ContinuousLinearMap.id ℝ E‖ ≤ ε) ∧
      (∀ y : E, ‖fderiv ℝ Ψ.symm y - ContinuousLinearMap.id ℝ E‖ ≤ 2 * ε) ∧
      (∀ x y : E, ‖Ψ.symm x - Ψ.symm y‖ ≤ (1 + 2 * ε) * ‖x - y‖) := by
  let δ_F : ℝ := ε / (2 * pushConst + 4)
  have hδ_F_pos : 0 < δ_F := div_pos hε_pos (by linarith [pushConst_pos])
  have hDF_cont : ContinuousAt (fderiv ℝ F) 0 := by
    have h1 := (hF_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuousOn_fderiv_of_isOpen
      isOpen_ball le_rfl
    exact h1.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR_F))
  rw [Metric.continuousAt_iff] at hDF_cont
  obtain ⟨r₁, hr₁_pos, hr₁_bd⟩ := hDF_cont δ_F hδ_F_pos
  let r_cut : ℝ := min (R_F / 2) (r₁ / 2)
  have hr_cut_pos : 0 < r_cut := lt_min (half_pos hR_F) (half_pos hr₁_pos)
  have hr_cut_RF : r_cut ≤ R_F / 2 := min_le_left _ _
  have hr_cut_r₁ : r_cut < r₁ := (min_le_right _ _).trans_lt (half_lt_self hr₁_pos)
  have hF_diff_ball : ∀ x ∈ ball (0 : E) r_cut, DifferentiableAt ℝ F x := fun x hx ↦ by
    have hx_RF : x ∈ ball (0 : E) R_F :=
      ball_subset_ball (hr_cut_RF.trans (half_le_self hR_F.le)) hx
    exact ((hF_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiableOn one_ne_zero x
      hx_RF).differentiableAt (isOpen_ball.mem_nhds hx_RF)
  have hDF_bd : ∀ x ∈ ball (0 : E) r_cut,
      ‖fderiv ℝ F x - ContinuousLinearMap.id ℝ E‖ ≤ δ_F := fun x hx ↦ by
    rw [mem_ball, dist_zero_right] at hx
    have hx_r₁ : dist x 0 < r₁ := by simpa [dist_zero_right] using hx.trans hr_cut_r₁
    have hlt := hr₁_bd hx_r₁
    rw [dist_eq_norm, hF_deriv.fderiv] at hlt
    exact hlt.le
  have hF_disp : ∀ x ∈ ball (0 : E) r_cut, ‖F x - x‖ ≤ δ_F * r_cut := fun x hx ↦ by
    have hx_mem : x ∈ ball (0 : E) r_cut := hx
    rw [mem_ball, dist_zero_right] at hx
    have hmv := (convex_ball (0 : E) r_cut).norm_image_sub_le_of_norm_fderiv_le
      (f := fun z : E ↦ F z - z)
      (fun y hy ↦ (hF_diff_ball y hy).sub differentiableAt_id)
      (fun y hy ↦ by
        have h1 : fderiv ℝ (fun z : E ↦ F z - z) y =
            fderiv ℝ F y - ContinuousLinearMap.id ℝ E :=
          ((hF_diff_ball y hy).hasFDerivAt.sub (hasFDerivAt_id y)).fderiv
        rw [h1]
        exact hDF_bd y hy)
      (mem_ball_self hr_cut_pos) hx_mem
    simp only [hF_zero, sub_zero] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left hx.le hδ_F_pos.le)
  let ψ : E → E := fun x ↦ x + radialBump (‖x‖ ^ 2 / r_cut ^ 2) • (F x - x)
  have hψ_out : ∀ x : E, r_cut ≤ ‖x‖ → ψ x = x := fun x hx ↦ by
    have h1 : 1 ≤ ‖x‖ ^ 2 / r_cut ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hr_cut_pos)]
      exact sq_le_sq' (by linarith [norm_nonneg x]) hx
    simp [ψ, radialBump_eq_zero_of_one_le h1]
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ ≤ r_cut
    · have hx_RF : x ∈ ball (0 : E) R_F := by
        rw [mem_ball, dist_zero_right]; linarith
      have hF_at : ContDiffAt ℝ ∞ F x := hF_cd.contDiffAt (isOpen_ball.mem_nhds hx_RF)
      have h_b : ContDiffAt ℝ ∞ (fun y : E ↦ radialBump (‖y‖ ^ 2 / r_cut ^ 2)) x :=
        ((radialBump.contDiff (n := (⊤ : ℕ∞))).of_le (mod_cast le_top)).contDiffAt.comp x
          (((contDiff_id.norm_sq ℝ).div_const (r_cut ^ 2)).contDiffAt)
      exact contDiffAt_id.add (h_b.smul (hF_at.sub contDiffAt_id))
    · have hx_gt : r_cut < ‖x‖ := not_le.1 hx
      have hev : ψ =ᶠ[𝓝 x] id := by
        have hopen : IsOpen {y : E | r_cut < ‖y‖} := isOpen_Ioi.preimage continuous_norm
        filter_upwards [hopen.mem_nhds hx_gt] with y hy
        exact hψ_out y hy.le
      exact contDiffAt_id.congr_of_eventuallyEq hev
  have hψ_inner_bd : ∀ x : E, ‖x‖ < r_cut →
      ‖fderiv ℝ ψ x - ContinuousLinearMap.id ℝ E‖ ≤ ε := fun x hx ↦ by
    have hF_diff := hF_diff_ball x (mem_ball_zero_iff.2 hx)
    have h_b_diff : HasFDerivAt (fun y : E ↦ radialBump (‖y‖ ^ 2 / r_cut ^ 2))
        (deriv (fun s : ℝ ↦ radialBump s) (‖x‖ ^ 2 / r_cut ^ 2) •
          ((2 / r_cut ^ 2 : ℝ) • innerSL ℝ x)) x := by
      have h_norm : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
        simpa using (hasFDerivAt_id x).norm_sq
      have h_g : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2 / r_cut ^ 2)
          ((2 / r_cut ^ 2 : ℝ) • innerSL ℝ x) x := by
        have h1 : (r_cut ^ 2)⁻¹ • (2 • innerSL ℝ x) =
            (2 / r_cut ^ 2 : ℝ) • innerSL ℝ x :=
          ContinuousLinearMap.ext fun z ↦ by simp [div_eq_inv_mul]; ring
        rw [← h1]
        simpa only [div_eq_inv_mul, smul_eq_mul] using h_norm.const_mul (r_cut ^ 2)⁻¹
      have hb_d : HasDerivAt (fun s : ℝ ↦ radialBump s)
          (deriv (fun s : ℝ ↦ radialBump s) (‖x‖ ^ 2 / r_cut ^ 2))
          (‖x‖ ^ 2 / r_cut ^ 2) :=
        ((radialBump.contDiff (n := (1 : ℕ∞))).differentiable
          (by simp)).differentiableAt.hasDerivAt
      have hcomp := hb_d.hasFDerivAt.comp x h_g
      refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
      simp [smul_eq_mul]; ring
    have hsub_diff : HasFDerivAt (fun y : E ↦ F y - y)
        (fderiv ℝ F x - ContinuousLinearMap.id ℝ E) x :=
      hF_diff.hasFDerivAt.sub (hasFDerivAt_id x)
    have hprod := (hasFDerivAt_id x).add (h_b_diff.smul hsub_diff)
    change HasFDerivAt ψ _ x at hprod
    rw [hprod.fderiv, add_sub_cancel_left]
    have hb_norm : ‖deriv (fun s : ℝ ↦ radialBump s) (‖x‖ ^ 2 / r_cut ^ 2) •
        ((2 / r_cut ^ 2 : ℝ) • innerSL ℝ x)‖ ≤ pushConst / r_cut := by
      have h1 : |deriv (fun s : ℝ ↦ radialBump s) (‖x‖ ^ 2 / r_cut ^ 2)| ≤
          pushConst / 2 := by
        have h_bd := norm_deriv_radialBump_le (‖x‖ ^ 2 / r_cut ^ 2)
        rwa [Real.norm_eq_abs] at h_bd
      have h2 : ‖(2 / r_cut ^ 2 : ℝ) • innerSL ℝ x‖ ≤ 2 / r_cut := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        calc (2 / r_cut ^ 2) * ‖innerSL ℝ x‖
            = (2 / r_cut ^ 2) * ‖x‖ := by rw [innerSL_apply_norm]
          _ ≤ (2 / r_cut ^ 2) * r_cut := by gcongr
          _ = 2 / r_cut := by field_simp [hr_cut_pos.ne']
      calc ‖deriv (fun s : ℝ ↦ radialBump s) (‖x‖ ^ 2 / r_cut ^ 2) •
              ((2 / r_cut ^ 2 : ℝ) • innerSL ℝ x)‖
          = |deriv (fun s : ℝ ↦ radialBump s) (‖x‖ ^ 2 / r_cut ^ 2)| *
              ‖(2 / r_cut ^ 2 : ℝ) • innerSL ℝ x‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ (pushConst / 2) * (2 / r_cut) := mul_le_mul h1 h2 (norm_nonneg _)
            (by linarith [pushConst_pos])
        _ = pushConst / r_cut := by ring
    have h_t1 : ‖(deriv (fun s : ℝ ↦ radialBump s) (‖x‖ ^ 2 / r_cut ^ 2) •
          ((2 / r_cut ^ 2 : ℝ) • innerSL ℝ x)).smulRight (F x - x)‖ ≤
        (pushConst / r_cut) * (δ_F * r_cut) :=
      (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans
        (mul_le_mul hb_norm (hF_disp x (mem_ball_zero_iff.2 hx)) (norm_nonneg _)
          (div_nonneg pushConst_pos.le hr_cut_pos.le))
    have h_t2 : ‖radialBump (‖x‖ ^ 2 / r_cut ^ 2) •
          (fderiv ℝ F x - ContinuousLinearMap.id ℝ E)‖ ≤ δ_F := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg radialBump.nonneg]
      calc radialBump (‖x‖ ^ 2 / r_cut ^ 2) *
              ‖fderiv ℝ F x - ContinuousLinearMap.id ℝ E‖
          ≤ 1 * δ_F := mul_le_mul radialBump.le_one (hDF_bd x (mem_ball_zero_iff.2 hx))
              (norm_nonneg _) zero_le_one
        _ = δ_F := one_mul δ_F
    have h_tri := (norm_add_le _ _).trans (add_le_add h_t2 h_t1)
    have h_simpl : δ_F + (pushConst / r_cut) * (δ_F * r_cut) ≤ ε := by
      have h_eq : (pushConst / r_cut) * (δ_F * r_cut) + δ_F = (pushConst + 1) * δ_F := by
        field_simp [hr_cut_pos.ne']
      rw [add_comm, h_eq]
      dsimp only [δ_F]
      have hden : 0 < 2 * pushConst + 4 := by linarith [pushConst_pos]
      rw [mul_div_assoc', div_le_iff₀ hden]
      nlinarith [pushConst_pos]
    exact h_tri.trans h_simpl
  have hψ_deriv_bd : ∀ x : E, ‖fderiv ℝ ψ x - ContinuousLinearMap.id ℝ E‖ ≤ ε :=
    fun x ↦ by
      by_cases hx : ‖x‖ < r_cut
      · exact hψ_inner_bd x hx
      · by_cases hx_gt : r_cut < ‖x‖
        · have hev : ψ =ᶠ[𝓝 x] id := by
            have hopen : IsOpen {y : E | r_cut < ‖y‖} := isOpen_Ioi.preimage continuous_norm
            filter_upwards [hopen.mem_nhds hx_gt] with y hy
            exact hψ_out y hy.le
          rw [hev.fderiv_eq, fderiv_id, sub_self, norm_zero]
          exact hε_pos.le
        · have hx_eq : ‖x‖ = r_cut := le_antisymm (not_lt.1 hx_gt) (not_lt.1 hx)
          have h_cont :
              Continuous (fun y : E ↦ ‖fderiv ℝ ψ y - ContinuousLinearMap.id ℝ E‖) :=
            ((hψ_cd.continuous_fderiv (by simp)).sub continuous_const).norm
          have h_t : Filter.Tendsto (fun t : ℝ ↦ t • x) (𝓝[<] 1) (𝓝 x) :=
            ((continuous_id.smul continuous_const).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds).trans (by simp)
          refine le_of_tendsto (h_cont.continuousAt.tendsto.comp h_t) ?_
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
          have htx : ‖t • x‖ < r_cut := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hx_eq]
            exact mul_lt_of_lt_one_left hr_cut_pos ht.2
          exact hψ_inner_bd (t • x) htx
  have hψ_diff : Differentiable ℝ ψ :=
    (hψ_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero
  have hψ_bij : Function.Bijective ψ := by
    let K : NNReal := ⟨ε, hε_pos.le⟩
    have hK : K < 1 := by exact_mod_cast (hε_le.trans_lt (by norm_num))
    have h_contr : ∀ y : E,
        LipschitzWith K (fun x : E ↦ y - (ψ x - x)) := fun y ↦ by
      refine lipschitzWith_iff_norm_sub_le.2 fun x₁ x₂ ↦ ?_
      have hdiff : ∀ z : E, DifferentiableAt ℝ (fun u : E ↦ y - (ψ u - u)) z := fun z ↦
        (differentiableAt_const y).sub ((hψ_diff z).sub differentiableAt_id)
      have hbd : ∀ z ∈ (univ : Set E),
          ‖fderiv ℝ (fun u : E ↦ y - (ψ u - u)) z‖ ≤ (K : ℝ) := by
        intro z _
        have hfd : fderiv ℝ (fun u : E ↦ y - (ψ u - u)) z =
            -(fderiv ℝ ψ z - ContinuousLinearMap.id ℝ E) := by
          have h1 := ((hψ_diff z).hasFDerivAt.sub (hasFDerivAt_id z)).const_sub y
          simpa using h1.fderiv
        rw [hfd, norm_neg]
        exact hψ_deriv_bd z
      simpa only [dist_eq_norm] using
        convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z) hbd
          (mem_univ x₂) (mem_univ x₁)
    constructor
    · intro x₁ x₂ hx
      by_contra hne
      have h_le : dist x₁ x₂ ≤ (K : ℝ) * dist x₁ x₂ := by
        simpa [hx] using (h_contr (ψ x₁)).dist_le_mul x₁ x₂
      have hpos : 0 < dist x₁ x₂ := dist_pos.mpr hne
      have hK_le : (K : ℝ) ≤ 1 / 4 := hε_le
      nlinarith
    · intro y
      have hcw : ContractingWith K (fun x : E ↦ y - (ψ x - x)) := ⟨hK, h_contr y⟩
      obtain ⟨x, hfx, -⟩ := hcw.exists_fixedPoint (0 : E) (edist_ne_top _ _)
      refine ⟨x, ?_⟩
      change y - (ψ x - x) = x at hfx
      calc ψ x = x + (ψ x - x) := by abel
        _ = (y - (ψ x - x)) + (ψ x - x) := by rw [hfx]
        _ = y := by abel
  let Ψ : E ≃ E := Equiv.ofBijective ψ hψ_bij
  have hΨ_inv_cd : ContDiff ℝ ∞ Ψ.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    set x := Ψ.symm y
    have h_lt : ‖(1 : E →L[ℝ] E) - fderiv ℝ ψ x‖ < 1 := by
      rw [norm_sub_rev]
      exact (hψ_deriv_bd x).trans_lt (hε_le.trans_lt (by norm_num))
    have hunit : IsUnit (fderiv ℝ ψ x) := by
      have heq :
          fderiv ℝ ψ x = (1 : E →L[ℝ] E) - ((1 : E →L[ℝ] E) - fderiv ℝ ψ x) := by abel
      rw [heq]
      exact isUnit_one_sub_of_norm_lt_one h_lt
    obtain ⟨f', hf'⟩ := hunit
    let f'_cle : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit f'
    have h_l_inv : ContDiffAt ℝ ∞ ψ x := hψ_cd.contDiffAt
    have hfderiv : HasFDerivAt ψ (f'_cle : E →L[ℝ] E) x := by
      change HasFDerivAt ψ (f' : E →L[ℝ] E) x
      rw [hf']
      exact (hψ_diff x).hasFDerivAt
    have hy_eq : ψ x = y := Ψ.apply_symm_apply y
    have hev :
        (Ψ.symm : E → E) =ᶠ[𝓝 y] ContDiffAt.localInverse h_l_inv hfderiv (by simp) := by
      have hopen : ∀ᶠ z in 𝓝 y,
          ψ (ContDiffAt.localInverse h_l_inv hfderiv (by simp) z) = z := by
        simpa [hy_eq, ContDiffAt.localInverse] using
          (ContDiffAt.hasStrictFDerivAt h_l_inv hfderiv (by simp)).eventually_right_inverse
      filter_upwards [hopen] with z hz
      exact Ψ.injective (by simpa [Ψ] using hz.symm)
    have hinv_cd : ContDiffAt ℝ ∞ (ContDiffAt.localInverse h_l_inv hfderiv (by simp)) y := by
      simpa [hy_eq] using ContDiffAt.to_localInverse h_l_inv hfderiv (by simp)
    exact hinv_cd.congr_of_eventuallyEq hev
  have hΨ_inv_deriv : ∀ y : E,
      ‖fderiv ℝ Ψ.symm y - ContinuousLinearMap.id ℝ E‖ ≤ 2 * ε := fun y ↦ by
    set x := Ψ.symm y
    let A := fderiv ℝ ψ x
    let B := fderiv ℝ Ψ.symm y
    have hA_diff : DifferentiableAt ℝ ψ x := hψ_diff x
    have hB_diff : DifferentiableAt ℝ Ψ.symm y :=
      ((hΨ_inv_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero) y
    have hAB : A.comp B = ContinuousLinearMap.id ℝ E := by
      have hev : ψ ∘ Ψ.symm =ᶠ[𝓝 y] id := Filter.Eventually.of_forall Ψ.apply_symm_apply
      have hcomp : HasFDerivAt (ψ ∘ Ψ.symm) (A.comp B) y :=
        hA_diff.hasFDerivAt.comp y hB_diff.hasFDerivAt
      simpa [hev.fderiv_eq, fderiv_id] using hcomp.fderiv.symm
    have hB_norm : ‖B‖ ≤ 2 := by
      have h_eq : B = ContinuousLinearMap.id ℝ E -
          (A - ContinuousLinearMap.id ℝ E).comp B := by
        ext u
        have := congrArg (fun T : E →L[ℝ] E ↦ T u) hAB
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
        simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.comp_apply]
        calc B u = B u + u - A (B u) := by rw [this]; abel
          _ = u - (A (B u) - B u) := by abel
      have h_le : ‖B‖ ≤ 1 + (1 / 4) * ‖B‖ := by
        calc ‖B‖ = ‖ContinuousLinearMap.id ℝ E -
              (A - ContinuousLinearMap.id ℝ E).comp B‖ := by rw [← h_eq]
          _ ≤ ‖ContinuousLinearMap.id ℝ E‖ +
              ‖(A - ContinuousLinearMap.id ℝ E).comp B‖ := norm_sub_le _ _
          _ ≤ 1 + ‖A - ContinuousLinearMap.id ℝ E‖ * ‖B‖ := by
              gcongr
              · exact ContinuousLinearMap.norm_id_le
              · exact ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 + (1 / 4) * ‖B‖ := by gcongr; exact (hψ_deriv_bd x).trans hε_le
      linarith
    have h_eq : B - ContinuousLinearMap.id ℝ E =
        -(A - ContinuousLinearMap.id ℝ E).comp B := by
      ext u
      have := congrArg (fun T : E →L[ℝ] E ↦ T u) hAB
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
      simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
        neg_apply, ContinuousLinearMap.comp_apply]
      calc B u - u = B u - A (B u) := by rw [this]
        _ = -(A (B u) - B u) := by abel
    rw [h_eq, norm_neg]
    calc ‖(A - ContinuousLinearMap.id ℝ E).comp B‖ ≤
            ‖A - ContinuousLinearMap.id ℝ E‖ * ‖B‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ε * 2 := mul_le_mul (hψ_deriv_bd x) hB_norm (norm_nonneg _) hε_pos.le
      _ = 2 * ε := mul_comm _ _
  have hΨ_inv_lip :
      ∀ x y : E, ‖Ψ.symm x - Ψ.symm y‖ ≤ (1 + 2 * ε) * ‖x - y‖ := fun x y ↦ by
    have hdiff : ∀ z : E, DifferentiableAt ℝ Ψ.symm z :=
      ((hΨ_inv_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero)
    have hbd : ∀ z ∈ (univ : Set E), ‖fderiv ℝ Ψ.symm z‖ ≤ 1 + 2 * ε := fun z _ ↦ by
      calc ‖fderiv ℝ Ψ.symm z‖
          = ‖ContinuousLinearMap.id ℝ E +
              (fderiv ℝ Ψ.symm z - ContinuousLinearMap.id ℝ E)‖ := by simp
        _ ≤ ‖ContinuousLinearMap.id ℝ E‖ +
              ‖fderiv ℝ Ψ.symm z - ContinuousLinearMap.id ℝ E‖ := norm_add_le _ _
        _ ≤ 1 + 2 * ε := add_le_add ContinuousLinearMap.norm_id_le (hΨ_inv_deriv z)
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
      hbd (mem_univ y) (mem_univ x)
  refine ⟨r_cut, Ψ, hr_cut_pos, hr_cut_RF, hψ_cd, hΨ_inv_cd, ?_, ?_, hψ_out, hψ_deriv_bd,
    hΨ_inv_deriv, hΨ_inv_lip⟩
  · change ψ 0 = 0
    simp [ψ, hF_zero]
  · intro x hx
    rw [mem_closedBall, dist_zero_right] at hx
    have h1 : ‖x‖ ^ 2 / r_cut ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hr_cut_pos) (by norm_num)]
      have hsq : ‖x‖ ^ 2 ≤ (r_cut / 2) ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hx
      linarith
    change ψ x = F x
    simp [ψ, radialBump_eq_one_of_le (div_nonneg (sq_nonneg _) (sq_nonneg _)) h1]

end BumpTruncation

/-! ### 3. Weighted closest-pair selection -/

section WeightedClosestPair

/-- **Weighted parallelogram selection lemma**: given `R > 0`, a linear automorphism
`T : E ≃L[ℝ] E`, and a finite sequence `a : Fin m → E` inside `ball_T(0, R)`
(`∀ k, ‖T.symm (a k)‖ < R`) having at least one pair `p₀ < q₀` with
`a p₀ ≠ a q₀` inside `‖T.symm (a ·)‖ ≤ R / 100`, minimizing
`‖T.symm (a j - a i)‖ / (R - max ‖T.symm (a i)‖ ‖T.symm (a j)‖)` (and breaking ties by
minimal span `j - i`) yields `i < j` with `a i ≠ a j` such that:
1. `r := ‖T.symm (a j - a i)‖ ≤ (2 / 99) * (R - max ‖T.symm (a i)‖ ‖T.symm (a j)‖)`,
   so every `x` with `‖T.symm (x - (1/2) • (a i + a j))‖ ≤ (4/5) * r` stays in
   `ball_T(0, R)`;
2. every intermediate point `a l` (`i < l < j`) satisfies
   `(4 / 5) * r < ‖T.symm (a l - (1 / 2 : ℝ) • (a i + a j))‖`. -/
theorem exists_weighted_clean_closest_pair
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E ≃L[ℝ] E) {R : ℝ} (hR : 0 < R) {m : ℕ} (a : Fin m → E)
    (h_in : ∀ k : Fin m, ‖T.symm (a k)‖ < R)
    (hne : ∃ p₀ q₀ : Fin m, p₀ < q₀ ∧ a p₀ ≠ a q₀ ∧
      ‖T.symm (a p₀)‖ ≤ R / 100 ∧ ‖T.symm (a q₀)‖ ≤ R / 100) :
    ∃ i j : Fin m, i < j ∧ a i ≠ a j ∧
      ‖T.symm (a j - a i)‖ ≤
        (2 / 99 : ℝ) * (R - max ‖T.symm (a i)‖ ‖T.symm (a j)‖) ∧
      (∀ x : E, ‖T.symm (x - (1 / 2 : ℝ) • (a i + a j))‖ ≤
          (4 / 5 : ℝ) * ‖T.symm (a j - a i)‖ → ‖T.symm x‖ < R) ∧
      (∀ l : Fin m, i < l → l < j →
        (4 / 5 : ℝ) * ‖T.symm (a j - a i)‖ <
          ‖T.symm (a l - (1 / 2 : ℝ) • (a i + a j))‖) := by
  classical
  let b : Fin m → E := fun k ↦ T.symm (a k)
  let D : Fin m × Fin m → ℝ := fun p ↦ R - max ‖b p.1‖ ‖b p.2‖
  have hD_pos : ∀ p : Fin m × Fin m, 0 < D p := fun p ↦
    sub_pos.2 (max_lt (h_in p.1) (h_in p.2))
  let Q : Fin m × Fin m → ℝ := fun p ↦ ‖b p.2 - b p.1‖ / D p
  let S : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ a p.1 ≠ a p.2
  have hS_ne : S.Nonempty := by
    obtain ⟨p₀, q₀, hpq, hne0, _, _⟩ := hne
    exact ⟨(p₀, q₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq, hne0⟩⟩
  obtain ⟨⟨i₀, j₀⟩, hS₀, hmin_Q⟩ := S.exists_min_image Q hS_ne
  let q_min : ℝ := Q (i₀, j₀)
  let Smin : Finset (Fin m × Fin m) := S.filter fun p : Fin m × Fin m ↦ Q p = q_min
  have hSmin_ne : Smin.Nonempty := ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨hS₀, rfl⟩⟩
  obtain ⟨⟨i, j⟩, hSmin, hmin_span⟩ :=
    Smin.exists_min_image (fun p : Fin m × Fin m ↦ (p.2 : ℕ) - (p.1 : ℕ)) hSmin_ne
  rw [Finset.mem_filter] at hSmin
  obtain ⟨hS_ij, hQ_ij⟩ := hSmin
  rw [Finset.mem_filter] at hS_ij
  obtain ⟨_, hij, haij⟩ := hS_ij
  let r : ℝ := ‖b j - b i‖
  let D_ij : ℝ := D (i, j)
  have hD_ij_pos : 0 < D_ij := hD_pos (i, j)
  have hr_pos : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 fun hEq ↦ haij (T.symm.injective hEq).symm)
  have hr_eq : ‖T.symm (a j - a i)‖ = r := by simp [r, b, map_sub]
  have hQ_le : Q (i, j) ≤ 2 / 99 := by
    obtain ⟨p₀, q₀, hpq, hne0, hp₀, hq₀⟩ := hne
    have hmem : (p₀, q₀) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq, hne0⟩
    have h1 : Q (i, j) ≤ Q (p₀, q₀) := by rw [hQ_ij]; exact hmin_Q (p₀, q₀) hmem
    have hnum : ‖b q₀ - b p₀‖ ≤ R / 50 :=
      (norm_sub_le _ _).trans (by linarith [hp₀, hq₀])
    have hden : 99 * R / 100 ≤ D (p₀, q₀) := by
      dsimp [D]; linarith [max_le hp₀ hq₀]
    have hden_pos : 0 < 99 * R / 100 := by positivity
    calc Q (i, j) ≤ Q (p₀, q₀) := h1
      _ ≤ (R / 50) / (99 * R / 100) := div_le_div₀ (by positivity) hnum hden_pos hden
      _ = 2 / 99 := by field_simp [hR.ne']; norm_num
  have hr_bd : r ≤ (2 / 99 : ℝ) * D_ij := by
    rwa [← div_le_iff₀ hD_ij_pos]
  have h_ball : ∀ x : E,
      ‖T.symm (x - (1 / 2 : ℝ) • (a i + a j))‖ ≤ (4 / 5 : ℝ) * r →
        ‖T.symm x‖ < R :=
    fun x hx ↦ by
      have hc_le : ‖T.symm ((1 / 2 : ℝ) • (a i + a j))‖ ≤ max ‖b i‖ ‖b j‖ := by
        rw [map_smul, map_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        have h1 : ‖b i + b j‖ ≤ ‖b i‖ + ‖b j‖ := norm_add_le _ _
        have h2 : (1 / 2 : ℝ) * (‖b i‖ + ‖b j‖) ≤ max ‖b i‖ ‖b j‖ := by
          linarith [le_max_left ‖b i‖ ‖b j‖, le_max_right ‖b i‖ ‖b j‖]
        exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans h2
      have htri : ‖T.symm x‖ ≤
          ‖T.symm ((1 / 2 : ℝ) • (a i + a j))‖ +
            ‖T.symm (x - (1 / 2 : ℝ) • (a i + a j))‖ := by
        have h_eq : T.symm x =
            T.symm ((1 / 2 : ℝ) • (a i + a j)) +
              T.symm (x - (1 / 2 : ℝ) • (a i + a j)) := by
          rw [← map_add]; congr 1; abel
        rw [h_eq]; exact norm_add_le _ _
      have hD_eq : D_ij = R - max ‖b i‖ ‖b j‖ := rfl
      linarith
  refine ⟨i, j, hij, haij, hr_eq.symm ▸ hr_bd, fun x hx ↦ h_ball x (hr_eq ▸ hx),
    fun l hil hlj ↦ ?_⟩
  rw [hr_eq]
  by_contra h_not
  rw [not_lt] at h_not
  have hli : a l ≠ a i := fun hEq ↦ by
    have hmemS : (l, j) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlj, hEq.symm ▸ haij⟩
    have hQ_lj : Q (l, j) = q_min := by
      rw [← hQ_ij]
      dsimp only [Q, D, b]
      rw [hEq]
    have hspan := hmin_span (l, j) (Finset.mem_filter.mpr ⟨hmemS, hQ_lj⟩)
    dsimp at hspan
    have h1 : (i : ℕ) < (l : ℕ) := hil
    have h2 : (l : ℕ) < (j : ℕ) := hlj
    omega
  have hjl : a j ≠ a l := fun hEq ↦ by
    have hmemS : (i, l) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil, hEq ▸ haij⟩
    have hQ_il : Q (i, l) = q_min := by
      rw [← hQ_ij]
      dsimp only [Q, D, b]
      rw [hEq]
    have hspan := hmin_span (i, l) (Finset.mem_filter.mpr ⟨hmemS, hQ_il⟩)
    dsimp at hspan
    have h1 : (i : ℕ) < (l : ℕ) := hil
    have h2 : (l : ℕ) < (j : ℕ) := hlj
    omega
  have hbl_le : ‖b l‖ ≤ max ‖b i‖ ‖b j‖ + (4 / 5 : ℝ) * r := by
    have h1 : ‖b l‖ ≤
        ‖T.symm ((1 / 2 : ℝ) • (a i + a j))‖ +
          ‖T.symm (a l - (1 / 2 : ℝ) • (a i + a j))‖ := by
      have h_eq : b l =
          T.symm ((1 / 2 : ℝ) • (a i + a j)) +
          T.symm (a l - (1 / 2 : ℝ) • (a i + a j)) := by
        dsimp only [b]; rw [← map_add]; congr 1; abel
      rw [h_eq]; exact norm_add_le _ _
    have hc_le : ‖T.symm ((1 / 2 : ℝ) • (a i + a j))‖ ≤ max ‖b i‖ ‖b j‖ := by
      rw [map_smul, map_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have h2 : (1 / 2 : ℝ) * (‖b i‖ + ‖b j‖) ≤ max ‖b i‖ ‖b j‖ := by
        linarith [le_max_left ‖b i‖ ‖b j‖, le_max_right ‖b i‖ ‖b j‖]
      exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans h2
    linarith [h_not]
  have hD_il_ge : (49 / 50 : ℝ) * D_ij ≤ D (i, l) := by
    have hmax : max ‖b i‖ ‖b l‖ ≤ max ‖b i‖ ‖b j‖ + (4 / 5 : ℝ) * r :=
      max_le ((le_max_left ‖b i‖ ‖b j‖).trans
        (le_add_of_nonneg_right (by positivity))) hbl_le
    dsimp [D, D_ij]
    linarith
  have hD_lj_ge : (49 / 50 : ℝ) * D_ij ≤ D (l, j) := by
    have hmax : max ‖b l‖ ‖b j‖ ≤ max ‖b i‖ ‖b j‖ + (4 / 5 : ℝ) * r :=
      max_le hbl_le
        ((le_max_right ‖b i‖ ‖b j‖).trans (le_add_of_nonneg_right (by positivity)))
    dsimp [D, D_ij]
    linarith
  have hQ_il : Q (i, j) ≤ Q (i, l) := by
    rw [hQ_ij]; exact hmin_Q (i, l) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil, hli.symm⟩)
  have hQ_lj : Q (i, j) ≤ Q (l, j) := by
    rw [hQ_ij]; exact hmin_Q (l, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlj, hjl.symm⟩)
  have hbi : (49 / 50 : ℝ) * r ≤ ‖b l - b i‖ := by
    have h1 : r / D_ij ≤ ‖b l - b i‖ / D (i, l) := hQ_il
    have h2 : r * D (i, l) ≤ ‖b l - b i‖ * D_ij :=
      (div_le_div_iff₀ hD_ij_pos (hD_pos (i, l))).1 h1
    nlinarith
  have hbj : (49 / 50 : ℝ) * r ≤ ‖b l - b j‖ := by
    have h1 : r / D_ij ≤ ‖b j - b l‖ / D (l, j) := hQ_lj
    have h2 : r * D (l, j) ≤ ‖b j - b l‖ * D_ij :=
      (div_le_div_iff₀ hD_ij_pos (hD_pos (l, j))).1 h1
    rw [norm_sub_rev] at h2
    nlinarith
  have hpara := parallelogram_law_with_norm ℝ (b l - b i) (b l - b j)
  have hsub : (b l - b i) - (b l - b j) = b j - b i := by abel
  have hadd : (b l - b i) + (b l - b j) =
      (2 : ℝ) • T.symm (a l - ((1 / 2 : ℝ) • (a i + a j))) := by
    simp only [b, map_sub, map_smul, map_add]; module
  rw [hsub, hadd, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos] at hpara
  have hsq1 : ((49 / 50 : ℝ) * r) ^ 2 ≤ ‖b l - b i‖ ^ 2 := by nlinarith
  have hsq2 : ((49 / 50 : ℝ) * r) ^ 2 ≤ ‖b l - b j‖ ^ 2 := by nlinarith
  have hsq_m :
      ‖T.symm (a l - ((1 / 2 : ℝ) • (a i + a j)))‖ ^ 2 ≤ ((4 / 5 : ℝ) * r) ^ 2 := by
    nlinarith [norm_nonneg (T.symm (a l - ((1 / 2 : ℝ) • (a i + a j))))]
  nlinarith [sq_pos_of_pos hr_pos]

end WeightedClosestPair

/-! ### 4. Nonlinear Pugh closing maps on section coordinates -/

section NonlinearLift

private lemma prefixCLE_comp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (A : Fin N → E ≃L[ℝ] E) (k : Fin N) (x : E) :
    (prefixCLE A k.succ).symm (A k x) = (prefixCLE A k.castSucc).symm x := by
  have heq : prefixCLE A k.succ ((prefixCLE A k.castSucc).symm x) = A k x := by
    rw [prefixCLE_succ]
    simp
  exact (prefixCLE A k.succ).symm_apply_eq.mpr heq.symm

private lemma fderiv_conj_sub_id_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ_f Ψ_inv h_lin : E → E} {η_ctrl ε_conj : ℝ}
    (hη_pos : 0 < η_ctrl) (hη_le : η_ctrl ≤ 1 / 4) (hε_pos : 0 < ε_conj)
    (hε_le_200 : ε_conj ≤ 1 / 200) (hε_le_eta : ε_conj ≤ η_ctrl / 20)
    (hΨ_cd : ContDiff ℝ ∞ Ψ_f) (hh_cd : ContDiff ℝ ∞ h_lin)
    (hΨ_inv_cd : ContDiff ℝ ∞ Ψ_inv)
    (hΨ_d : ∀ x : E, ‖fderiv ℝ Ψ_f x - ContinuousLinearMap.id ℝ E‖ ≤ ε_conj)
    (hh_d : ∀ x : E, ‖fderiv ℝ h_lin x - ContinuousLinearMap.id ℝ E‖ ≤ η_ctrl / 2)
    (hΨ_inv_d :
      ∀ x : E, ‖fderiv ℝ Ψ_inv x - ContinuousLinearMap.id ℝ E‖ ≤ 2 * ε_conj)
    (x : E) :
    ‖fderiv ℝ (fun z ↦ Ψ_f (h_lin (Ψ_inv z))) x - ContinuousLinearMap.id ℝ E‖ ≤
      η_ctrl := by
  set w := Ψ_inv x
  set u := h_lin w
  have hΨ_diff_u : DifferentiableAt ℝ Ψ_f u :=
    (hΨ_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero u
  have hh_diff_w : DifferentiableAt ℝ h_lin w :=
    (hh_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero w
  have hΨ_inv_diff_x : DifferentiableAt ℝ Ψ_inv x :=
    (hΨ_inv_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero x
  have hfd_eq : fderiv ℝ (fun z ↦ Ψ_f (h_lin (Ψ_inv z))) x =
      (fderiv ℝ Ψ_f u).comp ((fderiv ℝ h_lin w).comp (fderiv ℝ Ψ_inv x)) :=
    (hΨ_diff_u.hasFDerivAt.comp x
      (hh_diff_w.hasFDerivAt.comp x hΨ_inv_diff_x.hasFDerivAt)).fderiv
  rw [hfd_eq]
  let A_op := fderiv ℝ Ψ_f u
  let B_op := fderiv ℝ h_lin w
  let C_op := fderiv ℝ Ψ_inv x
  have hA_sub : ‖A_op - ContinuousLinearMap.id ℝ E‖ ≤ ε_conj := hΨ_d u
  have hB_sub : ‖B_op - ContinuousLinearMap.id ℝ E‖ ≤ η_ctrl / 2 := hh_d w
  have hC_sub : ‖C_op - ContinuousLinearMap.id ℝ E‖ ≤ 2 * ε_conj := hΨ_inv_d x
  have hB_norm : ‖B_op‖ ≤ 1 + η_ctrl / 2 := by
    calc ‖B_op‖ = ‖ContinuousLinearMap.id ℝ E + (B_op - ContinuousLinearMap.id ℝ E)‖ :=
          by simp
      _ ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖B_op - ContinuousLinearMap.id ℝ E‖ :=
          norm_add_le _ _
      _ ≤ 1 + η_ctrl / 2 := add_le_add ContinuousLinearMap.norm_id_le hB_sub
  have hC_norm : ‖C_op‖ ≤ 1 + 2 * ε_conj := by
    calc ‖C_op‖ = ‖ContinuousLinearMap.id ℝ E + (C_op - ContinuousLinearMap.id ℝ E)‖ :=
          by simp
      _ ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖C_op - ContinuousLinearMap.id ℝ E‖ :=
          norm_add_le _ _
      _ ≤ 1 + 2 * ε_conj := add_le_add ContinuousLinearMap.norm_id_le hC_sub
  have h_split : A_op.comp (B_op.comp C_op) - ContinuousLinearMap.id ℝ E =
      (A_op - ContinuousLinearMap.id ℝ E).comp (B_op.comp C_op) +
      (B_op - ContinuousLinearMap.id ℝ E).comp C_op +
      (C_op - ContinuousLinearMap.id ℝ E) :=
    ContinuousLinearMap.ext fun z ↦ by
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply]
      abel
  rw [h_split]
  have ht1 : ‖(A_op - ContinuousLinearMap.id ℝ E).comp (B_op.comp C_op)‖ ≤
      ε_conj * ((1 + η_ctrl / 2) * (1 + 2 * ε_conj)) := by
    have hBC : ‖B_op.comp C_op‖ ≤ (1 + η_ctrl / 2) * (1 + 2 * ε_conj) :=
      (ContinuousLinearMap.opNorm_comp_le B_op C_op).trans
        (mul_le_mul hB_norm hC_norm (norm_nonneg C_op) (by positivity))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hA_sub hBC (norm_nonneg _) hε_pos.le)
  have ht2 : ‖(B_op - ContinuousLinearMap.id ℝ E).comp C_op‖ ≤
      (η_ctrl / 2) * (1 + 2 * ε_conj) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hB_sub hC_norm (norm_nonneg _) (by positivity))
  have htri : ‖(A_op - ContinuousLinearMap.id ℝ E).comp (B_op.comp C_op) +
        (B_op - ContinuousLinearMap.id ℝ E).comp C_op +
        (C_op - ContinuousLinearMap.id ℝ E)‖ ≤
      ‖(A_op - ContinuousLinearMap.id ℝ E).comp (B_op.comp C_op)‖ +
        ‖(B_op - ContinuousLinearMap.id ℝ E).comp C_op‖ +
        ‖C_op - ContinuousLinearMap.id ℝ E‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hsum : ε_conj * ((1 + η_ctrl / 2) * (1 + 2 * ε_conj)) +
      (η_ctrl / 2) * (1 + 2 * ε_conj) + 2 * ε_conj ≤ η_ctrl := by
    have hprod : (1 + η_ctrl / 2) * (1 + 2 * ε_conj) ≤ 2 := by
      nlinarith [hη_pos, hη_le, hε_pos, hε_le_200]
    have ht1' : ε_conj * ((1 + η_ctrl / 2) * (1 + 2 * ε_conj)) ≤ 2 * ε_conj := by
      nlinarith [hε_pos]
    have ht2' : (η_ctrl / 2) * (1 + 2 * ε_conj) ≤ (101 / 200 : ℝ) * η_ctrl := by
      nlinarith [hη_pos, hε_le_200]
    linarith [hε_le_eta]
  exact htri.trans ((add_le_add (add_le_add ht1 ht2) hC_sub).trans hsum)

private lemma pullback_ball_containment_aux
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L_k : E ≃L[ℝ] E} {T : E ≃L[ℝ] E}
    {Ψ_inv : E → E} {y_k y_lin c : E} {ρ_lin r ε_conj : ℝ}
    (hρ_pos : 0 < ρ_lin) (hr_pos : 0 < r)
    (hε_pos : 0 < ε_conj) (hε_le_200 : ε_conj ≤ 1 / 200)
    (hΨ_inv_lip : ∀ x z : E, ‖Ψ_inv x - Ψ_inv z‖ ≤ (1 + 2 * ε_conj) * ‖x - z‖)
    (hy_inv : Ψ_inv y_k = y_lin)
    (h_lin_ball :
      ∀ w : E, ‖w - y_lin‖ < ρ_lin → ‖L_k.symm w - T.symm c‖ < (7 / 10 : ℝ) * r)
    {x : E} (hx : x ∈ closedBall y_k ((1 + 2 * ε_conj) * ρ_lin)) :
    ‖L_k.symm (Ψ_inv x) - T.symm c‖ ≤ (4 / 5 : ℝ) * r := by
  set w := Ψ_inv x
  have hw_dist : ‖w - y_lin‖ ≤ (1 + 2 * ε_conj) ^ 2 * ρ_lin := by
    have h_lip := hΨ_inv_lip x y_k
    rw [hy_inv] at h_lip
    rw [mem_closedBall, dist_eq_norm] at hx
    calc ‖w - y_lin‖ ≤ (1 + 2 * ε_conj) * ‖x - y_k‖ := h_lip
      _ ≤ (1 + 2 * ε_conj) * ((1 + 2 * ε_conj) * ρ_lin) :=
          mul_le_mul_of_nonneg_left hx (by linarith)
      _ = (1 + 2 * ε_conj) ^ 2 * ρ_lin := by ring
  let w' : E := y_lin + (19 / 20 : ℝ) • (w - y_lin)
  have hw'_lt : ‖w' - y_lin‖ < ρ_lin := by
    rw [show w' - y_lin = (19 / 20 : ℝ) • (w - y_lin) by simp [w'], norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have h_sq_lt : (19 / 20 : ℝ) * (1 + 2 * ε_conj) ^ 2 < 1 := by
      nlinarith [hε_le_200, hε_pos]
    calc (19 / 20 : ℝ) * ‖w - y_lin‖
        ≤ (19 / 20 : ℝ) * ((1 + 2 * ε_conj) ^ 2 * ρ_lin) :=
          mul_le_mul_of_nonneg_left hw_dist (by norm_num)
      _ = ((19 / 20 : ℝ) * (1 + 2 * ε_conj) ^ 2) * ρ_lin := by ring
      _ < 1 * ρ_lin := mul_lt_mul_of_pos_right h_sq_lt hρ_pos
      _ = ρ_lin := one_mul _
  have h_ball_w' := h_lin_ball w' hw'_lt
  have h_ball_y := h_lin_ball y_lin (by simpa using hρ_pos)
  have heq_L : L_k.symm w - T.symm c =
      (20 / 19 : ℝ) • (L_k.symm w' - T.symm c) -
      (1 / 19 : ℝ) • (L_k.symm y_lin - T.symm c) := by
    have hw_id : w = (20 / 19 : ℝ) • w' - (1 / 19 : ℝ) • y_lin := by
      simp [w', smul_sub]; module
    rw [hw_id, map_sub, map_smul, map_smul]
    module
  rw [heq_L]
  have hlt : ‖(20 / 19 : ℝ) • (L_k.symm w' - T.symm c) -
      (1 / 19 : ℝ) • (L_k.symm y_lin - T.symm c)‖ < (147 / 190 : ℝ) * r :=
    calc ‖(20 / 19 : ℝ) • (L_k.symm w' - T.symm c) -
            (1 / 19 : ℝ) • (L_k.symm y_lin - T.symm c)‖
        ≤ ‖(20 / 19 : ℝ) • (L_k.symm w' - T.symm c)‖ +
            ‖(1 / 19 : ℝ) • (L_k.symm y_lin - T.symm c)‖ := norm_sub_le _ _
      _ = (20 / 19 : ℝ) * ‖L_k.symm w' - T.symm c‖ +
            (1 / 19 : ℝ) * ‖L_k.symm y_lin - T.symm c‖ := by
          simp [norm_smul]
      _ < (20 / 19 : ℝ) * ((7 / 10 : ℝ) * r) + (1 / 19 : ℝ) * ((7 / 10 : ℝ) * r) := by
          gcongr
      _ = (147 / 190 : ℝ) * r := by ring
  linarith [hr_pos]

private lemma exists_nonlinear_pugh_closing_maps_body
    {d : ℕ} [NeZero d] {η_ctrl ε_conj : ℝ}
    (hη_pos : 0 < η_ctrl) (hη_le : η_ctrl ≤ 1 / 4)
    (hε_conj_pos : 0 < ε_conj) (hε_conj_le_200 : ε_conj ≤ 1 / 200)
    (hε_conj_le_eta : ε_conj ≤ η_ctrl / 20)
    (P_tr : Fin (pughStepCount d (η_ctrl / 2)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Fin (pughStepCount d (η_ctrl / 2)) →
      EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (F_map : Fin (pughStepCount d (η_ctrl / 2) + 1) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hF_zero_map : F_map 0 = id)
    (hF_succ_map : ∀ k : Fin (pughStepCount d (η_ctrl / 2)),
      F_map k.succ = P_tr k ∘ F_map k.castSucc)
    (T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hT_lift : ∀ p q u v : EuclideanSpace ℝ (Fin d),
      0 < ‖T.symm (q - p)‖ →
      ‖T.symm (u - p)‖ ≤ (1 / 20 : ℝ) * ‖T.symm (q - p)‖ →
      ‖T.symm (v - q)‖ ≤ (1 / 20 : ℝ) * ‖T.symm (q - p)‖ →
      ∃ (y Δ : Fin (pughStepCount d (η_ctrl / 2) + 1) → EuclideanSpace ℝ (Fin d))
        (ρ : Fin (pughStepCount d (η_ctrl / 2) + 1) → ℝ)
        (h : Fin (pughStepCount d (η_ctrl / 2) + 1) →
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        y 0 = u ∧
        (∀ k : Fin (pughStepCount d (η_ctrl / 2)),
          A k (h k.castSucc (y k.castSucc)) = y k.succ) ∧
        h (Fin.last _) (y (Fin.last _)) = prefixCLE A (Fin.last _) v ∧
        (∀ k, h k = radialPush (y k) (ρ k) (Δ k)) ∧
        (∀ k, 0 < ρ k) ∧
        (∀ k x,
          ‖fderiv ℝ (h k) x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤
            η_ctrl / 2) ∧
        (∀ k, Function.Bijective (h k)) ∧
        (∀ k x, ‖x - y k‖ ≥ ρ k → h k x = x) ∧
        (∀ k x, ‖x - y k‖ < ρ k →
          ‖(T.trans (prefixCLE A k)).symm x - T.symm ((1 / 2 : ℝ) • (p + q))‖ <
            (7 / 10 : ℝ) * ‖T.symm (q - p)‖))
    (r_cut : Fin (pughStepCount d (η_ctrl / 2) + 1) → ℝ)
    (Ψ : Fin (pughStepCount d (η_ctrl / 2) + 1) →
      EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d))
    (hΨ_cd : ∀ k, ContDiff ℝ ∞ (Ψ k))
    (hΨ_inv_cd : ∀ k, ContDiff ℝ ∞ (Ψ k).symm)
    (hΨ_eq : ∀ k, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (r_cut k / 2),
      Ψ k x = F_map k ((prefixCLE A k).symm x))
    (hΨ_d : ∀ k x,
      ‖fderiv ℝ (Ψ k) x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤
        ε_conj)
    (hΨ_inv_d : ∀ k y, ‖fderiv ℝ (Ψ k).symm y -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ 2 * ε_conj)
    (hΨ_inv_lip :
      ∀ k x y, ‖(Ψ k).symm x - (Ψ k).symm y‖ ≤ (1 + 2 * ε_conj) * ‖x - y‖)
    {M_pref M_inv_A r_cut_min C_ρ R_dom R_ret : ℝ}
    (hM_pref_pos : 0 < M_pref) (hM_inv_pos : 0 < M_inv_A)
    (hM_pref_le : ∀ k,
      ‖(prefixCLE A k : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
        ‖(T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤ M_pref)
    (hM_inv_le : ∀ k,
      ‖(T.trans (prefixCLE A k) : EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d))‖ ≤ M_inv_A)
    (hr_cut_min_pos : 0 < r_cut_min)
    (hr_cut_min_le : ∀ k, r_cut_min ≤ r_cut k)
    (hC_ρ_eq : C_ρ = 7 * M_inv_A * (1 + 2 * ε_conj))
    (hR_dom_eq : R_dom = r_cut_min / (8 * M_pref))
    (hR_ret : 0 < R_ret) (hR_le : R_ret ≤ R_dom)
    (p q : EuclideanSpace ℝ (Fin d))
    (hr_pos : 0 < ‖T.symm (q - p)‖)
    (hp : ‖T.symm p‖ < R_ret) (hq : ‖T.symm q‖ < R_ret) :
    let E := EuclideanSpace ℝ (Fin d)
    let N := pughStepCount d (η_ctrl / 2)
    ∃ (y : Fin (N + 1) → E) (ρ_box : Fin (N + 1) → ℝ)
      (h : Fin (N + 1) → E → E),
      y 0 = q ∧
      (∀ k : Fin N, P_tr k (h k.castSucc (y k.castSucc)) = y k.succ) ∧
      h (Fin.last N) (y (Fin.last N)) = F_map (Fin.last N) p ∧
      (∀ k, 0 < ρ_box k) ∧
      (∀ k, ρ_box k ≤ C_ρ * R_ret) ∧
      (∀ k, ContDiff ℝ ∞ (h k)) ∧
      (∀ k x, ‖fderiv ℝ (h k) x - ContinuousLinearMap.id ℝ E‖ ≤ η_ctrl) ∧
      (∀ k, Function.Bijective (h k)) ∧
      (∀ k x, x ∉ closedBall (y k) (ρ_box k) → h k x = x) ∧
      (∀ k x, ‖h k x - x‖ ≤ 2 * ρ_box k) ∧
      (∀ k x, x ∈ closedBall (y k) (ρ_box k) →
        ∃ a : E, F_map k a = x ∧
          ‖T.symm (a - (1 / 2 : ℝ) • (p + q))‖ ≤
            (4 / 5 : ℝ) * ‖T.symm (q - p)‖) := by
  intro E N
  have hη_lift_pos : 0 < η_ctrl / 2 := half_pos hη_pos
  let r : ℝ := ‖T.symm (q - p)‖
  let c : E := (1 / 2 : ℝ) • (p + q)
  have hr_symm : ‖T.symm (p - q)‖ = r := by
    dsimp only [r]; rw [← neg_sub q p, map_neg, norm_neg]
  have hc_symm : (1 / 2 : ℝ) • (q + p) = c := by simp [c, add_comm]
  have hr_le_2R : r ≤ 2 * R_ret := by
    dsimp only [r]
    rw [show q - p = q + (-p) by abel, map_add, map_neg]
    calc ‖T.symm q + -T.symm p‖ ≤ ‖T.symm q‖ + ‖-T.symm p‖ := norm_add_le _ _
      _ = ‖T.symm q‖ + ‖T.symm p‖ := by rw [norm_neg]
      _ ≤ 2 * R_ret := by linarith
  have hc_lt : ‖T.symm c‖ < R_ret := by
    rw [show c = (1 / 2 : ℝ) • (p + q) by rfl, map_smul, map_add, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num)]
    calc (1 / 2 : ℝ) * ‖T.symm p + T.symm q‖
        ≤ (1 / 2 : ℝ) * (‖T.symm p‖ + ‖T.symm q‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ < R_ret := by linarith
  obtain ⟨y_lin, Δ_lin, ρ_lin, h_lin, hy0, hy_succ, hh_last, hh_def, hρ_pos, h_lin_fd,
    h_lin_bij, h_lin_supp, h_lin_ball⟩ :=
    hT_lift q p q p (hr_symm.symm ▸ hr_pos) (by simp) (by simp)
  let e_unit : E := EuclideanSpace.single 0 (1 : ℝ)
  have he_norm : ‖e_unit‖ = 1 :=
    (EuclideanSpace.orthonormal_single (ι := Fin d) (𝕜 := ℝ)).1 0
  have hρ_bd : ∀ k : Fin (N + 1), ρ_lin k ≤ 6 * M_inv_A * R_ret := fun k ↦ by
    have h1 := h_lin_ball k (y_lin k) (by simpa using hρ_pos k)
    have h2 := h_lin_ball k (y_lin k + (ρ_lin k / 2) • e_unit) (by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos (hρ_pos k)),
        he_norm, mul_one]
      exact half_lt_self (hρ_pos k))
    rw [hc_symm, hr_symm] at h1 h2
    let L_k := T.trans (prefixCLE A k)
    have hdiff : ‖L_k.symm ((ρ_lin k / 2) • e_unit)‖ < (7 / 5 : ℝ) * r := by
      have heq : L_k.symm ((ρ_lin k / 2) • e_unit) =
          (L_k.symm (y_lin k + (ρ_lin k / 2) • e_unit) - T.symm c) -
          (L_k.symm (y_lin k) - T.symm c) := by
        rw [map_add]; abel
      rw [heq]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    have h_lower : 1 ≤ M_inv_A * ‖L_k.symm e_unit‖ := by
      have hL_norm : ‖(L_k : E →L[ℝ] E)‖ ≤ M_inv_A := hM_inv_le k
      have h_id : 1 = ‖L_k (L_k.symm e_unit)‖ := by rw [L_k.apply_symm_apply, he_norm]
      have h_op :
          ‖L_k (L_k.symm e_unit)‖ ≤ ‖(L_k : E →L[ℝ] E)‖ * ‖L_k.symm e_unit‖ :=
        (L_k : E →L[ℝ] E).le_opNorm _
      nlinarith [norm_nonneg (L_k.symm e_unit)]
    have h_step : (ρ_lin k / 2) * ‖L_k.symm e_unit‖ < (7 / 5 : ℝ) * r := by
      simpa [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos k)] using hdiff
    have h_step2 : ρ_lin k / 2 ≤ M_inv_A * ((7 / 5 : ℝ) * r) := by
      nlinarith [hρ_pos k]
    nlinarith [hM_inv_pos, hr_le_2R]
  have h_small_of_L : ∀ (k : Fin (N + 1)) (w : E),
      ‖(T.trans (prefixCLE A k)).symm w‖ ≤ 3 * R_ret →
      ‖w‖ ≤ r_cut k / 2 := fun k w hw ↦ by
    have hw_eq : w = (prefixCLE A k) (T ((T.trans (prefixCLE A k)).symm w)) := by simp
    have hM_le :
        ‖(prefixCLE A k : E →L[ℝ] E)‖ * ‖(T : E →L[ℝ] E)‖ ≤ M_pref := hM_pref_le k
    have hr_cut_le : r_cut_min ≤ r_cut k := hr_cut_min_le k
    calc ‖w‖ = ‖(prefixCLE A k) (T ((T.trans (prefixCLE A k)).symm w))‖ := by rw [← hw_eq]
      _ ≤ ‖(prefixCLE A k : E →L[ℝ] E)‖ * ‖T ((T.trans (prefixCLE A k)).symm w)‖ :=
            (prefixCLE A k : E →L[ℝ] E).le_opNorm _
      _ ≤ ‖(prefixCLE A k : E →L[ℝ] E)‖ * (‖(T : E →L[ℝ] E)‖ *
            ‖(T.trans (prefixCLE A k)).symm w‖) := by
            gcongr; exact (T : E →L[ℝ] E).le_opNorm _
      _ = (‖(prefixCLE A k : E →L[ℝ] E)‖ * ‖(T : E →L[ℝ] E)‖) *
            ‖(T.trans (prefixCLE A k)).symm w‖ := by ring
      _ ≤ M_pref * (3 * R_ret) := mul_le_mul hM_le hw (norm_nonneg _) hM_pref_pos.le
      _ ≤ M_pref * (3 * R_dom) := by gcongr
      _ = (3 / 8 : ℝ) * r_cut_min := by rw [hR_dom_eq]; field_simp [hM_pref_pos.ne']
      _ ≤ r_cut k / 2 := by linarith [hr_cut_min_pos]
  have hΨ_lip :
      ∀ (k : Fin (N + 1)) (x y : E), ‖Ψ k x - Ψ k y‖ ≤ (1 + ε_conj) * ‖x - y‖ :=
    fun k x y ↦ by
      have hdiff : ∀ z : E, DifferentiableAt ℝ (Ψ k) z :=
        ((hΨ_cd k).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero
      have hbd : ∀ z ∈ (univ : Set E), ‖fderiv ℝ (Ψ k) z‖ ≤ 1 + ε_conj :=
        fun z _ ↦ by
        calc ‖fderiv ℝ (Ψ k) z‖
            = ‖ContinuousLinearMap.id ℝ E +
                (fderiv ℝ (Ψ k) z - ContinuousLinearMap.id ℝ E)‖ := by simp
          _ ≤ ‖ContinuousLinearMap.id ℝ E‖ +
                ‖fderiv ℝ (Ψ k) z - ContinuousLinearMap.id ℝ E‖ := norm_add_le _ _
          _ ≤ 1 + ε_conj := add_le_add ContinuousLinearMap.norm_id_le (hΨ_d k z)
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
        hbd (mem_univ y) (mem_univ x)
  let y : Fin (N + 1) → E := fun k ↦ Ψ k (y_lin k)
  let ρ_box : Fin (N + 1) → ℝ := fun k ↦ (1 + 2 * ε_conj) * ρ_lin k
  let h : Fin (N + 1) → E → E := fun k x ↦ Ψ k (h_lin k ((Ψ k).symm x))
  have h_y_lin_mem : ∀ k : Fin (N + 1), ‖y_lin k‖ ≤ r_cut k / 2 := fun k ↦ by
    apply h_small_of_L k
    have h1 := h_lin_ball k (y_lin k) (by simpa using hρ_pos k)
    rw [hc_symm, hr_symm] at h1
    have htri : ‖(T.trans (prefixCLE A k)).symm (y_lin k)‖ ≤
        ‖(T.trans (prefixCLE A k)).symm (y_lin k) - T.symm c‖ + ‖T.symm c‖ := by
      have := norm_add_le ((T.trans (prefixCLE A k)).symm (y_lin k) - T.symm c) (T.symm c)
      simpa using this
    linarith
  have h_hl_disp : ∀ k : Fin (N + 1), ‖h_lin k (y_lin k) - y_lin k‖ < ρ_lin k := fun k ↦ by
    let x_bd : E := y_lin k + ρ_lin k • e_unit
    have h_bd : h_lin k x_bd = x_bd := h_lin_supp k x_bd (by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos k), he_norm,
        mul_one])
    have hdiff : ∀ z : E, DifferentiableAt ℝ (fun u ↦ h_lin k u - u) z := fun z ↦ by
      have h1 : ContDiff ℝ ∞ (h_lin k) := by rw [hh_def k]; exact radialPush_contDiff _ _ _
      exact ((h1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero z).sub
        differentiableAt_id
    have h_mv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
      (fun z _ ↦ by
        have h1 : ContDiff ℝ ∞ (h_lin k) := by rw [hh_def k]; exact radialPush_contDiff _ _ _
        have h1d := (h1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero z
        have hfd : fderiv ℝ (fun u : E ↦ h_lin k u - u) z =
            fderiv ℝ (h_lin k) z - ContinuousLinearMap.id ℝ E :=
          (h1d.hasFDerivAt.sub (hasFDerivAt_id z)).fderiv
        rw [hfd]
        exact h_lin_fd k z)
      (mem_univ x_bd) (mem_univ (y_lin k))
    have h_zero : h_lin k x_bd - x_bd = 0 := sub_eq_zero.2 h_bd
    rw [h_zero, sub_zero, show y_lin k - x_bd = -(ρ_lin k • e_unit) by simp [x_bd], norm_neg,
      norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos k), he_norm, mul_one] at h_mv
    exact h_mv.trans_lt (mul_lt_of_lt_one_left (hρ_pos k) (by linarith))
  have h_hl_mem : ∀ k : Fin (N + 1), ‖h_lin k (y_lin k)‖ ≤ r_cut k / 2 := fun k ↦ by
    apply h_small_of_L k
    have h1 := h_lin_ball k (h_lin k (y_lin k)) (h_hl_disp k)
    rw [hc_symm, hr_symm] at h1
    have htri : ‖(T.trans (prefixCLE A k)).symm (h_lin k (y_lin k))‖ ≤
        ‖(T.trans (prefixCLE A k)).symm (h_lin k (y_lin k)) - T.symm c‖ + ‖T.symm c‖ := by
      have := norm_add_le
        ((T.trans (prefixCLE A k)).symm (h_lin k (y_lin k)) - T.symm c) (T.symm c)
      simpa using this
    linarith
  have h_p_last_mem : ‖prefixCLE A (Fin.last N) p‖ ≤ r_cut (Fin.last N) / 2 := by
    apply h_small_of_L (Fin.last N)
    have heq : (T.trans (prefixCLE A (Fin.last N))).symm (prefixCLE A (Fin.last N) p) =
        T.symm p := by simp
    rw [heq]
    linarith
  refine ⟨y, ρ_box, h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [y]
    rw [hy0, hΨ_eq 0 q (mem_closedBall_zero_iff.2 (hy0 ▸ h_y_lin_mem 0))]
    simp [hF_zero_map, prefixCLE_zero]
  · intro k
    have h_inner : h k.castSucc (y k.castSucc) =
        Ψ k.castSucc (h_lin k.castSucc (y_lin k.castSucc)) := by
      simp [h, y]
    rw [h_inner, hΨ_eq k.castSucc _ (mem_closedBall_zero_iff.2 (h_hl_mem k.castSucc))]
    have hcomp : P_tr k (F_map k.castSucc
          ((prefixCLE A k.castSucc).symm (h_lin k.castSucc (y_lin k.castSucc)))) =
        F_map k.succ
          ((prefixCLE A k.castSucc).symm (h_lin k.castSucc (y_lin k.castSucc))) := by
      rw [hF_succ_map k]; rfl
    rw [hcomp, ← prefixCLE_comp_eq A k, hy_succ k]
    exact (hΨ_eq k.succ _ (mem_closedBall_zero_iff.2 (h_y_lin_mem k.succ))).symm
  · have h_inner : h (Fin.last N) (y (Fin.last N)) =
        Ψ (Fin.last N) (h_lin (Fin.last N) (y_lin (Fin.last N))) := by
      simp [h, y]
    rw [h_inner, hh_last, hΨ_eq (Fin.last N) _ (mem_closedBall_zero_iff.2 h_p_last_mem)]
    simp
  · exact fun k ↦ mul_pos (by linarith) (hρ_pos k)
  · intro k
    dsimp only [ρ_box]
    rw [hC_ρ_eq]
    have h1 : (1 + 2 * ε_conj) * ρ_lin k ≤ (1 + 2 * ε_conj) * (6 * M_inv_A * R_ret) :=
      mul_le_mul_of_nonneg_left (hρ_bd k) (by linarith)
    have h2 : (1 + 2 * ε_conj) * (6 * M_inv_A * R_ret) ≤
        7 * M_inv_A * (1 + 2 * ε_conj) * R_ret := by
      have hm : (6 : ℝ) * M_inv_A ≤ 7 * M_inv_A := by linarith [hM_inv_pos]
      have h3 := mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ 1 + 2 * ε_conj)
      have h4 := mul_le_mul_of_nonneg_right h3 hR_ret.le
      linarith
    exact h1.trans h2
  · intro k
    have h_lin_cd : ContDiff ℝ ∞ (h_lin k) := by rw [hh_def k]; exact radialPush_contDiff _ _ _
    exact (hΨ_cd k).comp (h_lin_cd.comp (hΨ_inv_cd k))
  · intro k x
    have h_lin_cd : ContDiff ℝ ∞ (h_lin k) := by rw [hh_def k]; exact radialPush_contDiff _ _ _
    exact fderiv_conj_sub_id_norm_le hη_pos hη_le hε_conj_pos hε_conj_le_200 hε_conj_le_eta
      (hΨ_cd k) h_lin_cd (hΨ_inv_cd k) (hΨ_d k) (h_lin_fd k) (hΨ_inv_d k) x
  · exact fun k ↦ (Ψ k).bijective.comp ((h_lin_bij k).comp (Ψ k).symm.bijective)
  · intro k x hx
    rw [mem_closedBall, dist_eq_norm, not_le] at hx
    have h_lip := hΨ_lip k ((Ψ k).symm x) (y_lin k)
    have h_app : Ψ k ((Ψ k).symm x) = x := (Ψ k).apply_symm_apply x
    rw [h_app] at h_lip
    have h_ge : ρ_lin k ≤ ‖(Ψ k).symm x - y_lin k‖ := by
      have h1 : (1 + ε_conj) * ρ_lin k < (1 + 2 * ε_conj) * ρ_lin k :=
        mul_lt_mul_of_pos_right (by linarith) (hρ_pos k)
      have h2 : (1 + ε_conj) * ρ_lin k < (1 + ε_conj) * ‖(Ψ k).symm x - y_lin k‖ := by
        dsimp only [ρ_box, y] at hx; linarith
      exact le_of_lt ((mul_lt_mul_iff_right₀ (by linarith)).1 h2)
    change Ψ k (h_lin k ((Ψ k).symm x)) = x
    rw [h_lin_supp k _ h_ge, h_app]
  · intro k x
    by_cases hx : x ∈ closedBall (y k) (ρ_box k)
    · have h_lip := hΨ_lip k (h_lin k ((Ψ k).symm x)) ((Ψ k).symm x)
      have h_app : Ψ k ((Ψ k).symm x) = x := (Ψ k).apply_symm_apply x
      rw [h_app] at h_lip
      have h_disp : ‖h_lin k ((Ψ k).symm x) - (Ψ k).symm x‖ ≤ η_ctrl * ρ_lin k := by
        by_cases hw : ‖(Ψ k).symm x - y_lin k‖ < ρ_lin k
        · let x_bd : E := y_lin k + ρ_lin k • e_unit
          have h_bd : h_lin k x_bd = x_bd := h_lin_supp k x_bd (by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos k), he_norm,
              mul_one])
          have h1 : ContDiff ℝ ∞ (h_lin k) := by rw [hh_def k]; exact radialPush_contDiff _ _ _
          have hdiff : ∀ z : E, DifferentiableAt ℝ (fun u ↦ h_lin k u - u) z := fun z ↦
            ((h1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero z).sub
              differentiableAt_id
          have h_mv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
            (fun z _ ↦ by
              have h1d := (h1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero z
              have hfd : fderiv ℝ (fun u : E ↦ h_lin k u - u) z =
                  fderiv ℝ (h_lin k) z - ContinuousLinearMap.id ℝ E :=
                (h1d.hasFDerivAt.sub (hasFDerivAt_id z)).fderiv
              rw [hfd]
              exact h_lin_fd k z)
            (mem_univ x_bd) (mem_univ ((Ψ k).symm x))
          have h_zero : h_lin k x_bd - x_bd = 0 := sub_eq_zero.2 h_bd
          rw [h_zero, sub_zero] at h_mv
          have h_dist : ‖(Ψ k).symm x - x_bd‖ ≤ 2 * ρ_lin k := by
            have heq : (Ψ k).symm x - x_bd = ((Ψ k).symm x - y_lin k) - ρ_lin k • e_unit := by
              simp [x_bd]; abel
            rw [heq]
            calc ‖((Ψ k).symm x - y_lin k) - ρ_lin k • e_unit‖
                ≤ ‖(Ψ k).symm x - y_lin k‖ + ‖ρ_lin k • e_unit‖ := norm_sub_le _ _
              _ ≤ ρ_lin k + ρ_lin k := by
                  gcongr
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos k), he_norm, mul_one]
              _ = 2 * ρ_lin k := by ring
          exact (h_mv.trans (mul_le_mul_of_nonneg_left h_dist hη_lift_pos.le)).trans (by linarith)
        · rw [h_lin_supp k _ (not_lt.1 hw), sub_self, norm_zero]
          exact mul_nonneg hη_pos.le (hρ_pos k).le
      change ‖Ψ k (h_lin k ((Ψ k).symm x)) - x‖ ≤ 2 * ρ_box k
      have h_mul : (1 + ε_conj) * (η_ctrl * ρ_lin k) ≤ 2 * ρ_box k := by
        have h1a : 1 + ε_conj ≤ 2 := by linarith [hε_conj_le_200]
        have h1b : η_ctrl ≤ 1 + 2 * ε_conj := by linarith [hη_le, hε_conj_pos]
        have h1 : (1 + ε_conj) * η_ctrl ≤ 2 * (1 + 2 * ε_conj) :=
          mul_le_mul h1a h1b hη_pos.le zero_le_two
        calc (1 + ε_conj) * (η_ctrl * ρ_lin k)
            = ((1 + ε_conj) * η_ctrl) * ρ_lin k := by ring
          _ ≤ (2 * (1 + 2 * ε_conj)) * ρ_lin k :=
              mul_le_mul_of_nonneg_right h1 (hρ_pos k).le
          _ = 2 * ρ_box k := by dsimp only [ρ_box]; ring
      exact h_lip.trans ((mul_le_mul_of_nonneg_left h_disp
        (add_nonneg zero_le_one hε_conj_pos.le)).trans h_mul)
    · have hx' : h k x = x := by
        rw [mem_closedBall, dist_eq_norm, not_le] at hx
        have h_lip := hΨ_lip k ((Ψ k).symm x) (y_lin k)
        have h_app : Ψ k ((Ψ k).symm x) = x := (Ψ k).apply_symm_apply x
        rw [h_app] at h_lip
        have h_ge : ρ_lin k ≤ ‖(Ψ k).symm x - y_lin k‖ := by
          have h1 : (1 + ε_conj) * ρ_lin k < (1 + 2 * ε_conj) * ρ_lin k :=
            mul_lt_mul_of_pos_right
              (add_lt_add_of_le_of_lt le_rfl (lt_two_mul_self hε_conj_pos)) (hρ_pos k)
          have h2 : (1 + ε_conj) * ρ_lin k < (1 + ε_conj) * ‖(Ψ k).symm x - y_lin k‖ :=
            h1.trans ((show ρ_box k < ‖x - y k‖ from hx).trans_le h_lip)
          exact le_of_lt ((mul_lt_mul_iff_right₀ (add_pos zero_lt_one hε_conj_pos)).1 h2)
        change Ψ k (h_lin k ((Ψ k).symm x)) = x
        rw [h_lin_supp k _ h_ge, h_app]
      rw [hx', sub_self, norm_zero]
      exact mul_nonneg zero_le_two (mul_pos (add_pos zero_lt_one (mul_pos zero_lt_two hε_conj_pos))
        (hρ_pos k)).le
  · intro k x hx
    have h_L_w : ‖(T.trans (prefixCLE A k)).symm ((Ψ k).symm x) - T.symm c‖ ≤
        (4 / 5 : ℝ) * r :=
      pullback_ball_containment_aux (hρ_pos k) hr_pos hε_conj_pos hε_conj_le_200 (hΨ_inv_lip k)
        ((Ψ k).symm_apply_apply (y_lin k))
        (fun w hw ↦ by
          have h1 := h_lin_ball k w hw
          rwa [hc_symm, hr_symm] at h1)
        hx
    have hw_mem_rcut : ‖(Ψ k).symm x‖ ≤ r_cut k / 2 := by
      apply h_small_of_L k ((Ψ k).symm x)
      have htri : ‖(T.trans (prefixCLE A k)).symm ((Ψ k).symm x)‖ ≤
          ‖(T.trans (prefixCLE A k)).symm ((Ψ k).symm x) - T.symm c‖ + ‖T.symm c‖ := by
        have := norm_add_le ((T.trans (prefixCLE A k)).symm ((Ψ k).symm x) - T.symm c) (T.symm c)
        simpa using this
      refine htri.trans ?_
      calc ‖(T.trans (prefixCLE A k)).symm ((Ψ k).symm x) - T.symm c‖ + ‖T.symm c‖
          ≤ (4 / 5 : ℝ) * r + R_ret := add_le_add h_L_w hc_lt.le
        _ ≤ (4 / 5 : ℝ) * (2 * R_ret) + R_ret :=
            add_le_add (mul_le_mul_of_nonneg_left hr_le_2R (by norm_num)) le_rfl
        _ ≤ 3 * R_ret := by
            rw [show (4 / 5 : ℝ) * (2 * R_ret) + R_ret = (13 / 5 : ℝ) * R_ret by ring]
            exact mul_le_mul_of_nonneg_right (by norm_num) hR_ret.le
    let a : E := (prefixCLE A k).symm ((Ψ k).symm x)
    refine ⟨a, ?_, ?_⟩
    · have h1 := hΨ_eq k ((Ψ k).symm x) (mem_closedBall_zero_iff.2 hw_mem_rcut)
      have h2 : Ψ k ((Ψ k).symm x) = x := (Ψ k).apply_symm_apply x
      rw [← h2, h1]
    · have ha_eq : T.symm a = (T.trans (prefixCLE A k)).symm ((Ψ k).symm x) := by simp [a]
      dsimp only [c, r] at h_L_w
      rw [map_sub, ha_eq]
      exact h_L_w

/-- **Nonlinear Pugh closing maps**: given `d ≥ 1` (`E := EuclideanSpace ℝ (Fin d)`),
`η_ctrl ∈ (0, 1/4]`, `N = pughStepCount d (η_ctrl / 2)`, smooth local section transitions
`P_tr : Fin N → E → E` on `ball 0 R_P` with `P_tr k 0 = 0` and `HasFDerivAt (P_tr k) (A k) 0`,
there exist a balanced automorphism `T : E ≃L[ℝ] E` and a small cutoff radius `R_dom > 0` such
that for any `R_ret ∈ (0, R_dom]` and any `p, q ∈ E` with `0 < ‖T.symm (q - p)‖`,
`‖T.symm p‖ < R_ret`, `‖T.symm q‖ < R_ret`:
there exist smooth global radial-conjugated pushes `h : Fin (N + 1) → E → E`, intermediate
section points `y : Fin (N + 1) → E`, and radii `ρ_box : Fin (N + 1) → ℝ` transporting `q` to
`F_last p` with `‖Dh k - id‖ ≤ η_ctrl`, support inside `closedBall (y k) (ρ_box k)`, and
pullback containment inside `ball_T(c, (4/5) r)`. -/
theorem exists_nonlinear_pugh_closing_maps
    {d : ℕ} [NeZero d] {η_ctrl : ℝ} (hη_pos : 0 < η_ctrl) (hη_le : η_ctrl ≤ 1 / 4)
    (P_tr : Fin (pughStepCount d (η_ctrl / 2)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Fin (pughStepCount d (η_ctrl / 2)) →
      EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {R_P : ℝ} (hR_P : 0 < R_P)
    (hP_cd : ∀ k, ContDiffOn ℝ ∞ (P_tr k) (ball (0 : EuclideanSpace ℝ (Fin d)) R_P))
    (hP_zero : ∀ k, P_tr k 0 = 0)
    (hP_deriv : ∀ k, HasFDerivAt (P_tr k) (A k : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d)) 0) :
    let E := EuclideanSpace ℝ (Fin d)
    let N := pughStepCount d (η_ctrl / 2)
    let F_map : Fin (N + 1) → E → E := Fin.induction id (fun k f ↦ P_tr k ∘ f)
    ∃ (T : E ≃L[ℝ] E) (R_dom C_ρ : ℝ),
      0 < R_dom ∧ 0 < C_ρ ∧
      ∀ {R_ret : ℝ}, 0 < R_ret → R_ret ≤ R_dom →
      ∀ (p q : E),
        0 < ‖T.symm (q - p)‖ →
        ‖T.symm p‖ < R_ret →
        ‖T.symm q‖ < R_ret →
        ∃ (y : Fin (N + 1) → E) (ρ_box : Fin (N + 1) → ℝ)
          (h : Fin (N + 1) → E → E),
          y 0 = q ∧
          (∀ k : Fin N, P_tr k (h k.castSucc (y k.castSucc)) = y k.succ) ∧
          h (Fin.last N) (y (Fin.last N)) = F_map (Fin.last N) p ∧
          (∀ k, 0 < ρ_box k) ∧
          (∀ k, ρ_box k ≤ C_ρ * R_ret) ∧
          (∀ k, ContDiff ℝ ∞ (h k)) ∧
          (∀ k x, ‖fderiv ℝ (h k) x - ContinuousLinearMap.id ℝ E‖ ≤ η_ctrl) ∧
          (∀ k, Function.Bijective (h k)) ∧
          (∀ k x, x ∉ closedBall (y k) (ρ_box k) → h k x = x) ∧
          (∀ k x, ‖h k x - x‖ ≤ 2 * ρ_box k) ∧
          (∀ k x, x ∈ closedBall (y k) (ρ_box k) →
            ∃ a : E, F_map k a = x ∧
              ‖T.symm (a - (1 / 2 : ℝ) • (p + q))‖ ≤
                (4 / 5 : ℝ) * ‖T.symm (q - p)‖) := by
  intro E N F_map
  have hη_lift_pos : 0 < η_ctrl / 2 := half_pos hη_pos
  obtain ⟨T, hT_lift⟩ := exists_pugh_linear_lift_near_pair (d := d) hη_lift_pos A
  have hF_prop : ∀ k : Fin (N + 1), ∃ R_k > (0 : ℝ),
      ContDiffOn ℝ ∞ (F_map k) (ball (0 : E) R_k) ∧
      F_map k 0 = 0 ∧
      HasFDerivAt (F_map k) (prefixCLE A k : E →L[ℝ] E) 0 := by
    intro k
    induction k using Fin.induction with
    | zero =>
      refine ⟨R_P, hR_P, contDiffOn_id, rfl, ?_⟩
      change HasFDerivAt id (prefixCLE A 0 : E →L[ℝ] E) 0
      rw [prefixCLE_zero]
      exact hasFDerivAt_id 0
    | succ k ih =>
      obtain ⟨R_k, hR_k, hF_cd, hF_zero, hF_deriv⟩ := ih
      have hF_cont : ContinuousAt (F_map k.castSucc) 0 := hF_deriv.continuousAt
      obtain ⟨r_k, hr_k, hr_sub⟩ := Metric.continuousAt_iff.1 hF_cont R_P hR_P
      let R_next : ℝ := min R_k r_k
      have hR_next : 0 < R_next := lt_min hR_k hr_k
      refine ⟨R_next, hR_next, ?_, ?_, ?_⟩
      · have h_sub_Rk : ball (0 : E) R_next ⊆ ball (0 : E) R_k :=
          ball_subset_ball (min_le_left _ _)
        have h_maps : MapsTo (F_map k.castSucc) (ball (0 : E) R_next) (ball (0 : E) R_P) :=
          fun x hx ↦ by
            have hx' : dist x 0 < r_k := (mem_ball.1 hx).trans_le (min_le_right _ _)
            simpa [hF_zero] using hr_sub hx'
        change ContDiffOn ℝ ∞ (P_tr k ∘ F_map k.castSucc) (ball 0 R_next)
        exact (hP_cd k).comp (hF_cd.mono h_sub_Rk) h_maps
      · change P_tr k (F_map k.castSucc 0) = 0
        rw [hF_zero, hP_zero]
      · have hP_d0 : HasFDerivAt (P_tr k) (A k : E →L[ℝ] E) (F_map k.castSucc 0) := by
          rw [hF_zero]; exact hP_deriv k
        have hcomp := hP_d0.comp 0 hF_deriv
        have heq : ((A k : E →L[ℝ] E).comp (prefixCLE A k.castSucc : E →L[ℝ] E)) =
            (prefixCLE A k.succ : E →L[ℝ] E) :=
          ContinuousLinearMap.ext fun z ↦ by simp [prefixCLE_succ]
        rw [heq] at hcomp
        exact hcomp
  choose R_F hR_F hF_cd hF_zero hF_deriv using hF_prop
  let ε_conj : ℝ := min (1 / 200 : ℝ) (η_ctrl / 20)
  have hε_conj_pos : 0 < ε_conj := lt_min (by norm_num) (by linarith)
  have hε_conj_le_14 : ε_conj ≤ 1 / 4 := (min_le_left _ _).trans (by norm_num)
  have hε_conj_le_200 : ε_conj ≤ 1 / 200 := min_le_left _ _
  have hε_conj_le_eta : ε_conj ≤ η_ctrl / 20 := min_le_right _ _
  have hΦ_nl_prop : ∀ k : Fin (N + 1), ∃ (r_cut : ℝ) (Ψ : E ≃ E),
      0 < r_cut ∧ r_cut ≤ R_F k / 2 ∧
      ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψ.symm ∧
      Ψ 0 = 0 ∧
      (∀ x ∈ closedBall (0 : E) (r_cut / 2), Ψ x = F_map k ((prefixCLE A k).symm x)) ∧
      (∀ x : E, ‖fderiv ℝ Ψ x - ContinuousLinearMap.id ℝ E‖ ≤ ε_conj) ∧
      (∀ y : E, ‖fderiv ℝ Ψ.symm y - ContinuousLinearMap.id ℝ E‖ ≤ 2 * ε_conj) ∧
      (∀ x y : E, ‖Ψ.symm x - Ψ.symm y‖ ≤ (1 + 2 * ε_conj) * ‖x - y‖) := fun k ↦ by
    let Φ_nl : E → E := fun x ↦ F_map k ((prefixCLE A k).symm x)
    let L_inv : E →L[ℝ] E := ((prefixCLE A k).symm : E →L[ℝ] E)
    have hL_norm_pos : 0 < ‖L_inv‖ + 1 := by positivity
    let R_nl : ℝ := R_F k / (‖L_inv‖ + 1)
    have hR_nl : 0 < R_nl := div_pos (hR_F k) hL_norm_pos
    have hΦ_cd : ContDiffOn ℝ ∞ Φ_nl (ball (0 : E) R_nl) := by
      have h_maps : MapsTo (fun x : E ↦ (prefixCLE A k).symm x)
          (ball (0 : E) R_nl) (ball (0 : E) (R_F k)) := fun x hx ↦ by
        rw [mem_ball, dist_zero_right] at hx ⊢
        calc ‖L_inv x‖ ≤ ‖L_inv‖ * ‖x‖ := L_inv.le_opNorm x
          _ ≤ (‖L_inv‖ + 1) * ‖x‖ := by nlinarith [norm_nonneg x]
          _ < (‖L_inv‖ + 1) * R_nl := mul_lt_mul_of_pos_left hx hL_norm_pos
          _ = R_F k := by dsimp [R_nl]; field_simp [hL_norm_pos.ne']
      exact (hF_cd k).comp ((prefixCLE A k).symm : E →L[ℝ] E).contDiff.contDiffOn h_maps
    have hΦ_zero : Φ_nl 0 = 0 := by simp [Φ_nl, hF_zero]
    have hΦ_deriv : HasFDerivAt Φ_nl (ContinuousLinearMap.id ℝ E) 0 := by
      have hF_d0 : HasFDerivAt (F_map k) (prefixCLE A k : E →L[ℝ] E)
          ((prefixCLE A k).symm (0 : E)) := by
        simpa only [map_zero] using hF_deriv k
      have hc := hF_d0.comp 0 ((prefixCLE A k).symm : E →L[ℝ] E).hasFDerivAt
      have heq : ((prefixCLE A k : E →L[ℝ] E).comp ((prefixCLE A k).symm : E →L[ℝ] E)) =
          ContinuousLinearMap.id ℝ E :=
        ContinuousLinearMap.ext fun z ↦ (prefixCLE A k).apply_symm_apply z
      rw [heq] at hc
      exact hc
    obtain ⟨r_cut, Ψ, hr_pos, hr_le, hΨ_cd, hΨ_inv_cd, hΨ0, hΨ_eq, _, hΨ_d, hΨ_inv_d,
      hΨ_inv_lip⟩ := exists_bumpTruncated_conj_of_fderiv_eq_id hR_nl hΦ_cd hΦ_zero hΦ_deriv
        hε_conj_pos hε_conj_le_14
    refine ⟨r_cut, Ψ, hr_pos, hr_le.trans ?_, hΨ_cd, hΨ_inv_cd, hΨ0, hΨ_eq, hΨ_d,
      hΨ_inv_d, hΨ_inv_lip⟩
    have h1 : R_nl ≤ R_F k := div_le_self (hR_F k).le (by linarith [norm_nonneg L_inv])
    linarith
  choose r_cut Ψ hr_cut_pos _ hΨ_cd hΨ_inv_cd hΨ_zero hΨ_eq hΨ_d hΨ_inv_d hΨ_inv_lip
    using hΦ_nl_prop
  let M_pref : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty
    (fun k : Fin (N + 1) ↦ ‖(prefixCLE A k : E →L[ℝ] E)‖ * ‖(T : E →L[ℝ] E)‖)
  have hM_pref_pos : 0 < M_pref := by
    have : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (N + 1) ↦
        ‖(prefixCLE A k : E →L[ℝ] E)‖ * ‖(T : E →L[ℝ] E)‖) :=
      Finset.le_sup'_of_le _ (Finset.mem_univ 0) (by positivity)
    linarith
  let M_inv_A : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty
    (fun k : Fin (N + 1) ↦ ‖(T.trans (prefixCLE A k) : E →L[ℝ] E)‖)
  have hM_inv_pos : 0 < M_inv_A := by
    have : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin (N + 1) ↦ ‖(T.trans (prefixCLE A k) : E →L[ℝ] E)‖) :=
      Finset.le_sup'_of_le _ (Finset.mem_univ 0) (norm_nonneg _)
    linarith
  let r_cut_min : ℝ := Finset.univ.inf' Finset.univ_nonempty r_cut
  have hr_cut_min_pos : 0 < r_cut_min := (Finset.lt_inf'_iff Finset.univ_nonempty).2
    fun k _ ↦ hr_cut_pos k
  let C_ρ : ℝ := 7 * M_inv_A * (1 + 2 * ε_conj)
  have hC_ρ_pos : 0 < C_ρ := by positivity
  let R_dom : ℝ := r_cut_min / (8 * M_pref)
  have hR_dom_pos : 0 < R_dom := by positivity
  refine ⟨T, R_dom, C_ρ, hR_dom_pos, hC_ρ_pos,
    fun {R_ret} hR_ret hR_le p q hr_pos hp hq ↦ ?_⟩
  exact exists_nonlinear_pugh_closing_maps_body hη_pos hη_le hε_conj_pos
    hε_conj_le_200 hε_conj_le_eta P_tr A F_map (Fin.induction_zero _ _)
    (fun k ↦ Fin.induction_succ _ _ k) T hT_lift r_cut Ψ hΨ_cd hΨ_inv_cd hΨ_eq hΨ_d
    hΨ_inv_d hΨ_inv_lip hM_pref_pos hM_inv_pos
    (fun k ↦ by
      have hs := Finset.le_sup'
        (fun j : Fin (N + 1) ↦ ‖(prefixCLE A j : E →L[ℝ] E)‖ * ‖(T : E →L[ℝ] E)‖)
        (Finset.mem_univ k)
      dsimp [M_pref]; linarith)
    (fun k ↦ by
      have hs := Finset.le_sup' (fun j : Fin (N + 1) ↦
        ‖(T.trans (prefixCLE A j) : E →L[ℝ] E)‖) (Finset.mem_univ k)
      dsimp [M_inv_A]; linarith)
    hr_cut_min_pos (fun k ↦ Finset.inf'_le r_cut (Finset.mem_univ k)) rfl rfl hR_ret hR_le p q
    hr_pos hp hq
end NonlinearLift

end Dynamics.ClosingLemma
