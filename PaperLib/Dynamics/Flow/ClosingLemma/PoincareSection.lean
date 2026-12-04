/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.ClosingLemma.PoincareTools
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Poincaré Cross-Sections, Short-Return Exclusion, and Nonwandering Return Hits

This module provides the manifold Poincaré section machinery for Pugh's $C^1$ closing lemma:

1. `Dynamics.ClosingLemma.IsNonwandering` (with `_def` and `_iff` APIs) for continuous-time flows.
2. `Dynamics.ClosingLemma.exists_nhds_no_short_return` and
   `Dynamics.ClosingLemma.fderiv_flow_orbit_ne_zero` for nonperiodic orbits.
3. `Dynamics.ClosingLemma.exists_poincare_section_transitions`: constructs smooth local section
   transition maps `P_tr : Fin N → E_perp → E_perp`, flow-time shifts `σ_raw`, invertible
   linearizations `A : Fin N → E_perp ≃L[ℝ] E_perp`, and exact orbit-time identities along
   a chain of flowboxes.
4. `Dynamics.ClosingLemma.exists_poincare_return_hits`: extracts a finite ordered sequence of
   Poincaré return times and section coordinates from `IsNonwandering φ p` with pairwise time
   separation `> T_sep`.

## Main declarations

* `Dynamics.ClosingLemma.IsNonwandering`, `Dynamics.ClosingLemma.isNonwandering_def`,
  `Dynamics.ClosingLemma.isNonwandering_iff`.
* `Dynamics.ClosingLemma.exists_nhds_no_short_return`,
  `Dynamics.ClosingLemma.fderiv_flow_orbit_ne_zero`.
* `Dynamics.ClosingLemma.exists_poincare_section_transitions`,
  `Dynamics.ClosingLemma.exists_poincare_return_hits`.
-/

@[expose] public section

noncomputable section

open Metric Set Function Filter ContinuousLinearMap
open scoped Manifold Topology ContDiff

namespace Dynamics.ClosingLemma

/-! ### 1. Nonwandering points for continuous-time flows -/

section Nonwandering

/-- A point `p : X` is **nonwandering** for a flow `φ : ℝ → X → X` if every neighborhood
`U` of `p` returns to itself at arbitrarily large times `t ≥ T`:
`∃ x ∈ U, ∃ t ≥ T, φ t x ∈ U`. -/
def IsNonwandering {X : Type*} [TopologicalSpace X] (φ : ℝ → X → X) (p : X) : Prop :=
  ∀ U ∈ 𝓝 p, ∀ T : ℝ, ∃ x ∈ U, ∃ t ≥ T, φ t x ∈ U

lemma isNonwandering_def {X : Type*} [TopologicalSpace X] (φ : ℝ → X → X) (p : X) :
    IsNonwandering φ p ↔
      ∀ U ∈ 𝓝 p, ∀ T : ℝ, ∃ x ∈ U, ∃ t ≥ T, φ t x ∈ U := Iff.rfl

lemma isNonwandering_iff {X : Type*} [TopologicalSpace X] {φ : ℝ → X → X} {p : X} :
    IsNonwandering φ p ↔
      ∀ U, IsOpen U → p ∈ U → ∀ T : ℝ, ∃ x ∈ U, ∃ t ≥ T, φ t x ∈ U := by
  refine ⟨fun h U hUo hpU T ↦ h U (hUo.mem_nhds hpU) T, fun h U hU T ↦ ?_⟩
  obtain ⟨V, hVU, hVo, hpV⟩ := mem_nhds_iff.1 hU
  obtain ⟨x, hxV, t, ht, htx⟩ := h V hVo hpV T
  exact ⟨x, hVU hxV, t, ht, hVU htx⟩

end Nonwandering

/-! ### 2. Short-return exclusion and nonvanishing along nonperiodic orbits -/

section ShortReturn

/-- On a Hausdorff space, a nonperiodic point `p` of a continuous flow `φ` admits an open
neighborhood `W` having no returns to `W` during any compact positive time interval `[a, b]`. -/
theorem exists_nhds_no_short_return
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (φ : Flow ℝ M) {p : M} (hnonper : ∀ t > (0 : ℝ), φ t p ≠ p)
    {a b : ℝ} (ha : 0 < a) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∀ t ∈ Icc a b, ∀ x ∈ W, φ t x ∉ W := by
  have hφ_cont : Continuous (fun q : ℝ × M ↦ φ q.1 q.2) :=
    φ.continuous continuous_fst continuous_snd
  have h_loc : ∀ t : Icc a b, ∃ (I_t : Set ℝ) (W_t V_t : Set M),
      IsOpen I_t ∧ IsOpen W_t ∧ IsOpen V_t ∧ (t : ℝ) ∈ I_t ∧ p ∈ W_t ∧
      Disjoint W_t V_t ∧ MapsTo (fun q : ℝ × M ↦ φ q.1 q.2) (I_t ×ˢ W_t) V_t := by
    intro t
    have hne : φ (t : ℝ) p ≠ p := hnonper (t : ℝ) (lt_of_lt_of_le ha t.2.1)
    obtain ⟨V_t, W_t0, hV_open, hW0_open, hpt, hp0, hdisj⟩ := t2_separation hne
    have h_open : IsOpen ((fun q : ℝ × M ↦ φ q.1 q.2) ⁻¹' V_t) := hV_open.preimage hφ_cont
    have h_mem : ((t : ℝ), p) ∈ (fun q : ℝ × M ↦ φ q.1 q.2) ⁻¹' V_t := hpt
    rw [isOpen_prod_iff] at h_open
    obtain ⟨I_t, W_t1, hI_open, hW1_open, htI, hpW1, hprod⟩ := h_open (t : ℝ) p h_mem
    refine ⟨I_t, W_t0 ∩ W_t1, V_t, hI_open, hW0_open.inter hW1_open, hV_open, htI,
      ⟨hp0, hpW1⟩, hdisj.symm.mono_left inter_subset_left,
      fun q hq ↦ hprod ⟨hq.1, hq.2.2⟩⟩
  choose I_pt W_pt V_pt hI_open hW_open _ htI hpW hdisj hmaps using h_loc
  obtain ⟨t_fin, ht_cov⟩ := (isCompact_Icc (a := a) (b := b)).elim_finite_subcover
    (fun t : Icc a b ↦ I_pt t) hI_open
    fun t ht ↦ mem_iUnion.2 ⟨⟨t, ht⟩, htI ⟨t, ht⟩⟩
  let W : Set M := ⋂ s ∈ t_fin, W_pt s
  have hW_open : IsOpen W := isOpen_biInter_finset fun s _ ↦ hW_open s
  have hpW_mem : p ∈ W := mem_iInter₂.2 fun s _ ↦ hpW s
  refine ⟨W, hW_open, hpW_mem, fun t ht x hx hx_ret ↦ ?_⟩
  obtain ⟨s, hs_mem, hts⟩ := mem_iUnion₂.1 (ht_cov ht)
  have hx_Ws : x ∈ W_pt s := (mem_iInter₂.1 hx) s hs_mem
  have hret_Ws : φ t x ∈ W_pt s := (mem_iInter₂.1 hx_ret) s hs_mem
  have hret_Vs : φ t x ∈ V_pt s :=
    hmaps s (show (t, x) ∈ I_pt s ×ˢ W_pt s from ⟨hts, hx_Ws⟩)
  exact (hdisj s).notMem_of_mem_left hret_Ws hret_Vs

/-- Along a nonperiodic orbit of a complete $C^\infty$ vector field `f`, `f (φ t p) ≠ 0` for all
`t : ℝ`. -/
theorem fderiv_flow_orbit_ne_zero
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [BoundarylessManifold I M]
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, f x⟩ : TangentBundle I M)))
    (hfc : TauCeti.IsCompleteVectorField f)
    {p : M} (hnonper : ∀ t > (0 : ℝ),
      TauCeti.globalFlow f
        (hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hfc t p ≠ p)
    (t : ℝ) :
    f (TauCeti.globalFlow f
      (hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hfc t p) ≠ 0 :=
  fun hzero ↦ by
    have h1inf : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
    have : IsManifold I 1 M := IsManifold.of_le h1inf
    let φ := TauCeti.globalFlow f (hf.of_le h1inf) hfc
    have hconst : IsMIntegralCurve (fun _ : ℝ ↦ φ t p) f := isMIntegralCurve_const hzero
    have heq1 : φ 1 (φ t p) = φ t p := by
      rw [TauCeti.globalFlow_apply]
      exact (hconst.isMIntegralCurveOn (Ioo (-1) 2)).eqOn_maximalIntegralCurve (hf.of_le h1inf)
        (by norm_num) rfl (by norm_num : (1 : ℝ) ∈ Ioo (-1) 2)
    have h1 : φ 1 p = p := by
      rw [← Flow.map_add, add_comm] at heq1
      have h_back := congrArg (φ (-t)) heq1
      rw [← Flow.map_add, ← Flow.map_add] at h_back
      simpa [add_assoc] using h_back
    exact hnonper 1 one_pos h1

end ShortReturn

/-! ### 3. Local Poincaré section transitions and flow-time identities -/

section SectionTransitions

/-- Given a chain of `N + 1` straightened $C^\infty$ flowboxes `Φ : Fin (N + 1) → ...` linked at
the base orbit (`Φ k.castSucc (τ_box, 0) = Φ k.succ (0, 0)`), constructs smooth local Poincaré
section transitions `P_tr : Fin N → E_perp → E_perp` on `ball 0 R_P`, time-shift maps `σ_raw`,
invertible linearizations `A : Fin N → E_perp ≃L[ℝ] E_perp`, and exact orbit-time matching
identities. -/
theorem exists_poincare_section_transitions
    {E_perp E' : Type*} [NormedAddCommGroup E_perp] [NormedSpace ℝ E_perp]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (φ : Flow ℝ M) {N : ℕ} {τ_box : ℝ} (hτ_box : 0 < τ_box)
    (Φ : Fin (N + 1) → OpenPartialHomeomorph (ℝ × E_perp) M)
    (R_box : Fin (N + 1) → ℝ) (hR_box : ∀ k, 0 < R_box k)
    (hΦ_src : ∀ k,
      (Φ k).source = Ioo (-τ_box / 8) (9 * τ_box / 8) ×ˢ ball (0 : E_perp) (R_box k))
    (hΦ_cd : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × E_perp) I ∞ (Φ k) (Φ k).source)
    (hΦ_inv : ∀ k, ContMDiffOn I 𝓘(ℝ, ℝ × E_perp) ∞ (Φ k).symm (Φ k).target)
    (hΦ_flow : ∀ k, ∀ t ∈ Ioo (-τ_box / 8) (9 * τ_box / 8),
      ∀ y ∈ ball (0 : E_perp) (R_box k), Φ k (t, y) = φ t (Φ k (0, y)))
    (hΦ_link : ∀ k : Fin N, Φ k.castSucc (τ_box, (0 : E_perp)) = Φ k.succ (0, (0 : E_perp))) :
    ∃ (P_tr : Fin N → E_perp → E_perp) (σ_raw : Fin N → E_perp → ℝ)
      (A : Fin N → E_perp ≃L[ℝ] E_perp) (R_P : ℝ),
      0 < R_P ∧
      (∀ k : Fin (N + 1), R_P ≤ R_box k) ∧
      (∀ k : Fin N, ContDiffOn ℝ ∞ (P_tr k) (ball (0 : E_perp) R_P)) ∧
      (∀ k : Fin N, P_tr k 0 = 0) ∧
      (∀ k : Fin N, HasFDerivAt (P_tr k) (A k : E_perp →L[ℝ] E_perp) 0) ∧
      (∀ k : Fin N, ContinuousOn (σ_raw k) (ball (0 : E_perp) R_P)) ∧
      (∀ k : Fin N, σ_raw k 0 = 0) ∧
      (∀ k : Fin N, ∀ y ∈ ball (0 : E_perp) R_P,
        |σ_raw k y| < τ_box / (16 * (N + 1 : ℝ))) ∧
      (∀ k : Fin N, ∀ y ∈ ball (0 : E_perp) R_P,
        P_tr k y ∈ ball (0 : E_perp) (R_box k.succ) ∧
        (σ_raw k y, P_tr k y) ∈ (Φ k.succ).source ∧
        Φ k.castSucc (τ_box, y) = Φ k.succ (σ_raw k y, P_tr k y)) := by
  classical
  have h0_in_t : (0 : ℝ) ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) := ⟨by linarith, by linarith⟩
  have hτ_in_t : τ_box ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) := ⟨by linarith, by linarith⟩
  have h0_src : ∀ k : Fin (N + 1), ((0 : ℝ), (0 : E_perp)) ∈ (Φ k).source := fun k ↦ by
    rw [hΦ_src k]; exact ⟨h0_in_t, mem_ball_self (hR_box k)⟩
  have hτ_src : ∀ k : Fin (N + 1), (τ_box, (0 : E_perp)) ∈ (Φ k).source := fun k ↦ by
    rw [hΦ_src k]; exact ⟨hτ_in_t, mem_ball_self (hR_box k)⟩
  let σ_raw : Fin N → E_perp → ℝ := fun k y ↦
    ((Φ k.succ).symm (Φ k.castSucc (τ_box, y))).1
  let P_tr : Fin N → E_perp → E_perp := fun k y ↦
    ((Φ k.succ).symm (Φ k.castSucc (τ_box, y))).2
  let σ_rev : Fin N → E_perp → ℝ := fun k z ↦
    ((Φ k.castSucc).symm (Φ k.succ (0, z))).1 - τ_box
  let P_rev : Fin N → E_perp → E_perp := fun k z ↦
    ((Φ k.castSucc).symm (Φ k.succ (0, z))).2
  have hσ_raw0 : ∀ k : Fin N, σ_raw k 0 = 0 := fun k ↦ by
    dsimp only [σ_raw]
    rw [hΦ_link k, (Φ k.succ).left_inv (h0_src k.succ)]
  have hP_tr0 : ∀ k : Fin N, P_tr k 0 = 0 := fun k ↦ by
    dsimp only [P_tr]
    rw [hΦ_link k, (Φ k.succ).left_inv (h0_src k.succ)]
  have hσ_rev0 : ∀ k : Fin N, σ_rev k 0 = 0 := fun k ↦ by
    dsimp only [σ_rev]
    rw [← hΦ_link k, (Φ k.castSucc).left_inv (hτ_src k.castSucc), sub_self]
  have hP_rev0 : ∀ k : Fin N, P_rev k 0 = 0 := fun k ↦ by
    dsimp only [P_rev]
    rw [← hΦ_link k, (Φ k.castSucc).left_inv (hτ_src k.castSucc)]
  have h_fwd_loc : ∀ k : Fin N, ∃ r₁ > (0 : ℝ), r₁ ≤ R_box k.castSucc ∧
      (∀ y ∈ ball (0 : E_perp) r₁,
        Φ k.castSucc (τ_box, y) ∈ (Φ k.succ).target ∧
        |σ_raw k y| < τ_box / (16 * (N + 1 : ℝ)) ∧
        P_tr k y ∈ ball (0 : E_perp) (R_box k.succ)) ∧
      ContDiffOn ℝ ∞ (fun y : E_perp ↦ (Φ k.succ).symm (Φ k.castSucc (τ_box, y)))
        (ball (0 : E_perp) r₁) := fun k ↦ by
    let g₁ : E_perp → M := fun y ↦ Φ k.castSucc (τ_box, y)
    have hg₁_cd :
        ContMDiffOn 𝓘(ℝ, E_perp) I ∞ g₁ (ball (0 : E_perp) (R_box k.castSucc)) := by
      have h_pair : ContMDiffOn 𝓘(ℝ, E_perp) 𝓘(ℝ, ℝ × E_perp) ∞
          (fun y : E_perp ↦ (τ_box, y)) (ball (0 : E_perp) (R_box k.castSucc)) :=
        (contDiffOn_const.prodMk contDiffOn_id).contMDiffOn
      exact (hΦ_cd k.castSucc).comp h_pair fun y hy ↦ by
        rw [hΦ_src k.castSucc]; exact ⟨hτ_in_t, hy⟩
    have hg₁_cont : ContinuousAt g₁ 0 :=
      (hg₁_cd.continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self (hR_box k.castSucc))))
    have hg₁_0 : g₁ 0 ∈ (Φ k.succ).target := by
      change Φ k.castSucc (τ_box, 0) ∈ (Φ k.succ).target
      rw [hΦ_link k]
      exact (Φ k.succ).map_source (h0_src k.succ)
    have hpre_open : (fun y : E_perp ↦ g₁ y) ⁻¹' (Φ k.succ).target ∈ 𝓝 (0 : E_perp) :=
      hg₁_cont.preimage_mem_nhds ((Φ k.succ).open_target.mem_nhds hg₁_0)
    obtain ⟨r_a, hr_a, hr_a_sub⟩ := Metric.mem_nhds_iff.1 hpre_open
    let r_cd : ℝ := min (R_box k.castSucc) r_a
    have hr_cd : 0 < r_cd := lt_min (hR_box k.castSucc) hr_a
    have hcomp_cd : ContDiffOn ℝ ∞ (fun y : E_perp ↦ (Φ k.succ).symm (g₁ y))
        (ball (0 : E_perp) r_cd) := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (hΦ_inv k.succ).comp (hg₁_cd.mono (ball_subset_ball (min_le_left _ _)))
        fun y hy ↦ hr_a_sub (ball_subset_ball (min_le_right _ _) hy)
    have hcomp_cont : ContinuousAt (fun y : E_perp ↦ (Φ k.succ).symm (g₁ y)) 0 :=
      hcomp_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr_cd))
    have hε_t : (0 : ℝ) < τ_box / (16 * (N + 1 : ℝ)) := by positivity
    have h_s_mem : {y : E_perp | |σ_raw k y| < τ_box / (16 * (N + 1 : ℝ)) ∧
        P_tr k y ∈ ball (0 : E_perp) (R_box k.succ)} ∈ 𝓝 (0 : E_perp) := by
      have h1 : ∀ᶠ y in 𝓝 (0 : E_perp), |σ_raw k y| < τ_box / (16 * (N + 1 : ℝ)) := by
        have hσ_c : ContinuousAt (σ_raw k) 0 := continuous_fst.continuousAt.comp hcomp_cont
        have h_eq : σ_raw k 0 = 0 := hσ_raw0 k
        obtain ⟨δ_s, hδ_s, hδ_sub⟩ :=
          Metric.continuousAt_iff.1 hσ_c (τ_box / (16 * (N + 1 : ℝ))) hε_t
        exact Metric.mem_nhds_iff.2 ⟨δ_s, hδ_s, fun y hy ↦ by
          have hy' : dist (σ_raw k y) (σ_raw k 0) < τ_box / (16 * (N + 1 : ℝ)) := hδ_sub hy
          simpa [h_eq, Real.dist_eq] using hy'⟩
      have h2 : ∀ᶠ y in 𝓝 (0 : E_perp), P_tr k y ∈ ball (0 : E_perp) (R_box k.succ) := by
        have hP_c : ContinuousAt (P_tr k) 0 := continuous_snd.continuousAt.comp hcomp_cont
        exact hP_c.preimage_mem_nhds
          (isOpen_ball.mem_nhds (by rw [hP_tr0 k]; exact mem_ball_self (hR_box k.succ)))
      exact h1.and h2
    obtain ⟨r_b, hr_b, hr_b_sub⟩ := Metric.mem_nhds_iff.1 h_s_mem
    let r₁ : ℝ := min r_cd r_b
    have hr₁ : 0 < r₁ := lt_min hr_cd hr_b
    refine ⟨r₁, hr₁, (min_le_left _ _).trans (min_le_left _ _), fun y hy ↦ ?_,
      hcomp_cd.mono (ball_subset_ball (min_le_left _ _))⟩
    have hy_a : y ∈ ball (0 : E_perp) r_a :=
      ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hy
    have hy_b : y ∈ ball (0 : E_perp) r_b := ball_subset_ball (min_le_right _ _) hy
    exact ⟨hr_a_sub hy_a, (hr_b_sub hy_b).1, (hr_b_sub hy_b).2⟩
  have h_rev_loc : ∀ k : Fin N, ∃ r₂ > (0 : ℝ), r₂ ≤ R_box k.succ ∧
      (∀ z ∈ ball (0 : E_perp) r₂,
        Φ k.succ (0, z) ∈ (Φ k.castSucc).target ∧
        |σ_rev k z| < τ_box / 16 ∧
        P_rev k z ∈ ball (0 : E_perp) (R_box k.castSucc)) ∧
      ContDiffOn ℝ ∞ (fun z : E_perp ↦ (Φ k.castSucc).symm (Φ k.succ (0, z)))
        (ball (0 : E_perp) r₂) := fun k ↦ by
    let g₂ : E_perp → M := fun z ↦ Φ k.succ (0, z)
    have hg₂_cd :
        ContMDiffOn 𝓘(ℝ, E_perp) I ∞ g₂ (ball (0 : E_perp) (R_box k.succ)) := by
      have h_pair : ContMDiffOn 𝓘(ℝ, E_perp) 𝓘(ℝ, ℝ × E_perp) ∞
          (fun z : E_perp ↦ ((0 : ℝ), z)) (ball (0 : E_perp) (R_box k.succ)) :=
        (contDiffOn_const.prodMk contDiffOn_id).contMDiffOn
      exact (hΦ_cd k.succ).comp h_pair fun z hz ↦ by
        rw [hΦ_src k.succ]; exact ⟨h0_in_t, hz⟩
    have hg₂_cont : ContinuousAt g₂ 0 :=
      (hg₂_cd.continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self (hR_box k.succ))))
    have hg₂_0 : g₂ 0 ∈ (Φ k.castSucc).target := by
      change Φ k.succ (0, 0) ∈ (Φ k.castSucc).target
      rw [← hΦ_link k]
      exact (Φ k.castSucc).map_source (hτ_src k.castSucc)
    have hpre_open :
        (fun z : E_perp ↦ g₂ z) ⁻¹' (Φ k.castSucc).target ∈ 𝓝 (0 : E_perp) :=
      hg₂_cont.preimage_mem_nhds ((Φ k.castSucc).open_target.mem_nhds hg₂_0)
    obtain ⟨r_a, hr_a, hr_a_sub⟩ := Metric.mem_nhds_iff.1 hpre_open
    let r_cd : ℝ := min (R_box k.succ) r_a
    have hr_cd : 0 < r_cd := lt_min (hR_box k.succ) hr_a
    have hcomp_cd : ContDiffOn ℝ ∞ (fun z : E_perp ↦ (Φ k.castSucc).symm (g₂ z))
        (ball (0 : E_perp) r_cd) := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (hΦ_inv k.castSucc).comp (hg₂_cd.mono (ball_subset_ball (min_le_left _ _)))
        fun z hz ↦ hr_a_sub (ball_subset_ball (min_le_right _ _) hz)
    have hcomp_cont : ContinuousAt (fun z : E_perp ↦ (Φ k.castSucc).symm (g₂ z)) 0 :=
      hcomp_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr_cd))
    have h_s_mem : {z : E_perp | |σ_rev k z| < τ_box / 16 ∧
        P_rev k z ∈ ball (0 : E_perp) (R_box k.castSucc)} ∈ 𝓝 (0 : E_perp) := by
      have h1 : ∀ᶠ z in 𝓝 (0 : E_perp), |σ_rev k z| < τ_box / 16 := by
        have hσ_c : ContinuousAt (σ_rev k) 0 :=
          (continuous_fst.continuousAt.comp hcomp_cont).sub continuousAt_const
        have h_eq : σ_rev k 0 = 0 := hσ_rev0 k
        obtain ⟨δ_s, hδ_s, hδ_sub⟩ :=
          Metric.continuousAt_iff.1 hσ_c (τ_box / 16) (by positivity)
        exact Metric.mem_nhds_iff.2 ⟨δ_s, hδ_s, fun z hz ↦ by
          have hz' : dist (σ_rev k z) (σ_rev k 0) < τ_box / 16 := hδ_sub hz
          simpa [h_eq, Real.dist_eq] using hz'⟩
      have h2 :
          ∀ᶠ z in 𝓝 (0 : E_perp), P_rev k z ∈ ball (0 : E_perp) (R_box k.castSucc) := by
        have hP_c : ContinuousAt (P_rev k) 0 := continuous_snd.continuousAt.comp hcomp_cont
        exact hP_c.preimage_mem_nhds
          (isOpen_ball.mem_nhds (by rw [hP_rev0 k]; exact mem_ball_self (hR_box k.castSucc)))
      exact h1.and h2
    obtain ⟨r_b, hr_b, hr_b_sub⟩ := Metric.mem_nhds_iff.1 h_s_mem
    let r₂ : ℝ := min r_cd r_b
    have hr₂ : 0 < r₂ := lt_min hr_cd hr_b
    refine ⟨r₂, hr₂, (min_le_left _ _).trans (min_le_left _ _), fun z hz ↦ ?_,
      hcomp_cd.mono (ball_subset_ball (min_le_left _ _))⟩
    have hz_a : z ∈ ball (0 : E_perp) r_a :=
      ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz
    have hz_b : z ∈ ball (0 : E_perp) r_b := ball_subset_ball (min_le_right _ _) hz
    exact ⟨hr_a_sub hz_a, (hr_b_sub hz_b).1, (hr_b_sub hz_b).2⟩
  choose r₁ hr₁_pos hr₁_le h_fwd_ball h_fwd_cd using h_fwd_loc
  choose r₂ hr₂_pos hr₂_le h_rev_ball h_rev_cd using h_rev_loc
  by_cases hN : N = 0
  · subst hN
    let R_P : ℝ := Finset.univ.inf' Finset.univ_nonempty R_box
    have hR_P : 0 < R_P := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun k _ ↦ hR_box k
    refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, R_P, hR_P,
      fun k ↦ Finset.inf'_le R_box (Finset.mem_univ k),
      fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k,
      fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
    have h_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
    have h_shrunk : ∀ k : Fin N, ∃ r_s > (0 : ℝ), r_s ≤ r₁ k ∧ r_s ≤ r₂ k ∧
        (∀ y ∈ ball (0 : E_perp) r_s, P_tr k y ∈ ball (0 : E_perp) (r₂ k)) ∧
        (∀ z ∈ ball (0 : E_perp) r_s, P_rev k z ∈ ball (0 : E_perp) (r₁ k)) := fun k ↦ by
      have hP_tr_cont : ContinuousAt (P_tr k) 0 :=
        continuous_snd.continuousAt.comp
          ((h_fwd_cd k).continuousOn.continuousAt
            (isOpen_ball.mem_nhds (mem_ball_self (hr₁_pos k))))
      have hP_rev_cont : ContinuousAt (P_rev k) 0 :=
        continuous_snd.continuousAt.comp
          ((h_rev_cd k).continuousOn.continuousAt
            (isOpen_ball.mem_nhds (mem_ball_self (hr₂_pos k))))
      have hm1 : P_tr k ⁻¹' ball (0 : E_perp) (r₂ k) ∈ 𝓝 (0 : E_perp) :=
        hP_tr_cont.preimage_mem_nhds
          (isOpen_ball.mem_nhds (by rw [hP_tr0 k]; exact mem_ball_self (hr₂_pos k)))
      have hm2 : P_rev k ⁻¹' ball (0 : E_perp) (r₁ k) ∈ 𝓝 (0 : E_perp) :=
        hP_rev_cont.preimage_mem_nhds
          (isOpen_ball.mem_nhds (by rw [hP_rev0 k]; exact mem_ball_self (hr₁_pos k)))
      obtain ⟨r_a, hr_a, hr_a_sub⟩ := Metric.mem_nhds_iff.1 hm1
      obtain ⟨r_b, hr_b, hr_b_sub⟩ := Metric.mem_nhds_iff.1 hm2
      let r_s : ℝ := min (min (r₁ k) (r₂ k)) (min r_a r_b)
      refine ⟨r_s, lt_min (lt_min (hr₁_pos k) (hr₂_pos k)) (lt_min hr_a hr_b),
        (min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _),
        fun y hy ↦ hr_a_sub (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy),
        fun z hz ↦ hr_b_sub (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz)⟩
    choose r_s hr_s_pos hr_s_1 hr_s_2 hP_tr_maps hP_rev_maps using h_shrunk
    let R_box_min : ℝ := Finset.univ.inf' Finset.univ_nonempty R_box
    let r_s_min : ℝ := Finset.univ.inf' h_ne r_s
    let R_P : ℝ := min R_box_min r_s_min
    have hR_box_min : 0 < R_box_min :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun k _ ↦ hR_box k
    have hr_s_min : 0 < r_s_min :=
      (Finset.lt_inf'_iff h_ne).2 fun k _ ↦ hr_s_pos k
    have hR_P : 0 < R_P := lt_min hR_box_min hr_s_min
    have hR_P_le_box : ∀ k : Fin (N + 1), R_P ≤ R_box k := fun k ↦
      (min_le_left _ _).trans (Finset.inf'_le R_box (Finset.mem_univ k))
    have hR_P_le_rs : ∀ k : Fin N, R_P ≤ r_s k := fun k ↦
      (min_le_right _ _).trans (Finset.inf'_le r_s (Finset.mem_univ k))
    have hP_tr_cd : ∀ k : Fin N, ContDiffOn ℝ ∞ (P_tr k) (ball (0 : E_perp) R_P) := fun k ↦
      contDiffOn_snd.comp
        ((h_fwd_cd k).mono (ball_subset_ball ((hR_P_le_rs k).trans (hr_s_1 k))))
        (mapsTo_univ _ _)
    have hP_rev_cd :
        ∀ k : Fin N, ContDiffOn ℝ ∞ (P_rev k) (ball (0 : E_perp) R_P) := fun k ↦
      contDiffOn_snd.comp
        ((h_rev_cd k).mono (ball_subset_ball ((hR_P_le_rs k).trans (hr_s_2 k))))
        (mapsTo_univ _ _)
    have hσ_cont : ∀ k : Fin N, ContinuousOn (σ_raw k) (ball (0 : E_perp) R_P) := fun k ↦
      continuous_fst.comp_continuousOn ((h_fwd_cd k).continuousOn.mono
        (ball_subset_ball ((hR_P_le_rs k).trans (hr_s_1 k))))
    have h_inv_1 : ∀ k : Fin N, ∀ y ∈ ball (0 : E_perp) R_P, P_rev k (P_tr k y) = y :=
        fun k y hy ↦ by
      have hy1 : y ∈ ball (0 : E_perp) (r₁ k) :=
        ball_subset_ball ((hR_P_le_rs k).trans (hr_s_1 k)) hy
      obtain ⟨htgt, hσ_lt, hP_ball⟩ := h_fwd_ball k y hy1
      have hσ_in : -σ_raw k y ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) := by
        have h1 : (1 : ℝ) ≤ (N + 1 : ℝ) := by linarith
        have h2 : τ_box / (16 * (N + 1 : ℝ)) ≤ τ_box / 16 :=
          div_le_div_of_nonneg_left hτ_box.le (by positivity) (by linarith)
        have h_abs : |σ_raw k y| < τ_box / 16 := hσ_lt.trans_le h2
        rw [abs_lt] at h_abs
        exact ⟨by linarith, by linarith⟩
      have hτσ_in : τ_box - σ_raw k y ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) := by
        have h_abs : |σ_raw k y| < τ_box / 16 :=
          hσ_lt.trans_le (div_le_div_of_nonneg_left hτ_box.le (by positivity) (by linarith))
        rw [abs_lt] at h_abs
        exact ⟨by linarith, by linarith⟩
      have hσ_in_pos : σ_raw k y ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) := by
        have h_abs : |σ_raw k y| < τ_box / 16 :=
          hσ_lt.trans_le (div_le_div_of_nonneg_left hτ_box.le (by positivity) (by linarith))
        rw [abs_lt] at h_abs
        exact ⟨by linarith, by linarith⟩
      have h_src1 : (σ_raw k y, P_tr k y) ∈ (Φ k.succ).source := by
        rw [hΦ_src k.succ]; exact ⟨hσ_in_pos, hP_ball⟩
      have h_eq1 : Φ k.succ (σ_raw k y, P_tr k y) = Φ k.castSucc (τ_box, y) :=
        (Φ k.succ).right_inv htgt
      have hy_box : y ∈ ball (0 : E_perp) (R_box k.castSucc) :=
        ball_subset_ball (hR_P_le_box k.castSucc) hy
      have h_eq2 : Φ k.succ (0, P_tr k y) = Φ k.castSucc (τ_box - σ_raw k y, y) := by
        calc Φ k.succ (0, P_tr k y)
            = φ 0 (Φ k.succ (0, P_tr k y)) := (Flow.map_zero_apply φ _).symm
          _ = φ (-σ_raw k y + σ_raw k y) (Φ k.succ (0, P_tr k y)) := by simp
          _ = φ (-σ_raw k y) (φ (σ_raw k y) (Φ k.succ (0, P_tr k y))) := Flow.map_add _ _ _ _
          _ = φ (-σ_raw k y) (Φ k.succ (σ_raw k y, P_tr k y)) := by
              rw [hΦ_flow k.succ (σ_raw k y) hσ_in_pos (P_tr k y) hP_ball]
          _ = φ (-σ_raw k y) (Φ k.castSucc (τ_box, y)) := by rw [h_eq1]
          _ = φ (-σ_raw k y) (φ τ_box (Φ k.castSucc (0, y))) := by
              rw [hΦ_flow k.castSucc τ_box hτ_in_t y hy_box]
          _ = φ (τ_box - σ_raw k y) (Φ k.castSucc (0, y)) := by
              rw [← Flow.map_add, sub_eq_neg_add]
          _ = Φ k.castSucc (τ_box - σ_raw k y, y) :=
              (hΦ_flow k.castSucc (τ_box - σ_raw k y) hτσ_in y hy_box).symm
      have h_src2 : (τ_box - σ_raw k y, y) ∈ (Φ k.castSucc).source := by
        rw [hΦ_src k.castSucc]; exact ⟨hτσ_in, hy_box⟩
      dsimp only [P_rev]
      rw [h_eq2, (Φ k.castSucc).left_inv h_src2]
    have h_inv_2 : ∀ k : Fin N, ∀ z ∈ ball (0 : E_perp) R_P, P_tr k (P_rev k z) = z :=
        fun k z hz ↦ by
      have hz2 : z ∈ ball (0 : E_perp) (r₂ k) :=
        ball_subset_ball ((hR_P_le_rs k).trans (hr_s_2 k)) hz
      obtain ⟨htgt, hσ_lt, hP_ball⟩ := h_rev_ball k z hz2
      have hτσ_in : τ_box + σ_rev k z ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) := by
        rw [abs_lt] at hσ_lt; exact ⟨by linarith, by linarith⟩
      have hσ_in_neg : -σ_rev k z ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) := by
        rw [abs_lt] at hσ_lt; exact ⟨by linarith, by linarith⟩
      have h_eq1 : Φ k.castSucc (τ_box + σ_rev k z, P_rev k z) = Φ k.succ (0, z) := by
        have h_prod : ((Φ k.castSucc).symm (Φ k.succ (0, z))) =
            (τ_box + σ_rev k z, P_rev k z) := by
          dsimp only [σ_rev, P_rev]; ext <;> simp
        rw [← h_prod]
        exact (Φ k.castSucc).right_inv htgt
      have hz_box : z ∈ ball (0 : E_perp) (R_box k.succ) :=
        ball_subset_ball (hR_P_le_box k.succ) hz
      have h_eq2 : Φ k.castSucc (τ_box, P_rev k z) = Φ k.succ (-σ_rev k z, z) := by
        calc Φ k.castSucc (τ_box, P_rev k z)
            = φ τ_box (Φ k.castSucc (0, P_rev k z)) :=
              hΦ_flow k.castSucc τ_box hτ_in_t (P_rev k z) hP_ball
          _ = φ (-σ_rev k z + (τ_box + σ_rev k z)) (Φ k.castSucc (0, P_rev k z)) := by ring_nf
          _ = φ (-σ_rev k z) (φ (τ_box + σ_rev k z) (Φ k.castSucc (0, P_rev k z))) :=
              Flow.map_add _ _ _ _
          _ = φ (-σ_rev k z) (Φ k.castSucc (τ_box + σ_rev k z, P_rev k z)) := by
              rw [hΦ_flow k.castSucc (τ_box + σ_rev k z) hτσ_in (P_rev k z) hP_ball]
          _ = φ (-σ_rev k z) (Φ k.succ (0, z)) := by rw [h_eq1]
          _ = Φ k.succ (-σ_rev k z, z) :=
              (hΦ_flow k.succ (-σ_rev k z) hσ_in_neg z hz_box).symm
      have h_src2 : (-σ_rev k z, z) ∈ (Φ k.succ).source := by
        rw [hΦ_src k.succ]; exact ⟨hσ_in_neg, hz_box⟩
      dsimp only [P_tr]
      rw [h_eq2, (Φ k.succ).left_inv h_src2]
    have hA_exists : ∀ k : Fin N, ∃ A_k : E_perp ≃L[ℝ] E_perp,
        HasFDerivAt (P_tr k) (A_k : E_perp →L[ℝ] E_perp) 0 := fun k ↦ by
      have h_nhds : ball (0 : E_perp) R_P ∈ 𝓝 (0 : E_perp) :=
        isOpen_ball.mem_nhds (mem_ball_self hR_P)
      have hdiff1 : DifferentiableAt ℝ (P_tr k) 0 :=
        ((hP_tr_cd k).differentiableOn (by simp) 0 (mem_ball_self hR_P)).differentiableAt h_nhds
      have hdiff2 : DifferentiableAt ℝ (P_rev k) 0 :=
        ((hP_rev_cd k).differentiableOn (by simp) 0 (mem_ball_self hR_P)).differentiableAt
          h_nhds
      have hc1 : fderiv ℝ (P_rev k) 0 ∘L fderiv ℝ (P_tr k) 0 =
          ContinuousLinearMap.id ℝ E_perp := by
        have hev : P_rev k ∘ P_tr k =ᶠ[𝓝 (0 : E_perp)] id :=
          Filter.eventually_of_mem h_nhds fun y hy ↦ h_inv_1 k y hy
        have hcomp := (hP_tr0 k ▸ hdiff2.hasFDerivAt).comp 0 hdiff1.hasFDerivAt
        have h_id : HasFDerivAt (P_rev k ∘ P_tr k) (ContinuousLinearMap.id ℝ E_perp) 0 :=
          (hasFDerivAt_id (0 : E_perp)).congr_of_eventuallyEq hev
        have h_eq := hcomp.unique h_id
        rwa [hP_tr0 k] at h_eq
      have hc2 : fderiv ℝ (P_tr k) 0 ∘L fderiv ℝ (P_rev k) 0 =
          ContinuousLinearMap.id ℝ E_perp := by
        have hev : P_tr k ∘ P_rev k =ᶠ[𝓝 (0 : E_perp)] id :=
          Filter.eventually_of_mem h_nhds fun z hz ↦ h_inv_2 k z hz
        have hcomp := (hP_rev0 k ▸ hdiff1.hasFDerivAt).comp 0 hdiff2.hasFDerivAt
        have h_id : HasFDerivAt (P_tr k ∘ P_rev k) (ContinuousLinearMap.id ℝ E_perp) 0 :=
          (hasFDerivAt_id (0 : E_perp)).congr_of_eventuallyEq hev
        have h_eq := hcomp.unique h_id
        rwa [hP_rev0 k] at h_eq
      let A_k : E_perp ≃L[ℝ] E_perp := ContinuousLinearEquiv.equivOfInverse
        (fderiv ℝ (P_tr k) 0) (fderiv ℝ (P_rev k) 0)
        (fun x ↦ congrArg (fun L : E_perp →L[ℝ] E_perp ↦ L x) hc1)
        (fun x ↦ congrArg (fun L : E_perp →L[ℝ] E_perp ↦ L x) hc2)
      exact ⟨A_k, hdiff1.hasFDerivAt⟩
    choose A hA_deriv using hA_exists
    refine ⟨P_tr, σ_raw, A, R_P, hR_P, hR_P_le_box, hP_tr_cd, hP_tr0, hA_deriv,
      hσ_cont, hσ_raw0, fun k y hy ↦ ?_, fun k y hy ↦ ?_⟩
    · exact (h_fwd_ball k y (ball_subset_ball ((hR_P_le_rs k).trans (hr_s_1 k)) hy)).2.1
    · have hy1 : y ∈ ball (0 : E_perp) (r₁ k) :=
        ball_subset_ball ((hR_P_le_rs k).trans (hr_s_1 k)) hy
      obtain ⟨htgt, hσ_lt, hP_ball⟩ := h_fwd_ball k y hy1
      have hσ_in_pos : σ_raw k y ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) := by
        have h1 : (1 : ℝ) ≤ (N + 1 : ℝ) := by linarith
        have h2 : τ_box / (16 * (N + 1 : ℝ)) ≤ τ_box / 16 :=
          div_le_div_of_nonneg_left hτ_box.le (by positivity) (by linarith)
        have h_abs : |σ_raw k y| < τ_box / 16 := hσ_lt.trans_le h2
        rw [abs_lt] at h_abs
        exact ⟨by linarith, by linarith⟩
      refine ⟨hP_ball, ?_, ((Φ k.succ).right_inv htgt).symm⟩
      rw [hΦ_src k.succ]
      exact ⟨hσ_in_pos, hP_ball⟩

/-- Recursive orbit entry time along a sequence of local Poincaré section transitions. -/
def poincareEntryTime {E_perp : Type*} {N : ℕ} (τ_box : ℝ)
    (P_tr : Fin N → E_perp → E_perp) (σ_raw : Fin N → E_perp → ℝ) :
    Fin (N + 1) → E_perp → ℝ :=
  let F_map : Fin (N + 1) → E_perp → E_perp := Fin.induction id (fun k f ↦ P_tr k ∘ f)
  Fin.induction (fun _ ↦ 0) (fun k f a ↦ f a + (τ_box - σ_raw k (F_map k.castSucc a)))

lemma poincareEntryTime_zero {E_perp : Type*} {N : ℕ} (τ_box : ℝ)
    (P_tr : Fin N → E_perp → E_perp) (σ_raw : Fin N → E_perp → ℝ) (a : E_perp) :
    poincareEntryTime τ_box P_tr σ_raw 0 a = 0 := by
  simp [poincareEntryTime]

lemma poincareEntryTime_succ {E_perp : Type*} {N : ℕ} (τ_box : ℝ)
    (P_tr : Fin N → E_perp → E_perp) (σ_raw : Fin N → E_perp → ℝ)
    (k : Fin N) (a : E_perp) :
    poincareEntryTime τ_box P_tr σ_raw k.succ a =
      poincareEntryTime τ_box P_tr σ_raw k.castSucc a +
        (τ_box - σ_raw k (Fin.induction id (fun j f ↦ P_tr j ∘ f) k.castSucc a)) := by
  simp [poincareEntryTime, Fin.induction_succ]

/-- Flow-time identification and drift bound along `F_map` for `poincareEntryTime`. -/
theorem poincareEntryTime_spec
    {E_perp : Type*} [NormedAddCommGroup E_perp]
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
    (hσ_bd : ∀ k : Fin N, ∀ y ∈ ball (0 : E_perp) R_P,
      |σ_raw k y| < τ_box / (16 * (N + 1 : ℝ)))
    (hlink : ∀ k : Fin N, ∀ y ∈ ball (0 : E_perp) R_P,
      P_tr k y ∈ ball (0 : E_perp) (R_box k.succ) ∧
      (σ_raw k y, P_tr k y) ∈ (Φ k.succ).source ∧
      Φ k.castSucc (τ_box, y) = Φ k.succ (σ_raw k y, P_tr k y))
    {a : E_perp}
    (ha : ∀ k : Fin (N + 1),
      Fin.induction id (fun j f ↦ P_tr j ∘ f) k a ∈ ball (0 : E_perp) R_P) :
    ∀ k : Fin (N + 1),
      Φ k (0, Fin.induction id (fun j f ↦ P_tr j ∘ f) k a) =
        φ (poincareEntryTime τ_box P_tr σ_raw k a) (Φ 0 (0, a)) ∧
      |poincareEntryTime τ_box P_tr σ_raw k a - (k : ℝ) * τ_box| ≤
        (k : ℝ) * (τ_box / (16 * (N + 1 : ℝ))) := by
  let F_map : Fin (N + 1) → E_perp → E_perp := Fin.induction id (fun j f ↦ P_tr j ∘ f)
  intro k
  induction k using Fin.induction with
  | zero =>
    rw [poincareEntryTime_zero]
    simp [Flow.map_zero_apply]
  | succ k ih =>
    obtain ⟨ih_eq, ih_bd⟩ := ih
    have hk_mem : F_map k.castSucc a ∈ ball (0 : E_perp) R_P := ha k.castSucc
    have hk_box : F_map k.castSucc a ∈ ball (0 : E_perp) (R_box k.castSucc) :=
      ball_subset_ball (hR_P_le k.castSucc) hk_mem
    obtain ⟨hP_box, hsrc_succ, hΦ_eq⟩ := hlink k (F_map k.castSucc a) hk_mem
    have hσ_in : σ_raw k (F_map k.castSucc a) ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) := by
      rw [hΦ_src k.succ] at hsrc_succ; exact hsrc_succ.1
    have hτ_in : τ_box ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) := ⟨by linarith, by linarith⟩
    have hF_succ :
        Fin.induction id (fun j f ↦ P_tr j ∘ f) k.succ a =
        P_tr k (Fin.induction id (fun j f ↦ P_tr j ∘ f) k.castSucc a) := by
      simp [Fin.induction_succ]
    rw [poincareEntryTime_succ, hF_succ]
    refine ⟨?_, ?_⟩
    · calc Φ k.succ (0, P_tr k (F_map k.castSucc a))
          = φ (-σ_raw k (F_map k.castSucc a) + σ_raw k (F_map k.castSucc a))
              (Φ k.succ (0, P_tr k (F_map k.castSucc a))) := by simp
        _ = φ (-σ_raw k (F_map k.castSucc a))
              (φ (σ_raw k (F_map k.castSucc a)) (Φ k.succ (0, P_tr k (F_map k.castSucc a)))) :=
            Flow.map_add _ _ _ _
        _ = φ (-σ_raw k (F_map k.castSucc a))
              (Φ k.succ (σ_raw k (F_map k.castSucc a), P_tr k (F_map k.castSucc a))) := by
            rw [hΦ_flow k.succ _ hσ_in _ hP_box]
        _ = φ (-σ_raw k (F_map k.castSucc a)) (Φ k.castSucc (τ_box, F_map k.castSucc a)) := by
            rw [hΦ_eq]
        _ = φ (-σ_raw k (F_map k.castSucc a))
              (φ τ_box (Φ k.castSucc (0, F_map k.castSucc a))) := by
            rw [hΦ_flow k.castSucc τ_box hτ_in _ hk_box]
        _ = φ (-σ_raw k (F_map k.castSucc a))
              (φ τ_box (φ (poincareEntryTime τ_box P_tr σ_raw k.castSucc a)
                (Φ 0 (0, a)))) := by
            rw [ih_eq]
        _ = φ (poincareEntryTime τ_box P_tr σ_raw k.castSucc a +
              (τ_box - σ_raw k (F_map k.castSucc a))) (Φ 0 (0, a)) := by
            rw [← Flow.map_add, ← Flow.map_add]; congr 1; ring
    · have hσ_k := hσ_bd k (F_map k.castSucc a) hk_mem
      have h_diff : poincareEntryTime τ_box P_tr σ_raw k.castSucc a +
          (τ_box - σ_raw k (F_map k.castSucc a)) - ((k.succ : ℕ) : ℝ) * τ_box =
          (poincareEntryTime τ_box P_tr σ_raw k.castSucc a -
            ((k.castSucc : ℕ) : ℝ) * τ_box) -
          σ_raw k (F_map k.castSucc a) := by
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        ring
      rw [h_diff]
      calc |poincareEntryTime τ_box P_tr σ_raw k.castSucc a -
              ((k.castSucc : ℕ) : ℝ) * τ_box - σ_raw k (F_map k.castSucc a)|
          ≤ |poincareEntryTime τ_box P_tr σ_raw k.castSucc a -
              ((k.castSucc : ℕ) : ℝ) * τ_box| + |σ_raw k (F_map k.castSucc a)| :=
            abs_sub _ _
        _ ≤ ((k.castSucc : ℕ) : ℝ) * (τ_box / (16 * (N + 1 : ℝ))) +
              τ_box / (16 * (N + 1 : ℝ)) := add_le_add ih_bd hσ_k.le
        _ = ((k.succ : ℕ) : ℝ) * (τ_box / (16 * (N + 1 : ℝ))) := by
            simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
            ring

end SectionTransitions

/-! ### 4. Poincaré return hits from nonwandering -/

section ReturnHits

/-- Extracts a finite ordered sequence of Poincaré return hits `x_nw = φ (t_seq 0) x_nw`, ...,
`φ (t_seq (m - 1)) x_nw` (`m ≥ 2`) inside
`Sigma_big := Φ₀ '' ({0} ×ˢ {z | ‖T.symm z‖ < R_ret})` with adjacent time separation
`> T_sep`,
endpoint norms `≤ R_ret / 100`, and completeness over all hits of `φ · x_nw` in `Sigma_big` on
`[0, T_nw]`. -/
theorem exists_poincare_return_hits
    {E_perp : Type*} [NormedAddCommGroup E_perp] [NormedSpace ℝ E_perp]
    {M : Type*} [TopologicalSpace M]
    (φ : Flow ℝ M) {p : M} (hnw : IsNonwandering φ p)
    {τ_box T_sep : ℝ} (hτ_box : 0 < τ_box) (hT_sep : τ_box / 16 ≤ T_sep)
    {W_ret : Set M}
    (hW_noret : ∀ t ∈ Icc (τ_box / 16) T_sep, ∀ x ∈ W_ret, φ t x ∉ W_ret)
    (Φ₀ : OpenPartialHomeomorph (ℝ × E_perp) M) {R_box₀ : ℝ} (hR_box₀ : 0 < R_box₀)
    (hΦ₀_src : Φ₀.source = Ioo (-τ_box / 8) (9 * τ_box / 8) ×ˢ ball (0 : E_perp) R_box₀)
    (hΦ₀_flow : ∀ t ∈ Ioo (-τ_box / 8) (9 * τ_box / 8),
      ∀ y ∈ ball (0 : E_perp) R_box₀, Φ₀ (t, y) = φ t (Φ₀ (0, y)))
    (hΦ₀_p : Φ₀ (0, (0 : E_perp)) = p)
    (T : E_perp ≃L[ℝ] E_perp) {R_ret : ℝ} (hR_ret : 0 < R_ret)
    (h_dom_sub : ∀ z : E_perp, ‖T.symm z‖ < R_ret →
      z ∈ ball (0 : E_perp) R_box₀ ∧ Φ₀ (0, z) ∈ W_ret) :
    ∃ (x_nw : M) (T_nw : ℝ) (m : ℕ) (hm : 2 ≤ m)
      (t_seq : Fin m → ℝ) (a_seq : Fin m → E_perp),
      0 < T_nw ∧
      StrictMono t_seq ∧
      t_seq ⟨0, by omega⟩ = 0 ∧
      t_seq ⟨m - 1, by omega⟩ = T_nw ∧
      (∀ i : Fin m, t_seq i ∈ Icc 0 T_nw) ∧
      (∀ i j : Fin m, i < j → T_sep < t_seq j - t_seq i) ∧
      (∀ i : Fin m, ‖T.symm (a_seq i)‖ < R_ret ∧ φ (t_seq i) x_nw = Φ₀ (0, a_seq i)) ∧
      ‖T.symm (a_seq ⟨0, by omega⟩)‖ ≤ R_ret / 100 ∧
      ‖T.symm (a_seq ⟨m - 1, by omega⟩)‖ ≤ R_ret / 100 ∧
      (∀ t ∈ Icc 0 T_nw, ∀ z : E_perp, ‖T.symm z‖ < R_ret →
        φ t x_nw = Φ₀ (0, z) → ∃ l : Fin m, t_seq l = t) := by
  classical
  have hT_pos : 0 < T_sep := lt_of_lt_of_le (by positivity) hT_sep
  let r_sec : ℝ := min R_box₀ (R_ret / (101 * (‖(T.symm : E_perp →L[ℝ] E_perp)‖ + 1)))
  have hr_sec_pos : 0 < r_sec := lt_min hR_box₀ (by positivity)
  have hr_sec_norm :
      ∀ z ∈ ball (0 : E_perp) r_sec, ‖T.symm z‖ ≤ R_ret / 100 := fun z hz ↦ by
    rw [mem_ball, dist_zero_right] at hz
    have hz1 : ‖z‖ < R_ret / (101 * (‖(T.symm : E_perp →L[ℝ] E_perp)‖ + 1)) :=
      hz.trans_le (min_le_right _ _)
    have hden_pos : 0 < 101 * (‖(T.symm : E_perp →L[ℝ] E_perp)‖ + 1) := by positivity
    calc ‖T.symm z‖ ≤ ‖(T.symm : E_perp →L[ℝ] E_perp)‖ * ‖z‖ :=
          (T.symm : E_perp →L[ℝ] E_perp).le_opNorm z
      _ ≤ (‖(T.symm : E_perp →L[ℝ] E_perp)‖ + 1) * ‖z‖ := by nlinarith [norm_nonneg z]
      _ ≤ (‖(T.symm : E_perp →L[ℝ] E_perp)‖ + 1) *
            (R_ret / (101 * (‖(T.symm : E_perp →L[ℝ] E_perp)‖ + 1))) :=
          mul_le_mul_of_nonneg_left hz1.le (by positivity)
      _ = R_ret / 101 := by field_simp
      _ ≤ R_ret / 100 := by linarith
  let U₀ : Set (ℝ × E_perp) := Ioo (-τ_box / 16) (τ_box / 16) ×ˢ ball (0 : E_perp) r_sec
  have hU₀_open : IsOpen U₀ := isOpen_Ioo.prod isOpen_ball
  have hU₀_sub : U₀ ⊆ Φ₀.source := fun ⟨t, z⟩ ⟨ht, hz⟩ ↦ by
    rw [hΦ₀_src]
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      ball_subset_ball (min_le_left _ _) hz⟩
  let B₀ : Set M := Φ₀ '' U₀
  have hB₀_eq : B₀ = Φ₀.target ∩ Φ₀.symm ⁻¹' U₀ := by
    ext x; constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨Φ₀.map_source (hU₀_sub hq), ?_⟩
      change Φ₀.symm (Φ₀ q) ∈ U₀
      rwa [Φ₀.left_inv (hU₀_sub hq)]
    · rintro ⟨hx, hmem⟩
      exact ⟨Φ₀.symm x, hmem, Φ₀.right_inv hx⟩
  have hB₀_open : IsOpen B₀ := by
    rw [hB₀_eq]
    exact Φ₀.continuousOn_symm.isOpen_inter_preimage Φ₀.open_target hU₀_open
  have hp_B₀ : p ∈ B₀ := by
    rw [← hΦ₀_p]
    exact ⟨(0, 0), ⟨⟨by linarith, by linarith⟩, mem_ball_self hr_sec_pos⟩, rfl⟩
  obtain ⟨x₀, hx₀_mem, t₀, ht₀, htx₀_mem⟩ :=
    isNonwandering_iff.1 hnw B₀ hB₀_open hp_B₀ (T_sep + τ_box)
  obtain ⟨⟨s₁, a₀⟩, ⟨hs₁, ha₀⟩, rfl⟩ := hx₀_mem
  obtain ⟨⟨s₂, a_end⟩, ⟨hs₂, ha_end⟩, htx₀_eq⟩ := htx₀_mem
  have ha₀_box : a₀ ∈ ball (0 : E_perp) R_box₀ := ball_subset_ball (min_le_left _ _) ha₀
  have ha_end_box : a_end ∈ ball (0 : E_perp) R_box₀ :=
    ball_subset_ball (min_le_left _ _) ha_end
  have hs₁_in : s₁ ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) :=
    ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
  have hs₂_in : s₂ ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) :=
    ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
  let x_nw : M := Φ₀ (0, a₀)
  let T_nw : ℝ := t₀ + s₁ - s₂
  have hT_nw_sep : T_sep < T_nw := by
    dsimp only [T_nw]; linarith [hs₁.1, hs₂.2]
  have hT_nw_pos : 0 < T_nw := hT_pos.trans hT_nw_sep
  have hφ_Tnw : φ T_nw x_nw = Φ₀ (0, a_end) := by
    have h1 : Φ₀ (s₁, a₀) = φ s₁ x_nw := hΦ₀_flow s₁ hs₁_in a₀ ha₀_box
    have h2 : Φ₀ (s₂, a_end) = φ s₂ (Φ₀ (0, a_end)) :=
      hΦ₀_flow s₂ hs₂_in a_end ha_end_box
    calc φ T_nw x_nw = φ (-s₂ + (t₀ + s₁)) x_nw := by dsimp only [T_nw]; ring_nf
      _ = φ (-s₂) (φ (t₀ + s₁) x_nw) := Flow.map_add _ _ _ _
      _ = φ (-s₂) (φ t₀ (φ s₁ x_nw)) := by rw [Flow.map_add]
      _ = φ (-s₂) (φ t₀ (Φ₀ (s₁, a₀))) := by rw [h1]
      _ = φ (-s₂) (Φ₀ (s₂, a_end)) := by rw [htx₀_eq]
      _ = φ (-s₂) (φ s₂ (Φ₀ (0, a_end))) := by rw [h2]
      _ = φ (-s₂ + s₂) (Φ₀ (0, a_end)) := (Flow.map_add _ _ _ _).symm
      _ = Φ₀ (0, a_end) := by simp [Flow.map_zero_apply]
  let Sigma_big : Set M := Φ₀ '' ({0} ×ˢ {z : E_perp | ‖T.symm z‖ < R_ret})
  have ha₀_lt : ‖T.symm a₀‖ < R_ret := (hr_sec_norm a₀ ha₀).trans_lt (by linarith)
  have ha_end_lt : ‖T.symm a_end‖ < R_ret := (hr_sec_norm a_end ha_end).trans_lt (by linarith)
  let S_hits : Set ℝ := {t ∈ Icc 0 T_nw | φ t x_nw ∈ Sigma_big}
  have h0_mem_S : (0 : ℝ) ∈ S_hits :=
    ⟨⟨le_rfl, hT_nw_pos.le⟩,
      ⟨(0, a₀), ⟨rfl, ha₀_lt⟩, by simp [x_nw, Flow.map_zero_apply]⟩⟩
  have hT_mem_S : T_nw ∈ S_hits :=
    ⟨⟨hT_nw_pos.le, le_rfl⟩, ⟨(0, a_end), ⟨rfl, ha_end_lt⟩, hφ_Tnw.symm⟩⟩
  have h_sep_hits :
      ∀ t₁ ∈ S_hits, ∀ t₂ ∈ S_hits, t₁ < t₂ → T_sep < t₂ - t₁ := by
    intro t₁ ht₁ t₂ ht₂ hlt
    by_contra h_le
    rw [not_lt] at h_le
    obtain ⟨⟨_, z₁⟩, ⟨hz₁_0, hz₁_lt⟩, hφ₁⟩ := ht₁.2
    obtain ⟨⟨_, z₂⟩, ⟨hz₂_0, hz₂_lt⟩, hφ₂⟩ := ht₂.2
    simp only [mem_singleton_iff] at hz₁_0 hz₂_0
    subst hz₁_0; subst hz₂_0
    have h_diff_pos : 0 < t₂ - t₁ := sub_pos.2 hlt
    by_cases h_ge : τ_box / 16 ≤ t₂ - t₁
    · have h_w1 : φ t₁ x_nw ∈ W_ret := hφ₁ ▸ (h_dom_sub z₁ hz₁_lt).2
      have h_w2 : φ t₂ x_nw ∈ W_ret := hφ₂ ▸ (h_dom_sub z₂ hz₂_lt).2
      have h_eq : φ (t₂ - t₁) (φ t₁ x_nw) = φ t₂ x_nw := by
        rw [← Flow.map_add]; congr 1; ring
      exact hW_noret (t₂ - t₁) ⟨h_ge, h_le⟩ (φ t₁ x_nw) h_w1 (h_eq.symm ▸ h_w2)
    · rw [not_le] at h_ge
      have h_in_t : t₂ - t₁ ∈ Ioo (-τ_box / 8) (9 * τ_box / 8) :=
        ⟨by linarith, by linarith⟩
      have hz₁_box : z₁ ∈ ball (0 : E_perp) R_box₀ := (h_dom_sub z₁ hz₁_lt).1
      have hz₂_box : z₂ ∈ ball (0 : E_perp) R_box₀ := (h_dom_sub z₂ hz₂_lt).1
      have h_eq : Φ₀ (0, z₂) = Φ₀ (t₂ - t₁, z₁) := by
        calc Φ₀ (0, z₂) = φ t₂ x_nw := hφ₂
          _ = φ ((t₂ - t₁) + t₁) x_nw := by ring_nf
          _ = φ (t₂ - t₁) (φ t₁ x_nw) := Flow.map_add _ _ _ _
          _ = φ (t₂ - t₁) (Φ₀ (0, z₁)) := by rw [← hφ₁]
          _ = Φ₀ (t₂ - t₁, z₁) := (hΦ₀_flow (t₂ - t₁) h_in_t z₁ hz₁_box).symm
      have hsrc1 : (0, z₂) ∈ Φ₀.source := by
        rw [hΦ₀_src]; exact ⟨⟨by linarith, by linarith⟩, hz₂_box⟩
      have hsrc2 : (t₂ - t₁, z₁) ∈ Φ₀.source := by
        rw [hΦ₀_src]; exact ⟨h_in_t, hz₁_box⟩
      have h_inj := congrArg Prod.fst (Φ₀.injOn hsrc1 hsrc2 h_eq)
      dsimp at h_inj
      linarith
  have hS_fin : S_hits.Finite := by
    let n_max : ℕ := Nat.floor (T_nw / T_sep) + 1
    refine Set.Finite.of_injOn (f := fun t : ℝ ↦ Nat.floor (t / T_sep))
      (s := S_hits) (t := Set.Iic n_max) ?_ ?_ (finite_Iic n_max)
    · intro t ht
      refine Nat.le_trans (Nat.floor_mono ?_) (Nat.le_succ _)
      exact div_le_div_of_nonneg_right ht.1.2 hT_pos.le
    · intro t₁ ht₁ t₂ ht₂ heq
      dsimp only at heq
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exfalso
        have hsep := h_sep_hits t₁ ht₁ t₂ ht₂ hlt
        have h1 : (Nat.floor (t₁ / T_sep) : ℝ) ≤ t₁ / T_sep :=
          Nat.floor_le (div_nonneg ht₁.1.1 hT_pos.le)
        have h2 : t₂ / T_sep < (Nat.floor (t₂ / T_sep) : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [← heq] at h2
        have hdiff : t₂ / T_sep - t₁ / T_sep < 1 := by linarith
        have hdiff' : (t₂ - t₁) / T_sep < 1 := by rwa [← sub_div] at hdiff
        have hlt2 : t₂ - t₁ < T_sep := (div_lt_one hT_pos).1 hdiff'
        linarith
      · rfl
      · exfalso
        have hsep := h_sep_hits t₂ ht₂ t₁ ht₁ hgt
        have h1 : (Nat.floor (t₂ / T_sep) : ℝ) ≤ t₂ / T_sep :=
          Nat.floor_le (div_nonneg ht₂.1.1 hT_pos.le)
        have h2 : t₁ / T_sep < (Nat.floor (t₁ / T_sep) : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [heq] at h2
        have hdiff : t₁ / T_sep - t₂ / T_sep < 1 := by linarith
        have hdiff' : (t₁ - t₂) / T_sep < 1 := by rwa [← sub_div] at hdiff
        have hlt2 : t₁ - t₂ < T_sep := (div_lt_one hT_pos).1 hdiff'
        linarith
  let F_hits : Finset ℝ := hS_fin.toFinset
  have hF_mem : ∀ t, t ∈ F_hits ↔ t ∈ S_hits := fun t ↦ hS_fin.mem_toFinset
  have hF_0 : (0 : ℝ) ∈ F_hits := (hF_mem 0).2 h0_mem_S
  have hF_T : T_nw ∈ F_hits := (hF_mem T_nw).2 hT_mem_S
  have hm_ge2 : 2 ≤ F_hits.card := by
    have h1 : 1 < F_hits.card := Finset.one_lt_card.2 ⟨0, hF_0, T_nw, hF_T, hT_nw_pos.ne⟩
    omega
  let m : ℕ := F_hits.card
  let t_seq : Fin m → ℝ := F_hits.orderEmbOfFin rfl
  have ht_strict : StrictMono t_seq := (F_hits.orderEmbOfFin rfl).strictMono
  have ht_mem : ∀ i : Fin m, t_seq i ∈ S_hits := fun i ↦
    (hF_mem _).1 (Finset.orderEmbOfFin_mem F_hits rfl i)
  have ht_0 : t_seq ⟨0, by omega⟩ = 0 := by
    have hle : t_seq ⟨0, by omega⟩ ≤ 0 := by
      have hr : (0 : ℝ) ∈ Set.range t_seq := by
        rw [Finset.range_orderEmbOfFin F_hits rfl]; exact Finset.mem_coe.2 hF_0
      obtain ⟨k, hk⟩ := hr
      have h0k : (⟨0, by omega⟩ : Fin m) ≤ k := Fin.mk_le_mk.2 (Nat.zero_le _)
      exact (ht_strict.monotone h0k).trans_eq hk
    exact le_antisymm hle (ht_mem ⟨0, by omega⟩).1.1
  have ht_last : t_seq ⟨m - 1, by omega⟩ = T_nw := by
    have hge : T_nw ≤ t_seq ⟨m - 1, by omega⟩ := by
      have hr : T_nw ∈ Set.range t_seq := by
        rw [Finset.range_orderEmbOfFin F_hits rfl]; exact Finset.mem_coe.2 hF_T
      obtain ⟨k, hk⟩ := hr
      have hklast : k ≤ ⟨m - 1, by omega⟩ := Nat.le_sub_one_of_lt k.isLt
      exact hk.symm.trans_le (ht_strict.monotone hklast)
    exact le_antisymm (ht_mem ⟨m - 1, by omega⟩).1.2 hge
  have ha_ex :
      ∀ i : Fin m, ∃ z : E_perp, ‖T.symm z‖ < R_ret ∧ φ (t_seq i) x_nw = Φ₀ (0, z) :=
    fun i ↦ by
      obtain ⟨⟨_, z⟩, ⟨hz0, hz_lt⟩, hφ⟩ := (ht_mem i).2
      simp only [mem_singleton_iff] at hz0
      subst hz0
      exact ⟨z, hz_lt, hφ.symm⟩
  choose a_seq ha_lt ha_eq using ha_ex
  have ha_0_eq : a_seq ⟨0, by omega⟩ = a₀ := by
    have h_eq : Φ₀ (0, a_seq ⟨0, by omega⟩) = Φ₀ (0, a₀) := by
      rw [← ha_eq ⟨0, by omega⟩, ht_0, Flow.map_zero_apply]
    have hsrc1 : (0, a_seq ⟨0, by omega⟩) ∈ Φ₀.source := by
      rw [hΦ₀_src]; exact ⟨⟨by linarith, by linarith⟩, (h_dom_sub _ (ha_lt _)).1⟩
    have hsrc2 : (0, a₀) ∈ Φ₀.source := by
      rw [hΦ₀_src]; exact ⟨⟨by linarith, by linarith⟩, ha₀_box⟩
    exact congrArg Prod.snd (Φ₀.injOn hsrc1 hsrc2 h_eq)
  have ha_last_eq : a_seq ⟨m - 1, by omega⟩ = a_end := by
    have h_eq : Φ₀ (0, a_seq ⟨m - 1, by omega⟩) = Φ₀ (0, a_end) := by
      rw [← ha_eq ⟨m - 1, by omega⟩, ht_last, hφ_Tnw]
    have hsrc1 : (0, a_seq ⟨m - 1, by omega⟩) ∈ Φ₀.source := by
      rw [hΦ₀_src]; exact ⟨⟨by linarith, by linarith⟩, (h_dom_sub _ (ha_lt _)).1⟩
    have hsrc2 : (0, a_end) ∈ Φ₀.source := by
      rw [hΦ₀_src]; exact ⟨⟨by linarith, by linarith⟩, ha_end_box⟩
    exact congrArg Prod.snd (Φ₀.injOn hsrc1 hsrc2 h_eq)
  refine ⟨x_nw, T_nw, m, hm_ge2, t_seq, a_seq, hT_nw_pos, ht_strict, ht_0, ht_last,
    fun i ↦ (ht_mem i).1,
    fun i j hij ↦ h_sep_hits (t_seq i) (ht_mem i) (t_seq j) (ht_mem j) (ht_strict hij),
    fun i ↦ ⟨ha_lt i, ha_eq i⟩,
    ha_0_eq ▸ hr_sec_norm a₀ ha₀,
    ha_last_eq ▸ hr_sec_norm a_end ha_end,
    fun t ht z hz hφ_t ↦ ?_⟩
  have ht_in_F : t ∈ F_hits := (hF_mem t).2 ⟨ht, ⟨(0, z), ⟨rfl, hz⟩, hφ_t.symm⟩⟩
  have ht_rg : t ∈ Set.range t_seq := by
    rw [Finset.range_orderEmbOfFin F_hits rfl]; exact Finset.mem_coe.2 ht_in_F
  exact ht_rg

end ReturnHits

end Dynamics.ClosingLemma
