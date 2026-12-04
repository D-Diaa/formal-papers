/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Frontier

/-!
# Phragmén–Brouwer Unicoherence and Ray-Intersecting Boundary Components

This module proves Phragmén–Brouwer unicoherence for unit spheres in real normed spaces of rank
strictly greater than `2`
(`PaperLib.AntipodalSphere.isConnected_inter_of_isClosed_union_eq_sphere`),
transfers unicoherence via inverse stereographic projection to the one-point compactification
`OnePoint E` of any finite-dimensional real normed space of dimension at least `2`
(`PaperLib.AntipodalSphere.isConnected_inter_of_isClosed_union_eq_onePoint`), and deduces that
every bounded, connected, open neighborhood `U` of `0` in such a space has a connected component of
`frontier U` intersecting every closed non-negative ray `{t • v | t ≥ 0}` (`v ≠ 0`)
(`PaperLib.AntipodalSphere.exists_connectedComponent_frontier_ray_inter`), together with its
specialization to `EuclideanSpace ℝ (Fin N)`
(`PaperLib.AntipodalSphere.exists_connectedComponent_frontier_ray_inter_euclidean`)
and a one-dimensional sharpness counterexample on `ℝ`
(`PaperLib.AntipodalSphere.not_exists_connectedComponent_frontier_ray_inter_real`).

## Main results

* `PaperLib.AntipodalSphere.isConnected_inter_of_isClosed_union_eq_sphere`: Phragmén–Brouwer
  unicoherence for `Metric.sphere (0 : E) 1` when `2 < Module.rank ℝ E`.
* `PaperLib.AntipodalSphere.isConnected_inter_of_isClosed_union_eq_onePoint`: Phragmén–Brouwer
  unicoherence for `OnePoint E` when `FiniteDimensional ℝ E` and `2 ≤ Module.finrank ℝ E`.
* `PaperLib.AntipodalSphere.exists_connectedComponent_frontier_ray_inter`: existence of a connected
  component of `frontier U` meeting every non-negative ray from `0` for any bounded, connected,
  open `U : Set E` with `0 ∈ U` and `2 ≤ Module.finrank ℝ E`.
* `PaperLib.AntipodalSphere.exists_connectedComponent_frontier_ray_inter_euclidean`: specialization
  to `EuclideanSpace ℝ (Fin N)` for `2 ≤ N`.
* `PaperLib.AntipodalSphere.not_exists_connectedComponent_frontier_ray_inter_real`: counterexample
  on `ℝ` (`U = Set.Ioo (-1 : ℝ) 1`) showing sharpness of `2 ≤ Module.finrank ℝ E`.

## References

* L. E. J. Brouwer, *Über Abbildung von Mannigfaltigkeiten*, Math. Ann. **71** (1911), 97–115,
  `doi:10.1007/bf01456931`.
* K. Borsuk, *Drei Sätze über die n-dimensionale euklidische Sphäre*, Fund. Math. **20** (1933),
  177–190, `doi:10.4064/fm-20-1-177-190`.
* G. T. Whyburn, *Analytic Topology*, Amer. Math. Soc. Colloq. Publ., vol. 28, AMS, New York,
  1942, `doi:10.1090/coll/028`.
* R. Engelking, *General Topology*, 2nd ed., Sigma Ser. Pure Math., vol. 6, Heldermann Verlag,
  Berlin, 1989, `ISBN 3-88538-006-4`.
* J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, Upper Saddle River, NJ, 2000,
  `ISBN 0-13-181629-2`.

## Tags

Phragmén-Brouwer, unicoherence, unit sphere, one-point compactification, frontier component
-/

public section

namespace PaperLib

namespace AntipodalSphere

section Helpers

private lemma unitSphere_ball_ne_zero {E : Type*} [NormedAddCommGroup E]
    {x : Metric.sphere (0 : E) 1} {r : ℝ} (hr1 : r < 1) {v : E} (hv : v ∈ Metric.ball (x : E) r) :
    v ≠ 0 := by
  have hx1 : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hlt : ‖(x : E) - v‖ < r := by
    rw [norm_sub_rev]
    simpa [dist_eq_norm] using Metric.mem_ball.mp hv
  have hlow : ‖(x : E)‖ - ‖(x : E) - v‖ ≤ ‖(x : E) - ((x : E) - v)‖ := norm_sub_norm_le _ _
  rw [sub_sub_cancel, hx1] at hlow
  exact norm_pos_iff.mp (by linarith)

private noncomputable def unitSphereRadialProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Metric.sphere (0 : E) 1) {r : ℝ} (hr1 : r < 1)
    (v : {v : E // v ∈ Metric.ball (x : E) r}) : Metric.sphere (0 : E) 1 :=
  ⟨‖(v : E)‖⁻¹ • (v : E), by
    have hv0 : (v : E) ≠ 0 := unitSphere_ball_ne_zero hr1 v.2
    rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_pos_iff.mpr hv0).ne']⟩

private lemma continuous_unitSphereRadialProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Metric.sphere (0 : E) 1) {r : ℝ} (hr1 : r < 1) :
    Continuous (unitSphereRadialProj x hr1) := by
  refine Continuous.subtype_mk ?_ _
  refine (Continuous.inv₀ (continuous_norm.comp continuous_subtype_val) fun v ↦ ?_).smul
    continuous_subtype_val
  exact (norm_pos_iff.mpr (unitSphere_ball_ne_zero hr1 v.2)).ne'

private lemma norm_unitSphereRadialProj_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : Metric.sphere (0 : E) 1} {r : ℝ} (hr1 : r < 1)
    (v : {v : E // v ∈ Metric.ball (x : E) r}) :
    ‖(unitSphereRadialProj x hr1 v : E) - (x : E)‖ ≤ 2 * ‖(v : E) - (x : E)‖ := by
  have hx1 : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hv_pos : 0 < ‖(v : E)‖ := norm_pos_iff.mpr (unitSphere_ball_ne_zero hr1 v.2)
  have hdiff : ‖(v : E)‖⁻¹ • (v : E) - (x : E) = (‖(v : E)‖⁻¹ - 1) • (v : E) + ((v : E) - x) := by
    rw [sub_smul, one_smul]
    abel
  have habs_norm : |1 - ‖(v : E)‖| ≤ ‖(v : E) - (x : E)‖ := by
    have h := abs_norm_sub_norm_le (x : E) v
    rw [hx1] at h
    simpa [dist_eq_norm, norm_sub_rev] using h
  have habs : |‖(v : E)‖⁻¹ - 1| * ‖(v : E)‖ = |1 - ‖(v : E)‖| := by
    have h1 : ‖(v : E)‖⁻¹ - 1 = (1 - ‖(v : E)‖) * ‖(v : E)‖⁻¹ := by
      rw [sub_mul, one_mul, mul_inv_cancel₀ hv_pos.ne']
    rw [h1, abs_mul, abs_of_pos (inv_pos.mpr hv_pos), mul_assoc,
      inv_mul_cancel₀ hv_pos.ne', mul_one]
  calc
    ‖(unitSphereRadialProj x hr1 v : E) - (x : E)‖
      ≤ ‖(‖(v : E)‖⁻¹ - 1) • (v : E)‖ + ‖(v : E) - (x : E)‖ := by
          rw [unitSphereRadialProj, hdiff]
          exact norm_add_le _ _
    _ = |‖(v : E)‖⁻¹ - 1| * ‖(v : E)‖ + ‖(v : E) - (x : E)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
    _ = |1 - ‖(v : E)‖| + ‖(v : E) - (x : E)‖ := by rw [habs]
    _ ≤ 2 * ‖(v : E) - (x : E)‖ := by linarith

private lemma locallyPathConnectedSpace_unitSphere
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    LocallyPathConnectedSpace (Metric.sphere (0 : E) 1) := by
  let projBall (x : Metric.sphere (0 : E) 1) (r : ℝ) : Set (Metric.sphere (0 : E) 1) :=
    if h : 0 < r ∧ r < 1 then Set.range (unitSphereRadialProj x h.2) else Set.univ
  have hbasis : ∀ x : Metric.sphere (0 : E) 1,
      (nhds x).HasBasis (fun r : ℝ ↦ 0 < r ∧ r < 1) (projBall x) := by
    intro x
    refine ⟨fun s ↦ ?_⟩
    rw [Metric.nhds_basis_ball.mem_iff]
    constructor
    · rintro ⟨ε, hε, hsub⟩
      let δ : ℝ := min (ε / 2) (1 / 2)
      have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      refine ⟨δ, ⟨hδ0, hδ1⟩, ?_⟩
      simp only [projBall, hδ0, hδ1, and_self, ↓reduceDIte]
      refine Set.Subset.trans ?_ hsub
      rintro _ ⟨v, rfl⟩
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
      have hvx : ‖(v : E) - (x : E)‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp v.2
      have hbound := norm_unitSphereRadialProj_sub_le hδ1 v
      have h2δ : 2 * δ ≤ ε := by
        have : δ ≤ ε / 2 := min_le_left _ _
        linarith
      linarith
    · rintro ⟨r, hr, hsub⟩
      simp only [projBall, hr.1, hr.2, and_self, ↓reduceDIte] at hsub
      refine ⟨r, hr.1, Set.Subset.trans (fun y hy ↦ ?_) hsub⟩
      have hyx : (y : E) ∈ Metric.ball (x : E) r := by
        rw [Metric.mem_ball, dist_eq_norm]
        simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hy
      have hy1 : ‖(y : E)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
      refine ⟨⟨(y : E), hyx⟩, ?_⟩
      ext
      simp [unitSphereRadialProj, hy1]
  refine LocallyPathConnectedSpace.of_bases hbasis fun x r hr ↦ ?_
  simp only [projBall, hr.1, hr.2, and_self, ↓reduceDIte]
  have hball_pc : IsPathConnected (Metric.ball (x : E) r) :=
    (convex_ball (x : E) r).isPathConnected (Metric.nonempty_ball.mpr hr.1)
  have : PathConnectedSpace {v : E // v ∈ Metric.ball (x : E) r} :=
    isPathConnected_iff_pathConnectedSpace.mp hball_pc
  simpa only [Set.image_univ] using
    isPathConnected_univ.image (continuous_unitSphereRadialProj x hr.2)

private lemma continuous_glue_closed {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {F₁ F₂ : Set α} (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (huniv : F₁ ∪ F₂ = Set.univ)
    {g₁ g₂ : α → β} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hagree : ∀ x ∈ F₁ ∩ F₂, g₁ x = g₂ x) :
    Continuous (fun x ↦ by classical exact if x ∈ F₁ then g₁ x else g₂ x) := by
  classical
  refine Continuous.if (fun x hx ↦ ?_) hg₁ hg₂
  rw [frontier_eq_closure_inter_closure, Set.ofPred_mem_eq, hF₁.closure_eq] at hx
  have hcompl : F₁ᶜ ⊆ F₂ := fun y hy ↦ (huniv.symm ▸ Set.mem_univ y).resolve_left hy
  exact hagree x ⟨hx.1, closure_minimal hcompl hF₂ hx.2⟩

private lemma constant_int_of_isPreconnected {α : Type*} [TopologicalSpace α] {S : Set α}
    (hS : IsPreconnected S) {f : α → ℝ} (hf : Continuous f)
    (hint : ∀ x ∈ S, ∃ k : ℤ, f x = (k : ℝ)) :
    ∃ k : ℤ, ∀ x ∈ S, f x = (k : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp⟩
  obtain ⟨k₀, hk₀⟩ := hint x₀ hx₀
  refine ⟨k₀, fun x hx ↦ ?_⟩
  obtain ⟨k, hk⟩ := hint x hx
  suffices k = k₀ by rw [hk, this]
  by_contra hne
  let m₀ : ℤ := min k k₀
  let c : ℝ := (m₀ : ℝ) + 1 / 2
  have hsub : f '' S ⊆ Set.Iio c ∪ Set.Ioi c := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨m, hm⟩ := hint y hy
    rw [hm]
    rcases le_or_gt m m₀ with hmk | hmk
    · left
      rw [Set.mem_Iio]
      have : (m : ℝ) ≤ (m₀ : ℝ) := Int.cast_le.mpr hmk
      dsimp [c]
      linarith
    · right
      rw [Set.mem_Ioi]
      have : (m₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hmk
      dsimp [c]
      linarith
  have hdisj : Disjoint (Set.Iio c) (Set.Ioi c) :=
    Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ (Set.mem_Iio.mp hz₁).not_gt (Set.mem_Ioi.mp hz₂)
  have hlt_or_gt : (k < k₀) ∨ (k₀ < k) := lt_or_gt_of_ne hne
  have hleft : ∃ z ∈ f '' S, z ∈ Set.Iio c := by
    rcases hlt_or_gt with hlt | hgt
    · refine ⟨f x, Set.mem_image_of_mem f hx, ?_⟩
      rw [hk, Set.mem_Iio]
      have : (k : ℝ) = (m₀ : ℝ) := congrArg Int.cast (min_eq_left hlt.le).symm
      dsimp [c]
      linarith
    · refine ⟨f x₀, Set.mem_image_of_mem f hx₀, ?_⟩
      rw [hk₀, Set.mem_Iio]
      have : (k₀ : ℝ) = (m₀ : ℝ) := congrArg Int.cast (min_eq_right hgt.le).symm
      dsimp [c]
      linarith
  have hright : ∃ z ∈ f '' S, z ∈ Set.Ioi c := by
    rcases hlt_or_gt with hlt | hgt
    · refine ⟨f x₀, Set.mem_image_of_mem f hx₀, ?_⟩
      rw [hk₀, Set.mem_Ioi]
      have : (m₀ : ℝ) + 1 ≤ (k₀ : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.mpr (lt_of_eq_of_lt (min_eq_left hlt.le) hlt)
      dsimp [c]
      linarith
    · refine ⟨f x, Set.mem_image_of_mem f hx, ?_⟩
      rw [hk, Set.mem_Ioi]
      have : (m₀ : ℝ) + 1 ≤ (k : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.mpr (lt_of_eq_of_lt (min_eq_right hgt.le) hgt)
      dsimp [c]
      linarith
  obtain ⟨z, _, hz1, hz2⟩ := (hS.image f hf.continuousOn) (Set.Iio c) (Set.Ioi c)
    isOpen_Iio isOpen_Ioi hsub hleft hright
  exact hdisj.le_bot ⟨hz1, hz2⟩

private lemma isConnected_compl_closedBall_of_two_le_finrank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : 2 ≤ Module.finrank ℝ E) {R : ℝ} (hR : 0 < R) :
    IsConnected (Metric.closedBall (0 : E) R)ᶜ := by
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (by omega : 1 < Module.finrank ℝ E)
  have hs_pconn : IsPathConnected (Metric.sphere (0 : E) (R + 1)) :=
    isPathConnected_sphere hrank 0 (by positivity)
  have hs_sub : Metric.sphere (0 : E) (R + 1) ⊆ (Metric.closedBall (0 : E) R)ᶜ := by
    intro x hx
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
      mem_sphere_zero_iff_norm.mp hx]
    linarith
  obtain ⟨z₀, hz₀⟩ := hs_pconn.nonempty
  have hjoin : ∀ w ∈ (Metric.closedBall (0 : E) R)ᶜ,
      ∃ p ∈ (Metric.closedBall (0 : E) R)ᶜ, p ∈ Metric.sphere (0 : E) (R + 1) ∧
        JoinedIn (Metric.closedBall (0 : E) R)ᶜ w p := by
    intro w hw
    have hwR : R < ‖w‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hw_pos : 0 < ‖w‖ := lt_trans hR hwR
    let p : E := ((R + 1) / ‖w‖) • w
    have hp_norm : ‖p‖ = R + 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw_pos.ne']
    have hp_sph : p ∈ Metric.sphere (0 : E) (R + 1) := mem_sphere_zero_iff_norm.mpr hp_norm
    refine ⟨p, hs_sub hp_sph, hp_sph, ?_⟩
    let γ : unitInterval → E := fun t ↦ ((1 - (t : ℝ)) + (t : ℝ) * ((R + 1) / ‖w‖)) • w
    have hγ_cont : Continuous γ := by fun_prop
    refine ⟨⟨⟨γ, hγ_cont⟩, by simp [γ], by simp [γ, p]⟩, fun t ↦ ?_⟩
    change γ t ∈ (Metric.closedBall (0 : E) R)ᶜ
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    dsimp [γ]
    have hc_nonneg : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * ((R + 1) / ‖w‖) :=
      add_nonneg (sub_nonneg.mpr t.2.2) (mul_nonneg t.2.1 (by positivity))
    rw [norm_smul, Real.norm_of_nonneg hc_nonneg, add_mul, mul_assoc,
      div_mul_cancel₀ _ hw_pos.ne']
    rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
    · rw [← ht0]
      simpa using hwR
    · have h1 : (1 - (t : ℝ)) * R ≤ (1 - (t : ℝ)) * ‖w‖ :=
        mul_le_mul_of_nonneg_left hwR.le (sub_nonneg.mpr t.2.2)
      have htR : (t : ℝ) * R < (t : ℝ) * (R + 1) :=
        mul_lt_mul_of_pos_left (by linarith) ht_pos
      linarith [htR]
  have hpconn : IsPathConnected (Metric.closedBall (0 : E) R)ᶜ := by
    refine ⟨z₀, hs_sub hz₀, fun w hw ↦ ?_⟩
    obtain ⟨pw, _, hpw_sph, hjoin_w⟩ := hjoin w hw
    have hjoin_sph : JoinedIn (Metric.closedBall (0 : E) R)ᶜ z₀ pw :=
      (hs_pconn.joinedIn z₀ hz₀ pw hpw_sph).mono hs_sub
    exact hjoin_sph.trans hjoin_w.symm
  exact hpconn.isConnected

end Helpers

/-- **Phragmén–Brouwer unicoherence for unit spheres of rank greater than two.**
If `E` is a real normed space with `2 < Module.rank ℝ E`, and `F₁, F₂` are closed connected
subsets of `Metric.sphere (0 : E) 1` whose union is `Set.univ`, then `F₁ ∩ F₂` is connected. -/
theorem isConnected_inter_of_isClosed_union_eq_sphere
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : 2 < Module.rank ℝ E)
    {F₁ F₂ : Set (Metric.sphere (0 : E) 1)}
    (hF₁_closed : IsClosed F₁) (hF₂_closed : IsClosed F₂)
    (hF₁_conn : IsConnected F₁) (hF₂_conn : IsConnected F₂)
    (huniv : F₁ ∪ F₂ = Set.univ) :
    IsConnected (F₁ ∩ F₂) := by
  -- Step 1: Show `F₁ ∩ F₂` is nonempty since `Metric.sphere (0 : E) 1` is connected.
  have : ConnectedSpace (Metric.sphere (0 : E) 1) :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Cardinal.one_lt_two.trans hE) 0 zero_le_one)
  have hs_univ : IsConnected (Set.univ : Set (Metric.sphere (0 : E) 1)) := isConnected_univ
  have hne : (F₁ ∩ F₂).Nonempty := by
    by_contra hdisj_ne
    rw [Set.not_nonempty_iff_eq_empty] at hdisj_ne
    have hpre := isPreconnected_iff_subset_of_disjoint_closed.mp hs_univ.isPreconnected
      F₁ F₂ hF₁_closed hF₂_closed (by rw [huniv]) (by rw [Set.univ_inter, hdisj_ne])
    rcases hpre with h1 | h2
    · obtain ⟨x, hx⟩ := hF₂_conn.nonempty
      exact Set.notMem_empty x (hdisj_ne ▸ ⟨h1 (Set.mem_univ x), hx⟩)
    · obtain ⟨x, hx⟩ := hF₁_conn.nonempty
      exact Set.notMem_empty x (hdisj_ne ▸ ⟨hx, h2 (Set.mem_univ x)⟩)
  refine ⟨hne, ?_⟩
  -- Step 2: Suppose `F₁ ∩ F₂` disconnects into `A ∪ B`, and build an Urysohn angle `α`.
  by_contra hnot_pre
  rw [isPreconnected_iff_subset_of_disjoint_closed] at hnot_pre
  push Not at hnot_pre
  obtain ⟨U, V, hU_closed, hV_closed, hsub_UV, hdisj_UV, hnot_U, hnot_V⟩ := hnot_pre
  let A : Set (Metric.sphere (0 : E) 1) := F₁ ∩ F₂ ∩ U
  let B : Set (Metric.sphere (0 : E) 1) := F₁ ∩ F₂ ∩ V
  have hA_closed : IsClosed A := (hF₁_closed.inter hF₂_closed).inter hU_closed
  have hB_closed : IsClosed B := (hF₁_closed.inter hF₂_closed).inter hV_closed
  have hA_ne : A.Nonempty := by
    obtain ⟨x, hxF, hxV⟩ := Set.not_subset.mp hnot_V
    exact ⟨x, hxF, (hsub_UV hxF).resolve_right hxV⟩
  have hB_ne : B.Nonempty := by
    obtain ⟨x, hxF, hxU⟩ := Set.not_subset.mp hnot_U
    exact ⟨x, hxF, (hsub_UV hxF).resolve_left hxU⟩
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    have hmem : x ∈ F₁ ∩ F₂ ∩ (U ∩ V) := ⟨hxA.1, ⟨hxA.2, hxB.2⟩⟩
    rw [hdisj_UV] at hmem
    exact hmem
  have hAB_union : A ∪ B = F₁ ∩ F₂ := by
    ext x
    simp only [A, B, Set.mem_union, Set.mem_inter_iff]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases hsub_UV hx with hxU | hxV
      · exact Or.inl ⟨hx, hxU⟩
      · exact Or.inr ⟨hx, hxV⟩
  let dA : Metric.sphere (0 : E) 1 → ℝ := fun x ↦ Metric.infDist x A
  let dB : Metric.sphere (0 : E) 1 → ℝ := fun x ↦ Metric.infDist x B
  have hdA_cont : Continuous dA := Metric.continuous_infDist_pt A
  have hdB_cont : Continuous dB := Metric.continuous_infDist_pt B
  have hdenom_pos : ∀ x : Metric.sphere (0 : E) 1, 0 < dA x + dB x := by
    intro x
    have ha : 0 ≤ dA x := Metric.infDist_nonneg
    have hb : 0 ≤ dB x := Metric.infDist_nonneg
    by_contra hle
    have hsum0 : dA x + dB x = 0 := le_antisymm (not_lt.mp hle) (add_nonneg ha hb)
    have ha0 : dA x = 0 := le_antisymm (by linarith [hsum0]) ha
    have hb0 : dB x = 0 := le_antisymm (by linarith [hsum0]) hb
    exact hAB_disj.le_bot
      ⟨(hA_closed.mem_iff_infDist_zero hA_ne).mpr ha0,
       (hB_closed.mem_iff_infDist_zero hB_ne).mpr hb0⟩
  let φ : Metric.sphere (0 : E) 1 → ℝ := fun x ↦ (dA x - dB x) / (dA x + dB x)
  have hφ_cont : Continuous φ :=
    (hdA_cont.sub hdB_cont).div (hdA_cont.add hdB_cont) fun x ↦ (hdenom_pos x).ne'
  have hφ_A : ∀ x ∈ A, φ x = -1 := by
    intro x hxA
    have ha0 : dA x = 0 := Metric.infDist_zero_of_mem hxA
    have hb_pos : 0 < dB x :=
      (hB_closed.notMem_iff_infDist_pos hB_ne).mp (hAB_disj.notMem_of_mem_left hxA)
    dsimp [φ]
    rw [ha0, zero_sub, zero_add, neg_div, div_self hb_pos.ne']
  have hφ_B : ∀ x ∈ B, φ x = 1 := by
    intro x hxB
    have hb0 : dB x = 0 := Metric.infDist_zero_of_mem hxB
    have ha_pos : 0 < dA x :=
      (hA_closed.notMem_iff_infDist_pos hA_ne).mp (hAB_disj.notMem_of_mem_right hxB)
    dsimp [φ]
    rw [hb0, sub_zero, add_zero, div_self ha_pos.ne']
  let α : Metric.sphere (0 : E) 1 → ℝ := fun x ↦ Real.pi * (1 + φ x) / 2
  have hα_cont : Continuous α := by fun_prop
  -- Step 3: Glue `exp (i α)` on `F₁` and `exp (-i α)` on `F₂`, then lift to `ℝ`.
  let g₁ : Metric.sphere (0 : E) 1 → Circle := fun x ↦ Circle.exp (α x)
  let g₂ : Metric.sphere (0 : E) 1 → Circle := fun x ↦ Circle.exp (-α x)
  have hg₁_cont : Continuous g₁ := Circle.exp.continuous.comp hα_cont
  have hg₂_cont : Continuous g₂ := Circle.exp.continuous.comp hα_cont.neg
  have hg_agree : ∀ x ∈ F₁ ∩ F₂, g₁ x = g₂ x := by
    intro x hx
    rw [← hAB_union] at hx
    rcases hx with hxA | hxB
    · have hα0 : α x = 0 := by simp [α, hφ_A x hxA]
      simp [g₁, g₂, hα0]
    · have hαpi : α x = Real.pi := by
        dsimp [α]
        rw [hφ_B x hxB]
        ring
      dsimp [g₁, g₂]
      rw [hαpi, Circle.exp_eq_exp]
      exact ⟨1, by ring⟩
  let h : C(Metric.sphere (0 : E) 1, Circle) :=
    ⟨fun x ↦ by classical exact if x ∈ F₁ then g₁ x else g₂ x,
      continuous_glue_closed hF₁_closed hF₂_closed huniv hg₁_cont hg₂_cont hg_agree⟩
  have hh_F₁ : ∀ x ∈ F₁, h x = g₁ x := by
    intro x hx
    classical
    change (if x ∈ F₁ then g₁ x else g₂ x) = g₁ x
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot
  have hh_F₂ : ∀ x ∈ F₂, h x = g₂ x := by
    intro x hx
    classical
    change (if x ∈ F₁ then g₁ x else g₂ x) = g₂ x
    by_cases hx₁ : x ∈ F₁
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hx₁ hnot, hg_agree x ⟨hx₁, hx⟩]
    · exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hx₁
  have : SimplyConnectedSpace (Metric.sphere (0 : E) 1) :=
    TauCeti.simplyConnectedSpace_sphere hE 0 zero_le_one
  have : LocallyPathConnectedSpace (Metric.sphere (0 : E) 1) :=
    locallyPathConnectedSpace_unitSphere E
  obtain ⟨x₀, _⟩ := hne
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (h x₀)
  obtain ⟨θ, ⟨_, hθ_lift⟩, _⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts h x₀ θ₀ hθ₀
  have hθ_exp : ∀ x, Circle.exp (θ x) = h x := fun x ↦ congrFun hθ_lift x
  -- Step 4: Compare constant integer shifts `(θ - α) / (2π)` and `(θ + α) / (2π)` at `A` and `B`.
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  obtain ⟨k₁, hk₁⟩ := constant_int_of_isPreconnected hF₁_conn.isPreconnected
    (f := fun x ↦ (θ x - α x) / (2 * Real.pi)) (by fun_prop) fun x hx₁ ↦ by
      have hexp : Circle.exp (θ x) = Circle.exp (α x) := by rw [hθ_exp x, hh_F₁ x hx₁]
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hexp
      exact ⟨m, by rw [div_eq_iff h2pi_ne]; linarith⟩
  obtain ⟨k₂, hk₂⟩ := constant_int_of_isPreconnected hF₂_conn.isPreconnected
    (f := fun x ↦ (θ x + α x) / (2 * Real.pi)) (by fun_prop) fun x hx₂ ↦ by
      have hexp : Circle.exp (θ x) = Circle.exp (-α x) := by rw [hθ_exp x, hh_F₂ x hx₂]
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hexp
      exact ⟨m, by rw [div_eq_iff h2pi_ne]; linarith⟩
  obtain ⟨a, haA⟩ := hA_ne
  obtain ⟨b, hbB⟩ := hB_ne
  have ha₁ : (θ a - α a) / (2 * Real.pi) = (k₁ : ℝ) := hk₁ a haA.1.1
  have ha₂ : (θ a + α a) / (2 * Real.pi) = (k₂ : ℝ) := hk₂ a haA.1.2
  have hαa : α a = 0 := by simp [α, hφ_A a haA]
  have hk_eq : (k₁ : ℝ) = (k₂ : ℝ) := by
    rw [hαa, sub_zero] at ha₁
    rw [hαa, add_zero] at ha₂
    exact ha₁.symm.trans ha₂
  have hb₁ : (θ b - α b) / (2 * Real.pi) = (k₁ : ℝ) := hk₁ b hbB.1.1
  have hb₂ : (θ b + α b) / (2 * Real.pi) = (k₂ : ℝ) := hk₂ b hbB.1.2
  have hαb : α b = Real.pi := by
    dsimp [α]
    rw [hφ_B b hbB]
    ring
  rw [hαb, div_eq_iff h2pi_ne] at hb₁ hb₂
  rw [hk_eq] at hb₁
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  linarith

/-- **Phragmén–Brouwer unicoherence for the one-point compactification `OnePoint E`.**
If `E` is a finite-dimensional real normed space with `2 ≤ Module.finrank ℝ E`, and `K₁, K₂`
are closed connected subsets of `OnePoint E` whose union is `Set.univ`, then `K₁ ∩ K₂` is
connected. -/
theorem isConnected_inter_of_isClosed_union_eq_onePoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : 2 ≤ Module.finrank ℝ E)
    {K₁ K₂ : Set (OnePoint E)}
    (hK₁_closed : IsClosed K₁) (hK₂_closed : IsClosed K₂)
    (hK₁_conn : IsConnected K₁) (hK₂_conn : IsConnected K₂)
    (huniv : K₁ ∪ K₂ = Set.univ) :
    IsConnected (K₁ ∩ K₂) := by
  let n : ℕ := Module.finrank ℝ E
  let e : OnePoint E ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    onePointEquivSphereOfFinrankEq (ι := Fin (n + 1)) (V := E) (by simp [n])
  have hrank : 2 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 2 < n + 1)
  have hF₁_closed : IsClosed (e '' K₁) := e.isClosedMap K₁ hK₁_closed
  have hF₂_closed : IsClosed (e '' K₂) := e.isClosedMap K₂ hK₂_closed
  have hF₁_conn : IsConnected (e '' K₁) := hK₁_conn.image e e.continuous.continuousOn
  have hF₂_conn : IsConnected (e '' K₂) := hK₂_conn.image e e.continuous.continuousOn
  have huniv' : e '' K₁ ∪ e '' K₂ = Set.univ := by
    rw [← Set.image_union, huniv, Set.image_univ, e.surjective.range_eq]
  have hinter : IsConnected (e '' K₁ ∩ e '' K₂) :=
    isConnected_inter_of_isClosed_union_eq_sphere hrank hF₁_closed hF₂_closed
      hF₁_conn hF₂_conn huniv'
  have himg : e.symm '' (e '' K₁ ∩ e '' K₂) = K₁ ∩ K₂ := by
    rw [← Set.image_inter e.injective, ← Set.image_comp]
    ext x
    simp
  rw [← himg]
  exact hinter.image e.symm e.symm.continuous.continuousOn

section FrontierHelpers

private lemma isConnected_compl_connectedComponentIn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU_conn : IsConnected U) (h0 : (0 : E) ∈ U) (z_inf : E) :
    IsConnected (connectedComponentIn (closure U)ᶜ z_inf)ᶜ := by
  let W : Set E := (closure U)ᶜ
  have hW_open : IsOpen W := isClosed_closure.isOpen_compl
  let V_inf : Set E := connectedComponentIn W z_inf
  have hV_inf_W : V_inf ⊆ W := connectedComponentIn_subset W z_inf
  have hclU_sub : closure U ⊆ V_infᶜ := fun x hx hxV ↦ hV_inf_W hxV hx
  refine ⟨⟨0, hclU_sub (subset_closure h0)⟩, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro C₁ C₂ hC₁ hC₂ hsub hdisj
  have hdisj_clU : closure U ∩ (C₁ ∩ C₂) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    have hmem : x ∈ V_infᶜ ∩ (C₁ ∩ C₂) := ⟨hclU_sub hx.1, hx.2⟩
    rw [hdisj] at hmem
    exact hmem
  have hclU_cases : closure U ⊆ C₁ ∨ closure U ⊆ C₂ :=
    isPreconnected_iff_subset_of_disjoint_closed.mp hU_conn.closure.isPreconnected
      C₁ C₂ hC₁ hC₂ (hclU_sub.trans hsub) hdisj_clU
  suffices h_imp : ∀ D₁ D₂ : Set E, IsClosed D₁ → IsClosed D₂ →
      V_infᶜ ⊆ D₁ ∪ D₂ → V_infᶜ ∩ (D₁ ∩ D₂) = ∅ → closure U ⊆ D₁ → V_infᶜ ⊆ D₁ by
    rcases hclU_cases with h1 | h2
    · exact Or.inl (h_imp C₁ C₂ hC₁ hC₂ hsub hdisj h1)
    · refine Or.inr (h_imp C₂ C₁ hC₂ hC₁ ?_ ?_ h2)
      · rwa [Set.union_comm]
      · rwa [Set.inter_comm C₂ C₁]
  intro D₁ D₂ hD₁ hD₂ hsub' hdisj' hclU_D₁ y hyVc
  by_contra hyD₁
  have hyW : y ∈ W := fun hyclU ↦ hyD₁ (hclU_D₁ hyclU)
  let Cy : Set E := connectedComponentIn W y
  have hCy_conn : IsConnected Cy := isConnected_connectedComponentIn_iff.mpr hyW
  have hCy_open : IsOpen Cy := hW_open.connectedComponentIn
  have hCy_disj_V : Disjoint Cy V_inf := by
    rw [Set.disjoint_left]
    intro z hzCy hzV
    have h1 : Cy = connectedComponentIn W z := connectedComponentIn_eq hzCy
    have h2 : V_inf = connectedComponentIn W z := connectedComponentIn_eq hzV
    exact hyVc ((h1.trans h2.symm) ▸ mem_connectedComponentIn hyW)
  have hCy_sub_Vc : Cy ⊆ V_infᶜ := hCy_disj_V.subset_compl_right
  have hCy_D₂ : Cy ⊆ D₂ := by
    have hdisj_Cy : Cy ∩ (D₁ ∩ D₂) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun z hz ↦ ?_
      have hmem : z ∈ V_infᶜ ∩ (D₁ ∩ D₂) := ⟨hCy_sub_Vc hz.1, hz.2⟩
      rw [hdisj'] at hmem
      exact hmem
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hCy_conn.isPreconnected
      D₁ D₂ hD₁ hD₂ (hCy_sub_Vc.trans hsub') hdisj_Cy with h1 | h2
    · exact absurd (h1 (mem_connectedComponentIn hyW)) hyD₁
    · exact h2
  have hclCy_D₂ : closure Cy ⊆ D₂ := closure_minimal hCy_D₂ hD₂
  have hfrCy_ne : (frontier Cy).Nonempty := by
    by_contra hfr_empty
    rw [Set.not_nonempty_iff_eq_empty, hCy_open.frontier_eq, Set.sdiff_eq_empty] at hfr_empty
    have hCy_closed : IsClosed Cy :=
      closure_eq_iff_isClosed.mp (Set.Subset.antisymm hfr_empty subset_closure)
    have hCy_univ : Cy = Set.univ :=
      IsClopen.eq_univ ⟨hCy_closed, hCy_open⟩ ⟨y, mem_connectedComponentIn hyW⟩
    have h0_Cy : (0 : E) ∈ Cy := hCy_univ ▸ Set.mem_univ (0 : E)
    exact connectedComponentIn_subset W y h0_Cy (subset_closure h0)
  obtain ⟨z, hz_fr⟩ := hfrCy_ne
  have hz_clU : z ∈ closure U := by
    have := TauCeti.frontier_connectedComponentIn_subset_compl hW_open y
    simpa [Cy, W] using this hz_fr
  have hz_mem : z ∈ V_infᶜ ∩ (D₁ ∩ D₂) :=
    ⟨hclU_sub hz_clU, ⟨hclU_D₁ hz_clU, hclCy_D₂ (frontier_subset_closure hz_fr)⟩⟩
  rw [hdisj'] at hz_mem
  exact hz_mem

private lemma isConnected_frontier_of_onePoint_union
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : 2 ≤ Module.finrank ℝ E) {R : ℝ} {V : Set E}
    (hV_open : IsOpen V) (hV_conn : IsConnected V) (hVc_conn : IsConnected Vᶜ)
    (hB_ext_V : (Metric.closedBall (0 : E) R)ᶜ ⊆ V) :
    IsConnected (frontier V) := by
  let coeE : E → OnePoint E := OnePoint.some
  let K₁ : Set (OnePoint E) := coeE '' Vᶜ
  let K₂ : Set (OnePoint E) := closure (coeE '' V)
  have hVc_sub_ball : Vᶜ ⊆ Metric.closedBall (0 : E) R :=
    Set.compl_subset_comm.mp hB_ext_V
  have hVc_compact : IsCompact Vᶜ :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset hV_open.isClosed_compl hVc_sub_ball
  have hK₁_closed : IsClosed K₁ := (hVc_compact.image OnePoint.continuous_coe).isClosed
  have hK₂_closed : IsClosed K₂ := isClosed_closure
  have hK₁_conn : IsConnected K₁ := hVc_conn.image coeE OnePoint.continuous_coe.continuousOn
  have hK₂_conn : IsConnected K₂ :=
    (hV_conn.image coeE OnePoint.continuous_coe.continuousOn).closure
  have hK_univ : K₁ ∪ K₂ = Set.univ := by
    ext p
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hp : p = OnePoint.infty
    · subst hp
      right
      rw [mem_closure_iff]
      intro O hO_open hinf_O
      have hcomp : IsCompact (coeE ⁻¹' O)ᶜ := by
        rw [OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff]
        have himg : coeE '' (coeE ⁻¹' O)ᶜ = Oᶜ := by
          ext q
          rcases eq_or_ne q OnePoint.infty with rfl | hq
          · simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_preimage, not_exists,
              not_and, hinf_O, not_true_eq_false, iff_false]
            intro x hx hinf
            exact hx (hinf ▸ hinf_O)
          · obtain ⟨y, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hq
            simp [coeE]
        rw [himg]
        exact hO_open.isClosed_compl.isCompact
      obtain ⟨R₁, hR₁⟩ := hcomp.isBounded.subset_ball (0 : E)
      let r : ℝ := max R (max R₁ 1) + 1
      have hr_pos : 0 < r := by
        have : 1 ≤ max R₁ 1 := le_max_right _ _
        have : max R₁ 1 ≤ max R (max R₁ 1) := le_max_right _ _
        dsimp [r]
        linarith
      have hrank : 1 < Module.rank ℝ E := by
        rw [← Module.finrank_eq_rank]
        exact_mod_cast (by omega : 1 < Module.finrank ℝ E)
      obtain ⟨w, hw⟩ := (isConnected_sphere hrank 0 hr_pos.le).nonempty
      have hw_norm : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
      have hw_V : w ∈ V := by
        refine hB_ext_V ?_
        rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, hw_norm, not_le]
        have : R ≤ max R (max R₁ 1) := le_max_left _ _
        dsimp [r]
        linarith
      have hw_O : coeE w ∈ O := by
        by_contra hw_not_O
        have hw_ball : dist w 0 < R₁ := hR₁ hw_not_O
        rw [dist_zero_right, hw_norm] at hw_ball
        have : R₁ ≤ max R₁ 1 := le_max_left _ _
        have : max R₁ 1 ≤ max R (max R₁ 1) := le_max_right _ _
        dsimp [r] at hw_ball
        linarith
      exact ⟨coeE w, hw_O, ⟨w, hw_V, rfl⟩⟩
    · obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hp
      by_cases hxV : x ∈ V
      · exact Or.inr (subset_closure ⟨x, hxV, rfl⟩)
      · exact Or.inl ⟨x, hxV, rfl⟩
  have hK_inter : K₁ ∩ K₂ = coeE '' frontier V := by
    have hcl_pre : closure V = coeE ⁻¹' K₂ :=
      OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image V
    ext p
    simp only [K₁, Set.mem_inter_iff, Set.mem_image]
    constructor
    · rintro ⟨⟨x, hxVc, rfl⟩, hxK₂⟩
      refine ⟨x, ?_, rfl⟩
      rw [hV_open.frontier_eq, Set.mem_sdiff, hcl_pre]
      exact ⟨hxK₂, hxVc⟩
    · rintro ⟨x, hxfr, rfl⟩
      rw [hV_open.frontier_eq, Set.mem_sdiff, hcl_pre] at hxfr
      exact ⟨⟨x, hxfr.2, rfl⟩, hxfr.1⟩
  have hinter_conn : IsConnected (coeE '' frontier V) := by
    rw [← hK_inter]
    exact isConnected_inter_of_isClosed_union_eq_onePoint hE hK₁_closed hK₂_closed
      hK₁_conn hK₂_conn hK_univ
  refine ⟨?_, ?_⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩⟩ := hinter_conn.nonempty
    exact ⟨x, hx⟩
  · intro U₁ U₂ hU₁ hU₂ hsub ⟨x₁, hx₁_fr, hx₁⟩ ⟨x₂, hx₂_fr, hx₂⟩
    have hsub' : coeE '' frontier V ⊆ (coeE '' U₁) ∪ (coeE '' U₂) := by
      rintro _ ⟨x, hx, rfl⟩
      rcases hsub hx with hx₁' | hx₂'
      · exact Or.inl ⟨x, hx₁', rfl⟩
      · exact Or.inr ⟨x, hx₂', rfl⟩
    obtain ⟨p, hp_img, hp₁, hp₂⟩ := hinter_conn.isPreconnected
      (coeE '' U₁) (coeE '' U₂)
      (OnePoint.isOpenEmbedding_coe.isOpenMap U₁ hU₁)
      (OnePoint.isOpenEmbedding_coe.isOpenMap U₂ hU₂)
      hsub'
      ⟨coeE x₁, ⟨x₁, hx₁_fr, rfl⟩, ⟨x₁, hx₁, rfl⟩⟩
      ⟨coeE x₂, ⟨x₂, hx₂_fr, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩
    rcases hp_img with ⟨x, hx_fr, rfl⟩
    rcases hp₁ with ⟨y₁, hy₁, h1⟩
    rcases hp₂ with ⟨y₂, hy₂, h2⟩
    exact ⟨x, hx_fr, ⟨OnePoint.coe_injective h1 ▸ hy₁, OnePoint.coe_injective h2 ▸ hy₂⟩⟩

private lemma nonempty_ray_inter_frontier_of_mem_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hV_open : IsOpen V) (h0_not_cl : (0 : E) ∈ (closure V)ᶜ)
    {v : E} {T : ℝ} (hT_nonneg : 0 ≤ T) (hT_in_V : T • v ∈ V) :
    ({x : E | ∃ t : ℝ, 0 ≤ t ∧ x = t • v} ∩ frontier V).Nonempty := by
  let γ : ℝ → E := fun t ↦ t • v
  have hγ_cont : Continuous γ := by fun_prop
  let S : Set E := γ '' Set.Icc 0 T
  have hS_conn : IsConnected S := (isConnected_Icc hT_nonneg).image γ hγ_cont.continuousOn
  have h0_mem_S : (0 : E) ∈ S := ⟨0, Set.left_mem_Icc.mpr hT_nonneg, zero_smul ℝ v⟩
  have hT_mem_S : T • v ∈ S := ⟨T, Set.right_mem_Icc.mpr hT_nonneg, rfl⟩
  have hS_inter_fr : (S ∩ frontier V).Nonempty := by
    by_contra hdisj_fr
    rw [Set.not_nonempty_iff_eq_empty] at hdisj_fr
    have hS_sub : S ⊆ (closure V)ᶜ ∪ V := by
      intro y hy
      by_cases hyV : y ∈ V
      · exact Or.inr hyV
      · left
        intro hy_cl
        have hy_fr : y ∈ frontier V := by
          rw [hV_open.frontier_eq]
          exact ⟨hy_cl, hyV⟩
        exact Set.notMem_empty y (hdisj_fr ▸ ⟨hy, hy_fr⟩)
    have hdisj_open : Disjoint (closure V)ᶜ V :=
      Set.disjoint_left.mpr fun y hy1 hy2 ↦ hy1 (subset_closure hy2)
    obtain ⟨y, _, hy1, hy2⟩ := hS_conn.isPreconnected (closure V)ᶜ V
      isClosed_closure.isOpen_compl hV_open hS_sub
      ⟨0, h0_mem_S, h0_not_cl⟩ ⟨T • v, hT_mem_S, hT_in_V⟩
    exact hdisj_open.le_bot ⟨hy1, hy2⟩
  obtain ⟨y, ⟨t, ht_Icc, rfl⟩, hy_fr⟩ := hS_inter_fr
  exact ⟨t • v, ⟨t, ht_Icc.1, rfl⟩, hy_fr⟩

end FrontierHelpers

/-- **Ray-intersecting frontier component theorem.**
Let `E` be a finite-dimensional real normed space with `2 ≤ Module.finrank ℝ E`, and let
`U : Set E` be bounded, connected, and open with `0 ∈ U`. Then there exists a connected component
`connectedComponentIn (frontier U) x₀` of `frontier U` that intersects every closed non-negative
ray `{x : E | ∃ t : ℝ, 0 ≤ t ∧ x = t • v}` (`v ≠ 0`). -/
theorem exists_connectedComponent_frontier_ray_inter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : 2 ≤ Module.finrank ℝ E)
    {U : Set E} (hU_bdd : Bornology.IsBounded U) (hU_conn : IsConnected U)
    (hU_open : IsOpen U) (h0 : (0 : E) ∈ U) :
    ∃ x₀ ∈ frontier U, ∀ v : E, v ≠ 0 →
      ({x : E | ∃ t : ℝ, 0 ≤ t ∧ x = t • v} ∩ connectedComponentIn (frontier U) x₀).Nonempty := by
  -- Step 1: Enclose `closure U` in a ball `closedBall 0 R` and form the exterior component `V_inf`.
  obtain ⟨R₀, hR₀⟩ := hU_bdd.subset_ball (0 : E)
  let R : ℝ := max R₀ 1 + 1
  have hR_pos : 0 < R := by
    have : 1 ≤ max R₀ 1 := le_max_right _ _
    dsimp [R]
    linarith
  have hU_sub_closedBall : closure U ⊆ Metric.closedBall (0 : E) R := by
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    have hx' : ‖x‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hR₀ hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have : R₀ ≤ max R₀ 1 := le_max_left _ _
    dsimp [R]
    linarith
  let W : Set E := (closure U)ᶜ
  have hW_open : IsOpen W := isClosed_closure.isOpen_compl
  let B_ext : Set E := (Metric.closedBall (0 : E) R)ᶜ
  have hB_ext_W : B_ext ⊆ W := Set.compl_subset_compl.mpr hU_sub_closedBall
  have hB_ext_conn : IsConnected B_ext := isConnected_compl_closedBall_of_two_le_finrank hE hR_pos
  obtain ⟨z_inf, hz_inf_ext⟩ := hB_ext_conn.nonempty
  have hz_infW : z_inf ∈ W := hB_ext_W hz_inf_ext
  let V_inf : Set E := connectedComponentIn W z_inf
  have hV_inf_conn : IsConnected V_inf := isConnected_connectedComponentIn_iff.mpr hz_infW
  have hV_inf_open : IsOpen V_inf := hW_open.connectedComponentIn
  have hB_ext_V_inf : B_ext ⊆ V_inf :=
    hB_ext_conn.isPreconnected.subset_connectedComponentIn hz_inf_ext hB_ext_W
  have hV_inf_W : V_inf ⊆ W := connectedComponentIn_subset W z_inf
  have hfr_V_inf_sub : frontier V_inf ⊆ frontier U := by
    have h1 : frontier V_inf ⊆ closure U := by
      have := TauCeti.frontier_connectedComponentIn_subset_compl hW_open z_inf
      simpa [V_inf, W] using this
    have h2 : frontier V_inf ⊆ Uᶜ := by
      have hV_sub_Uc : V_inf ⊆ Uᶜ := hV_inf_W.trans (Set.compl_subset_compl.mpr subset_closure)
      exact frontier_subset_closure.trans (closure_minimal hV_sub_Uc hU_open.isClosed_compl)
    intro x hx
    rw [frontier_eq_closure_inter_closure, hU_open.isClosed_compl.closure_eq]
    exact ⟨h1 hx, h2 hx⟩
  -- Step 2: Deduce `V_infᶜ` and `frontier V_inf` are connected via `OnePoint E` unicoherence.
  have hV_inf_compl_conn : IsConnected V_infᶜ :=
    isConnected_compl_connectedComponentIn hU_conn h0 z_inf
  have hfr_V_inf_conn : IsConnected (frontier V_inf) :=
    isConnected_frontier_of_onePoint_union hE hV_inf_open hV_inf_conn hV_inf_compl_conn hB_ext_V_inf
  -- Step 3: Pick `x₀ ∈ frontier V_inf` and intersect `connectedComponentIn (frontier U) x₀` with
  -- every closed non-negative ray `{t • v | t ≥ 0}`.
  obtain ⟨x₀, hx₀_V_inf⟩ := hfr_V_inf_conn.nonempty
  refine ⟨x₀, hfr_V_inf_sub hx₀_V_inf, fun v hv ↦ ?_⟩
  have hfr_sub_comp : frontier V_inf ⊆ connectedComponentIn (frontier U) x₀ :=
    hfr_V_inf_conn.isPreconnected.subset_connectedComponentIn hx₀_V_inf hfr_V_inf_sub
  let T : ℝ := (R + 1) / ‖v‖
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hT_pos : 0 < T := by positivity
  have hT_in_V_inf : T • v ∈ V_inf := by
    refine hB_ext_V_inf ?_
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    dsimp [T]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv_pos.ne']
    linarith
  have h0_not_cl : (0 : E) ∈ (closure V_inf)ᶜ := by
    intro h0_cl
    have hV_sub_Uc : V_inf ⊆ Uᶜ := hV_inf_W.trans (Set.compl_subset_compl.mpr subset_closure)
    exact closure_minimal hV_sub_Uc hU_open.isClosed_compl h0_cl h0
  obtain ⟨y, hy_ray, hy_fr⟩ :=
    nonempty_ray_inter_frontier_of_mem_open hV_inf_open h0_not_cl hT_pos.le hT_in_V_inf
  exact ⟨y, hy_ray, hfr_sub_comp hy_fr⟩

/-- **Ray-intersecting frontier component theorem on Euclidean space.**
Specialization of `PaperLib.AntipodalSphere.exists_connectedComponent_frontier_ray_inter` to
`EuclideanSpace ℝ (Fin N)` for `2 ≤ N`. -/
theorem exists_connectedComponent_frontier_ray_inter_euclidean
    {N : ℕ} (hN : 2 ≤ N)
    {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU_bdd : Bornology.IsBounded U) (hU_conn : IsConnected U)
    (hU_open : IsOpen U) (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ U) :
    ∃ x₀ ∈ frontier U, ∀ v : EuclideanSpace ℝ (Fin N), v ≠ 0 →
      ({x : EuclideanSpace ℝ (Fin N) | ∃ t : ℝ, 0 ≤ t ∧ x = t • v} ∩
        connectedComponentIn (frontier U) x₀).Nonempty :=
  exists_connectedComponent_frontier_ray_inter
    (by simpa [finrank_euclideanSpace_fin] using hN) hU_bdd hU_conn hU_open h0

/-- **One-dimensional sharpness counterexample.**
On `ℝ` (where `Module.finrank ℝ ℝ = 1 < 2`), the bounded, connected, open neighborhood
`Set.Ioo (-1 : ℝ) 1` of `0` has no connected component of its frontier `{-1, 1}` intersecting both
non-negative rays `[0, ∞)` (`v = 1`) and `(-∞, 0]` (`v = -1`). -/
theorem not_exists_connectedComponent_frontier_ray_inter_real :
    ¬ ∃ x₀ ∈ frontier (Set.Ioo (-1 : ℝ) 1), ∀ v : ℝ, v ≠ 0 →
      ({x : ℝ | ∃ t : ℝ, 0 ≤ t ∧ x = t • v} ∩
        connectedComponentIn (frontier (Set.Ioo (-1 : ℝ) 1)) x₀).Nonempty := by
  rintro ⟨x₀, hx₀, hray⟩
  have hfr : frontier (Set.Ioo (-1 : ℝ) 1) = ({-1, 1} : Set ℝ) :=
    frontier_Ioo (by norm_num : (-1 : ℝ) < 1)
  have hcomp_sub : connectedComponentIn (frontier (Set.Ioo (-1 : ℝ) 1)) x₀ ⊆ ({-1, 1} : Set ℝ) := by
    rw [← hfr]
    exact connectedComponentIn_subset _ x₀
  obtain ⟨y₁, ⟨t₁, ht₁, rfl⟩, hy₁_comp⟩ := hray 1 one_ne_zero
  have hy₁_mem : t₁ • (1 : ℝ) ∈ ({-1, 1} : Set ℝ) := hcomp_sub hy₁_comp
  rw [smul_eq_mul, mul_one] at hy₁_mem hy₁_comp
  have hy₁_eq : t₁ = 1 := by
    rcases hy₁_mem with hneg | hpos
    · exfalso
      linarith
    · exact hpos
  have h1_mem : (1 : ℝ) ∈ connectedComponentIn (frontier (Set.Ioo (-1 : ℝ) 1)) x₀ :=
    hy₁_eq ▸ hy₁_comp
  obtain ⟨y₂, ⟨t₂, ht₂, rfl⟩, hy₂_comp⟩ := hray (-1) (by norm_num)
  have hy₂_mem : t₂ • (-1 : ℝ) ∈ ({-1, 1} : Set ℝ) := hcomp_sub hy₂_comp
  rw [smul_eq_mul, mul_neg_one] at hy₂_mem hy₂_comp
  have hy₂_eq : -t₂ = -1 := by
    rcases hy₂_mem with hneg | hpos
    · exact hneg
    · rw [Set.mem_singleton_iff] at hpos
      exfalso
      linarith
  have hm1_mem : (-1 : ℝ) ∈ connectedComponentIn (frontier (Set.Ioo (-1 : ℝ) 1)) x₀ :=
    hy₂_eq ▸ hy₂_comp
  have hcomp_conn : IsConnected (connectedComponentIn (frontier (Set.Ioo (-1 : ℝ) 1)) x₀) :=
    isConnected_connectedComponentIn_iff.mpr hx₀
  have hsub_open :
      connectedComponentIn (frontier (Set.Ioo (-1 : ℝ) 1)) x₀ ⊆
        Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) := by
    intro z hz
    rcases hcomp_sub hz with rfl | rfl
    · exact Or.inl (by norm_num)
    · exact Or.inr (by norm_num)
  have hdisj_open : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ (Set.mem_Iio.mp hz1).not_gt (Set.mem_Ioi.mp hz2)
  obtain ⟨z, _, hz1, hz2⟩ := hcomp_conn.isPreconnected (Set.Iio 0) (Set.Ioi 0)
    isOpen_Iio isOpen_Ioi hsub_open
    ⟨-1, hm1_mem, by norm_num⟩ ⟨1, h1_mem, by norm_num⟩
  exact hdisj_open.le_bot ⟨hz1, hz2⟩

end AntipodalSphere

end PaperLib
