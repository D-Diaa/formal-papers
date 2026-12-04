module

public import PaperLib.Topology.Compactness.MooreSmithNet
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Approximatively Compact Sets and the Best Approximation Correspondence

This module develops the theory of approximatively compact subsets with respect to a real
seminorm `p : Seminorm ℝ V` and establishes the Bhattacharyya--Vetrivel lemma on the best
approximation correspondence `Seminorm.bestApproxSet` for applications to fixed point theory and
generalized Nash equilibrium problems in locally convex topological vector spaces.

## Main declarations

- `Seminorm.infDist`, `Seminorm.infDist_def`, `Seminorm.infDist_nonneg`,
  `Seminorm.infDist_empty`, `Seminorm.infDist_le_of_mem`, `Seminorm.infDist_eq_zero_of_mem`,
  `Seminorm.le_infDist_iff`, `Seminorm.infDist_lt_iff`, `Seminorm.infDist_le_infDist_add`,
  `Seminorm.abs_infDist_sub_infDist_le`, `Seminorm.continuous_infDist`:
  seminorm infimum distance `d_p(v, U)` and its guarded lower-bound, Lipschitz, and continuity
  API.
- `Seminorm.IsApproximativelyCompact`, `Seminorm.isApproximativelyCompact_def`,
  `Seminorm.isApproximativelyCompact_iff`, `Seminorm.isApproximativelyCompact_empty`,
  `Seminorm.isApproximativelyCompact_iff_net`, `IsCompact.isApproximativelyCompact`,
  `Seminorm.IsApproximativelyCompact.isClosed`:
  filter and Moore--Smith net / Kelley subnet characterizations of approximative compactness,
  unconditional approximative compactness of compact sets, and closedness in Hausdorff spaces
  with continuous subtraction and continuous seminorm.
- `UniformConvexSpace.isApproximativelyCompact_of_isClosed_of_convex`,
  `UniformConvexSpace.closedBall_isApproximativelyCompact_not_isCompact`,
  `Seminorm.isApproximativelyCompact_closedBall_lp_two`, `Seminorm.fstAbsSeminorm`,
  `Seminorm.not_isApproximativelyCompact_fstAbs_verticalLine`:
  every closed convex subset of a uniformly convex Banach space is norm-approximatively compact,
  its closed unit ball separates approximative compactness from compactness when
  infinite-dimensional (witnessed concretely on `lp (fun _ : ℕ ↦ ℝ) 2`), and the non-definite
  seminorm `|(x, y).1|` on `ℝ × ℝ` shows definiteness cannot be dropped.
- `Seminorm.bestApproxSet`, `Seminorm.bestApproxSet_def`, `Seminorm.mem_bestApproxSet_iff`,
  `Seminorm.bestApproxSet_subset`, `Seminorm.bestApproxSet_empty`,
  `Seminorm.mem_bestApproxSet_of_mem`, `Seminorm.mem_bestApproxSet_iff_forall_le`,
  `Seminorm.bestApproxSet_eq_singleton_self`,
  `Seminorm.IsApproximativelyCompact.bestApproxSet_nonempty`, `Seminorm.bestApproxSet_convex`,
  `Seminorm.IsApproximativelyCompact.isCompact_bestApproxSet`,
  `Seminorm.IsApproximativelyCompact.upperHemicontinuous_bestApproxSet`,
  `Seminorm.IsApproximativelyCompact.upperHemicontinuousOn_bestApproxSet`,
  `Seminorm.IsApproximativelyCompact.bestApproxSet_bhattacharyya_vetrivel`,
  `Seminorm.bestApproxSet_normSeminorm_Icc_two`:
  the best approximation set and the Bhattacharyya--Vetrivel lemma showing nonemptiness,
  convexity, compactness of values, and upper hemicontinuity under minimal hypotheses, together
  with an explicit evaluation on `ℝ`.
-/

@[expose] public section

open Filter Set Topology

universe u

namespace Seminorm

/-! ### Seminorm infimum distance -/

section InfDist

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The seminorm infimum distance `d_p(v, U) = sInf {p (v - u) | u ∈ U}` from `v` to `U`.
Defaults to `0` on `U = ∅` via real `sInf`. -/
noncomputable def infDist (p : Seminorm ℝ V) (v : V) (U : Set V) : ℝ :=
  sInf ((fun u ↦ p (v - u)) '' U)

/-- Definitional unfolding of `Seminorm.infDist`. -/
theorem infDist_def (p : Seminorm ℝ V) (v : V) (U : Set V) :
    p.infDist v U = sInf ((fun u ↦ p (v - u)) '' U) :=
  rfl

private lemma bddBelow_image_sub (p : Seminorm ℝ V) (v : V) (U : Set V) :
    BddBelow ((fun u ↦ p (v - u)) '' U) :=
  ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ apply_nonneg p _⟩

/-- The seminorm infimum distance `p.infDist v U` is always nonnegative. -/
theorem infDist_nonneg (p : Seminorm ℝ V) (v : V) (U : Set V) : 0 ≤ p.infDist v U :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ apply_nonneg p _

/-- The seminorm infimum distance to the empty set vanishes under real `sInf` totalization. -/
@[simp, grind =]
theorem infDist_empty (p : Seminorm ℝ V) (v : V) : p.infDist v ∅ = 0 := by
  simp [infDist_def]

/-- For every `u ∈ U`, the seminorm infimum distance `p.infDist v U` is at most `p (v - u)`. -/
theorem infDist_le_of_mem (p : Seminorm ℝ V) (v : V) {U : Set V} {u : V} (hu : u ∈ U) :
    p.infDist v U ≤ p (v - u) :=
  csInf_le (bddBelow_image_sub p v U) ⟨u, hu, rfl⟩

/-- The seminorm infimum distance from any point `v ∈ U` to `U` is `0`. -/
theorem infDist_eq_zero_of_mem (p : Seminorm ℝ V) {v : V} {U : Set V} (hv : v ∈ U) :
    p.infDist v U = 0 :=
  le_antisymm ((p.infDist_le_of_mem v hv).trans_eq (by simp)) (p.infDist_nonneg v U)

/-- Guarded lower-bound characterization of `p.infDist v U` for a nonempty subset `U`. -/
theorem le_infDist_iff (p : Seminorm ℝ V) (v : V) {U : Set V} (hU : U.Nonempty) {r : ℝ} :
    r ≤ p.infDist v U ↔ ∀ u ∈ U, r ≤ p (v - u) := by
  refine ⟨fun hr u hu ↦ hr.trans (p.infDist_le_of_mem v hu), fun h ↦ ?_⟩
  refine le_csInf (hU.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

/-- Strict upper-bound characterization of `p.infDist v U` for a nonempty subset `U`. -/
theorem infDist_lt_iff (p : Seminorm ℝ V) (v : V) {U : Set V} (hU : U.Nonempty) {r : ℝ} :
    p.infDist v U < r ↔ ∃ u ∈ U, p (v - u) < r := by
  rw [← not_le, le_infDist_iff p v hU]
  push Not
  rfl

/-- Triangle inequality for `p.infDist · U` on a nonempty subset `U`. -/
theorem infDist_le_infDist_add (p : Seminorm ℝ V) {U : Set V} (hU : U.Nonempty) (v w : V) :
    p.infDist v U ≤ p.infDist w U + p (v - w) := by
  rw [← sub_le_iff_le_add, le_infDist_iff p w hU]
  intro u hu
  have htri : p (v - u) ≤ p (v - w) + p (w - u) := by
    calc p (v - u) = p ((v - w) + (w - u)) := by rw [sub_add_sub_cancel]
      _ ≤ p (v - w) + p (w - u) := map_add_le_add p _ _
  linarith [p.infDist_le_of_mem v hu]

/-- Reverse triangle (`p`-Lipschitz) inequality `|p.infDist v U - p.infDist w U| ≤ p (v - w)`
for a nonempty subset `U`. -/
theorem abs_infDist_sub_infDist_le (p : Seminorm ℝ V) {U : Set V} (hU : U.Nonempty) (v w : V) :
    |p.infDist v U - p.infDist w U| ≤ p (v - w) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · linarith [p.infDist_le_infDist_add hU v w]
  · have hsym : p (w - v) = p (v - w) := by rw [← neg_sub v w, map_neg_eq_map]
    linarith [p.infDist_le_infDist_add hU w v]

/-- For a nonempty subset `U` and a continuous seminorm `p` on a space with continuous subtraction,
the distance function `v ↦ p.infDist v U` is continuous. -/
theorem continuous_infDist [TopologicalSpace V] [ContinuousSub V] {p : Seminorm ℝ V}
    (hp : Continuous p) {U : Set V} (hU : U.Nonempty) :
    Continuous (fun v ↦ p.infDist v U) := by
  rw [Metric.continuous_iff']
  intro w ε hε
  have hmem : {v : V | p (v - w) < ε} ∈ 𝓝 w :=
    (isOpen_lt (hp.comp (continuous_id.sub continuous_const)) continuous_const).mem_nhds
      (by simp [hε])
  filter_upwards [hmem] with v hv
  rw [Real.dist_eq]
  exact (p.abs_infDist_sub_infDist_le hU v w).trans_lt hv

end InfDist

/-! ### Approximatively compact sets and net equivalence -/

section ApproximativelyCompact

/-- A subset `U` of a topological vector space `V` is **approximatively compact** with respect to
a seminorm `p : Seminorm ℝ V` if every proper filter `F` concentrated on `U` along which
`p (v - ·)` converges to `p.infDist v U` admits a cluster point in `U`. -/
def IsApproximativelyCompact {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (p : Seminorm ℝ V) (U : Set V) : Prop :=
  ∀ (v : V) (F : Filter V), F.NeBot → F ≤ 𝓟 U →
    Filter.Tendsto (fun u ↦ p (v - u)) F (𝓝 (p.infDist v U)) →
    ∃ u₀ ∈ U, ClusterPt u₀ F

/-- Definitional unfolding of `Seminorm.IsApproximativelyCompact`. -/
theorem isApproximativelyCompact_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (p : Seminorm ℝ V) (U : Set V) :
    p.IsApproximativelyCompact U ↔
      ∀ (v : V) (F : Filter V), F.NeBot → F ≤ 𝓟 U →
        Filter.Tendsto (fun u ↦ p (v - u)) F (𝓝 (p.infDist v U)) →
        ∃ u₀ ∈ U, ClusterPt u₀ F :=
  Iff.rfl

/-- Unfolding characterization of `Seminorm.IsApproximativelyCompact`. -/
@[grind =]
theorem isApproximativelyCompact_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {p : Seminorm ℝ V} {U : Set V} :
    p.IsApproximativelyCompact U ↔
      ∀ (v : V) (F : Filter V), F.NeBot → F ≤ 𝓟 U →
        Filter.Tendsto (fun u ↦ p (v - u)) F (𝓝 (p.infDist v U)) →
        ∃ u₀ ∈ U, ClusterPt u₀ F :=
  Iff.rfl

/-- The empty set is vacuously approximatively compact with respect to every seminorm. -/
@[simp]
theorem isApproximativelyCompact_empty {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (p : Seminorm ℝ V) :
    p.IsApproximativelyCompact ∅ := by
  intro v F hF hFempty _
  have hbot : F = ⊥ := le_bot_iff.mp (by simpa using hFempty)
  exact absurd hbot hF.ne

/-- Equivalence between filter approximative compactness and the Moore--Smith net / Kelley subnet
formulation: `p.IsApproximativelyCompact U` holds if and only if for every `v : V`, every
Moore--Smith net `x : D → V` in `U` (with `D` in the same universe as `V`) satisfying
`p (v - x d) → p.infDist v U` admits a Kelley subnet converging to some point `u₀ ∈ U`. -/
theorem isApproximativelyCompact_iff_net {V : Type u} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (p : Seminorm ℝ V) (U : Set V) :
    p.IsApproximativelyCompact U ↔
      ∀ (v : V) (D : Type u) (r : D → D → Prop) (x : D → V),
        IsDirectedRel r → (∀ d, x d ∈ U) →
        IsNetTendsto r (fun d ↦ p (v - x d)) (p.infDist v U) →
        ∃ (B : Type u) (rB : B → B → Prop) (y : B → V), ∃ u₀ ∈ U,
          IsKelleySubnet rB y r x ∧ IsNetTendsto rB y u₀ := by
  constructor
  · intro hU v D r x hr hxU htend
    have hne : (netFilter r x).NeBot := hr.neBot_netFilter x
    have hle : netFilter r x ≤ 𝓟 U := by
      rw [Filter.le_principal_iff, mem_netFilter_iff hr]
      obtain ⟨d₀⟩ := hr.nonempty
      exact ⟨d₀, fun d _ ↦ hxU d⟩
    have htendF : Filter.Tendsto (fun u ↦ p (v - u)) (netFilter r x) (𝓝 (p.infDist v U)) := by
      rw [netFilter_def, Filter.tendsto_map'_iff]
      exact (isNetTendsto_iff_tendsto hr).mp htend
    obtain ⟨u₀, hu₀, hclust⟩ := hU v (netFilter r x) hne hle htendF
    have hnet_clust : IsNetClusterPt r x u₀ := (isNetClusterPt_iff_clusterPt hr).mpr hclust
    obtain ⟨B, rB, y, hsub, hy⟩ := (isNetClusterPt_iff_exists_kelleySubnet_tendsto hr).mp hnet_clust
    exact ⟨B, rB, y, u₀, hu₀, hsub, hy⟩
  · intro hnet v F hF hFU htend
    let G : Filter U := F.comap (Subtype.val : U → V)
    have hG : G.NeBot := Filter.comap_neBot fun s hs ↦ by
      have hinter : s ∩ U ∈ F := Filter.inter_mem hs (Filter.le_principal_iff.mp hFU)
      obtain ⟨u, hu⟩ := Filter.nonempty_of_mem (f := F) hinter
      exact ⟨⟨u, hu.2⟩, hu.1⟩
    let D : Type u := FilterNetIndex G
    let r : D → D → Prop := filterNetRel G
    let x : D → V := fun d ↦ (filterNet G d).1
    have hr : IsDirectedRel r := isDirectedRel_filterNetRel G
    have hxU : ∀ d, x d ∈ U := fun d ↦ (filterNet G d).2
    have hnetFilter_eq : netFilter r x = F := by
      calc netFilter r x
          = Filter.map (Subtype.val ∘ filterNet G) (directedTailFilter (filterNetRel G)) := by
              rw [netFilter_def]; rfl
        _ = Filter.map Subtype.val (netFilter (filterNetRel G) (filterNet G)) := by
              rw [← Filter.map_map, ← netFilter_def]
        _ = Filter.map Subtype.val G := by rw [netFilter_filterNet G]
        _ = F ⊓ 𝓟 (Set.range (Subtype.val : U → V)) := Filter.map_comap _ _
        _ = F ⊓ 𝓟 U := by simp only [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
        _ = F := inf_of_le_left hFU
    have htend_net : IsNetTendsto r (fun d ↦ p (v - x d)) (p.infDist v U) := by
      rw [isNetTendsto_iff_tendsto hr]
      change Filter.Tendsto (fun u ↦ p (v - u)) (Filter.map x (directedTailFilter r))
        (𝓝 (p.infDist v U))
      rw [← netFilter_def, hnetFilter_eq]
      exact htend
    obtain ⟨B, rB, y, u₀, hu₀, hsub, hy⟩ := hnet v D r x hr hxU htend_net
    have hclust_net : IsNetClusterPt r x u₀ := hsub.isNetClusterPt (hy.isNetClusterPt hsub.1)
    have hclust : ClusterPt u₀ F := by
      rw [← hnetFilter_eq]
      exact (isNetClusterPt_iff_clusterPt hr).mp hclust_net
    exact ⟨u₀, hu₀, hclust⟩

/-- Every approximatively compact subset with respect to a continuous seminorm in a Hausdorff space
with continuous subtraction is closed. -/
theorem IsApproximativelyCompact.isClosed {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousSub V] [T2Space V] {p : Seminorm ℝ V} {U : Set V}
    (hU : p.IsApproximativelyCompact U) (hp : Continuous p) :
    IsClosed U := by
  rw [← closure_subset_iff_isClosed]
  intro v hv
  obtain ⟨D, r, x, hr, hxU, hxv⟩ := mem_closure_iff_exists_isNetTendsto.mp hv
  have hcont : Continuous (fun u ↦ p (v - u)) := hp.comp (continuous_const.sub continuous_id)
  have hp0 : IsNetTendsto r (fun d ↦ p (v - x d)) 0 := by
    have hcomp : IsNetTendsto r ((fun u ↦ p (v - u)) ∘ x) (p (v - v)) :=
      IsNetTendsto.comp_continuous hcont hxv
    rw [sub_self, map_zero] at hcomp
    exact hcomp
  have hd0 : p.infDist v U = 0 := by
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (p.infDist_nonneg v U)
    obtain ⟨d₀, hd₀⟩ := (isNetTendsto_iff.mp hp0) (Metric.ball 0 ε) (Metric.ball_mem_nhds 0 hε)
    obtain ⟨d, hd, _⟩ := hr.directed d₀ d₀
    have hball : p (v - x d) < ε := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (apply_nonneg p _)] using hd₀ d hd
    linarith [p.infDist_le_of_mem v (hxU d)]
  have hp_inf : IsNetTendsto r (fun d ↦ p (v - x d)) (p.infDist v U) := hd0 ▸ hp0
  obtain ⟨B, rB, y, u₀, hu₀, hsub, hyu₀⟩ :=
    (isApproximativelyCompact_iff_net p U).mp hU v D r x hr hxU hp_inf
  have hyv : IsNetTendsto rB y v := hsub.isNetTendsto hxv
  have heq : u₀ = v := hyu₀.unique hsub.1 hyv
  exact heq ▸ hu₀

end ApproximativelyCompact

end Seminorm

namespace IsCompact

/-- Every compact subset of a real vector space equipped with a topology is approximatively compact
with respect to every seminorm, without continuity or separation hypotheses. -/
theorem isApproximativelyCompact {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {U : Set V} (hU : IsCompact U) (p : Seminorm ℝ V) :
    p.IsApproximativelyCompact U :=
  fun _ _ hF hFU _ ↦ hU.exists_clusterPt (have _ := hF; hFU)

end IsCompact

/-! ### Uniformly convex Banach space examples and sharpness witnesses -/

namespace UniformConvexSpace

/-- Every closed convex subset `C` of a uniformly convex Banach space `E` is approximatively compact
with respect to the norm seminorm `normSeminorm ℝ E`. -/
theorem isApproximativelyCompact_of_isClosed_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [UniformConvexSpace E] {C : Set E}
    (hC : IsClosed C) (hCc : Convex ℝ C) :
    (normSeminorm ℝ E).IsApproximativelyCompact C := by
  intro v F hF hFC htend
  set d : ℝ := (normSeminorm ℝ E).infDist v C
  have hd_nonneg : 0 ≤ d := Seminorm.infDist_nonneg (normSeminorm ℝ E) v C
  rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
  · have htend_dist : Filter.Tendsto (fun u ↦ dist u v) F (𝓝 0) := by
      have h0 : Filter.Tendsto (fun u ↦ normSeminorm ℝ E (v - u)) F (𝓝 0) := by
        simpa [← hd0] using htend
      refine h0.congr fun u ↦ ?_
      simp [dist_eq_norm, norm_sub_rev]
    have hF_nhds : F ≤ 𝓝 v := tendsto_iff_dist_tendsto_zero.mpr htend_dist
    have hvC : v ∈ C := by
      rw [← hC.closure_eq, mem_closure_iff_nhdsWithin_neBot]
      exact (have _ := hF; hF.mono (le_inf hF_nhds hFC))
    have hclust : ClusterPt v F := by
      rw [ClusterPt, inf_of_le_right hF_nhds]
      exact hF
    exact ⟨v, hvC, hclust⟩
  · have hCauchy : Cauchy F := by
      rw [Metric.cauchy_iff]
      refine ⟨hF, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hunif⟩ :=
        exists_forall_closed_ball_dist_add_le_two_sub E (div_pos hε (by positivity : 0 < 2 * d))
      set r : ℝ := min d (δ * d / 4)
      have hr_pos : 0 < r := lt_min hd_pos (by positivity)
      have hr_le_d : r ≤ d := min_le_left _ _
      have hr_le_delta : r ≤ δ * d / 4 := min_le_right _ _
      have hdr_pos : 0 < d + r := add_pos hd_pos hr_pos
      have hmem_ball : {u : E | ‖v - u‖ < d + r} ∈ F := by
        have hIio : Set.Iio (d + r) ∈ 𝓝 d := Iio_mem_nhds (lt_add_of_pos_right d hr_pos)
        exact htend hIio
      refine ⟨C ∩ {u : E | ‖v - u‖ < d + r},
        Filter.inter_mem (Filter.le_principal_iff.mp hFC) hmem_ball, ?_⟩
      rintro u₁ ⟨hu₁C, hu₁⟩ u₂ ⟨hu₂C, hu₂⟩
      by_contra! hge
      let x : E := (d + r)⁻¹ • (v - u₁)
      let y : E := (d + r)⁻¹ • (v - u₂)
      have hx_norm : ‖x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdr_pos.le),
          inv_mul_le_iff₀ hdr_pos, mul_one]
        exact hu₁.le
      have hy_norm : ‖y‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdr_pos.le),
          inv_mul_le_iff₀ hdr_pos, mul_one]
        exact hu₂.le
      have hxy_sub : ε / (2 * d) ≤ ‖x - y‖ := by
        have hsub : x - y = (d + r)⁻¹ • (u₂ - u₁) := by
          simp only [x, y, ← smul_sub]
          congr 1
          abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdr_pos.le),
          le_inv_mul_iff₀ hdr_pos, ← dist_eq_norm]
        have hdr_le : d + r ≤ 2 * d := by linarith
        calc (d + r) * (ε / (2 * d)) ≤ (2 * d) * (ε / (2 * d)) := by gcongr
          _ = ε := mul_div_cancel₀ ε (by positivity)
          _ ≤ dist u₂ u₁ := dist_comm u₁ u₂ ▸ hge
      have hadd_le : ‖x + y‖ ≤ 2 - δ := hunif hx_norm hy_norm hxy_sub
      let m : E := (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂
      have hmC : m ∈ C := hCc hu₁C hu₂C (by norm_num) (by norm_num) (by norm_num)
      have hd_le_m : d ≤ ‖v - m‖ :=
        (normSeminorm ℝ E).infDist_le_of_mem v hmC
      have hxy_add : x + y = (2 * (d + r)⁻¹) • (v - m) := by
        simp only [x, y, m, smul_sub, smul_add, smul_smul]
        module
      have hadd_ge : 2 * d ≤ (2 - δ) * (d + r) := by
        have hnorm_sum : ‖x + y‖ = 2 * (d + r)⁻¹ * ‖v - m‖ := by
          rw [hxy_add, norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [hnorm_sum] at hadd_le
        have hmul : 2 * (d + r)⁻¹ * d ≤ 2 - δ :=
          (mul_le_mul_of_nonneg_left hd_le_m (by positivity)).trans hadd_le
        have h2d : 2 * d * (d + r)⁻¹ ≤ 2 - δ := by linarith
        exact (div_le_iff₀ hdr_pos).mp (by simpa [div_eq_mul_inv] using h2d)
      nlinarith
    obtain ⟨u₀, hu₀_nhds⟩ := CompleteSpace.complete hCauchy
    have hu₀C : u₀ ∈ C := by
      rw [← hC.closure_eq, mem_closure_iff_nhdsWithin_neBot]
      exact (have _ := hF; hF.mono (le_inf hu₀_nhds hFC))
    have hclust : ClusterPt u₀ F := by
      rw [ClusterPt, inf_of_le_right hu₀_nhds]
      exact hF
    exact ⟨u₀, hu₀C, hclust⟩

/-- In an infinite-dimensional uniformly convex Banach space `E`, the closed unit ball
`Metric.closedBall (0 : E) 1` is approximatively compact with respect to `normSeminorm ℝ E`
yet not compact. -/
theorem closedBall_isApproximativelyCompact_not_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [UniformConvexSpace E]
    (hE : ¬ FiniteDimensional ℝ E) :
    (normSeminorm ℝ E).IsApproximativelyCompact (Metric.closedBall (0 : E) 1) ∧
      ¬ IsCompact (Metric.closedBall (0 : E) 1) :=
  ⟨isApproximativelyCompact_of_isClosed_of_convex Metric.isClosed_closedBall
      (convex_closedBall (0 : E) 1),
    fun hc ↦ hE (FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one hc)⟩

end UniformConvexSpace

namespace Seminorm

section Witnesses

private theorem not_finiteDimensional_lp_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := default
  have hli : LinearIndependent ℝ b := b.orthonormal.linearIndependent
  have hfin_nat : Finite ℕ := hli.finite
  exact _root_.not_finite ℕ

/-- Concrete infinite-dimensional Hilbert witness: on `lp (fun _ : ℕ ↦ ℝ) 2`, the closed unit
ball is approximatively compact with respect to `normSeminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 2)` yet
not compact. -/
theorem isApproximativelyCompact_closedBall_lp_two :
    (normSeminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).IsApproximativelyCompact
        (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ∧
      ¬ IsCompact (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :=
  UniformConvexSpace.closedBall_isApproximativelyCompact_not_isCompact
    not_finiteDimensional_lp_two

/-- The non-definite seminorm `p (x, y) = |x|` on `ℝ × ℝ`, constructed as the composition of
`normSeminorm ℝ ℝ` with the first coordinate projection. -/
noncomputable def fstAbsSeminorm : Seminorm ℝ (ℝ × ℝ) :=
  (normSeminorm ℝ ℝ).comp (LinearMap.fst ℝ ℝ ℝ)

/-- Definitional unfolding of `fstAbsSeminorm`. -/
theorem fstAbsSeminorm_def :
    fstAbsSeminorm = (normSeminorm ℝ ℝ).comp (LinearMap.fst ℝ ℝ ℝ) :=
  rfl

/-- Pointwise evaluation of `fstAbsSeminorm`. -/
@[simp, grind =]
theorem fstAbsSeminorm_apply (z : ℝ × ℝ) : fstAbsSeminorm z = |z.1| :=
  rfl

/-- `fstAbsSeminorm` is continuous on `ℝ × ℝ`. -/
theorem continuous_fstAbsSeminorm : Continuous fstAbsSeminorm :=
  continuous_norm.comp continuous_fst

/-- Negative sharpness witness: on the Hilbert space `ℝ × ℝ`, the vertical line
`{(0, y) | y : ℝ}` is closed and convex, and `fstAbsSeminorm` is continuous, yet the vertical line
is not approximatively compact with respect to `fstAbsSeminorm`. -/
theorem not_isApproximativelyCompact_fstAbs_verticalLine :
    let U : Set (ℝ × ℝ) := {(0, y) | y : ℝ}
    Continuous fstAbsSeminorm ∧ fstAbsSeminorm (0, 1) = 0 ∧
      IsClosed U ∧ Convex ℝ U ∧ ¬ fstAbsSeminorm.IsApproximativelyCompact U := by
  let U : Set (ℝ × ℝ) := {(0, y) | y : ℝ}
  have hU_eq : U = {z : ℝ × ℝ | z.1 = 0} := by
    ext ⟨x, y⟩
    simp only [U, Set.mem_ofPred_eq, Prod.ext_iff, exists_eq_right', eq_comm]
  have hclosed : IsClosed U := by
    rw [hU_eq]
    exact isClosed_singleton.preimage continuous_fst
  have hconv : Convex ℝ U := by
    rw [hU_eq]
    exact (LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)).convex
  refine ⟨continuous_fstAbsSeminorm, by simp, hclosed, hconv, fun hAC ↦ ?_⟩
  let seq : ℕ → ℝ × ℝ := fun n ↦ ((0 : ℝ), (n : ℝ))
  let F : Filter (ℝ × ℝ) := Filter.map seq Filter.atTop
  have hF_ne : F.NeBot := Filter.map_neBot
  have hFU : F ≤ 𝓟 U := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall fun n ↦ ⟨(n : ℝ), rfl⟩
  have h0U : (0 : ℝ × ℝ) ∈ U := ⟨0, rfl⟩
  have hd0 : fstAbsSeminorm.infDist (0 : ℝ × ℝ) U = 0 :=
    fstAbsSeminorm.infDist_eq_zero_of_mem h0U
  have htend : Filter.Tendsto (fun u ↦ fstAbsSeminorm ((0 : ℝ × ℝ) - u)) F
      (𝓝 (fstAbsSeminorm.infDist (0 : ℝ × ℝ) U)) := by
    rw [hd0, Filter.tendsto_map'_iff]
    refine tendsto_const_nhds.congr fun n ↦ ?_
    simp [seq]
  obtain ⟨u₀, _, hclust⟩ := hAC (0 : ℝ × ℝ) F hF_ne hFU htend
  obtain ⟨N, hN⟩ := exists_nat_ge (u₀.2 + 1)
  have hnhds : {z : ℝ × ℝ | z.2 < u₀.2 + 1} ∈ 𝓝 u₀ :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds (lt_add_one u₀.2)
  have htail : {z : ℝ × ℝ | u₀.2 + 1 ≤ z.2} ∈ F := by
    rw [Filter.mem_map]
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    change u₀.2 + 1 ≤ (n : ℝ)
    exact hN.trans (Nat.cast_le.mpr hn)
  have hinter : {z : ℝ × ℝ | z.2 < u₀.2 + 1} ∩ {z : ℝ × ℝ | u₀.2 + 1 ≤ z.2} ∈ 𝓝 u₀ ⊓ F :=
    Filter.inter_mem (Filter.mem_inf_of_left hnhds) (Filter.mem_inf_of_right htail)
  obtain ⟨z, hz1, hz2⟩ := hclust.neBot.nonempty_of_mem hinter
  linarith [show z.2 < u₀.2 + 1 from hz1, show u₀.2 + 1 ≤ z.2 from hz2]

end Witnesses

/-! ### Best approximation map and the Bhattacharyya--Vetrivel lemma -/

section BestApproxBasic

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The **best approximation set** (metric projection correspondence) of `v : V` onto `U : Set V`
with respect to a seminorm `p : Seminorm ℝ V`:
`p.bestApproxSet U v = {u ∈ U | p (v - u) = p.infDist v U}`. -/
def bestApproxSet (p : Seminorm ℝ V) (U : Set V) (v : V) : Set V :=
  {u ∈ U | p (v - u) = p.infDist v U}

/-- Definitional unfolding of `Seminorm.bestApproxSet`. -/
theorem bestApproxSet_def (p : Seminorm ℝ V) (U : Set V) (v : V) :
    p.bestApproxSet U v = {u ∈ U | p (v - u) = p.infDist v U} :=
  rfl

/-- Membership characterization for `Seminorm.bestApproxSet`. -/
@[simp, grind =]
theorem mem_bestApproxSet_iff {p : Seminorm ℝ V} {U : Set V} {v u : V} :
    u ∈ p.bestApproxSet U v ↔ u ∈ U ∧ p (v - u) = p.infDist v U :=
  Iff.rfl

/-- Every element of `p.bestApproxSet U v` belongs to `U`. -/
theorem bestApproxSet_subset (p : Seminorm ℝ V) (U : Set V) (v : V) :
    p.bestApproxSet U v ⊆ U :=
  fun _ hu ↦ hu.1

/-- The best approximation set onto the empty set is empty. -/
@[simp, grind =]
theorem bestApproxSet_empty (p : Seminorm ℝ V) (v : V) :
    p.bestApproxSet ∅ v = ∅ := by
  ext u
  simp

/-- Any point `v ∈ U` belongs to its own best approximation set `p.bestApproxSet U v`. -/
theorem mem_bestApproxSet_of_mem (p : Seminorm ℝ V) {U : Set V} {v : V} (hv : v ∈ U) :
    v ∈ p.bestApproxSet U v :=
  ⟨hv, by simp [p.infDist_eq_zero_of_mem hv]⟩

/-- Variational characterization of `p.bestApproxSet U v`: `u` is a best approximation to `v` in
`U` if and only if `u ∈ U` and `p (v - u) ≤ p (v - w)` for all `w ∈ U`. -/
theorem mem_bestApproxSet_iff_forall_le (p : Seminorm ℝ V) {U : Set V} {v u : V} :
    u ∈ p.bestApproxSet U v ↔ u ∈ U ∧ ∀ w ∈ U, p (v - u) ≤ p (v - w) := by
  rw [mem_bestApproxSet_iff]
  refine and_congr_right fun hu ↦ ?_
  have hUne : U.Nonempty := ⟨u, hu⟩
  refine ⟨fun h w hw ↦ h ▸ p.infDist_le_of_mem v hw, fun h ↦ ?_⟩
  exact le_antisymm ((p.le_infDist_iff v hUne).mpr h) (p.infDist_le_of_mem v hu)

/-- For a definite seminorm (`p x = 0 → x = 0`) and `v ∈ U`, the best approximation set
`p.bestApproxSet U v` is the singleton `{v}`. -/
theorem bestApproxSet_eq_singleton_self {p : Seminorm ℝ V}
    (hp : ∀ x, p x = 0 → x = 0) {U : Set V} {v : V} (hv : v ∈ U) :
    p.bestApproxSet U v = {v} := by
  ext u
  simp only [mem_bestApproxSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hpu⟩
    rw [p.infDist_eq_zero_of_mem hv] at hpu
    exact (sub_eq_zero.mp (hp _ hpu)).symm
  · rintro rfl
    exact p.mem_bestApproxSet_of_mem hv

/-- Convexity of best approximation sets: if `U` is convex, then `p.bestApproxSet U v` is convex
for every `v : V`. -/
theorem bestApproxSet_convex (p : Seminorm ℝ V) {U : Set V} (hU : Convex ℝ U) (v : V) :
    Convex ℝ (p.bestApproxSet U v) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rw [mem_bestApproxSet_iff] at hu₁ hu₂ ⊢
  refine ⟨hU hu₁.1 hu₂.1 ha hb hab, ?_⟩
  have hu_mem : a • u₁ + b • u₂ ∈ U := hU hu₁.1 hu₂.1 ha hb hab
  refine le_antisymm ?_ (p.infDist_le_of_mem v hu_mem)
  have hsub : v - (a • u₁ + b • u₂) = a • (v - u₁) + b • (v - u₂) := by
    calc v - (a • u₁ + b • u₂)
        = (a + b) • v - (a • u₁ + b • u₂) := by rw [hab, one_smul]
      _ = a • (v - u₁) + b • (v - u₂) := by module
  calc p (v - (a • u₁ + b • u₂))
      ≤ p (a • (v - u₁)) + p (b • (v - u₂)) := hsub ▸ map_add_le_add p _ _
    _ = a * p (v - u₁) + b * p (v - u₂) := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ = p.infDist v U := by
        rw [hu₁.2, hu₂.2, ← add_mul, hab, one_mul]

end BestApproxBasic

section BhattacharyyaVetrivel

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousSub V]

private lemma eq_infDist_of_clusterPt {p : Seminorm ℝ V} (hp : Continuous p) {U : Set V}
    {v u₀ : V} {F : Filter V} (hclust : ClusterPt u₀ F)
    (htend : Filter.Tendsto (fun u ↦ p (v - u)) F (𝓝 (p.infDist v U))) :
    p (v - u₀) = p.infDist v U := by
  have hcont : Continuous (fun u ↦ p (v - u)) := hp.comp (continuous_const.sub continuous_id)
  have hne : (𝓝 u₀ ⊓ F).NeBot := hclust
  have h1 : Filter.Tendsto (fun u ↦ p (v - u)) (𝓝 u₀ ⊓ F) (𝓝 (p (v - u₀))) :=
    (hcont.tendsto u₀).mono_left inf_le_left
  have h2 : Filter.Tendsto (fun u ↦ p (v - u)) (𝓝 u₀ ⊓ F) (𝓝 (p.infDist v U)) :=
    htend.mono_left inf_le_right
  exact tendsto_nhds_unique h1 h2

/-- **Bhattacharyya--Vetrivel lemma (nonemptiness):** if `U` is nonempty and approximatively
compact with respect to a continuous seminorm `p` on a space with continuous subtraction, then
`p.bestApproxSet U v` is nonempty for every `v : V`. -/
theorem IsApproximativelyCompact.bestApproxSet_nonempty {p : Seminorm ℝ V} {U : Set V}
    (hU : p.IsApproximativelyCompact U) (hp : Continuous p) (hUne : U.Nonempty) (v : V) :
    (p.bestApproxSet U v).Nonempty := by
  classical
  have hmin : ∀ n : ℕ, ∃ u ∈ U, p (v - u) < p.infDist v U + (n + 1 : ℝ)⁻¹ := fun n ↦
    (p.infDist_lt_iff v hUne).mp (lt_add_of_pos_right _ (by positivity))
  let x : ℕ → V := fun n ↦ (hmin n).choose
  have hxU : ∀ n, x n ∈ U := fun n ↦ (hmin n).choose_spec.1
  have hxb : ∀ n, p (v - x n) < p.infDist v U + (n + 1 : ℝ)⁻¹ :=
    fun n ↦ (hmin n).choose_spec.2
  let F : Filter V := Filter.map x Filter.atTop
  have hF_ne : F.NeBot := Filter.map_neBot
  have hFU : F ≤ 𝓟 U := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall hxU
  have htend : Filter.Tendsto (fun u ↦ p (v - u)) F (𝓝 (p.infDist v U)) := by
    rw [Filter.tendsto_map'_iff]
    have hupper : Filter.Tendsto (fun n : ℕ ↦ p.infDist v U + (n + 1 : ℝ)⁻¹) Filter.atTop
        (𝓝 (p.infDist v U)) := by
      have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) := by
        simpa [one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (0 : ℝ)))
      simpa using tendsto_const_nhds.add hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ p.infDist_le_of_mem v (hxU n)) (fun n ↦ (hxb n).le)
  obtain ⟨u₀, hu₀U, hclust⟩ := hU v F hF_ne hFU htend
  exact ⟨u₀, hu₀U, eq_infDist_of_clusterPt hp hclust htend⟩

/-- **Bhattacharyya--Vetrivel lemma (compactness):** if `U` is approximatively compact with respect
to a continuous seminorm `p` on a space with continuous subtraction, then `p.bestApproxSet U v`
is compact for every `v : V`. -/
theorem IsApproximativelyCompact.isCompact_bestApproxSet {p : Seminorm ℝ V} {U : Set V}
    (hU : p.IsApproximativelyCompact U) (hp : Continuous p) (v : V) :
    IsCompact (p.bestApproxSet U v) := by
  refine isCompact_iff_ultrafilter_le_nhds.mpr fun 𝒰 h𝒰 ↦ ?_
  have h𝒰_ne : (𝒰 : Filter V).NeBot := 𝒰.neBot
  have h𝒰U : (𝒰 : Filter V) ≤ 𝓟 U :=
    h𝒰.trans (Filter.principal_mono.mpr (p.bestApproxSet_subset U v))
  have htend : Filter.Tendsto (fun u ↦ p (v - u)) (𝒰 : Filter V) (𝓝 (p.infDist v U)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.le_principal_iff.mp h𝒰] with u hu
    exact hu.2.symm
  obtain ⟨u₀, hu₀U, hclust⟩ := hU v (𝒰 : Filter V) h𝒰_ne h𝒰U htend
  have hu₀_mem : u₀ ∈ p.bestApproxSet U v := ⟨hu₀U, eq_infDist_of_clusterPt hp hclust htend⟩
  exact ⟨u₀, hu₀_mem, Ultrafilter.clusterPt_iff.mp hclust⟩

/-- **Bhattacharyya--Vetrivel lemma (upper hemicontinuity):** if `U` is approximatively compact
with respect to a continuous seminorm `p` on a space with continuous subtraction, then
`p.bestApproxSet U` is upper hemicontinuous on `V`. -/
theorem IsApproximativelyCompact.upperHemicontinuous_bestApproxSet {p : Seminorm ℝ V}
    {U : Set V} (hU : p.IsApproximativelyCompact U) (hp : Continuous p) :
    UpperHemicontinuous (p.bestApproxSet U) := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · have hempty : p.bestApproxSet ∅ = fun _ ↦ ∅ := funext fun v ↦ bestApproxSet_empty p v
    rw [hempty]
    exact UpperHemicontinuous.const
  · rw [upperHemicontinuous_iff_forall_isOpen]
    intro v₀ O hO_open hsub
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    let A : Set V := {v : V | (p.bestApproxSet U v ∩ Oᶜ).Nonempty}
    have hfreq : ∃ᶠ v in 𝓝 v₀, v ∈ A := hnot.mono fun v hv ↦ by
      obtain ⟨a, ha_mem, ha_not⟩ := Set.not_subset.mp hv
      exact ⟨a, ha_mem, ha_not⟩
    let G : Filter V := 𝓝 v₀ ⊓ 𝓟 A
    have hG_ne : G.NeBot := Filter.frequently_iff_neBot.mp hfreq
    let φ : V → V := fun v ↦ if h : v ∈ A then h.some else v
    have hφ_mem : ∀ v ∈ A, φ v ∈ p.bestApproxSet U v ∩ Oᶜ := fun v hv ↦ by
      simpa only [φ, dite_eq_left hv] using hv.some_mem
    let F : Filter V := Filter.map φ G
    have hF_ne : F.NeBot := Filter.map_neBot
    have hFA : A ∈ G := Filter.mem_inf_of_right (Filter.mem_principal_self A)
    have hFU : F ≤ 𝓟 U := by
      rw [Filter.le_principal_iff, Filter.mem_map]
      filter_upwards [hFA] with v hv
      exact (hφ_mem v hv).1.1
    have hFOc : Oᶜ ∈ F := by
      rw [Filter.mem_map]
      filter_upwards [hFA] with v hv
      exact (hφ_mem v hv).2
    have hcont_sub : Continuous (fun v : V ↦ p (v₀ - v)) :=
      hp.comp (continuous_const.sub continuous_id)
    have hzero : Filter.Tendsto (fun v : V ↦ p (v₀ - v)) G (𝓝 0) := by
      have h0 : Filter.Tendsto (fun v : V ↦ p (v₀ - v)) (𝓝 v₀) (𝓝 (p (v₀ - v₀))) :=
        hcont_sub.tendsto v₀
      simpa [sub_self, map_zero] using h0.mono_left inf_le_left
    have htend : Filter.Tendsto (fun u ↦ p (v₀ - u)) F (𝓝 (p.infDist v₀ U)) := by
      rw [Filter.tendsto_map'_iff]
      have hupper : Filter.Tendsto (fun v : V ↦ p.infDist v₀ U + 2 * p (v₀ - v)) G
          (𝓝 (p.infDist v₀ U)) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hzero)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
      · filter_upwards [hFA] with v hv
        exact p.infDist_le_of_mem v₀ (hφ_mem v hv).1.1
      · filter_upwards [hFA] with v hv
        dsimp only [Function.comp_apply]
        have htri : p (v₀ - φ v) ≤ p (v₀ - v) + p (v - φ v) := by
          calc p (v₀ - φ v) = p ((v₀ - v) + (v - φ v)) := by rw [sub_add_sub_cancel]
            _ ≤ p (v₀ - v) + p (v - φ v) := map_add_le_add p _ _
        have hv_eq : p (v - φ v) = p.infDist v U := (hφ_mem v hv).1.2
        have hdiff : p.infDist v U - p.infDist v₀ U ≤ p (v₀ - v) := by
          have hsym : p (v - v₀) = p (v₀ - v) := by rw [← neg_sub v₀ v, map_neg_eq_map]
          linarith [p.abs_infDist_sub_infDist_le hUne v v₀,
            le_abs_self (p.infDist v U - p.infDist v₀ U)]
        linarith
    obtain ⟨u₀, hu₀U, hclust⟩ := hU v₀ F hF_ne hFU htend
    have hu₀Oc : u₀ ∈ Oᶜ := hO_open.isClosed_compl.mem_of_nhdsWithin_neBot <|
      hclust.mono (Filter.le_principal_iff.mpr hFOc)
    have hu₀_mem : u₀ ∈ p.bestApproxSet U v₀ := ⟨hu₀U, eq_infDist_of_clusterPt hp hclust htend⟩
    exact hu₀Oc (hsub hu₀_mem)

/-- **Bhattacharyya--Vetrivel lemma (upper hemicontinuity on a subset):** `p.bestApproxSet U` is
upper hemicontinuous on every subset `s : Set V`. -/
theorem IsApproximativelyCompact.upperHemicontinuousOn_bestApproxSet {p : Seminorm ℝ V}
    {U : Set V} (hU : p.IsApproximativelyCompact U) (hp : Continuous p) (s : Set V) :
    UpperHemicontinuousOn (p.bestApproxSet U) s :=
  (hU.upperHemicontinuous_bestApproxSet hp).upperHemicontinuousOn s

/-- **Bhattacharyya--Vetrivel lemma (bundled):** for a nonempty convex approximatively compact
subset `U` with respect to a continuous seminorm `p` on a space with continuous subtraction,
`p.bestApproxSet U` is upper hemicontinuous with nonempty, compact, and convex values. -/
theorem IsApproximativelyCompact.bestApproxSet_bhattacharyya_vetrivel {p : Seminorm ℝ V}
    {U : Set V} (hU : p.IsApproximativelyCompact U) (hp : Continuous p) (hUc : Convex ℝ U)
    (hUne : U.Nonempty) :
    UpperHemicontinuous (p.bestApproxSet U) ∧
      ∀ v : V, (p.bestApproxSet U v).Nonempty ∧
        IsCompact (p.bestApproxSet U v) ∧ Convex ℝ (p.bestApproxSet U v) :=
  ⟨hU.upperHemicontinuous_bestApproxSet hp,
    fun v ↦ ⟨hU.bestApproxSet_nonempty hp hUne v,
      hU.isCompact_bestApproxSet hp v, p.bestApproxSet_convex hUc v⟩⟩

end BhattacharyyaVetrivel

section BestApproxWitness

/-- Concrete best-approximation evaluation on `ℝ`: for `normSeminorm ℝ ℝ` and `U = Set.Icc 0 1`,
the best approximation set of `2` equals `{1}`. -/
theorem bestApproxSet_normSeminorm_Icc_two :
    (normSeminorm ℝ ℝ).bestApproxSet (Set.Icc (0 : ℝ) 1) (2 : ℝ) = {1} := by
  have hUne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨1, by norm_num⟩
  have hd : (normSeminorm ℝ ℝ).infDist 2 (Set.Icc (0 : ℝ) 1) = 1 := by
    refine le_antisymm ?_ ?_
    · calc (normSeminorm ℝ ℝ).infDist 2 (Set.Icc (0 : ℝ) 1)
          ≤ (normSeminorm ℝ ℝ) (2 - 1) :=
            (normSeminorm ℝ ℝ).infDist_le_of_mem 2 (by norm_num)
        _ = 1 := by norm_num
    · rw [(normSeminorm ℝ ℝ).le_infDist_iff 2 hUne]
      intro u hu
      simp only [coe_normSeminorm, Real.norm_eq_abs]
      have hu1 : u ≤ 1 := hu.2
      have hpos : 0 ≤ 2 - u := by linarith
      rw [abs_of_nonneg hpos]
      linarith
  ext u
  rw [Seminorm.mem_bestApproxSet_iff, hd, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hu, heq⟩
    simp only [coe_normSeminorm, Real.norm_eq_abs] at heq
    have hpos : 0 ≤ 2 - u := by linarith [hu.2]
    rw [abs_of_nonneg hpos] at heq
    linarith
  · rintro rfl
    refine ⟨by norm_num, ?_⟩
    simp only [coe_normSeminorm, Real.norm_eq_abs]
    norm_num

end BestApproxWitness

end Seminorm
