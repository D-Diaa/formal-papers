module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Nonlinear Leray--Schauder Alternative in Closed Convex Sets

This module formalizes the Granas--Dugundji nonlinear Leray--Schauder alternative for continuous
maps with relatively compact image on arbitrary relatively open subsets $U$ of closed convex
subsets $W$ of real normed spaces (`FixedPoint.leraySchauderAlternative_closedConvex_anchor`,
`FixedPoint.leraySchauderAlternative_closedConvex`), following Granas's elementary metric-distance
Urysohn extension and `TauCeti.schauderFixedPoint_closedConvex_continuousOn`. Neither completeness
of the ambient normed space, boundedness or convexity of $U$, nor nonemptiness of the ambient
interior $\mathrm{int}(W)$ is required.

## Main declarations

- `FixedPoint.isOpen_preimage_subtype_iff`, `FixedPoint.isOpen_preimage_subtype_univ_iff`,
  `FixedPoint.closure_subset_of_isClosed`,
  `FixedPoint.image_frontier_preimage_subtype_eq_closure_diff`,
  `FixedPoint.isClosed_closure_diff_of_isOpen_preimage_subtype`,
  `FixedPoint.isClosed_diff_of_isOpen_preimage_subtype`,
  `FixedPoint.closure_diff_eq_frontier_of_isOpen`,
  `FixedPoint.eq_of_isPreconnected_of_isOpen_preimage_subtype_of_closure_diff_empty`,
  `FixedPoint.eq_of_convex_of_isOpen_preimage_subtype_of_closure_diff_empty`: ambient-intersection
  characterization of relative openness $U = W \cap O$, closedness and subspace-frontier
  identification of the relative boundary $\overline{U} \setminus U$ in closed subsets $W$, and
  clopen exhaustion $U = W$ when $\overline{U} \setminus U = \emptyset$ in preconnected or convex
  sets.
- `FixedPoint.leraySchauderAlternative_closedConvex_anchor`,
  `FixedPoint.exists_fixedPoint_of_leraySchauderAlternative_closedConvex_anchor`: general anchored
  nonlinear Leray--Schauder alternative and boundary non-escape fixed-point principle for $w_0 \in
  U \subseteq W$.
- `FixedPoint.leraySchauderAlternative_closedConvex`,
  `FixedPoint.exists_fixedPoint_of_leraySchauderAlternative_closedConvex`: zero-anchored nonlinear
  Leray--Schauder alternative ($0 \in U \subseteq W$) and fixed-point eliminator.
- `FixedPoint.leraySchauderAlternative_isOpen_anchor`,
  `FixedPoint.leraySchauderAlternative_isOpen`,
  `FixedPoint.exists_fixedPoint_of_leraySchauderAlternative_isOpen`: specializations to arbitrary
  ambient open subsets $V \subseteq E$ (not necessarily convex, connected, or bounded).
- `FixedPoint.leraySchauderAlternative_ball`,
  `FixedPoint.exists_fixedPoint_of_leraySchauderAlternative_ball`: specializations to closed balls
  $\overline{B}(0, R)$ ($R > 0$) without any `[Nontrivial E]` or completeness hypothesis.
- `FixedPoint.exists_witness_leraySchauderAlternative_cone_boundaryAnchor`,
  `FixedPoint.exists_witness_leraySchauderAlternative_disconnected_isOpen`,
  `FixedPoint.exists_counterexample_leraySchauderAlternative_without_zero_mem`,
  `FixedPoint.exists_counterexample_leraySchauderAlternative_without_convex`: domain-authentic
  non-vacuity witnesses (cone with boundary anchor $0 \notin \mathrm{int}(W)$ and disconnected
  non-convex open domain) and hypothesis-sharpness counterexamples on $\mathbb{R}$.

## References

- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer Monographs in Mathematics, Springer,
  New York, 2003, Chapter II, Section 5.
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace FixedPoint

section RelativeTopology

variable {X : Type*} [TopologicalSpace X]

/-- A subset $U \subseteq W$ of a topological space $X$ has open preimage in the subspace $W$ if
and only if $U = W \cap O$ for some ambient open set $O \subseteq X$. -/
theorem isOpen_preimage_subtype_iff {W U : Set X} (hUW : U ⊆ W) :
    IsOpen (((↑) : W → X) ⁻¹' U) ↔ ∃ O : Set X, IsOpen O ∧ U = W ∩ O := by
  constructor
  · intro hU
    obtain ⟨O, hO, hpre⟩ := isOpen_induced_iff.1 hU
    refine ⟨O, hO, Subset.antisymm (fun x hx ↦ ⟨hUW hx, ?_⟩) (fun x ⟨hxW, hxO⟩ ↦ ?_)⟩
    · have hx' : (⟨x, hUW hx⟩ : W) ∈ ((↑) : W → X) ⁻¹' U := hx
      rw [← hpre] at hx'
      exact hx'
    · have hx' : (⟨x, hxW⟩ : W) ∈ ((↑) : W → X) ⁻¹' O := hxO
      rw [hpre] at hx'
      exact hx'
  · rintro ⟨O, hO, rfl⟩
    have hpre : ((↑) : W → X) ⁻¹' (W ∩ O) = ((↑) : W → X) ⁻¹' O := by
      ext x
      simp
    rw [hpre]
    exact hO.preimage continuous_subtype_val

/-- Relative openness in `Set.univ` coincides with ambient openness. -/
theorem isOpen_preimage_subtype_univ_iff {U : Set X} :
    IsOpen (((↑) : ↥(univ : Set X) → X) ⁻¹' U) ↔ IsOpen U := by
  rw [isOpen_preimage_subtype_iff (subset_univ U)]
  exact ⟨fun ⟨O, hO, hEq⟩ ↦ by rw [hEq, univ_inter]; exact hO,
    fun hU ↦ ⟨U, hU, (univ_inter U).symm⟩⟩

/-- If $W \subseteq X$ is closed and $U \subseteq W$, then the ambient closure $\overline{U}$ is
contained in $W$. -/
theorem closure_subset_of_isClosed {W U : Set X} (hW : IsClosed W) (hUW : U ⊆ W) :
    closure U ⊆ W :=
  closure_minimal hUW hW

/-- For a closed subset $W \subseteq X$ and a relatively open subset $U \subseteq W$, the ambient
image of the subspace frontier of $U$ in $W$ coincides with $\overline{U} \setminus U$. -/
theorem image_frontier_preimage_subtype_eq_closure_diff {W U : Set X} (hW : IsClosed W)
    (hUW : U ⊆ W) (hU_open : IsOpen (((↑) : W → X) ⁻¹' U)) :
    ((↑) : W → X) '' frontier (((↑) : W → X) ⁻¹' U) = closure U \ U := by
  set U' : Set W := ((↑) : W → X) ⁻¹' U
  have himg : ((↑) : W → X) '' U' = U := Subtype.image_preimage_coe W U ▸ inter_eq_right.2 hUW
  have hcl : closure U' = ((↑) : W → X) ⁻¹' closure U := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, himg]
  have hfr : frontier U' = ((↑) : W → X) ⁻¹' (closure U \ U) := by
    rw [hU_open.frontier_eq, hcl]
    rfl
  have hsub : closure U \ U ⊆ W := sdiff_subset.trans (closure_minimal hUW hW)
  rw [hfr, Subtype.image_preimage_coe, inter_eq_right.2 hsub]

/-- If $W \subseteq X$ is closed, $U \subseteq W$, and $U$ is relatively open in $W$, then the
relative boundary $\overline{U} \setminus U$ is closed in $X$. -/
theorem isClosed_closure_diff_of_isOpen_preimage_subtype {W U : Set X} (hW : IsClosed W)
    (hUW : U ⊆ W) (hU_open : IsOpen (((↑) : W → X) ⁻¹' U)) :
    IsClosed (closure U \ U) := by
  have hclW : closure U ⊆ W := closure_minimal hUW hW
  obtain ⟨O, hO, rfl⟩ := (isOpen_preimage_subtype_iff hUW).1 hU_open
  have hdiff_eq : closure (W ∩ O) \ (W ∩ O) = closure (W ∩ O) ∩ Oᶜ := by
    ext x
    simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
    exact ⟨fun ⟨hxcl, hxnot⟩ ↦ ⟨hxcl, fun hxO ↦ hxnot ⟨hclW hxcl, hxO⟩⟩,
      fun ⟨hxcl, hxO⟩ ↦ ⟨hxcl, fun ⟨_, hxO'⟩ ↦ hxO hxO'⟩⟩
  rw [hdiff_eq]
  exact isClosed_closure.inter hO.isClosed_compl

/-- If $W \subseteq X$ is closed and $U$ has open preimage in $W$, then the relative complement
$W \setminus U$ is closed in $X$. -/
theorem isClosed_diff_of_isOpen_preimage_subtype {W U : Set X} (hW : IsClosed W)
    (hU_open : IsOpen (((↑) : W → X) ⁻¹' U)) :
    IsClosed (W \ U) := by
  obtain ⟨O, hO, hpre⟩ := isOpen_induced_iff.1 hU_open
  have hdiff_eq : W \ U = W ∩ Oᶜ := by
    ext x
    constructor
    · rintro ⟨hxW, hxU⟩
      refine ⟨hxW, fun hxO ↦ hxU ?_⟩
      have hx' : (⟨x, hxW⟩ : W) ∈ ((↑) : W → X) ⁻¹' O := hxO
      rw [hpre] at hx'
      exact hx'
    · rintro ⟨hxW, hxO⟩
      refine ⟨hxW, fun hxU ↦ hxO ?_⟩
      have hx' : (⟨x, hxW⟩ : W) ∈ ((↑) : W → X) ⁻¹' U := hxU
      rw [← hpre] at hx'
      exact hx'
  rw [hdiff_eq]
  exact hW.inter hO.isClosed_compl

/-- For an ambient open set $U \subseteq X$, $\overline{U} \setminus U$ coincides with the ambient
topological frontier $\partial U$. -/
theorem closure_diff_eq_frontier_of_isOpen {U : Set X} (hU : IsOpen U) :
    closure U \ U = frontier U :=
  hU.frontier_eq.symm

/-- If $W \subseteq X$ is preconnected and $U \subseteq W$ is a nonempty relatively open subset
whose relative boundary $\overline{U} \setminus U$ is empty, then $U = W$. -/
theorem eq_of_isPreconnected_of_isOpen_preimage_subtype_of_closure_diff_empty {W U : Set X}
    (hW_pre : IsPreconnected W) (hUW : U ⊆ W) (hU_open : IsOpen (((↑) : W → X) ⁻¹' U))
    (hU_ne : U.Nonempty) (hbd : closure U \ U = ∅) :
    U = W := by
  obtain ⟨O, hO, hU_eq⟩ := (isOpen_preimage_subtype_iff hUW).1 hU_open
  have hU_cl : closure U = U := Subset.antisymm (sdiff_eq_empty.1 hbd) subset_closure
  have hU_closed : IsClosed U := hU_cl ▸ isClosed_closure
  refine Subset.antisymm hUW fun x hxW ↦ by_contra fun hxU ↦ ?_
  have hcov : W ⊆ O ∪ Uᶜ := fun y hyW ↦ by
    by_cases hyU : y ∈ U
    · exact Or.inl (hU_eq ▸ hyU).2
    · exact Or.inr hyU
  obtain ⟨z, hzW, hzO, hzUc⟩ := hW_pre O Uᶜ hO hU_closed.isOpen_compl hcov
    (hU_eq ▸ hU_ne) ⟨x, hxW, hxU⟩
  exact hzUc (hU_eq.symm ▸ ⟨hzW, hzO⟩)

end RelativeTopology

section ConvexClopen

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- If $W$ is a convex subset of a real topological vector space and $U \subseteq W$ is a nonempty
relatively open subset with $\overline{U} \setminus U = \emptyset$, then $U = W$. -/
theorem eq_of_convex_of_isOpen_preimage_subtype_of_closure_diff_empty {W U : Set E}
    (hW_conv : Convex ℝ W) (hUW : U ⊆ W) (hU_open : IsOpen (((↑) : W → E) ⁻¹' U))
    (hU_ne : U.Nonempty) (hbd : closure U \ U = ∅) :
    U = W :=
  eq_of_isPreconnected_of_isOpen_preimage_subtype_of_closure_diff_empty hW_conv.isPreconnected
    hUW hU_open hU_ne hbd

end ConvexClopen

section MetricUrysohn

variable {X : Type*} [MetricSpace X]

/-- Granas's metric-distance Urysohn function separating two disjoint nonempty closed sets $A$ and
$B$, vanishing on $A$ and equal to $1$ on $B$. -/
private noncomputable def granasUrysohn (A B : Set X) (x : X) : ℝ :=
  infDist x A / (infDist x A + infDist x B)

private lemma infDist_add_infDist_pos {A B : Set X} (hA_closed : IsClosed A) (hA_ne : A.Nonempty)
    (hB_closed : IsClosed B) (hB_ne : B.Nonempty) (hAB : Disjoint A B) (x : X) :
    0 < infDist x A + infDist x B := by
  have hnonnegA : 0 ≤ infDist x A := infDist_nonneg
  have hnonnegB : 0 ≤ infDist x B := infDist_nonneg
  refine lt_of_le_of_ne (add_nonneg hnonnegA hnonnegB) fun hzero ↦ ?_
  have hAz : infDist x A = 0 := by linarith
  have hBz : infDist x B = 0 := by linarith
  exact hAB.le_bot ⟨(hA_closed.mem_iff_infDist_zero hA_ne).2 hAz,
    (hB_closed.mem_iff_infDist_zero hB_ne).2 hBz⟩

private lemma continuous_granasUrysohn {A B : Set X} (hA_closed : IsClosed A) (hA_ne : A.Nonempty)
    (hB_closed : IsClosed B) (hB_ne : B.Nonempty) (hAB : Disjoint A B) :
    Continuous (granasUrysohn A B) := by
  refine (continuous_infDist_pt A).div
    ((continuous_infDist_pt A).add (continuous_infDist_pt B)) fun x ↦ ?_
  exact (infDist_add_infDist_pos hA_closed hA_ne hB_closed hB_ne hAB x).ne'

private lemma granasUrysohn_mem_Icc {A B : Set X} (hA_closed : IsClosed A) (hA_ne : A.Nonempty)
    (hB_closed : IsClosed B) (hB_ne : B.Nonempty) (hAB : Disjoint A B) (x : X) :
    granasUrysohn A B x ∈ Icc (0 : ℝ) 1 := by
  have hpos : 0 < infDist x A + infDist x B :=
    infDist_add_infDist_pos hA_closed hA_ne hB_closed hB_ne hAB x
  refine ⟨div_nonneg infDist_nonneg hpos.le, (div_le_one hpos).2 ?_⟩
  linarith [infDist_nonneg (x := x) (s := B)]

private lemma granasUrysohn_eq_zero_of_mem {A B : Set X} {x : X} (hx : x ∈ A) :
    granasUrysohn A B x = 0 := by
  simp [granasUrysohn, infDist_zero_of_mem hx]

private lemma granasUrysohn_eq_one_of_mem {A B : Set X} (hA_closed : IsClosed A)
    (hA_ne : A.Nonempty) (hAB : Disjoint A B) {x : X} (hx : x ∈ B) :
    granasUrysohn A B x = 1 := by
  have hx_notA : x ∉ A := disjoint_right.1 hAB hx
  have hApos : 0 < infDist x A := (hA_closed.notMem_iff_infDist_pos hA_ne).1 hx_notA
  simp [granasUrysohn, infDist_zero_of_mem hx, div_self hApos.ne']

end MetricUrysohn

section LeraySchauderAlternative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isClosed_homotopySet {U : Set E} {w₀ : E} {Q : E → E}
    (hQ_cont : ContinuousOn Q (closure U)) :
    IsClosed {u ∈ closure U | ∃ θ ∈ Icc (0 : ℝ) 1, u = (1 - θ) • w₀ + θ • Q u} := by
  refine IsSeqClosed.isClosed fun u p hu hp ↦ ?_
  have hp_cl : p ∈ closure U :=
    isClosed_closure.mem_of_tendsto hp (Eventually.of_forall fun n ↦ (hu n).1)
  choose θ hθ_mem hθ_eq using fun n ↦ (hu n).2
  obtain ⟨θ₀, hθ₀_mem, φ, hφ, hθ_lim⟩ := isCompact_Icc.tendsto_subseq hθ_mem
  have hu_sub : Tendsto (u ∘ φ) atTop (𝓝 p) := hp.comp hφ.tendsto_atTop
  have hQ_lim : Tendsto (fun k ↦ Q (u (φ k))) atTop (𝓝 (Q p)) :=
    (hQ_cont p hp_cl).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hu_sub, Eventually.of_forall fun k ↦ (hu (φ k)).1⟩)
  have hcomb_lim : Tendsto (fun k ↦ (1 - θ (φ k)) • w₀ + θ (φ k) • Q (u (φ k))) atTop
      (𝓝 ((1 - θ₀) • w₀ + θ₀ • Q p)) :=
    ((tendsto_const_nhds.sub hθ_lim).smul_const w₀).add (hθ_lim.smul hQ_lim)
  have hcomb_p : Tendsto (fun k ↦ (1 - θ (φ k)) • w₀ + θ (φ k) • Q (u (φ k))) atTop (𝓝 p) :=
    hu_sub.congr fun k ↦ hθ_eq (φ k)
  exact ⟨hp_cl, θ₀, hθ₀_mem, tendsto_nhds_unique hcomb_p hcomb_lim⟩

private lemma disjoint_relBoundary_homotopySet {U : Set E} {w₀ : E} {Q : E → E} (hw₀ : w₀ ∈ U)
    (h_no_fix : ¬ ∃ u ∈ closure U, IsFixedPt Q u)
    (h_no_bd : ¬ ∃ t ∈ Ioo (0 : ℝ) 1, ∃ u ∈ closure U \ U, u = (1 - t) • w₀ + t • Q u) :
    Disjoint (closure U \ U)
      {u ∈ closure U | ∃ θ ∈ Icc (0 : ℝ) 1, u = (1 - θ) • w₀ + θ • Q u} := by
  rw [disjoint_left]
  rintro u ⟨hu_cl, hu_notU⟩ ⟨_, θ, ⟨hθ0, hθ1⟩, hu_eq⟩
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · rw [sub_zero, one_smul, zero_smul, add_zero] at hu_eq
    exact hu_notU (hu_eq ▸ hw₀)
  · rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt1
    · rw [sub_self, zero_smul, one_smul, zero_add] at hu_eq
      exact h_no_fix ⟨u, hu_cl, hu_eq.symm⟩
    · exact h_no_bd ⟨θ, ⟨hθ_pos, hθ_lt1⟩, u, ⟨hu_cl, hu_notU⟩, hu_eq⟩

/-- **Granas--Dugundji nonlinear Leray--Schauder alternative** (general anchored form): let
$W \subseteq E$ be a closed convex subset of a real normed space, let $U \subseteq W$ be relatively
open in $W$ with anchor $w_0 \in U$, and let $Q : E \to E$ be continuous on $\overline{U}$ with
$Q(\overline{U}) \subseteq W$ and compact $\overline{Q(\overline{U})}$. Then either $Q$ has a fixed
point in $\overline{U}$, or there exist $t \in (0, 1)$ and $u \in \overline{U} \setminus U$ solving
$u = (1 - t) w_0 + t Q(u)$. Neither completeness of $E$, boundedness or convexity of $U$, nor
nonemptiness of $\mathrm{int}(W)$ is required. -/
theorem leraySchauderAlternative_closedConvex_anchor {W U : Set E} {w₀ : E} {Q : E → E}
    (hW_closed : IsClosed W) (hW_conv : Convex ℝ W) (hUW : U ⊆ W)
    (hU_open : IsOpen (((↑) : W → E) ⁻¹' U)) (hw₀ : w₀ ∈ U)
    (hQ_cont : ContinuousOn Q (closure U)) (hQ_maps : MapsTo Q (closure U) W)
    (hQ_comp : IsCompact (closure (Q '' closure U))) :
    (∃ u ∈ closure U, IsFixedPt Q u) ∨
      (∃ t ∈ Ioo (0 : ℝ) 1, ∃ u ∈ closure U \ U, u = (1 - t) • w₀ + t • Q u) := by
  classical
  set A : Set E := closure U \ U
  rcases A.eq_empty_or_nonempty with hA_empty | hA_ne
  · have hUW_eq : U = W :=
      eq_of_convex_of_isOpen_preimage_subtype_of_closure_diff_empty hW_conv hUW hU_open
        ⟨w₀, hw₀⟩ hA_empty
    have hcl_eq : closure U = W := by rw [hUW_eq, hW_closed.closure_eq]
    rw [hcl_eq] at hQ_cont hQ_maps hQ_comp ⊢
    exact Or.inl (TauCeti.schauderFixedPoint_closedConvex_continuousOn hW_closed hW_conv
      ⟨w₀, hUW hw₀⟩ hQ_cont hQ_maps hQ_comp)
  · by_contra h_neither
    push Not at h_neither
    obtain ⟨h_no_fix, h_no_bd⟩ := h_neither
    have h_no_fix' : ¬ ∃ u ∈ closure U, IsFixedPt Q u := fun ⟨u, hu, hfix⟩ ↦ h_no_fix u hu hfix
    have h_no_bd' : ¬ ∃ t ∈ Ioo (0 : ℝ) 1, ∃ u ∈ closure U \ U, u = (1 - t) • w₀ + t • Q u :=
      fun ⟨t, ht, u, hu, heq⟩ ↦ h_no_bd t ht u hu heq
    set B : Set E := {u ∈ closure U | ∃ θ ∈ Icc (0 : ℝ) 1, u = (1 - θ) • w₀ + θ • Q u}
    have hA_closed : IsClosed A :=
      isClosed_closure_diff_of_isOpen_preimage_subtype hW_closed hUW hU_open
    have hB_closed : IsClosed B := isClosed_homotopySet hQ_cont
    have hB_ne : B.Nonempty :=
      ⟨w₀, subset_closure hw₀, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    have hAB : Disjoint A B := disjoint_relBoundary_homotopySet hw₀ h_no_fix' h_no_bd'
    let μ : E → ℝ := granasUrysohn A B
    have hμ_cont : Continuous μ :=
      continuous_granasUrysohn hA_closed hA_ne hB_closed hB_ne hAB
    have hμ_Icc : ∀ x, μ x ∈ Icc (0 : ℝ) 1 :=
      granasUrysohn_mem_Icc hA_closed hA_ne hB_closed hB_ne hAB
    let F : E → E := fun x ↦ if x ∈ closure U then (1 - μ x) • w₀ + μ x • Q x else w₀
    have hF_on_cl : EqOn F (fun x ↦ (1 - μ x) • w₀ + μ x • Q x) (closure U) :=
      fun x hx ↦ by simp [F, hx]
    have hF_on_diff : EqOn F (fun _ ↦ w₀) (W \ U) := by
      intro x hx
      by_cases hx_cl : x ∈ closure U
      · have hxA : x ∈ A := ⟨hx_cl, hx.2⟩
        have hμ0 : μ x = 0 := granasUrysohn_eq_zero_of_mem hxA
        simp [F, hx_cl, hμ0]
      · simp [F, hx_cl]
    have hW_union : closure U ∪ (W \ U) = W := by
      refine Subset.antisymm (union_subset (closure_minimal hUW hW_closed) sdiff_subset)
        fun x hxW ↦ ?_
      by_cases hxU : x ∈ U
      · exact Or.inl (subset_closure hxU)
      · exact Or.inr ⟨hxW, hxU⟩
    have hF_cont_cl : ContinuousOn F (closure U) :=
      (((continuousOn_const.sub hμ_cont.continuousOn).smul continuousOn_const).add
        (hμ_cont.continuousOn.smul hQ_cont)).congr hF_on_cl
    have hF_cont_diff : ContinuousOn F (W \ U) := continuousOn_const.congr hF_on_diff
    have hF_cont : ContinuousOn F W := by
      rw [← hW_union]
      exact hF_cont_cl.union_of_isClosed hF_cont_diff isClosed_closure
        (isClosed_diff_of_isOpen_preimage_subtype hW_closed hU_open)
    have hF_maps : MapsTo F W W := by
      intro x _
      by_cases hx_cl : x ∈ closure U
      · simp only [F, hx_cl, ↓reduceIte]
        have hμx := hμ_Icc x
        exact hW_conv (hUW hw₀) (hQ_maps hx_cl) (sub_nonneg.2 hμx.2) hμx.1 (sub_add_cancel 1 _)
      · simp [F, hx_cl, hUW hw₀]
    set K : Set E := closure (Q '' closure U)
    let Φ : ℝ × E → E := fun p ↦ (1 - p.1) • w₀ + p.1 • p.2
    have hΦ_cont : Continuous Φ :=
      ((continuous_const.sub continuous_fst).smul continuous_const).add
        (continuous_fst.smul continuous_snd)
    have hM_comp : IsCompact (Φ '' (Icc (0 : ℝ) 1 ×ˢ K)) :=
      (isCompact_Icc.prod hQ_comp).image hΦ_cont
    have hF_sub_M : F '' W ⊆ Φ '' (Icc (0 : ℝ) 1 ×ˢ K) := by
      rintro _ ⟨x, -, rfl⟩
      by_cases hx_cl : x ∈ closure U
      · refine ⟨(μ x, Q x), ⟨hμ_Icc x, subset_closure (mem_image_of_mem Q hx_cl)⟩, ?_⟩
        simp [Φ, F, hx_cl]
      · refine ⟨(0, Q w₀), ⟨⟨le_rfl, zero_le_one⟩,
          subset_closure (mem_image_of_mem Q (subset_closure hw₀))⟩, ?_⟩
        simp [Φ, F, hx_cl]
    have hF_comp : IsCompact (closure (F '' W)) :=
      hM_comp.of_isClosed_subset isClosed_closure (closure_minimal hF_sub_M hM_comp.isClosed)
    obtain ⟨x, hxW, hfix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn hW_closed hW_conv
      ⟨w₀, hUW hw₀⟩ hF_cont hF_maps hF_comp
    have hxU : x ∈ U := by
      by_contra hx_notU
      have hFx : F x = w₀ := hF_on_diff ⟨hxW, hx_notU⟩
      have hxeq : x = w₀ := hfix.eq.symm.trans hFx
      exact hx_notU (hxeq ▸ hw₀)
    have hx_cl : x ∈ closure U := subset_closure hxU
    have hx_eq : x = (1 - μ x) • w₀ + μ x • Q x := hfix.eq.symm.trans (hF_on_cl hx_cl)
    have hxB : x ∈ B := ⟨hx_cl, μ x, hμ_Icc x, hx_eq⟩
    have hμ1 : μ x = 1 := granasUrysohn_eq_one_of_mem hA_closed hA_ne hAB hxB
    rw [hμ1, sub_self, zero_smul, one_smul, zero_add] at hx_eq
    exact h_no_fix x hx_cl hx_eq.symm

/-- **Boundary non-escape fixed-point principle** (general anchored form): if $W \subseteq E$ is a
closed convex subset of a real normed space, $U \subseteq W$ is relatively open in $W$ with
$w_0 \in U$, $Q : E \to E$ is continuous on $\overline{U}$ with $Q(\overline{U}) \subseteq W$ and
compact $\overline{Q(\overline{U})}$, and no $u \in \overline{U} \setminus U$ solves
$u = (1 - t) w_0 + t Q(u)$ for $t \in (0, 1)$, then $Q$ has a fixed point in $\overline{U}$. -/
theorem exists_fixedPoint_of_leraySchauderAlternative_closedConvex_anchor
    {W U : Set E} {w₀ : E} {Q : E → E}
    (hW_closed : IsClosed W) (hW_conv : Convex ℝ W) (hUW : U ⊆ W)
    (hU_open : IsOpen (((↑) : W → E) ⁻¹' U)) (hw₀ : w₀ ∈ U)
    (hQ_cont : ContinuousOn Q (closure U)) (hQ_maps : MapsTo Q (closure U) W)
    (hQ_comp : IsCompact (closure (Q '' closure U)))
    (hbd : ∀ u ∈ closure U \ U, ∀ t ∈ Ioo (0 : ℝ) 1, u ≠ (1 - t) • w₀ + t • Q u) :
    ∃ u ∈ closure U, IsFixedPt Q u :=
  (leraySchauderAlternative_closedConvex_anchor hW_closed hW_conv hUW hU_open hw₀
    hQ_cont hQ_maps hQ_comp).resolve_right fun ⟨t, ht, u, hu, heq⟩ ↦ hbd u hu t ht heq

/-- **Granas--Dugundji nonlinear Leray--Schauder alternative** (zero-anchored form): let
$W \subseteq E$ be a closed convex subset of a real normed space, let $U \subseteq W$ be relatively
open in $W$ with $0 \in U$, and let $Q : E \to E$ be continuous on $\overline{U}$ with
$Q(\overline{U}) \subseteq W$ and compact $\overline{Q(\overline{U})}$. Then either $Q$ has a fixed
point in $\overline{U}$, or there exist $t \in (0, 1)$ and $u \in \overline{U} \setminus U$ solving
$u = t Q(u)$. -/
theorem leraySchauderAlternative_closedConvex {W U : Set E} {Q : E → E}
    (hW_closed : IsClosed W) (hW_conv : Convex ℝ W) (hUW : U ⊆ W)
    (hU_open : IsOpen (((↑) : W → E) ⁻¹' U)) (h0 : (0 : E) ∈ U)
    (hQ_cont : ContinuousOn Q (closure U)) (hQ_maps : MapsTo Q (closure U) W)
    (hQ_comp : IsCompact (closure (Q '' closure U))) :
    (∃ u ∈ closure U, IsFixedPt Q u) ∨
      (∃ t ∈ Ioo (0 : ℝ) 1, ∃ u ∈ closure U \ U, u = t • Q u) := by
  rcases leraySchauderAlternative_closedConvex_anchor hW_closed hW_conv hUW hU_open h0
      hQ_cont hQ_maps hQ_comp with hfix | ⟨t, ht, u, hu, heq⟩
  · exact Or.inl hfix
  · rw [smul_zero, zero_add] at heq
    exact Or.inr ⟨t, ht, u, hu, heq⟩

/-- **Boundary non-escape fixed-point principle** (zero-anchored form): if $W \subseteq E$ is a
closed convex subset of a real normed space, $U \subseteq W$ is relatively open in $W$ with
$0 \in U$, $Q : E \to E$ is continuous on $\overline{U}$ with $Q(\overline{U}) \subseteq W$ and
compact $\overline{Q(\overline{U})}$, and no $u \in \overline{U} \setminus U$ solves $u = t Q(u)$
for $t \in (0, 1)$, then $Q$ has a fixed point in $\overline{U}$. -/
theorem exists_fixedPoint_of_leraySchauderAlternative_closedConvex {W U : Set E} {Q : E → E}
    (hW_closed : IsClosed W) (hW_conv : Convex ℝ W) (hUW : U ⊆ W)
    (hU_open : IsOpen (((↑) : W → E) ⁻¹' U)) (h0 : (0 : E) ∈ U)
    (hQ_cont : ContinuousOn Q (closure U)) (hQ_maps : MapsTo Q (closure U) W)
    (hQ_comp : IsCompact (closure (Q '' closure U)))
    (hbd : ∀ u ∈ closure U \ U, ∀ t ∈ Ioo (0 : ℝ) 1, u ≠ t • Q u) :
    ∃ u ∈ closure U, IsFixedPt Q u :=
  (leraySchauderAlternative_closedConvex hW_closed hW_conv hUW hU_open h0
    hQ_cont hQ_maps hQ_comp).resolve_right fun ⟨t, ht, u, hu, heq⟩ ↦ hbd u hu t ht heq

/-- **Nonlinear Leray--Schauder alternative on an ambient open set** (anchored at $w_0 \in V$): for
any open subset $V \subseteq E$ of a real normed space (not necessarily convex, connected, or
bounded) containing $w_0$ and any map $Q : E \to E$ continuous on $\overline{V}$ with compact
$\overline{Q(\overline{V})}$, either $Q$ has a fixed point in $\overline{V}$ or there exist
$t \in (0, 1)$ and $u \in \partial V$ solving $u = (1 - t) w_0 + t Q(u)$. -/
theorem leraySchauderAlternative_isOpen_anchor {V : Set E} {w₀ : E} {Q : E → E}
    (hV_open : IsOpen V) (hw₀ : w₀ ∈ V) (hQ_cont : ContinuousOn Q (closure V))
    (hQ_comp : IsCompact (closure (Q '' closure V))) :
    (∃ u ∈ closure V, IsFixedPt Q u) ∨
      (∃ t ∈ Ioo (0 : ℝ) 1, ∃ u ∈ frontier V, u = (1 - t) • w₀ + t • Q u) := by
  rw [hV_open.frontier_eq]
  exact leraySchauderAlternative_closedConvex_anchor isClosed_univ convex_univ (subset_univ V)
    (isOpen_preimage_subtype_univ_iff.2 hV_open) hw₀ hQ_cont (mapsTo_univ Q (closure V)) hQ_comp

/-- **Nonlinear Leray--Schauder alternative on an ambient open set** ($0 \in V$): for any open
subset $V \subseteq E$ of a real normed space (not necessarily convex, connected, or bounded)
containing $0$ and any map $Q : E \to E$ continuous on $\overline{V}$ with compact
$\overline{Q(\overline{V})}$, either $Q$ has a fixed point in $\overline{V}$ or there exist
$t \in (0, 1)$ and $u \in \partial V$ solving $u = t Q(u)$. -/
theorem leraySchauderAlternative_isOpen {V : Set E} {Q : E → E}
    (hV_open : IsOpen V) (h0 : (0 : E) ∈ V) (hQ_cont : ContinuousOn Q (closure V))
    (hQ_comp : IsCompact (closure (Q '' closure V))) :
    (∃ u ∈ closure V, IsFixedPt Q u) ∨
      (∃ t ∈ Ioo (0 : ℝ) 1, ∃ u ∈ frontier V, u = t • Q u) := by
  rw [hV_open.frontier_eq]
  exact leraySchauderAlternative_closedConvex isClosed_univ convex_univ (subset_univ V)
    (isOpen_preimage_subtype_univ_iff.2 hV_open) h0 hQ_cont (mapsTo_univ Q (closure V)) hQ_comp

/-- **Fixed-point principle on an ambient open set** ($0 \in V$): if $V \subseteq E$ is open with
$0 \in V$, $Q : E \to E$ is continuous on $\overline{V}$ with compact $\overline{Q(\overline{V})}$,
and no $u \in \partial V$ solves $u = t Q(u)$ for $t \in (0, 1)$, then $Q$ has a fixed point in
$\overline{V}$. -/
theorem exists_fixedPoint_of_leraySchauderAlternative_isOpen {V : Set E} {Q : E → E}
    (hV_open : IsOpen V) (h0 : (0 : E) ∈ V) (hQ_cont : ContinuousOn Q (closure V))
    (hQ_comp : IsCompact (closure (Q '' closure V)))
    (hbd : ∀ u ∈ frontier V, ∀ t ∈ Ioo (0 : ℝ) 1, u ≠ t • Q u) :
    ∃ u ∈ closure V, IsFixedPt Q u :=
  (leraySchauderAlternative_isOpen hV_open h0 hQ_cont hQ_comp).resolve_right
    fun ⟨t, ht, u, hu, heq⟩ ↦ hbd u hu t ht heq

/-- **Nonlinear Leray--Schauder alternative on a closed ball**: for any $R > 0$ in a real normed
space $E$ and any $Q : E \to E$ continuous on $\overline{B}(0, R)$ with compact
$\overline{Q(\overline{B}(0, R))}$, either $Q$ has a fixed point in $\overline{B}(0, R)$ or there
exist $t \in (0, 1)$ and $u \in S(0, R)$ solving $u = t Q(u)$ (without any `[Nontrivial E]` or
completeness hypothesis). -/
theorem leraySchauderAlternative_ball {R : ℝ} {Q : E → E} (hR : 0 < R)
    (hQ_cont : ContinuousOn Q (closedBall 0 R))
    (hQ_comp : IsCompact (closure (Q '' closedBall 0 R))) :
    (∃ u ∈ closedBall 0 R, IsFixedPt Q u) ∨
      (∃ t ∈ Ioo (0 : ℝ) 1, ∃ u ∈ sphere 0 R, u = t • Q u) := by
  have hsub : closure (ball (0 : E) R) ⊆ closedBall 0 R := closure_ball_subset_closedBall
  have hcomp_ball : IsCompact (closure (Q '' closure (ball (0 : E) R))) :=
    hQ_comp.of_isClosed_subset isClosed_closure (closure_mono (image_mono hsub))
  rcases leraySchauderAlternative_isOpen isOpen_ball (mem_ball_self hR)
      (hQ_cont.mono hsub) hcomp_ball with ⟨u, hu, hfix⟩ | ⟨t, ht, u, hu_fr, heq⟩
  · exact Or.inl ⟨u, hsub hu, hfix⟩
  · exact Or.inr ⟨t, ht, u, frontier_ball_subset_sphere hu_fr, heq⟩

/-- **Fixed-point principle on a closed ball** via the Leray--Schauder alternative: if $R > 0$,
$Q : E \to E$ is continuous on $\overline{B}(0, R)$ with compact $\overline{Q(\overline{B}(0, R))}$,
and no $u \in S(0, R)$ solves $u = t Q(u)$ for $t \in (0, 1)$, then $Q$ has a fixed point in
$\overline{B}(0, R)$. -/
theorem exists_fixedPoint_of_leraySchauderAlternative_ball {R : ℝ} {Q : E → E} (hR : 0 < R)
    (hQ_cont : ContinuousOn Q (closedBall 0 R))
    (hQ_comp : IsCompact (closure (Q '' closedBall 0 R)))
    (hbd : ∀ u ∈ sphere 0 R, ∀ t ∈ Ioo (0 : ℝ) 1, u ≠ t • Q u) :
    ∃ u ∈ closedBall 0 R, IsFixedPt Q u :=
  (leraySchauderAlternative_ball hR hQ_cont hQ_comp).resolve_right
    fun ⟨t, ht, u, hu, heq⟩ ↦ hbd u hu t ht heq

end LeraySchauderAlternative

section WitnessesAndSharpness

/-- **Boundary-anchor cone witness**: on the closed convex cone $W = [0, \infty) \subseteq
\mathbb{R}$ and its relatively open subset $U = [0, 2) = W \cap (-\infty, 2)$, the anchor $0 \in U$
lies outside the ambient interior $\mathrm{int}(W) = (0, \infty)$, yet the map $Q(x) = 1 / (1 + x)$
satisfies every hypothesis of `exists_fixedPoint_of_leraySchauderAlternative_closedConvex` and
admits a fixed point in $\overline{U} = [0, 2]$. -/
theorem exists_witness_leraySchauderAlternative_cone_boundaryAnchor :
    let W : Set ℝ := Ici 0
    let U : Set ℝ := Ico 0 2
    let Q : ℝ → ℝ := fun x ↦ 1 / (1 + x)
    IsClosed W ∧ Convex ℝ W ∧ U ⊆ W ∧ IsOpen (((↑) : W → ℝ) ⁻¹' U) ∧
      (0 : ℝ) ∈ U ∧ (0 : ℝ) ∉ interior W ∧
      ContinuousOn Q (closure U) ∧ MapsTo Q (closure U) W ∧
      IsCompact (closure (Q '' closure U)) ∧
      (∀ u ∈ closure U \ U, ∀ t ∈ Ioo (0 : ℝ) 1, u ≠ t • Q u) ∧
      ∃ u ∈ Icc (0 : ℝ) 2, IsFixedPt Q u := by
  dsimp only
  set W : Set ℝ := Ici 0
  set U : Set ℝ := Ico 0 2
  let Q : ℝ → ℝ := fun x ↦ 1 / (1 + x)
  have hUW : U ⊆ W := Ico_subset_Ici_self
  have hU_open : IsOpen (((↑) : W → ℝ) ⁻¹' U) := by
    rw [isOpen_preimage_subtype_iff hUW]
    refine ⟨Iio 2, isOpen_Iio, ?_⟩
    ext x
    simp [W, U]
  have h0U : (0 : ℝ) ∈ U := by norm_num [U]
  have h0_not_int : (0 : ℝ) ∉ interior W := by
    rw [interior_Ici]
    simp
  have hclU : closure U = Icc 0 2 := closure_Ico (by norm_num)
  have hQ_cont : ContinuousOn Q (closure U) := by
    rw [hclU]
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      fun x hx ↦ by linarith [hx.1]
  have hQ_maps : MapsTo Q (closure U) W := by
    rw [hclU]
    intro x hx
    change 0 ≤ 1 / (1 + x)
    have hpos : 0 < 1 + x := by linarith [hx.1]
    exact div_nonneg zero_le_one hpos.le
  have himg_comp : IsCompact (Q '' closure U) := by
    rw [hclU]
    exact isCompact_Icc.image_of_continuousOn (by rwa [← hclU])
  have hQ_comp : IsCompact (closure (Q '' closure U)) := by
    rwa [himg_comp.isClosed.closure_eq]
  have hbd : ∀ u ∈ closure U \ U, ∀ t ∈ Ioo (0 : ℝ) 1, u ≠ t • Q u := by
    rw [hclU]
    intro u ⟨hu_cl, hu_not⟩ t ⟨ht0, ht1⟩ heq
    have hu2 : u = 2 := by
      have hnot_lt : ¬ u < 2 := fun hlt ↦ hu_not ⟨hu_cl.1, hlt⟩
      linarith [hu_cl.2]
    subst hu2
    simp only [Q, smul_eq_mul] at heq
    linarith
  refine ⟨isClosed_Ici, convex_Ici 0, hUW, hU_open, h0U, h0_not_int, hQ_cont, hQ_maps, hQ_comp,
    hbd, ?_⟩
  rw [← hclU]
  exact exists_fixedPoint_of_leraySchauderAlternative_closedConvex isClosed_Ici (convex_Ici 0)
    hUW hU_open h0U hQ_cont hQ_maps hQ_comp hbd

/-- **Disconnected non-convex ambient-open witness**: the open set
$V = (-1, 1) \cup (2, 4) \subseteq \mathbb{R}$ contains $0$ and is neither convex nor connected, yet
$Q(x) = (1 / 2) \sin x$ satisfies every hypothesis of
`exists_fixedPoint_of_leraySchauderAlternative_isOpen` and admits a fixed point in $\overline{V}$.
-/
theorem exists_witness_leraySchauderAlternative_disconnected_isOpen :
    let V : Set ℝ := Ioo (-1 : ℝ) 1 ∪ Ioo 2 4
    let Q : ℝ → ℝ := fun x ↦ (1 / 2) * Real.sin x
    IsOpen V ∧ (0 : ℝ) ∈ V ∧ ¬ Convex ℝ V ∧
      ContinuousOn Q (closure V) ∧ IsCompact (closure (Q '' closure V)) ∧
      (∀ u ∈ frontier V, ∀ t ∈ Ioo (0 : ℝ) 1, u ≠ t • Q u) ∧
      ∃ u ∈ closure V, IsFixedPt Q u := by
  dsimp only
  set V : Set ℝ := Ioo (-1 : ℝ) 1 ∪ Ioo 2 4
  let Q : ℝ → ℝ := fun x ↦ (1 / 2) * Real.sin x
  have hV_open : IsOpen V := isOpen_Ioo.union isOpen_Ioo
  have h0V : (0 : ℝ) ∈ V := Or.inl (by norm_num)
  have hV_not_conv : ¬ Convex ℝ V := by
    intro hconv
    have h3V : (3 : ℝ) ∈ V := Or.inr (by norm_num)
    have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (3 : ℝ) ∈ V :=
      hconv h0V h3V (by norm_num) (by norm_num) (by norm_num)
    norm_num [V] at hmid
  have hQ_cont : Continuous Q := continuous_const.mul Real.continuous_sin
  have hQ_sub : Q '' closure V ⊆ Icc (-1 / 2 : ℝ) (1 / 2) := by
    rintro _ ⟨x, -, rfl⟩
    have hsin : -1 ≤ Real.sin x ∧ Real.sin x ≤ 1 := abs_le.1 (Real.abs_sin_le_one x)
    exact ⟨by dsimp [Q]; linarith, by dsimp [Q]; linarith⟩
  have hQ_comp : IsCompact (closure (Q '' closure V)) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hQ_sub isClosed_Icc)
  have hbd : ∀ u ∈ frontier V, ∀ t ∈ Ioo (0 : ℝ) 1, u ≠ t • Q u := by
    intro u hu_fr t ⟨ht0, ht1⟩ heq
    rw [hV_open.frontier_eq] at hu_fr
    have hu_not_Ioo : u ∉ Ioo (-1 : ℝ) 1 := fun hu_in ↦ hu_fr.2 (Or.inl hu_in)
    have habs_u : 1 ≤ |u| := by
      by_contra hlt
      push Not at hlt
      exact hu_not_Ioo (abs_lt.1 hlt)
    have habs_rhs : |t • Q u| < 1 := by
      simp only [Q, smul_eq_mul, abs_mul, abs_of_pos ht0]
      have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [hhalf]
      nlinarith [Real.abs_sin_le_one u, abs_nonneg (Real.sin u)]
    rw [heq] at habs_u
    linarith
  exact ⟨hV_open, h0V, hV_not_conv, hQ_cont.continuousOn, hQ_comp, hbd,
    exists_fixedPoint_of_leraySchauderAlternative_isOpen hV_open h0V hQ_cont.continuousOn
      hQ_comp hbd⟩

/-- **Sharpness of the anchor hypothesis $0 \in U$**: on $W = \mathbb{R}$ and $U = (1, 3)$, the
constant map $Q(x) = 0$ satisfies every hypothesis of `leraySchauderAlternative_closedConvex` except
$0 \in U$, yet neither alternative holds. -/
theorem exists_counterexample_leraySchauderAlternative_without_zero_mem :
    ∃ (W U : Set ℝ) (Q : ℝ → ℝ),
      IsClosed W ∧ Convex ℝ W ∧ U ⊆ W ∧ IsOpen (((↑) : W → ℝ) ⁻¹' U) ∧ U.Nonempty ∧
        ContinuousOn Q (closure U) ∧ MapsTo Q (closure U) W ∧
        IsCompact (closure (Q '' closure U)) ∧
        (¬ ∃ u ∈ closure U, IsFixedPt Q u) ∧
        (¬ ∃ t ∈ Ioo (0 : ℝ) 1, ∃ u ∈ closure U \ U, u = t • Q u) := by
  refine ⟨univ, Ioo 1 3, fun _ ↦ 0, isClosed_univ, convex_univ, subset_univ _,
    isOpen_preimage_subtype_univ_iff.2 isOpen_Ioo, ⟨2, by norm_num⟩, continuousOn_const,
    mapsTo_univ _ _, ?_, ?_, ?_⟩
  · exact (isCompact_singleton (x := (0 : ℝ))).of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ ⟨_, _, hy⟩ ↦ hy.symm) isClosed_singleton)
  · rintro ⟨u, hu, hfix⟩
    rw [closure_Ioo (by norm_num)] at hu
    have hu0 : (0 : ℝ) = u := hfix
    linarith [hu.1]
  · rintro ⟨t, -, u, ⟨hu, -⟩, heq⟩
    rw [closure_Ioo (by norm_num)] at hu
    simp only [smul_zero] at heq
    linarith [hu.1]

/-- **Sharpness of convexity of $W$**: on the non-convex closed set $W = \{0, 2\} \subseteq
\mathbb{R}$ and relatively open subset $U = \{0\} = W \cap (-\infty, 1)$, the constant map
$Q(x) = 2$ satisfies every hypothesis of `leraySchauderAlternative_closedConvex` except
`Convex ℝ W` (including $0 \in U$), yet neither alternative holds. -/
theorem exists_counterexample_leraySchauderAlternative_without_convex :
    ∃ (W U : Set ℝ) (Q : ℝ → ℝ),
      IsClosed W ∧ U ⊆ W ∧ IsOpen (((↑) : W → ℝ) ⁻¹' U) ∧ (0 : ℝ) ∈ U ∧
        ContinuousOn Q (closure U) ∧ MapsTo Q (closure U) W ∧
        IsCompact (closure (Q '' closure U)) ∧ ¬ Convex ℝ W ∧
        (¬ ∃ u ∈ closure U, IsFixedPt Q u) ∧
        (¬ ∃ t ∈ Ioo (0 : ℝ) 1, ∃ u ∈ closure U \ U, u = t • Q u) := by
  let W : Set ℝ := {0, 2}
  let U : Set ℝ := {0}
  have hW_closed : IsClosed W := (Set.finite_singleton 2 |>.insert 0).isClosed
  have hUW : U ⊆ W := singleton_subset_iff.2 (mem_insert 0 {2})
  have hU_open : IsOpen (((↑) : W → ℝ) ⁻¹' U) := by
    rw [isOpen_preimage_subtype_iff hUW]
    refine ⟨Iio 1, isOpen_Iio, ?_⟩
    ext x
    simp only [W, U, mem_singleton_iff, mem_inter_iff, mem_insert_iff, mem_Iio]
    constructor
    · rintro rfl
      norm_num
    · rintro ⟨rfl | rfl, hx⟩
      · rfl
      · norm_num at hx
  refine ⟨W, U, fun _ ↦ 2, hW_closed, hUW, hU_open, mem_singleton 0, continuousOn_const,
    fun _ _ ↦ Or.inr (mem_singleton 2), ?_, ?_, ?_, ?_⟩
  · exact (isCompact_singleton (x := (2 : ℝ))).of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ ⟨_, _, hy⟩ ↦ hy.symm) isClosed_singleton)
  · intro hconv
    have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ) ∈ W :=
      hconv (Or.inl rfl) (Or.inr (mem_singleton 2)) (by norm_num) (by norm_num) (by norm_num)
    norm_num [W] at hmid
  · rintro ⟨u, hu, hfix⟩
    rw [closure_singleton] at hu
    have hu2 : (2 : ℝ) = u := hfix
    norm_num [mem_singleton_iff.1 hu] at hu2
  · rintro ⟨_, _, u, ⟨hu_cl, hu_not⟩, -⟩
    rw [closure_singleton] at hu_cl
    exact hu_not hu_cl

end WitnessesAndSharpness

end FixedPoint
