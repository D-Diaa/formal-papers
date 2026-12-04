/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.HilbertMetric.Cone
public import Mathlib.Analysis.Convex.Hull
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Hilbert and Thompson Metrics on Bounded Open Convex Domains

Given a bounded open convex subset $D$ of a real normed space $V$, homogenization embeds $D$ into
the unit slice $\{p \in V \times \mathbb{R} \mid p_2 = 1\}$ of the closed normal pointed cone
\[
  K_D = \{(x, t) \in V \times \mathbb{R} \mid t > 0,\; t^{-1} x \in \overline{\mathrm{conv}(D)}\}
        \cup \{(0, 0)\}.
\]
The induced Hilbert and Thompson distances on $D$,
\[
  d_{H,D}(x, y) = d_H^{K_D}((x, 1), (y, 1)), \qquad
  d_{T,D}(x, y) = d_T^{K_D}((x, 1), (y, 1)),
\]
equip $D$ with metric space structures (`PaperLib.Metric.HilbertDomain D`,
`PaperLib.Metric.ThompsonDomain D`) that are bi-Lipschitz equivalent
($d_{H,D} / 2 \le d_{T,D} \le d_{H,D}$), satisfy Condition~(C) along affine segments, induce the
norm subspace topology on $D$, and are complete whenever $V$ is a Banach space. Moreover, for
distinct $x, y \in D$, $d_{H,D}(x, y)$ coincides with the classical cross-ratio formula determined
by the unique boundary intersections $a, b \in \partial D$ of the line through $x$ and $y$,
reparametrized straight-line segments make `PaperLib.Metric.HilbertDomain D` a geodesic space
(`TauCeti.IsGeodesicSpace`), and both $d_{H,D}(x_n, w)$ and $d_{T,D}(x_n, w)$ diverge to $+\infty$
as $x_n \in D$ approaches any boundary point $\xi \in \partial D$.

## Main definitions

- `PaperLib.Metric.domainCone`: homogenized pointed cone $K_D \subseteq V \times \mathbb{R}$.
- `PaperLib.Metric.hilbertDomainDist`, `PaperLib.Metric.thompsonDomainDist`: Hilbert and Thompson
  distances on $D$.
- `PaperLib.Metric.HilbertDomain`, `PaperLib.Metric.ThompsonDomain`: metric space wrappers on $D$
  avoiding diamonds with `Subtype.metricSpace`.

## Main results

- `PaperLib.Metric.isClosed_domainCone`, `PaperLib.Metric.isNormalCone_domainCone`,
  `PaperLib.Metric.salient_domainCone`, `PaperLib.Metric.interior_domainCone`,
  `PaperLib.Metric.mem_coneSlice_domainCone_iff`: closedness, normality, interior, and slice
  identification for $K_D$.
- `PaperLib.Metric.half_hilbertDomainDist_le_thompsonDomainDist`,
  `PaperLib.Metric.thompsonDomainDist_le_hilbertDomainDist`,
  `PaperLib.Metric.hilbertDomainDist_convex_combo_le_max`,
  `PaperLib.Metric.thompsonDomainDist_convex_combo_le_max`: bi-Lipschitz bounds and Condition~(C).
- `PaperLib.Metric.HilbertDomain.isometryEquivSlice`,
  `PaperLib.Metric.ThompsonDomain.isometryEquivSlice`,
  `PaperLib.Metric.HilbertDomain.homeomorphSubtype`,
  `PaperLib.Metric.ThompsonDomain.homeomorphSubtype`,
  `PaperLib.Metric.HilbertDomain.instCompleteSpace`,
  `PaperLib.Metric.ThompsonDomain.instCompleteSpace`:
  isometries onto cone slices, norm-topology homeomorphisms, and Banach completeness.
- `PaperLib.Metric.existsUnique_frontier_left`, `PaperLib.Metric.existsUnique_frontier_right`,
  `PaperLib.Metric.hilbertDomainDist_eq_log_crossRatio`,
  `PaperLib.Metric.exists_frontier_crossRatio`:
  boundary intersections and the Hilbert cross-ratio formula.
- `PaperLib.Metric.HilbertDomain.exists_straight_isGeodesicSegment`,
  `PaperLib.Metric.HilbertDomain.instIsGeodesicSpace`: straight-line geodesics.
- `PaperLib.Metric.tendsto_thompsonDomainDist_atTop_of_tendsto_frontier`,
  `PaperLib.Metric.tendsto_hilbertDomainDist_atTop_of_tendsto_frontier`: boundary divergence.

## References

- K. Deimling, *Nonlinear Functional Analysis*, Springer, 1985, doi:10.1007/978-3-662-00547-7.
- P. J. Bushell, *Hilbert's metric and positive contraction mappings in a Banach space*,
  Arch. Rational Mech. Anal. **52** (1973), 330–338, doi:10.1007/BF00247467.
- R. D. Nussbaum, *Hilbert's projective metric and iterated nonlinear maps*, Mem. Amer. Math. Soc.
  **75** (1988), no. 391, doi:10.1090/memo/0391.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  doi:10.1007/978-3-662-12494-9.

## Tags

Hilbert metric, Thompson metric, convex domain, cross-ratio, geodesic metric space
-/

public section

open Set Filter Topology

namespace PaperLib.Metric

/-! ### Homogenized cone of a bounded open convex domain -/

section DomainCone

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The homogenized pointed cone $K_D \subseteq V \times \mathbb{R}$ over a subset $D \subseteq V$,
with carrier $\{(x, t) \mid t > 0 \wedge t^{-1} x \in \overline{\mathrm{conv}(D)}\} \cup \{0\}$.
When $D$ is convex, $\overline{\mathrm{conv}(D)} = \overline{D}$. -/
@[expose] def domainCone (D : Set V) : _root_.PointedCone ℝ (V × ℝ) where
  carrier := {p : V × ℝ | (0 < p.2 ∧ p.2⁻¹ • p.1 ∈ closure (convexHull ℝ D)) ∨ p = 0}
  zero_mem' := Or.inr rfl
  add_mem' := by
    rintro p q (⟨hp2, hp1⟩ | rfl) (⟨hq2, hq1⟩ | rfl)
    · refine Or.inl ⟨add_pos hp2 hq2, ?_⟩
      have hconv : Convex ℝ (closure (convexHull ℝ D)) := (convex_convexHull ℝ D).closure
      have hpos : 0 < p.2 + q.2 := add_pos hp2 hq2
      have hmem := hconv hp1 hq1 (div_pos hp2 hpos).le (div_pos hq2 hpos).le (by
        rw [← add_div, div_self hpos.ne'])
      have heq : (p.2 / (p.2 + q.2)) • (p.2⁻¹ • p.1) + (q.2 / (p.2 + q.2)) • (q.2⁻¹ • q.1) =
          (p.2 + q.2)⁻¹ • (p.1 + q.1) := by
        rw [smul_smul, smul_smul, smul_add]
        congr 1 <;> [congr 1; congr 1] <;> field_simp [hp2.ne', hq2.ne', hpos.ne']
      rwa [heq] at hmem
    · left; simpa using ⟨hp2, hp1⟩
    · left; simpa using ⟨hq2, hq1⟩
    · right; simp
  smul_mem' := by
    rintro ⟨c, hc⟩ p (⟨hp2, hp1⟩ | rfl)
    · rcases eq_or_lt_of_le hc with rfl | hc_pos
      · right; simp
      · refine Or.inl ⟨mul_pos hc_pos hp2, ?_⟩
        change (c * p.2)⁻¹ • (c • p.1) ∈ closure (convexHull ℝ D)
        have heq : (c * p.2)⁻¹ • (c • p.1) = p.2⁻¹ • p.1 := by
          rw [smul_smul]; congr 1; field_simp [hc_pos.ne', hp2.ne']
        rwa [heq]
    · right; simp

/-- Definitional membership characterization for `PaperLib.Metric.domainCone`. -/
theorem mem_domainCone_def (D : Set V) (p : V × ℝ) :
    p ∈ domainCone D ↔ (0 < p.2 ∧ p.2⁻¹ • p.1 ∈ closure (convexHull ℝ D)) ∨ p = 0 := Iff.rfl

/-- Membership characterization for `PaperLib.Metric.domainCone` when $D$ is convex. -/
theorem mem_domainCone_iff {D : Set V} (hD_conv : Convex ℝ D) {p : V × ℝ} :
    p ∈ domainCone D ↔ (0 < p.2 ∧ p.2⁻¹ • p.1 ∈ closure D) ∨ p = 0 := by
  rw [mem_domainCone_def, hD_conv.convexHull_eq]

/-- Nonnegativity of the second coordinate on `PaperLib.Metric.domainCone D`. -/
theorem snd_nonneg_of_mem_domainCone {D : Set V} {p : V × ℝ} (hp : p ∈ domainCone D) :
    0 ≤ ContinuousLinearMap.snd ℝ V ℝ p := by
  rcases (mem_domainCone_def D p).mp hp with ⟨hp2, _⟩ | rfl
  · exact hp2.le
  · simp

private theorem exists_radius_domainCone {D : Set V} (hD_bdd : Bornology.IsBounded D) :
    ∃ R : ℝ, 0 < R ∧ ∀ p ∈ domainCone D, 0 ≤ p.2 ∧ ‖p.1‖ ≤ R * p.2 := by
  obtain ⟨r, hr⟩ := hD_bdd.subset_closedBall (0 : V)
  let R : ℝ := max r 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsub : closure (convexHull ℝ D) ⊆ _root_.Metric.closedBall (0 : V) R :=
    closure_minimal (convexHull_min
      (hr.trans (_root_.Metric.closedBall_subset_closedBall (le_max_left _ _)))
      (convex_closedBall 0 R)) _root_.Metric.isClosed_closedBall
  refine ⟨R, hR, fun p hp ↦ ?_⟩
  rcases (mem_domainCone_def D p).mp hp with ⟨hp2, hp1⟩ | rfl
  · refine ⟨hp2.le, ?_⟩
    have hnorm : ‖p.2⁻¹ • p.1‖ ≤ R := by
      simpa [_root_.Metric.mem_closedBall, dist_zero_right] using hsub hp1
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp2).le, inv_mul_le_iff₀ hp2, mul_comm] at hnorm
    exact hnorm
  · simp

/-- For any bounded subset $D \subseteq V$, the homogenized cone `PaperLib.Metric.domainCone D`
is closed
in $V \times \mathbb{R}$. -/
theorem isClosed_domainCone {D : Set V} (hD_bdd : Bornology.IsBounded D) :
    IsClosed (domainCone D : Set (V × ℝ)) := by
  obtain ⟨R, _, hR⟩ := exists_radius_domainCone hD_bdd
  refine isSeqClosed_iff_isClosed.mp fun u p hu hlim ↦ ?_
  have h2_lim : Tendsto (fun n ↦ (u n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  have h1_lim : Tendsto (fun n ↦ (u n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have hp2_nonneg : 0 ≤ p.2 := ge_of_tendsto' h2_lim fun n ↦ (hR (u n) (hu n)).1
  have hp1_le : ‖p.1‖ ≤ R * p.2 := le_of_tendsto_of_tendsto' h1_lim.norm (h2_lim.const_mul R)
    fun n ↦ (hR (u n) (hu n)).2
  rcases eq_or_lt_of_le hp2_nonneg with hp2_zero | hp2_pos
  · right
    have hp1_zero : p.1 = 0 :=
      norm_le_zero_iff.mp (by rw [← hp2_zero, mul_zero] at hp1_le; exact hp1_le)
    exact Prod.ext hp1_zero hp2_zero.symm
  · left
    refine ⟨hp2_pos, ?_⟩
    have hev : ∀ᶠ n in atTop, 0 < (u n).2 := h2_lim.eventually (Ioi_mem_nhds hp2_pos)
    have hmem_ev : ∀ᶠ n in atTop, (u n).2⁻¹ • (u n).1 ∈ closure (convexHull ℝ D) := by
      filter_upwards [hev] with n hn
      rcases (mem_domainCone_def D (u n)).mp (hu n) with ⟨_, h⟩ | h0
      · exact h
      · exfalso; rw [h0] at hn; exact lt_irrefl 0 hn
    have hinv_lim : Tendsto (fun n ↦ (u n).2⁻¹ • (u n).1) atTop (𝓝 (p.2⁻¹ • p.1)) :=
      (h2_lim.inv₀ hp2_pos.ne').smul h1_lim
    exact isClosed_closure.mem_of_tendsto hinv_lim hmem_ev

/-- For any bounded subset $D \subseteq V$, the homogenized cone `PaperLib.Metric.domainCone D`
is a normal
cone in $V \times \mathbb{R}$. -/
theorem isNormalCone_domainCone {D : Set V} (hD_bdd : Bornology.IsBounded D) :
    PointedCone.IsNormalCone (domainCone D) := by
  obtain ⟨R, _, hbd⟩ := exists_radius_domainCone hD_bdd
  refine (PointedCone.isNormalCone_iff _).mpr
    ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun p hp q hq ↦ ?_⟩
  obtain ⟨hp2, hp1⟩ := hbd p hp
  obtain ⟨hq2, _⟩ := hbd q hq
  change max ‖p.1‖ ‖p.2‖ ≤ max R 1 * max ‖p.1 + q.1‖ ‖p.2 + q.2‖
  rw [Real.norm_of_nonneg hp2, Real.norm_of_nonneg (add_nonneg hp2 hq2)]
  have h1 : ‖p.1‖ ≤ max R 1 * (p.2 + q.2) := by
    have : R * p.2 ≤ max R 1 * p.2 := mul_le_mul_of_nonneg_right (le_max_left _ _) hp2
    have : max R 1 * p.2 ≤ max R 1 * (p.2 + q.2) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_trans zero_le_one (le_max_right _ _))
    linarith
  have h2 : p.2 ≤ max R 1 * (p.2 + q.2) := by
    nlinarith [le_max_right R (1 : ℝ)]
  exact (max_le h1 h2).trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
    (le_trans zero_le_one (le_max_right _ _)))

/-- For any bounded subset $D \subseteq V$, `PaperLib.Metric.domainCone D` is salient. -/
theorem salient_domainCone {D : Set V} (hD_bdd : Bornology.IsBounded D) :
    (domainCone D : ConvexCone ℝ (V × ℝ)).Salient :=
  (isNormalCone_domainCone hD_bdd).salient

/-- Characterization of the topological interior of `PaperLib.Metric.domainCone D` for an open
convex set
$D \subseteq V$: $\mathrm{int}(K_D) = \{(x, t) \in V \times \mathbb{R} \mid t > 0 \wedge
t^{-1} x \in D\}$. -/
theorem interior_domainCone {D : Set V} (hD_open : IsOpen D) (hD_conv : Convex ℝ D) :
    interior (domainCone D : Set (V × ℝ)) = {p : V × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ D} := by
  ext p
  constructor
  · intro hp
    obtain ⟨δ, hδ, hball⟩ := _root_.Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    have hp2_pos : 0 < p.2 := by
      have hq : (p.1, p.2 - δ / 2) ∈ domainCone D := hball <| by
        rw [_root_.Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
        simp only [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ),
          max_eq_right (half_pos hδ).le]
        linarith
      have hnonneg : 0 ≤ p.2 - δ / 2 := snd_nonneg_of_mem_domainCone hq
      linarith
    have hball_cl : _root_.Metric.ball (p.2⁻¹ • p.1) (δ / p.2) ⊆ closure D := by
      intro v hv
      rw [_root_.Metric.mem_ball, dist_eq_norm] at hv
      have hq : (p.2 • v, p.2) ∈ domainCone D := hball <| by
        rw [_root_.Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        have heq : p.2 • v - p.1 = p.2 • (v - p.2⁻¹ • p.1) := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hp2_pos.ne', one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg hp2_pos.le]
        calc p.2 * ‖v - p.2⁻¹ • p.1‖ < p.2 * (δ / p.2) := mul_lt_mul_of_pos_left hv hp2_pos
          _ = δ := mul_div_cancel₀ δ hp2_pos.ne'
      rcases (mem_domainCone_iff hD_conv).mp hq with ⟨_, hv_cl⟩ | h0
      · simpa [smul_smul, inv_mul_cancel₀ hp2_pos.ne'] using hv_cl
      · exfalso; have := congrArg Prod.snd h0; exact hp2_pos.ne' this
    have hmem_int_cl : p.2⁻¹ • p.1 ∈ interior (closure D) :=
      mem_interior.mpr ⟨_root_.Metric.ball (p.2⁻¹ • p.1) (δ / p.2), hball_cl,
        _root_.Metric.isOpen_ball,
        _root_.Metric.mem_ball_self (div_pos hδ hp2_pos)⟩
    have hD_ne : (interior D).Nonempty := by
      rw [hD_open.interior_eq]
      exact closure_nonempty_iff.mp ⟨p.2⁻¹ • p.1, interior_subset hmem_int_cl⟩
    rw [hD_conv.interior_closure_eq_interior_of_nonempty_interior hD_ne, hD_open.interior_eq]
      at hmem_int_cl
    exact ⟨hp2_pos, hmem_int_cl⟩
  · rintro ⟨hp2, hp1⟩
    let U : Set (V × ℝ) := {q : V × ℝ | 0 < q.2 ∧ q.2⁻¹ • q.1 ∈ D}
    have hU_open : IsOpen U := by
      rw [isOpen_iff_mem_nhds]
      intro q ⟨hq2, hq1⟩
      have hcont : ContinuousAt (fun r : V × ℝ ↦ r.2⁻¹ • r.1) q :=
        (continuousAt_snd.inv₀ hq2.ne').smul continuousAt_fst
      exact Filter.inter_mem (isOpen_lt continuous_const continuous_snd |>.mem_nhds hq2)
        (hcont.preimage_mem_nhds (hD_open.mem_nhds hq1))
    refine mem_interior.mpr ⟨U, fun q ⟨hq2, hq1⟩ ↦
      (mem_domainCone_iff hD_conv).mpr (Or.inl ⟨hq2, subset_closure hq1⟩), hU_open, ⟨hp2, hp1⟩⟩

/-- Slice identification: for an open convex set $D \subseteq V$, $(x, 1)$ lies in the unit
second-coordinate slice of `PaperLib.Metric.domainCone D` if and only if $x \in D$. -/
theorem mem_coneSlice_domainCone_iff {D : Set V} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    {x : V} :
    (x, (1 : ℝ)) ∈ PointedCone.ConeSlice (domainCone D) (ContinuousLinearMap.snd ℝ V ℝ) ↔
      x ∈ D := by
  rw [PointedCone.mem_coneSlice_iff, interior_domainCone hD_open hD_conv]
  simp

end DomainCone

/-! ### Hilbert and Thompson distances and metric wrappers on `D` -/

section DomainMetrics

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The Hilbert metric distance on a bounded open convex domain $D \subseteq V$, defined via the
homogenized cone `PaperLib.Metric.domainCone D`. -/
@[expose] noncomputable def hilbertDomainDist (D : Set V) (x y : V) : ℝ :=
  PointedCone.hilbertDist (domainCone D) (x, (1 : ℝ)) (y, (1 : ℝ))

/-- The Thompson metric distance on a bounded open convex domain $D \subseteq V$, defined via the
homogenized cone `PaperLib.Metric.domainCone D`. -/
@[expose] noncomputable def thompsonDomainDist (D : Set V) (x y : V) : ℝ :=
  PointedCone.thompsonDist (domainCone D) (x, (1 : ℝ)) (y, (1 : ℝ))

/-- Definitional equality for `PaperLib.Metric.hilbertDomainDist`. -/
theorem hilbertDomainDist_def (D : Set V) (x y : V) :
    hilbertDomainDist D x y =
      PointedCone.hilbertDist (domainCone D) (x, (1 : ℝ)) (y, (1 : ℝ)) := rfl

/-- Definitional equality for `PaperLib.Metric.thompsonDomainDist`. -/
theorem thompsonDomainDist_def (D : Set V) (x y : V) :
    thompsonDomainDist D x y =
      PointedCone.thompsonDist (domainCone D) (x, (1 : ℝ)) (y, (1 : ℝ)) := rfl

/-- Bi-Lipschitz lower bound $d_{H,D}(x, y) / 2 \le d_{T,D}(x, y)$ on a bounded open convex
domain $D$. -/
theorem half_hilbertDomainDist_le_thompsonDomainDist {D : Set V}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    {x y : V} (hx : x ∈ D) (hy : y ∈ D) :
    1 / 2 * hilbertDomainDist D x y ≤ thompsonDomainDist D x y :=
  PointedCone.half_hilbertDist_le_thompsonDist_of_mem_coneSlice (isClosed_domainCone hD_bdd)
    (salient_domainCone hD_bdd) (fun _ hp ↦ snd_nonneg_of_mem_domainCone hp)
    ((mem_coneSlice_domainCone_iff hD_open hD_conv).mpr hx)
    ((mem_coneSlice_domainCone_iff hD_open hD_conv).mpr hy)

/-- Bi-Lipschitz upper bound $d_{T,D}(x, y) \le d_{H,D}(x, y)$ on a bounded open convex
domain $D$. -/
theorem thompsonDomainDist_le_hilbertDomainDist {D : Set V}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    {x y : V} (hx : x ∈ D) (hy : y ∈ D) :
    thompsonDomainDist D x y ≤ hilbertDomainDist D x y :=
  PointedCone.thompsonDist_le_hilbertDist_of_mem_coneSlice (isClosed_domainCone hD_bdd)
    (salient_domainCone hD_bdd) (fun _ hp ↦ snd_nonneg_of_mem_domainCone hp)
    ((mem_coneSlice_domainCone_iff hD_open hD_conv).mpr hx)
    ((mem_coneSlice_domainCone_iff hD_open hD_conv).mpr hy)

/-- Condition~(C) for `PaperLib.Metric.hilbertDomainDist`: for all $x, y, z \in D$ and
$s \in [0, 1]$,
$d_{H,D}(s x + (1 - s) y, z) \le \max\{d_{H,D}(x, z), d_{H,D}(y, z)\}$. -/
theorem hilbertDomainDist_convex_combo_le_max {D : Set V}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    {x y z : V} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    hilbertDomainDist D (s • x + (1 - s) • y) z ≤
      max (hilbertDomainDist D x z) (hilbertDomainDist D y z) := by
  have heq : (s • x + (1 - s) • y, (1 : ℝ)) = s • (x, (1 : ℝ)) + (1 - s) • (y, (1 : ℝ)) := by
    ext <;> simp
  rw [hilbertDomainDist_def, heq]
  exact PointedCone.hilbertDist_convex_combo_le_max_coneSlice (isClosed_domainCone hD_bdd)
    (salient_domainCone hD_bdd)
    ((mem_coneSlice_domainCone_iff hD_open hD_conv).mpr hx)
    ((mem_coneSlice_domainCone_iff hD_open hD_conv).mpr hy)
    ((mem_coneSlice_domainCone_iff hD_open hD_conv).mpr hz) hs

/-- Condition~(C) for `PaperLib.Metric.thompsonDomainDist`: for all $x, y, z \in D$ and
$s \in [0, 1]$,
$d_{T,D}(s x + (1 - s) y, z) \le \max\{d_{T,D}(x, z), d_{T,D}(y, z)\}$. -/
theorem thompsonDomainDist_convex_combo_le_max {D : Set V}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    {x y z : V} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    thompsonDomainDist D (s • x + (1 - s) • y) z ≤
      max (thompsonDomainDist D x z) (thompsonDomainDist D y z) := by
  have heq : (s • x + (1 - s) • y, (1 : ℝ)) = s • (x, (1 : ℝ)) + (1 - s) • (y, (1 : ℝ)) := by
    ext <;> simp
  rw [thompsonDomainDist_def, heq]
  exact PointedCone.thompsonDist_convex_combo_le_max_coneSlice (isClosed_domainCone hD_bdd)
    (salient_domainCone hD_bdd)
    ((mem_coneSlice_domainCone_iff hD_open hD_conv).mpr hx)
    ((mem_coneSlice_domainCone_iff hD_open hD_conv).mpr hy)
    ((mem_coneSlice_domainCone_iff hD_open hD_conv).mpr hz) hs

/-- Type synonym wrapping `{x : V // x ∈ D}` equipped with the Hilbert metric
`PaperLib.Metric.hilbertDomainDist`, avoiding any `MetricSpace` diamond with
`Subtype.metricSpace`. -/
@[ext]
structure HilbertDomain (D : Set V) where
  /-- The underlying point in `V`. -/
  val : V
  /-- Membership proof in `D`. -/
  property : val ∈ D

/-- Type synonym wrapping `{x : V // x ∈ D}` equipped with the Thompson metric
`PaperLib.Metric.thompsonDomainDist`, avoiding any `MetricSpace` diamond with
`Subtype.metricSpace`. -/
@[ext]
structure ThompsonDomain (D : Set V) where
  /-- The underlying point in `V`. -/
  val : V
  /-- Membership proof in `D`. -/
  property : val ∈ D

private def sliceProdHomeomorph {D : Set V} (hD_open : IsOpen D) (hD_conv : Convex ℝ D) :
    {p : V × ℝ // p ∈ PointedCone.ConeSlice (domainCone D) (ContinuousLinearMap.snd ℝ V ℝ)} ≃ₜ
      {x : V // x ∈ D} where
  toFun p := ⟨p.val.1, (mem_coneSlice_domainCone_iff hD_open hD_conv).mp
    (by
      have h2 : p.val.2 = 1 := p.property.2
      have hEq : (p.val.1, (1 : ℝ)) = p.val := Prod.ext rfl h2.symm
      rw [hEq]; exact p.property)⟩
  invFun x := ⟨(x.val, 1), (mem_coneSlice_domainCone_iff hD_open hD_conv).mpr x.property⟩
  left_inv p := by
    ext
    · rfl
    · exact p.property.2.symm
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _

namespace HilbertDomain

/-- Metric space structure on `PaperLib.Metric.HilbertDomain D` for a bounded open convex
domain $D$. -/
noncomputable instance instMetricSpace {D : Set V} [hD_open : Fact (IsOpen D)]
    [hD_conv : Fact (Convex ℝ D)] [hD_bdd : Fact (Bornology.IsBounded D)] :
    MetricSpace (HilbertDomain D) where
  dist x y := hilbertDomainDist D x.val y.val
  dist_self x := PointedCone.hilbertDist_self (isClosed_domainCone hD_bdd.out)
    (salient_domainCone hD_bdd.out)
    (interior_subset ((mem_coneSlice_domainCone_iff hD_open.out hD_conv.out).mpr x.property).1)
  dist_comm x y := PointedCone.hilbertDist_comm (isClosed_domainCone hD_bdd.out)
    (salient_domainCone hD_bdd.out)
    (PointedCone.samePart_of_mem_coneSlice
      ((mem_coneSlice_domainCone_iff hD_open.out hD_conv.out).mpr x.property)
      ((mem_coneSlice_domainCone_iff hD_open.out hD_conv.out).mpr y.property))
  dist_triangle x y z := PointedCone.hilbertDist_triangle (isClosed_domainCone hD_bdd.out)
    (salient_domainCone hD_bdd.out)
    (PointedCone.samePart_of_mem_coneSlice
      ((mem_coneSlice_domainCone_iff hD_open.out hD_conv.out).mpr x.property)
      ((mem_coneSlice_domainCone_iff hD_open.out hD_conv.out).mpr y.property))
    (PointedCone.samePart_of_mem_coneSlice
      ((mem_coneSlice_domainCone_iff hD_open.out hD_conv.out).mpr y.property)
      ((mem_coneSlice_domainCone_iff hD_open.out hD_conv.out).mpr z.property))
  eq_of_dist_eq_zero {x y} h0 := by
    have hx := (mem_coneSlice_domainCone_iff hD_open.out hD_conv.out).mpr x.property
    have hy := (mem_coneSlice_domainCone_iff hD_open.out hD_conv.out).mpr y.property
    obtain ⟨c, _, hEq⟩ := (PointedCone.hilbertDist_eq_zero_iff (isClosed_domainCone hD_bdd.out)
      (salient_domainCone hD_bdd.out) (PointedCone.samePart_of_mem_coneSlice hx hy)
      (PointedCone.ne_zero_of_mem_coneSlice hy)).mp h0
    have hc : c = 1 := by
      have h2 := congrArg Prod.snd hEq; simpa using h2.symm
    ext
    have h1 := congrArg Prod.fst hEq
    simpa [hc] using h1

/-- Definitional formula for distance in `PaperLib.Metric.HilbertDomain D`. -/
@[simp, grind =]
theorem dist_eq {D : Set V} [Fact (IsOpen D)] [Fact (Convex ℝ D)]
    [Fact (Bornology.IsBounded D)] (x y : HilbertDomain D) :
    dist x y = hilbertDomainDist D x.val y.val := rfl

/-- Isometric equivalence between `PaperLib.Metric.HilbertDomain D` and the homogenized cone slice
`PaperLib.PointedCone.HilbertSlice (domainCone D) (ContinuousLinearMap.snd ℝ V ℝ)`. -/
noncomputable def isometryEquivSlice {D : Set V} [hD_open : Fact (IsOpen D)]
    [hD_conv : Fact (Convex ℝ D)] [hD_bdd : Fact (Bornology.IsBounded D)]
    [Fact (IsClosed (domainCone D : Set (V × ℝ)))]
    [Fact (domainCone D : ConvexCone ℝ (V × ℝ)).Salient] :
    HilbertDomain D ≃ᵢ PointedCone.HilbertSlice (domainCone D) (ContinuousLinearMap.snd ℝ V ℝ) where
  toFun x := ⟨(x.val, 1), (mem_coneSlice_domainCone_iff hD_open.out hD_conv.out).mpr x.property⟩
  invFun p := ⟨p.val.1, (mem_coneSlice_domainCone_iff hD_open.out hD_conv.out).mp
    (by
      have h2 : p.val.2 = 1 := p.property.2
      rw [show (p.val.1, (1 : ℝ)) = p.val from Prod.ext rfl h2.symm]; exact p.property)⟩
  left_inv _ := rfl
  right_inv p := by ext <;> [rfl; exact p.property.2.symm]
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

@[simp, grind =]
theorem isometryEquivSlice_apply {D : Set V} [Fact (IsOpen D)] [Fact (Convex ℝ D)]
    [Fact (Bornology.IsBounded D)] [Fact (IsClosed (domainCone D : Set (V × ℝ)))]
    [Fact (domainCone D : ConvexCone ℝ (V × ℝ)).Salient] (x : HilbertDomain D) :
    (isometryEquivSlice x).val = (x.val, 1) := by rfl

@[simp, grind =]
theorem isometryEquivSlice_symm_apply {D : Set V} [Fact (IsOpen D)] [Fact (Convex ℝ D)]
    [Fact (Bornology.IsBounded D)] [Fact (IsClosed (domainCone D : Set (V × ℝ)))]
    [Fact (domainCone D : ConvexCone ℝ (V × ℝ)).Salient]
    (p : PointedCone.HilbertSlice (domainCone D) (ContinuousLinearMap.snd ℝ V ℝ)) :
    (isometryEquivSlice.symm p).val = p.val.1 := by rfl

/-- Homeomorphism between `PaperLib.Metric.HilbertDomain D` and `{x : V // x ∈ D}` (norm subspace
topology). -/
noncomputable def homeomorphSubtype {D : Set V} [hD_open : Fact (IsOpen D)]
    [hD_conv : Fact (Convex ℝ D)] [hD_bdd : Fact (Bornology.IsBounded D)] :
    HilbertDomain D ≃ₜ {x : V // x ∈ D} where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have : Fact (IsClosed (domainCone D : Set (V × ℝ))) := ⟨isClosed_domainCone hD_bdd.out⟩
    have : Fact (domainCone D : ConvexCone ℝ (V × ℝ)).Salient := ⟨salient_domainCone hD_bdd.out⟩
    refine ((sliceProdHomeomorph hD_open.out hD_conv.out).continuous.comp
      ((PointedCone.HilbertSlice.homeomorphSubtype (isNormalCone_domainCone hD_bdd.out)
        (fun _ hp ↦ snd_nonneg_of_mem_domainCone hp)).continuous.comp
        isometryEquivSlice.continuous)).congr fun x ↦ ?_
    ext; simp [sliceProdHomeomorph]
  continuous_invFun := by
    have : Fact (IsClosed (domainCone D : Set (V × ℝ))) := ⟨isClosed_domainCone hD_bdd.out⟩
    have : Fact (domainCone D : ConvexCone ℝ (V × ℝ)).Salient := ⟨salient_domainCone hD_bdd.out⟩
    refine (isometryEquivSlice.symm.continuous.comp
      ((PointedCone.HilbertSlice.homeomorphSubtype (isNormalCone_domainCone hD_bdd.out)
        (fun _ hp ↦ snd_nonneg_of_mem_domainCone hp)).symm.continuous.comp
        (sliceProdHomeomorph hD_open.out hD_conv.out).symm.continuous)).congr fun x ↦ ?_
    ext; simp [sliceProdHomeomorph]

@[simp, grind =]
theorem homeomorphSubtype_apply {D : Set V} [Fact (IsOpen D)] [Fact (Convex ℝ D)]
    [Fact (Bornology.IsBounded D)] (x : HilbertDomain D) :
    (homeomorphSubtype x).val = x.val := by rfl

@[simp, grind =]
theorem homeomorphSubtype_symm_apply {D : Set V} [Fact (IsOpen D)] [Fact (Convex ℝ D)]
    [Fact (Bornology.IsBounded D)] (x : {x : V // x ∈ D}) :
    (homeomorphSubtype.symm x).val = x.val := by rfl

/-- Completeness of `PaperLib.Metric.HilbertDomain D` when $V$ is a Banach space. -/
instance instCompleteSpace [CompleteSpace V] {D : Set V} [Fact (IsOpen D)]
    [Fact (Convex ℝ D)] [hD_bdd : Fact (Bornology.IsBounded D)] :
    CompleteSpace (HilbertDomain D) := by
  have : Fact (IsClosed (domainCone D : Set (V × ℝ))) := ⟨isClosed_domainCone hD_bdd.out⟩
  have : Fact (domainCone D : ConvexCone ℝ (V × ℝ)).Salient := ⟨salient_domainCone hD_bdd.out⟩
  have : CompleteSpace (PointedCone.HilbertSlice (domainCone D) (ContinuousLinearMap.snd ℝ V ℝ)) :=
    PointedCone.HilbertSlice.completeSpace_of_isNormalCone (isNormalCone_domainCone hD_bdd.out)
      (fun _ hp ↦ snd_nonneg_of_mem_domainCone hp)
  exact (completeSpace_congr (e := isometryEquivSlice.toEquiv)
    isometryEquivSlice.isometry.isUniformEmbedding).mpr inferInstance

end HilbertDomain

namespace ThompsonDomain

/-- Metric space structure on `PaperLib.Metric.ThompsonDomain D` for a bounded open convex
domain $D$. -/
noncomputable instance instMetricSpace {D : Set V} [hD_open : Fact (IsOpen D)]
    [hD_conv : Fact (Convex ℝ D)] [hD_bdd : Fact (Bornology.IsBounded D)] :
    MetricSpace (ThompsonDomain D) where
  dist x y := thompsonDomainDist D x.val y.val
  dist_self x := PointedCone.thompsonDist_self (isClosed_domainCone hD_bdd.out)
    (salient_domainCone hD_bdd.out)
    (interior_subset ((mem_coneSlice_domainCone_iff hD_open.out hD_conv.out).mpr x.property).1)
  dist_comm x y := PointedCone.thompsonDist_comm (domainCone D) (x.val, 1) (y.val, 1)
  dist_triangle x y z := PointedCone.thompsonDist_triangle (isClosed_domainCone hD_bdd.out)
    (salient_domainCone hD_bdd.out)
    (PointedCone.samePart_of_mem_coneSlice
      ((mem_coneSlice_domainCone_iff hD_open.out hD_conv.out).mpr x.property)
      ((mem_coneSlice_domainCone_iff hD_open.out hD_conv.out).mpr y.property))
    (PointedCone.samePart_of_mem_coneSlice
      ((mem_coneSlice_domainCone_iff hD_open.out hD_conv.out).mpr y.property)
      ((mem_coneSlice_domainCone_iff hD_open.out hD_conv.out).mpr z.property))
  eq_of_dist_eq_zero {x y} h0 := by
    have hEq := (PointedCone.thompsonDist_eq_zero_iff (isClosed_domainCone hD_bdd.out)
      (salient_domainCone hD_bdd.out)
      (PointedCone.samePart_of_mem_coneSlice
        ((mem_coneSlice_domainCone_iff hD_open.out hD_conv.out).mpr x.property)
        ((mem_coneSlice_domainCone_iff hD_open.out hD_conv.out).mpr y.property))).mp h0
    ext
    exact congrArg Prod.fst hEq

/-- Definitional formula for distance in `PaperLib.Metric.ThompsonDomain D`. -/
@[simp, grind =]
theorem dist_eq {D : Set V} [Fact (IsOpen D)] [Fact (Convex ℝ D)]
    [Fact (Bornology.IsBounded D)] (x y : ThompsonDomain D) :
    dist x y = thompsonDomainDist D x.val y.val := rfl

/-- Isometric equivalence between `PaperLib.Metric.ThompsonDomain D` and the homogenized cone slice
`PaperLib.PointedCone.ThompsonSlice (domainCone D) (ContinuousLinearMap.snd ℝ V ℝ)`. -/
noncomputable def isometryEquivSlice {D : Set V} [hD_open : Fact (IsOpen D)]
    [hD_conv : Fact (Convex ℝ D)] [hD_bdd : Fact (Bornology.IsBounded D)]
    [Fact (IsClosed (domainCone D : Set (V × ℝ)))]
    [Fact (domainCone D : ConvexCone ℝ (V × ℝ)).Salient] :
    ThompsonDomain D ≃ᵢ
      PointedCone.ThompsonSlice (domainCone D) (ContinuousLinearMap.snd ℝ V ℝ) where
  toFun x := ⟨(x.val, 1), (mem_coneSlice_domainCone_iff hD_open.out hD_conv.out).mpr x.property⟩
  invFun p := ⟨p.val.1, (mem_coneSlice_domainCone_iff hD_open.out hD_conv.out).mp
    (by
      have h2 : p.val.2 = 1 := p.property.2
      rw [show (p.val.1, (1 : ℝ)) = p.val from Prod.ext rfl h2.symm]; exact p.property)⟩
  left_inv _ := rfl
  right_inv p := by ext <;> [rfl; exact p.property.2.symm]
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

@[simp, grind =]
theorem isometryEquivSlice_apply {D : Set V} [Fact (IsOpen D)] [Fact (Convex ℝ D)]
    [Fact (Bornology.IsBounded D)] [Fact (IsClosed (domainCone D : Set (V × ℝ)))]
    [Fact (domainCone D : ConvexCone ℝ (V × ℝ)).Salient] (x : ThompsonDomain D) :
    (isometryEquivSlice x).val = (x.val, 1) := by rfl

@[simp, grind =]
theorem isometryEquivSlice_symm_apply {D : Set V} [Fact (IsOpen D)] [Fact (Convex ℝ D)]
    [Fact (Bornology.IsBounded D)] [Fact (IsClosed (domainCone D : Set (V × ℝ)))]
    [Fact (domainCone D : ConvexCone ℝ (V × ℝ)).Salient]
    (p : PointedCone.ThompsonSlice (domainCone D) (ContinuousLinearMap.snd ℝ V ℝ)) :
    (isometryEquivSlice.symm p).val = p.val.1 := by rfl

/-- Homeomorphism between `PaperLib.Metric.ThompsonDomain D` and `{x : V // x ∈ D}` (norm subspace
topology). -/
noncomputable def homeomorphSubtype {D : Set V} [hD_open : Fact (IsOpen D)]
    [hD_conv : Fact (Convex ℝ D)] [hD_bdd : Fact (Bornology.IsBounded D)] :
    ThompsonDomain D ≃ₜ {x : V // x ∈ D} where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have : Fact (IsClosed (domainCone D : Set (V × ℝ))) := ⟨isClosed_domainCone hD_bdd.out⟩
    have : Fact (domainCone D : ConvexCone ℝ (V × ℝ)).Salient := ⟨salient_domainCone hD_bdd.out⟩
    refine ((sliceProdHomeomorph hD_open.out hD_conv.out).continuous.comp
      ((PointedCone.ThompsonSlice.homeomorphSubtype
        (isNormalCone_domainCone hD_bdd.out)).continuous.comp
        isometryEquivSlice.continuous)).congr fun x ↦ ?_
    ext; simp [sliceProdHomeomorph]
  continuous_invFun := by
    have : Fact (IsClosed (domainCone D : Set (V × ℝ))) := ⟨isClosed_domainCone hD_bdd.out⟩
    have : Fact (domainCone D : ConvexCone ℝ (V × ℝ)).Salient := ⟨salient_domainCone hD_bdd.out⟩
    refine (isometryEquivSlice.symm.continuous.comp
      ((PointedCone.ThompsonSlice.homeomorphSubtype
        (isNormalCone_domainCone hD_bdd.out)).symm.continuous.comp
        (sliceProdHomeomorph hD_open.out hD_conv.out).symm.continuous)).congr fun x ↦ ?_
    ext; simp [sliceProdHomeomorph]

@[simp, grind =]
theorem homeomorphSubtype_apply {D : Set V} [Fact (IsOpen D)] [Fact (Convex ℝ D)]
    [Fact (Bornology.IsBounded D)] (x : ThompsonDomain D) :
    (homeomorphSubtype x).val = x.val := by rfl

@[simp, grind =]
theorem homeomorphSubtype_symm_apply {D : Set V} [Fact (IsOpen D)] [Fact (Convex ℝ D)]
    [Fact (Bornology.IsBounded D)] (x : {x : V // x ∈ D}) :
    (homeomorphSubtype.symm x).val = x.val := by rfl

/-- Completeness of `PaperLib.Metric.ThompsonDomain D` when $V$ is a Banach space. -/
instance instCompleteSpace [CompleteSpace V] {D : Set V} [Fact (IsOpen D)]
    [Fact (Convex ℝ D)] [hD_bdd : Fact (Bornology.IsBounded D)] :
    CompleteSpace (ThompsonDomain D) := by
  have : Fact (IsClosed (domainCone D : Set (V × ℝ))) := ⟨isClosed_domainCone hD_bdd.out⟩
  have : Fact (domainCone D : ConvexCone ℝ (V × ℝ)).Salient := ⟨salient_domainCone hD_bdd.out⟩
  have : CompleteSpace (PointedCone.ThompsonSlice (domainCone D) (ContinuousLinearMap.snd ℝ V ℝ)) :=
    PointedCone.ThompsonSlice.completeSpace_of_isNormalCone (isNormalCone_domainCone hD_bdd.out)
  exact (completeSpace_congr (e := isometryEquivSlice.toEquiv)
    isometryEquivSlice.isometry.isUniformEmbedding).mpr inferInstance

end ThompsonDomain

end DomainMetrics

/-! ### Cross-ratio formula and straight-line geodesics -/

section CrossRatioAndGeodesics

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem line_interval_bounds {D : Set V} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hD_bdd : Bornology.IsBounded D) {x y : V} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y) :
    let L : ℝ → V := fun t ↦ x + t • (y - x)
    let S : Set ℝ := {t : ℝ | L t ∈ closure D}
    let ta : ℝ := sInf S
    let tb : ℝ := sSup S
    ta < 0 ∧ 1 < tb ∧ L ta ∈ frontier D ∧ L tb ∈ frontier D ∧
      (∀ t, L t ∈ closure D ↔ t ∈ Icc ta tb) ∧ (∀ t ∈ Ioo ta tb, L t ∈ D) := by
  intro L S ta tb
  have hL_cont : Continuous L := by fun_prop
  have hS_closed : IsClosed S := isClosed_closure.preimage hL_cont
  have hS_ne : S.Nonempty := ⟨0, by dsimp [S, L]; simpa using subset_closure hx⟩
  obtain ⟨r, hr⟩ := hD_bdd.subset_closedBall (0 : V)
  have hcl_sub : closure D ⊆ _root_.Metric.closedBall (0 : V) r :=
    closure_minimal hr _root_.Metric.isClosed_closedBall
  have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  have hS_bdd : ∀ t ∈ S, |t| ≤ (r + ‖x‖) / ‖y - x‖ := fun t ht ↦ by
    have hnorm_Lt : ‖L t‖ ≤ r := by
      simpa [_root_.Metric.mem_closedBall, dist_zero_right] using hcl_sub ht
    have htri : |t| * ‖y - x‖ = ‖L t - x‖ := by
      rw [show L t - x = t • (y - x) by simp [L], norm_smul, Real.norm_eq_abs]
    have hle : ‖L t - x‖ ≤ r + ‖x‖ := (norm_sub_le (L t) x).trans (by linarith)
    exact (le_div_iff₀ hnorm_pos).mpr (by linarith)
  have hS_bddBelow : BddBelow S :=
    ⟨-((r + ‖x‖) / ‖y - x‖), fun t ht ↦ neg_le_of_abs_le (hS_bdd t ht)⟩
  have hS_bddAbove : BddAbove S := ⟨(r + ‖x‖) / ‖y - x‖, fun t ht ↦ le_of_abs_le (hS_bdd t ht)⟩
  have hta_mem : ta ∈ S := hS_closed.csInf_mem hS_ne hS_bddBelow
  have htb_mem : tb ∈ S := hS_closed.csSup_mem hS_ne hS_bddAbove
  have hta_lt : ta < 0 := by
    obtain ⟨ε, hε, hball⟩ := _root_.Metric.mem_nhds_iff.mp (hD_open.mem_nhds hx)
    let δ : ℝ := ε / (2 * ‖y - x‖)
    have hδ : 0 < δ := div_pos hε (mul_pos two_pos hnorm_pos)
    have hmem : -δ ∈ S := subset_closure <| hball <| by
      rw [_root_.Metric.mem_ball, dist_eq_norm, show L (-δ) - x = (-δ) • (y - x) by simp [L],
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ]
      have : δ * ‖y - x‖ = ε / 2 := by dsimp [δ]; field_simp [hnorm_pos.ne']
      linarith
    exact lt_of_le_of_lt (csInf_le hS_bddBelow hmem) (neg_lt_zero.mpr hδ)
  have htb_gt : 1 < tb := by
    obtain ⟨ε, hε, hball⟩ := _root_.Metric.mem_nhds_iff.mp (hD_open.mem_nhds hy)
    let δ : ℝ := ε / (2 * ‖y - x‖)
    have hδ : 0 < δ := div_pos hε (mul_pos two_pos hnorm_pos)
    have hmem : 1 + δ ∈ S := subset_closure <| hball <| by
      rw [_root_.Metric.mem_ball, dist_eq_norm, show L (1 + δ) - y = δ • (y - x) by
        dsimp [L]; rw [add_smul, one_smul]; abel, norm_smul, Real.norm_of_nonneg hδ.le]
      have : δ * ‖y - x‖ = ε / 2 := by dsimp [δ]; field_simp [hnorm_pos.ne']
      linarith
    exact lt_of_lt_of_le (by linarith) (le_csSup hS_bddAbove hmem)
  have hL_Icc : ∀ t, L t ∈ closure D ↔ t ∈ Icc ta tb := fun t ↦ by
    refine ⟨fun ht ↦ ⟨csInf_le hS_bddBelow ht, le_csSup hS_bddAbove ht⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    have htab : 0 < tb - ta := by linarith
    have hmem := hD_conv.closure hta_mem htb_mem (div_nonneg (sub_nonneg.mpr h2) htab.le)
      (div_nonneg (sub_nonneg.mpr h1) htab.le) (by rw [← add_div]; field_simp [htab.ne']; ring)
    have heq : ((tb - t) / (tb - ta)) • L ta + ((t - ta) / (tb - ta)) • L tb = L t := by
      dsimp only [L]
      rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul]
      have hc1 : (tb - t) / (tb - ta) + (t - ta) / (tb - ta) = 1 := by
        rw [← add_div]; field_simp [htab.ne']; ring
      have hc2 : (tb - t) / (tb - ta) * ta + (t - ta) / (tb - ta) * tb = t := by
        field_simp [htab.ne']; ring
      rw [hc1, hc2, one_smul]
    rwa [heq] at hmem
  have hL_Ioo : ∀ t ∈ Ioo ta tb, L t ∈ D := fun t ⟨h1, h2⟩ ↦ by
    have hx_int : L 0 ∈ interior D := by rwa [hD_open.interior_eq, show L 0 = x by simp [L]]
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have h0a : 0 < -ta := by linarith
      have hmem := hD_conv.combo_closure_interior_mem_interior hta_mem hx_int
        (a := (-t) / (-ta)) (b := (t - ta) / (-ta))
        (div_nonneg (by linarith) h0a.le) (div_pos (by linarith) h0a)
        (by rw [← add_div]; field_simp [h0a.ne', hta_lt.ne]; ring)
      have heq : ((-t) / (-ta)) • L ta + ((t - ta) / (-ta)) • L 0 = L t := by
        dsimp only [L]; simp only [zero_smul, add_zero, smul_add, smul_smul]
        rw [add_right_comm, ← add_smul]
        have hc1 : (-t) / (-ta) + (t - ta) / (-ta) = 1 := by
          rw [← add_div]; field_simp [h0a.ne', hta_lt.ne]; ring
        have hc2 : (-t) / (-ta) * ta = t := by field_simp [h0a.ne', hta_lt.ne]
        rw [hc1, hc2, one_smul]
      rw [heq, hD_open.interior_eq] at hmem; exact hmem
    · simpa [L] using hx
    · have hmem := hD_conv.combo_interior_closure_mem_interior hx_int htb_mem
        (a := (tb - t) / tb) (b := t / tb)
        (div_pos (by linarith) (by linarith)) (div_nonneg ht_pos.le (by linarith))
        (by rw [← add_div]; field_simp [(by linarith : tb ≠ 0)]; ring)
      have heq : ((tb - t) / tb) • L 0 + (t / tb) • L tb = L t := by
        dsimp only [L]; simp only [zero_smul, add_zero, smul_add, smul_smul]
        rw [← add_assoc, ← add_smul]
        have hc1 : (tb - t) / tb + t / tb = 1 := by
          rw [← add_div]; field_simp [(by linarith : tb ≠ 0)]; ring
        have hc2 : t / tb * tb = t := by field_simp [(by linarith : tb ≠ 0)]
        rw [hc1, hc2, one_smul]
      rw [heq, hD_open.interior_eq] at hmem; exact hmem
  have hfront : ∀ t, t ∈ S → (∀ δ > 0, (t - δ ∉ S ∨ t + δ ∉ S)) → L t ∈ frontier D := by
    intro t ht hout
    refine ⟨ht, fun hmem_int ↦ ?_⟩
    rw [hD_open.interior_eq] at hmem_int
    obtain ⟨ε, hε, hball⟩ := _root_.Metric.mem_nhds_iff.mp (hD_open.mem_nhds hmem_int)
    let δ : ℝ := ε / (2 * ‖y - x‖)
    have hδ : 0 < δ := div_pos hε (mul_pos two_pos hnorm_pos)
    have hnear : ∀ s : ℝ, |s| = δ → t + s ∈ S := fun s hs ↦ subset_closure <| hball <| by
      rw [_root_.Metric.mem_ball, dist_eq_norm, show L (t + s) - L t = s • (y - x) by
        dsimp [L]; rw [add_smul]; abel, norm_smul, Real.norm_eq_abs, hs]
      have : δ * ‖y - x‖ = ε / 2 := by dsimp [δ]; field_simp [hnorm_pos.ne']
      linarith
    rcases hout δ hδ with h | h
    · exact h (by simpa [sub_eq_add_neg] using hnear (-δ) (by rw [abs_neg, abs_of_pos hδ]))
    · exact h (hnear δ (abs_of_pos hδ))
  refine ⟨hta_lt, htb_gt,
    hfront ta hta_mem fun δ hδ ↦ Or.inl fun h ↦ not_le_of_gt (by linarith : ta - δ < ta)
      (csInf_le hS_bddBelow h),
    hfront tb htb_mem fun δ hδ ↦ Or.inr fun h ↦ not_le_of_gt (by linarith : tb < tb + δ)
      (le_csSup hS_bddAbove h),
    hL_Icc, hL_Ioo⟩

private theorem line_openSegment_left (x y : V) {ta : ℝ} (hta : ta < 0) :
    x ∈ openSegment ℝ (x + ta • (y - x)) y := by
  refine ⟨1 / (1 - ta), (-ta) / (1 - ta), div_pos one_pos (by linarith),
    div_pos (by linarith) (by linarith),
    by rw [← add_div]; field_simp [(by linarith : 1 - ta ≠ 0)]; ring, ?_⟩
  rw [smul_add, smul_smul, smul_sub]
  have hx_c : 1 / (1 - ta) - 1 / (1 - ta) * ta = 1 := by
    field_simp [(by linarith : 1 - ta ≠ 0)]
  have hy_c : 1 / (1 - ta) * ta + (-ta) / (1 - ta) = 0 := by
    field_simp [(by linarith : 1 - ta ≠ 0)]; ring
  calc (1 / (1 - ta)) • x + ((1 / (1 - ta) * ta) • y - (1 / (1 - ta) * ta) • x) +
        ((-ta) / (1 - ta)) • y
      = (1 / (1 - ta) - 1 / (1 - ta) * ta) • x +
        (1 / (1 - ta) * ta + (-ta) / (1 - ta)) • y := by rw [sub_smul, add_smul]; abel
    _ = x := by rw [hx_c, hy_c, one_smul, zero_smul, add_zero]

private theorem line_openSegment_right (x y : V) {tb : ℝ} (htb : 1 < tb) :
    y ∈ openSegment ℝ x (x + tb • (y - x)) := by
  refine ⟨(tb - 1) / tb, 1 / tb, div_pos (by linarith) (by linarith),
    div_pos one_pos (by linarith),
    by rw [← add_div]; field_simp [(by linarith : tb ≠ 0)]; ring, ?_⟩
  rw [smul_add, smul_smul, smul_sub]
  have hx_c : (tb - 1) / tb + 1 / tb - 1 / tb * tb = 0 := by
    field_simp [(by linarith : tb ≠ 0)]; ring
  have hy_c : 1 / tb * tb = 1 := by field_simp [(by linarith : tb ≠ 0)]
  calc ((tb - 1) / tb) • x + ((1 / tb) • x + ((1 / tb * tb) • y - (1 / tb * tb) • x))
      = ((tb - 1) / tb + 1 / tb - 1 / tb * tb) • x + (1 / tb * tb) • y := by
          rw [sub_smul, add_smul]; abel
    _ = y := by rw [hx_c, hy_c, zero_smul, one_smul, zero_add]

/-- Existence and uniqueness of the boundary point $a \in \partial D$ on the line through distinct
points $x, y \in D$ such that $x \in (a, y)$. -/
theorem existsUnique_frontier_left {D : Set V} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hD_bdd : Bornology.IsBounded D) {x y : V} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y) :
    ∃! a : V, a ∈ frontier D ∧ x ∈ openSegment ℝ a y := by
  set L : ℝ → V := fun t ↦ x + t • (y - x)
  set S : Set ℝ := {t : ℝ | L t ∈ closure D}
  set ta := sInf S
  set tb := sSup S
  obtain ⟨hta_lt, htb_gt, ha_fr, _, hIcc, hIoo⟩ :=
    line_interval_bounds hD_open hD_conv hD_bdd hx hy hxy
  refine ⟨L ta, ⟨ha_fr, line_openSegment_left x y hta_lt⟩, fun a' ⟨ha'_fr, hx_seg⟩ ↦ ?_⟩
  obtain ⟨c, d, hc, hd, hcd, heq⟩ := hx_seg
  let t' : ℝ := -(d / c)
  have ha'_eq : a' = L t' := by
    have h1 : c • a' = x - d • y := by rw [← heq]; abel
    have h2 : a' = c⁻¹ • (x - d • y) := by
      rw [← h1, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rw [h2]
    dsimp only [L, t']
    rw [smul_sub, smul_sub, neg_smul, smul_smul]
    have hc1 : c⁻¹ = 1 + d / c := by field_simp [hc.ne']; linarith
    have hc2 : c⁻¹ * d = d / c := by rw [div_eq_inv_mul]
    rw [hc2, hc1, add_smul, one_smul, neg_smul]; abel
  have ht'_Icc : t' ∈ Icc ta tb :=
    (hIcc t').mp (by change L t' ∈ closure D; rw [← ha'_eq]; exact ha'_fr.1)
  have ht'_eq : t' = ta := by
    by_contra hne
    have ht'_gt : ta < t' := lt_of_le_of_ne ht'_Icc.1 (Ne.symm hne)
    have ht'_lt : t' < tb := lt_trans (neg_lt_zero.mpr (div_pos hd hc)) (by linarith)
    have ha'_in : a' ∈ D := by rw [ha'_eq]; exact hIoo t' ⟨ht'_gt, ht'_lt⟩
    exact ha'_fr.2 (by rw [hD_open.interior_eq]; exact ha'_in)
  rw [ha'_eq, ht'_eq]

/-- Existence and uniqueness of the boundary point $b \in \partial D$ on the line through distinct
points $x, y \in D$ such that $y \in (x, b)$. -/
theorem existsUnique_frontier_right {D : Set V} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hD_bdd : Bornology.IsBounded D) {x y : V} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y) :
    ∃! b : V, b ∈ frontier D ∧ y ∈ openSegment ℝ x b := by
  obtain ⟨b, ⟨hb_fr, hy_seg⟩, hb_uniq⟩ :=
    existsUnique_frontier_left hD_open hD_conv hD_bdd hy hx hxy.symm
  exact ⟨b, ⟨hb_fr, openSegment_symm ℝ b x ▸ hy_seg⟩,
    fun b' ⟨hb'_fr, hy'_seg⟩ ↦ hb_uniq b' ⟨hb'_fr, openSegment_symm ℝ x b' ▸ hy'_seg⟩⟩

/-- **Cross-ratio formula for the Hilbert metric**: for distinct points $x, y$ in a bounded open
convex domain $D$ and boundary points $a, b \in \partial D$ with $x \in (a, y)$ and $y \in (x, b)$,
\[
  d_{H,D}(x, y) = \log\!\left(\frac{\|y - a\|\,\|x - b\|}{\|x - a\|\,\|y - b\|}\right).
\] -/
theorem hilbertDomainDist_eq_log_crossRatio {D : Set V} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hD_bdd : Bornology.IsBounded D) {x y a b : V} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y)
    (ha : a ∈ frontier D) (hb : b ∈ frontier D)
    (hax : x ∈ openSegment ℝ a y) (hyb : y ∈ openSegment ℝ x b) :
    hilbertDomainDist D x y = Real.log (‖y - a‖ * ‖x - b‖ / (‖x - a‖ * ‖y - b‖)) := by
  set L : ℝ → V := fun t ↦ x + t • (y - x)
  set S : Set ℝ := {t : ℝ | L t ∈ closure D}
  set ta := sInf S
  set tb := sSup S
  obtain ⟨hta_lt, htb_gt, ha_fr, hb_fr, hIcc, _⟩ :=
    line_interval_bounds hD_open hD_conv hD_bdd hx hy hxy
  have ha_eq : a = L ta :=
    (existsUnique_frontier_left hD_open hD_conv hD_bdd hx hy hxy).unique
      ⟨ha, hax⟩ ⟨ha_fr, line_openSegment_left x y hta_lt⟩
  have hb_eq : b = L tb :=
    (existsUnique_frontier_right hD_open hD_conv hD_bdd hx hy hxy).unique
      ⟨hb, hyb⟩ ⟨hb_fr, line_openSegment_right x y htb_gt⟩
  have hK_closed := isClosed_domainCone hD_bdd
  have hK_sal := salient_domainCone hD_bdd
  have hx_s := (mem_coneSlice_domainCone_iff hD_open hD_conv).mpr hx
  have hy_s := (mem_coneSlice_domainCone_iff hD_open hD_conv).mpr hy
  have hsp := PointedCone.samePart_of_mem_coneSlice hx_s hy_s
  have hy0 := PointedCone.ne_zero_of_mem_coneSlice hy_s
  have hM : PointedCone.maxRatio (domainCone D) (x, 1) (y, 1) = tb / (tb - 1) := by
    have hβ0 : 0 < tb / (tb - 1) := div_pos (by linarith) (by linarith)
    refine le_antisymm ?_ ?_
    · rw [PointedCone.maxRatio_le_iff hK_closed hK_sal hsp hy0 hβ0, mem_domainCone_iff hD_conv]
      left
      simp only [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_one]
      have h2 : 0 < tb / (tb - 1) - 1 := by
        rw [show tb / (tb - 1) - 1 = 1 / (tb - 1) by field_simp [(by linarith : tb - 1 ≠ 0)]; ring]
        exact div_pos one_pos (by linarith)
      refine ⟨h2, ?_⟩
      have heq : (tb / (tb - 1) - 1)⁻¹ • ((tb / (tb - 1)) • y - x) = L tb := by
        dsimp only [L]
        rw [smul_sub, smul_smul, smul_sub]
        have hc1 : (tb / (tb - 1) - 1)⁻¹ = tb - 1 := by
          field_simp [(by linarith : tb - 1 ≠ 0)]; ring
        have hc2 : (tb / (tb - 1) - 1)⁻¹ * (tb / (tb - 1)) = tb := by
          rw [hc1]; field_simp [(by linarith : tb - 1 ≠ 0)]
        rw [hc2, hc1, sub_smul, one_smul]; abel
      rw [heq]
      exact (hIcc tb).mpr ⟨by linarith, le_rfl⟩
    · have hmem := PointedCone.maxRatio_smul_sub_mem hK_closed hK_sal hsp hy0
      set β := PointedCone.maxRatio (domainCone D) (x, 1) (y, 1)
      rcases (mem_domainCone_iff hD_conv).mp hmem with ⟨hβ1, hcl⟩ | h0
      · simp only [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
          mul_one] at hβ1 hcl
        have hβ_gt : 1 < β := by linarith
        have heq : (β - 1)⁻¹ • (β • y - x) = L (β / (β - 1)) := by
          dsimp only [L]
          rw [smul_sub, smul_smul, smul_sub]
          have hc1 : (β - 1)⁻¹ * β = β / (β - 1) := by rw [div_eq_inv_mul]
          have hc2 : (β - 1)⁻¹ = β / (β - 1) - 1 := by field_simp [(by linarith : β - 1 ≠ 0)]; ring
          rw [hc1, hc2, sub_smul, one_smul]; abel
        rw [heq] at hcl
        have hle_tb : β / (β - 1) ≤ tb := ((hIcc _).mp hcl).2
        have h1 : β ≤ tb * (β - 1) := (div_le_iff₀ (by linarith)).mp hle_tb
        exact (div_le_iff₀ (by linarith : (0 : ℝ) < tb - 1)).mpr (by linarith)
      · exfalso
        have h2 : β - 1 = 0 := by simpa using congrArg Prod.snd h0
        have h1 : β • y - x = 0 := by simpa using congrArg Prod.fst h0
        have hβ_eq : β = 1 := by linarith
        rw [hβ_eq, one_smul, sub_eq_zero] at h1
        exact hxy h1.symm
  have hm : PointedCone.minRatio (domainCone D) (x, 1) (y, 1) = (-ta) / (1 - ta) := by
    have hα0 : 0 < (-ta) / (1 - ta) := div_pos (by linarith) (by linarith)
    refine le_antisymm ?_ ?_
    · have hmem := PointedCone.sub_minRatio_smul_mem hK_closed hK_sal hsp hy0
      set α := PointedCone.minRatio (domainCone D) (x, 1) (y, 1)
      rcases (mem_domainCone_iff hD_conv).mp hmem with ⟨hα1, hcl⟩ | h0
      · simp only [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
          mul_one] at hα1 hcl
        have hα_lt : α < 1 := by linarith
        have heq : (1 - α)⁻¹ • (x - α • y) = L (-(α / (1 - α))) := by
          dsimp only [L]
          rw [smul_sub, smul_smul, neg_smul, smul_sub]
          have hc1 : (1 - α)⁻¹ * α = α / (1 - α) := by rw [div_eq_inv_mul]
          have hc2 : (1 - α)⁻¹ = 1 + α / (1 - α) := by field_simp [(by linarith : 1 - α ≠ 0)]; ring
          rw [hc1, hc2, add_smul, one_smul]; abel
        rw [heq] at hcl
        have hta_le : ta ≤ -(α / (1 - α)) := ((hIcc _).mp hcl).1
        have h1 : α / (1 - α) ≤ -ta := by linarith
        have h2 : α ≤ (-ta) * (1 - α) := (div_le_iff₀ (by linarith)).mp h1
        exact (le_div_iff₀ (by linarith : (0 : ℝ) < 1 - ta)).mpr (by linarith)
      · exfalso
        have h2 : 1 - α = 0 := by simpa using congrArg Prod.snd h0
        have h1 : x - α • y = 0 := by simpa using congrArg Prod.fst h0
        have hα_eq : α = 1 := by linarith
        rw [hα_eq, one_smul, sub_eq_zero] at h1
        exact hxy h1
    · rw [PointedCone.le_minRatio_iff hK_closed hK_sal hsp hy0 hα0, mem_domainCone_iff hD_conv]
      left
      simp only [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_one]
      have h2 : 0 < 1 - (-ta) / (1 - ta) := by
        rw [show 1 - (-ta) / (1 - ta) = 1 / (1 - ta) by
          field_simp [(by linarith : 1 - ta ≠ 0)]; ring]
        exact div_pos one_pos (by linarith)
      refine ⟨h2, ?_⟩
      have heq : (1 - (-ta) / (1 - ta))⁻¹ • (x - ((-ta) / (1 - ta)) • y) = L ta := by
        dsimp only [L]
        rw [smul_sub, smul_smul, smul_sub]
        have hc1 : (1 - (-ta) / (1 - ta))⁻¹ = 1 - ta := by
          field_simp [(by linarith : 1 - ta ≠ 0)]; ring
        have hc2 : (1 - (-ta) / (1 - ta))⁻¹ * ((-ta) / (1 - ta)) = -ta := by
          rw [hc1]; field_simp [(by linarith : 1 - ta ≠ 0)]
        rw [hc2, hc1, sub_smul, one_smul, neg_smul]; abel
      rw [heq]
      exact (hIcc ta).mpr ⟨le_rfl, by linarith⟩
  have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  have hya : ‖y - a‖ = (1 - ta) * ‖y - x‖ := by
    rw [ha_eq, show y - L ta = (1 - ta) • (y - x) by dsimp [L]; rw [sub_smul, one_smul]; abel,
      norm_smul, Real.norm_of_nonneg (by linarith)]
  have hxb : ‖x - b‖ = tb * ‖y - x‖ := by
    rw [hb_eq, show x - L tb = (-tb) • (y - x) by dsimp [L]; rw [neg_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
  have hxa : ‖x - a‖ = (-ta) * ‖y - x‖ := by
    rw [ha_eq, show x - L ta = (-ta) • (y - x) by dsimp [L]; rw [neg_smul]; abel,
      norm_smul, Real.norm_of_nonneg (by linarith)]
  have hyb_norm : ‖y - b‖ = (tb - 1) * ‖y - x‖ := by
    rw [hb_eq, show y - L tb = (-(tb - 1)) • (y - x) by
        dsimp [L]; rw [neg_smul, sub_smul, one_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
  rw [hilbertDomainDist_def, PointedCone.hilbertDist_of_ne_zero (fun h ↦ hy0 h.2), hM, hm,
    hya, hxb, hxa, hyb_norm]
  congr 1
  field_simp [(by linarith : tb - 1 ≠ 0), (by linarith : 1 - ta ≠ 0),
    (by linarith : (-ta) ≠ 0), hnorm_pos.ne']

/-- Existence of boundary intersections realizing the Hilbert cross-ratio formula for any distinct
$x, y \in D$. -/
theorem exists_frontier_crossRatio {D : Set V} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hD_bdd : Bornology.IsBounded D) {x y : V} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y) :
    ∃ a ∈ frontier D, ∃ b ∈ frontier D,
      x ∈ openSegment ℝ a y ∧ y ∈ openSegment ℝ x b ∧
      hilbertDomainDist D x y = Real.log (‖y - a‖ * ‖x - b‖ / (‖x - a‖ * ‖y - b‖)) := by
  obtain ⟨a, ⟨ha_fr, hax⟩, _⟩ := existsUnique_frontier_left hD_open hD_conv hD_bdd hx hy hxy
  obtain ⟨b, ⟨hb_fr, hyb⟩, _⟩ := existsUnique_frontier_right hD_open hD_conv hD_bdd hx hy hxy
  exact ⟨a, ha_fr, b, hb_fr, hax, hyb,
    hilbertDomainDist_eq_log_crossRatio hD_open hD_conv hD_bdd hx hy hxy ha_fr hb_fr hax hyb⟩

namespace HilbertDomain

/-- Cross-ratio Hilbert distance between two ordered interior points along the affine line
$t \mapsto x + t (y - x)$ meeting $\partial D$ at parameters $t_a < u_1 < u_2 < t_b$. -/
private lemma hilbertDomainDist_line_crossRatio {D : Set V}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    {x y : V} (hxy : x ≠ y) {ta tb u₁ u₂ : ℝ}
    (ha_fr : x + ta • (y - x) ∈ frontier D) (hb_fr : x + tb • (y - x) ∈ frontier D)
    (hu₁D : x + u₁ • (y - x) ∈ D) (hu₂D : x + u₂ • (y - x) ∈ D)
    (hu₁ : ta < u₁) (hu₁₂ : u₁ < u₂) (hu₂ : u₂ < tb) :
    hilbertDomainDist D (x + u₁ • (y - x)) (x + u₂ • (y - x)) =
      Real.log (((u₂ - ta) * (tb - u₁)) / ((u₁ - ta) * (tb - u₂))) := by
  let L : ℝ → V := fun t ↦ x + t • (y - x)
  have hne12 : L u₁ ≠ L u₂ := fun hEq ↦ by
    have h0 : (u₁ - u₂) • (y - x) = 0 := by
      have : L u₁ - L u₂ = (u₁ - u₂) • (y - x) := by dsimp [L]; rw [sub_smul]; abel
      rw [← this, hEq, sub_self]
    rcases smul_eq_zero.mp h0 with h | h
    · linarith
    · exact hxy (sub_eq_zero.mp h).symm
  have ha_seg : L u₁ ∈ openSegment ℝ (L ta) (L u₂) := by
    refine ⟨(u₂ - u₁) / (u₂ - ta), (u₁ - ta) / (u₂ - ta),
      div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith),
      by rw [← add_div]; field_simp [(by linarith : u₂ - ta ≠ 0)]; ring, ?_⟩
    dsimp only [L]
    rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul]
    have hc1 : (u₂ - u₁) / (u₂ - ta) + (u₁ - ta) / (u₂ - ta) = 1 := by
      field_simp [(by linarith : u₂ - ta ≠ 0)]; ring
    have hc2 : (u₂ - u₁) / (u₂ - ta) * ta + (u₁ - ta) / (u₂ - ta) * u₂ = u₁ := by
      field_simp [(by linarith : u₂ - ta ≠ 0)]; ring
    rw [hc1, hc2, one_smul]
  have hb_seg : L u₂ ∈ openSegment ℝ (L u₁) (L tb) := by
    refine ⟨(tb - u₂) / (tb - u₁), (u₂ - u₁) / (tb - u₁),
      div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith),
      by rw [← add_div]; field_simp [(by linarith : tb - u₁ ≠ 0)]; ring, ?_⟩
    dsimp only [L]
    rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul]
    have hc1 : (tb - u₂) / (tb - u₁) + (u₂ - u₁) / (tb - u₁) = 1 := by
      field_simp [(by linarith : tb - u₁ ≠ 0)]; ring
    have hc2 : (tb - u₂) / (tb - u₁) * u₁ + (u₂ - u₁) / (tb - u₁) * tb = u₂ := by
      field_simp [(by linarith : tb - u₁ ≠ 0)]; ring
    rw [hc1, hc2, one_smul]
  rw [hilbertDomainDist_eq_log_crossRatio hD_open hD_conv hD_bdd hu₁D hu₂D hne12
    ha_fr hb_fr ha_seg hb_seg]
  have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  have hL_norm : ∀ p q : ℝ, ‖L p - L q‖ = |p - q| * ‖y - x‖ := fun p q ↦ by
    rw [show L p - L q = (p - q) • (y - x) by dsimp [L]; rw [sub_smul]; abel,
      norm_smul, Real.norm_eq_abs]
  rw [hL_norm u₂ ta, hL_norm u₁ tb, hL_norm u₁ ta, hL_norm u₂ tb,
    abs_of_pos (by linarith : 0 < u₂ - ta), abs_of_neg (by linarith : u₁ - tb < 0),
    abs_of_pos (by linarith : 0 < u₁ - ta), abs_of_neg (by linarith : u₂ - tb < 0),
    neg_sub, neg_sub]
  congr 1
  field_simp [(by linarith : u₁ - ta ≠ 0), (by linarith : tb - u₂ ≠ 0), hnorm_pos.ne']

/-- For any two points $x, y$ in `PaperLib.Metric.HilbertDomain D`, an explicit Möbius
reparametrization of
the affine segment from $x$ to $y$ is a geodesic segment in `PaperLib.Metric.HilbertDomain D`. -/
theorem exists_straight_isGeodesicSegment {D : Set V} [hD_open : Fact (IsOpen D)]
    [hD_conv : Fact (Convex ℝ D)] [hD_bdd : Fact (Bornology.IsBounded D)]
    (x y : HilbertDomain D) :
    ∃ γ : ℝ → HilbertDomain D, TauCeti.IsGeodesicSegment γ x y ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (γ t).val ∈ segment ℝ x.val y.val := by
  by_cases hxy : x.val = y.val
  · have hEq : x = y := HilbertDomain.ext hxy
    subst hEq
    exact ⟨fun _ ↦ x, TauCeti.isGeodesicSegment_const x, fun _ _ ↦ left_mem_segment ℝ x.val x.val⟩
  · set L : ℝ → V := fun t ↦ x.val + t • (y.val - x.val)
    set S : Set ℝ := {t : ℝ | L t ∈ closure D}
    set ta := sInf S
    set tb := sSup S
    obtain ⟨hta_lt, htb_gt, ha_fr, hb_fr, _, hIoo⟩ :=
      line_interval_bounds hD_open.out hD_conv.out hD_bdd.out x.property y.property hxy
    have htab : 0 < tb - ta := by linarith
    let ψ0 : ℝ := Real.log ((-ta) / tb)
    let ψ1 : ℝ := Real.log ((1 - ta) / (tb - 1))
    let u : ℝ → ℝ := fun s ↦
      let w := (1 - s) * ψ0 + s * ψ1
      (ta + Real.exp w * tb) / (1 + Real.exp w)
    have hu_Ioo : ∀ s : ℝ, u s ∈ Ioo ta tb := fun s ↦ by
      dsimp only [u]
      have hexp : 0 < Real.exp ((1 - s) * ψ0 + s * ψ1) := Real.exp_pos _
      refine ⟨(lt_div_iff₀ (by linarith)).mpr (by nlinarith),
        (div_lt_iff₀ (by linarith)).mpr (by nlinarith)⟩
    have hu_zero : u 0 = 0 := by
      dsimp only [u]
      rw [sub_zero, one_mul, zero_mul, add_zero, Real.exp_log (div_pos (by linarith) (by linarith))]
      have hnum : ta + (-ta) / tb * tb = 0 := by field_simp [(by linarith : tb ≠ 0)]; ring
      rw [hnum, zero_div]
    have hu_one : u 1 = 1 := by
      dsimp only [u]
      rw [sub_self, zero_mul, one_mul, zero_add,
        Real.exp_log (div_pos (by linarith) (by linarith))]
      have hden : 1 + (1 - ta) / (tb - 1) ≠ 0 :=
        (add_pos one_pos (div_pos (by linarith) (by linarith))).ne'
      rw [div_eq_one_iff_eq hden]; field_simp [(by linarith : tb - 1 ≠ 0)]; ring
    have hu_ratio : ∀ s : ℝ, (u s - ta) / (tb - u s) = Real.exp ((1 - s) * ψ0 + s * ψ1) :=
      fun s ↦ by
        dsimp only [u]
        set E := Real.exp ((1 - s) * ψ0 + s * ψ1)
        have h1E : 0 < 1 + E := by positivity
        have hden : tb - (ta + E * tb) / (1 + E) ≠ 0 := by
          have : tb - (ta + E * tb) / (1 + E) = (tb - ta) / (1 + E) := by
            field_simp [h1E.ne']; ring
          rw [this]; exact (div_pos htab h1E).ne'
        rw [div_eq_iff hden]; field_simp [h1E.ne']; ring
    have hψ_diff : ψ1 - ψ0 = hilbertDomainDist D x.val y.val := by
      have h01 := hilbertDomainDist_line_crossRatio hD_open.out hD_conv.out hD_bdd.out hxy
        (ta := ta) (tb := tb) ha_fr hb_fr (by simpa [L] using x.property)
        (by simpa [L] using y.property) hta_lt zero_lt_one htb_gt
      have hxL : x.val + (0 : ℝ) • (y.val - x.val) = x.val := by simp
      have hyL : x.val + (1 : ℝ) • (y.val - x.val) = y.val := by simp
      rw [hxL, hyL] at h01
      rw [h01]
      dsimp only [ψ1, ψ0]
      rw [← Real.log_div (div_pos (by linarith) (by linarith)).ne'
        (div_pos (by linarith) (by linarith)).ne']
      congr 1
      field_simp [(by linarith : tb - 1 ≠ 0), (by linarith : tb ≠ 0), (by linarith : ta ≠ 0)]
      ring
    have hψ_lt : ψ0 < ψ1 := by
      have hpos : 0 < dist x y := dist_pos.mpr (fun h ↦ hxy (congrArg val h))
      rw [dist_eq, ← hψ_diff] at hpos; linarith
    have hu_strictMono : StrictMono u := fun s t hst ↦ by
      have hratio_lt : (u s - ta) / (tb - u s) < (u t - ta) / (tb - u t) := by
        rw [hu_ratio s, hu_ratio t]; exact Real.exp_lt_exp.mpr (by nlinarith)
      have hcross := (div_lt_div_iff₀ (sub_pos.mpr (hu_Ioo s).2) (sub_pos.mpr (hu_Ioo t).2)).mp
        hratio_lt
      nlinarith
    have hdist_lt : ∀ s t : ℝ, s < t →
        hilbertDomainDist D (L (u s)) (L (u t)) = (t - s) * hilbertDomainDist D x.val y.val := by
      intro s t hst
      rw [hilbertDomainDist_line_crossRatio hD_open.out hD_conv.out hD_bdd.out hxy ha_fr hb_fr
        (hIoo (u s) (hu_Ioo s)) (hIoo (u t) (hu_Ioo t)) (hu_Ioo s).1 (hu_strictMono hst)
        (hu_Ioo t).2]
      have hdiv : ((u t - ta) * (tb - u s)) / ((u s - ta) * (tb - u t)) =
          ((u t - ta) / (tb - u t)) / ((u s - ta) / (tb - u s)) := by
        field_simp [(sub_pos.mpr (hu_Ioo s).1).ne', (sub_pos.mpr (hu_Ioo s).2).ne',
          (sub_pos.mpr (hu_Ioo t).2).ne']
      rw [hdiv, hu_ratio t, hu_ratio s, ← Real.exp_sub, Real.log_exp, ← hψ_diff]
      ring
    let γ : ℝ → HilbertDomain D := fun s ↦ ⟨L (u s), hIoo (u s) (hu_Ioo s)⟩
    refine ⟨γ, ⟨by ext; simp [γ, L, hu_zero], by ext; simp [γ, L, hu_one], fun s _ t _ ↦ ?_⟩,
      fun t ht ↦ ?_⟩
    · rcases lt_trichotomy s t with hst | rfl | hts
      · rw [dist_eq, dist_eq, abs_of_neg (sub_neg.mpr hst), neg_sub]
        exact hdist_lt s t hst
      · simp
      · rw [dist_comm, dist_eq, dist_eq, abs_of_pos (sub_pos.mpr hts)]
        exact hdist_lt t s hts
    · have hu_01 : u t ∈ Icc (0 : ℝ) 1 :=
        ⟨hu_zero ▸ hu_strictMono.monotone ht.1, hu_one ▸ hu_strictMono.monotone ht.2⟩
      refine ⟨1 - u t, u t, sub_nonneg.mpr hu_01.2, hu_01.1, by ring, ?_⟩
      dsimp only [γ, L]; rw [sub_smul, one_smul, smul_sub]; abel

/-- Every bounded open convex domain $D$ equipped with the Hilbert metric is a geodesic space. -/
instance instIsGeodesicSpace {D : Set V} [Fact (IsOpen D)] [Fact (Convex ℝ D)]
    [Fact (Bornology.IsBounded D)] :
    TauCeti.IsGeodesicSpace (HilbertDomain D) where
  exists_isGeodesicSegment x y :=
    let ⟨γ, hγ, _⟩ := exists_straight_isGeodesicSegment x y
    ⟨γ, hγ⟩

end HilbertDomain

end CrossRatioAndGeodesics

/-! ### Boundary divergence (Axiom 1') -/

section BoundaryDivergence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Boundary divergence (Axiom~1') for the Thompson metric**: for any basepoint $w \in D$,
boundary point $\xi \in \partial D$, and sequence $x_n \in D$ converging in norm to $\xi$,
$d_{T,D}(x_n, w) \to +\infty$. -/
theorem tendsto_thompsonDomainDist_atTop_of_tendsto_frontier {D : Set V}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    {w ξ : V} (hw : w ∈ D) (hξ : ξ ∈ frontier D)
    {x : ℕ → V} (hx_mem : ∀ n, x n ∈ D) (hx_lim : Tendsto x atTop (𝓝 ξ)) :
    Tendsto (fun n ↦ thompsonDomainDist D (x n) w) atTop atTop := by
  have hK_closed := isClosed_domainCone hD_bdd
  have hK_sal := salient_domainCone hD_bdd
  obtain ⟨r, hr, hball⟩ := _root_.Metric.mem_nhds_iff.mp (hD_open.mem_nhds hw)
  have hξ_not_mem : ξ ∉ D := fun h ↦ hξ.2 (hD_open.interior_eq.symm ▸ h)
  rw [Filter.tendsto_atTop]
  intro B
  let B' : ℝ := max B 0 + 1
  have hB'_pos : 0 < B' := by positivity
  let lam : ℝ := Real.exp B'
  have hlam_gt : 1 < lam := Real.one_lt_exp_iff.mpr hB'_pos
  let t : ℝ := lam⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (by linarith)
  have ht_lt : t < 1 := inv_lt_one_of_one_lt₀ hlam_gt
  have hev : ∀ᶠ n in atTop, ‖x n - ξ‖ < t * r := by
    have := (_root_.Metric.tendsto_atTop.mp hx_lim) (t * r) (mul_pos ht_pos hr)
    refine eventually_atTop.mpr ?_
    obtain ⟨N, hN⟩ := this
    exact ⟨N, fun n hn ↦ by simpa [dist_eq_norm] using hN n hn⟩
  filter_upwards [hev] with n hn
  by_contra hlt
  push Not at hlt
  have hle_B' : thompsonDomainDist D (x n) w ≤ B' :=
    le_trans hlt.le (by dsimp [B']; linarith [le_max_left B 0])
  have hsp := PointedCone.samePart_of_mem_coneSlice
    ((mem_coneSlice_domainCone_iff hD_open hD_conv).mpr (hx_mem n))
    ((mem_coneSlice_domainCone_iff hD_open hD_conv).mpr hw)
  have hx0 := PointedCone.ne_zero_of_mem_coneSlice
    ((mem_coneSlice_domainCone_iff hD_open hD_conv).mpr (hx_mem n))
  have hw0 := PointedCone.ne_zero_of_mem_coneSlice
    ((mem_coneSlice_domainCone_iff hD_open hD_conv).mpr hw)
  rw [thompsonDomainDist_def, PointedCone.thompsonDist_eq_log_max hw0] at hle_B'
  have hM_le : PointedCone.maxRatio (domainCone D) (w, 1) (x n, 1) ≤ lam :=
    (le_max_right _ _).trans <| (Real.log_le_iff_le_exp
      (lt_max_of_lt_left (PointedCone.maxRatio_pos hK_sal hsp hw0))).mp hle_B'
  have hdiff : lam • (x n, (1 : ℝ)) - (w, (1 : ℝ)) ∈ domainCone D :=
    (PointedCone.maxRatio_le_iff hK_closed hK_sal hsp.symm hx0 (by linarith)).mp hM_le
  have hz_cl : (lam - 1)⁻¹ • (lam • x n - w) ∈ closure D := by
    rcases (mem_domainCone_iff hD_conv).mp hdiff with ⟨_, hcl⟩ | h0
    · simpa using hcl
    · exfalso; have := congrArg Prod.snd h0; simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul,
        mul_one, Prod.snd_zero] at this; linarith
  set z := (lam - 1)⁻¹ • (lam • x n - w)
  have hxn_eq : t • w + (1 - t) • z = x n := by
    dsimp only [t, z]
    rw [smul_smul, smul_sub, smul_smul]
    have hc : (1 - lam⁻¹) * (lam - 1)⁻¹ = lam⁻¹ := by
      field_simp [(by linarith : lam ≠ 0), (by linarith : lam - 1 ≠ 0)]
    rw [hc, inv_mul_cancel₀ (by linarith : lam ≠ 0), one_smul]; abel
  let w' : V := w + t⁻¹ • (ξ - x n)
  have hw'_mem : w' ∈ interior D := by
    rw [hD_open.interior_eq]
    refine hball ?_
    rw [_root_.Metric.mem_ball, dist_eq_norm, show w' - w = t⁻¹ • (ξ - x n) by simp [w'],
      norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht_pos).le, norm_sub_rev]
    calc t⁻¹ * ‖x n - ξ‖ < t⁻¹ * (t * r) := mul_lt_mul_of_pos_left hn (inv_pos.mpr ht_pos)
      _ = r := by rw [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
  have hξ_eq : t • w' + (1 - t) • z = ξ := by
    dsimp only [w']
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
    have : t • w + (ξ - x n) + (1 - t) • z = (t • w + (1 - t) • z) + (ξ - x n) := by abel
    rw [this, hxn_eq, add_sub_cancel]
  have hξ_in := hD_conv.combo_interior_closure_mem_interior hw'_mem hz_cl
    (a := t) (b := 1 - t) ht_pos (by linarith) (by ring)
  rw [hξ_eq, hD_open.interior_eq] at hξ_in
  exact hξ_not_mem hξ_in

/-- **Boundary divergence (Axiom~1') for the Hilbert metric**: for any basepoint $w \in D$,
boundary point $\xi \in \partial D$, and sequence $x_n \in D$ converging in norm to $\xi$,
$d_{H,D}(x_n, w) \to +\infty$. -/
theorem tendsto_hilbertDomainDist_atTop_of_tendsto_frontier {D : Set V}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    {w ξ : V} (hw : w ∈ D) (hξ : ξ ∈ frontier D)
    {x : ℕ → V} (hx_mem : ∀ n, x n ∈ D) (hx_lim : Tendsto x atTop (𝓝 ξ)) :
    Tendsto (fun n ↦ hilbertDomainDist D (x n) w) atTop atTop :=
  Filter.tendsto_atTop_mono
    (fun n ↦ thompsonDomainDist_le_hilbertDomainDist hD_open hD_conv hD_bdd (hx_mem n) hw)
    (tendsto_thompsonDomainDist_atTop_of_tendsto_frontier hD_open hD_conv hD_bdd hw hξ
      hx_mem hx_lim)

end BoundaryDivergence

/-! ### Positive and negative witnesses -/

section DomainWitnesses

/-- Exact positive witness on $D = (-1, 1) \subset \mathbb{R}$:
$d_{H,(-1,1)}(0, 1/2) = \log 3$. -/
theorem hilbertDomainDist_Ioo_neg_one_one :
    hilbertDomainDist (Set.Ioo (-1 : ℝ) 1) 0 (1 / 2) = Real.log 3 := by
  have hopen : IsOpen (Set.Ioo (-1 : ℝ) 1) := isOpen_Ioo
  have hconv : Convex ℝ (Set.Ioo (-1 : ℝ) 1) := convex_Ioo (-1) 1
  have hbdd : Bornology.IsBounded (Set.Ioo (-1 : ℝ) 1) := _root_.Metric.isBounded_Ioo (-1) 1
  have hfr : frontier (Set.Ioo (-1 : ℝ) 1) = {-1, 1} := frontier_Ioo (by norm_num)
  have hax : (0 : ℝ) ∈ openSegment ℝ (-1 : ℝ) (1 / 2) :=
    ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hyb : (1 / 2 : ℝ) ∈ openSegment ℝ (0 : ℝ) 1 :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [hilbertDomainDist_eq_log_crossRatio hopen hconv hbdd ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by rw [hfr]; simp) (by rw [hfr]; simp) hax hyb]
  norm_num

/-- Exact positive witness for the Thompson distance on $D = (-1, 1) \subset \mathbb{R}$:
$d_{T,(-1,1)}(0, 1/2) = \log 2$. -/
theorem thompsonDomainDist_Ioo_neg_one_one :
    thompsonDomainDist (Set.Ioo (-1 : ℝ) 1) 0 (1 / 2) = Real.log 2 := by
  have hopen : IsOpen (Set.Ioo (-1 : ℝ) 1) := isOpen_Ioo
  have hconv : Convex ℝ (Set.Ioo (-1 : ℝ) 1) := convex_Ioo (-1) 1
  have hbdd : Bornology.IsBounded (Set.Ioo (-1 : ℝ) 1) := _root_.Metric.isBounded_Ioo (-1) 1
  have hcl : closure (Set.Ioo (-1 : ℝ) 1) = Set.Icc (-1 : ℝ) 1 := closure_Ioo (by norm_num)
  have hK_closed := isClosed_domainCone hbdd
  have hK_sal := salient_domainCone hbdd
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h12_mem : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsp := PointedCone.samePart_of_mem_coneSlice
    ((mem_coneSlice_domainCone_iff hopen hconv).mpr h0_mem)
    ((mem_coneSlice_domainCone_iff hopen hconv).mpr h12_mem)
  have hx0 : ((0 : ℝ), (1 : ℝ)) ≠ 0 := by simp
  have hy0 : ((1 / 2 : ℝ), (1 : ℝ)) ≠ 0 := by simp
  have hM1 : PointedCone.maxRatio (domainCone (Set.Ioo (-1 : ℝ) 1)) (0, 1) (1 / 2, 1) = 2 := by
    refine le_antisymm ((PointedCone.maxRatio_le_iff hK_closed hK_sal hsp hy0 two_pos).mpr ?_) ?_
    · rw [mem_domainCone_iff hconv, hcl]; left
      simp only [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_one]
      refine ⟨by norm_num, ?_⟩
      norm_num
    · have hmem := PointedCone.maxRatio_smul_sub_mem hK_closed hK_sal hsp hy0
      set β := PointedCone.maxRatio (domainCone (Set.Ioo (-1 : ℝ) 1)) (0, 1) (1 / 2, 1)
      rcases (mem_domainCone_iff hconv).mp hmem with ⟨hβ1, hmem_cl⟩ | h0
      · rw [hcl] at hmem_cl
        simp only [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
          mul_one] at hβ1 hmem_cl
        have hle : (β - 1)⁻¹ * (β * (1 / 2) - 0) ≤ 1 := hmem_cl.2
        have : β * (1 / 2) ≤ β - 1 := by
          have := (inv_mul_le_iff₀ (by linarith : (0 : ℝ) < β - 1)).mp hle; linarith
        linarith
      · exfalso; have h2 : β - 1 = 0 := by simpa using congrArg Prod.snd h0
        have h1 : β * (1 / 2) = 0 := by simpa using congrArg Prod.fst h0
        linarith
  have hM2 : PointedCone.maxRatio (domainCone (Set.Ioo (-1 : ℝ) 1)) (1 / 2, 1) (0, 1) = 3 / 2 := by
    refine le_antisymm
      ((PointedCone.maxRatio_le_iff hK_closed hK_sal hsp.symm hx0 (by norm_num)).mpr ?_) ?_
    · rw [mem_domainCone_iff hconv, hcl]; left
      simp only [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_one]
      refine ⟨by norm_num, ?_⟩
      norm_num
    · have hmem := PointedCone.maxRatio_smul_sub_mem hK_closed hK_sal hsp.symm hx0
      set β := PointedCone.maxRatio (domainCone (Set.Ioo (-1 : ℝ) 1)) (1 / 2, 1) (0, 1)
      rcases (mem_domainCone_iff hconv).mp hmem with ⟨hβ1, hmem_cl⟩ | h0
      · rw [hcl] at hmem_cl
        simp only [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
          mul_one] at hβ1 hmem_cl
        have hge : -1 ≤ (β - 1)⁻¹ * (β * 0 - 1 / 2) := hmem_cl.1
        have : -(β - 1) ≤ -(1 / 2) := by
          have := mul_le_mul_of_nonneg_left hge (by linarith : (0 : ℝ) ≤ β - 1)
          rw [← mul_assoc, mul_inv_cancel₀ (by linarith : β - 1 ≠ 0), one_mul] at this
          linarith
        linarith
      · exfalso; have h1 : (-(1 / 2 : ℝ)) = 0 := by simpa using congrArg Prod.fst h0
        norm_num at h1
  rw [thompsonDomainDist_def, PointedCone.thompsonDist_eq_log_max hy0, hM1, hM2,
    max_eq_left (by norm_num)]

/-- Positive witness on the open unit ball $B(0, 1) \subset \mathbb{R}^2$
(`EuclideanSpace ℝ (Fin 2)`): the ball is a bounded open convex domain whose Hilbert metric
satisfies $d_{H, B(0,1)}(0, \tfrac{1}{2} e_0) = \log 3$. -/
private theorem hilbertDomainDist_euclideanBall_witness :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := _root_.Metric.ball 0 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    IsOpen D ∧ Convex ℝ D ∧ Bornology.IsBounded D ∧
      hilbertDomainDist D 0 ((1 / 2 : ℝ) • e₀) = Real.log 3 := by
  intro D e₀
  have hopen : IsOpen D := _root_.Metric.isOpen_ball
  have hconv : Convex ℝ D := convex_ball 0 1
  have hbdd : Bornology.IsBounded D := _root_.Metric.isBounded_ball
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hx : (0 : EuclideanSpace ℝ (Fin 2)) ∈ D := _root_.Metric.mem_ball_self one_pos
  have hy : (1 / 2 : ℝ) • e₀ ∈ D := by
    rw [_root_.Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num),
      he₀_norm]
    norm_num
  have hfr : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 → u ∈ frontier D := fun u hu ↦ by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, _root_.Metric.mem_sphere,
      dist_zero_right]
    exact hu
  have ha : -e₀ ∈ frontier D := hfr (-e₀) (by rw [norm_neg, he₀_norm])
  have hb : e₀ ∈ frontier D := hfr e₀ he₀_norm
  have hax : (0 : EuclideanSpace ℝ (Fin 2)) ∈ openSegment ℝ (-e₀) ((1 / 2 : ℝ) • e₀) :=
    ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, by
      rw [smul_neg, smul_smul]; norm_num⟩
  have hyb : (1 / 2 : ℝ) • e₀ ∈ openSegment ℝ 0 e₀ :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩
  have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ (1 / 2 : ℝ) • e₀ := fun h ↦ by
    have := congrArg norm h
    rw [norm_zero, norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm] at this
    norm_num at this
  refine ⟨hopen, hconv, hbdd, ?_⟩
  rw [hilbertDomainDist_eq_log_crossRatio hopen hconv hbdd hx hy hne ha hb hax hyb]
  have h1 : ‖(1 / 2 : ℝ) • e₀ - (-e₀)‖ = 3 / 2 := by
    rw [sub_neg_eq_add, show (1 / 2 : ℝ) • e₀ + e₀ = (3 / 2 : ℝ) • e₀ by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, add_smul, one_smul],
      norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
  have h2 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - e₀‖ = 1 := by rw [zero_sub, norm_neg, he₀_norm]
  have h3 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - (-e₀)‖ = 1 := by rw [zero_sub, neg_neg, he₀_norm]
  have h4 : ‖(1 / 2 : ℝ) • e₀ - e₀‖ = 1 / 2 := by
    have heq : (1 / 2 : ℝ) • e₀ - e₀ = (-(1 / 2 : ℝ)) • e₀ := by
      rw [show (-(1 / 2 : ℝ)) = 1 / 2 - 1 by norm_num, sub_smul, one_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num), he₀_norm, mul_one]
  rw [h1, h2, h3, h4]
  norm_num

/-- Negative witness showing necessity of boundedness for closedness: for the unbounded open convex
ray $D = (0, \infty) \subset \mathbb{R}$, `PaperLib.Metric.domainCone D` is not closed in
$\mathbb{R} \times \mathbb{R}$. -/
theorem not_isClosed_domainCone_Ioi :
    IsOpen (Set.Ioi (0 : ℝ)) ∧ Convex ℝ (Set.Ioi (0 : ℝ)) ∧
      ¬ IsClosed (domainCone (Set.Ioi (0 : ℝ)) : Set (ℝ × ℝ)) := by
  refine ⟨isOpen_Ioi, convex_Ioi 0, fun hclosed ↦ ?_⟩
  have hcl : closure (Set.Ioi (0 : ℝ)) = Set.Ici 0 := closure_Ioi 0
  have hu : ∀ n : ℕ, ((1 : ℝ), 1 / ((n : ℝ) + 1)) ∈ domainCone (Set.Ioi (0 : ℝ)) := fun n ↦ by
    rw [mem_domainCone_iff (convex_Ioi 0), hcl]
    left
    refine ⟨by positivity, ?_⟩
    simp only [one_div, inv_inv, smul_eq_mul, mul_one, Set.mem_Ici]
    positivity
  have hlim : Tendsto (fun n : ℕ ↦ ((1 : ℝ), 1 / ((n : ℝ) + 1))) atTop (𝓝 ((1 : ℝ), (0 : ℝ))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat
  have hmem := hclosed.mem_of_tendsto hlim (Eventually.of_forall hu)
  rcases (mem_domainCone_iff (convex_Ioi 0)).mp hmem with ⟨hpos, _⟩ | h0
  · exact lt_irrefl (0 : ℝ) hpos
  · exact one_ne_zero (congrArg Prod.fst h0)

/-- Negative witness showing necessity of boundedness for normality: for the unbounded open convex
set $D = \mathbb{R}$, `PaperLib.Metric.domainCone D` is not a normal cone. -/
theorem not_isNormalCone_domainCone_univ :
    IsOpen (Set.univ : Set ℝ) ∧ Convex ℝ (Set.univ : Set ℝ) ∧
      ¬ PointedCone.IsNormalCone (domainCone (Set.univ : Set ℝ)) := by
  refine ⟨isOpen_univ, convex_univ, fun hnorm ↦ ?_⟩
  obtain ⟨C, hC, hC_norm⟩ := (PointedCone.isNormalCone_iff _).mp hnorm
  have hp : ((2 * C + 1 : ℝ), (1 : ℝ)) ∈ domainCone (Set.univ : Set ℝ) := by
    rw [mem_domainCone_iff convex_univ]; exact Or.inl ⟨one_pos, by simp⟩
  have hq : (-(2 * C + 1 : ℝ), (1 : ℝ)) ∈ domainCone (Set.univ : Set ℝ) := by
    rw [mem_domainCone_iff convex_univ]; exact Or.inl ⟨one_pos, by simp⟩
  have hle := hC_norm _ hp _ hq
  have hsum : ((2 * C + 1 : ℝ), (1 : ℝ)) + (-(2 * C + 1 : ℝ), (1 : ℝ)) = (0, 2) := by
    ext <;> norm_num
  rw [hsum] at hle
  change max ‖(2 * C + 1 : ℝ)‖ ‖(1 : ℝ)‖ ≤ C * max ‖(0 : ℝ)‖ ‖(2 : ℝ)‖ at hle
  simp only [Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * C + 1), norm_one, norm_zero,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), max_eq_right (by norm_num : (0 : ℝ) ≤ 2),
    max_eq_left (by linarith : (1 : ℝ) ≤ 2 * C + 1)] at hle
  linarith

end DomainWitnesses

end PaperLib.Metric
