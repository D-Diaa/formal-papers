/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.Jung
public import PaperLib.Geometry.Convex.StarBody
public import PaperLib.Geometry.Convex.SupportFunction

import PaperLib.Geometry.Convex.ConvexJoin
import PaperLib.Geometry.Convex.Tomography.ConstantWidthApprox
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Constant-Width Convex Bodies: Inscribed Balls, Normal Chords, and Radial Boundaries

This module develops foundational Euclidean geometry of constant-width convex bodies over
`Mathlib`, `TauCeti`, and `PaperLib`, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Maximal inscribed balls and upper-hemisphere contact**:
   - Compact sets $K \subseteq E$ ($\dim E \ge 1$) with nonempty interior contain a closed ball
     $\overline{B}(c, r)$ ($r > 0$) of maximal radius
     (`PaperLib.Metric.exists_maximal_closedBall_subset`).
   - Every closed hemisphere of a maximal inscribed sphere $S(c, r)$ meets $\partial K$
     (`PaperLib.Metric.exists_mem_sphere_inter_frontier_inner_nonneg`).
2. **Normal-chord characterization of constant width (Chakerian–Groemer)**:
   - For $\dim E \ge 2$, if every chord joining parallel supporting hyperplanes with unit normal $u$
     has $\|p - q\| = \langle p - q, u \rangle$, then $K$ has constant width $\mathrm{diam}(K)$
     (`PaperLib.ConvexBody.hasConstantWidth_of_parallel_support_chord_normal`).
3. **Structure of convex bodies of positive constant width**:
   - Diameter identity $\mathrm{diam}(K) = w$ (`PaperLib.ConvexBody.HasConstantWidth.diam_eq`),
     strict inward supporting normals
     (`PaperLib.ConvexBody.HasConstantWidth.exists_strict_inward_normal`), and extreme points
     $\partial K \subseteq \mathrm{ext}(K)$
     (`PaperLib.ConvexBody.HasConstantWidth.frontier_subset_extremePoints`).
   - Concentric inball and circumsphere about $c = \mathrm{circumcenter}(K)$ with circumradius
     $R = \mathrm{circumradius}(K, c)$ and inradius $r = w - R$: $0 < r \le R$,
     $\overline{B}(c, r) \subseteq K \subseteq \overline{B}(c, R)$, maximality of
     $\overline{B}(c, r)$, Jung's lower bound $(\sqrt{2(d+1)/d} - 1) R \le r$, and antipodal
     contact between $S(c, r) \cap \partial K$ and $S(c, R) \cap \partial K$
     (`PaperLib.ConvexBody.HasConstantWidth.closedBall_circumcenter_sub_circumradius_subset`,
     `PaperLib.ConvexBody.HasConstantWidth.inradius_pos`,
     `PaperLib.ConvexBody.HasConstantWidth.inradius_le_circumradius`,
     `PaperLib.ConvexBody.subset_closedBall_circumcenter`,
     `PaperLib.ConvexBody.HasConstantWidth.maximal_closedBall_circumcenter_sub_circumradius`,
     `PaperLib.ConvexBody.HasConstantWidth.jung_le_inradius`,
     `PaperLib.ConvexBody.HasConstantWidth.antipodal_mem_circumSphere_of_mem_inSphere`,
     `PaperLib.ConvexBody.HasConstantWidth.antipodal_mem_inSphere_of_mem_circumSphere`).
4. **Continuous radial boundary parametrization**:
   - Continuity, radial bounds, frontier image, and frontier characterization of
     `Convex.radialFun (K : Set E)` for origin-interior convex bodies
     (`PaperLib.ConvexBody.continuousOn_radialFun`,
     `PaperLib.ConvexBody.le_radialFun_of_closedBall_subset`,
     `PaperLib.ConvexBody.radialFun_le_of_subset_closedBall`,
     `PaperLib.ConvexBody.radialFun_smul_mem_frontier_of_closedBall_subset`,
     `PaperLib.ConvexBody.mem_frontier_iff_radialFun`).
5. **Concrete witnesses**:
   - Ball circumcenter/circumradius
     (`PaperLib.ConvexBody.hasConstantWidth_closedBall_circumcenter_eq`,
     `PaperLib.ConvexBody.unitBall_euclideanFinTwo_inradius_circumradius`) and rectangular
     counterexample (`PaperLib.ConvexBody.not_parallel_support_chord_normal_rectOneTwo`).

## Main declarations

- `PaperLib.Metric.exists_maximal_closedBall_subset`,
  `PaperLib.Metric.exists_mem_sphere_inter_frontier_inner_nonneg`
- `PaperLib.ConvexBody.hasConstantWidth_of_parallel_support_chord_normal`
- `PaperLib.ConvexBody.HasConstantWidth.diam_eq`,
  `PaperLib.ConvexBody.HasConstantWidth.exists_strict_inward_normal`,
  `PaperLib.ConvexBody.HasConstantWidth.frontier_subset_extremePoints`
- `PaperLib.ConvexBody.HasConstantWidth.inradius_pos`,
  `PaperLib.ConvexBody.HasConstantWidth.inradius_le_circumradius`,
  `PaperLib.ConvexBody.HasConstantWidth.closedBall_circumcenter_sub_circumradius_subset`,
  `PaperLib.ConvexBody.subset_closedBall_circumcenter`,
  `PaperLib.ConvexBody.HasConstantWidth.maximal_closedBall_circumcenter_sub_circumradius`,
  `PaperLib.ConvexBody.HasConstantWidth.jung_le_inradius`,
  `PaperLib.ConvexBody.HasConstantWidth.antipodal_mem_circumSphere_of_mem_inSphere`,
  `PaperLib.ConvexBody.HasConstantWidth.antipodal_mem_inSphere_of_mem_circumSphere`
- `PaperLib.ConvexBody.continuousOn_radialFun`,
  `PaperLib.ConvexBody.le_radialFun_of_closedBall_subset`,
  `PaperLib.ConvexBody.radialFun_le_of_subset_closedBall`,
  `PaperLib.ConvexBody.radialFun_smul_mem_frontier_of_closedBall_subset`,
  `PaperLib.ConvexBody.mem_frontier_iff_radialFun`
- `PaperLib.ConvexBody.hasConstantWidth_closedBall_circumcenter_eq`,
  `PaperLib.ConvexBody.unitBall_euclideanFinTwo_inradius_circumradius`,
  `PaperLib.ConvexBody.not_parallel_support_chord_normal_rectOneTwo`

## References

- H. Martini, L. Montejano, and D. Oliveros, *Bodies of Constant Width*, Birkhäuser, 2019.
  `doi:10.1007/978-3-030-03868-7`.
- G. D. Chakerian and H. Groemer, *Convex Bodies of Constant Width*, in *Convexity and Its
  Applications*, Birkhäuser, 1983. `doi:10.1007/978-3-0348-5858-8_3`.
- G. D. Chakerian, *Sets of constant width*, Pacific Journal of Mathematics 19(1) (1966),
  13–21. `doi:10.2140/pjm.1966.19.13`.
- O. Schramm, *Illuminating sets of constant width*, Mathematika 35(2) (1988), 180–189.
  `doi:10.1112/s0025579300015175`.
- V. Kadets, *Coverings by convex bodies and inscribed balls*, Proceedings of the American
  Mathematical Society 133(5) (2004), 1491–1495. `doi:10.1090/s0002-9939-04-07650-6`.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd expanded ed., Cambridge
  University Press, 2014. `doi:10.1017/cbo9781139003858`.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace PaperLib

/-! ### Private analytic and geometric helpers -/

private lemma eq_smul_of_norm_eq_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v u : E} (hu : ‖u‖ = 1) (hvu : ‖v‖ = inner ℝ v u) :
    v = ‖v‖ • u := by
  have hsq : ‖v - ‖v‖ • u‖ ^ 2 = 0 := by
    rw [@norm_sub_sq_real E, inner_smul_right, norm_smul, Real.norm_of_nonneg (norm_nonneg v),
      hu, mul_one, ← hvu]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma norm_inv_smul_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma exists_unit_vector_of_one_le_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hd : 1 ≤ Module.finrank ℝ E) :
    ∃ u : E, ‖u‖ = 1 := by
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact ⟨‖x‖⁻¹ • x, norm_inv_smul_unit hx⟩

private lemma closedBall_subset_compl_of_infDist_ge {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsCompact K)
    {c : E} {r : ℝ} (hr : 0 < r) (hdist : r ≤ _root_.Metric.infDist c Kᶜ) :
    _root_.Metric.closedBall c r ⊆ K := by
  have hball_sub : _root_.Metric.ball c r ⊆ K := fun x hx ↦ by
    by_contra hxK
    have hle : _root_.Metric.infDist c Kᶜ ≤ dist c x := _root_.Metric.infDist_le_dist_of_mem hxK
    rw [_root_.Metric.mem_ball, dist_comm] at hx
    linarith
  exact closure_ball c hr.ne' ▸ closure_minimal hball_sub hK.isClosed

private lemma infDist_le_of_closedBall_subset_compl {E : Type*} [NormedAddCommGroup E]
    {K : Set E} (hK_ne : Kᶜ.Nonempty) {c : E} {r : ℝ}
    (hsub : _root_.Metric.closedBall c r ⊆ K) : r ≤ _root_.Metric.infDist c Kᶜ :=
  (_root_.Metric.le_infDist hK_ne).mpr fun _ hy ↦ not_lt.mp fun hlt ↦
    hy (hsub (_root_.Metric.mem_closedBall'.mpr hlt.le))

private lemma hasConstantWidth_iff_forall_innerWidth_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : _root_.ConvexBody E} {w : ℝ} :
    K.HasConstantWidth w ↔ ∀ u : E, ‖u‖ = 1 → K.innerWidth u = w := by
  rw [_root_.ConvexBody.hasConstantWidth_iff]
  refine ⟨fun h u hu ↦ by rw [K.innerWidth_eq_width_toDual]; exact h _ (by simp [hu]),
    fun h f hf ↦ ?_⟩
  let u : E := (InnerProductSpace.toDual ℝ E).symm f
  rw [← (InnerProductSpace.toDual ℝ E).apply_symm_apply f, ← K.innerWidth_eq_width_toDual]
  exact h u (by simp [u, hf])

private lemma radialFun_eq_inv_gauge_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : _root_.ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) {x : E} (hx : x ≠ 0) :
    Convex.radialFun (K : Set E) x = (gauge (K : Set E) x)⁻¹ := by
  have hg_pos : 0 < gauge (K : Set E) x := (K.gauge_pos_iff hK).mpr hx
  have hset : {c : ℝ | 0 ≤ c ∧ c • x ∈ (K : Set E)} = Icc 0 (gauge (K : Set E) x)⁻¹ := by
    ext c
    simp only [mem_ofPred_eq, mem_Icc]
    refine and_congr_right fun hc ↦ ?_
    rcases hc.eq_or_lt with rfl | hc_pos
    · simp [inv_nonneg.mpr hg_pos.le, interior_subset hK]
    · have hmem : c • x ∈ (K : Set E) ↔ x ∈ c⁻¹ • (K : Set E) := by
        rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc_pos.ne'), inv_inv]
      rw [hmem, ← K.gauge_le_iff_mem_smul hK (inv_pos.mpr hc_pos), le_inv_comm₀ hg_pos hc_pos]
  rw [Convex.radialFun_def, hset, csSup_Icc (inv_nonneg.mpr hg_pos.le)]

private lemma dist_le_innerWidth_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : _root_.ConvexBody E} {w : ℝ} (hw0 : 0 ≤ w) (hwidth : ∀ u : E, ‖u‖ = 1 → K.innerWidth u = w)
    {x y : E} (hx : x ∈ (K : Set E)) (hy : y ∈ (K : Set E)) : dist x y ≤ w := by
  by_cases hxy : x = y
  · simp [hxy, hw0]
  · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    set u : E := ‖x - y‖⁻¹ • (x - y)
    calc dist x y = ‖x - y‖ := dist_eq_norm x y
      _ = inner ℝ (x - y) u := by
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [norm_ne_zero_iff.mpr hne]
      _ = inner ℝ x u + inner ℝ y (-u) := by rw [inner_sub_left, inner_neg_right]; ring
      _ ≤ K.innerSupportFun u + K.innerSupportFun (-u) :=
          add_le_add (K.inner_le_innerSupportFun u hx) (K.inner_le_innerSupportFun (-u) hy)
      _ = K.innerWidth u := (K.innerWidth_def u).symm
      _ = w := hwidth u (norm_inv_smul_unit hne)

private lemma antipodal_mem_frontier_of_sub_eq_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : _root_.ConvexBody E} {w : ℝ} (hw0 : 0 ≤ w)
    (hdiam : _root_.Metric.diam (K : Set E) = w) {p q u : E} (hu : ‖u‖ = 1)
    (hpK : p ∈ (K : Set E)) (hqK : q ∈ (K : Set E)) (hpq : p - q = w • u) :
    q ∈ frontier (K : Set E) := by
  rw [K.isClosed.frontier_eq]
  refine ⟨hqK, fun hq_int ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := _root_.Metric.isOpen_iff.mp isOpen_interior q hq_int
  have hmem : q - (δ / 2) • u ∈ (K : Set E) := interior_subset <| hδ_sub <| by
    rw [_root_.Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity), hu, mul_one]
    linarith
  have hdist_gt : w < dist p (q - (δ / 2) • u) := by
    rw [dist_eq_norm, show p - (q - (δ / 2) • u) = (p - q) + (δ / 2) • u by abel,
      hpq, ← add_smul, norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one]
    linarith
  linarith [hdiam ▸ _root_.Metric.dist_le_diam_of_mem K.isBounded hpK hmem]

/-! ### 1. Maximal inscribed balls and upper-hemisphere contact -/

namespace Metric

open _root_.Metric

section MaximalBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every compact subset $K$ of a real inner product space $E$ with $\dim E \ge 1$ and nonempty
interior contains a closed ball $\overline{B}(c, r)$ of strictly positive maximal radius $r > 0$. -/
theorem exists_maximal_closedBall_subset {K : Set E} (hK : IsCompact K)
    (hInt : (interior K).Nonempty) (hd : 1 ≤ Module.finrank ℝ E) :
    ∃ c : E, ∃ r : ℝ, 0 < r ∧ _root_.Metric.closedBall c r ⊆ K ∧
      ∀ c' r', _root_.Metric.closedBall c' r' ⊆ K → r' ≤ r := by
  obtain ⟨u₀, hu₀⟩ := exists_unit_vector_of_one_le_finrank hd
  obtain ⟨x₀, hx₀⟩ := hInt
  have hKc_ne : Kᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
    refine ⟨(R + 1) • u₀, fun hmem ↦ ?_⟩
    have hle := mem_closedBall_zero_iff.mp (hR hmem)
    have hR0 : 0 ≤ R :=
      (norm_nonneg x₀).trans (mem_closedBall_zero_iff.mp (hR (interior_subset hx₀)))
    rw [norm_smul, Real.norm_of_nonneg (by linarith), hu₀, mul_one] at hle
    linarith
  obtain ⟨c, _, hcmax⟩ :=
    hK.exists_isMaxOn ⟨x₀,
      interior_subset hx₀⟩ (_root_.Metric.continuous_infDist_pt Kᶜ).continuousOn
  set r : ℝ := _root_.Metric.infDist c Kᶜ
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    _root_.Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  have hr_pos : 0 < r := hr₀_pos.trans_le
    ((infDist_le_of_closedBall_subset_compl hKc_ne hr₀_sub).trans (hcmax (interior_subset hx₀)))
  refine ⟨c, r, hr_pos, closedBall_subset_compl_of_infDist_ge hK hr_pos le_rfl,
    fun c' r' hsub' ↦ ?_⟩
  rcases le_or_gt r' 0 with hr' | hr'
  · linarith
  · exact (infDist_le_of_closedBall_subset_compl hKc_ne hsub').trans
      (hcmax (hsub' (_root_.Metric.mem_closedBall_self hr'.le)))

variable [FiniteDimensional ℝ E]

/-- **Upper-hemisphere contact lemma**: if $\overline{B}(c, r) \subseteq K$ ($r > 0$) is a maximal
closed ball inscribed in a compact subset $K$ of a finite-dimensional real inner product space $E$,
then for every unit vector $u \in E$ there exists $x \in S(c, r) \cap \partial K$ such that
$\langle x - c, u \rangle \ge 0$. -/
theorem exists_mem_sphere_inter_frontier_inner_nonneg {K : Set E} (hK : IsCompact K)
    {c : E} {r : ℝ} (hr : 0 < r) (hsub : _root_.Metric.closedBall c r ⊆ K)
    (hmax : ∀ c' r', _root_.Metric.closedBall c' r' ⊆ K → r' ≤ r) {u : E} (hu : ‖u‖ = 1) :
    ∃ x ∈ _root_.Metric.sphere c r ∩ frontier K, 0 ≤ inner ℝ (x - c) u := by
  by_contra hno
  push Not at hno
  set Spos : Set E := {x ∈ _root_.Metric.sphere c r | 0 ≤ inner ℝ (x - c) u}
  have hSpos_ne : Spos.Nonempty := ⟨c + r • u,
    by rw [_root_.Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le, hu, mul_one],
    by rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow,
      mul_one]; exact hr.le⟩
  have hSpos_cpt : IsCompact Spos :=
    (isCompact_sphere c r).inter_right
      (isClosed_le (α := ℝ) continuous_const
        ((continuous_id.sub continuous_const).inner continuous_const))
  have hSpos_int : Spos ⊆ interior K := fun x hx ↦ by
    by_contra hx_nint
    exact not_lt.mpr hx.2 (hno x ⟨hx.1, by
      rw [hK.isClosed.frontier_eq]
      exact ⟨hsub (_root_.Metric.sphere_subset_closedBall hx.1), hx_nint⟩⟩)
  have hKc_ne : (interior K)ᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
    have hR0 : 0 ≤ R :=
      (norm_nonneg c).trans
        (mem_closedBall_zero_iff.mp (hR (hsub (_root_.Metric.mem_closedBall_self hr.le))))
    refine ⟨(R + 1) • u, fun hmem ↦ ?_⟩
    have hle := mem_closedBall_zero_iff.mp (hR (interior_subset hmem))
    rw [norm_smul, Real.norm_of_nonneg (by linarith), hu, mul_one] at hle
    linarith
  obtain ⟨x₀, hx₀_S, hx₀_min⟩ :=
    hSpos_cpt.exists_isMinOn hSpos_ne
      (_root_.Metric.continuous_infDist_pt (interior K)ᶜ).continuousOn
  set d : ℝ := _root_.Metric.infDist x₀ (interior K)ᶜ
  have hd_pos : 0 < d := (isOpen_interior.isClosed_compl.notMem_iff_infDist_pos hKc_ne).mp
    (by simpa using hSpos_int hx₀_S)
  set δ : ℝ := min (d / 4) (r / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_d : δ ≤ d / 4 := min_le_left _ _
  have hδ_lt_r : δ ≤ r / 2 := min_le_right _ _
  set ε : ℝ := min (d / 4) (δ ^ 2 / (4 * r))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_le_d : ε ≤ d / 4 := min_le_left _ _
  have hε_le_sq : ε ≤ δ ^ 2 / (4 * r) := min_le_right _ _
  have hball_sub : _root_.Metric.closedBall (c + δ • u) (r + ε) ⊆ K := fun y hy ↦ by
    rw [_root_.Metric.mem_closedBall, dist_eq_norm] at hy
    set v : E := y - c
    rw [show y - (c + δ • u) = v - δ • u by simp [v]; abel] at hy
    have hsq_hy : ‖v - δ • u‖ ^ 2 ≤ (r + ε) ^ 2 := by nlinarith [norm_nonneg (v - δ • u)]
    have hexp : ‖v - δ • u‖ ^ 2 = ‖v‖ ^ 2 - 2 * δ * inner ℝ v u + δ ^ 2 := by
      rw [@norm_sub_sq_real E, inner_smul_right, norm_smul, Real.norm_of_nonneg hδ_pos.le, hu,
        mul_one]
      ring
    by_cases hvu : 0 ≤ inner ℝ v u
    · by_cases hv_le : ‖v‖ ≤ r
      · exact hsub (by rw [_root_.Metric.mem_closedBall, dist_eq_norm]; exact hv_le)
      · push Not at hv_le
        have hv_pos : 0 < ‖v‖ := hr.trans hv_le
        set w : E := c + (r / ‖v‖) • v
        have hw_S : w ∈ Spos := ⟨by
            rw [_root_.Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (div_nonneg hr.le hv_pos.le), div_mul_cancel₀ r hv_pos.ne'],
          by rw [add_sub_cancel_left, real_inner_smul_left]; positivity⟩
        have hdist_yw : dist w y ≤ δ + ε := by
          have hwy : w - y = ((r / ‖v‖) - 1) • v := by
            rw [show w - y = (r / ‖v‖) • v - v by simp [w, v]; abel, sub_smul, one_smul]
          have hnorm_wy : ‖w - y‖ = ‖v‖ - r := by
            rw [hwy, norm_smul, Real.norm_eq_abs,
              abs_of_nonpos (sub_nonpos.mpr ((div_le_one hv_pos).mpr hv_le.le))]
            field_simp [hv_pos.ne']; ring
          have htri := norm_add_le (v - δ • u) (δ • u)
          rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hδ_pos.le, hu, mul_one] at htri
          rw [dist_eq_norm, hnorm_wy]; linarith
        refine interior_subset (by_contra fun hy_not ↦ ?_)
        have h1 : d ≤ dist w y := (hx₀_min hw_S).trans (_root_.Metric.infDist_le_dist_of_mem hy_not)
        linarith
    · push Not at hvu
      have hε_le_quarter : ε ≤ δ / 4 := by
        calc ε ≤ δ ^ 2 / (4 * r) := hε_le_sq
          _ ≤ δ ^ 2 / (4 * δ) := by gcongr; linarith
          _ = δ / 4 := by field_simp [hδ_pos.ne']
      have h1 : 2 * r * ε ≤ δ ^ 2 / 2 := by
        calc 2 * r * ε ≤ 2 * r * (δ ^ 2 / (4 * r)) :=
              mul_le_mul_of_nonneg_left hε_le_sq (by positivity)
          _ = δ ^ 2 / 2 := by field_simp [hr.ne']; ring
      have hv_sq : ‖v‖ ^ 2 < r ^ 2 := by nlinarith [hexp, hsq_hy]
      have hv_le : ‖v‖ ≤ r := by nlinarith [norm_nonneg v]
      exact hsub (by rw [_root_.Metric.mem_closedBall, dist_eq_norm]; exact hv_le)
  linarith [hmax (c + δ • u) (r + ε) hball_sub]

end MaximalBall

end Metric

/-! ### 2. Normal-chord characterization of constant width (Chakerian–Groemer) -/

namespace ConvexBody

open _root_.ConvexBody

section NormalChord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma innerWidth_eq_of_orthonormal_pair {K : _root_.ConvexBody E}
    (hchord : ∀ u : E, ‖u‖ = 1 → ∀ p ∈ (K : Set E), ∀ q ∈ (K : Set E),
      inner ℝ p u = K.innerSupportFun u → inner ℝ q (-u) = K.innerSupportFun (-u) →
      ‖p - q‖ = inner ℝ (p - q) u)
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    ∀ θ : ℝ, K.innerWidth (Real.cos θ • u + Real.sin θ • v) = K.innerWidth u := by
  let w : ℝ → E := fun t ↦ Real.cos t • u + Real.sin t • v
  let φ : ℝ → ℝ := fun t ↦ K.innerWidth (w t)
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  have hw_inner (s t : ℝ) : inner ℝ (w t) (w s) = Real.cos (s - t) := by
    simp only [w, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, hv, huv, hvu, one_pow, mul_one, mul_zero, zero_add]
    rw [Real.cos_sub]; ring
  have hw_norm (t : ℝ) : ‖w t‖ = 1 := by
    have hsq : ‖w t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hw_inner t t, sub_self, Real.cos_zero]
    nlinarith [norm_nonneg (w t)]
  have hφ_cos (s t : ℝ) : φ t * Real.cos (s - t) ≤ φ s := by
    obtain ⟨p, hpK, hpu⟩ := K.exists_mem_inner_eq_innerSupportFun (w t)
    obtain ⟨q, hqK, hqu⟩ := K.exists_mem_inner_eq_innerSupportFun (-w t)
    have hpq_inner : inner ℝ (p - q) (w t) = φ t := by
      have hq' : -inner ℝ q (w t) = K.innerSupportFun (-w t) := by simpa [inner_neg_right] using hqu
      dsimp only [φ]; rw [K.innerWidth_def, inner_sub_left, hpu]; linarith
    have hpq_eq : p - q = φ t • w t := by
      have hc := hchord (w t) (hw_norm t) p hpK q hqK hpu hqu
      have hnorm : ‖p - q‖ = φ t := hc.trans hpq_inner
      exact hnorm ▸ eq_smul_of_norm_eq_inner (hw_norm t) hc
    calc φ t * Real.cos (s - t)
        = inner ℝ (φ t • w t) (w s) := by rw [real_inner_smul_left, hw_inner]
      _ = inner ℝ p (w s) + inner ℝ q (-w s) := by
          rw [← hpq_eq, inner_sub_left, inner_neg_right]; ring
      _ ≤ K.innerSupportFun (w s) + K.innerSupportFun (-w s) :=
          add_le_add (K.inner_le_innerSupportFun (w s) hpK)
            (K.inner_le_innerSupportFun (-w s) hqK)
      _ = φ s := (K.innerWidth_def (w s)).symm
  have hderiv (t : ℝ) : HasDerivAt φ 0 t := by
    rw [hasDerivAt_iff_tendsto_slope_left_right]
    let g₁ : ℝ → ℝ := fun s ↦ φ t * Real.cos (s - t)
    let g₂ : ℝ → ℝ := fun s ↦ φ t * (Real.cos (s - t))⁻¹
    have hcos_deriv : HasDerivAt (fun s : ℝ ↦ Real.cos (s - t)) 0 t := by
      simpa using ((hasDerivAt_id t).sub_const t).cos
    have hg₁ : HasDerivAt g₁ 0 t := by simpa [g₁] using hcos_deriv.const_mul (φ t)
    have hg₂ : HasDerivAt g₂ 0 t := by
      simpa [g₂] using (hcos_deriv.inv (by simp : Real.cos (t - t) ≠ 0)).const_mul (φ t)
    have hbounds : ∀ᶠ s in 𝓝 t, g₁ s ≤ φ s ∧ φ s ≤ g₂ s := by
      have hopen : IsOpen {s : ℝ | 0 < Real.cos (s - t)} :=
        isOpen_lt continuous_const (Real.continuous_cos.comp (continuous_id.sub continuous_const))
      filter_upwards [hopen.mem_nhds (by simp : 0 < Real.cos (t - t))] with s hs
      refine ⟨hφ_cos s t, ?_⟩
      dsimp only [g₂]; rw [← div_eq_mul_inv, le_div_iff₀ hs]
      have hcos_eq : Real.cos (t - s) = Real.cos (s - t) := by rw [← Real.cos_neg (s - t), neg_sub]
      simpa [hcos_eq] using hφ_cos t s
    have hneg_div (a b s : ℝ) (hlt : s < t) (hab : a ≤ b) :
        (b - φ t) / (s - t) ≤ (a - φ t) / (s - t) := by
      have hp : 0 < t - s := sub_pos.mpr hlt
      have heq (z : ℝ) : (z - φ t) / (s - t) = (φ t - z) / (t - s) := by
        field_simp [hp.ne', (sub_neg.mpr hlt).ne]; ring
      rw [heq b, heq a]
      exact div_le_div_of_nonneg_right (by linarith) hp.le
    refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le'
        ((hasDerivAt_iff_tendsto_slope_left_right.mp hg₂).1)
        ((hasDerivAt_iff_tendsto_slope_left_right.mp hg₁).1) ?_ ?_,
      tendsto_of_tendsto_of_tendsto_of_le_of_le'
        ((hasDerivAt_iff_tendsto_slope_left_right.mp hg₁).2)
        ((hasDerivAt_iff_tendsto_slope_left_right.mp hg₂).2) ?_ ?_⟩
    · filter_upwards [nhdsWithin_le_nhds hbounds, self_mem_nhdsWithin] with s hs hlt
      simpa [slope_def_field, g₂] using hneg_div (φ s) (g₂ s) s hlt hs.2
    · filter_upwards [nhdsWithin_le_nhds hbounds, self_mem_nhdsWithin] with s hs hlt
      simpa [slope_def_field, g₁] using hneg_div (g₁ s) (φ s) s hlt hs.1
    · filter_upwards [nhdsWithin_le_nhds hbounds, self_mem_nhdsWithin] with s hs hgt
      simp only [slope_def_field, show g₁ t = φ t by simp [g₁]]
      exact div_le_div_of_nonneg_right (sub_le_sub_right hs.1 (φ t)) (sub_pos.mpr hgt).le
    · filter_upwards [nhdsWithin_le_nhds hbounds, self_mem_nhdsWithin] with s hs hgt
      simp only [slope_def_field, show g₂ t = φ t by simp [g₂]]
      exact div_le_div_of_nonneg_right (sub_le_sub_right hs.2 (φ t)) (sub_pos.mpr hgt).le
  intro θ
  simpa [φ, w] using is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) θ 0

/-- **Normal-chord characterization of constant width (Chakerian–Groemer)**: in a
finite-dimensional real inner product space $E$ with $\dim E \ge 2$, if every pair of points
$p, q \in K$ lying in parallel supporting hyperplanes with unit normal $u$ satisfies
$\|p - q\| = \langle p - q, u \rangle$, then $K$ has constant width equal to $\mathrm{diam}(K)$. -/
theorem hasConstantWidth_of_parallel_support_chord_normal
    (hd : 2 ≤ Module.finrank ℝ E) (K : _root_.ConvexBody E)
    (hchord : ∀ u : E, ‖u‖ = 1 → ∀ p ∈ (K : Set E), ∀ q ∈ (K : Set E),
      inner ℝ p u = K.innerSupportFun u → inner ℝ q (-u) = K.innerSupportFun (-u) →
      ‖p - q‖ = inner ℝ (p - q) u) :
    K.HasConstantWidth (_root_.Metric.diam (K : Set E)) := by
  obtain ⟨u₀, hu₀⟩ := exists_unit_vector_of_one_le_finrank (E := E) (by omega)
  have hwidth_eq : ∀ u : E, ‖u‖ = 1 → K.innerWidth u = K.innerWidth u₀ := by
    intro u hu
    set c : ℝ := inner ℝ u u₀
    set w : E := u - c • u₀
    have hw_orth : inner ℝ u₀ w = 0 := by
      simp only [w, c, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₀,
        one_pow, mul_one, real_inner_comm u₀ u, sub_self]
    by_cases hw0 : w = 0
    · have hu_eq : u = c • u₀ := sub_eq_zero.mp hw0
      have hc_abs : |c| = 1 := by
        have := congrArg norm hu_eq
        rw [hu, norm_smul, Real.norm_eq_abs, hu₀, mul_one] at this
        exact this.symm
      rw [hu_eq, K.innerWidth_smul, hc_abs, one_mul]
    · set v : E := ‖w‖⁻¹ • w
      have hv_norm : ‖v‖ = 1 := norm_inv_smul_unit hw0
      have huv_orth : inner ℝ u₀ v = 0 := by rw [real_inner_smul_right, hw_orth, mul_zero]
      have hsq_sum : c ^ 2 + ‖w‖ ^ 2 = 1 := by
        have h2 : ‖u‖ ^ 2 = ‖c • u₀‖ ^ 2 + ‖w‖ ^ 2 := by
          conv_lhs => rw [show u = c • u₀ + w by dsimp only [w]; abel]
          rw [@norm_add_sq_real E, real_inner_smul_left, hw_orth, mul_zero, mul_zero, add_zero]
        rw [hu, one_pow, norm_smul, Real.norm_eq_abs, hu₀, mul_one, sq_abs] at h2
        exact h2.symm
      have hc_le : |c| ≤ 1 :=
        abs_le_one_iff_mul_self_le_one.mpr (by rw [← sq]; nlinarith [sq_nonneg ‖w‖])
      set θ : ℝ := Real.arccos c
      have hcos : Real.cos θ = c := Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
      have hsin : Real.sin θ = ‖w‖ := by
        rw [Real.sin_arccos, show 1 - c ^ 2 = ‖w‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg w)]
      have hu_decomp : u = Real.cos θ • u₀ + Real.sin θ • v := by
        rw [hcos, hsin]
        simp only [v, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0), one_smul, w]
        abel
      rw [hu_decomp]
      exact innerWidth_eq_of_orthonormal_pair hchord hu₀ hv_norm huv_orth θ
  have hdiam_eq : _root_.Metric.diam (K : Set E) = K.innerWidth u₀ := by
    refine le_antisymm
      (_root_.Metric.diam_le_of_forall_dist_le (K.innerWidth_nonneg u₀) fun x hx y hy ↦
        dist_le_innerWidth_of_mem (K.innerWidth_nonneg u₀) hwidth_eq hx hy) ?_
    obtain ⟨p, hpK, hpu⟩ := K.exists_mem_inner_eq_innerSupportFun u₀
    obtain ⟨q, hqK, hqu⟩ := K.exists_mem_inner_eq_innerSupportFun (-u₀)
    have hpq : ‖p - q‖ = K.innerWidth u₀ := by
      have hq' : -inner ℝ q u₀ = K.innerSupportFun (-u₀) := by simpa [inner_neg_right] using hqu
      rw [hchord u₀ hu₀ p hpK q hqK hpu hqu, inner_sub_left, hpu, innerWidth_def]; linarith
    exact hpq ▸ dist_eq_norm p q ▸ _root_.Metric.dist_le_diam_of_mem K.isBounded hpK hqK
  exact hdiam_eq ▸ hasConstantWidth_iff_forall_innerWidth_aux.mpr hwidth_eq

end NormalChord

/-! ### 3. Structure of convex bodies of positive constant width -/

section ConstantWidthStructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A convex body of constant width $w$ in a finite-dimensional real inner product space of
dimension at least $1$ has diameter equal to $w$. -/
theorem HasConstantWidth.diam_eq {K : _root_.ConvexBody E} {w : ℝ} (hw : K.HasConstantWidth w)
    (hd : 1 ≤ Module.finrank ℝ E) : _root_.Metric.diam (K : Set E) = w := by
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨u₀, hu₀⟩ := exists_unit_vector_of_one_le_finrank hd
  refine le_antisymm
    (_root_.Metric.diam_le_of_forall_dist_le hw.nonneg fun x hx y hy ↦
      dist_le_innerWidth_of_mem hw.nonneg (hasConstantWidth_iff_forall_innerWidth_aux.mp hw) hx hy)
    ?_
  obtain ⟨p, hpK, hpu⟩ := K.exists_mem_inner_eq_innerSupportFun u₀
  obtain ⟨q, hqK, hqu⟩ := K.exists_mem_inner_eq_innerSupportFun (-u₀)
  have hinner : inner ℝ (p - q) u₀ = w := by
    have hq' : -inner ℝ q u₀ = K.innerSupportFun (-u₀) := by simpa [inner_neg_right] using hqu
    have hw' := hasConstantWidth_iff_forall_innerWidth_aux.mp hw u₀ hu₀
    rw [innerWidth_def] at hw'; rw [inner_sub_left, hpu]; linarith
  calc w = inner ℝ (p - q) u₀ := hinner.symm
    _ ≤ ‖p - q‖ * ‖u₀‖ := real_inner_le_norm (p - q) u₀
    _ = dist p q := by rw [hu₀, mul_one, dist_eq_norm]
    _ ≤ _root_.Metric.diam (K : Set E) := _root_.Metric.dist_le_diam_of_mem K.isBounded hpK hqK

private lemma exists_antipodal_sub_eq_smul {K : _root_.ConvexBody E} {w : ℝ}
    (hw : K.HasConstantWidth w) {u p : E} (hu : ‖u‖ = 1)
    (hpK : p ∈ (K : Set E)) (hpu : inner ℝ p u = K.innerSupportFun u) :
    ∃ q ∈ (K : Set E), p - q = w • u := by
  have hd : 1 ≤ Module.finrank ℝ E := by
    by_contra h0
    have hfin : Module.finrank ℝ E = 0 := by omega
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hfin
    simp [Subsingleton.elim u 0] at hu
  obtain ⟨q, hqK, hqu⟩ := K.exists_mem_inner_eq_innerSupportFun (-u)
  have hinner : inner ℝ (p - q) u = w := by
    have hq' : -inner ℝ q u = K.innerSupportFun (-u) := by simpa [inner_neg_right] using hqu
    have hw' := hasConstantWidth_iff_forall_innerWidth_aux.mp hw u hu
    rw [innerWidth_def] at hw'; rw [inner_sub_left, hpu]; linarith
  have hnorm_eq : ‖p - q‖ = w := le_antisymm
    (dist_eq_norm p q ▸ HasConstantWidth.diam_eq hw hd ▸
      _root_.Metric.dist_le_diam_of_mem K.isBounded hpK hqK)
    (by calc w = inner ℝ (p - q) u := hinner.symm
          _ ≤ ‖p - q‖ * ‖u‖ := real_inner_le_norm (p - q) u
          _ = ‖p - q‖ := by rw [hu, mul_one])
  exact ⟨q, hqK, hnorm_eq ▸ eq_smul_of_norm_eq_inner hu (hnorm_eq.trans hinner.symm)⟩

/-- **Concentric inscribed ball and circumsphere**: for a convex body $K$ of constant width $w$
with circumcenter $c$ and circumradius $R$, the closed ball $\overline{B}(c, w - R)$ is contained
in $K$. -/
theorem HasConstantWidth.closedBall_circumcenter_sub_circumradius_subset
    {K : _root_.ConvexBody E} {w : ℝ} (hw : K.HasConstantWidth w) :
    _root_.Metric.closedBall (_root_.Metric.circumcenter K.nonempty K.isBounded)
      (w - _root_.Metric.circumradius (K : Set E)
        (_root_.Metric.circumcenter K.nonempty K.isBounded)) ⊆
      (K : Set E) := by
  set c := _root_.Metric.circumcenter K.nonempty K.isBounded
  set R := _root_.Metric.circumradius (K : Set E) c
  intro y hy
  by_contra hyK
  obtain ⟨f, α, hK_lt, hy_gt⟩ := geometric_hahn_banach_closed_point K.convex K.isClosed hyK
  set v : E := (InnerProductSpace.toDual ℝ E).symm f
  have hf_eq (z : E) : f z = inner ℝ z v := by rw [real_inner_comm]; simp [v]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    obtain ⟨x₀, hx₀⟩ := K.nonempty
    have h1 := hK_lt x₀ hx₀
    simp [hf_eq, hv0] at h1 hy_gt; linarith
  set u : E := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := norm_inv_smul_unit hv_ne
  have hsup_lt : K.innerSupportFun u < inner ℝ y u := by
    obtain ⟨x₀, hx₀, hx₀u⟩ := K.exists_mem_inner_eq_innerSupportFun u
    rw [← hx₀u, real_inner_smul_right, real_inner_smul_right]
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr (norm_pos_iff.mpr hv_ne))
    rw [← hf_eq, ← hf_eq]; exact (hK_lt x₀ hx₀).trans hy_gt
  obtain ⟨q, hqK, hqu⟩ := K.exists_mem_inner_eq_innerSupportFun (-u)
  have hinner_qc : inner ℝ (c - q) u ≤ R := by
    calc inner ℝ (c - q) u ≤ ‖c - q‖ * ‖u‖ := real_inner_le_norm (c - q) u
      _ = dist c q := by rw [hu_norm, mul_one, dist_eq_norm]
      _ ≤ R := _root_.Metric.dist_le_circumradius K.isBounded hqK c
  have hinner_yc : inner ℝ (y - c) u ≤ w - R := by
    calc inner ℝ (y - c) u ≤ ‖y - c‖ * ‖u‖ := real_inner_le_norm (y - c) u
      _ = dist y c := by rw [hu_norm, mul_one, dist_eq_norm]
      _ ≤ w - R := _root_.Metric.mem_closedBall.mp hy
  have hwidth : K.innerSupportFun u + K.innerSupportFun (-u) = w := by
    rw [← K.innerWidth_def u]; exact hasConstantWidth_iff_forall_innerWidth_aux.mp hw u hu_norm
  have hq_neg : K.innerSupportFun (-u) = -inner ℝ q u := by rw [← hqu, inner_neg_right]
  have h1 : inner ℝ (y - q) u ≤ w := by
    rw [show y - q = (y - c) + (c - q) by abel, inner_add_left]; linarith
  rw [inner_sub_left] at h1
  linarith

/-- For a convex body $K$ of constant width $w$ in a finite-dimensional real inner product
space of dimension $d \ge 1$, the Jung inequality yields the sharp inradius lower bound
$(\sqrt{2(d + 1) / d} - 1) R \le w - R$, where $R$ is the circumradius of $K$. -/
theorem HasConstantWidth.jung_le_inradius {K : _root_.ConvexBody E} {w : ℝ}
    (hw : K.HasConstantWidth w) (hd : 1 ≤ Module.finrank ℝ E) :
    (Real.sqrt (2 * ((Module.finrank ℝ E : ℝ) + 1) / (Module.finrank ℝ E : ℝ)) - 1) *
        _root_.Metric.circumradius (K : Set E)
          (_root_.Metric.circumcenter K.nonempty K.isBounded) ≤
      w - _root_.Metric.circumradius (K : Set E)
        (_root_.Metric.circumcenter K.nonempty K.isBounded) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  have h2d1_pos : 0 < 2 * (d + 1) := by positivity
  have hjung := _root_.Metric.jung_circumradius_le K.nonempty K.isBounded
  rw [HasConstantWidth.diam_eq hw hd] at hjung
  have hsqrt_pos : 0 < Real.sqrt (d / (2 * (d + 1))) := Real.sqrt_pos.mpr (div_pos hd_pos h2d1_pos)
  have hmul : Real.sqrt (2 * (d + 1) / d) *
      _root_.Metric.circumradius (K : Set E)
        (_root_.Metric.circumcenter K.nonempty K.isBounded) ≤ w := by
    rwa [← inv_div, Real.sqrt_inv, inv_mul_le_iff₀ hsqrt_pos]
  linarith

/-- For a convex body $K$ of positive constant width $w > 0$ in a finite-dimensional real inner
product space of dimension $d \ge 1$, the inradius $w - R$ is strictly positive. -/
theorem HasConstantWidth.inradius_pos {K : _root_.ConvexBody E} {w : ℝ}
    (hw : K.HasConstantWidth w) (hw_pos : 0 < w) (hd : 1 ≤ Module.finrank ℝ E) :
    0 < w - _root_.Metric.circumradius (K : Set E)
      (_root_.Metric.circumcenter K.nonempty K.isBounded) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  have h2d1_pos : 0 < 2 * (d + 1) := by positivity
  have hjung := _root_.Metric.jung_circumradius_le K.nonempty K.isBounded
  rw [HasConstantWidth.diam_eq hw hd] at hjung
  have hsqrt_lt : Real.sqrt (d / (2 * (d + 1))) < 1 := by
    calc Real.sqrt (d / (2 * (d + 1))) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (div_nonneg hd_pos.le h2d1_pos.le)
            ((div_lt_one h2d1_pos).mpr (by linarith))
      _ = 1 := Real.sqrt_one
  linarith [hjung.trans_lt (by nlinarith : Real.sqrt (d / (2 * (d + 1))) * w < w)]

/-- For a convex body $K$ of constant width $w$ in a finite-dimensional real inner product space of
dimension $d \ge 1$, the inradius $w - R$ does not exceed the circumradius $R$. -/
theorem HasConstantWidth.inradius_le_circumradius {K : _root_.ConvexBody E} {w : ℝ}
    (hw : K.HasConstantWidth w) (hd : 1 ≤ Module.finrank ℝ E) :
    w - _root_.Metric.circumradius (K : Set E)
        (_root_.Metric.circumcenter K.nonempty K.isBounded) ≤
      _root_.Metric.circumradius (K : Set E)
        (_root_.Metric.circumcenter K.nonempty K.isBounded) := by
  set c := _root_.Metric.circumcenter K.nonempty K.isBounded
  set R := _root_.Metric.circumradius (K : Set E) c
  have hdiam_le : _root_.Metric.diam (K : Set E) ≤ 2 * R :=
    _root_.Metric.diam_le_of_forall_dist_le
      (mul_nonneg zero_le_two (_root_.Metric.circumradius_nonneg _ c))
      fun x hx y hy ↦ by
        calc dist x y ≤ dist x c + dist c y := dist_triangle x c y
          _ = dist c x + dist c y := by rw [dist_comm x c]
          _ ≤ R + R := add_le_add (_root_.Metric.dist_le_circumradius K.isBounded hx c)
              (_root_.Metric.dist_le_circumradius K.isBounded hy c)
          _ = 2 * R := by ring
  rw [HasConstantWidth.diam_eq hw hd] at hdiam_le
  linarith

/-- Every convex body $K$ is contained in the closed ball about its circumcenter of radius equal to
its circumradius. -/
theorem subset_closedBall_circumcenter (K : _root_.ConvexBody E) :
    (K : Set E) ⊆ _root_.Metric.closedBall (_root_.Metric.circumcenter K.nonempty K.isBounded)
      (_root_.Metric.circumradius (K : Set E)
        (_root_.Metric.circumcenter K.nonempty K.isBounded)) :=
  fun _ hx ↦ _root_.Metric.mem_closedBall'.mpr
    (_root_.Metric.dist_le_circumradius K.isBounded hx
      (_root_.Metric.circumcenter K.nonempty K.isBounded))

/-- Every convex body of positive constant width $w > 0$ in a finite-dimensional real inner product
space of dimension $d \ge 1$ has nonempty interior. -/
theorem HasConstantWidth.nonempty_interior {K : _root_.ConvexBody E} {w : ℝ}
    (hw : K.HasConstantWidth w) (hw_pos : 0 < w) (hd : 1 ≤ Module.finrank ℝ E) :
    (interior (K : Set E)).Nonempty :=
  ⟨_root_.Metric.circumcenter K.nonempty K.isBounded,
    interior_mono (HasConstantWidth.closedBall_circumcenter_sub_circumradius_subset hw)
      (mem_interior_iff_mem_nhds.mpr
        (_root_.Metric.closedBall_mem_nhds _ (HasConstantWidth.inradius_pos hw hw_pos hd)))⟩

/-- **Strict inward supporting normal**: at every boundary point $p \in \partial K$ of a convex
body $K$ of positive constant width $w > 0$ in a finite-dimensional real inner product space, there
exists a unit vector $e$ with $\langle x - p, e \rangle > 0$ for all $x \in K \setminus \{p\}$. -/
theorem HasConstantWidth.exists_strict_inward_normal {K : _root_.ConvexBody E} {w : ℝ}
    (hw : K.HasConstantWidth w) (hw_pos : 0 < w) {p : E} (hp : p ∈ frontier (K : Set E)) :
    ∃ e : E, ‖e‖ = 1 ∧ ∀ x ∈ (K : Set E), x ≠ p → 0 < inner ℝ (x - p) e := by
  have hd : 1 ≤ Module.finrank ℝ E := by
    by_contra h0
    have hfin : Module.finrank ℝ E = 0 := by omega
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hfin
    obtain ⟨x₀, hx₀⟩ := K.nonempty
    have hK_univ : (K : Set E) = Set.univ := Set.ext fun x ↦ by simp [Subsingleton.elim x x₀, hx₀]
    rw [hK_univ, frontier_univ] at hp; exact hp.elim
  obtain ⟨u, hu_out⟩ :=
    K.exists_isOuterNormal (HasConstantWidth.nonempty_interior hw hw_pos hd) hp
  have hu_norm : ‖u‖ = 1 := hu_out.norm_eq_one
  have hpu : inner ℝ p u = K.innerSupportFun u :=
    le_antisymm (K.inner_le_innerSupportFun u hu_out.mem)
      (K.innerSupportFun_le_iff.mpr fun y hy ↦ by
        simpa only [real_inner_comm] using hu_out.inner_le hy)
  obtain ⟨q, hqK, hpq⟩ := exists_antipodal_sub_eq_smul hw hu_norm hu_out.mem hpu
  refine ⟨-u, by rw [norm_neg, hu_norm], fun x hx hxp ↦ ?_⟩
  have hxq_le : ‖x - q‖ ≤ w :=
    dist_eq_norm x q ▸ HasConstantWidth.diam_eq hw hd ▸
      _root_.Metric.dist_le_diam_of_mem K.isBounded hx hqK
  have hxq_sq : ‖x - q‖ ^ 2 ≤ w ^ 2 := by nlinarith [norm_nonneg (x - q)]
  have hexp : ‖x - q‖ ^ 2 = ‖x - p‖ ^ 2 + 2 * w * inner ℝ (x - p) u + w ^ 2 := by
    rw [show x - q = (x - p) + w • u by rw [← hpq]; abel, @norm_add_sq_real E,
      inner_smul_right, norm_smul, Real.norm_of_nonneg hw_pos.le, hu_norm, mul_one]
    ring
  have hxp_pos : 0 < ‖x - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxp))
  rw [inner_neg_right]; nlinarith

/-- Every boundary point of a convex body of positive constant width $w > 0$ in a
finite-dimensional real inner product space is an extreme point of $K$. -/
theorem HasConstantWidth.frontier_subset_extremePoints {K : _root_.ConvexBody E} {w : ℝ}
    (hw : K.HasConstantWidth w) (hw_pos : 0 < w) :
    frontier (K : Set E) ⊆ (K : Set E).extremePoints ℝ := by
  intro p hp
  obtain ⟨e, _, he⟩ := HasConstantWidth.exists_strict_inward_normal hw hw_pos hp
  rw [mem_extremePoints]
  refine ⟨K.isClosed.closure_eq ▸ frontier_subset_closure hp,
    fun x hx y hy ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  by_contra hne
  have hvec : a • (x - p) + b • (y - p) = 0 := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, hcomb, ← add_smul, hab, one_smul, sub_self]
  have hx_ne : x ≠ p := fun hxp ↦ by
    rw [hxp, sub_self, smul_zero, zero_add] at hvec
    exact hne ⟨hxp, sub_eq_zero.mp ((smul_eq_zero.mp hvec).resolve_left hb.ne')⟩
  have hy_ne : y ≠ p := fun hyp ↦ by
    rw [hyp, sub_self, smul_zero, add_zero] at hvec
    exact hne ⟨sub_eq_zero.mp ((smul_eq_zero.mp hvec).resolve_left ha.ne'), hyp⟩
  have hsum0 : a * inner ℝ (x - p) e + b * inner ℝ (y - p) e = 0 := by
    simpa [inner_add_left, real_inner_smul_left] using congrArg (fun z : E ↦ inner ℝ z e) hvec
  linarith [add_pos (mul_pos ha (he x hx hx_ne)) (mul_pos hb (he y hy hy_ne))]

/-- **Maximality of the concentric inball**: for a convex body $K$ of constant width $w > 0$ in a
finite-dimensional real inner product space of dimension $d \ge 1$, the inscribed ball
$\overline{B}(c, w - R)$ centered at the circumcenter $c$ has maximal radius among all closed balls
contained in $K$. -/
theorem HasConstantWidth.maximal_closedBall_circumcenter_sub_circumradius
    {K : _root_.ConvexBody E} {w : ℝ} (hw : K.HasConstantWidth w) (hw_pos : 0 < w)
    (hd : 1 ≤ Module.finrank ℝ E) (c' : E) (r' : ℝ)
    (hsub : _root_.Metric.closedBall c' r' ⊆ (K : Set E)) :
    r' ≤ w - _root_.Metric.circumradius (K : Set E)
      (_root_.Metric.circumcenter K.nonempty K.isBounded) := by
  set c := _root_.Metric.circumcenter K.nonempty K.isBounded
  rcases le_or_gt r' 0 with hr' | hr'
  · linarith [HasConstantWidth.inradius_pos hw hw_pos hd]
  · have hK_sub : (K : Set E) ⊆ _root_.Metric.closedBall c' (w - r') := fun x hx ↦ by
      rw [_root_.Metric.mem_closedBall, dist_eq_norm]
      by_cases hxc : x = c'
      · rw [hxc, sub_self, norm_zero]
        obtain ⟨u₀, hu₀⟩ := exists_unit_vector_of_one_le_finrank hd
        have hp : c' + r' • u₀ ∈ (K : Set E) := hsub <| by
          rw [_root_.Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hr'.le, hu₀, mul_one]
        have hq : c' - r' • u₀ ∈ (K : Set E) := hsub <| by
          rw [_root_.Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg hr'.le, hu₀, mul_one]
        have hdist : dist (c' + r' • u₀) (c' - r' • u₀) = 2 * r' := by
          rw [dist_eq_norm, show c' + r' • u₀ - (c' - r' • u₀) = (2 * r') • u₀ by module,
            norm_smul, Real.norm_of_nonneg (by positivity), hu₀, mul_one]
        linarith [hdist ▸ HasConstantWidth.diam_eq hw hd ▸
          _root_.Metric.dist_le_diam_of_mem K.isBounded hp hq]
      · set u : E := ‖x - c'‖⁻¹ • (x - c')
        have hu_norm : ‖u‖ = 1 := norm_inv_smul_unit (sub_ne_zero.mpr hxc)
        have hq : c' - r' • u ∈ (K : Set E) := hsub <| by
          rw [_root_.Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg hr'.le, hu_norm, mul_one]
        have hxq : x - (c' - r' • u) = (‖x - c'‖ + r') • u := by
          have hxc_u : x - c' = ‖x - c'‖ • u := by
            simp only [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxc)),
              one_smul]
          calc x - (c' - r' • u) = (x - c') + r' • u := by abel
            _ = ‖x - c'‖ • u + r' • u := by rw [← hxc_u]
            _ = (‖x - c'‖ + r') • u := (add_smul _ _ _).symm
        have hdist_xq : dist x (c' - r' • u) = ‖x - c'‖ + r' := by
          rw [dist_eq_norm, hxq, norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
        have hle_w : dist x (c' - r' • u) ≤ w :=
          HasConstantWidth.diam_eq hw hd ▸ _root_.Metric.dist_le_diam_of_mem K.isBounded hx hq
        linarith
    have hrad_le : _root_.Metric.circumradius (K : Set E) c' ≤ w - r' :=
      _root_.Metric.circumradius_le K.nonempty fun x hx ↦
        dist_comm c' x ▸ _root_.Metric.mem_closedBall.mp (hK_sub hx)
    linarith [(_root_.Metric.isCircumcenter_iff.mp
      (_root_.Metric.isCircumcenter_circumcenter K.nonempty K.isBounded)) c']

/-- **Antipodal contact (inball to circumsphere)**: if $a \in S(c, w - R) \cap \partial K$ lies on
the boundary of the concentric inball of a constant-width body $K$, then the antipodal point
$c - \frac{R}{w - R}(a - c)$ lies in $S(c, R) \cap \partial K$. -/
theorem HasConstantWidth.antipodal_mem_circumSphere_of_mem_inSphere
    {K : _root_.ConvexBody E} {w : ℝ} (hw : K.HasConstantWidth w) (hw_pos : 0 < w)
    (hd : 1 ≤ Module.finrank ℝ E) {a : E}
    (ha : a ∈ _root_.Metric.sphere (_root_.Metric.circumcenter K.nonempty K.isBounded)
        (w - _root_.Metric.circumradius (K : Set E)
          (_root_.Metric.circumcenter K.nonempty K.isBounded)) ∩
        frontier (K : Set E)) :
    let c := _root_.Metric.circumcenter K.nonempty K.isBounded
    let R := _root_.Metric.circumradius (K : Set E) c
    let r := w - R
    c - (R / r) • (a - c) ∈ _root_.Metric.sphere c R ∩ frontier (K : Set E) := by
  intro c R r
  have hr_pos : 0 < r := HasConstantWidth.inradius_pos hw hw_pos hd
  have hR_pos : 0 < R := hr_pos.trans_le (HasConstantWidth.inradius_le_circumradius hw hd)
  have ha_dist : ‖a - c‖ = r := by simpa [_root_.Metric.mem_sphere, dist_eq_norm] using ha.1
  have haK : a ∈ (K : Set E) := K.isClosed.closure_eq ▸ frontier_subset_closure ha.2
  set u : E := r⁻¹ • (a - c)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), ha_dist,
      inv_mul_cancel₀ hr_pos.ne']
  have hac_eq : a - c = r • u := by simp [u, smul_smul, mul_inv_cancel₀ hr_pos.ne']
  obtain ⟨u₀, hu₀_out⟩ :=
    K.exists_isOuterNormal (HasConstantWidth.nonempty_interior hw hw_pos hd) ha.2
  have hu₀_eq : u₀ = u := by
    have hy_mem : c + r • u₀ ∈ (K : Set E) :=
      HasConstantWidth.closedBall_circumcenter_sub_circumradius_subset hw <| by
        rw [_root_.Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr_pos.le, hu₀_out.norm_eq_one, mul_one]
    have hle := hu₀_out.inner_le hy_mem
    rw [inner_add_right] at hle
    have hr_le : r ≤ inner ℝ u₀ (a - c) := by
      have hdiff : inner ℝ u₀ (r • u₀) ≤ inner ℝ u₀ (a - c) := by rw [inner_sub_right]; linarith
      rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, hu₀_out.norm_eq_one, one_pow,
        mul_one] at hdiff
    have hcs : inner ℝ u₀ (a - c) ≤ r := by
      calc inner ℝ u₀ (a - c) ≤ ‖u₀‖ * ‖a - c‖ := real_inner_le_norm u₀ (a - c)
        _ = r := by rw [hu₀_out.norm_eq_one, ha_dist, one_mul]
    have hinner_eq : inner ℝ (a - c) u₀ = r := by rw [real_inner_comm]; exact le_antisymm hcs hr_le
    have h1 := eq_smul_of_norm_eq_inner hu₀_out.norm_eq_one (ha_dist.trans hinner_eq.symm)
    rw [ha_dist, hac_eq] at h1
    exact (smul_right_injective E hr_pos.ne' h1).symm
  have hau : inner ℝ a u = K.innerSupportFun u := by
    rw [← hu₀_eq]
    exact le_antisymm (K.inner_le_innerSupportFun u₀ haK)
      (K.innerSupportFun_le_iff.mpr fun y hy ↦ by
        simpa only [real_inner_comm] using hu₀_out.inner_le hy)
  obtain ⟨q, hqK, haq⟩ := exists_antipodal_sub_eq_smul hw hu_norm haK hau
  have hq_eq : q = c - (R / r) • (a - c) := by
    have hq_u : q = c - R • u := sub_right_injective <| haq.trans <| by
      calc w • u = (r + R) • u := by congr 1; dsimp only [r]; ring
        _ = (a - c) + R • u := by rw [add_smul, hac_eq]
        _ = a - (c - R • u) := by abel
    rw [hq_u]; congr 1; simp only [u, smul_smul, div_eq_mul_inv]
  rw [← hq_eq]
  refine ⟨?_,
    antipodal_mem_frontier_of_sub_eq_smul hw_pos.le (HasConstantWidth.diam_eq hw hd)
      hu_norm haK hqK haq⟩
  rw [_root_.Metric.mem_sphere, dist_eq_norm, hq_eq, show c - (R / r) • (a - c) - c =
    -((R / r) • (a - c)) by abel, norm_neg, norm_smul,
    Real.norm_of_nonneg (div_nonneg hR_pos.le hr_pos.le), ha_dist, div_mul_cancel₀ R hr_pos.ne']

/-- **Antipodal contact (circumsphere to inball)**: if $b \in S(c, R) \cap \partial K$ lies on the
circumsphere of a constant-width body $K$, then the antipodal point
$c - \frac{w - R}{R}(b - c)$ lies in $S(c, w - R) \cap \partial K$. -/
theorem HasConstantWidth.antipodal_mem_inSphere_of_mem_circumSphere
    {K : _root_.ConvexBody E} {w : ℝ} (hw : K.HasConstantWidth w) (hw_pos : 0 < w)
    (hd : 1 ≤ Module.finrank ℝ E) {b : E}
    (hb : b ∈ _root_.Metric.sphere (_root_.Metric.circumcenter K.nonempty K.isBounded)
        (_root_.Metric.circumradius (K : Set E)
          (_root_.Metric.circumcenter K.nonempty K.isBounded)) ∩
        frontier (K : Set E)) :
    let c := _root_.Metric.circumcenter K.nonempty K.isBounded
    let R := _root_.Metric.circumradius (K : Set E) c
    let r := w - R
    c - (r / R) • (b - c) ∈ _root_.Metric.sphere c r ∩ frontier (K : Set E) := by
  intro c R r
  have hr_pos : 0 < r := HasConstantWidth.inradius_pos hw hw_pos hd
  have hR_pos : 0 < R := hr_pos.trans_le (HasConstantWidth.inradius_le_circumradius hw hd)
  have hb_dist : ‖b - c‖ = R := by simpa [_root_.Metric.mem_sphere, dist_eq_norm] using hb.1
  have hbK : b ∈ (K : Set E) := K.isClosed.closure_eq ▸ frontier_subset_closure hb.2
  set u : E := R⁻¹ • (b - c)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), hb_dist,
      inv_mul_cancel₀ hR_pos.ne']
  have hbc_eq : b - c = R • u := by simp [u, smul_smul, mul_inv_cancel₀ hR_pos.ne']
  have hbu : inner ℝ b u = K.innerSupportFun u := by
    refine le_antisymm (K.inner_le_innerSupportFun u hbK)
      (K.innerSupportFun_le_iff.mpr fun x hx ↦ ?_)
    have h1 : inner ℝ (x - c) u ≤ R := by
      calc inner ℝ (x - c) u ≤ ‖x - c‖ * ‖u‖ := real_inner_le_norm (x - c) u
        _ = dist c x := by rw [hu_norm, mul_one, dist_comm, dist_eq_norm]
        _ ≤ R := _root_.Metric.dist_le_circumradius K.isBounded hx c
    have h2 : inner ℝ (b - c) u = R := by
      rw [hbc_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    rw [inner_sub_left] at h1 h2; linarith
  obtain ⟨q, hqK, hbq⟩ := exists_antipodal_sub_eq_smul hw hu_norm hbK hbu
  have hq_eq : q = c - (r / R) • (b - c) := by
    have hq_u : q = c - r • u := sub_right_injective <| hbq.trans <| by
      calc w • u = (R + r) • u := by congr 1; dsimp only [r]; ring
        _ = (b - c) + r • u := by rw [add_smul, hbc_eq]
        _ = b - (c - r • u) := by abel
    rw [hq_u]; congr 1; simp only [u, smul_smul, div_eq_mul_inv]
  rw [← hq_eq]
  refine ⟨?_,
    antipodal_mem_frontier_of_sub_eq_smul hw_pos.le (HasConstantWidth.diam_eq hw hd)
      hu_norm hbK hqK hbq⟩
  rw [_root_.Metric.mem_sphere, dist_eq_norm, hq_eq, show c - (r / R) • (b - c) - c =
    -((r / R) • (b - c)) by abel, norm_neg, norm_smul,
    Real.norm_of_nonneg (div_nonneg hr_pos.le hR_pos.le), hb_dist, div_mul_cancel₀ r hR_pos.ne']

end ConstantWidthStructure

/-! ### 4. Continuous radial boundary parametrization -/

section RadialBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a convex body $K$ containing a positive-radius closed ball $\overline{B}(0, r)$ ($r > 0$),
the radial function `Convex.radialFun (K : Set E)` is continuous on the unit sphere $S(0, 1)$. -/
theorem continuousOn_radialFun {K : _root_.ConvexBody E} {r : ℝ} (hr : 0 < r)
    (hball : _root_.Metric.closedBall (0 : E) r ⊆ (K : Set E)) :
    ContinuousOn (Convex.radialFun (K : Set E)) (_root_.Metric.sphere (0 : E) 1) := by
  have h0_int : (0 : E) ∈ interior (K : Set E) :=
    interior_mono hball (mem_interior_iff_mem_nhds.mpr (_root_.Metric.closedBall_mem_nhds 0 hr))
  have hne : ∀ u ∈ _root_.Metric.sphere (0 : E) 1, u ≠ 0 := fun u hu h0 ↦ by
    simpa [h0] using mem_sphere_zero_iff_norm.mp hu
  refine ((continuous_gauge K.convex (mem_interior_iff_mem_nhds.mp h0_int)).continuousOn.inv₀
    fun u hu ↦ ((K.gauge_pos_iff h0_int).mpr (hne u hu)).ne').congr fun u hu ↦
    radialFun_eq_inv_gauge_aux h0_int (hne u hu)

/-- If $\overline{B}(0, r) \subseteq K$ with $0 \le r$, then $r \le \rho_K(u)$ for every unit
vector $u$. -/
theorem le_radialFun_of_closedBall_subset {K : _root_.ConvexBody E} {r : ℝ} (hr : 0 ≤ r)
    (hball : _root_.Metric.closedBall (0 : E) r ⊆ (K : Set E)) {u : E} (hu : ‖u‖ = 1) :
    r ≤ Convex.radialFun (K : Set E) u :=
  le_csSup (Convex.bddAbove_radialSet K.isCompact (norm_ne_zero_iff.mp (by rw [hu]; norm_num)))
    ⟨hr, hball (by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr, hu, mul_one])⟩

/-- If $0 \in K \subseteq \overline{B}(0, R)$, then $\rho_K(u) \le R$ for every unit vector $u$. -/
theorem radialFun_le_of_subset_closedBall {K : _root_.ConvexBody E} (h0 : (0 : E) ∈ (K : Set E))
    {R : ℝ} (hKR : (K : Set E) ⊆ _root_.Metric.closedBall (0 : E) R) {u : E} (hu : ‖u‖ = 1) :
    Convex.radialFun (K : Set E) u ≤ R := by
  have hmem := hKR (Convex.radialFun_smul_mem K.isCompact h0
    (norm_ne_zero_iff.mp (by rw [hu]; norm_num)))
  rwa [mem_closedBall_zero_iff, norm_smul,
    Real.norm_of_nonneg (Convex.radialFun_nonneg (K : Set E) u), hu, mul_one] at hmem

/-- For a convex body $K$ with $\overline{B}(0, r) \subseteq K$ ($r > 0$) and any unit vector $u$,
the radial boundary point $\rho_K(u) u$ lies in $\partial K$. -/
theorem radialFun_smul_mem_frontier_of_closedBall_subset {K : _root_.ConvexBody E} {r : ℝ}
    (hr : 0 < r) (hball : _root_.Metric.closedBall (0 : E) r ⊆ (K : Set E)) {u : E}
    (hu : ‖u‖ = 1) :
    Convex.radialFun (K : Set E) u • u ∈ frontier (K : Set E) := by
  have h0_int : (0 : E) ∈ interior (K : Set E) :=
    interior_mono hball (mem_interior_iff_mem_nhds.mpr (_root_.Metric.closedBall_mem_nhds 0 hr))
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hg_pos : 0 < gauge (K : Set E) u := (K.gauge_pos_iff h0_int).mpr hu_ne
  rw [← gauge_eq_one_iff_mem_frontier K.convex (mem_interior_iff_mem_nhds.mp h0_int),
    radialFun_eq_inv_gauge_aux h0_int hu_ne, gauge_smul_of_nonneg (inv_nonneg.mpr hg_pos.le),
    smul_eq_mul, inv_mul_cancel₀ hg_pos.ne']

/-- For a convex body $K$ with $\overline{B}(0, r) \subseteq K$ ($r > 0$), a point $x \in E$ lies
on $\partial K$ if and only if $x \ne 0$ and $\|x\| = \rho_K(\|x\|^{-1} x)$. -/
theorem mem_frontier_iff_radialFun {K : _root_.ConvexBody E} {r : ℝ} (hr : 0 < r)
    (hball : _root_.Metric.closedBall (0 : E) r ⊆ (K : Set E)) {x : E} :
    x ∈ frontier (K : Set E) ↔ x ≠ 0 ∧ ‖x‖ = Convex.radialFun (K : Set E) (‖x‖⁻¹ • x) := by
  have h0_int : (0 : E) ∈ interior (K : Set E) :=
    interior_mono hball (mem_interior_iff_mem_nhds.mpr (_root_.Metric.closedBall_mem_nhds 0 hr))
  rw [← gauge_eq_one_iff_mem_frontier K.convex (mem_interior_iff_mem_nhds.mp h0_int)]
  refine ⟨fun hg1 ↦ ?_, fun ⟨hx0, hnorm⟩ ↦ ?_⟩
  · have hx0 : x ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, gauge_zero] at hg1)
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    exact ⟨hx0, by
      rw [radialFun_eq_inv_gauge_aux h0_int (smul_ne_zero (inv_ne_zero hnorm_pos.ne') hx0),
        gauge_smul_of_nonneg (inv_nonneg.mpr hnorm_pos.le), smul_eq_mul, hg1, mul_one, inv_inv]⟩
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [radialFun_eq_inv_gauge_aux h0_int (smul_ne_zero (inv_ne_zero hnorm_pos.ne') hx0),
      gauge_smul_of_nonneg (inv_nonneg.mpr hnorm_pos.le), smul_eq_mul, mul_inv, inv_inv] at hnorm
    have hinv1 : (gauge (K : Set E) x)⁻¹ = 1 :=
      (mul_left_cancel₀ hnorm_pos.ne' (by simpa only [mul_one] using hnorm)).symm
    simpa only [inv_inv, inv_one] using congrArg Inv.inv hinv1

end RadialBoundary

/-! ### 5. Concrete positive and negative witnesses -/

section Witnesses

/-- For a closed ball $\overline{B}(x_0, r)$ ($r \ge 0$) in a finite-dimensional real inner product
space of dimension $d \ge 1$, the circumcenter is $x_0$ and the circumradius is $r$. -/
theorem hasConstantWidth_closedBall_circumcenter_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hd : 1 ≤ Module.finrank ℝ E)
    (x₀ : E) {r : ℝ} (hr : 0 ≤ r) :
    _root_.Metric.circumcenter (closedBall x₀ _ hr).nonempty (closedBall x₀ _ hr).isBounded =
        x₀ ∧
      _root_.Metric.circumradius (closedBall x₀ _ hr : Set E) x₀ = r := by
  obtain ⟨u, hu⟩ := exists_unit_vector_of_one_le_finrank hd
  have hp : x₀ + r • u ∈ (closedBall x₀ _ hr : Set E) := by
    rw [coe_closedBall, _root_.Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr, hu, mul_one]
  have hq : x₀ - r • u ∈ (closedBall x₀ _ hr : Set E) := by
    rw [coe_closedBall, _root_.Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg,
      norm_smul, Real.norm_of_nonneg hr, hu, mul_one]
  have hrad_x₀ : _root_.Metric.circumradius (closedBall x₀ _ hr : Set E) x₀ = r := by
    refine le_antisymm (_root_.Metric.circumradius_le (closedBall x₀ _ hr).nonempty fun a ha ↦ ?_)
      ?_
    · rw [coe_closedBall] at ha; rw [dist_comm]; exact _root_.Metric.mem_closedBall.mp ha
    · have hdist : dist x₀ (x₀ + r • u) = r := by
        rw [dist_eq_norm, show x₀ - (x₀ + r • u) = -(r • u) by abel, norm_neg, norm_smul,
          Real.norm_of_nonneg hr, hu, mul_one]
      linarith [_root_.Metric.dist_le_circumradius (closedBall x₀ _ hr).isBounded hp x₀]
  have hic : _root_.Metric.IsCircumcenter (closedBall x₀ _ hr : Set E) x₀ := by
    rw [_root_.Metric.isCircumcenter_iff]; intro y; rw [hrad_x₀]
    have h2r : 2 * r = dist (x₀ + r • u) (x₀ - r • u) := by
      rw [dist_eq_norm, show x₀ + r • u - (x₀ - r • u) = (2 * r) • u by module, norm_smul,
        Real.norm_of_nonneg (by positivity), hu, mul_one]
    have htri : dist (x₀ + r • u) (x₀ - r • u) ≤ dist y (x₀ + r • u) + dist y (x₀ - r • u) := by
      simpa only [dist_comm y (x₀ + r • u)] using dist_triangle (x₀ + r • u) y (x₀ - r • u)
    linarith [_root_.Metric.dist_le_circumradius (closedBall x₀ _ hr).isBounded hp y,
      _root_.Metric.dist_le_circumradius (closedBall x₀ _ hr).isBounded hq y]
  exact ⟨(_root_.Metric.eq_circumcenter_of_isCircumcenter (closedBall x₀ _ hr).nonempty
    (closedBall x₀ _ hr).isBounded hic).symm, hrad_x₀⟩

/-- Positive sharpness witness on the closed unit disk $\overline{B}(0, 1) \subseteq \mathbb{R}^2$:
it has constant width $w = 2$, circumcenter $0$, circumradius $R = 1$, and inradius $w - R = 1$. -/
theorem unitBall_euclideanFinTwo_inradius_circumradius :
    let B := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one
    B.HasConstantWidth 2 ∧
      _root_.Metric.circumcenter B.nonempty B.isBounded = 0 ∧
      _root_.Metric.circumradius (B : Set (EuclideanSpace ℝ (Fin 2)))
        (_root_.Metric.circumcenter B.nonempty B.isBounded) = 1 ∧
      (2 : ℝ) - _root_.Metric.circumradius (B : Set (EuclideanSpace ℝ (Fin 2)))
        (_root_.Metric.circumcenter B.nonempty B.isBounded) = 1 := by
  intro B
  have hd : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨hc, hR⟩ := hasConstantWidth_closedBall_circumcenter_eq hd
    (0 : EuclideanSpace ℝ (Fin 2)) zero_le_one
  refine ⟨hasConstantWidth_unitBall_euclideanFinTwo, hc, ?_, ?_⟩
  · rw [hc, hR]
  · rw [hc, hR]; norm_num

/-- Negative witness: the axis-aligned rectangle $[0, 1] \times [0, 2]$ in
`EuclideanSpace ℝ (Fin 2)` fails the parallel-support normal-chord condition of
`PaperLib.ConvexBody.hasConstantWidth_of_parallel_support_chord_normal`. -/
theorem not_parallel_support_chord_normal_rectOneTwo :
    ¬ (∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
      ∀ p ∈ (rectOneTwoEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ q ∈ (rectOneTwoEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))),
        inner ℝ p u = rectOneTwoEuclideanFinTwo.innerSupportFun u →
        inner ℝ q (-u) = rectOneTwoEuclideanFinTwo.innerSupportFun (-u) →
        ‖p - q‖ = inner ℝ (p - q) u) := by
  intro hchord
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]
  exact not_hasConstantWidth_rectOneTwoEuclideanFinTwo _
    (hasConstantWidth_of_parallel_support_chord_normal hd rectOneTwoEuclideanFinTwo hchord)

end Witnesses

end ConvexBody

end PaperLib
