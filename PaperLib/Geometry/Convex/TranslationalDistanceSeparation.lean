module

public import PaperLib.Geometry.Convex.TranslationalSignedDistance
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Translational Signed-Distance Separation, Attainment, and Ball Inflation

This module establishes the fundamental geometric separation, attainment, and Minkowski
ball-inflation theorems for the translational signed distance
$\mathrm{sd}(C, D) = \mathrm{dist}(C, D) - \mathrm{pd}(C, D)$ in finite-dimensional real inner
product spaces:

- **Distance and penetration attainment (`Convex.exists_mem_norm_sub_eq_setDist`,
  `Convex.exists_mem_norm_eq_penetrationDepth`)**: in proper metric/inner product spaces,
  Euclidean separation distance between closed sets (one bounded) is attained by a closest pair
  $(x, y) \in C \times D$, and translational penetration depth is attained at a boundary point
  $v \notin \mathrm{int}(D - C)$.
- **Dual unit-normal separation & attainment
  (`Convex.exists_unit_costFun_sub_supportFun_eq_signedDist`)**: for proper closed convex sets
  $C, D \subsetneq E$ with at least one bounded and $\mathrm{int}(D) \neq \emptyset$ or
  $C \cap D = \emptyset$, there exists a unit direction $\|c\| = 1$ attaining equality
  $g_D(c) - h_C(c) = \mathrm{sd}(C, D)$.
- **Minkowski ball inflation (`Convex.signedDist_add_closedBall`)**: inflating $C$ by a closed
  Euclidean ball of radius $r \ge 0$ shifts the signed distance by $-r$:
  $\mathrm{sd}(C + \overline{B}(0, r), D) = \mathrm{sd}(C, D) - r$.
- **Boundary sharpness witnesses (`Convex.counterexample_sd_c_exists_euclideanFinOne`,
  `Convex.counterexample_sd_ball_euclideanFinOne`)**: explicit one-dimensional witnesses showing
  that properness ($D \neq E$) cannot be omitted in either theorem.

## Main declarations

- `Convex.ne_univ_of_isBounded`, `Convex.exists_mem_norm_sub_eq_setDist`,
  `Convex.setDist_pos_of_disjoint`, `Convex.exists_disjoint_add_interior`,
  `Convex.penetrationDepth_pos_of_inter_interior`, `Convex.exists_mem_norm_eq_penetrationDepth`
- `Convex.exists_unit_costFun_sub_supportFun_eq_signedDist`,
  `Convex.exists_unit_costFun_sub_supportFun_eq_signedDist_of_isCompact`
- `Convex.costFun_closedBall`, `Convex.signedDist_add_closedBall`,
  `Convex.signedDist_add_closedBall_of_isCompact`
- `Convex.counterexample_sd_c_exists_euclideanFinOne`,
  `Convex.counterexample_sd_ball_euclideanFinOne`
-/

public section

open Bornology Filter Set
open scoped Pointwise RealInnerProductSpace Topology

namespace Convex

/-! ### Private geometric and variational helpers -/

private lemma line_mem_interior_of_mem_of_mem_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS : Convex ℝ S) {x y : E} (hx : x ∈ S)
    (hy : y ∈ interior S) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • y ∈ interior S := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  refine mem_interior.mpr ⟨Metric.ball ((1 - t) • x + t • y) (t * ε), fun z hz ↦ ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (mul_pos ht0 hε)⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  set p : E := (1 - t) • x + t • y
  let w : E := y + t⁻¹ • (z - p)
  have hw_ball : w ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
    calc t⁻¹ * ‖z - p‖ < t⁻¹ * (t * ε) := mul_lt_mul_of_pos_left hz (inv_pos.mpr ht0)
      _ = ε := inv_mul_cancel_left₀ ht0.ne' ε
  have hz_eq : z = (1 - t) • x + t • w := by
    dsimp [w, p]; rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]; abel
  rw [hz_eq]
  exact hS hx (interior_subset (hball hw_ball)) (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)

private lemma closure_interior_eq_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hSconv : Convex ℝ S) (hScl : IsClosed S)
    (hint : (interior S).Nonempty) :
    closure (interior S) = S := by
  refine subset_antisymm (hScl.closure_subset_iff.mpr interior_subset) fun x hx ↦ ?_
  obtain ⟨y₀, hy₀⟩ := hint
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (‖y₀ - x‖ / ε)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let t : ℝ := ((n : ℝ) + 1)⁻¹
  have ht0 : 0 < t := inv_pos.mpr hn1
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine ⟨(1 - t) • x + t • y₀,
    line_mem_interior_of_mem_of_mem_interior hSconv hx hy₀ ht0 ht1, ?_⟩
  rw [dist_eq_norm]
  have hsub : x - ((1 - t) • x + t • y₀) = t • (x - y₀) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [hsub, norm_smul, Real.norm_of_nonneg ht0.le, norm_sub_rev]
  calc t * ‖y₀ - x‖ = ‖y₀ - x‖ / ((n : ℝ) + 1) := by rw [div_eq_inv_mul]
    _ < ε := by
      rw [div_lt_iff₀ hn1]; have hlt : ‖y₀ - x‖ < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn; linarith

private lemma isClosed_add_of_isClosed_isCompact {E : Type*} [NormedAddCommGroup E]
    {A B : Set E} (hA : IsClosed A) (hB : IsCompact B) :
    IsClosed (A + B) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u z hu hz
  choose a ha b hb hab using hu
  obtain ⟨b₀, hb₀, φ, hφ_mono, hbφ⟩ := hB.tendsto_subseq hb
  have haφ : Tendsto (a ∘ φ) atTop (𝓝 (z - b₀)) := by
    have hdiff : (a ∘ φ) = fun k ↦ u (φ k) - b (φ k) := by ext k; simp [← hab (φ k)]
    rw [hdiff]; exact (hz.comp hφ_mono.tendsto_atTop).sub hbφ
  exact ⟨z - b₀, hA.isSeqClosed (fun k ↦ ha (φ k)) haφ, b₀, hb₀, sub_add_cancel z b₀⟩

private lemma exists_mem_norm_sub_eq_setDist_of_left {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {C D : Set E} (hCcl : IsClosed C) (hCbdd : IsBounded C) (hCne : C.Nonempty)
    (hDcl : IsClosed D) (hDne : D.Nonempty) :
    ∃ x ∈ C, ∃ y ∈ D, ‖x - y‖ = setDist C D := by
  obtain ⟨x₀, hx₀⟩ := hCne
  obtain ⟨y₀, hy₀⟩ := hDne
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hCbdd
  let M : ℝ := ‖x₀ - y₀‖ + max B 0 + ‖y₀‖
  have hM : 0 ≤ M := by positivity
  let D' : Set E := D ∩ Metric.closedBall y₀ M
  have hD'ne : D'.Nonempty := ⟨y₀, hy₀, Metric.mem_closedBall_self hM⟩
  have hCcpt : IsCompact C := Metric.isCompact_of_isClosed_isBounded hCcl hCbdd
  have hD'cpt : IsCompact D' :=
    Metric.isCompact_of_isClosed_isBounded (hDcl.inter Metric.isClosed_closedBall)
      ((Metric.isBounded_closedBall (x := y₀) (r := M)).subset inter_subset_right)
  have hcont : ContinuousOn (fun p : E × E ↦ ‖p.1 - p.2‖) (C ×ˢ D') :=
    (continuous_fst.sub continuous_snd).norm.continuousOn
  obtain ⟨⟨x, y⟩, ⟨hxC, hyD'⟩, hmin⟩ :=
    (hCcpt.prod hD'cpt).exists_isMinOn ⟨(x₀, y₀), hx₀, hy₀, Metric.mem_closedBall_self hM⟩ hcont
  have hbdd_set : BddBelow ((fun p : E × E ↦ ‖p.1 - p.2‖) '' (C ×ˢ D)) :=
    ⟨0, fun _ ⟨_, _, hp⟩ ↦ hp ▸ norm_nonneg _⟩
  refine ⟨x, hxC, y, hyD'.1, le_antisymm ?_ ?_⟩
  · rw [setDist_def]
    have hne_set : ((fun p : E × E ↦ ‖p.1 - p.2‖) '' (C ×ˢ D)).Nonempty :=
      ⟨‖x₀ - y₀‖, ⟨(x₀, y₀), ⟨hx₀, hy₀⟩, rfl⟩⟩
    refine le_csInf hne_set ?_
    rintro _ ⟨⟨x', y'⟩, ⟨hx', hy'⟩, rfl⟩
    by_cases hle : ‖x' - y'‖ ≤ ‖x₀ - y₀‖
    · have hy'_ball : y' ∈ Metric.closedBall y₀ M := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hdecomp : y' - y₀ = (y' - x') + x' - y₀ := by abel
        calc ‖y' - y₀‖ = ‖(y' - x') + x' - y₀‖ := by rw [hdecomp]
          _ ≤ ‖(y' - x') + x'‖ + ‖y₀‖ := norm_sub_le _ _
          _ ≤ ‖y' - x'‖ + ‖x'‖ + ‖y₀‖ := by linarith [norm_add_le (y' - x') x']
          _ ≤ ‖x₀ - y₀‖ + max B 0 + ‖y₀‖ := by
            rw [norm_sub_rev]
            linarith [hB x' hx', le_max_left B 0]
      exact hmin ⟨hx', hy', hy'_ball⟩
    · push Not at hle
      exact (hmin (a := (x₀, y₀)) ⟨hx₀, hy₀, Metric.mem_closedBall_self hM⟩).trans hle.le
  · rw [setDist_def]
    exact csInf_le hbdd_set ⟨(x, y), ⟨hxC, hyD'.1⟩, rfl⟩

private lemma inner_le_of_min_norm_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hSconv : Convex ℝ S) {x₀ y₀ : E} (hx₀ : x₀ ∈ S)
    (hmin : ∀ x ∈ S, ‖y₀ - x₀‖ ≤ ‖y₀ - x‖) {x : E} (hx : x ∈ S) :
    ⟪y₀ - x₀, x - x₀⟫ ≤ 0 := by
  by_contra hgt; push Not at hgt
  have hne : x ≠ x₀ := by rintro rfl; simp at hgt
  have hsq_pos : 0 < ‖x - x₀‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  let t : ℝ := min 1 (⟪y₀ - x₀, x - x₀⟫ / ‖x - x₀‖ ^ 2)
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos hgt hsq_pos)
  have ht1 : t ≤ 1 := min_le_left 1 _
  have ht_mul : t * ‖x - x₀‖ ^ 2 ≤ ⟪y₀ - x₀, x - x₀⟫ := (le_div_iff₀ hsq_pos).mp (min_le_right 1 _)
  let xt : E := (1 - t) • x₀ + t • x
  have hxt : xt ∈ S := hSconv hx₀ hx (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
  have hsub : y₀ - xt = (y₀ - x₀) - t • (x - x₀) := by
    dsimp [xt]; rw [sub_smul, one_smul, smul_sub]; abel
  have hnorm_sq : ‖y₀ - xt‖ ^ 2 =
      ‖y₀ - x₀‖ ^ 2 - 2 * t * ⟪y₀ - x₀, x - x₀⟫ + t ^ 2 * ‖x - x₀‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht0.le, real_inner_smul_right]; ring
  have ht_sq : t ^ 2 * ‖x - x₀‖ ^ 2 ≤ t * ⟪y₀ - x₀, x - x₀⟫ :=
    calc t ^ 2 * ‖x - x₀‖ ^ 2 = t * (t * ‖x - x₀‖ ^ 2) := by ring
      _ ≤ t * ⟪y₀ - x₀, x - x₀⟫ := mul_le_mul_of_nonneg_left ht_mul ht0.le
  have hlt_sq : ‖y₀ - xt‖ ^ 2 < ‖y₀ - x₀‖ ^ 2 := by
    have hprod : 0 < t * ⟪y₀ - x₀, x - x₀⟫ := mul_pos ht0 hgt; linarith
  have hle_sq : ‖y₀ - x₀‖ ^ 2 ≤ ‖y₀ - xt‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hmin xt hxt) 2
  linarith

private lemma inner_le_of_setDist_attained {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C D : Set E} (hCconv : Convex ℝ C) (hDconv : Convex ℝ D)
    {x₀ y₀ : E} (hx₀ : x₀ ∈ C) (hy₀ : y₀ ∈ D) (hxy₀ : ‖x₀ - y₀‖ = setDist C D)
    (hsd_pos : 0 < setDist C D) :
    let c : E := (‖y₀ - x₀‖)⁻¹ • (y₀ - x₀)
    ‖c‖ = 1 ∧ (∀ x ∈ C, ⟪x, c⟫ ≤ ⟪x₀, c⟫) ∧ (∀ y ∈ D, ⟪c, y₀⟫ ≤ ⟪c, y⟫) := by
  let d : ℝ := ‖y₀ - x₀‖
  have hd_eq : d = setDist C D := by dsimp [d]; rw [norm_sub_rev, hxy₀]
  have hd_pos : 0 < d := hd_eq ▸ hsd_pos
  let c : E := d⁻¹ • (y₀ - x₀)
  have hbdd_set : BddBelow ((fun p : E × E ↦ ‖p.1 - p.2‖) '' (C ×ˢ D)) :=
    ⟨0, fun _ ⟨_, _, hp⟩ ↦ hp ▸ norm_nonneg _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
  · intro x hx
    have hmin_x : ∀ z ∈ C, ‖y₀ - x₀‖ ≤ ‖y₀ - z‖ := fun z hz ↦ by
      rw [norm_sub_rev, hxy₀, setDist_def]
      exact csInf_le hbdd_set ⟨(z, y₀), ⟨hz, hy₀⟩, norm_sub_rev z y₀⟩
    have hinner := inner_le_of_min_norm_sub hCconv hx₀ hmin_x hx
    have hsc : ⟪c, x - x₀⟫ ≤ 0 := by
      dsimp [c]; rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hd_pos.le) hinner
    rw [inner_sub_right, real_inner_comm x c, real_inner_comm x₀ c] at hsc; linarith
  · intro y hy
    have hmin_y : ∀ z ∈ -D, ‖(-x₀) - (-y₀)‖ ≤ ‖(-x₀) - z‖ := by
      intro z hz; rw [Set.mem_neg] at hz
      have h1 : (-x₀) - (-y₀) = y₀ - x₀ := by abel
      have h2 : (-x₀) - z = (-z) - x₀ := by abel
      rw [h1, h2, norm_sub_rev, hxy₀, setDist_def]
      exact csInf_le hbdd_set ⟨(x₀, -z), ⟨hx₀, hz⟩, norm_sub_rev x₀ (-z)⟩
    have hinner := inner_le_of_min_norm_sub hDconv.neg (neg_mem_neg.mpr hy₀) hmin_y
      (neg_mem_neg.mpr hy)
    have h1 : (-x₀) - (-y₀) = y₀ - x₀ := by abel
    have h2 : (-y) - (-y₀) = -(y - y₀) := by abel
    rw [h1, h2, inner_neg_right] at hinner
    have hsc : 0 ≤ ⟪c, y - y₀⟫ := by
      dsimp [c]; rw [real_inner_smul_left]
      exact mul_nonneg (inv_nonneg.mpr hd_pos.le) (by linarith)
    rw [inner_sub_right] at hsc; linarith

private lemma sub_ne_univ_of_proper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C D : Set E} (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    (hCne : C.Nonempty) (hCuniv : C ≠ univ) (hDcl : IsClosed D) (hDconv : Convex ℝ D)
    (hDne : D.Nonempty) (hDuniv : D ≠ univ) (hbdd : IsBounded C ∨ IsBounded D) :
    D - C ≠ univ := by
  rcases hbdd with hCbdd | hDbdd
  · obtain ⟨y₀, hy₀⟩ := ne_univ_iff_exists_notMem D |>.mp hDuniv
    obtain ⟨f, u, hfy₀, hfy⟩ := geometric_hahn_banach_point_closed hDconv hDcl hy₀
    obtain ⟨y₁, hy₁⟩ := hDne
    have hdiff_pos : 0 < f (y₁ - y₀) := by rw [map_sub]; linarith [hfy y₁ hy₁]
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hCbdd
    let M : ℝ := ‖f‖ * max B 0
    obtain ⟨t, ht⟩ := exists_lt ((u - M) / f (y₁ - y₀))
    intro huniv
    obtain ⟨y, hy, x, hx, hsub⟩ := (huniv ▸ mem_univ (t • (y₁ - y₀)) : t • (y₁ - y₀) ∈ D - C)
    have hfx : f x ≤ M := (Real.le_norm_self (f x)).trans ((f.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left ((hB x hx).trans (le_max_left B 0)) (norm_nonneg f)))
    have hval : f (t • (y₁ - y₀)) = t * f (y₁ - y₀) := f.map_smul t (y₁ - y₀)
    rw [← hsub, map_sub] at hval
    have hlt : t * f (y₁ - y₀) < u - M := (lt_div_iff₀ hdiff_pos).mp ht
    linarith [hfy y hy]
  · obtain ⟨x₀, hx₀⟩ := ne_univ_iff_exists_notMem C |>.mp hCuniv
    obtain ⟨f, u, hfx₀, hfx⟩ := geometric_hahn_banach_point_closed hCconv hCcl hx₀
    obtain ⟨x₁, hx₁⟩ := hCne
    have hdiff_pos : 0 < f (x₁ - x₀) := by rw [map_sub]; linarith [hfx x₁ hx₁]
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hDbdd
    let M : ℝ := ‖f‖ * max B 0
    obtain ⟨t, ht⟩ := exists_gt ((M - u) / f (x₁ - x₀))
    intro huniv
    obtain ⟨y, hy, x, hx, hsub⟩ := (huniv ▸ mem_univ (t • (x₁ - x₀)) : t • (x₁ - x₀) ∈ D - C)
    have hfy : f y ≤ M := (Real.le_norm_self (f y)).trans ((f.le_opNorm y).trans
      (mul_le_mul_of_nonneg_left ((hB y hy).trans (le_max_left B 0)) (norm_nonneg f)))
    have hval : f (t • (x₁ - x₀)) = t * f (x₁ - x₀) := f.map_smul t (x₁ - x₀)
    rw [← hsub, map_sub] at hval
    have hgt : M - u < t * f (x₁ - x₀) := (div_lt_iff₀ hdiff_pos).mp ht
    linarith [hfx x hx]

private lemma separation_data_of_pair_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C D : Set E} (hCne : C.Nonempty) (hDne : D.Nonempty)
    {p c : E} (hpC : p ∈ C) (hpD : p ∈ D) {a : ℝ}
    (hge : ∀ y ∈ D, ∀ x ∈ C, a ≤ ⟪c, y⟫ - ⟪x, c⟫) :
    BddAbove ((fun x : E ↦ ⟪x, c⟫) '' C) ∧ BddBelow ((fun y : E ↦ ⟪c, y⟫) '' D) ∧
      a ≤ costFun D c - supportFun C c := by
  have hCbdd : BddAbove ((fun x : E ↦ ⟪x, c⟫) '' C) :=
    ⟨⟪c, p⟫ - a, by rintro _ ⟨x, hx, rfl⟩; linarith [hge p hpD x hx]⟩
  have hDbdd : BddBelow ((fun y : E ↦ ⟪c, y⟫) '' D) :=
    ⟨⟪p, c⟫ + a, by rintro _ ⟨y, hy, rfl⟩; linarith [hge y hy p hpC]⟩
  have hle : supportFun C c ≤ costFun D c - a :=
    (supportFun_le_iff_of_bddAbove hCne hCbdd).mpr fun x hx ↦
      le_sub_iff_add_le.mpr ((le_costFun_iff_of_bddBelow hDne hDbdd).mpr fun y hy ↦ by
        linarith [hge y hy x hx])
  exact ⟨hCbdd, hDbdd, by linarith⟩

/-! ### Attainment and separation helpers -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E]

/-- Any bounded subset of a nontrivial normed space is a proper subset of the ambient space. -/
theorem ne_univ_of_isBounded [NormedSpace ℝ E] [Nontrivial E] {S : Set E} (hSbdd : IsBounded S) :
    S ≠ univ := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hSbdd
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y : E := ((max C 0 + 1) / ‖x‖) • x
  intro huniv
  have hy_norm : ‖y‖ ≤ C := hC y (huniv ▸ mem_univ y)
  have hy_eq : ‖y‖ = max C 0 + 1 := by
    dsimp [y]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [hxnorm.ne']
  linarith [le_max_left C 0]

/-- In a proper normed space, the Euclidean separation distance between two nonempty closed sets,
at least one of which is bounded, is attained at some pair $(x, y) \in C \times D$. -/
theorem exists_mem_norm_sub_eq_setDist [ProperSpace E] {C D : Set E} (hCcl : IsClosed C)
    (hCne : C.Nonempty) (hDcl : IsClosed D) (hDne : D.Nonempty)
    (hbdd : IsBounded C ∨ IsBounded D) :
    ∃ x ∈ C, ∃ y ∈ D, ‖x - y‖ = setDist C D := by
  rcases hbdd with hCbdd | hDbdd
  · exact exists_mem_norm_sub_eq_setDist_of_left hCcl hCbdd hCne hDcl hDne
  · obtain ⟨y, hy, x, hx, hxy⟩ :=
      exists_mem_norm_sub_eq_setDist_of_left hDcl hDbdd hDne hCcl hCne
    refine ⟨x, hx, y, hy, ?_⟩
    have hcomm : setDist C D = setDist D C := by
      rw [setDist_def, setDist_def]; congr 1; ext r
      simp only [mem_image, mem_prod, Prod.exists]
      exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hr⟩ ↦ ⟨b, a, ⟨hb, ha⟩, by rwa [norm_sub_rev]⟩,
        fun ⟨b, a, ⟨hb, ha⟩, hr⟩ ↦ ⟨a, b, ⟨ha, hb⟩, by rwa [norm_sub_rev]⟩⟩
    rw [hcomm, norm_sub_rev, hxy]

/-- Disjoint nonempty closed sets in a proper normed space, at least one bounded, have strictly
positive translational set distance $\mathrm{dist}(C, D) > 0$. -/
theorem setDist_pos_of_disjoint [ProperSpace E] {C D : Set E} (hCcl : IsClosed C)
    (hCne : C.Nonempty) (hDcl : IsClosed D) (hDne : D.Nonempty)
    (hbdd : IsBounded C ∨ IsBounded D) (hdisj : Disjoint C D) :
    0 < setDist C D := by
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_mem_norm_sub_eq_setDist hCcl hCne hDcl hDne hbdd
  have hne : x ≠ y := fun h ↦ Set.disjoint_left.mp hdisj hx (h ▸ hy)
  rw [← hxy]; exact norm_sub_pos_iff.mpr hne

/-- If $C$ meets $\mathrm{int}(D)$ and $D - C \neq E$, then $\mathrm{pd}(C, D) > 0$. -/
theorem penetrationDepth_pos_of_inter_interior {C D : Set E} (h : (C ∩ interior D).Nonempty)
    (hDC : D - C ≠ univ) :
    0 < penetrationDepth C D := by
  obtain ⟨x, hxC, hxD⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxD
  have hball_sub : Metric.ball (0 : E) r ⊆ D - C := by
    intro w hw; rw [Metric.mem_ball, dist_zero_right] at hw
    have hxw : x + w ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hw
    exact ⟨x + w, interior_subset (hball hxw), x, hxC, add_sub_cancel_left x w⟩
  have hball_int : Metric.ball (0 : E) r ⊆ interior (D - C) :=
    interior_maximal hball_sub Metric.isOpen_ball
  have hcompl_ne : (interior (D - C))ᶜ.Nonempty :=
    nonempty_compl.mpr fun huniv ↦ hDC (univ_subset_iff.mp (huniv ▸ interior_subset))
  have hr_le : r ≤ penetrationDepth C D := by
    rw [penetrationDepth_def]
    refine le_csInf (hcompl_ne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    by_contra hlt; push Not at hlt
    exact hv (hball_int (by rwa [Metric.mem_ball, dist_zero_right]))
  exact hr.trans_le hr_le

/-- In a proper normed space, whenever $D - C \neq E$, translational penetration depth is
attained at some vector $v \notin \mathrm{int}(D - C)$. -/
theorem exists_mem_norm_eq_penetrationDepth [ProperSpace E] {C D : Set E} (hDC : D - C ≠ univ) :
    ∃ v ∉ interior (D - C), ‖v‖ = penetrationDepth C D := by
  let F : Set E := (interior (D - C))ᶜ
  have hFne : F.Nonempty :=
    nonempty_compl.mpr fun huniv ↦ hDC (univ_subset_iff.mp (huniv ▸ interior_subset))
  obtain ⟨v₀, hv₀⟩ := hFne
  have hFcl : IsClosed F := isClosed_compl_iff.mpr isOpen_interior
  let K : Set E := F ∩ Metric.closedBall (0 : E) ‖v₀‖
  have hKcpt : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded (hFcl.inter Metric.isClosed_closedBall)
      ((Metric.isBounded_closedBall (x := (0 : E)) (r := ‖v₀‖)).subset inter_subset_right)
  obtain ⟨v, hvK, hvmin⟩ := hKcpt.exists_isMinOn ⟨v₀, hv₀, by simp⟩ continuous_norm.continuousOn
  have hbdd_set : BddBelow ((‖·‖) '' F) := ⟨0, fun _ ⟨_, _, hw⟩ ↦ hw ▸ norm_nonneg _⟩
  refine ⟨v, hvK.1, le_antisymm ?_ ?_⟩
  · rw [penetrationDepth_def]
    have hne_set : ((‖·‖) '' F).Nonempty := ⟨‖v₀‖, ⟨v₀, hv₀, rfl⟩⟩
    refine le_csInf hne_set ?_
    rintro _ ⟨w, hw, rfl⟩
    by_cases hle : ‖w‖ ≤ ‖v₀‖
    · exact hvmin ⟨hw, by simpa using hle⟩
    · push Not at hle; exact (hvmin ⟨hv₀, by simp⟩).trans hle.le
  · rw [penetrationDepth_def]
    exact csInf_le hbdd_set ⟨v, hvK.1, rfl⟩

end Helpers

/-! ### Main separation and ball-inflation theorems -/

section Separation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Existence of a translation vector $v \notin \mathrm{int}(D - C)$ for any two proper closed
convex subsets $C, D \subsetneq E$ with at least one bounded. -/
theorem exists_disjoint_add_interior {C D : Set E} (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) (hCne : C.Nonempty) (hCuniv : C ≠ univ) (hDcl : IsClosed D)
    (hDconv : Convex ℝ D) (hDne : D.Nonempty) (hDuniv : D ≠ univ)
    (hbdd : IsBounded C ∨ IsBounded D) :
    ∃ v : E, v ∉ interior (D - C) := by
  have hDC : D - C ≠ univ :=
    sub_ne_univ_of_proper hCcl hCconv hCne hCuniv hDcl hDconv hDne hDuniv hbdd
  exact nonempty_compl.mpr fun huniv ↦ hDC (univ_subset_iff.mp (huniv ▸ interior_subset))

private lemma exists_unit_separation_with_bdd [FiniteDimensional ℝ E]
    {C D : Set E} (hCcl : IsClosed C) (hCconv : Convex ℝ C) (hCne : C.Nonempty)
    (hCuniv : C ≠ univ) (hDcl : IsClosed D) (hDconv : Convex ℝ D) (hDne : D.Nonempty)
    (hDuniv : D ≠ univ) (hbdd : IsBounded C ∨ IsBounded D)
    (hreg : (interior D).Nonempty ∨ Disjoint C D) :
    ∃ c : E, ‖c‖ = 1 ∧ BddAbove ((fun x : E ↦ ⟪x, c⟫) '' C) ∧
      BddBelow ((fun y : E ↦ ⟪c, y⟫) '' D) ∧
      costFun D c - supportFun C c = signedDist C D := by
  by_cases hdisj : Disjoint C D
  · obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := exists_mem_norm_sub_eq_setDist hCcl hCne hDcl hDne hbdd
    have hpd : penetrationDepth C D = 0 := penetrationDepth_eq_zero_of_disjoint hdisj
    have hsd_pos : 0 < setDist C D := setDist_pos_of_disjoint hCcl hCne hDcl hDne hbdd hdisj
    obtain ⟨hc_norm, hC_le, hD_ge⟩ :=
      inner_le_of_setDist_attained hCconv hDconv hx₀ hy₀ hxy₀ hsd_pos
    let d : ℝ := ‖y₀ - x₀‖
    let c : E := d⁻¹ • (y₀ - x₀)
    have hd_eq : d = setDist C D := by dsimp [d]; rw [norm_sub_rev, hxy₀]
    have hd_pos : 0 < d := hd_eq ▸ hsd_pos
    have hCbdd : BddAbove ((fun x : E ↦ ⟪x, c⟫) '' C) :=
      ⟨⟪x₀, c⟫, fun _ ⟨x, hx, h⟩ ↦ h ▸ hC_le x hx⟩
    have hDbdd : BddBelow ((fun y : E ↦ ⟪c, y⟫) '' D) :=
      ⟨⟪c, y₀⟫, fun _ ⟨y, hy, h⟩ ↦ h ▸ hD_ge y hy⟩
    have hsupC : supportFun C c = ⟪x₀, c⟫ :=
      le_antisymm ((supportFun_le_iff_of_bddAbove hCne hCbdd).mpr hC_le)
        (inner_le_supportFun_of_bddAbove hCbdd hx₀)
    have hcostD : costFun D c = ⟪c, y₀⟫ :=
      le_antisymm (costFun_le_inner_of_bddBelow hDbdd hy₀)
        ((le_costFun_iff_of_bddBelow hDne hDbdd).mpr hD_ge)
    refine ⟨c, hc_norm, hCbdd, hDbdd, ?_⟩
    rw [hcostD, hsupC, signedDist_def, hpd, sub_zero, ← hd_eq,
      real_inner_comm c x₀, ← inner_sub_right]
    dsimp [c]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    change d⁻¹ * d ^ 2 = d; field_simp [hd_pos.ne']
  · obtain ⟨p, hpC, hpD⟩ := Set.not_disjoint_iff.mp hdisj
    have hsd : setDist C D = 0 := setDist_eq_zero_of_inter_nonempty ⟨p, hpC, hpD⟩
    obtain ⟨y₁, hy₁⟩ := hreg.resolve_right hdisj
    have hKconv : Convex ℝ (interior (D - C)) := (hDconv.sub hCconv).interior
    have hopen_sub : interior D - C ⊆ interior (D - C) :=
      interior_maximal (sub_subset_sub interior_subset Subset.rfl) isOpen_interior.sub_right
    have hKne : (interior (D - C)).Nonempty := ⟨y₁ - p, hopen_sub ⟨y₁, hy₁, p, hpC, rfl⟩⟩
    have hDC : D - C ≠ univ :=
      sub_ne_univ_of_proper hCcl hCconv hCne hCuniv hDcl hDconv hDne hDuniv hbdd
    obtain ⟨v₀, hv₀_compl, hv₀_norm⟩ := exists_mem_norm_eq_penetrationDepth hDC
    have hclD : closure (interior D) = D :=
      closure_interior_eq_of_convex hDconv hDcl ⟨y₁, hy₁⟩
    by_cases hv₀ : v₀ = 0
    · have hpd : penetrationDepth C D = 0 := by rw [← hv₀_norm, hv₀, norm_zero]
      obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hKconv isOpen_interior hv₀_compl
      rw [hv₀, map_zero] at hf
      let g : E := (InnerProductSpace.toDual ℝ E).symm f
      have hg_apply : ∀ w : E, ⟪g, w⟫ = f w := fun w ↦ by
        simp [g, InnerProductSpace.toDual_symm_apply]
      obtain ⟨w₁, hw₁⟩ := hKne
      have hg_ne : g ≠ 0 := by
        intro hg0; have h0 : ⟪g, w₁⟫ = 0 := by rw [hg0, inner_zero_left]
        rw [hg_apply] at h0; linarith [hf w₁ hw₁]
      let c : E := (‖g‖)⁻¹ • g
      have hgnorm : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
      have hc_norm : ‖c‖ = 1 := by
        dsimp [c]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgnorm.le),
          inv_mul_cancel₀ hgnorm.ne']
      have hxy_le : ∀ y ∈ D, ∀ x ∈ C, (0 : ℝ) ≤ ⟪c, y⟫ - ⟪x, c⟫ := by
        intro y hy x hx; rw [← hclD] at hy
        have hcont : Continuous fun z : E ↦ ⟪c, z - x⟫ :=
          continuous_const.inner (continuous_id.sub continuous_const)
        have hnonneg : 0 ≤ ⟪c, y - x⟫ :=
          (isClosed_le continuous_const hcont).closure_subset_iff.mpr
            (fun z hz ↦ by
              dsimp [c]; rw [real_inner_smul_left, hg_apply]
              exact mul_nonneg (inv_nonneg.mpr hgnorm.le)
                (hf (z - x) (hopen_sub ⟨z, hz, x, hx, rfl⟩)).le) hy
        rw [inner_sub_right, real_inner_comm x c] at hnonneg; exact hnonneg
      obtain ⟨hCbdd, hDbdd, hge_sd⟩ :=
        separation_data_of_pair_ge hCne hDne hpC hpD hxy_le
      refine ⟨c, hc_norm, hCbdd, hDbdd, le_antisymm ?_ ?_⟩
      · exact costFun_sub_supportFun_le_signedDist_of_bdd hCne hDne hc_norm hCbdd hDbdd
      · rw [signedDist_def, hsd, hpd, sub_zero]; exact hge_sd
    · have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
      have hDC_cl : IsClosed (D - C) := by
        rw [sub_eq_add_neg]; rcases hbdd with hCbdd | hDbdd
        · exact isClosed_add_of_isClosed_isCompact hDcl
            (Metric.isCompact_of_isClosed_isBounded hCcl hCbdd).neg
        · rw [add_comm]; exact isClosed_add_of_isClosed_isCompact hCcl.neg
            (Metric.isCompact_of_isClosed_isBounded hDcl hDbdd)
      have hv₀_mem : v₀ ∈ D - C := by
        rw [← hDC_cl.closure_eq, Metric.mem_closure_iff]; intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_gt (‖v₀‖ / ε)
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        let t : ℝ := 1 - ((n : ℝ) + 1)⁻¹
        have ht_lt1 : t < 1 := sub_lt_self 1 (inv_pos.mpr hn1)
        have ht_nonneg : 0 ≤ t :=
          sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        have htv₀_int : t • v₀ ∈ interior (D - C) := by
          by_contra hcompl
          have hle : penetrationDepth C D ≤ ‖t • v₀‖ := by
            rw [penetrationDepth_def]
            exact csInf_le ⟨(0 : ℝ), fun _ ⟨_, _, hw⟩ ↦ hw ▸ norm_nonneg _⟩ ⟨t • v₀, hcompl, rfl⟩
          rw [norm_smul, Real.norm_of_nonneg ht_nonneg, ← hv₀_norm] at hle; nlinarith
        refine ⟨t • v₀, interior_subset htv₀_int, ?_⟩
        have hsub : v₀ - t • v₀ = ((n : ℝ) + 1)⁻¹ • v₀ := by
          dsimp [t]; rw [sub_smul, one_smul]; abel
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn1.le)]
        calc ((n : ℝ) + 1)⁻¹ * ‖v₀‖ = ‖v₀‖ / ((n : ℝ) + 1) := by rw [div_eq_inv_mul]
          _ < ε := by
            rw [div_lt_iff₀ hn1]; have hlt : ‖v₀‖ < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn; linarith
      have hv₀_inner : ∀ w ∈ interior (D - C), ⟪v₀, w⟫ ≤ ⟪v₀, v₀⟫ := fun w hw ↦ by
        by_contra hgt; push Not at hgt
        let gap : ℝ := ⟪v₀, w⟫ - ‖v₀‖ ^ 2
        have hgap : 0 < gap := by dsimp [gap]; rw [← real_inner_self_eq_norm_sq]; linarith
        let t : ℝ := min (1 / 2) (gap / (‖w‖ ^ 2 + 1))
        have ht0 : 0 < t := lt_min (by norm_num) (div_pos hgap (by positivity))
        have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
        have ht_mul : t * (‖w‖ ^ 2 + 1) ≤ gap :=
          (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
        have hsq_lt : ‖v₀ - t • w‖ ^ 2 < ((1 - t) * ‖v₀‖) ^ 2 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht0.le, real_inner_smul_right]
          have hw_le : t * ‖w‖ ^ 2 ≤ gap :=
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht0.le).trans ht_mul
          have hw_sq : t ^ 2 * ‖w‖ ^ 2 ≤ t * gap := by
            calc t ^ 2 * ‖w‖ ^ 2 = t * (t * ‖w‖ ^ 2) := by ring
              _ ≤ t * gap := mul_le_mul_of_nonneg_left hw_le ht0.le
          have htgap : 0 < t * gap := mul_pos ht0 hgap
          have htv0 : 0 ≤ t ^ 2 * ‖v₀‖ ^ 2 := by positivity
          calc ‖v₀‖ ^ 2 - 2 * (t * ⟪v₀, w⟫) + (t * ‖w‖) ^ 2
              = ‖v₀‖ ^ 2 - 2 * t * ‖v₀‖ ^ 2 - 2 * (t * gap) + t ^ 2 * ‖w‖ ^ 2 := by
                dsimp [gap]; ring
            _ ≤ ‖v₀‖ ^ 2 - 2 * t * ‖v₀‖ ^ 2 - t * gap := by linarith
            _ < ‖v₀‖ ^ 2 - 2 * t * ‖v₀‖ ^ 2 + t ^ 2 * ‖v₀‖ ^ 2 := by linarith
            _ = ((1 - t) * ‖v₀‖) ^ 2 := by ring
        have hnorm_lt : ‖v₀ - t • w‖ < (1 - t) * ‖v₀‖ := by
          nlinarith [norm_nonneg (v₀ - t • w), mul_pos (sub_pos.mpr ht1) hv₀_pos]
        let b : E := (1 - t)⁻¹ • (v₀ - t • w)
        have hb_lt : ‖b‖ < ‖v₀‖ := by
          dsimp [b]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ht1.le))]
          calc (1 - t)⁻¹ * ‖v₀ - t • w‖ < (1 - t)⁻¹ * ((1 - t) * ‖v₀‖) :=
                mul_lt_mul_of_pos_left hnorm_lt (inv_pos.mpr (sub_pos.mpr ht1))
            _ = ‖v₀‖ := inv_mul_cancel_left₀ (sub_ne_zero.mpr ht1.ne') _
        have hb_int : b ∈ interior (D - C) := by
          by_contra hb_compl
          have hle_b : penetrationDepth C D ≤ ‖b‖ := by
            rw [penetrationDepth_def]
            exact csInf_le ⟨(0 : ℝ), fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _⟩ ⟨b, hb_compl, rfl⟩
          linarith
        have hv₀_eq : v₀ = (1 - t) • b + t • w := by
          dsimp [b]
          rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr ht1.ne'), one_smul, sub_add_cancel]
        exact hv₀_compl (hv₀_eq ▸ hKconv hb_int hw (sub_nonneg.mpr ht1.le) ht0.le
          (sub_add_cancel 1 t))
      let c : E := -((‖v₀‖)⁻¹ • v₀)
      have hc_norm : ‖c‖ = 1 := by
        dsimp [c]; rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_pos.le),
          inv_mul_cancel₀ hv₀_pos.ne']
      have hc_int_ge : ∀ w ∈ interior (D - C), -‖v₀‖ ≤ ⟪c, w⟫ := fun w hw ↦ by
        dsimp [c]; rw [inner_neg_left, real_inner_smul_left]
        have hmul : (‖v₀‖)⁻¹ * ⟪v₀, w⟫ ≤ ‖v₀‖ :=
          calc (‖v₀‖)⁻¹ * ⟪v₀, w⟫ ≤ (‖v₀‖)⁻¹ * ⟪v₀, v₀⟫ :=
                mul_le_mul_of_nonneg_left (hv₀_inner w hw) (inv_nonneg.mpr hv₀_pos.le)
            _ = (‖v₀‖)⁻¹ * ‖v₀‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
            _ = ‖v₀‖ := by field_simp [hv₀_pos.ne']
        linarith
      have hxy_ge : ∀ y ∈ D, ∀ x ∈ C, -‖v₀‖ ≤ ⟪c, y⟫ - ⟪x, c⟫ := by
        intro y hy x hx; rw [← hclD] at hy
        have hcont : Continuous fun z : E ↦ ⟪c, z - x⟫ :=
          continuous_const.inner (continuous_id.sub continuous_const)
        have hge : -‖v₀‖ ≤ ⟪c, y - x⟫ :=
          (isClosed_le continuous_const hcont).closure_subset_iff.mpr
            (fun z hz ↦ hc_int_ge (z - x) (hopen_sub ⟨z, hz, x, hx, rfl⟩)) hy
        rw [inner_sub_right, real_inner_comm x c] at hge; exact hge
      obtain ⟨hCbdd, hDbdd, hge_sd⟩ :=
        separation_data_of_pair_ge hCne hDne hpC hpD hxy_ge
      refine ⟨c, hc_norm, hCbdd, hDbdd, le_antisymm ?_ ?_⟩
      · exact costFun_sub_supportFun_le_signedDist_of_bdd hCne hDne hc_norm hCbdd hDbdd
      · rw [signedDist_def, hsd, zero_sub, ← hv₀_norm]; exact hge_sd

/-- **Translational Signed-Distance Separation & Attainment**: for proper closed convex sets
$C, D \subsetneq E$ with at least one bounded and either $\mathrm{int}(D) \neq \emptyset$ or
$C \cap D = \emptyset$, there exists a unit vector $c \in E$ ($\|c\| = 1$) such that
$g_D(c) - h_C(c) = \mathrm{sd}(C, D)$. -/
theorem exists_unit_costFun_sub_supportFun_eq_signedDist [FiniteDimensional ℝ E]
    {C D : Set E} (hCcl : IsClosed C) (hCconv : Convex ℝ C) (hCne : C.Nonempty)
    (hCuniv : C ≠ univ) (hDcl : IsClosed D) (hDconv : Convex ℝ D) (hDne : D.Nonempty)
    (hDuniv : D ≠ univ) (hbdd : IsBounded C ∨ IsBounded D)
    (hreg : (interior D).Nonempty ∨ Disjoint C D) :
    ∃ c : E, ‖c‖ = 1 ∧ costFun D c - supportFun C c = signedDist C D := by
  obtain ⟨c, hc, _, _, heq⟩ := exists_unit_separation_with_bdd hCcl hCconv hCne hCuniv
    hDcl hDconv hDne hDuniv hbdd hreg
  exact ⟨c, hc, heq⟩

/-- Compactness specialization of `Convex.exists_unit_costFun_sub_supportFun_eq_signedDist`
in nontrivial finite-dimensional inner product spaces. -/
theorem exists_unit_costFun_sub_supportFun_eq_signedDist_of_isCompact [FiniteDimensional ℝ E]
    [Nontrivial E] {C D : Set E} (hCcpt : IsCompact C) (hCconv : Convex ℝ C)
    (hCne : C.Nonempty) (hDcpt : IsCompact D) (hDconv : Convex ℝ D) (hDne : D.Nonempty)
    (hreg : (interior D).Nonempty ∨ Disjoint C D) :
    ∃ c : E, ‖c‖ = 1 ∧ costFun D c - supportFun C c = signedDist C D :=
  exists_unit_costFun_sub_supportFun_eq_signedDist hCcpt.isClosed hCconv hCne
    (ne_univ_of_isBounded hCcpt.isBounded) hDcpt.isClosed hDconv hDne
    (ne_univ_of_isBounded hDcpt.isBounded) (Or.inl hCcpt.isBounded) hreg

/-- Cost function of a centered closed Euclidean ball of radius $r \ge 0$:
$g_{\overline{B}(0, r)}(c) = -r \|c\|$. -/
theorem costFun_closedBall {r : ℝ} (hr : 0 ≤ r) (c : E) :
    costFun (Metric.closedBall (0 : E) r) c = -(r * ‖c‖) := by
  rw [costFun_eq_neg_supportFun_neg, supportFun_closedBall hr (-c), norm_neg]

/-- **Minkowski Ball Inflation**: inflating $C$ by a closed Euclidean ball of radius $r \ge 0$
decreases the translational signed distance by $r$:
$\mathrm{sd}(C + \overline{B}(0, r), D) = \mathrm{sd}(C, D) - r$. -/
theorem signedDist_add_closedBall [FiniteDimensional ℝ E] {C D : Set E} (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) (hCne : C.Nonempty) (hCuniv : C ≠ univ) (hDcl : IsClosed D)
    (hDconv : Convex ℝ D) (hDne : D.Nonempty) (hDuniv : D ≠ univ)
    (hbdd : IsBounded C ∨ IsBounded D) (hreg : (interior D).Nonempty ∨ Disjoint C D)
    {r : ℝ} (hr : 0 ≤ r) :
    signedDist (C + Metric.closedBall (0 : E) r) D = signedDist C D - r := by
  let B : Set E := Metric.closedBall (0 : E) r
  let Cr : Set E := C + B
  have hBne : B.Nonempty := Metric.nonempty_closedBall.mpr hr
  have hBbdd : IsBounded B := Metric.isBounded_closedBall
  have hCr_cl : IsClosed Cr := isClosed_add_of_isClosed_isCompact hCcl (isCompact_closedBall 0 r)
  have hCr_ne : Cr.Nonempty := hCne.add hBne
  have hCr_bdd : IsBounded Cr ∨ IsBounded D := hbdd.imp (fun h ↦ h.add hBbdd) id
  have hCr_univ : Cr ≠ univ := by
    rcases hbdd with hCbdd | _
    · have : Nontrivial E := by
        obtain ⟨x₀, hx₀⟩ := ne_univ_iff_exists_notMem D |>.mp hDuniv
        obtain ⟨y₀, hy₀⟩ := hDne
        exact ⟨⟨x₀, y₀, fun h ↦ hx₀ (h ▸ hy₀)⟩⟩
      exact ne_univ_of_isBounded (hCbdd.add hBbdd)
    · obtain ⟨x₀, hx₀⟩ := ne_univ_iff_exists_notMem C |>.mp hCuniv
      obtain ⟨f, u, hfx₀, hfx⟩ := geometric_hahn_banach_point_closed hCconv hCcl hx₀
      obtain ⟨x₁, hx₁⟩ := hCne
      have hdiff_pos : 0 < f (x₁ - x₀) := by rw [map_sub]; linarith [hfx x₁ hx₁]
      let M : ℝ := ‖f‖ * r
      obtain ⟨t, ht⟩ := exists_lt ((u - M) / f (x₁ - x₀))
      intro huniv
      obtain ⟨x, hx, b, hb, hadd⟩ := (huniv ▸ mem_univ (t • (x₁ - x₀)) : t • (x₁ - x₀) ∈ Cr)
      have hb_norm : ‖b‖ ≤ r := by simpa [B] using hb
      have hfb : -M ≤ f b :=
        (abs_le.mp ((Real.norm_eq_abs _ ▸ f.le_opNorm b).trans
          (mul_le_mul_of_nonneg_left hb_norm (norm_nonneg f)))).1
      have hval : f (t • (x₁ - x₀)) = t * f (x₁ - x₀) := f.map_smul t (x₁ - x₀)
      rw [← hadd, map_add] at hval
      have hlt : t * f (x₁ - x₀) < u - M := (lt_div_iff₀ hdiff_pos).mp ht
      linarith [hfx x hx]
  have hDCr_univ : D - Cr ≠ univ :=
    sub_ne_univ_of_proper hCr_cl (hCconv.add (convex_closedBall 0 r)) hCr_ne hCr_univ
      hDcl hDconv hDne hDuniv hCr_bdd
  have hge : signedDist C D - r ≤ signedDist Cr D := by
    obtain ⟨c, hc_norm, hCbdd, hDbdd, heq⟩ := exists_unit_separation_with_bdd hCcl hCconv hCne
      hCuniv hDcl hDconv hDne hDuniv hbdd hreg
    have hsup_Cr : supportFun Cr c = supportFun C c + r := by
      rw [supportFun_add_of_bddAbove hCne hCbdd hBne (bddAbove_inner_image hBbdd c),
        supportFun_closedBall hr c, hc_norm, mul_one]
    have hCrbdd : BddAbove ((fun x : E ↦ ⟪x, c⟫) '' Cr) := by
      refine ⟨supportFun C c + r, ?_⟩
      rintro _ ⟨_, ⟨x, hx, b, hb, rfl⟩, rfl⟩
      dsimp only; rw [inner_add_left]
      have hb_norm : ‖b‖ ≤ r := by simpa [B] using hb
      have hbc : ⟪b, c⟫ ≤ r :=
        (real_inner_le_norm b c).trans
          ((mul_le_mul hb_norm hc_norm.le (norm_nonneg c) hr).trans (mul_one r).le)
      exact add_le_add (inner_le_supportFun_of_bddAbove hCbdd hx) hbc
    have hlow := costFun_sub_supportFun_le_signedDist_of_bdd hCr_ne hDne hc_norm hCrbdd hDbdd
    linarith
  have hle : signedDist Cr D ≤ signedDist C D - r := by
    rcases le_or_gt r (setDist C D) with hr_le | hr_gt
    · rcases eq_or_lt_of_le hr with rfl | hr_pos
      · have hB0 : B = {(0 : E)} := by ext x; simp [B]
        have hCr_eq : Cr = C := by simp [Cr, hB0]
        rw [hCr_eq, sub_zero]
      · have hsd_pos : 0 < setDist C D := hr_pos.trans_le hr_le
        have hdisj : Disjoint C D := Set.disjoint_left.mpr fun x hxC hxD ↦ by
          have h0 := setDist_eq_zero_of_inter_nonempty ⟨x, hxC, hxD⟩; linarith
        have hpd_C : penetrationDepth C D = 0 := penetrationDepth_eq_zero_of_disjoint hdisj
        obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ :=
          exists_mem_norm_sub_eq_setDist hCcl hCne hDcl hDne hbdd
        let d : ℝ := ‖y₀ - x₀‖
        have hd_eq : d = setDist C D := by dsimp [d]; rw [norm_sub_rev, hxy₀]
        have hd_pos : 0 < d := hd_eq ▸ hsd_pos
        let b₀ : E := (r / d) • (y₀ - x₀)
        have hb₀_mem : b₀ ∈ B := by
          change dist b₀ 0 ≤ r; rw [dist_zero_right]; dsimp [b₀]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hd_pos.le),
            div_mul_cancel₀ r hd_pos.ne']
        have hsd_Cr : setDist Cr D ≤ setDist C D - r := by
          rw [setDist_def]
          have hle' : sInf ((fun p : E × E ↦ ‖p.1 - p.2‖) '' (Cr ×ˢ D)) ≤ ‖(x₀ + b₀) - y₀‖ :=
            csInf_le ⟨(0 : ℝ), fun _ ⟨_, _, hp⟩ ↦ hp ▸ norm_nonneg _⟩
              ⟨(x₀ + b₀, y₀), ⟨add_mem_add hx₀ hb₀_mem, hy₀⟩, rfl⟩
          have hsub : (x₀ + b₀) - y₀ = -((1 - r / d) • (y₀ - x₀)) := by
            dsimp [b₀]; rw [sub_smul, one_smul]; abel
          rw [hsub, norm_neg, norm_smul,
            Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hd_pos).mpr (hd_eq ▸ hr_le)))]
            at hle'
          have hcalc : (1 - r / d) * d = setDist C D - r := by
            rw [sub_mul, one_mul, div_mul_cancel₀ r hd_pos.ne', hd_eq]
          linarith
        have hpd_Cr : penetrationDepth Cr D = 0 := by
          rcases lt_or_eq_of_le hr_le with hr_lt | rfl
          · apply penetrationDepth_eq_zero_of_disjoint
            rw [Set.disjoint_left]
            rintro _ ⟨x, hx, b, hb, rfl⟩ hy
            have hb_norm : ‖b‖ ≤ r := by simpa [B] using hb
            have hdist_le : setDist C D ≤ ‖x - (x + b)‖ := by
              rw [setDist_def]
              exact csInf_le ⟨(0 : ℝ), fun _ ⟨_, _, hp⟩ ↦ hp ▸ norm_nonneg _⟩ ⟨(x, x +
                b), ⟨hx, hy⟩, rfl⟩
            rw [sub_add_cancel_left, norm_neg] at hdist_le; linarith
          · have h0_compl : (0 : E) ∈ (interior (D - Cr))ᶜ := by
              intro h0i
              obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : E) h0i
              obtain ⟨hc_norm, hC_le, hD_ge⟩ :=
                inner_le_of_setDist_attained hCconv hDconv hx₀ hy₀ hxy₀ hsd_pos
              let c : E := d⁻¹ • (y₀ - x₀)
              let w : E := -((ε / 2) • c)
              have hw_ball : w ∈ Metric.ball (0 : E) ε := by
                rw [Metric.mem_ball, dist_zero_right]; dsimp [w]
                rw [norm_neg, norm_smul, hc_norm, mul_one, Real.norm_of_nonneg (by positivity)]
                linarith
              obtain ⟨y, hy, z, ⟨x, hx, b, hb, rfl⟩, hsub⟩ := interior_subset (hball hw_ball)
              have hb_norm : ‖b‖ ≤ d := by rw [hd_eq]; simpa [B] using hb
              have hcyx : d ≤ ⟪c, y - x⟫ := by
                rw [inner_sub_right]
                have hyx₀ : ⟪c, y₀ - x₀⟫ = d := by
                  dsimp [c]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
                  change d⁻¹ * d ^ 2 = d; field_simp [hd_pos.ne']
                rw [inner_sub_right] at hyx₀
                have hx_le := hC_le x hx
                have hy_ge := hD_ge y hy
                rw [real_inner_comm c x, real_inner_comm c x₀] at hx_le
                linarith
              have hyx_eq : y - x = b - (ε / 2) • c := by
                dsimp [w] at hsub; calc y - x = (y - (x + b)) + b := by abel
                  _ = -((ε / 2) • c) + b := by rw [hsub]
                  _ = b - (ε / 2) • c := by abel
              have hcb : ⟪c, b⟫ ≤ d :=
                (real_inner_le_norm c b).trans
                  ((mul_le_mul hc_norm.le hb_norm (norm_nonneg b) zero_le_one).trans
                    (one_mul d).le)
              rw [hyx_eq, inner_sub_right, real_inner_smul_right,
                real_inner_self_eq_norm_sq, hc_norm] at hcyx
              linarith
            refine le_antisymm ?_ (penetrationDepth_nonneg Cr D)
            have hle' : penetrationDepth Cr D ≤ ‖(0 : E)‖ := by
              rw [penetrationDepth_def]
              exact csInf_le ⟨(0 : ℝ), fun _ ⟨_, _, hv⟩ ↦ hv ▸ norm_nonneg _⟩ ⟨0, h0_compl, rfl⟩
            simpa using hle'
        rw [signedDist_def, signedDist_def, hpd_C, hpd_Cr, sub_zero, sub_zero]; exact hsd_Cr
    · obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ :=
        exists_mem_norm_sub_eq_setDist hCcl hCne hDcl hDne hbdd
      have hb₀_mem : y₀ - x₀ ∈ B := by
        change dist (y₀ - x₀) 0 ≤ r; rw [dist_zero_right, norm_sub_rev, hxy₀]; exact hr_gt.le
      have hsd_Cr : setDist Cr D = 0 := setDist_eq_zero_of_inter_nonempty
        ⟨y₀, ⟨x₀, hx₀, y₀ - x₀, hb₀_mem, add_sub_cancel x₀ y₀⟩, hy₀⟩
      have hball_sub : Metric.ball (0 : E) (r - signedDist C D) ⊆ D - Cr := by
        rcases eq_or_lt_of_le (setDist_nonneg C D) with hsd0 | hsd_pos
        · have hx₀y₀ : x₀ = y₀ := sub_eq_zero.mp (norm_eq_zero.mp (hxy₀.trans hsd0.symm))
          rw [signedDist_def, hsd0.symm, zero_sub, sub_neg_eq_add]
          intro w hw; rw [Metric.mem_ball, dist_zero_right] at hw
          by_cases hwr : ‖w‖ ≤ r
          · have hnegw_B : -w ∈ B := by
              change dist (-w) 0 ≤ r; rw [dist_zero_right, norm_neg]; exact hwr
            exact ⟨y₀, hy₀, x₀ + (-w), add_mem_add hx₀ hnegw_B, by rw [hx₀y₀]; abel⟩
          · push Not at hwr
            have hw_pos : 0 < ‖w‖ := hr.trans_lt hwr
            let u : E := ((‖w‖ - r) / ‖w‖) • w
            have hu_norm : ‖u‖ = ‖w‖ - r := by
              dsimp [u]
              rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hwr.le) hw_pos.le)]
              exact div_mul_cancel₀ _ hw_pos.ne'
            have hu_int : u ∈ interior (D - C) := by
              by_contra hcompl
              have hle' : penetrationDepth C D ≤ ‖u‖ := by
                rw [penetrationDepth_def]
                exact csInf_le ⟨(0 : ℝ), fun _ ⟨_, _, hv⟩ ↦ hv ▸ norm_nonneg _⟩ ⟨u, hcompl, rfl⟩
              linarith
            obtain ⟨y, hy, x, hx, hyx⟩ := interior_subset hu_int
            dsimp only at hyx
            have hbw_B : u - w ∈ B := by
              change dist (u - w) 0 ≤ r; rw [dist_zero_right]
              have hsub : u - w = -((r / ‖w‖) • w) := by
                dsimp [u]; rw [sub_div, div_self hw_pos.ne', sub_smul, one_smul]; abel
              rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hr hw_pos.le)]
              exact (div_mul_cancel₀ r hw_pos.ne').le
            refine ⟨y, hy, x + (u - w), add_mem_add hx hbw_B, ?_⟩
            calc y - (x + (u - w)) = (y - x) - (u - w) := by abel
              _ = u - (u - w) := by rw [hyx]
              _ = w := sub_sub_cancel u w
        · have hdisj : Disjoint C D := Set.disjoint_left.mpr fun x hxC hxD ↦ by
            have h0 := setDist_eq_zero_of_inter_nonempty ⟨x, hxC, hxD⟩; linarith
          rw [signedDist_def, penetrationDepth_eq_zero_of_disjoint hdisj, sub_zero]
          intro w hw; rw [Metric.mem_ball, dist_zero_right] at hw
          have hb_B : (y₀ - x₀) - w ∈ B := by
            change dist ((y₀ - x₀) - w) 0 ≤ r; rw [dist_zero_right]
            refine (calc ‖(y₀ - x₀) - w‖ ≤ ‖y₀ - x₀‖ + ‖w‖ := norm_sub_le _ _
              _ < setDist C D + (r - setDist C D) := by
                rw [norm_sub_rev, hxy₀]; exact add_lt_add_right hw _
              _ = r := add_sub_cancel _ _).le
          exact ⟨y₀, hy₀, x₀ + ((y₀ - x₀) - w), add_mem_add hx₀ hb_B, by abel_nf⟩
      have hball_int : Metric.ball (0 : E) (r - signedDist C D) ⊆ interior (D - Cr) :=
        interior_maximal hball_sub Metric.isOpen_ball
      have hcompl_ne : (interior (D - Cr))ᶜ.Nonempty :=
        nonempty_compl.mpr fun huniv ↦ hDCr_univ (univ_subset_iff.mp (huniv ▸ interior_subset))
      have hpd_ge : r - signedDist C D ≤ penetrationDepth Cr D := by
        rw [penetrationDepth_def]
        refine le_csInf (hcompl_ne.image _) ?_
        rintro _ ⟨v, hv, rfl⟩
        by_contra hlt; push Not at hlt
        exact hv (hball_int (by rwa [Metric.mem_ball, dist_zero_right]))
      rw [signedDist_def, hsd_Cr, zero_sub]; linarith
  exact le_antisymm hle hge

/-- Compactness specialization of `Convex.signedDist_add_closedBall` in nontrivial
finite-dimensional inner product spaces. -/
theorem signedDist_add_closedBall_of_isCompact [FiniteDimensional ℝ E] [Nontrivial E]
    {C D : Set E} (hCcpt : IsCompact C) (hCconv : Convex ℝ C) (hCne : C.Nonempty)
    (hDcpt : IsCompact D) (hDconv : Convex ℝ D) (hDne : D.Nonempty)
    (hreg : (interior D).Nonempty ∨ Disjoint C D) {r : ℝ} (hr : 0 ≤ r) :
    signedDist (C + Metric.closedBall (0 : E) r) D = signedDist C D - r :=
  signedDist_add_closedBall hCcpt.isClosed hCconv hCne (ne_univ_of_isBounded hCcpt.isBounded)
    hDcpt.isClosed hDconv hDne (ne_univ_of_isBounded hDcpt.isBounded)
    (Or.inl hCcpt.isBounded) hreg hr

/-! ### One-dimensional boundary sharpness witnesses -/

/-- Boundary sharpness witness in $\mathbb{R}^1$: when $D = \mathbb{R}^1$ is improper, there exist
nonempty closed convex sets $C, D$ ($C$ compact, $\mathrm{int}(D) \neq \emptyset$) for which no
unit direction $c$ satisfies $g_D(c) - h_C(c) = \mathrm{sd}(C, D)$. -/
theorem counterexample_sd_c_exists_euclideanFinOne :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let C : Set (EuclideanSpace ℝ (Fin 1)) := {e₀}
    let D : Set (EuclideanSpace ℝ (Fin 1)) := univ
    IsCompact C ∧ Convex ℝ C ∧ C.Nonempty ∧ IsClosed D ∧ Convex ℝ D ∧
      (interior D).Nonempty ∧
      ¬ ∃ c : EuclideanSpace ℝ (Fin 1), ‖c‖ = 1 ∧
        costFun D c - supportFun C c = signedDist C D := by
  intro e₀ C D
  refine ⟨isCompact_singleton, convex_singleton e₀, singleton_nonempty e₀, isClosed_univ,
    convex_univ, by simp [D], ?_⟩
  have hsd : signedDist C D = 0 := by
    have h0 : setDist C D = 0 :=
      setDist_eq_zero_of_inter_nonempty ⟨e₀, mem_singleton e₀, mem_univ _⟩
    have hdiff : D - C = univ := by
      ext x; simp only [D, C, sub_singleton, mem_image, mem_univ, true_and, iff_true]
      exact ⟨x + e₀, add_sub_cancel_right x e₀⟩
    have hpd : penetrationDepth C D = 0 := by
      rw [penetrationDepth_def, hdiff, interior_univ, compl_univ, image_empty]
      exact Real.sInf_empty
    rw [signedDist_def, h0, hpd, sub_zero]
  rintro ⟨c, hc_norm, heq⟩
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; exact one_ne_zero)
  have hcc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc_norm, one_pow]
  have hcost : costFun D c = 0 := by
    have himg : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪c, x⟫) '' D = univ := by
      ext r; simp only [D, mem_image, mem_univ, true_and, iff_true]
      exact ⟨r • c, by rw [real_inner_smul_right, hcc, mul_one]⟩
    rw [costFun_def, himg, Real.sInf_univ]
  have hsup : supportFun C c = ⟪e₀, c⟫ := by
    have himg : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪x, c⟫) '' C = {⟪e₀, c⟫} := by simp [C]
    rw [supportFun_def, himg, csSup_singleton]
  rw [hcost, hsup, hsd, zero_sub, neg_eq_zero] at heq
  dsimp [e₀] at heq; rw [EuclideanSpace.inner_single_left] at heq
  have hc0 : c 0 = 0 := by simpa using heq
  have hc_zero : c = 0 := by ext i; fin_cases i; exact hc0
  exact hc_ne hc_zero

/-- Boundary sharpness witness in $\mathbb{R}^1$: when $D = \mathbb{R}^1$ is improper, the
Minkowski ball-inflation identity $\mathrm{sd}(C + \overline{B}(0, r), D) = \mathrm{sd}(C, D) - r$
fails for $C = \{0\}$, $D = \mathbb{R}^1$, and $r = 1$. -/
theorem counterexample_sd_ball_euclideanFinOne :
    let C : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let D : Set (EuclideanSpace ℝ (Fin 1)) := univ
    IsCompact C ∧ Convex ℝ C ∧ C.Nonempty ∧ IsClosed D ∧ Convex ℝ D ∧
      (interior D).Nonempty ∧
      signedDist (C + Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) D ≠
        signedDist C D - 1 := by
  intro C D
  refine ⟨isCompact_singleton, convex_singleton 0, singleton_nonempty 0, isClosed_univ,
    convex_univ, by simp [D], ?_⟩
  have hsd_univ : ∀ S : Set (EuclideanSpace ℝ (Fin 1)), S.Nonempty → signedDist S D = 0 := by
    intro S hSne; obtain ⟨s₀, hs₀⟩ := hSne
    have h0 : setDist S D = 0 := setDist_eq_zero_of_inter_nonempty ⟨s₀, hs₀, mem_univ _⟩
    have hdiff : D - S = univ := by
      ext x; simp only [D, Set.mem_sub, mem_univ, iff_true]
      exact ⟨x + s₀, trivial, s₀, hs₀, add_sub_cancel_right x s₀⟩
    have hpd : penetrationDepth S D = 0 := by
      rw [penetrationDepth_def, hdiff, interior_univ, compl_univ, image_empty]
      exact Real.sInf_empty
    rw [signedDist_def, h0, hpd, sub_zero]
  have hC_sd : signedDist C D = 0 := hsd_univ C (singleton_nonempty 0)
  have hCr_sd : signedDist (C + Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) D = 0 :=
    hsd_univ _ ((singleton_nonempty 0).add (Metric.nonempty_closedBall.mpr zero_le_one))
  rw [hCr_sd, hC_sd]; norm_num

end Separation

end Convex
