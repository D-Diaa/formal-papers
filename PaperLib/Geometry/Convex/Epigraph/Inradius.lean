module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Inradius, Circumradius, Eccentricity, Local Hausdorff Convergence, and Convex Lipschitz Bounds

This module develops metric and convex-geometric foundations for blow-up analysis of bounded open
sets and convex functions in real normed spaces:

- **Inradius, circumradius, and eccentricity** (`Convex.inradius`, `Convex.circumradius`,
  `Convex.eccentricity`) for subsets of a pseudometric space, with isometry, translation, and
  positive-scaling laws, diameter bounds, attainment of an inscribed inradius ball in proper
  nontrivial normed spaces, and the exact dilation–translation sandwiching lemma normalizing a
  bounded open domain of bounded eccentricity between `Metric.ball 0 (Rbar / θbar)` and
  `Metric.ball 0 (2 * Rbar)`.
- **Local Hausdorff convergence** (`Convex.LocalHausdorffTendsto`) defined via
  `Metric.hausdorffEDist` on intersections with every open ball meeting the limit (avoiding the
  Mathlib totalized default `Metric.hausdorffDist ∅ s = 0`), with equivalence to eventual
  nonemptiness plus real `Metric.hausdorffDist` convergence, closure invariance, and stability under
  linear isometry perturbations converging to the identity in operator norm.
- **Quantitative Lipschitz regularity** (`Convex.lipschitzOnWith_ball_half_of_convexOn`): a convex
  real-valued function on `Metric.ball 0 R` with oscillation at most `M` is
  `(2 * M / R)`-Lipschitz on `Metric.ball 0 (R / 2)`.

## Main declarations

- `Convex.inradius`, `Convex.circumradius`, `Convex.eccentricity`
- `Convex.exists_ball_subset_inradius`, `Convex.exists_rescaled_ball_subset_and_subset_ball`
- `Convex.LocalHausdorffTendsto`, `Convex.localHausdorffTendsto_iff_hausdorffDist`
- `Convex.localHausdorffTendsto_closure_iff`
- `Convex.localHausdorffTendsto_of_linearIsometryEquiv_tendsto_one`
- `Convex.lipschitzOnWith_ball_half_of_convexOn`
-/

@[expose] public section

open Filter Metric Set
open scoped NNReal Pointwise Topology

namespace Convex

/-! ### Inradius, Circumradius, and Eccentricity -/

section PseudoMetric

variable {E : Type*} [PseudoMetricSpace E]

/-- The **inradius** of a set `Ω` in a pseudometric space is the supremum of radii `r > 0` of open
balls centered at a point of `Ω` and contained in `Ω`. -/
noncomputable def inradius (Ω : Set E) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ ∃ x ∈ Ω, Metric.ball x r ⊆ Ω}

/-- The **circumradius** of a set `Ω` in a pseudometric space is the infimum of radii `R > 0` of
open balls centered at a point of `Ω` and containing `Ω`. -/
noncomputable def circumradius (Ω : Set E) : ℝ :=
  sInf {R : ℝ | 0 < R ∧ ∃ x ∈ Ω, Ω ⊆ Metric.ball x R}

/-- The **eccentricity** of a set `Ω` in a pseudometric space is
`circumradius Ω / inradius Ω`. -/
noncomputable def eccentricity (Ω : Set E) : ℝ :=
  circumradius Ω / inradius Ω

theorem inradius_def (Ω : Set E) :
    inradius Ω = sSup {r : ℝ | 0 < r ∧ ∃ x ∈ Ω, Metric.ball x r ⊆ Ω} := rfl

theorem circumradius_def (Ω : Set E) :
    circumradius Ω = sInf {R : ℝ | 0 < R ∧ ∃ x ∈ Ω, Ω ⊆ Metric.ball x R} := rfl

theorem eccentricity_def (Ω : Set E) :
    eccentricity Ω = circumradius Ω / inradius Ω := rfl

/-- The inradius of any set is nonnegative. -/
theorem inradius_nonneg (Ω : Set E) : 0 ≤ inradius Ω :=
  Real.sSup_nonneg fun _ hr ↦ hr.1.le

/-- The circumradius of any set is nonnegative. -/
theorem circumradius_nonneg (Ω : Set E) : 0 ≤ circumradius Ω :=
  Real.sInf_nonneg fun _ hR ↦ hR.1.le

/-- The eccentricity of any set is nonnegative. -/
theorem eccentricity_nonneg (Ω : Set E) : 0 ≤ eccentricity Ω :=
  div_nonneg (circumradius_nonneg Ω) (inradius_nonneg Ω)

/-- Bijective isometries preserve `inradius`. -/
theorem inradius_image_of_isometry {F : Type*} [PseudoMetricSpace F] {f : E → F}
    (hf : Isometry f) (hbij : Function.Bijective f) (Ω : Set E) :
    inradius (f '' Ω) = inradius Ω := by
  simp only [inradius_def]; congr 1; ext r; constructor
  · rintro ⟨hr, _, ⟨x, hx, rfl⟩, hsub⟩
    refine ⟨hr, x, hx, fun y hy ↦ ?_⟩
    rcases hsub (by rw [Metric.mem_ball, hf.dist_eq]; exact hy) with ⟨z, hz, hzf⟩
    exact hbij.1 hzf ▸ hz
  · rintro ⟨hr, x, hx, hsub⟩
    refine ⟨hr, f x, ⟨x, hx, rfl⟩, fun y hy ↦ ?_⟩
    rcases hbij.2 y with ⟨z, rfl⟩
    exact ⟨z, hsub (by rw [Metric.mem_ball, hf.dist_eq] at hy; exact hy), rfl⟩

/-- Isometries preserve `circumradius`. -/
theorem circumradius_image_of_isometry {F : Type*} [PseudoMetricSpace F] {f : E → F}
    (hf : Isometry f) (Ω : Set E) : circumradius (f '' Ω) = circumradius Ω := by
  simp only [circumradius_def]; congr 1; ext R; constructor
  · rintro ⟨hR, _, ⟨x, hx, rfl⟩, hsub⟩
    exact ⟨hR, x, hx, fun y hy ↦ by
      have hfy : f y ∈ Metric.ball (f x) R := hsub ⟨y, hy, rfl⟩
      rwa [Metric.mem_ball, hf.dist_eq] at hfy⟩
  · rintro ⟨hR, x, hx, hsub⟩
    refine ⟨hR, f x, ⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩; rw [Metric.mem_ball, hf.dist_eq]; exact hsub hy

/-- Bijective isometries preserve `eccentricity`. -/
theorem eccentricity_image_of_isometry {F : Type*} [PseudoMetricSpace F] {f : E → F}
    (hf : Isometry f) (hbij : Function.Bijective f) (Ω : Set E) :
    eccentricity (f '' Ω) = eccentricity Ω := by
  rw [eccentricity_def, eccentricity_def, inradius_image_of_isometry hf hbij,
    circumradius_image_of_isometry hf]

/-- The diameter of a nonempty bounded set is at most twice its circumradius. -/
theorem diam_le_two_mul_circumradius {Ω : Set E} (hne : Ω.Nonempty)
    (hbdd : Bornology.IsBounded Ω) : Metric.diam Ω ≤ 2 * circumradius Ω := by
  rcases hne with ⟨x₀, hx₀⟩
  have hS : {R : ℝ | 0 < R ∧ ∃ x ∈ Ω, Ω ⊆ Metric.ball x R}.Nonempty :=
    ⟨Metric.diam Ω + 1, by linarith [Metric.diam_nonneg (s := Ω)], x₀, hx₀, fun y hy ↦ by
      rw [Metric.mem_ball]; linarith [Metric.dist_le_diam_of_mem hbdd hy hx₀]⟩
  have hle : Metric.diam Ω / 2 ≤ circumradius Ω := by
    refine le_csInf hS fun R ⟨hR, x, _, hsub⟩ ↦ ?_
    have hd : Metric.diam Ω ≤ 2 * R := Metric.diam_le_of_forall_dist_le (by linarith)
      fun y hy z hz ↦ by
        have hyx : dist y x < R := hsub hy
        have hzx : dist z x < R := hsub hz
        linarith [dist_triangle_right y z x]
    linarith
  linarith

/-- The circumradius of a nonempty bounded set is at most its diameter. -/
theorem circumradius_le_diam {Ω : Set E} (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) :
    circumradius Ω ≤ Metric.diam Ω := by
  rcases hne with ⟨x, hx⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ csInf_le ⟨0, fun _ hR ↦ hR.1.le⟩ ?_
  exact ⟨by linarith [Metric.diam_nonneg (s := Ω)], x, hx, fun y hy ↦ by
    rw [Metric.mem_ball]; linarith [Metric.dist_le_diam_of_mem hbdd hy hx]⟩

end PseudoMetric

section NormedAddCommGroup

variable {E : Type*} [NormedAddCommGroup E]

@[simp, grind =]
theorem inradius_vadd (a : E) (Ω : Set E) : inradius (a +ᵥ Ω) = inradius Ω := by
  have h : a +ᵥ Ω = (a + ·) '' Ω := rfl
  rw [h]; exact inradius_image_of_isometry (isometry_add_left a)
    ⟨add_right_injective a, add_left_surjective a⟩ Ω

@[simp, grind =]
theorem circumradius_vadd (a : E) (Ω : Set E) : circumradius (a +ᵥ Ω) = circumradius Ω := by
  have h : a +ᵥ Ω = (a + ·) '' Ω := rfl
  rw [h]; exact circumradius_image_of_isometry (isometry_add_left a) Ω

@[simp, grind =]
theorem eccentricity_vadd (a : E) (Ω : Set E) : eccentricity (a +ᵥ Ω) = eccentricity Ω := by
  rw [eccentricity_def, eccentricity_def, circumradius_vadd, inradius_vadd]

end NormedAddCommGroup

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive scaling multiplies `inradius` by the scale factor. -/
theorem inradius_smul {c : ℝ} (hc : 0 < c) (Ω : Set E) :
    inradius (c • Ω) = c * inradius Ω := by
  have hset : {r : ℝ | 0 < r ∧ ∃ x ∈ c • Ω, Metric.ball x r ⊆ c • Ω} =
      c • {r : ℝ | 0 < r ∧ ∃ x ∈ Ω, Metric.ball x r ⊆ Ω} := by
    ext r; constructor
    · rintro ⟨hr, _, ⟨x, hx, rfl⟩, hsub⟩
      refine ⟨c⁻¹ * r, ⟨by positivity, x, hx, fun y hy ↦ ?_⟩, mul_inv_cancel_left₀ hc.ne' r⟩
      have hcy : c • y ∈ Metric.ball (c • x) r := by
        rw [Metric.mem_ball, dist_smul₀, Real.norm_of_nonneg hc.le]
        rw [Metric.mem_ball] at hy
        calc c * dist y x < c * (c⁻¹ * r) := mul_lt_mul_of_pos_left hy hc
          _ = r := mul_inv_cancel_left₀ hc.ne' r
      rcases hsub hcy with ⟨z, hz, hzc⟩; exact (smul_right_inj hc.ne').mp hzc ▸ hz
    · rintro ⟨s, ⟨hs, x, hx, hsub⟩, rfl⟩
      refine ⟨by positivity, c • x, ⟨x, hx, rfl⟩, fun y hy ↦
        ⟨c⁻¹ • y, hsub ?_, smul_inv_smul₀ hc.ne' y⟩⟩
      rw [Metric.mem_ball] at hy ⊢
      have h : dist (c⁻¹ • y) x = c⁻¹ * dist y (c • x) := by
        calc dist (c⁻¹ • y) x = dist (c⁻¹ • y) (c⁻¹ • (c • x)) := by
              rw [inv_smul_smul₀ hc.ne']
          _ = c⁻¹ * dist y (c • x) := by
              rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
      rw [h]
      calc c⁻¹ * dist y (c • x) < c⁻¹ * (c * s) :=
            mul_lt_mul_of_pos_left hy (inv_pos.mpr hc)
        _ = s := inv_mul_cancel_left₀ hc.ne' s
  rw [inradius_def, inradius_def, hset, Real.sSup_smul_of_nonneg hc.le, smul_eq_mul]

/-- Positive scaling multiplies `circumradius` by the scale factor. -/
theorem circumradius_smul {c : ℝ} (hc : 0 < c) (Ω : Set E) :
    circumradius (c • Ω) = c * circumradius Ω := by
  have hset : {R : ℝ | 0 < R ∧ ∃ x ∈ c • Ω, c • Ω ⊆ Metric.ball x R} =
      c • {R : ℝ | 0 < R ∧ ∃ x ∈ Ω, Ω ⊆ Metric.ball x R} := by
    ext R; constructor
    · rintro ⟨hR, _, ⟨x, hx, rfl⟩, hsub⟩
      refine ⟨c⁻¹ * R, ⟨by positivity, x, hx, fun y hy ↦ ?_⟩, mul_inv_cancel_left₀ hc.ne' R⟩
      have hcy : dist (c • y) (c • x) < R := hsub ⟨y, hy, rfl⟩
      rw [dist_smul₀, Real.norm_of_nonneg hc.le] at hcy
      rw [Metric.mem_ball]
      calc dist y x = c⁻¹ * (c * dist y x) := (inv_mul_cancel_left₀ hc.ne' _).symm
        _ < c⁻¹ * R := mul_lt_mul_of_pos_left hcy (inv_pos.mpr hc)
    · rintro ⟨S, ⟨hS, x, hx, hsub⟩, rfl⟩
      refine ⟨by positivity, c • x, ⟨x, hx, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩; rw [Metric.mem_ball, dist_smul₀, Real.norm_of_nonneg hc.le]
      exact mul_lt_mul_of_pos_left (hsub hy) hc
  rw [circumradius_def, circumradius_def, hset, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]

/-- Positive scaling preserves `eccentricity`. -/
theorem eccentricity_smul {c : ℝ} (hc : 0 < c) (Ω : Set E) :
    eccentricity (c • Ω) = eccentricity Ω := by
  rw [eccentricity_def, eccentricity_def, circumradius_smul hc, inradius_smul hc,
    mul_div_mul_left _ _ hc.ne']

/-- Twice the radius of any open ball contained in a bounded set is at most its diameter. -/
theorem two_mul_le_diam_of_ball_subset [Nontrivial E] {Ω : Set E}
    (hbdd : Bornology.IsBounded Ω) {x : E} {r : ℝ} (hsub : Metric.ball x r ⊆ Ω) :
    2 * r ≤ Metric.diam Ω := by
  obtain ⟨u, hu⟩ := exists_norm_eq (E := E) zero_le_one
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases ht : r - ε / 2 ≤ 0
  · linarith [Metric.diam_nonneg (s := Ω)]
  · push Not at ht
    have h1 : x + (r - ε / 2) • u ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_of_nonneg ht.le]; linarith
    have h2 : x - (r - ε / 2) • u ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu, mul_one,
        Real.norm_of_nonneg ht.le]; linarith
    have hd := Metric.dist_le_diam_of_mem hbdd (hsub h1) (hsub h2)
    have hdist : dist (x + (r - ε / 2) • u) (x - (r - ε / 2) • u) = 2 * r - ε := by
      rw [dist_eq_norm, show (x + (r - ε / 2) • u) - (x - (r - ε / 2) • u) = (2 * r - ε) • u by
        rw [show (2 * r - ε) = (r - ε / 2) + (r - ε / 2) by ring, add_smul]; abel,
        norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith

/-- Twice the inradius of a bounded set in a nontrivial real normed space is at most its
diameter. -/
theorem two_mul_inradius_le_diam [Nontrivial E] {Ω : Set E} (hbdd : Bornology.IsBounded Ω) :
    2 * inradius Ω ≤ Metric.diam Ω := by
  rcases Set.eq_empty_or_nonempty
      {r : ℝ | 0 < r ∧ ∃ x ∈ Ω, Metric.ball x r ⊆ Ω} with h | h
  · rw [inradius_def, h, Real.sSup_empty, mul_zero]; exact Metric.diam_nonneg
  · have hle : inradius Ω ≤ Metric.diam Ω / 2 := csSup_le h fun r ⟨_, _, _, hsub⟩ ↦ by
      linarith [two_mul_le_diam_of_ball_subset hbdd hsub]
    linarith

/-- The inradius of a nonempty bounded open set in a nontrivial real normed space is positive. -/
theorem inradius_pos_of_isOpen [Nontrivial E] {Ω : Set E} (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) : 0 < inradius Ω := by
  rcases hne with ⟨x, hx⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen x hx
  have hbddA : BddAbove {r : ℝ | 0 < r ∧ ∃ x ∈ Ω, Metric.ball x r ⊆ Ω} :=
    ⟨Metric.diam Ω / 2, fun s ⟨_, _, _, hssub⟩ ↦ by
      linarith [two_mul_le_diam_of_ball_subset hbdd hssub]⟩
  exact lt_of_lt_of_le hr (le_csSup hbddA ⟨hr, x, hx, hsub⟩)

/-- For a nonempty bounded set in a nontrivial real normed space,
`inradius Ω ≤ circumradius Ω`. -/
theorem inradius_le_circumradius [Nontrivial E] {Ω : Set E} (hne : Ω.Nonempty)
    (hbdd : Bornology.IsBounded Ω) : inradius Ω ≤ circumradius Ω := by
  linarith [two_mul_inradius_le_diam hbdd, diam_le_two_mul_circumradius hne hbdd]

/-- For a nonempty bounded open set in a nontrivial real normed space, `0 < circumradius Ω`. -/
theorem circumradius_pos_of_isOpen [Nontrivial E] {Ω : Set E} (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) : 0 < circumradius Ω :=
  lt_of_lt_of_le (inradius_pos_of_isOpen hopen hne hbdd) (inradius_le_circumradius hne hbdd)

/-- For a nonempty bounded open set in a nontrivial real normed space, `1 ≤ eccentricity Ω`. -/
theorem one_le_eccentricity [Nontrivial E] {Ω : Set E} (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) : 1 ≤ eccentricity Ω := by
  rw [eccentricity_def, one_le_div (inradius_pos_of_isOpen hopen hne hbdd)]
  exact inradius_le_circumradius hne hbdd

/-- In a proper nontrivial real normed space, every nonempty bounded open set contains an open
ball whose radius equals its inradius. -/
theorem exists_ball_subset_inradius [Nontrivial E] [ProperSpace E] {Ω : Set E} (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) :
    ∃ x₀ ∈ Ω, Metric.ball x₀ (inradius Ω) ⊆ Ω := by
  have hr₀ : 0 < inradius Ω := inradius_pos_of_isOpen hopen hne hbdd
  have hS : {r : ℝ | 0 < r ∧ ∃ x ∈ Ω, Metric.ball x r ⊆ Ω}.Nonempty := by
    rcases hne with ⟨x, hx⟩; obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen x hx
    exact ⟨r, hr, x, hx, hsub⟩
  have hseq : ∀ n : ℕ, ∃ r x,
      inradius Ω - 1 / (n + 1 : ℝ) < r ∧ x ∈ Ω ∧ Metric.ball x r ⊆ Ω := fun n ↦ by
    obtain ⟨r, ⟨_, x, hx, hsub⟩, hrlt⟩ := exists_lt_of_lt_csSup hS
      (sub_lt_self (inradius Ω) (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)))
    exact ⟨r, x, hrlt, hx, hsub⟩
  choose r x hrl hx hsub using hseq
  obtain ⟨x₀, _, φ, hφ, hlim⟩ := (Metric.isCompact_of_isClosed_isBounded
    isClosed_closure hbdd.closure).tendsto_subseq fun n ↦ subset_closure (hx n)
  have hball : Metric.ball x₀ (inradius Ω) ⊆ Ω := fun y hy ↦ by
    rw [Metric.mem_ball] at hy
    set δ := inradius Ω - dist y x₀
    have hδ : 0 < δ := sub_pos.mpr hy
    have h1 := (tendsto_iff_dist_tendsto_zero.mp hlim).eventually
      (gt_mem_nhds (by positivity : 0 < δ / 2))
    have h2 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      hφ.tendsto_atTop).eventually (gt_mem_nhds (by positivity : 0 < δ / 2))
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    exact hsub (φ k) (by
      change dist y (x (φ k)) < r (φ k)
      have hhk1 : dist (x (φ k)) x₀ < δ / 2 := hk1
      have hhk2 : 1 / ((φ k : ℝ) + 1) < δ / 2 := hk2
      linarith [dist_triangle_right y (x (φ k)) x₀, hrl (φ k)])
  exact ⟨x₀, hball (Metric.mem_ball_self hr₀), hball⟩

/-- In a bounded open subset of a nontrivial real normed space, distances between points are
strictly less than the diameter. -/
private theorem dist_lt_diam_of_isOpen [Nontrivial E] {Ω : Set E} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    dist y x < Metric.diam Ω := by
  by_cases hyx : y = x
  · subst hyx; rw [dist_self]
    linarith [inradius_pos_of_isOpen hopen ⟨y, hy⟩ hbdd, two_mul_inradius_le_diam hbdd]
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen y hy
    have hnorm : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    set u := ‖y - x‖⁻¹ • (y - x)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
    set y' := y + (ε / 2) • u
    have hy' : y' ∈ Ω := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_of_nonneg (by positivity)]; linarith
    have hd := Metric.dist_le_diam_of_mem hbdd hy' hx
    have hdist : dist y' x = dist y x + ε / 2 := by
      rw [dist_eq_norm, dist_eq_norm]
      have hvec : y' - x = (‖y - x‖ + ε / 2) • u := by
        calc y + (ε / 2) • (‖y - x‖⁻¹ • (y - x)) - x
            = (y - x) + (ε / 2 * ‖y - x‖⁻¹) • (y - x) := by rw [smul_smul]; abel
          _ = (1 + ε / 2 * ‖y - x‖⁻¹) • (y - x) := by rw [add_smul, one_smul]
          _ = ((‖y - x‖ + ε / 2) * ‖y - x‖⁻¹) • (y - x) := by
              congr 1; field_simp [hnorm.ne']
          _ = (‖y - x‖ + ε / 2) • u := by rw [smul_smul]
      rw [hvec, norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith

/-- **Exact dilation–translation sandwiching lemma**: if `Ω` is a nonempty bounded open set in a
proper nontrivial real normed space with `2 * Rbar ≤ Metric.diam Ω` (`0 < Rbar`) and
`eccentricity Ω ≤ θbar` (`0 < θbar`), then setting `α := 2 * Rbar / Metric.diam Ω` (`0 < α ≤ 1`),
there exists `x₀ ∈ Ω` such that `Ω' := (fun y ↦ α • (y - x₀)) '' Ω` satisfies
`Metric.ball 0 (Rbar / θbar) ⊆ Ω' ∧ Ω' ⊆ Metric.ball 0 (2 * Rbar)`. -/
theorem exists_rescaled_ball_subset_and_subset_ball [Nontrivial E] [ProperSpace E]
    {Ω : Set E} (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    {Rbar θbar : ℝ} (hRbar : 0 < Rbar) (hθbar : 0 < θbar)
    (hdiam : 2 * Rbar ≤ Metric.diam Ω) (hecc : eccentricity Ω ≤ θbar) :
    let α := 2 * Rbar / Metric.diam Ω
    0 < α ∧ α ≤ 1 ∧ ∃ x₀ ∈ Ω,
      Metric.ball 0 (Rbar / θbar) ⊆ (fun y ↦ α • (y - x₀)) '' Ω ∧
      (fun y ↦ α • (y - x₀)) '' Ω ⊆ Metric.ball 0 (2 * Rbar) := by
  intro α
  have hdiam_pos : 0 < Metric.diam Ω := by linarith
  have hα_pos : 0 < α := div_pos (by positivity) hdiam_pos
  have hα_le : α ≤ 1 := (div_le_one hdiam_pos).mpr hdiam
  obtain ⟨x₀, hx₀, hball_in⟩ := exists_ball_subset_inradius hopen hne hbdd
  refine ⟨hα_pos, hα_le, x₀, hx₀, ?_, ?_⟩
  · have hcirc : Metric.diam Ω / 2 ≤ circumradius Ω := by
      linarith [diam_le_two_mul_circumradius hne hbdd]
    have hinr_pos : 0 < inradius Ω := inradius_pos_of_isOpen hopen hne hbdd
    have hinr_ge : Metric.diam Ω / (2 * θbar) ≤ inradius Ω := by
      rw [eccentricity_def, div_le_iff₀ hinr_pos] at hecc
      rw [div_le_iff₀ (by positivity)]; nlinarith
    intro z hz; rw [Metric.mem_ball, dist_zero_right] at hz
    refine ⟨x₀ + α⁻¹ • z, hball_in ?_, by simp [smul_smul, mul_inv_cancel₀ hα_pos.ne']⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le)]
    calc α⁻¹ * ‖z‖ < α⁻¹ * (Rbar / θbar) :=
          mul_lt_mul_of_pos_left hz (inv_pos.mpr hα_pos)
      _ = Metric.diam Ω / (2 * θbar) := by simp only [α]; field_simp
      _ ≤ inradius Ω := hinr_ge
  · rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hα_pos.le]
    have hlt : ‖y - x₀‖ < Metric.diam Ω := by
      simpa [dist_eq_norm] using dist_lt_diam_of_isOpen hopen hbdd hx₀ hy
    calc α * ‖y - x₀‖ < α * Metric.diam Ω := mul_lt_mul_of_pos_left hlt hα_pos
      _ = 2 * Rbar := div_mul_cancel₀ _ hdiam_pos.ne'

end NormedSpace

/-! ### Local Hausdorff Convergence -/

section LocalHausdorff

variable {E : Type*} [PseudoMetricSpace E]

/-- A sequence of sets `K : ℕ → Set E` converges **locally in the Hausdorff sense** to
`H : Set E` if for every open ball `Metric.ball x r` (`0 < r`) meeting `H`, the extended Hausdorff
distance between `K n ∩ Metric.ball x r` and `H ∩ Metric.ball x r` tends to `0`. -/
def LocalHausdorffTendsto (K : ℕ → Set E) (H : Set E) : Prop :=
  ∀ (x : E) (r : ℝ), 0 < r → (Metric.ball x r ∩ H).Nonempty →
    Tendsto
      (fun n ↦ Metric.hausdorffEDist (K n ∩ Metric.ball x r) (H ∩ Metric.ball x r))
      atTop (𝓝 0)

theorem localHausdorffTendsto_def (K : ℕ → Set E) (H : Set E) :
    LocalHausdorffTendsto K H ↔
      ∀ (x : E) (r : ℝ), 0 < r → (Metric.ball x r ∩ H).Nonempty →
        Tendsto
          (fun n ↦ Metric.hausdorffEDist (K n ∩ Metric.ball x r) (H ∩ Metric.ball x r))
          atTop (𝓝 0) := Iff.rfl

/-- Characterization of `LocalHausdorffTendsto` in terms of eventual nonemptiness on every ball
meeting `H` together with convergence of the real-valued `Metric.hausdorffDist` to `0`. -/
theorem localHausdorffTendsto_iff_hausdorffDist {K : ℕ → Set E} {H : Set E} :
    LocalHausdorffTendsto K H ↔
      ∀ (x : E) (r : ℝ), 0 < r → (Metric.ball x r ∩ H).Nonempty →
        (∀ᶠ n in atTop, (K n ∩ Metric.ball x r).Nonempty) ∧
        Tendsto
          (fun n ↦ Metric.hausdorffDist (K n ∩ Metric.ball x r) (H ∩ Metric.ball x r))
          atTop (𝓝 0) := by
  constructor
  · intro h x r hr hne
    have ht := h x r hr hne
    have hHne : (H ∩ Metric.ball x r).Nonempty := by simpa [inter_comm] using hne
    refine ⟨?_, ?_⟩
    · filter_upwards [ht.eventually (Iio_mem_nhds ENNReal.zero_lt_top)] with n hn
      exact Metric.nonempty_of_hausdorffEDist_ne_top hHne
        (by rw [Metric.hausdorffEDist_comm]; exact hn.ne)
    · have hcomp : Tendsto
          (fun n ↦ (Metric.hausdorffEDist (K n ∩ Metric.ball x r) (H ∩ Metric.ball x r)).toReal)
          atTop (𝓝 (0 : ENNReal).toReal) :=
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
      rw [ENNReal.toReal_zero] at hcomp; exact hcomp
  · intro h x r hr hne
    obtain ⟨hev, hdist⟩ := h x r hr hne
    have hHne : (H ∩ Metric.ball x r).Nonempty := by simpa [inter_comm] using hne
    have hofReal : Tendsto
        (fun n ↦ ENNReal.ofReal
          (Metric.hausdorffDist (K n ∩ Metric.ball x r) (H ∩ Metric.ball x r)))
        atTop (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdist
    rw [ENNReal.ofReal_zero] at hofReal
    refine hofReal.congr' ?_
    filter_upwards [hev] with n hn
    exact ENNReal.ofReal_toReal (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hn hHne
      (Metric.isBounded_ball.subset inter_subset_right)
      (Metric.isBounded_ball.subset inter_subset_right))

/-- Under `LocalHausdorffTendsto K H`, every open ball meeting `H` eventually meets `K n`. -/
theorem LocalHausdorffTendsto.eventually_nonempty {K : ℕ → Set E} {H : Set E}
    (h : LocalHausdorffTendsto K H) {x : E} {r : ℝ} (hr : 0 < r)
    (hne : (Metric.ball x r ∩ H).Nonempty) :
    ∀ᶠ n in atTop, (K n ∩ Metric.ball x r).Nonempty :=
  ((localHausdorffTendsto_iff_hausdorffDist.mp h) x r hr hne).1

/-- Under `LocalHausdorffTendsto K H`, the real Hausdorff distance on every open ball meeting `H`
converges to `0`. -/
theorem LocalHausdorffTendsto.tendsto_hausdorffDist {K : ℕ → Set E} {H : Set E}
    (h : LocalHausdorffTendsto K H) {x : E} {r : ℝ} (hr : 0 < r)
    (hne : (Metric.ball x r ∩ H).Nonempty) :
    Tendsto
      (fun n ↦ Metric.hausdorffDist (K n ∩ Metric.ball x r) (H ∩ Metric.ball x r))
      atTop (𝓝 0) :=
  ((localHausdorffTendsto_iff_hausdorffDist.mp h) x r hr hne).2

/-- Subsequences preserve `LocalHausdorffTendsto`. -/
theorem LocalHausdorffTendsto.comp {K : ℕ → Set E} {H : Set E}
    (h : LocalHausdorffTendsto K H) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    LocalHausdorffTendsto (K ∘ φ) H :=
  fun x r hr hne ↦ (h x r hr hne).comp hφ

@[simp]
theorem localHausdorffTendsto_const (H : Set E) : LocalHausdorffTendsto (fun _ ↦ H) H := by
  intro x r _ _; simp only [Metric.hausdorffEDist_self, tendsto_const_nhds]

/-- If every open ball is eventually contained in `K n`, then `K` converges locally in the
Hausdorff sense to `Set.univ`. -/
theorem localHausdorffTendsto_univ_of_eventually_ball_subset {K : ℕ → Set E}
    (h : ∀ (x : E) (r : ℝ), 0 < r → ∀ᶠ n in atTop, Metric.ball x r ⊆ K n) :
    LocalHausdorffTendsto K Set.univ := fun x r hr _ ↦ by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h x r hr] with n hn
  rw [inter_eq_right.mpr hn, univ_inter, Metric.hausdorffEDist_self]

/-- Intersecting a set or its closure with an open set produces sets at extended Hausdorff distance
zero. -/
theorem hausdorffEDist_closure_inter_isOpen {s U : Set E} (hU : IsOpen U) :
    Metric.hausdorffEDist (closure s ∩ U) (s ∩ U) = 0 := by
  rw [Metric.hausdorffEDist_zero_iff_closure_eq_closure]
  refine subset_antisymm ?_ (closure_mono (inter_subset_inter_left U subset_closure))
  exact closure_minimal (by rw [inter_comm, inter_comm s U]; exact hU.inter_closure)
    isClosed_closure

private theorem hausdorffEDist_eq_of_zero {A B C : Set E} (h : Metric.hausdorffEDist B C = 0) :
    Metric.hausdorffEDist A B = Metric.hausdorffEDist A C := by
  have hcb : Metric.hausdorffEDist C B = 0 := by rwa [Metric.hausdorffEDist_comm]
  refine le_antisymm
    (calc Metric.hausdorffEDist A B ≤ Metric.hausdorffEDist A C + Metric.hausdorffEDist C B :=
            Metric.hausdorffEDist_triangle
        _ = Metric.hausdorffEDist A C := by rw [hcb, add_zero])
    (calc Metric.hausdorffEDist A C ≤ Metric.hausdorffEDist A B + Metric.hausdorffEDist B C :=
            Metric.hausdorffEDist_triangle
        _ = Metric.hausdorffEDist A B := by rw [h, add_zero])

@[simp, grind =]
theorem localHausdorffTendsto_closure_right_iff {K : ℕ → Set E} {H : Set E} :
    LocalHausdorffTendsto K (closure H) ↔ LocalHausdorffTendsto K H := by
  have hEq (n : ℕ) (x : E) (r : ℝ) :
      Metric.hausdorffEDist (K n ∩ Metric.ball x r) (closure H ∩ Metric.ball x r) =
        Metric.hausdorffEDist (K n ∩ Metric.ball x r) (H ∩ Metric.ball x r) :=
    hausdorffEDist_eq_of_zero (hausdorffEDist_closure_inter_isOpen Metric.isOpen_ball)
  constructor <;> intro h x r hr hne
  · simpa only [hEq] using h x r hr (hne.mono (inter_subset_inter_right _ subset_closure))
  · rcases hne with ⟨y, hyB, hyH⟩
    obtain ⟨z, hzB, hzH⟩ := mem_closure_iff_nhds.mp hyH _ (Metric.isOpen_ball.mem_nhds hyB)
    simpa only [hEq] using h x r hr ⟨z, hzB, hzH⟩

/-- Replacing `K n` by `closure (K n)` preserves `LocalHausdorffTendsto`. -/
theorem localHausdorffTendsto_closure_left_iff {K : ℕ → Set E} {H : Set E} :
    LocalHausdorffTendsto (fun n ↦ closure (K n)) H ↔ LocalHausdorffTendsto K H := by
  have hEq (n : ℕ) (x : E) (r : ℝ) :
      Metric.hausdorffEDist (closure (K n) ∩ Metric.ball x r) (H ∩ Metric.ball x r) =
        Metric.hausdorffEDist (K n ∩ Metric.ball x r) (H ∩ Metric.ball x r) := by
    rw [Metric.hausdorffEDist_comm, hausdorffEDist_eq_of_zero
        (hausdorffEDist_closure_inter_isOpen (s := K n) Metric.isOpen_ball),
      Metric.hausdorffEDist_comm]
  simp only [LocalHausdorffTendsto, hEq]

/-- Local Hausdorff convergence is invariant under taking closures of both the approximating sets
and the limit. -/
theorem localHausdorffTendsto_closure_iff {K : ℕ → Set E} {H : Set E} :
    LocalHausdorffTendsto (fun n ↦ closure (K n)) (closure H) ↔ LocalHausdorffTendsto K H := by
  rw [localHausdorffTendsto_closure_left_iff, localHausdorffTendsto_closure_right_iff]

end LocalHausdorff

section LinearIsometryPerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_pos_ofReal_le {ε_e : ENNReal} (hε_e : 0 < ε_e) :
    ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ ε_e := by
  by_cases htop : ε_e = ⊤
  · exact ⟨1, one_pos, by simp [htop]⟩
  · exact ⟨ε_e.toReal, ENNReal.toReal_pos hε_e.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩

private theorem dist_convex_comb_lt {x₀ y p : E} {R r d₀ t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hy : dist y x₀ < R) (hp : dist p x₀ ≤ r - d₀) :
    dist ((1 - t) • y + t • p) x₀ < (1 - t) * R + t * (r - d₀) := by
  rw [dist_eq_norm] at hy hp ⊢
  rw [show (1 - t) • y + t • p - x₀ = (1 - t) • (y - x₀) + t • (p - x₀) by
    simp only [smul_sub]; module]
  calc ‖(1 - t) • (y - x₀) + t • (p - x₀)‖
      ≤ ‖(1 - t) • (y - x₀)‖ + ‖t • (p - x₀)‖ := norm_add_le _ _
    _ = (1 - t) * ‖y - x₀‖ + t * ‖p - x₀‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0.le]
    _ < (1 - t) * R + t * (r - d₀) := add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left hy (by linarith)) (mul_le_mul_of_nonneg_left hp ht0.le)

private theorem dist_self_convex_comb {y p : E} {t : ℝ} (ht : 0 ≤ t) :
    dist y ((1 - t) • y + t • p) = t * dist y p := by
  rw [dist_eq_norm, dist_eq_norm, show y - ((1 - t) • y + t • p) = t • (y - p) by
    simp only [sub_smul, one_smul]; module, norm_smul, Real.norm_of_nonneg ht]

/-- Stability of local Hausdorff convergence to a convex limit under linear isometries converging
to the identity in operator norm. -/
theorem localHausdorffTendsto_of_linearIsometryEquiv_tendsto_one
    {O : ℕ → E ≃ₗᵢ[ℝ] E} {K : ℕ → Set E} {H : Set E} (hH : Convex ℝ H)
    (hO : Tendsto
      (fun n ↦ ‖(O n).toLinearIsometry.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖)
      atTop (𝓝 0))
    (hK : LocalHausdorffTendsto (fun n ↦ (O n) '' K n) H) :
    LocalHausdorffTendsto K H := by
  intro x₀ r hr ⟨p, hpB, hpH⟩
  rw [Metric.mem_ball] at hpB
  set d₀ := r - dist p x₀; have hd₀ : 0 < d₀ := sub_pos.mpr hpB
  rw [ENNReal.tendsto_nhds_zero]; intro ε_e hε_e
  obtain ⟨ε, hε_pos, hε_le⟩ := exists_pos_ofReal_le hε_e
  set t := min (1 / 2 : ℝ) (ε / (6 * (2 * r + 1)))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_mul : t * (2 * r + 1) < ε / 3 := by
    have hpos : (0 : ℝ) < 2 * r + 1 := by positivity
    calc t * (2 * r + 1) ≤ (ε / (6 * (2 * r + 1))) * (2 * r + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
      _ = ε / 6 := by field_simp
      _ < ε / 3 := by linarith
  set δ := min (t * d₀ / 2) (min (r / 2) (1 / 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ_td : δ ≤ t * d₀ / 2 := min_le_left _ _
  have hδ_r : δ ≤ r / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_1 : δ ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  set η := min δ (ε / 3); have hη_pos : 0 < η := lt_min hδ_pos (by positivity)
  have h1 := (hK x₀ (r - δ) (by linarith)
    ⟨p, by rw [Metric.mem_ball]; nlinarith, hpH⟩).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη_pos))
  have h2 := (hK x₀ (r + δ) (by linarith)
    ⟨p, by rw [Metric.mem_ball]; linarith, hpH⟩).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη_pos))
  have hM : 0 < ‖x₀‖ + r + 1 := by linarith [norm_nonneg x₀]
  filter_upwards [h1, h2, hO.eventually (gt_mem_nhds (div_pos hη_pos hM))] with n hn1 hn2 hn3
  have hO_move : ∀ u ∈ Metric.ball x₀ (r + 1), dist (O n u) u < η := fun u hu ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hu
    have hu_norm : ‖u‖ ≤ ‖x₀‖ + r + 1 := by linarith [norm_sub_norm_le u x₀]
    rw [dist_eq_norm]
    calc ‖O n u - u‖
        = ‖((O n).toLinearIsometry.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) u‖ := rfl
      _ ≤ ‖(O n).toLinearIsometry.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ * ‖u‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(O n).toLinearIsometry.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ *
            (‖x₀‖ + r + 1) := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)
      _ < (η / (‖x₀‖ + r + 1)) * (‖x₀‖ + r + 1) := mul_lt_mul_of_pos_right hn3 hM
      _ = η := div_mul_cancel₀ _ hM.ne'
  refine le_trans ?_ hε_le
  refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
  · rintro z ⟨hzK, hzB⟩
    have hzw : dist (O n z) z < η := hO_move z (Metric.ball_subset_ball (by linarith) hzB)
    have hwB2 : O n z ∈ O n '' K n ∩ Metric.ball x₀ (r + δ) := ⟨⟨z, hzK, rfl⟩, by
      rw [Metric.mem_ball] at hzB ⊢
      linarith [dist_triangle (O n z) z x₀, min_le_left δ (ε / 3)]⟩
    obtain ⟨y₁, ⟨hy₁H, hy₁B2⟩, hwy₁⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hwB2 hn2
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hη_pos] at hwy₁
    set y := (1 - t) • y₁ + t • p
    have hyB : y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball]
      have hlt := dist_convex_comb_lt ht_pos ht_lt1 (Metric.mem_ball.mp hy₁B2)
        (show dist p x₀ ≤ r - d₀ by rw [show r - d₀ = dist p x₀ by ring])
      nlinarith
    have hy₁y : dist y₁ y < ε / 3 := by
      rw [dist_self_convex_comb ht_pos.le]
      have hdist_y₁p : dist y₁ p < 2 * r + 1 := by
        rw [Metric.mem_ball] at hy₁B2; linarith [dist_triangle_right y₁ p x₀]
      exact (mul_lt_mul_of_pos_left hdist_y₁p ht_pos).trans ht_mul
    refine ⟨y, ⟨hH hy₁H hpH (by linarith) ht_pos.le (by ring), hyB⟩, ?_⟩
    rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
    have htri := dist_triangle z (O n z) y
    have htri2 := dist_triangle (O n z) y₁ y
    rw [dist_comm z (O n z)] at htri
    linarith [min_le_right δ (ε / 3)]
  · rintro y ⟨hyH, hyB⟩
    set y' := (1 - t) • y + t • p
    have hy'B1 : y' ∈ Metric.ball x₀ (r - δ) := by
      rw [Metric.mem_ball]
      have hlt := dist_convex_comb_lt ht_pos ht_lt1 (Metric.mem_ball.mp hyB)
        (show dist p x₀ ≤ r - d₀ by rw [show r - d₀ = dist p x₀ by ring])
      nlinarith
    have hyy' : dist y y' < ε / 3 := by
      rw [dist_self_convex_comb ht_pos.le]
      have hdist_yp : dist y p < 2 * r + 1 := by
        rw [Metric.mem_ball] at hyB; linarith [dist_triangle_right y p x₀]
      exact (mul_lt_mul_of_pos_left hdist_yp ht_pos).trans ht_mul
    have hn1' : Metric.hausdorffEDist (H ∩ Metric.ball x₀ (r - δ))
        (O n '' K n ∩ Metric.ball x₀ (r - δ)) < ENNReal.ofReal η := by
      rwa [Metric.hausdorffEDist_comm]
    have hy'H : y' ∈ H ∩ Metric.ball x₀ (r - δ) :=
      ⟨hH hyH hpH (by linarith) ht_pos.le (by ring), hy'B1⟩
    obtain ⟨w, ⟨⟨z, hzK, rfl⟩, hwB1⟩, hy'w⟩ :=
      Metric.exists_edist_lt_of_hausdorffEDist_lt hy'H hn1'
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hη_pos] at hy'w
    have hwz : dist z (O n z) < η := by
      have h1 : dist z (O n z) = dist (O n (O n z)) (O n z) := by
        rw [dist_comm z (O n z), ← (O n).isometry.dist_eq (O n z) z]
      rw [h1]; exact hO_move (O n z) (Metric.ball_subset_ball (by linarith) hwB1)
    refine ⟨z, ⟨hzK, by
      rw [Metric.mem_ball] at hwB1 ⊢
      linarith [dist_triangle z (O n z) x₀, min_le_left δ (ε / 3)]⟩, ?_⟩
    rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
    have htri := dist_triangle y y' z
    have htri2 := dist_triangle y' (O n z) z
    rw [dist_comm (O n z) z] at htri2
    linarith [min_le_right δ (ε / 3)]

end LinearIsometryPerturbation

/-! ### Quantitative Lipschitz Bound for Convex Functions on Balls -/

section ConvexLipschitz

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A convex real-valued function on `Metric.ball 0 R` (`0 < R`) with oscillation bounded by `M`
is `(2 * M / R)`-Lipschitz on `Metric.ball 0 (R / 2)`. -/
theorem lipschitzOnWith_ball_half_of_convexOn {g : E' → ℝ} {R M : ℝ} (hR : 0 < R)
    (hg : ConvexOn ℝ (Metric.ball (0 : E') R) g)
    (hosc : ∀ x ∈ Metric.ball (0 : E') R, ∀ y ∈ Metric.ball (0 : E') R, |g x - g y| ≤ M) :
    LipschitzOnWith (2 * M / R).toNNReal g (Metric.ball (0 : E') (R / 2)) := by
  have hM : 0 ≤ M := by simpa using hosc 0 (Metric.mem_ball_self hR) 0 (Metric.mem_ball_self hR)
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, abs_le]
  have hside : ∀ u ∈ Metric.ball (0 : E') (R / 2), ∀ v ∈ Metric.ball (0 : E') (R / 2),
      g u - g v ≤ (2 * M / R) * dist u v := fun u hu v hv ↦ by
    by_cases huv : u = v
    · subst huv; simp
    · set d := ‖u - v‖
      have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
      have hrho : ∀ ρ, 0 < ρ → ρ < R / 2 → g u - g v ≤ (M / ρ) * d := fun ρ hρ_pos hρ_lt ↦ by
        set z := u + (ρ / d) • (u - v)
        have hz : z ∈ Metric.ball (0 : E') R := by
          rw [Metric.mem_ball, dist_zero_right] at hu ⊢
          calc ‖z‖ ≤ ‖u‖ + ‖(ρ / d) • (u - v)‖ := norm_add_le _ _
            _ = ‖u‖ + ρ := by
                rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd.ne']
            _ < R / 2 + R / 2 := add_lt_add hu hρ_lt
            _ = R := by ring
        set a := ρ / (d + ρ); set b := d / (d + ρ)
        have hab : a + b = 1 := by
          simp only [a, b]; rw [← add_div, add_comm, div_self (by positivity)]
        have hcomb : a • v + b • z = u := by
          have h1 : b * (ρ / d) = a := by simp only [a, b]; field_simp
          calc a • v + b • z
              = a • v + b • u + (b * (ρ / d)) • (u - v) := by
                  simp only [z, smul_add, smul_smul, add_assoc]
            _ = (a + b) • u := by rw [h1, smul_sub, add_smul]; abel
            _ = u := by rw [hab, one_smul]
        have hvR : v ∈ Metric.ball (0 : E') R := Metric.ball_subset_ball (by linarith) hv
        have hconv := hg.2 hvR hz (by positivity) (by positivity) hab
        rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
        have hsub : g u - g v ≤ b * (g z - g v) := by
          have ha1 : a = 1 - b := by linarith
          rw [ha1] at hconv; linarith
        have hstep : g u - g v ≤ b * M := le_trans hsub
          (mul_le_mul_of_nonneg_left ((abs_le.mp (hosc z hz v hvR)).2) (by positivity))
        calc g u - g v ≤ (d / (d + ρ)) * M := hstep
          _ ≤ (d / ρ) * M := by gcongr; linarith
          _ = (M / ρ) * d := by ring
      rw [dist_eq_norm]; by_contra hlt; push Not at hlt
      have hM_pos : 0 < M := by
        by_contra hM0
        have hMeq : M = 0 := le_antisymm (not_lt.mp hM0) hM
        have := hrho (R / 4) (by linarith) (by linarith)
        rw [hMeq] at this hlt; simp at this hlt; linarith
      set δ := (g u - g v) - (2 * M / R) * d
      have hδ : 0 < δ := sub_pos.mpr hlt
      set ρ := (M * d) / (M * d / (R / 2) + δ / 2)
      have hden_pos : 0 < M * d / (R / 2) + δ / 2 := by positivity
      have hρ_lt : ρ < R / 2 := by
        rw [div_lt_iff₀ hden_pos]
        have hEq : (R / 2) * (M * d / (R / 2)) = M * d := mul_div_cancel₀ _ (by positivity)
        nlinarith
      have hbd := hrho ρ (div_pos (by positivity) hden_pos) hρ_lt
      have hval : (M / ρ) * d = (2 * M / R) * d + δ / 2 := by simp only [ρ]; field_simp
      linarith
  have h1 := hside y hy x hx; rw [dist_comm] at h1
  exact ⟨by linarith, hside x hx y hy⟩

end ConvexLipschitz

end Convex
