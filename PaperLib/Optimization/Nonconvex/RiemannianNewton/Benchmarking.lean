/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.MonotoneEquation.DiscreteRate

/-!
# Optimization Benchmarking, Spectral RMSD, and Geodesic Convergence Neighborhoods

Reusable benchmarking and convergence-neighborhood infrastructure for iterative Riemannian and
Euclidean optimization methods, extending the Dolan–Moré solver performance profiles of
`PaperLib.Optimization.MonotoneEquation.DiscreteRate`.

## Main declarations

In namespace `PaperLib.Optimization.RiemannianNewton`:

- Inverted (larger-is-better) Dolan–Moré performance ratios and profiles:
  `maxSolverMetric`, `maxSolverMetric_def`, `maxSolverMetric_eq_zero_of_not_exists`,
  `le_maxSolverMetric`, `maxSolverMetric_le`, `maxSolverMetric_pos`,
  `maxSolverMetric_eq_inv_minSolverCost`, `invPerfRatio`, `invPerfRatio_of_solves_pos`,
  `invPerfRatio_eq_top_of_not_solves`, `invPerfRatio_eq_top_of_not_pos`,
  `invPerfRatio_eq_top_iff`, `invPerfRatio_ne_top_iff`, `one_le_invPerfRatio`,
  `invPerfRatio_eq_one_iff`, `invPerfRatio_eq_perfRatio_inv`, `invPerfProfile`,
  `invPerfProfile_def`, `invPerfProfile_nonneg`, `invPerfProfile_le_one`, `invPerfProfile_mono`,
  `invPerfProfile_eq_zero_of_lt_one`, `invPerfProfile_one_eq`, `invPerfProfile_eq_one_of_forall`,
  `invPerfProfile_eq_perfProfile_inv`.
- Unconditional (all-converged) specialization bridges:
  `minSolverCost_true_eq_inf'`, `perfRatio_true_eq_div_inf'`, `perfProfile_true_eq`,
  `maxSolverMetric_true_eq_sup'`, `invPerfRatio_true_eq_sup'_div`, `invPerfProfile_true_eq`.
- Spectral root-mean-square deviation (RMSD):
  `spectralRMSD`, `spectralRMSD_def`, `spectralRMSD_nonneg`, `spectralRMSD_self`,
  `spectralRMSD_comm`, `spectralRMSD_sq`, `spectralRMSD_eq_zero_iff`,
  `abs_sub_le_sqrt_card_mul_spectralRMSD`, `spectralRMSD_le_of_forall_abs_sub_le`,
  `spectralRMSD_triangle`.
- Geodesic star-shaped convergence neighborhoods, directional convergence radii, and summary radii:
  `IsGeodesicStarShapedAt`, `isGeodesicStarShapedAt_iff`, `starShapedConvNeighborhood`,
  `mem_starShapedConvNeighborhood_iff`, `starShapedConvNeighborhood_subset`,
  `retr_smul_mem_starShapedConvNeighborhood`,
  `isGeodesicStarShapedAt_starShapedConvNeighborhood`,
  `subset_starShapedConvNeighborhood_of_isGeodesicStarShapedAt`,
  `starShapedConvNeighborhood_eq_self_iff`, `directionalConvRadiusSet`, `directionalConvRadius`,
  `directionalConvRadius_nonneg`, `le_directionalConvRadius`, `directionalConvRadius_le`,
  `retr_mem_starShapedConvNeighborhood_of_mem_directionalConvRadiusSet`,
  `retr_smul_mem_starShapedConvNeighborhood_of_lt_directionalConvRadius`,
  `directionalConvRadius_smul_pos`, `minConvRadius`, `avgConvRadius`, `maxConvRadius`,
  `minConvRadius_le_avgConvRadius`, `avgConvRadius_le_maxConvRadius`, `minConvRadius_eq_zero_iff`,
  `minConvRadius_pos_iff`.
- Geodesic star-shaped examples:
  `directionalConvRadius_Icc_neg_one_one`, `not_isGeodesicStarShapedAt_punctured`.
-/

public section

open Set

namespace PaperLib.Optimization.RiemannianNewton

/-! ### Section 1: Inverted Dolan–Moré Performance Profiles and Unconditional Bridges -/

section InvertedPointwiseProfile

variable {σ ι : Type*} (S : Finset σ) (solves : σ → ι → Prop) (metric : σ → ι → ℝ)

/-- Maximum larger-is-better performance metric achieved on problem `p` among solvers in `S`
solving `p` (`0` if no solver in `S` solves `p`). -/
noncomputable def maxSolverMetric (p : ι) : ℝ := by
  classical
  exact if h : (S.filter (fun s ↦ solves s p)).Nonempty then
    (S.filter (fun s ↦ solves s p)).sup' h (fun s ↦ metric s p)
  else 0

theorem maxSolverMetric_def (p : ι) [DecidablePred (fun s ↦ solves s p)]
    (h : (S.filter (fun s ↦ solves s p)).Nonempty) :
    maxSolverMetric S solves metric p =
      (S.filter (fun s ↦ solves s p)).sup' h (fun s ↦ metric s p) := by
  unfold maxSolverMetric
  split_ifs with h'
  · congr 1; ext s; simp
  · exact absurd (by convert h using 1; ext s; simp) h'

/-- `maxSolverMetric` equals `0` when no solver in `S` solves `p`. -/
theorem maxSolverMetric_eq_zero_of_not_exists {p : ι} (h : ∀ s ∈ S, ¬ solves s p) :
    maxSolverMetric S solves metric p = 0 := by
  classical
  have hempty : ¬ (S.filter (fun s ↦ solves s p)).Nonempty := by
    rintro ⟨s, hs⟩
    exact h s (Finset.mem_filter.1 hs).1 (Finset.mem_filter.1 hs).2
  simp [maxSolverMetric, hempty]

/-- Every solver `s ∈ S` solving `p` has metric bounded above by `maxSolverMetric`. -/
theorem le_maxSolverMetric {s : σ} {p : ι} (hs : s ∈ S) (hsol : solves s p) :
    metric s p ≤ maxSolverMetric S solves metric p := by
  classical
  have hmem : s ∈ S.filter (fun s' ↦ solves s' p) := Finset.mem_filter.2 ⟨hs, hsol⟩
  rw [maxSolverMetric_def S solves metric p ⟨s, hmem⟩]
  exact Finset.le_sup' (fun s' ↦ metric s' p) hmem

/-- Any uniform upper bound `c` on successful solver metrics in `S` bounds `maxSolverMetric`. -/
theorem maxSolverMetric_le {p : ι} {c : ℝ} (hex : ∃ s ∈ S, solves s p)
    (hc : ∀ s ∈ S, solves s p → metric s p ≤ c) :
    maxSolverMetric S solves metric p ≤ c := by
  classical
  obtain ⟨s, hs, hsol⟩ := hex
  rw [maxSolverMetric_def S solves metric p ⟨s, Finset.mem_filter.2 ⟨hs, hsol⟩⟩]
  exact (Finset.sup'_le_iff _ _).2 fun s' hs' ↦
    hc s' (Finset.mem_filter.1 hs').1 (Finset.mem_filter.1 hs').2

/-- Strict positivity of `maxSolverMetric` whenever at least one successful solver in `S` attains a
strictly positive metric on `p`. -/
theorem maxSolverMetric_pos {p : ι} (hex : ∃ s ∈ S, solves s p ∧ 0 < metric s p) :
    0 < maxSolverMetric S solves metric p := by
  obtain ⟨s, hs, hsol, hpos⟩ := hex
  exact lt_of_lt_of_le hpos (le_maxSolverMetric S solves metric hs hsol)

/-- Duality between `maxSolverMetric` and `MonotoneEquation.minSolverCost` under reciprocal
metrics when all successful solver metrics on `p` are strictly positive. -/
theorem maxSolverMetric_eq_inv_minSolverCost {p : ι} (hex : ∃ s ∈ S, solves s p)
    (hpos : ∀ s ∈ S, solves s p → 0 < metric s p) :
    maxSolverMetric S solves metric p =
      (MonotoneEquation.minSolverCost S solves (fun s' p' ↦ (metric s' p')⁻¹) p)⁻¹ := by
  have hmin_pos : 0 < MonotoneEquation.minSolverCost S solves (fun s' p' ↦ (metric s' p')⁻¹) p :=
    MonotoneEquation.minSolverCost_pos S solves _ hex fun s hs hsol ↦ inv_pos.2 (hpos s hs hsol)
  obtain ⟨s₀, hs₀, hsol₀⟩ := hex
  have hmax_pos : 0 < maxSolverMetric S solves metric p :=
    maxSolverMetric_pos S solves metric ⟨s₀, hs₀, hsol₀, hpos s₀ hs₀ hsol₀⟩
  refine le_antisymm ?_ ?_
  · refine maxSolverMetric_le S solves metric ⟨s₀, hs₀, hsol₀⟩ fun s hs hsol ↦ ?_
    rw [le_inv_comm₀ (hpos s hs hsol) hmin_pos]
    exact MonotoneEquation.minSolverCost_le S solves (fun s' p' ↦ (metric s' p')⁻¹) hs hsol
  · rw [inv_le_comm₀ hmin_pos hmax_pos]
    refine MonotoneEquation.le_minSolverCost S solves _ ⟨s₀, hs₀, hsol₀⟩ fun s hs hsol ↦
      inv_anti₀ (hpos s hs hsol) (le_maxSolverMetric S solves metric hs hsol)

/-- Inverted (larger-is-better) Dolan–Moré performance ratio of solver `s` on problem `p` in
`WithTop ℝ`: equals `maxSolverMetric / metric s p` when `s` solves `p` with strictly positive
metric, and `⊤` on solver failure or nonpositive metric. -/
noncomputable def invPerfRatio (s : σ) (p : ι) : WithTop ℝ := by
  classical
  exact if solves s p ∧ 0 < metric s p then
    ((maxSolverMetric S solves metric p / metric s p : ℝ) : WithTop ℝ)
  else ⊤

theorem invPerfRatio_of_solves_pos {s : σ} {p : ι} (hsol : solves s p) (hpos : 0 < metric s p) :
    invPerfRatio S solves metric s p =
      ((maxSolverMetric S solves metric p / metric s p : ℝ) : WithTop ℝ) := by
  classical simp [invPerfRatio, hsol, hpos]

/-- On an unsolved problem, `invPerfRatio` equals `⊤`. -/
theorem invPerfRatio_eq_top_of_not_solves {s : σ} {p : ι} (hnot : ¬ solves s p) :
    invPerfRatio S solves metric s p = ⊤ := by
  classical simp [invPerfRatio, hnot]

/-- Whenever `metric s p ≤ 0` (i.e. `¬ 0 < metric s p`), `invPerfRatio` equals `⊤`, guarding
against division-by-zero collapse. -/
theorem invPerfRatio_eq_top_of_not_pos {s : σ} {p : ι} (hnot : ¬ 0 < metric s p) :
    invPerfRatio S solves metric s p = ⊤ := by
  classical simp [invPerfRatio, hnot]

@[simp]
theorem invPerfRatio_eq_top_iff {s : σ} {p : ι} :
    invPerfRatio S solves metric s p = ⊤ ↔ ¬ (solves s p ∧ 0 < metric s p) := by
  classical
  by_cases h : solves s p ∧ 0 < metric s p
  · simp [invPerfRatio_of_solves_pos S solves metric h.1 h.2, h]
  · simp [invPerfRatio, h]

theorem invPerfRatio_ne_top_iff {s : σ} {p : ι} :
    invPerfRatio S solves metric s p ≠ ⊤ ↔ solves s p ∧ 0 < metric s p := by
  simp

/-- Every solver `s ∈ S` has inverted performance ratio at least `1`. -/
theorem one_le_invPerfRatio {s : σ} {p : ι} (hs : s ∈ S) :
    (1 : WithTop ℝ) ≤ invPerfRatio S solves metric s p := by
  by_cases h : solves s p ∧ 0 < metric s p
  · rw [invPerfRatio_of_solves_pos S solves metric h.1 h.2]
    exact_mod_cast (one_le_div h.2).2 (le_maxSolverMetric S solves metric hs h.1)
  · rw [(invPerfRatio_eq_top_iff S solves metric).2 h]; exact le_top

/-- `invPerfRatio = 1` iff `s` solves `p` with strictly positive metric attaining
`maxSolverMetric`. -/
theorem invPerfRatio_eq_one_iff {s : σ} {p : ι} :
    invPerfRatio S solves metric s p = (1 : WithTop ℝ) ↔
      solves s p ∧ 0 < metric s p ∧ metric s p = maxSolverMetric S solves metric p := by
  by_cases h : solves s p ∧ 0 < metric s p
  · rw [invPerfRatio_of_solves_pos S solves metric h.1 h.2]
    exact ⟨fun heq ↦ ⟨h.1, h.2, ((div_eq_one_iff_eq h.2.ne').1 (by exact_mod_cast heq)).symm⟩,
      fun ⟨_, _, heq⟩ ↦ by exact_mod_cast (div_eq_one_iff_eq h.2.ne').2 heq.symm⟩
  · rw [(invPerfRatio_eq_top_iff S solves metric).2 h]
    simp only [WithTop.top_ne_one, false_iff]
    exact fun ⟨hsol, hpos, _⟩ ↦ h ⟨hsol, hpos⟩

/-- Duality bridge: when all successful solver metrics on `p` are strictly positive, the inverted
performance ratio of `s ∈ S` equals `MonotoneEquation.perfRatio` under reciprocal costs
`fun s' p' ↦ (metric s' p')⁻¹`. -/
theorem invPerfRatio_eq_perfRatio_inv {s : σ} {p : ι} (hs : s ∈ S)
    (hpos : ∀ s' ∈ S, solves s' p → 0 < metric s' p) :
    invPerfRatio S solves metric s p =
      MonotoneEquation.perfRatio S solves (fun s' p' ↦ (metric s' p')⁻¹) s p := by
  by_cases hsol : solves s p
  · rw [invPerfRatio_of_solves_pos S solves metric hsol (hpos s hs hsol),
      MonotoneEquation.perfRatio_of_solves S solves _ hsol,
      maxSolverMetric_eq_inv_minSolverCost S solves metric ⟨s, hs, hsol⟩ hpos]
    congr 1; rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm]
  · rw [invPerfRatio_eq_top_of_not_solves S solves metric hsol,
      MonotoneEquation.perfRatio_eq_top_of_not_solves S solves _ hsol]

end InvertedPointwiseProfile

section InvertedAggregateProfile

variable {σ ι : Type*} (S : Finset σ) (P : Finset ι)
  (solves : σ → ι → Prop) (metric : σ → ι → ℝ)

/-- Inverted Dolan–Moré performance profile of solver `s` over problem set `P` at factor `τ`. -/
noncomputable def invPerfProfile (s : σ) (τ : ℝ) : ℝ := by
  classical
  exact ((P.filter (fun p ↦ invPerfRatio S solves metric s p ≤ (τ : WithTop ℝ))).card : ℝ) /
    (P.card : ℝ)

theorem invPerfProfile_def (s : σ) (τ : ℝ)
    [DecidablePred (fun p ↦ invPerfRatio S solves metric s p ≤ (τ : WithTop ℝ))] :
    invPerfProfile S P solves metric s τ =
      ((P.filter (fun p ↦ invPerfRatio S solves metric s p ≤ (τ : WithTop ℝ))).card : ℝ) /
        (P.card : ℝ) := by
  unfold invPerfProfile; congr 3; ext p; simp

/-- The inverted Dolan–Moré performance profile is nonnegative. -/
theorem invPerfProfile_nonneg (s : σ) (τ : ℝ) : 0 ≤ invPerfProfile S P solves metric s τ := by
  classical rw [invPerfProfile_def]; positivity

/-- The inverted Dolan–Moré performance profile is bounded above by `1`. -/
theorem invPerfProfile_le_one (s : σ) (τ : ℝ) : invPerfProfile S P solves metric s τ ≤ 1 := by
  classical
  rw [invPerfProfile_def]
  by_cases hP : P.card = 0
  · simp [hP]
  · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hP)]
    exact_mod_cast Finset.card_filter_le P _

/-- The inverted Dolan–Moré performance profile `τ ↦ invPerfProfile S P solves metric s τ` is
monotone. -/
theorem invPerfProfile_mono (s : σ) : Monotone (invPerfProfile S P solves metric s) := by
  classical
  intro τ₁ τ₂ hτ
  rw [invPerfProfile_def, invPerfProfile_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (Finset.subset_iff.2 fun p hp ↦ by
    rcases Finset.mem_filter.1 hp with ⟨hpP, hle⟩
    exact Finset.mem_filter.2 ⟨hpP, le_trans hle (WithTop.coe_le_coe.2 hτ)⟩)

/-- For `s ∈ S`, the inverted performance profile vanishes identically for `τ < 1`. -/
theorem invPerfProfile_eq_zero_of_lt_one {s : σ} {τ : ℝ} (hs : s ∈ S) (hτ : τ < 1) :
    invPerfProfile S P solves metric s τ = 0 := by
  classical
  rw [invPerfProfile_def]
  have hfilt :
      P.filter (fun p ↦ invPerfRatio S solves metric s p ≤ (τ : WithTop ℝ)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _ hle
    have : (1 : ℝ) ≤ τ := by
      exact_mod_cast le_trans (one_le_invPerfRatio S solves metric hs) hle
    linarith
  simp [hfilt]

/-- At `τ = 1`, `invPerfProfile` equals the fraction of problems in `P` where `s ∈ S` solves the
problem with strictly positive metric attaining `maxSolverMetric`. -/
theorem invPerfProfile_one_eq {s : σ} (hs : s ∈ S)
    [DecidablePred (fun p ↦ solves s p ∧ 0 < metric s p ∧
      metric s p = maxSolverMetric S solves metric p)] :
    invPerfProfile S P solves metric s 1 =
      ((P.filter (fun p ↦ solves s p ∧ 0 < metric s p ∧
        metric s p = maxSolverMetric S solves metric p)).card : ℝ) / (P.card : ℝ) := by
  classical
  rw [invPerfProfile_def]
  congr 3
  ext p
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  have h1 := one_le_invPerfRatio S solves metric (p := p) hs
  rw [show (invPerfRatio S solves metric s p ≤ ((1 : ℝ) : WithTop ℝ) ↔
        invPerfRatio S solves metric s p = (1 : WithTop ℝ)) from
      ⟨fun h ↦ le_antisymm h h1, le_of_eq⟩,
    invPerfRatio_eq_one_iff S solves metric]

/-- On a nonempty problem set `P`, if `invPerfRatio S solves metric s p ≤ τ` for all `p ∈ P`, then
`invPerfProfile S P solves metric s τ = 1`. -/
theorem invPerfProfile_eq_one_of_forall {s : σ} {τ : ℝ} (hP : P.Nonempty)
    (hall : ∀ p ∈ P, invPerfRatio S solves metric s p ≤ (τ : WithTop ℝ)) :
    invPerfProfile S P solves metric s τ = 1 := by
  classical
  rw [invPerfProfile_def, Finset.filter_true_of_mem hall]
  exact div_self (Nat.cast_ne_zero.2 hP.card_pos.ne')

/-- Duality bridge for aggregate performance profiles: when all successful solver metrics on `P`
are strictly positive, `invPerfProfile` equals `MonotoneEquation.perfProfile` for reciprocal
costs. -/
theorem invPerfProfile_eq_perfProfile_inv {s : σ} {τ : ℝ} (hs : s ∈ S)
    (hpos : ∀ s' ∈ S, ∀ p ∈ P, solves s' p → 0 < metric s' p) :
    invPerfProfile S P solves metric s τ =
      MonotoneEquation.perfProfile S P solves (fun s' p' ↦ (metric s' p')⁻¹) s τ := by
  classical
  rw [invPerfProfile_def, MonotoneEquation.perfProfile_def]
  congr 3
  ext p
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro hp
  rw [invPerfRatio_eq_perfRatio_inv S solves metric hs (fun s' hs' hsol' ↦ hpos s' hs' p hp hsol')]

end InvertedAggregateProfile

section UnconditionalBridges

variable {σ ι : Type*} (S : Finset σ) (P : Finset ι)

/-- When all solvers converge (`solves = fun _ _ ↦ True`) on a nonempty solver set `S`,
`MonotoneEquation.minSolverCost` reduces to `Finset.inf'`. -/
theorem minSolverCost_true_eq_inf' (cost : σ → ι → ℝ) (hS : S.Nonempty) (p : ι) :
    MonotoneEquation.minSolverCost S (fun _ _ ↦ True) cost p = S.inf' hS (fun s' ↦ cost s' p) := by
  rw [MonotoneEquation.minSolverCost_def S (fun _ _ ↦ True) cost p (by simpa using hS)]
  simp

/-- Unconditional specialization of `MonotoneEquation.perfRatio` to `Finset.inf'` ratios when all
solvers converge on a nonempty solver set `S`. -/
theorem perfRatio_true_eq_div_inf' (cost : σ → ι → ℝ) (hS : S.Nonempty) (s : σ) (p : ι) :
    MonotoneEquation.perfRatio S (fun _ _ ↦ True) cost s p =
      ((cost s p / S.inf' hS (fun s' ↦ cost s' p) : ℝ) : WithTop ℝ) := by
  rw [MonotoneEquation.perfRatio_of_solves S (fun _ _ ↦ True) cost trivial,
    minSolverCost_true_eq_inf' S cost hS p]

/-- Unconditional specialization of `MonotoneEquation.perfProfile` to `Finset.inf'` ratios when all
solvers converge on a nonempty solver set `S`. -/
theorem perfProfile_true_eq (cost : σ → ι → ℝ) (hS : S.Nonempty) (s : σ) (τ : ℝ)
    [DecidablePred (fun p ↦ cost s p / S.inf' hS (fun s' ↦ cost s' p) ≤ τ)] :
    MonotoneEquation.perfProfile S P (fun _ _ ↦ True) cost s τ =
      ((P.filter (fun p ↦ cost s p / S.inf' hS (fun s' ↦ cost s' p) ≤ τ)).card : ℝ) /
        (P.card : ℝ) := by
  classical
  rw [MonotoneEquation.perfProfile_def]
  congr 3
  ext p
  simp [perfRatio_true_eq_div_inf' S cost hS s p]

/-- When all solvers converge (`solves = fun _ _ ↦ True`) on a nonempty solver set `S`,
`maxSolverMetric` reduces to `Finset.sup'`. -/
theorem maxSolverMetric_true_eq_sup' (metric : σ → ι → ℝ) (hS : S.Nonempty) (p : ι) :
    maxSolverMetric S (fun _ _ ↦ True) metric p = S.sup' hS (fun s' ↦ metric s' p) := by
  rw [maxSolverMetric_def S (fun _ _ ↦ True) metric p (by simpa using hS)]
  simp

/-- Unconditional specialization of `invPerfRatio` to `Finset.sup'` ratios when all solvers
converge on a nonempty solver set `S` and `metric s p > 0`. -/
theorem invPerfRatio_true_eq_sup'_div (metric : σ → ι → ℝ) (hS : S.Nonempty) {s : σ} {p : ι}
    (hpos : 0 < metric s p) :
    invPerfRatio S (fun _ _ ↦ True) metric s p =
      ((S.sup' hS (fun s' ↦ metric s' p) / metric s p : ℝ) : WithTop ℝ) := by
  rw [invPerfRatio_of_solves_pos S (fun _ _ ↦ True) metric trivial hpos,
    maxSolverMetric_true_eq_sup' S metric hS p]

/-- Unconditional specialization of `invPerfProfile` to `Finset.sup'` ratios when all solvers
converge on a nonempty solver set `S` and `metric s p > 0` for all `p ∈ P`. -/
theorem invPerfProfile_true_eq (metric : σ → ι → ℝ) (hS : S.Nonempty) {s : σ} (τ : ℝ)
    (hpos : ∀ p ∈ P, 0 < metric s p)
    [DecidablePred (fun p ↦ S.sup' hS (fun s' ↦ metric s' p) / metric s p ≤ τ)] :
    invPerfProfile S P (fun _ _ ↦ True) metric s τ =
      ((P.filter (fun p ↦ S.sup' hS (fun s' ↦ metric s' p) / metric s p ≤ τ)).card : ℝ) /
        (P.card : ℝ) := by
  classical
  rw [invPerfProfile_def]
  congr 3
  ext p
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro hp
  rw [invPerfRatio_true_eq_sup'_div S metric hS (hpos p hp)]
  exact WithTop.coe_le_coe

end UnconditionalBridges

/-! ### Section 2: Spectral Root-Mean-Square Deviation (RMSD) -/

section SpectralRMSD

variable {ι : Type*} [Fintype ι]

/-- Root-mean-square deviation (RMSD) between two finite real-valued families (e.g., eigenvalue
spectra) `a` and `b`: `√((∑ i, (a i - b i) ^ 2) / |ι|)` (evaluating to `0` when `ι` is empty). -/
noncomputable def spectralRMSD (a b : ι → ℝ) : ℝ :=
  Real.sqrt ((∑ i : ι, (a i - b i) ^ 2) / (Fintype.card ι : ℝ))

theorem spectralRMSD_def (a b : ι → ℝ) :
    spectralRMSD a b = Real.sqrt ((∑ i : ι, (a i - b i) ^ 2) / (Fintype.card ι : ℝ)) := by
  unfold spectralRMSD; rfl

/-- `spectralRMSD` is nonnegative. -/
theorem spectralRMSD_nonneg (a b : ι → ℝ) : 0 ≤ spectralRMSD a b :=
  Real.sqrt_nonneg _

/-- The spectral RMSD of a spectrum with itself is `0`. -/
@[simp]
theorem spectralRMSD_self (a : ι → ℝ) : spectralRMSD a a = 0 := by
  simp [spectralRMSD]

/-- `spectralRMSD` is symmetric in its two spectral arguments. -/
theorem spectralRMSD_comm (a b : ι → ℝ) : spectralRMSD a b = spectralRMSD b a := by
  rw [spectralRMSD_def, spectralRMSD_def]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Squared spectral RMSD equals the mean squared spectral entry error. -/
theorem spectralRMSD_sq (a b : ι → ℝ) :
    (spectralRMSD a b) ^ 2 = (∑ i : ι, (a i - b i) ^ 2) / (Fintype.card ι : ℝ) :=
  Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))

/-- On a nonempty finite index set `ι`, `spectralRMSD a b = 0` iff `a = b`. -/
theorem spectralRMSD_eq_zero_iff [Nonempty ι] {a b : ι → ℝ} :
    spectralRMSD a b = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ spectralRMSD_self a⟩
  have hsq : (∑ i : ι, (a i - b i) ^ 2) / (Fintype.card ι : ℝ) = 0 := by
    rw [← spectralRMSD_sq, h, zero_pow two_ne_zero]
  have hsum : ∑ i : ι, (a i - b i) ^ 2 = 0 :=
    (div_eq_zero_iff.1 hsq).resolve_right (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  funext i
  have hi : (a i - b i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hsum i (Finset.mem_univ i)
  linarith [sq_eq_zero_iff.1 hi]

/-- Individual entry error bound: each spectral discrepancy `|a i - b i|` is bounded by
`√|ι| * spectralRMSD a b`. -/
theorem abs_sub_le_sqrt_card_mul_spectralRMSD (a b : ι → ℝ) (i : ι) :
    |a i - b i| ≤ Real.sqrt (Fintype.card ι : ℝ) * spectralRMSD a b := by
  have : Nonempty ι := ⟨i⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hsq : (a i - b i) ^ 2 ≤ (Real.sqrt (Fintype.card ι : ℝ) * spectralRMSD a b) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hcard_pos.le, spectralRMSD_sq, mul_div_cancel₀ _ hcard_pos.ne']
    exact Finset.single_le_sum (f := fun j ↦ (a j - b j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_iff.2 ⟨mul_nonneg (Real.sqrt_nonneg _) (spectralRMSD_nonneg a b), hsq⟩

/-- Uniform entry bound: on a nonempty finite index set `ι`, if `|a i - b i| ≤ M` for all `i`,
then `spectralRMSD a b ≤ M`. -/
theorem spectralRMSD_le_of_forall_abs_sub_le [Nonempty ι] {a b : ι → ℝ} {M : ℝ}
    (h : ∀ i : ι, |a i - b i| ≤ M) : spectralRMSD a b ≤ M := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  rw [spectralRMSD_def]
  refine Real.sqrt_le_iff.2 ⟨le_trans (abs_nonneg _) (h i₀), (div_le_iff₀ hcard_pos).2 ?_⟩
  calc ∑ i : ι, (a i - b i) ^ 2
      ≤ ∑ _i : ι, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs (a i - b i)]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = M ^ 2 * (Fintype.card ι : ℝ) := by simp [mul_comm]

/-- Triangle inequality for `spectralRMSD` via Cauchy–Schwarz. -/
theorem spectralRMSD_triangle (a b c : ι → ℝ) :
    spectralRMSD a c ≤ spectralRMSD a b + spectralRMSD b c := by
  by_cases hι : IsEmpty ι
  · simp [spectralRMSD, Fintype.card_eq_zero]
  · have : Nonempty ι := not_isEmpty_iff.1 hι
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    rw [spectralRMSD_def]
    refine Real.sqrt_le_iff.2 ⟨add_nonneg (spectralRMSD_nonneg a b) (spectralRMSD_nonneg b c), ?_⟩
    have hcross : ∑ i : ι, (a i - b i) * (b i - c i) ≤
        Real.sqrt (∑ i : ι, (a i - b i) ^ 2) * Real.sqrt (∑ i : ι, (b i - c i) ^ 2) := by
      have hprod_nonneg :
          0 ≤ Real.sqrt (∑ i : ι, (a i - b i) ^ 2) * Real.sqrt (∑ i : ι, (b i - c i) ^ 2) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hsq_le : (∑ i : ι, (a i - b i) * (b i - c i)) ^ 2 ≤
          (Real.sqrt (∑ i : ι, (a i - b i) ^ 2) * Real.sqrt (∑ i : ι, (b i - c i) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ a i - b i) (fun i ↦ b i - c i)
      nlinarith
    have hsqrt_div : spectralRMSD a b * spectralRMSD b c =
        (Real.sqrt (∑ i : ι, (a i - b i) ^ 2) * Real.sqrt (∑ i : ι, (b i - c i) ^ 2)) /
          (Fintype.card ι : ℝ) := by
      rw [spectralRMSD_def, spectralRMSD_def,
        Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        div_mul_div_comm, Real.mul_self_sqrt hcard_pos.le]
    have hexpand : ∑ i : ι, (a i - c i) ^ 2 =
        ∑ i : ι, (a i - b i) ^ 2 + 2 * ∑ i : ι, (a i - b i) * (b i - c i) +
          ∑ i : ι, (b i - c i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdiv := div_le_div_of_nonneg_right hcross hcard_pos.le
    calc (∑ i : ι, (a i - c i) ^ 2) / (Fintype.card ι : ℝ)
        = (spectralRMSD a b) ^ 2 +
            2 * ((∑ i : ι, (a i - b i) * (b i - c i)) / (Fintype.card ι : ℝ)) +
            (spectralRMSD b c) ^ 2 := by
          rw [hexpand, spectralRMSD_sq, spectralRMSD_sq]; ring
      _ ≤ (spectralRMSD a b + spectralRMSD b c) ^ 2 := by
          rw [add_sq, mul_assoc, hsqrt_div]; linarith

end SpectralRMSD

/-! ### Section 3: Geodesic Star-Shaped Convergence Neighborhoods and Directional Radii -/

section StarShapedNeighborhood

variable {V X : Type*}

/-- A set `S ⊆ X` is geodesically star-shaped with respect to a retraction/exponential map
`retr : V → X` if whenever `retr v ∈ S`, the radial segment `t ↦ retr (t • v)` for `t ∈ [0, 1]`
remains inside `S`. This quantifies over all preimages `v` of points in `S`, so for non-injective
`retr` it is stronger than requiring a single radial segment per point; the two notions coincide
when `retr` is injective. -/
def IsGeodesicStarShapedAt [SMul ℝ V] (retr : V → X) (S : Set X) : Prop :=
  ∀ v : V, retr v ∈ S → ∀ t ∈ Icc (0 : ℝ) 1, retr (t • v) ∈ S

theorem isGeodesicStarShapedAt_iff [SMul ℝ V] {retr : V → X} {S : Set X} :
    IsGeodesicStarShapedAt retr S ↔
      ∀ v : V, retr v ∈ S → ∀ t ∈ Icc (0 : ℝ) 1, retr (t • v) ∈ S := by
  unfold IsGeodesicStarShapedAt; rfl

/-- The set of points `y = retr v` whose entire radial segment `t ↦ retr (t • v)` for
`t ∈ [0, 1]` stays inside `conv`. When `retr` is injective, this is the maximal geodesically
star-shaped subset of `conv ∩ Set.range retr`. -/
def starShapedConvNeighborhood [SMul ℝ V] (retr : V → X) (conv : Set X) : Set X :=
  {y | ∃ v : V, y = retr v ∧ ∀ t ∈ Icc (0 : ℝ) 1, retr (t • v) ∈ conv}

theorem mem_starShapedConvNeighborhood_iff [SMul ℝ V] {retr : V → X} {conv : Set X} {y : X} :
    y ∈ starShapedConvNeighborhood retr conv ↔
      ∃ v : V, y = retr v ∧ ∀ t ∈ Icc (0 : ℝ) 1, retr (t • v) ∈ conv := by
  unfold starShapedConvNeighborhood; rfl

/-- The intersection of two geodesically star-shaped sets is geodesically star-shaped. -/
theorem IsGeodesicStarShapedAt.inter [SMul ℝ V] {retr : V → X} {S T : Set X}
    (hS : IsGeodesicStarShapedAt retr S) (hT : IsGeodesicStarShapedAt retr T) :
    IsGeodesicStarShapedAt retr (S ∩ T) :=
  fun v hv t ht ↦ ⟨hS v hv.1 t ht, hT v hv.2 t ht⟩

/-- The union of two geodesically star-shaped sets is geodesically star-shaped. -/
theorem IsGeodesicStarShapedAt.union [SMul ℝ V] {retr : V → X} {S T : Set X}
    (hS : IsGeodesicStarShapedAt retr S) (hT : IsGeodesicStarShapedAt retr T) :
    IsGeodesicStarShapedAt retr (S ∪ T) := fun v hv t ht ↦
  hv.elim (fun h ↦ Or.inl (hS v h t ht)) (fun h ↦ Or.inr (hT v h t ht))

/-- `starShapedConvNeighborhood` is monotone in the convergence region `conv`. -/
theorem starShapedConvNeighborhood_mono [SMul ℝ V] (retr : V → X) {conv₁ conv₂ : Set X}
    (hsub : conv₁ ⊆ conv₂) :
    starShapedConvNeighborhood retr conv₁ ⊆ starShapedConvNeighborhood retr conv₂ := by
  rintro y ⟨v, rfl, hv⟩
  exact ⟨v, rfl, fun t ht ↦ hsub (hv t ht)⟩

/-- Every point in `starShapedConvNeighborhood retr conv` belongs to `conv`. -/
theorem starShapedConvNeighborhood_subset [MulAction ℝ V] (retr : V → X) (conv : Set X) :
    starShapedConvNeighborhood retr conv ⊆ conv := by
  rintro y ⟨v, rfl, hv⟩
  simpa using hv 1 ⟨zero_le_one, le_rfl⟩

/-- Any radial contraction of a fully convergent segment lies in `starShapedConvNeighborhood`. -/
theorem retr_smul_mem_starShapedConvNeighborhood [MulAction ℝ V] {retr : V → X} {conv : Set X}
    {v : V} (hv : ∀ r ∈ Icc (0 : ℝ) 1, retr (r • v) ∈ conv) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    retr (t • v) ∈ starShapedConvNeighborhood retr conv := by
  refine ⟨t • v, rfl, fun s hs ↦ ?_⟩
  rw [smul_smul]
  exact hv (s * t) ⟨mul_nonneg hs.1 ht.1, le_trans (mul_le_of_le_one_left ht.1 hs.2) ht.2⟩

/-- When `retr` is globally injective (e.g., the exponential map on a Hadamard manifold or
Euclidean space), `starShapedConvNeighborhood retr conv` is geodesically star-shaped. -/
theorem isGeodesicStarShapedAt_starShapedConvNeighborhood [MulAction ℝ V] {retr : V → X}
    (hinj : Function.Injective retr) (conv : Set X) :
    IsGeodesicStarShapedAt retr (starShapedConvNeighborhood retr conv) := by
  intro w hw t ht
  rcases hw with ⟨v, hv_eq, hv⟩
  have hwv := hinj hv_eq
  subst hwv
  exact retr_smul_mem_starShapedConvNeighborhood hv ht

/-- Maximality: every geodesically star-shaped subset `S ⊆ conv` contained in `Set.range retr`
is contained in `starShapedConvNeighborhood retr conv`. -/
theorem subset_starShapedConvNeighborhood_of_isGeodesicStarShapedAt [SMul ℝ V] {retr : V → X}
    {S conv : Set X} (hS : IsGeodesicStarShapedAt retr S) (hsub : S ⊆ conv)
    (hrange : S ⊆ range retr) : S ⊆ starShapedConvNeighborhood retr conv := by
  intro y hy
  obtain ⟨v, rfl⟩ := hrange hy
  exact ⟨v, rfl, fun t ht ↦ hsub (hS v hy t ht)⟩

/-- Fixed-point characterization: for `S ⊆ Set.range retr` and injective `retr`, `S` is
geodesically star-shaped iff `starShapedConvNeighborhood retr S = S`. -/
theorem starShapedConvNeighborhood_eq_self_iff [MulAction ℝ V] {retr : V → X}
    (hinj : Function.Injective retr) {S : Set X} (hrange : S ⊆ range retr) :
    starShapedConvNeighborhood retr S = S ↔ IsGeodesicStarShapedAt retr S :=
  ⟨fun heq ↦ heq ▸ isGeodesicStarShapedAt_starShapedConvNeighborhood hinj S, fun hS ↦
    Subset.antisymm (starShapedConvNeighborhood_subset retr S)
      (subset_starShapedConvNeighborhood_of_isGeodesicStarShapedAt hS Subset.rfl hrange)⟩

end StarShapedNeighborhood

section DirectionalConvergenceRadius

variable {V X : Type*}

/-- Set of nonnegative radii `r` for which the entire radial segment `t ↦ retr (t • v)`,
`t ∈ [0, r]`, lies inside `conv`. -/
def directionalConvRadiusSet [SMul ℝ V] (retr : V → X) (conv : Set X) (v : V) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ ∀ t ∈ Icc (0 : ℝ) r, retr (t • v) ∈ conv}

/-- Directional convergence radius along direction `v` under retraction `retr`, defined as the
real supremum `sSup` of all nonnegative radii whose radial segment stays in `conv`. By the
`Real.sSup` convention, this evaluates to `0` when the radius set is empty or unbounded above
(global convergence along `v`); use `BddAbove (directionalConvRadiusSet retr conv v)` when finite
upper bounds are needed. -/
noncomputable def directionalConvRadius [SMul ℝ V] (retr : V → X) (conv : Set X) (v : V) : ℝ :=
  sSup (directionalConvRadiusSet retr conv v)

theorem mem_directionalConvRadiusSet_iff [SMul ℝ V] {retr : V → X} {conv : Set X} {v : V}
    {r : ℝ} :
    r ∈ directionalConvRadiusSet retr conv v ↔
      0 ≤ r ∧ ∀ t ∈ Icc (0 : ℝ) r, retr (t • v) ∈ conv := by
  unfold directionalConvRadiusSet; rfl

theorem directionalConvRadius_def [SMul ℝ V] (retr : V → X) (conv : Set X) (v : V) :
    directionalConvRadius retr conv v = sSup (directionalConvRadiusSet retr conv v) := by
  unfold directionalConvRadius; rfl

/-- Downward closure of `directionalConvRadiusSet` on `[0, ∞)`. -/
theorem mem_directionalConvRadiusSet_of_le [SMul ℝ V] {retr : V → X} {conv : Set X} {v : V}
    {r s : ℝ} (hr : r ∈ directionalConvRadiusSet retr conv v) (hs0 : 0 ≤ s) (hsr : s ≤ r) :
    s ∈ directionalConvRadiusSet retr conv v :=
  ⟨hs0, fun t ht ↦ hr.2 t ⟨ht.1, le_trans ht.2 hsr⟩⟩

/-- Every directional convergence radius is nonnegative. -/
theorem directionalConvRadius_nonneg [SMul ℝ V] (retr : V → X) (conv : Set X) (v : V) :
    0 ≤ directionalConvRadius retr conv v :=
  Real.sSup_nonneg fun _ hr ↦ hr.1

/-- Any valid radius `r ∈ directionalConvRadiusSet retr conv v` is bounded above by
`directionalConvRadius retr conv v` when the radius set is bounded above. -/
theorem le_directionalConvRadius [SMul ℝ V] {retr : V → X} {conv : Set X} {v : V} {r : ℝ}
    (hbdd : BddAbove (directionalConvRadiusSet retr conv v))
    (hr : r ∈ directionalConvRadiusSet retr conv v) :
    r ≤ directionalConvRadius retr conv v :=
  le_csSup hbdd hr

/-- Upper bound on `directionalConvRadius` from a nonnegative upper bound on
`directionalConvRadiusSet`. -/
theorem directionalConvRadius_le [SMul ℝ V] {retr : V → X} {conv : Set X} {v : V} {M : ℝ}
    (hM : 0 ≤ M) (hub : ∀ r ∈ directionalConvRadiusSet retr conv v, r ≤ M) :
    directionalConvRadius retr conv v ≤ M :=
  Real.sSup_le hub hM

/-- If `r ∈ directionalConvRadiusSet retr conv v`, then `retr (r • v)` belongs to the maximal
star-shaped convergence neighborhood `starShapedConvNeighborhood retr conv`. -/
theorem retr_mem_starShapedConvNeighborhood_of_mem_directionalConvRadiusSet [MulAction ℝ V]
    {retr : V → X} {conv : Set X} {v : V} {r : ℝ}
    (hr : r ∈ directionalConvRadiusSet retr conv v) :
    retr (r • v) ∈ starShapedConvNeighborhood retr conv := by
  refine ⟨r • v, rfl, fun t ht ↦ ?_⟩
  rw [smul_smul]
  exact hr.2 (t * r) ⟨mul_nonneg ht.1 hr.1, mul_le_of_le_one_left hr.1 ht.2⟩

/-- Every point strictly inside the directional convergence radius belongs to
`starShapedConvNeighborhood retr conv`. -/
theorem retr_smul_mem_starShapedConvNeighborhood_of_lt_directionalConvRadius [MulAction ℝ V]
    {retr : V → X} {conv : Set X} {v : V} {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < directionalConvRadius retr conv v) :
    retr (t • v) ∈ starShapedConvNeighborhood retr conv := by
  have hne : (directionalConvRadiusSet retr conv v).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [directionalConvRadius_def, h, Real.sSup_empty] at ht
    linarith
  obtain ⟨r, hr, htr⟩ := exists_lt_of_lt_csSup hne ht
  exact retr_mem_starShapedConvNeighborhood_of_mem_directionalConvRadiusSet
    (mem_directionalConvRadiusSet_of_le hr ht0 htr.le)

/-- Positive homogeneity of degree `-1`: scaling the direction `v` by `c > 0` divides the
directional convergence radius by `c`. -/
theorem directionalConvRadius_smul_pos [MulAction ℝ V] {retr : V → X} {conv : Set X} {v : V}
    {c : ℝ} (hc : 0 < c) :
    directionalConvRadius retr conv (c • v) = directionalConvRadius retr conv v / c := by
  have hmem : ∀ r : ℝ,
      r ∈ directionalConvRadiusSet retr conv (c • v) ↔
        c * r ∈ directionalConvRadiusSet retr conv v := by
    intro r
    refine ⟨fun ⟨hr0, hr⟩ ↦ ⟨mul_nonneg hc.le hr0, fun u hu ↦ ?_⟩, fun ⟨hcr0, hcr⟩ ↦ ?_⟩
    · have huc : u / c ∈ Icc (0 : ℝ) r :=
        ⟨div_nonneg hu.1 hc.le, (div_le_iff₀ hc).2 (by simpa [mul_comm] using hu.2)⟩
      simpa [smul_smul, div_mul_cancel₀ _ hc.ne'] using hr (u / c) huc
    · refine ⟨nonneg_of_mul_nonneg_right hcr0 hc, fun t ht ↦ ?_⟩
      rw [smul_smul]
      exact hcr (t * c) ⟨mul_nonneg ht.1 hc.le, by
        simpa [mul_comm] using mul_le_mul_of_nonneg_right ht.2 hc.le⟩
  by_cases hbdd : BddAbove (directionalConvRadiusSet retr conv v)
  · have hbdd' : BddAbove (directionalConvRadiusSet retr conv (c • v)) := by
      rcases hbdd with ⟨M, hM⟩
      refine ⟨M / c, fun r hr ↦ (le_div_iff₀ hc).2 ?_⟩
      simpa [mul_comm] using hM ((hmem r).1 hr)
    refine le_antisymm ?_ ?_
    · refine directionalConvRadius_le (div_nonneg (directionalConvRadius_nonneg _ _ _) hc.le)
        fun r hr ↦ (le_div_iff₀ hc).2 ?_
      simpa [mul_comm] using le_directionalConvRadius hbdd ((hmem r).1 hr)
    · rw [div_le_iff₀ hc]
      refine directionalConvRadius_le (mul_nonneg (directionalConvRadius_nonneg _ _ _) hc.le)
        fun s hs ↦ ?_
      have hs' : s / c ∈ directionalConvRadiusSet retr conv (c • v) :=
        (hmem (s / c)).2 (by simpa [mul_div_cancel₀ _ hc.ne'] using hs)
      exact (div_le_iff₀ hc).1 (le_directionalConvRadius hbdd' hs')
  · have hbdd' : ¬ BddAbove (directionalConvRadiusSet retr conv (c • v)) := by
      rintro ⟨M, hM⟩
      refine hbdd ⟨c * M, fun s hs ↦ ?_⟩
      have hs' : s / c ∈ directionalConvRadiusSet retr conv (c • v) :=
        (hmem (s / c)).2 (by simpa [mul_div_cancel₀ _ hc.ne'] using hs)
      have := (div_le_iff₀ hc).1 (hM hs')
      linarith
    rw [directionalConvRadius_def, directionalConvRadius_def,
      Real.sSup_of_not_bddAbove hbdd', Real.sSup_of_not_bddAbove hbdd, zero_div]

end DirectionalConvergenceRadius

section SummaryRadii

variable {ι : Type*} [Fintype ι]

/-- Arithmetic mean convergence radius over a finite family of directions. -/
noncomputable def avgConvRadius (r : ι → ℝ) : ℝ :=
  (∑ i : ι, r i) / (Fintype.card ι : ℝ)

theorem avgConvRadius_def (r : ι → ℝ) :
    avgConvRadius r = (∑ i : ι, r i) / (Fintype.card ι : ℝ) := by
  unfold avgConvRadius; rfl

variable [Nonempty ι]

/-- Minimum convergence radius over a nonempty finite family of directions. -/
def minConvRadius (r : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty r

/-- Maximum convergence radius over a nonempty finite family of directions. -/
def maxConvRadius (r : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty r

theorem minConvRadius_def (r : ι → ℝ) :
    minConvRadius r = Finset.univ.inf' Finset.univ_nonempty r := by
  unfold minConvRadius; rfl

theorem maxConvRadius_def (r : ι → ℝ) :
    maxConvRadius r = Finset.univ.sup' Finset.univ_nonempty r := by
  unfold maxConvRadius; rfl

/-- `minConvRadius r` bounds every directional radius `r i` from below. -/
theorem minConvRadius_le (r : ι → ℝ) (i : ι) : minConvRadius r ≤ r i :=
  Finset.inf'_le r (Finset.mem_univ i)

/-- Any uniform lower bound on `r` bounds `minConvRadius r` from below. -/
theorem le_minConvRadius {r : ι → ℝ} {c : ℝ} (h : ∀ i, c ≤ r i) : c ≤ minConvRadius r :=
  (Finset.le_inf'_iff Finset.univ_nonempty r).2 fun i _ ↦ h i

/-- Every directional radius `r i` is bounded above by `maxConvRadius r`. -/
theorem le_maxConvRadius (r : ι → ℝ) (i : ι) : r i ≤ maxConvRadius r :=
  Finset.le_sup' r (Finset.mem_univ i)

/-- Any uniform upper bound on `r` bounds `maxConvRadius r` from above. -/
theorem maxConvRadius_le {r : ι → ℝ} {c : ℝ} (h : ∀ i, r i ≤ c) : maxConvRadius r ≤ c :=
  (Finset.sup'_le_iff Finset.univ_nonempty r).2 fun i _ ↦ h i

/-- `minConvRadius r ≤ avgConvRadius r`. -/
theorem minConvRadius_le_avgConvRadius (r : ι → ℝ) : minConvRadius r ≤ avgConvRadius r := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  rw [avgConvRadius_def, le_div_iff₀ hcard_pos]
  calc minConvRadius r * (Fintype.card ι : ℝ)
      = ∑ _i : ι, minConvRadius r := by simp [mul_comm]
    _ ≤ ∑ i : ι, r i := Finset.sum_le_sum fun i _ ↦ minConvRadius_le r i

/-- `avgConvRadius r ≤ maxConvRadius r`. -/
theorem avgConvRadius_le_maxConvRadius (r : ι → ℝ) : avgConvRadius r ≤ maxConvRadius r := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  rw [avgConvRadius_def, div_le_iff₀ hcard_pos]
  calc ∑ i : ι, r i
      ≤ ∑ _i : ι, maxConvRadius r := Finset.sum_le_sum fun i _ ↦ le_maxConvRadius r i
    _ = maxConvRadius r * (Fintype.card ι : ℝ) := by simp [mul_comm]

/-- `minConvRadius r ≤ maxConvRadius r`. -/
theorem minConvRadius_le_maxConvRadius (r : ι → ℝ) : minConvRadius r ≤ maxConvRadius r :=
  le_trans (minConvRadius_le_avgConvRadius r) (avgConvRadius_le_maxConvRadius r)

/-- Under nonnegativity `∀ i, 0 ≤ r i`, the minimum radius vanishes iff some direction has radius
`0`. -/
theorem minConvRadius_eq_zero_iff {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) :
    minConvRadius r = 0 ↔ ∃ i, r i = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ le_antisymm (hi ▸ minConvRadius_le r i) (le_minConvRadius hr)⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty r
  exact ⟨i, hi.symm.trans h⟩

/-- The minimum convergence radius is strictly positive iff every directional radius is strictly
positive. -/
theorem minConvRadius_pos_iff (r : ι → ℝ) : 0 < minConvRadius r ↔ ∀ i, 0 < r i := by
  rw [minConvRadius_def, Finset.lt_inf'_iff]; simp

end SummaryRadii

/-! ### Section 4: Geodesic Star-Shaped Examples -/

section Examples

/-- On `ℝ` with `retr = id`, the interval `[-1, 1]` is geodesically star-shaped, equals its own
`starShapedConvNeighborhood`, and has unit directional convergence radius along `v = 1`. -/
theorem directionalConvRadius_Icc_neg_one_one :
    IsGeodesicStarShapedAt (id : ℝ → ℝ) (Icc (-1 : ℝ) 1) ∧
    starShapedConvNeighborhood (id : ℝ → ℝ) (Icc (-1 : ℝ) 1) = Icc (-1 : ℝ) 1 ∧
    directionalConvRadius (id : ℝ → ℝ) (Icc (-1 : ℝ) 1) (1 : ℝ) = 1 := by
  have hstar : IsGeodesicStarShapedAt (id : ℝ → ℝ) (Icc (-1 : ℝ) 1) := by
    intro v hv t ht
    simp only [id_eq, smul_eq_mul, mem_Icc] at hv ht ⊢
    constructor <;> nlinarith
  have hnbhd : starShapedConvNeighborhood (id : ℝ → ℝ) (Icc (-1 : ℝ) 1) = Icc (-1 : ℝ) 1 :=
    (starShapedConvNeighborhood_eq_self_iff Function.injective_id (by simp)).2 hstar
  have hrad : directionalConvRadius (id : ℝ → ℝ) (Icc (-1 : ℝ) 1) (1 : ℝ) = 1 := by
    refine le_antisymm
      (directionalConvRadius_le zero_le_one fun r hr ↦ by simpa using (hr.2 r ⟨hr.1, le_rfl⟩).2) ?_
    refine le_directionalConvRadius ⟨1, fun r hr ↦ by simpa using (hr.2 r ⟨hr.1, le_rfl⟩).2⟩
      ⟨zero_le_one, fun t ht ↦ ?_⟩
    simp only [id_eq, smul_eq_mul, mul_one, mem_Icc] at ht ⊢
    exact ⟨by linarith, ht.2⟩
  exact ⟨hstar, hnbhd, hrad⟩

/-- The disconnected set `{0} ∪ [2, 3] ⊆ ℝ` contains the origin `0` yet fails to be geodesically
star-shaped under `retr = id`. -/
theorem not_isGeodesicStarShapedAt_punctured :
    ¬ IsGeodesicStarShapedAt (id : ℝ → ℝ) (({0} : Set ℝ) ∪ Icc 2 3) := by
  intro hstar
  have hmem : id (2 : ℝ) ∈ ({0} : Set ℝ) ∪ Icc 2 3 := Or.inr ⟨le_rfl, by norm_num⟩
  have hhalf := hstar 2 hmem (1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [id_eq, smul_eq_mul, mem_union, mem_singleton_iff, mem_Icc] at hhalf
  rcases hhalf with h0 | ⟨h2, _⟩ <;> linarith

end Examples

end PaperLib.Optimization.RiemannianNewton
