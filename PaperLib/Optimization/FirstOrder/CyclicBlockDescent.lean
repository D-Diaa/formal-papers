module

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.Compact

/-!
# Cyclic Block Coordinate Descent on Strongly Convex Blocks

Constrained minimization of a real-valued objective `f : (∀ b : Fin M, E b) → ℝ` over a Cartesian
product `Set.pi Set.univ C` of nonempty closed convex sets in real normed spaces via cyclic block
coordinate descent (Tseng 2001, *Journal of Optimization Theory and Applications* 109(3), 475–494;
Bertsekas 1999, *Nonlinear Programming*):

1. **Constrained strong convexity attainment and quadratic growth**:
   - `Optimization.StrongConvexOn.add_half_mul_norm_sub_sq_le_of_isMinOn`: quadratic growth
     `g uStar + (m / 2) * ‖u - uStar‖ ^ 2 ≤ g u` at any constrained minimizer `uStar ∈ C` of an
     `m`-strongly convex function `g` on a convex set `C` in an arbitrary real normed space.
   - `Optimization.StrongConvexOn.eq_of_isMinOn`: uniqueness of constrained minimizers when `0 < m`.
   - `Optimization.StrongConvexOn.existsUnique_isMinOn`: existence and uniqueness of a global
     minimizer on any nonempty closed convex subset `C` of a proper real normed space when `0 < m`
     and `ContinuousOn g C`, proved via spherical coercivity without differentiability.
2. **Blockwise minimizers**:
   - `Optimization.IsBlockwiseMinimizer`, `Optimization.isBlockwiseMinimizer_def`,
     `Optimization.isBlockwiseMinimizer_iff`, and `Optimization.IsMinOn.isBlockwiseMinimizer`:
     coordinatewise optimality on arbitrary indexed product spaces `∀ i : ι, E i`.
3. **Cyclic block coordinate descent operators and sweeps**:
   - `Optimization.HasStronglyConvexBlocks`, `Optimization.hasStronglyConvexBlocks_def`,
     `Optimization.hasStronglyConvexBlocks_iff`: uniform blockwise strong convexity, closedness,
     nonemptiness, and joint continuity on `Set.pi Set.univ C`.
   - `Optimization.blockUpdate`, `Optimization.blockUpdate_def`,
     `Optimization.blockUpdate_apply_self_eq`, `Optimization.blockUpdate_apply_ne`,
     `Optimization.blockUpdate_mem`, `Optimization.isMinOn_blockUpdate_apply`,
     `Optimization.f_blockUpdate_add_le`: single-block exact minimization update, coordinate
     preservation, uniqueness characterization, and single-block quadratic decrease.
   - `Optimization.cyclicPartialSweep`, `Optimization.cyclicPartialSweep_def`,
     `Optimization.cyclicPartialSweep_zero`, `Optimization.cyclicPartialSweep_succ`,
     `Optimization.cyclicSweep`, `Optimization.cyclicSweep_def`,
     `Optimization.cyclicPartialSweep_eq_cyclicSweep`, `Optimization.cyclicBCDIter`,
     `Optimization.cyclicBCDIter_def`, `Optimization.cyclicBCDIter_zero`,
     `Optimization.cyclicBCDIter_succ`: partial sweeps, full cyclic sweeps, and iterates.
4. **Sufficient decrease, fixed points, asymptotic regularity, and Tseng's convergence theorem**:
   - `Optimization.cyclicSweep_mem`, `Optimization.cyclicBCDIter_mem`,
     `Optimization.sum_half_mul_norm_sub_sq_le_f_sub_cyclicSweep`,
     `Optimization.f_cyclicSweep_le`, `Optimization.antitone_f_cyclicBCDIter`: feasibility
     invariance, full-sweep quadratic sufficient decrease across all `M` blocks simultaneously, and
     monotone objective descent.
   - `Optimization.cyclicSweep_eq_self_iff_isBlockwiseMinimizer`,
     `Optimization.f_cyclicSweep_eq_iff_isBlockwiseMinimizer`: fixed-point and zero-progress
     characterizations of blockwise minimizers.
   - `Optimization.tendsto_f_sub_cyclicBCDIter_succ`,
     `Optimization.tendsto_norm_cyclicBCDIter_succ_sub`,
     `Optimization.tendsto_norm_cyclicPartialSweep_succ_sub`,
     `Optimization.exists_f_sub_cyclicBCDIter_succ_lt`: asymptotic regularity of objective gaps
     and block steps and finite-tolerance stopping when `f` is bounded below on the feasible box.
   - `Optimization.isBlockwiseMinimizer_of_tendsto_subseq`,
     `Optimization.isBlockwiseMinimizer_of_mapClusterPt`,
     `Optimization.exists_clusterPt_isBlockwiseMinimizer_of_isBounded_sublevel`: Tseng's
     cluster-point stationarity theorem and sublevel-bounded cluster-point existence on proper
     normed spaces.
5. **Nonconvex coupled witness and nonsmooth convexity sharpness**:
   - `Optimization.exists_stronglyConvexBlocks_stationary_not_globalMin`: nonconvex coupled
     objective on `[0, ∞) × [0, ∞)` with strongly convex blocks where `(0, 0)` is a fixed point
     and blockwise minimizer but not a global minimizer.
   - `Optimization.exists_convex_blockwiseMinimizer_not_globalMin`: nonsmooth jointly convex
     objective on `ℝ × ℝ` where `(0, 0)` is a blockwise minimizer without uniqueness or global
     optimality.

## Main declarations

- `Optimization.StrongConvexOn.add_half_mul_norm_sub_sq_le_of_isMinOn`,
  `Optimization.StrongConvexOn.eq_of_isMinOn`,
  `Optimization.StrongConvexOn.existsUnique_isMinOn`.
- `Optimization.IsBlockwiseMinimizer`, `Optimization.isBlockwiseMinimizer_def`,
  `Optimization.isBlockwiseMinimizer_iff`, `Optimization.IsMinOn.isBlockwiseMinimizer`.
- `Optimization.HasStronglyConvexBlocks`, `Optimization.hasStronglyConvexBlocks_def`,
  `Optimization.hasStronglyConvexBlocks_iff`, `Optimization.blockUpdate`,
  `Optimization.blockUpdate_def`, `Optimization.blockUpdate_apply_self_eq`,
  `Optimization.blockUpdate_apply_ne`, `Optimization.blockUpdate_mem`,
  `Optimization.isMinOn_blockUpdate_apply`, `Optimization.f_blockUpdate_add_le`.
- `Optimization.cyclicPartialSweep`, `Optimization.cyclicPartialSweep_def`,
  `Optimization.cyclicPartialSweep_zero`, `Optimization.cyclicPartialSweep_succ`,
  `Optimization.cyclicSweep`, `Optimization.cyclicSweep_def`,
  `Optimization.cyclicPartialSweep_eq_cyclicSweep`, `Optimization.cyclicBCDIter`,
  `Optimization.cyclicBCDIter_def`, `Optimization.cyclicBCDIter_zero`,
  `Optimization.cyclicBCDIter_succ`.
- `Optimization.cyclicSweep_mem`, `Optimization.cyclicBCDIter_mem`,
  `Optimization.sum_half_mul_norm_sub_sq_le_f_sub_cyclicSweep`,
  `Optimization.f_cyclicSweep_le`, `Optimization.antitone_f_cyclicBCDIter`,
  `Optimization.cyclicSweep_eq_self_iff_isBlockwiseMinimizer`,
  `Optimization.f_cyclicSweep_eq_iff_isBlockwiseMinimizer`.
- `Optimization.tendsto_f_sub_cyclicBCDIter_succ`,
  `Optimization.tendsto_norm_cyclicBCDIter_succ_sub`,
  `Optimization.tendsto_norm_cyclicPartialSweep_succ_sub`,
  `Optimization.exists_f_sub_cyclicBCDIter_succ_lt`,
  `Optimization.isBlockwiseMinimizer_of_tendsto_subseq`,
  `Optimization.isBlockwiseMinimizer_of_mapClusterPt`,
  `Optimization.exists_clusterPt_isBlockwiseMinimizer_of_isBounded_sublevel`.
- `Optimization.exists_stronglyConvexBlocks_stationary_not_globalMin`,
  `Optimization.exists_convex_blockwiseMinimizer_not_globalMin`.
-/

public section

open Filter Set
open scoped Topology

namespace Optimization

/-! ### 1. Constrained Strong Convexity Attainment and Quadratic Growth -/

section StrongConvexMin

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Constrained strong convexity quadratic growth**: if `g` is `m`-strongly convex on a convex
set `C` in a real normed space and `uStar ∈ C` minimizes `g` over `C`, then for every `u ∈ C`,
`g uStar + (m / 2) * ‖u - uStar‖ ^ 2 ≤ g u`. -/
theorem StrongConvexOn.add_half_mul_norm_sub_sq_le_of_isMinOn {C : Set F} {m : ℝ} {g : F → ℝ}
    (hg : StrongConvexOn C m g) {uStar : F} (huStar : uStar ∈ C) (hmin : IsMinOn g C uStar)
    {u : F} (hu : u ∈ C) :
    g uStar + (m / 2) * ‖u - uStar‖ ^ 2 ≤ g u := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      g uStar + (1 - t) * (m / 2 * ‖u - uStar‖ ^ 2) ≤ g u := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hmem : (1 - t) • uStar + t • u ∈ C :=
      hg.1 huStar hu (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hle : g uStar ≤ g ((1 - t) • uStar + t • u) := hmin hmem
    have hsc := hg.2 huStar hu (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, norm_sub_rev uStar u] at hsc
    have hmul : t * (g uStar + (1 - t) * (m / 2 * ‖u - uStar‖ ^ 2)) ≤ t * g u := by linarith
    exact le_of_mul_le_mul_left hmul ht0
  have htend : Tendsto (fun t : ℝ ↦ g uStar + (1 - t) * (m / 2 * ‖u - uStar‖ ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (g uStar + (1 - 0) * (m / 2 * ‖u - uStar‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hlim := le_of_tendsto htend hev
  simpa using hlim

/-- **Uniqueness of constrained strongly convex minimizers**: if `0 < m` and `g` is `m`-strongly
convex on `C`, any two minimizers `u₁, u₂ ∈ C` of `g` over `C` coincide. -/
theorem StrongConvexOn.eq_of_isMinOn {C : Set F} {m : ℝ} {g : F → ℝ}
    (hg : StrongConvexOn C m g) (hm : 0 < m) {u₁ u₂ : F}
    (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C) (hmin₁ : IsMinOn g C u₁) (hmin₂ : IsMinOn g C u₂) :
    u₁ = u₂ := by
  have hq := StrongConvexOn.add_half_mul_norm_sub_sq_le_of_isMinOn hg hu₁ hmin₁ hu₂
  have hle : g u₂ ≤ g u₁ := hmin₂ hu₁
  have hpos : 0 < m / 2 := half_pos hm
  have hsq : ‖u₂ - u₁‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hpos
  have hnorm : ‖u₂ - u₁‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

private lemma strongConvexOn_spherical_growth {C : Set F} {m : ℝ} {g : F → ℝ}
    (hg : StrongConvexOn C m g) {u₀ : F} (hu₀ : u₀ ∈ C) {B : ℝ}
    (hB : ∀ w ∈ C ∩ Metric.closedBall u₀ 1, B ≤ g w) {u : F} (hu : u ∈ C)
    (hnorm : 1 ≤ ‖u - u₀‖) :
    g u₀ + (B - g u₀) * ‖u - u₀‖ + (1 - 1 / ‖u - u₀‖) * (m / 2) * ‖u - u₀‖ ^ 2 ≤ g u := by
  have hr_pos : 0 < ‖u - u₀‖ := lt_of_lt_of_le zero_lt_one hnorm
  set t : ℝ := 1 / ‖u - u₀‖
  have ht_pos : 0 < t := one_div_pos.mpr hr_pos
  have ht_le : t ≤ 1 := div_le_one_of_le₀ hnorm hr_pos.le
  set w : F := (1 - t) • u₀ + t • u
  have hw_C : w ∈ C := hg.1 hu₀ hu (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
  have hw_sub : w - u₀ = t • (u - u₀) := by
    dsimp only [w]
    rw [sub_smul, one_smul, sub_add_eq_add_sub, add_sub_assoc, ← smul_sub, add_comm,
      add_sub_cancel_right]
  have hw_ball : w ∈ Metric.closedBall u₀ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, hw_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    dsimp only [t]
    rw [one_div_mul_cancel hr_pos.ne']
  have hBw : B ≤ g w := hB w ⟨hw_C, hw_ball⟩
  have hsc := hg.2 hu₀ hu (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul, norm_sub_rev u₀ u] at hsc
  have hmul :
      t * (g u₀ + (B - g u₀) * ‖u - u₀‖ + (1 - t) * (m / 2) * ‖u - u₀‖ ^ 2) ≤ t * g u := by
    have htr : t * ‖u - u₀‖ = 1 := one_div_mul_cancel hr_pos.ne'
    have hstep1 :
        t * (g u₀ + (B - g u₀) * ‖u - u₀‖ + (1 - t) * (m / 2) * ‖u - u₀‖ ^ 2) =
          t * g u₀ + (B - g u₀) * (t * ‖u - u₀‖) +
            (1 - t) * t * (m / 2 * ‖u - u₀‖ ^ 2) := by ring
    have hstep2 :
        t * g u₀ + (B - g u₀) * (t * ‖u - u₀‖) + (1 - t) * t * (m / 2 * ‖u - u₀‖ ^ 2) =
          B - (1 - t) * g u₀ + (1 - t) * t * (m / 2 * ‖u - u₀‖ ^ 2) := by
      rw [htr]; ring
    have hstep3 :
        g w - (1 - t) * g u₀ + (1 - t) * t * (m / 2 * ‖u - u₀‖ ^ 2) ≤ t * g u := by
      have hw_def : g ((1 - t) • u₀ + t • u) = g w := rfl
      rw [hw_def] at hsc
      linarith
    linarith
  exact le_of_mul_le_mul_left hmul ht_pos

/-- **Existence and uniqueness of constrained strongly convex minimizers**: on a proper real
normed space `F`, every continuous `m`-strongly convex function `g` (`0 < m`) on a nonempty closed
convex subset `C` attains a unique global minimum on `C`. -/
theorem StrongConvexOn.existsUnique_isMinOn [ProperSpace F] {C : Set F} {m : ℝ} {g : F → ℝ}
    (hg : StrongConvexOn C m g) (hne : C.Nonempty) (hC : IsClosed C) (hm : 0 < m)
    (hcont : ContinuousOn g C) :
    ∃! uStar, uStar ∈ C ∧ IsMinOn g C uStar := by
  obtain ⟨u₀, hu₀⟩ := hne
  set K₀ : Set F := C ∩ Metric.closedBall u₀ 1
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_closedBall u₀ 1).inter_left hC
  have hK₀_ne : K₀.Nonempty := ⟨u₀, hu₀, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨w₀, hw₀K, hw₀_min⟩ := hK₀_comp.exists_isMinOn hK₀_ne (hcont.mono inter_subset_left)
  set B : ℝ := g w₀
  have hB : ∀ w ∈ K₀, B ≤ g w := fun w hw ↦ hw₀_min hw
  set L : Set F := {u ∈ C | g u ≤ g u₀}
  have hL_cl : IsClosed L := by
    have heq : L = C ∩ g ⁻¹' Iic (g u₀) := rfl
    rw [heq]
    exact hcont.preimage_isClosed_of_isClosed hC isClosed_Iic
  have hL_bdd : Bornology.IsBounded L := by
    rw [Metric.isBounded_iff_subset_closedBall u₀]
    set R : ℝ := max 2 (4 * |B - g u₀| / m + 2)
    refine ⟨R, fun u huL ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_cases h2 : ‖u - u₀‖ ≤ 2
    · exact h2.trans (le_max_left _ _)
    · push Not at h2
      have h1 : 1 ≤ ‖u - u₀‖ := by linarith
      have hgrowth := strongConvexOn_spherical_growth hg hu₀ hB huL.1 h1
      have hgu : g u ≤ g u₀ := huL.2
      have hr_pos : 0 < ‖u - u₀‖ := zero_lt_one.trans_le h1
      have hinv : 1 / ‖u - u₀‖ ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) h2.le
      have hsub1 : 1 / 2 ≤ 1 - 1 / ‖u - u₀‖ := by linarith
      have hquad : (1 / 2) * (m / 2) * ‖u - u₀‖ ^ 2 ≤
          (1 - 1 / ‖u - u₀‖) * (m / 2) * ‖u - u₀‖ ^ 2 := by
        have hpos : 0 ≤ (m / 2) * ‖u - u₀‖ ^ 2 := by positivity
        nlinarith
      have hlin_abs : -(|B - g u₀| * ‖u - u₀‖) ≤ (B - g u₀) * ‖u - u₀‖ := by
        have habs : |(B - g u₀) * ‖u - u₀‖| = |B - g u₀| * ‖u - u₀‖ := by
          rw [abs_mul, abs_of_pos hr_pos]
        linarith [neg_abs_le ((B - g u₀) * ‖u - u₀‖)]
      have hbound1 : (m / 4) * ‖u - u₀‖ ^ 2 ≤ |B - g u₀| * ‖u - u₀‖ := by
        linarith
      have hbound2 : (m / 4) * ‖u - u₀‖ ≤ |B - g u₀| := by
        have : ‖u - u₀‖ * ((m / 4) * ‖u - u₀‖) ≤ ‖u - u₀‖ * |B - g u₀| := by linarith
        exact le_of_mul_le_mul_left this hr_pos
      have hbound3 : ‖u - u₀‖ ≤ 4 * |B - g u₀| / m := by
        rw [le_div_iff₀ hm]
        linarith
      exact hbound3.trans ((le_add_of_nonneg_right (by norm_num)).trans (le_max_right _ _))
  have hL_comp : IsCompact L := Metric.isCompact_of_isClosed_isBounded hL_cl hL_bdd
  have hL_ne : L.Nonempty := ⟨u₀, hu₀, le_rfl⟩
  obtain ⟨uStar, huStarL, hminL⟩ := hL_comp.exists_isMinOn hL_ne (hcont.mono fun _ hu ↦ hu.1)
  have hminC : IsMinOn g C uStar := isMinOn_iff.mpr fun u hu ↦ by
    rcases le_or_gt (g u) (g u₀) with hle | hgt
    · exact isMinOn_iff.mp hminL u ⟨hu, hle⟩
    · exact (isMinOn_iff.mp hminL u₀ ⟨hu₀, le_rfl⟩).trans hgt.le
  exact ⟨uStar, ⟨huStarL.1, hminC⟩,
    fun u ⟨hu, hmin⟩ ↦ StrongConvexOn.eq_of_isMinOn hg hm hu huStarL.1 hmin hminC⟩

end StrongConvexMin

/-! ### 2. Blockwise Minimizers on Product Spaces -/

section BlockwiseMin

variable {ι : Type*} [DecidableEq ι] {E : ι → Type*}

/-- A point `x : ∀ i, E i` is a *blockwise minimizer* (coordinatewise Nash equilibrium) of
`f : (∀ i, E i) → ℝ` over the product box `Set.pi Set.univ C` if `x i ∈ C i` for every `i` and
for each block `i`, `x i` minimizes the slice `u ↦ f (Function.update x i u)` over `C i`. -/
@[expose] def IsBlockwiseMinimizer (C : ∀ i, Set (E i)) (f : (∀ i, E i) → ℝ)
    (x : ∀ i, E i) : Prop :=
  (∀ i, x i ∈ C i) ∧ ∀ i, IsMinOn (fun u ↦ f (Function.update x i u)) (C i) (x i)

/-- Definitional unfolding of `Optimization.IsBlockwiseMinimizer`. -/
theorem isBlockwiseMinimizer_def (C : ∀ i, Set (E i)) (f : (∀ i, E i) → ℝ) (x : ∀ i, E i) :
    IsBlockwiseMinimizer C f x =
      ((∀ i, x i ∈ C i) ∧ ∀ i, IsMinOn (fun u ↦ f (Function.update x i u)) (C i) (x i)) :=
  rfl

/-- Characterization of `Optimization.IsBlockwiseMinimizer`. -/
@[simp]
theorem isBlockwiseMinimizer_iff {C : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ} {x : ∀ i, E i} :
    IsBlockwiseMinimizer C f x ↔
      (∀ i, x i ∈ C i) ∧ ∀ i, IsMinOn (fun u ↦ f (Function.update x i u)) (C i) (x i) :=
  Iff.rfl

/-- Every global minimizer of `f` over the Cartesian product box `Set.pi Set.univ C` is a
blockwise minimizer. -/
theorem IsMinOn.isBlockwiseMinimizer {C : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ} {x : ∀ i, E i}
    (hx : x ∈ Set.pi Set.univ C) (hmin : IsMinOn f (Set.pi Set.univ C) x) :
    IsBlockwiseMinimizer C f x := by
  refine ⟨fun i ↦ hx i trivial, fun i ↦ isMinOn_iff.mpr fun u hu ↦ ?_⟩
  have hupd : Function.update x i u ∈ Set.pi Set.univ C := by
    intro j _
    by_cases hji : j = i
    · subst hji; simpa using hu
    · rw [Function.update_of_ne hji]; exact hx j trivial
  simpa [Function.update_eq_self] using hmin hupd

end BlockwiseMin

/-! ### 3. Cyclic Block Coordinate Descent Operators and Sweeps -/

section CyclicBCDDefs

variable {M : ℕ} {E : Fin M → Type*} [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]

/-- Uniform blockwise strong convexity structure for cyclic block coordinate descent on
`Set.pi Set.univ C`: each block constraint `C b` is nonempty and closed, each block modulus `m b`
is strictly positive, `f` is continuous on `Set.pi Set.univ C`, and at every feasible point `x`,
the `b`-th coordinate slice `u ↦ f (Function.update x b u)` is `(m b)`-strongly convex on `C b`. -/
@[expose] def HasStronglyConvexBlocks (C : ∀ b : Fin M, Set (E b)) (m : Fin M → ℝ)
    (f : (∀ b, E b) → ℝ) : Prop :=
  (∀ b, (C b).Nonempty) ∧
    (∀ b, IsClosed (C b)) ∧
    (∀ b, 0 < m b) ∧
    ContinuousOn f (Set.pi Set.univ C) ∧
    ∀ x ∈ Set.pi Set.univ C, ∀ b, StrongConvexOn (C b) (m b) (fun u ↦ f (Function.update x b u))

/-- Definitional unfolding of `Optimization.HasStronglyConvexBlocks`. -/
theorem hasStronglyConvexBlocks_def (C : ∀ b : Fin M, Set (E b)) (m : Fin M → ℝ)
    (f : (∀ b, E b) → ℝ) :
    HasStronglyConvexBlocks C m f =
      ((∀ b, (C b).Nonempty) ∧
        (∀ b, IsClosed (C b)) ∧
        (∀ b, 0 < m b) ∧
        ContinuousOn f (Set.pi Set.univ C) ∧
        ∀ x ∈ Set.pi Set.univ C, ∀ b,
          StrongConvexOn (C b) (m b) (fun u ↦ f (Function.update x b u))) :=
  rfl

/-- Characterization of `Optimization.HasStronglyConvexBlocks`. -/
@[simp]
theorem hasStronglyConvexBlocks_iff {C : ∀ b : Fin M, Set (E b)} {m : Fin M → ℝ}
    {f : (∀ b, E b) → ℝ} :
    HasStronglyConvexBlocks C m f ↔
      (∀ b, (C b).Nonempty) ∧
        (∀ b, IsClosed (C b)) ∧
        (∀ b, 0 < m b) ∧
        ContinuousOn f (Set.pi Set.univ C) ∧
        ∀ x ∈ Set.pi Set.univ C, ∀ b,
          StrongConvexOn (C b) (m b) (fun u ↦ f (Function.update x b u)) :=
  Iff.rfl

omit [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)] in
private lemma update_mem_pi_univ {C : ∀ b : Fin M, Set (E b)} {x : ∀ b, E b}
    (hx : x ∈ Set.pi Set.univ C) (b : Fin M) {u : E b} (hu : u ∈ C b) :
    Function.update x b u ∈ Set.pi Set.univ C := by
  intro j _
  by_cases hjb : j = b
  · subst hjb; simpa using hu
  · rw [Function.update_of_ne hjb]; exact hx j trivial

omit [∀ b, NormedSpace ℝ (E b)] in
private lemma continuousOn_slice_of_continuousOn_pi {C : ∀ b : Fin M, Set (E b)}
    {f : (∀ b, E b) → ℝ} (hcont : ContinuousOn f (Set.pi Set.univ C))
    {x : ∀ b, E b} (hx : x ∈ Set.pi Set.univ C) (b : Fin M) :
    ContinuousOn (fun u : E b ↦ f (Function.update x b u)) (C b) := by
  have hupd_cont : Continuous (fun u : E b ↦ Function.update x b u) := by
    refine continuous_pi fun j ↦ ?_
    by_cases hjb : j = b
    · subst hjb
      have heq : (fun u : E j ↦ Function.update x j u j) = id := by ext u; simp
      rw [heq]; exact continuous_id
    · have heq : (fun u : E b ↦ Function.update x b u j) = fun _ ↦ x j := by
        ext u; exact Function.update_of_ne hjb u x
      rw [heq]; exact continuous_const
  exact hcont.comp hupd_cont.continuousOn fun u hu ↦ update_mem_pi_univ hx b hu

private lemma existsUnique_block_min [∀ b, ProperSpace (E b)]
    {C : ∀ b : Fin M, Set (E b)} {m : Fin M → ℝ} {f : (∀ b, E b) → ℝ}
    (hf : HasStronglyConvexBlocks C m f) {x : ∀ b, E b} (hx : x ∈ Set.pi Set.univ C)
    (b : Fin M) :
    ∃! uStar, uStar ∈ C b ∧ IsMinOn (fun u ↦ f (Function.update x b u)) (C b) uStar :=
  StrongConvexOn.existsUnique_isMinOn (hf.2.2.2.2 x hx b) (hf.1 b) (hf.2.1 b) (hf.2.2.1 b)
    (continuousOn_slice_of_continuousOn_pi hf.2.2.2.1 hx b)

end CyclicBCDDefs

section CyclicBCDOperators

variable {M : ℕ} {E : Fin M → Type*}

/-- Exact single-block minimization update: if `u ↦ f (Function.update x b u)` attains a minimum on
`C b`, update coordinate `b` to a chosen minimizer; otherwise leave `x` unchanged. -/
noncomputable def blockUpdate (C : ∀ b : Fin M, Set (E b)) (f : (∀ b, E b) → ℝ) (b : Fin M)
    (x : ∀ b, E b) : ∀ b, E b :=
  @dite _ (∃ u ∈ C b, IsMinOn (fun u' ↦ f (Function.update x b u')) (C b) u)
    (Classical.dec _)
    (fun h ↦ Function.update x b (Classical.choose h))
    (fun _ ↦ x)

/-- Definitional unfolding of `Optimization.blockUpdate`. -/
theorem blockUpdate_def (C : ∀ b : Fin M, Set (E b)) (f : (∀ b, E b) → ℝ) (b : Fin M)
    (x : ∀ b, E b) :
    blockUpdate C f b x =
      @dite _ (∃ u ∈ C b, IsMinOn (fun u' ↦ f (Function.update x b u')) (C b) u)
        (Classical.dec _)
        (fun h ↦ Function.update x b (Classical.choose h))
        (fun _ ↦ x) := by
  rfl

/-- `blockUpdate C f b x` leaves every block `j ≠ b` unchanged. -/
@[simp]
theorem blockUpdate_apply_ne (C : ∀ b : Fin M, Set (E b)) (f : (∀ b, E b) → ℝ) (b : Fin M)
    (x : ∀ b, E b) {j : Fin M} (hjb : j ≠ b) :
    blockUpdate C f b x j = x j := by
  rw [blockUpdate_def]
  split_ifs with h
  · exact Function.update_of_ne hjb _ _
  · rfl

/-- `blockUpdate` preserves feasibility in the product box `Set.pi Set.univ C`. -/
theorem blockUpdate_mem {C : ∀ b : Fin M, Set (E b)} (f : (∀ b, E b) → ℝ) (b : Fin M)
    {x : ∀ b, E b} (hx : x ∈ Set.pi Set.univ C) :
    blockUpdate C f b x ∈ Set.pi Set.univ C := by
  rw [blockUpdate_def]
  split_ifs with h
  · intro j _
    by_cases hjb : j = b
    · subst hjb; simpa using (Classical.choose_spec h).1
    · rw [Function.update_of_ne hjb]; exact hx j trivial
  · exact hx

/-- When the `b`-th block subproblem at `x` admits a minimizer on `C b`, the updated `b`-th
coordinate `blockUpdate C f b x b` lies in `C b` and minimizes `u ↦ f (Function.update x b u)` over
`C b`. -/
theorem isMinOn_blockUpdate_apply {C : ∀ b : Fin M, Set (E b)} {f : (∀ b, E b) → ℝ} {b : Fin M}
    {x : ∀ b, E b}
    (hex : ∃ u ∈ C b, IsMinOn (fun u' ↦ f (Function.update x b u')) (C b) u) :
    blockUpdate C f b x b ∈ C b ∧
      IsMinOn (fun u' ↦ f (Function.update x b u')) (C b) (blockUpdate C f b x b) := by
  rw [blockUpdate_def]
  split
  · next h => simpa using Classical.choose_spec h
  · next h => exact False.elim (h hex)

/-- Partial cyclic sweep updating the first `r` blocks `0, 1, …, r - 1` sequentially. -/
@[expose] noncomputable def cyclicPartialSweep (C : ∀ b : Fin M, Set (E b)) (f : (∀ b, E b) → ℝ)
    (x : ∀ b, E b) : ℕ → ∀ b, E b
  | 0 => x
  | r + 1 =>
    if hr : r < M then
      blockUpdate C f ⟨r, hr⟩ (cyclicPartialSweep C f x r)
    else
      cyclicPartialSweep C f x r

/-- Definitional unfolding of `Optimization.cyclicPartialSweep`. -/
theorem cyclicPartialSweep_def (C : ∀ b : Fin M, Set (E b)) (f : (∀ b, E b) → ℝ)
    (x : ∀ b, E b) (r : ℕ) :
    cyclicPartialSweep C f x r =
      Nat.rec x (fun k acc ↦
        if hk : k < M then blockUpdate C f ⟨k, hk⟩ acc else acc) r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [cyclicPartialSweep, ih]

/-- Zero-step partial cyclic sweep returns the starting point `x`. -/
@[simp]
theorem cyclicPartialSweep_zero (C : ∀ b : Fin M, Set (E b)) (f : (∀ b, E b) → ℝ)
    (x : ∀ b, E b) :
    cyclicPartialSweep C f x 0 = x :=
  rfl

/-- Step recurrence for `Optimization.cyclicPartialSweep` at index `r < M`. -/
@[simp]
theorem cyclicPartialSweep_succ (C : ∀ b : Fin M, Set (E b)) (f : (∀ b, E b) → ℝ)
    (x : ∀ b, E b) {r : ℕ} (hr : r < M) :
    cyclicPartialSweep C f x (r + 1) =
      blockUpdate C f ⟨r, hr⟩ (cyclicPartialSweep C f x r) := by
  simp [cyclicPartialSweep, hr]

/-- One full cyclic block coordinate descent sweep across all `M` blocks `0, …, M - 1`. -/
@[expose] noncomputable def cyclicSweep (C : ∀ b : Fin M, Set (E b)) (f : (∀ b, E b) → ℝ)
    (x : ∀ b, E b) : ∀ b, E b :=
  cyclicPartialSweep C f x M

/-- Definitional unfolding of `Optimization.cyclicSweep`. -/
theorem cyclicSweep_def (C : ∀ b : Fin M, Set (E b)) (f : (∀ b, E b) → ℝ) (x : ∀ b, E b) :
    cyclicSweep C f x = cyclicPartialSweep C f x M :=
  rfl

/-- Identity between `cyclicPartialSweep C f x M` and `cyclicSweep C f x`. -/
@[simp]
theorem cyclicPartialSweep_eq_cyclicSweep (C : ∀ b : Fin M, Set (E b)) (f : (∀ b, E b) → ℝ)
    (x : ∀ b, E b) :
    cyclicPartialSweep C f x M = cyclicSweep C f x :=
  rfl

/-- Trajectory of cyclic block coordinate descent initialized at `x₀`. -/
@[expose] noncomputable def cyclicBCDIter (C : ∀ b : Fin M, Set (E b)) (f : (∀ b, E b) → ℝ)
    (x₀ : ∀ b, E b) (k : ℕ) : ∀ b, E b :=
  (cyclicSweep C f)^[k] x₀

/-- Definitional unfolding of `Optimization.cyclicBCDIter`. -/
theorem cyclicBCDIter_def (C : ∀ b : Fin M, Set (E b)) (f : (∀ b, E b) → ℝ)
    (x₀ : ∀ b, E b) (k : ℕ) :
    cyclicBCDIter C f x₀ k = (cyclicSweep C f)^[k] x₀ :=
  rfl

/-- Initial iterate of cyclic block coordinate descent. -/
@[simp]
theorem cyclicBCDIter_zero (C : ∀ b : Fin M, Set (E b)) (f : (∀ b, E b) → ℝ) (x₀ : ∀ b, E b) :
    cyclicBCDIter C f x₀ 0 = x₀ :=
  rfl

/-- Recursive step of cyclic block coordinate descent. -/
@[simp]
theorem cyclicBCDIter_succ (C : ∀ b : Fin M, Set (E b)) (f : (∀ b, E b) → ℝ)
    (x₀ : ∀ b, E b) (k : ℕ) :
    cyclicBCDIter C f x₀ (k + 1) = cyclicSweep C f (cyclicBCDIter C f x₀ k) := by
  rw [cyclicBCDIter_def, Function.iterate_succ_apply', cyclicBCDIter_def]

end CyclicBCDOperators

/-! ### 4. Sufficient Decrease, Fixed Points, and Tseng's Convergence Theorem -/

section CyclicBCDFeasibility

variable {M : ℕ} {E : Fin M → Type*}

private lemma cyclicPartialSweep_mem {C : ∀ b : Fin M, Set (E b)} (f : (∀ b, E b) → ℝ)
    {x : ∀ b, E b} (hx : x ∈ Set.pi Set.univ C) (r : ℕ) :
    cyclicPartialSweep C f x r ∈ Set.pi Set.univ C := by
  induction r with
  | zero => exact hx
  | succ r ih =>
    dsimp only [cyclicPartialSweep]
    split_ifs with hr
    · exact blockUpdate_mem f ⟨r, hr⟩ ih
    · exact ih

/-- Feasibility invariance of one full cyclic sweep. -/
theorem cyclicSweep_mem {C : ∀ b : Fin M, Set (E b)} (f : (∀ b, E b) → ℝ)
    {x : ∀ b, E b} (hx : x ∈ Set.pi Set.univ C) :
    cyclicSweep C f x ∈ Set.pi Set.univ C :=
  cyclicPartialSweep_mem f hx M

/-- All-time feasibility of cyclic block coordinate descent iterates. -/
theorem cyclicBCDIter_mem {C : ∀ b : Fin M, Set (E b)} (f : (∀ b, E b) → ℝ)
    {x₀ : ∀ b, E b} (hx₀ : x₀ ∈ Set.pi Set.univ C) (k : ℕ) :
    cyclicBCDIter C f x₀ k ∈ Set.pi Set.univ C := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    rw [cyclicBCDIter_succ]
    exact cyclicSweep_mem f ih

private lemma cyclicPartialSweep_apply_of_le {C : ∀ b : Fin M, Set (E b)} (f : (∀ b, E b) → ℝ)
    (x : ∀ b, E b) {r : ℕ} {b : Fin M} (hr : r ≤ b.1) :
    cyclicPartialSweep C f x r b = x b := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hrM : r < M := by omega
    rw [cyclicPartialSweep_succ C f x hrM, blockUpdate_apply_ne]
    · exact ih (Nat.le_of_succ_le hr)
    · intro heq
      have : b.1 = r := congrArg Fin.val heq
      omega

private lemma cyclicPartialSweep_apply_of_gt {C : ∀ b : Fin M, Set (E b)} (f : (∀ b, E b) → ℝ)
    (x : ∀ b, E b) {r : ℕ} {b : Fin M} (hr : b.1 < r) :
    cyclicPartialSweep C f x r b = cyclicPartialSweep C f x (b.1 + 1) b := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases heq : b.1 = r
    · subst heq; rfl
    · have hlt : b.1 < r := by omega
      by_cases hrM : r < M
      · rw [cyclicPartialSweep_succ C f x hrM, blockUpdate_apply_ne]
        · exact ih hlt
        · intro hfin
          have : b.1 = r := congrArg Fin.val hfin
          omega
      · have hnot : cyclicPartialSweep C f x (r + 1) = cyclicPartialSweep C f x r := by
          dsimp only [cyclicPartialSweep]
          split_ifs
          rfl
        rw [hnot]
        exact ih hlt

private lemma cyclicSweep_apply_eq_partial {C : ∀ b : Fin M, Set (E b)} (f : (∀ b, E b) → ℝ)
    (x : ∀ b, E b) (b : Fin M) :
    cyclicSweep C f x b = cyclicPartialSweep C f x (b.1 + 1) b :=
  cyclicPartialSweep_apply_of_gt f x b.2

end CyclicBCDFeasibility

section CyclicBCDConvergence

variable {M : ℕ} {E : Fin M → Type*} [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]

/-- Under `HasStronglyConvexBlocks`, `blockUpdate C f b x` coincides with
`Function.update x b uStar` whenever `uStar ∈ C b` minimizes `u ↦ f (Function.update x b u)`. -/
theorem blockUpdate_apply_self_eq
    {C : ∀ b : Fin M, Set (E b)} {m : Fin M → ℝ} {f : (∀ b, E b) → ℝ}
    (hf : HasStronglyConvexBlocks C m f) {x : ∀ b, E b} (hx : x ∈ Set.pi Set.univ C)
    (b : Fin M) {uStar : E b} (huStar : uStar ∈ C b)
    (hmin : IsMinOn (fun u ↦ f (Function.update x b u)) (C b) uStar) :
    blockUpdate C f b x b = uStar := by
  obtain ⟨hmem, hmin_upd⟩ := isMinOn_blockUpdate_apply ⟨uStar, huStar, hmin⟩
  exact StrongConvexOn.eq_of_isMinOn (hf.2.2.2.2 x hx b) (hf.2.2.1 b) hmem huStar hmin_upd hmin

/-- Single-block quadratic sufficient decrease: for `x ∈ Set.pi Set.univ C`, updating block `b`
reduces `f` by at least `(m b / 2) * ‖blockUpdate C f b x b - x b‖ ^ 2`. -/
theorem f_blockUpdate_add_le [∀ b, ProperSpace (E b)]
    {C : ∀ b : Fin M, Set (E b)} {m : Fin M → ℝ} {f : (∀ b, E b) → ℝ}
    (hf : HasStronglyConvexBlocks C m f) {x : ∀ b, E b} (hx : x ∈ Set.pi Set.univ C)
    (b : Fin M) :
    f (blockUpdate C f b x) + (m b / 2) * ‖blockUpdate C f b x b - x b‖ ^ 2 ≤ f x := by
  obtain ⟨uStar, ⟨huStar, hmin⟩, _⟩ := existsUnique_block_min hf hx b
  obtain ⟨hmem_upd, hmin_upd⟩ := isMinOn_blockUpdate_apply ⟨uStar, huStar, hmin⟩
  have hq := StrongConvexOn.add_half_mul_norm_sub_sq_le_of_isMinOn
    (hf.2.2.2.2 x hx b) hmem_upd hmin_upd (hx b trivial)
  have hupd_eq : Function.update x b (blockUpdate C f b x b) = blockUpdate C f b x := by
    ext j
    by_cases hjb : j = b
    · subst hjb; simp
    · simp [hjb]
  rw [hupd_eq, Function.update_eq_self] at hq
  rwa [norm_sub_rev] at hq

private lemma sum_partial_quad_le [∀ b, ProperSpace (E b)]
    {C : ∀ b : Fin M, Set (E b)} {m : Fin M → ℝ} {f : (∀ b, E b) → ℝ}
    (hf : HasStronglyConvexBlocks C m f) {x : ∀ b, E b} (hx : x ∈ Set.pi Set.univ C)
    {r : ℕ} (hr : r ≤ M) :
    (∑ i : Fin r,
      (m ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ / 2) *
        ‖cyclicSweep C f x ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ -
          x ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩‖ ^ 2) ≤
      f x - f (cyclicPartialSweep C f x r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    have hr_le : r ≤ M := Nat.le_of_succ_le hr
    have hprev := ih hr_le
    set b : Fin M := ⟨r, hr⟩
    have hstep := f_blockUpdate_add_le hf (cyclicPartialSweep_mem f hx r) b
    rw [← cyclicPartialSweep_succ C f x hr] at hstep
    have hcoord_after : cyclicPartialSweep C f x (r + 1) b = cyclicSweep C f x b :=
      (cyclicSweep_apply_eq_partial f x b).symm
    have hcoord_before : cyclicPartialSweep C f x r b = x b :=
      cyclicPartialSweep_apply_of_le f x le_rfl
    have hterm :
        (m b / 2) * ‖cyclicSweep C f x b - x b‖ ^ 2 =
          (m b / 2) * ‖cyclicPartialSweep C f x (r + 1) b - cyclicPartialSweep C f x r b‖ ^ 2 := by
      rw [hcoord_after, hcoord_before]
    simp only [Fin.val_castSucc, Fin.val_last]
    change
      (∑ i : Fin r,
        (m ⟨i.1, Nat.lt_of_lt_of_le i.2 hr_le⟩ / 2) *
          ‖cyclicSweep C f x ⟨i.1, Nat.lt_of_lt_of_le i.2 hr_le⟩ -
            x ⟨i.1, Nat.lt_of_lt_of_le i.2 hr_le⟩‖ ^ 2) +
        (m b / 2) * ‖cyclicSweep C f x b - x b‖ ^ 2 ≤
      f x - f (cyclicPartialSweep C f x (r + 1))
    rw [hterm]
    linarith

/-- **Full-sweep quadratic sufficient decrease**: across one cyclic sweep over all `M` blocks,
`∑ b : Fin M, (m b / 2) * ‖cyclicSweep C f x b - x b‖ ^ 2 ≤ f x - f (cyclicSweep C f x)`. -/
theorem sum_half_mul_norm_sub_sq_le_f_sub_cyclicSweep [∀ b, ProperSpace (E b)]
    {C : ∀ b : Fin M, Set (E b)} {m : Fin M → ℝ} {f : (∀ b, E b) → ℝ}
    (hf : HasStronglyConvexBlocks C m f) {x : ∀ b, E b} (hx : x ∈ Set.pi Set.univ C) :
    (∑ b : Fin M, (m b / 2) * ‖cyclicSweep C f x b - x b‖ ^ 2) ≤
      f x - f (cyclicSweep C f x) := by
  rw [cyclicSweep_def]
  exact sum_partial_quad_le hf hx le_rfl

/-- One cyclic sweep never increases the objective value on `Set.pi Set.univ C`. -/
theorem f_cyclicSweep_le [∀ b, ProperSpace (E b)]
    {C : ∀ b : Fin M, Set (E b)} {m : Fin M → ℝ} {f : (∀ b, E b) → ℝ}
    (hf : HasStronglyConvexBlocks C m f) {x : ∀ b, E b} (hx : x ∈ Set.pi Set.univ C) :
    f (cyclicSweep C f x) ≤ f x := by
  have hdec := sum_half_mul_norm_sub_sq_le_f_sub_cyclicSweep hf hx
  have hnonneg : 0 ≤ ∑ b : Fin M, (m b / 2) * ‖cyclicSweep C f x b - x b‖ ^ 2 := by
    refine Finset.sum_nonneg fun b _ ↦ ?_
    have hm : 0 ≤ m b / 2 := (half_pos (hf.2.2.1 b)).le
    positivity
  linarith

/-- Monotone descent of the objective values along cyclic block coordinate descent iterates. -/
theorem antitone_f_cyclicBCDIter [∀ b, ProperSpace (E b)]
    {C : ∀ b : Fin M, Set (E b)} {m : Fin M → ℝ} {f : (∀ b, E b) → ℝ}
    (hf : HasStronglyConvexBlocks C m f) {x₀ : ∀ b, E b} (hx₀ : x₀ ∈ Set.pi Set.univ C) :
    Antitone (fun k ↦ f (cyclicBCDIter C f x₀ k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [cyclicBCDIter_succ]
  exact f_cyclicSweep_le hf (cyclicBCDIter_mem f hx₀ k)

/-- **Fixed-point characterization of blockwise minimizers**: a feasible point `x` is a fixed
point of `cyclicSweep C f` if and only if `x` is a blockwise minimizer of `f` on
`Set.pi Set.univ C`. -/
theorem cyclicSweep_eq_self_iff_isBlockwiseMinimizer [∀ b, ProperSpace (E b)]
    {C : ∀ b : Fin M, Set (E b)} {m : Fin M → ℝ} {f : (∀ b, E b) → ℝ}
    (hf : HasStronglyConvexBlocks C m f) {x : ∀ b, E b} (hx : x ∈ Set.pi Set.univ C) :
    cyclicSweep C f x = x ↔ IsBlockwiseMinimizer C f x := by
  constructor
  · intro hfix
    refine ⟨fun b ↦ hx b trivial, fun b ↦ ?_⟩
    have hcoord : cyclicPartialSweep C f x (b.1 + 1) b = x b := by
      rw [← cyclicSweep_apply_eq_partial, hfix]
    have hprev : cyclicPartialSweep C f x b.1 = x := by
      ext j
      by_cases hjb : j = b
      · subst hjb; exact cyclicPartialSweep_apply_of_le f x le_rfl
      · by_cases hlt : j.1 < b.1
        · have h1 := cyclicPartialSweep_apply_of_gt (C := C) f x hlt
          have h2 : cyclicSweep C f x j = cyclicPartialSweep C f x (j.1 + 1) j :=
            cyclicSweep_apply_eq_partial f x j
          rw [h1, ← h2, hfix]
        · have hge : b.1 ≤ j.1 := Nat.le_of_not_lt hlt
          exact cyclicPartialSweep_apply_of_le f x hge
    obtain ⟨uStar, ⟨huStar, hmin⟩, _⟩ := existsUnique_block_min hf hx b
    obtain ⟨_, hmin_upd⟩ := isMinOn_blockUpdate_apply ⟨uStar, huStar, hmin⟩
    rw [cyclicPartialSweep_succ C f x b.2, hprev] at hcoord
    rwa [hcoord] at hmin_upd
  · intro hbm
    have hpartial : ∀ {r : ℕ} (hr : r ≤ M), cyclicPartialSweep C f x r = x := by
      intro r hr
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [cyclicPartialSweep_succ C f x hr, ih (Nat.le_of_succ_le hr)]
        set b : Fin M := ⟨r, hr⟩
        have hself : blockUpdate C f b x b = x b :=
          blockUpdate_apply_self_eq hf hx b (hbm.1 b) (hbm.2 b)
        ext j
        by_cases hjb : j = b
        · subst hjb; exact hself
        · exact blockUpdate_apply_ne C f b x hjb
    exact hpartial le_rfl

/-- **Zero-progress characterization of blockwise minimizers**: a feasible point `x` achieves
`f (cyclicSweep C f x) = f x` if and only if `x` is a blockwise minimizer of `f`. -/
theorem f_cyclicSweep_eq_iff_isBlockwiseMinimizer [∀ b, ProperSpace (E b)]
    {C : ∀ b : Fin M, Set (E b)} {m : Fin M → ℝ} {f : (∀ b, E b) → ℝ}
    (hf : HasStronglyConvexBlocks C m f) {x : ∀ b, E b} (hx : x ∈ Set.pi Set.univ C) :
    f (cyclicSweep C f x) = f x ↔ IsBlockwiseMinimizer C f x := by
  constructor
  · intro heq
    rw [← cyclicSweep_eq_self_iff_isBlockwiseMinimizer hf hx]
    have hsum := sum_half_mul_norm_sub_sq_le_f_sub_cyclicSweep hf hx
    rw [heq, sub_self] at hsum
    ext b
    have hterm_le : (m b / 2) * ‖cyclicSweep C f x b - x b‖ ^ 2 ≤ 0 := by
      have hmem : b ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ b
      exact (Finset.single_le_sum (fun j _ ↦ by
        have hm : 0 ≤ m j / 2 := (half_pos (hf.2.2.1 j)).le
        positivity) hmem).trans hsum
    have hpos : 0 < m b / 2 := half_pos (hf.2.2.1 b)
    have hsq : ‖cyclicSweep C f x b - x b‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hterm_le hpos
    have hnorm : ‖cyclicSweep C f x b - x b‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · intro hbm
    rw [(cyclicSweep_eq_self_iff_isBlockwiseMinimizer hf hx).mpr hbm]

private lemma tendsto_norm_step_of_tendsto_gap [∀ b, ProperSpace (E b)]
    {C : ∀ b : Fin M, Set (E b)} {m : Fin M → ℝ} {f : (∀ b, E b) → ℝ}
    (hf : HasStronglyConvexBlocks C m f) {x₀ : ∀ b, E b} (hx₀ : x₀ ∈ Set.pi Set.univ C)
    (hgap : Tendsto (fun k ↦ f (cyclicBCDIter C f x₀ k) - f (cyclicBCDIter C f x₀ (k + 1)))
      atTop (𝓝 0))
    (b : Fin M) :
    Tendsto (fun k ↦ ‖cyclicBCDIter C f x₀ (k + 1) b - cyclicBCDIter C f x₀ k b‖)
      atTop (𝓝 0) := by
  have hsq :
      Tendsto (fun k ↦ ‖cyclicBCDIter C f x₀ (k + 1) b - cyclicBCDIter C f x₀ k b‖ ^ 2)
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hgap.const_mul (2 / m b)) (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    have hsum := sum_half_mul_norm_sub_sq_le_f_sub_cyclicSweep hf (cyclicBCDIter_mem f hx₀ k)
    rw [← cyclicBCDIter_succ] at hsum
    have hsingle :
        (m b / 2) * ‖cyclicBCDIter C f x₀ (k + 1) b - cyclicBCDIter C f x₀ k b‖ ^ 2 ≤
          f (cyclicBCDIter C f x₀ k) - f (cyclicBCDIter C f x₀ (k + 1)) := by
      refine (Finset.single_le_sum (fun j _ ↦ ?_) (Finset.mem_univ b)).trans hsum
      have hmj : 0 ≤ m j / 2 := (half_pos (hf.2.2.1 j)).le
      positivity
    have hpos_mb : 0 < m b := hf.2.2.1 b
    have h1 : m b * ‖cyclicBCDIter C f x₀ (k + 1) b - cyclicBCDIter C f x₀ k b‖ ^ 2 ≤
        2 * (f (cyclicBCDIter C f x₀ k) - f (cyclicBCDIter C f x₀ (k + 1))) := by linarith
    have hstep1 :
        ‖cyclicBCDIter C f x₀ (k + 1) b - cyclicBCDIter C f x₀ k b‖ ^ 2 =
          (1 / m b) * (m b * ‖cyclicBCDIter C f x₀ (k + 1) b - cyclicBCDIter C f x₀ k b‖ ^ 2) := by
      field_simp [hpos_mb.ne']
    have hstep2 :
        (1 / m b) * (m b * ‖cyclicBCDIter C f x₀ (k + 1) b - cyclicBCDIter C f x₀ k b‖ ^ 2) ≤
          (2 / m b) * (f (cyclicBCDIter C f x₀ k) - f (cyclicBCDIter C f x₀ (k + 1))) := by
      have hpos_inv : 0 ≤ 1 / m b := by positivity
      calc
        (1 / m b) * (m b * ‖cyclicBCDIter C f x₀ (k + 1) b - cyclicBCDIter C f x₀ k b‖ ^ 2)
            ≤ (1 / m b) * (2 * (f (cyclicBCDIter C f x₀ k) - f (cyclicBCDIter C f x₀ (k + 1)))) :=
          mul_le_mul_of_nonneg_left h1 hpos_inv
        _ = (2 / m b) * (f (cyclicBCDIter C f x₀ k) - f (cyclicBCDIter C f x₀ (k + 1))) := by ring
    rw [← cyclicBCDIter_succ]
    exact hstep1.le.trans hstep2
  have hsqrt :
      Tendsto (fun k ↦ Real.sqrt (‖cyclicBCDIter C f x₀ (k + 1) b - cyclicBCDIter C f x₀ k b‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hnorm_eq :
      (fun k ↦ Real.sqrt (‖cyclicBCDIter C f x₀ (k + 1) b - cyclicBCDIter C f x₀ k b‖ ^ 2)) =
        fun k ↦ ‖cyclicBCDIter C f x₀ (k + 1) b - cyclicBCDIter C f x₀ k b‖ := by
    ext k
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hnorm_eq, Real.sqrt_zero] at hsqrt
  exact hsqrt

/-- **Objective-gap asymptotic regularity**: if `f` is bounded below on `Set.pi Set.univ C`, then
`f (x_k) - f (x_{k + 1}) → 0` as `k → ∞`. -/
theorem tendsto_f_sub_cyclicBCDIter_succ [∀ b, ProperSpace (E b)]
    {C : ∀ b : Fin M, Set (E b)} {m : Fin M → ℝ} {f : (∀ b, E b) → ℝ}
    (hf : HasStronglyConvexBlocks C m f) {x₀ : ∀ b, E b} (hx₀ : x₀ ∈ Set.pi Set.univ C)
    (hbdd : BddBelow (f '' Set.pi Set.univ C)) :
    Tendsto (fun k ↦ f (cyclicBCDIter C f x₀ k) - f (cyclicBCDIter C f x₀ (k + 1)))
      atTop (𝓝 0) := by
  have hant : Antitone (fun k ↦ f (cyclicBCDIter C f x₀ k)) := antitone_f_cyclicBCDIter hf hx₀
  have hbdd_seq : BddBelow (range (fun k ↦ f (cyclicBCDIter C f x₀ k))) := by
    obtain ⟨L, hL⟩ := hbdd
    exact ⟨L, by
      rintro _ ⟨k, rfl⟩
      exact hL ⟨cyclicBCDIter C f x₀ k, cyclicBCDIter_mem f hx₀ k, rfl⟩⟩
  have hlim : Tendsto (fun k ↦ f (cyclicBCDIter C f x₀ k)) atTop
      (𝓝 (⨅ k, f (cyclicBCDIter C f x₀ k))) :=
    tendsto_atTop_ciInf hant hbdd_seq
  have hlim_succ : Tendsto (fun k ↦ f (cyclicBCDIter C f x₀ (k + 1))) atTop
      (𝓝 (⨅ k, f (cyclicBCDIter C f x₀ k))) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  simpa using hlim.sub hlim_succ

/-- **Block-step asymptotic regularity**: if `f` is bounded below on `Set.pi Set.univ C`, then for
every block `b : Fin M`, `‖cyclicBCDIter C f x₀ (k + 1) b - cyclicBCDIter C f x₀ k b‖ → 0`. -/
theorem tendsto_norm_cyclicBCDIter_succ_sub [∀ b, ProperSpace (E b)]
    {C : ∀ b : Fin M, Set (E b)} {m : Fin M → ℝ} {f : (∀ b, E b) → ℝ}
    (hf : HasStronglyConvexBlocks C m f) {x₀ : ∀ b, E b} (hx₀ : x₀ ∈ Set.pi Set.univ C)
    (hbdd : BddBelow (f '' Set.pi Set.univ C)) (b : Fin M) :
    Tendsto (fun k ↦ ‖cyclicBCDIter C f x₀ (k + 1) b - cyclicBCDIter C f x₀ k b‖)
      atTop (𝓝 0) :=
  tendsto_norm_step_of_tendsto_gap hf hx₀ (tendsto_f_sub_cyclicBCDIter_succ hf hx₀ hbdd) b

/-- **Intermediate sub-iterate convergence**: if `f` is bounded below on `Set.pi Set.univ C`, then
every intermediate partial-sweep step norm
`‖cyclicPartialSweep C f (x_k) (r + 1) - cyclicPartialSweep C f (x_k) r‖` tends to `0`. -/
theorem tendsto_norm_cyclicPartialSweep_succ_sub [∀ b, ProperSpace (E b)]
    {C : ∀ b : Fin M, Set (E b)} {m : Fin M → ℝ} {f : (∀ b, E b) → ℝ}
    (hf : HasStronglyConvexBlocks C m f) {x₀ : ∀ b, E b} (hx₀ : x₀ ∈ Set.pi Set.univ C)
    (hbdd : BddBelow (f '' Set.pi Set.univ C)) (r : ℕ) :
    Tendsto
      (fun k ↦
        ‖cyclicPartialSweep C f (cyclicBCDIter C f x₀ k) (r + 1) -
          cyclicPartialSweep C f (cyclicBCDIter C f x₀ k) r‖)
      atTop (𝓝 0) := by
  by_cases hr : r < M
  · set b : Fin M := ⟨r, hr⟩
    have hstep_b := tendsto_norm_cyclicBCDIter_succ_sub hf hx₀ hbdd b
    refine hstep_b.congr fun k ↦ ?_
    set xk := cyclicBCDIter C f x₀ k
    have hle :
        ‖cyclicPartialSweep C f xk (r + 1) - cyclicPartialSweep C f xk r‖ ≤
          ‖cyclicBCDIter C f x₀ (k + 1) b - cyclicBCDIter C f x₀ k b‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      by_cases hib : i = b
      · rw [hib]
        have h1 : cyclicPartialSweep C f xk (b.1 + 1) b = cyclicBCDIter C f x₀ (k + 1) b := by
          rw [cyclicBCDIter_succ, cyclicSweep_apply_eq_partial]
        have h2 : cyclicPartialSweep C f xk b.1 b = cyclicBCDIter C f x₀ k b :=
          cyclicPartialSweep_apply_of_le f xk le_rfl
        simp only [Pi.sub_apply]
        have hr_eq : r = b.1 := rfl
        rw [hr_eq, h1, h2]
      · simp only [Pi.sub_apply]
        rw [cyclicPartialSweep_succ C f xk hr, blockUpdate_apply_ne _ _ _ _ hib, sub_self,
          norm_zero]
        exact norm_nonneg _
    have hge :
        ‖cyclicBCDIter C f x₀ (k + 1) b - cyclicBCDIter C f x₀ k b‖ ≤
          ‖cyclicPartialSweep C f xk (r + 1) - cyclicPartialSweep C f xk r‖ := by
      have h1 : cyclicPartialSweep C f xk (r + 1) b = cyclicBCDIter C f x₀ (k + 1) b := by
        rw [cyclicBCDIter_succ, cyclicSweep_apply_eq_partial]
      have h2 : cyclicPartialSweep C f xk r b = cyclicBCDIter C f x₀ k b :=
        cyclicPartialSweep_apply_of_le f xk le_rfl
      calc
        ‖cyclicBCDIter C f x₀ (k + 1) b - cyclicBCDIter C f x₀ k b‖
            = ‖(cyclicPartialSweep C f xk (r + 1) - cyclicPartialSweep C f xk r) b‖ := by
          simp only [Pi.sub_apply]
          rw [h1, h2]
        _ ≤ ‖cyclicPartialSweep C f xk (r + 1) - cyclicPartialSweep C f xk r‖ :=
          norm_le_pi_norm _ b
    exact le_antisymm hge hle
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    have heq :
        cyclicPartialSweep C f (cyclicBCDIter C f x₀ k) (r + 1) =
          cyclicPartialSweep C f (cyclicBCDIter C f x₀ k) r := by
      dsimp only [cyclicPartialSweep]
      split_ifs
      rfl
    rw [heq, sub_self, norm_zero]

/-- **Finite-tolerance termination**: if `f` is bounded below on `Set.pi Set.univ C`, then for
every tolerance `tol > 0` there exists an iteration `k` with single-sweep objective decrease
strictly smaller than `tol`. -/
theorem exists_f_sub_cyclicBCDIter_succ_lt [∀ b, ProperSpace (E b)]
    {C : ∀ b : Fin M, Set (E b)} {m : Fin M → ℝ} {f : (∀ b, E b) → ℝ}
    (hf : HasStronglyConvexBlocks C m f) {x₀ : ∀ b, E b} (hx₀ : x₀ ∈ Set.pi Set.univ C)
    (hbdd : BddBelow (f '' Set.pi Set.univ C)) {tol : ℝ} (htol : 0 < tol) :
    ∃ k : ℕ, f (cyclicBCDIter C f x₀ k) - f (cyclicBCDIter C f x₀ (k + 1)) < tol :=
  ((tendsto_f_sub_cyclicBCDIter_succ hf hx₀ hbdd).eventually (Iio_mem_nhds htol)).exists

/-- **Tseng's cluster-point stationarity theorem (subsequence form)**: if a subsequence
`cyclicBCDIter C f x₀ ∘ φ` (`StrictMono φ`) converges to `xStar`, then `xStar ∈ Set.pi Set.univ C`
and `IsBlockwiseMinimizer C f xStar`. -/
theorem isBlockwiseMinimizer_of_tendsto_subseq [∀ b, ProperSpace (E b)]
    {C : ∀ b : Fin M, Set (E b)} {m : Fin M → ℝ} {f : (∀ b, E b) → ℝ}
    (hf : HasStronglyConvexBlocks C m f) {x₀ xStar : ∀ b, E b}
    (hx₀ : x₀ ∈ Set.pi Set.univ C) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (cyclicBCDIter C f x₀ ∘ φ) atTop (𝓝 xStar)) :
    xStar ∈ Set.pi Set.univ C ∧ IsBlockwiseMinimizer C f xStar := by
  have hpi_cl : IsClosed (Set.pi Set.univ C) := isClosed_set_pi fun b _ ↦ hf.2.1 b
  have hxStar : xStar ∈ Set.pi Set.univ C :=
    hpi_cl.mem_of_tendsto hlim (Eventually.of_forall fun j ↦ cyclicBCDIter_mem f hx₀ (φ j))
  have hf_sub : Tendsto (fun j ↦ f (cyclicBCDIter C f x₀ (φ j))) atTop (𝓝 (f xStar)) :=
    (hf.2.2.2.1 xStar hxStar).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨hlim, Eventually.of_forall fun j ↦ cyclicBCDIter_mem f hx₀ (φ j)⟩)
  have hant : Antitone (fun k ↦ f (cyclicBCDIter C f x₀ k)) := antitone_f_cyclicBCDIter hf hx₀
  have hbdd_seq : BddBelow (range (fun k ↦ f (cyclicBCDIter C f x₀ k))) := by
    refine ⟨f xStar, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact le_of_tendsto hf_sub <| eventually_atTop.mpr ⟨k, fun j hj ↦
      hant (hj.trans (hφ.id_le j))⟩
  have hfull_obj : Tendsto (fun k ↦ f (cyclicBCDIter C f x₀ k)) atTop
      (𝓝 (⨅ k, f (cyclicBCDIter C f x₀ k))) :=
    tendsto_atTop_ciInf hant hbdd_seq
  have hgap : Tendsto (fun k ↦ f (cyclicBCDIter C f x₀ k) - f (cyclicBCDIter C f x₀ (k + 1)))
      atTop (𝓝 0) := by
    simpa using hfull_obj.sub (hfull_obj.comp (tendsto_add_atTop_nat 1))
  have hstep_coord : ∀ b : Fin M,
      Tendsto (fun k ↦ ‖cyclicBCDIter C f x₀ (k + 1) b - cyclicBCDIter C f x₀ k b‖)
        atTop (𝓝 0) :=
    tendsto_norm_step_of_tendsto_gap hf hx₀ hgap
  have hpartial_lim : ∀ {r : ℕ} (hr : r ≤ M),
      Tendsto (fun j ↦ cyclicPartialSweep C f (cyclicBCDIter C f x₀ (φ j)) r)
        atTop (𝓝 xStar) := by
    intro r hr
    induction r with
    | zero => exact hlim
    | succ r ih =>
      have hprev := ih (Nat.le_of_succ_le hr)
      rw [tendsto_pi_nhds] at hprev ⊢
      intro i
      by_cases hi : i = ⟨r, hr⟩
      · rw [hi]
        set b : Fin M := ⟨r, hr⟩
        have hcoord :
            ∀ j, cyclicPartialSweep C f (cyclicBCDIter C f x₀ (φ j)) (r + 1) b =
              cyclicBCDIter C f x₀ (φ j + 1) b := by
          intro j
          rw [cyclicBCDIter_succ, cyclicSweep_apply_eq_partial]
        simp_rw [hcoord]
        have hdiff :
            Tendsto (fun j ↦ cyclicBCDIter C f x₀ (φ j + 1) b - cyclicBCDIter C f x₀ (φ j) b)
              atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr ((hstep_coord b).comp hφ.tendsto_atTop)
        have hsum_lim := hdiff.add (hprev b)
        have heq_fn :
            (fun j ↦
              cyclicBCDIter C f x₀ (φ j + 1) b - cyclicBCDIter C f x₀ (φ j) b +
                cyclicPartialSweep C f (cyclicBCDIter C f x₀ (φ j)) r b) =
              fun j ↦ cyclicBCDIter C f x₀ (φ j + 1) b := by
          ext j
          have hr_eq : r = b.1 := rfl
          rw [hr_eq, cyclicPartialSweep_apply_of_le f _ le_rfl, sub_add_cancel]
        rw [heq_fn, zero_add] at hsum_lim
        exact hsum_lim
      · simp_rw [cyclicPartialSweep_succ C f _ hr, blockUpdate_apply_ne _ _ _ _ hi]
        exact hprev i
  refine ⟨hxStar, fun b ↦ hxStar b trivial, fun b ↦ isMinOn_iff.mpr fun u hu ↦ ?_⟩
  have hlim_b :
      Tendsto (fun j ↦ cyclicPartialSweep C f (cyclicBCDIter C f x₀ (φ j)) b.1)
        atTop (𝓝 xStar) :=
    hpartial_lim b.2.le
  have hlim_b1 :
      Tendsto (fun j ↦ cyclicPartialSweep C f (cyclicBCDIter C f x₀ (φ j)) (b.1 + 1))
        atTop (𝓝 xStar) :=
    hpartial_lim b.2
  have hupd_lim :
      Tendsto
        (fun j ↦ Function.update (cyclicPartialSweep C f (cyclicBCDIter C f x₀ (φ j)) b.1) b u)
        atTop (𝓝 (Function.update xStar b u)) := by
    rw [tendsto_pi_nhds] at hlim_b ⊢
    intro i
    by_cases hib : i = b
    · subst hib; simp
    · simp only [Function.update_of_ne hib]; exact hlim_b i
  have hineq :
      ∀ j,
        f (cyclicPartialSweep C f (cyclicBCDIter C f x₀ (φ j)) (b.1 + 1)) ≤
          f (Function.update (cyclicPartialSweep C f (cyclicBCDIter C f x₀ (φ j)) b.1) b u) := by
    intro j
    set y := cyclicPartialSweep C f (cyclicBCDIter C f x₀ (φ j)) b.1
    have hy : y ∈ Set.pi Set.univ C := cyclicPartialSweep_mem f (cyclicBCDIter_mem f hx₀ (φ j)) b.1
    obtain ⟨uStar, ⟨huStar, hmin_u⟩, _⟩ := existsUnique_block_min hf hy b
    obtain ⟨_, hmin_upd⟩ := isMinOn_blockUpdate_apply ⟨uStar, huStar, hmin_u⟩
    have hupd_eq :
        cyclicPartialSweep C f (cyclicBCDIter C f x₀ (φ j)) (b.1 + 1) =
          Function.update y b (blockUpdate C f b y b) := by
      rw [cyclicPartialSweep_succ C f _ b.2]
      ext i
      by_cases hib : i = b
      · subst hib; simp [y]
      · simp [y, hib]
    rw [hupd_eq]
    exact isMinOn_iff.mp hmin_upd u hu
  have h_lhs :
      Tendsto (fun j ↦ f (cyclicPartialSweep C f (cyclicBCDIter C f x₀ (φ j)) (b.1 + 1)))
        atTop (𝓝 (f xStar)) :=
    (hf.2.2.2.1 xStar hxStar).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hlim_b1, Eventually.of_forall fun j ↦
        cyclicPartialSweep_mem f (cyclicBCDIter_mem f hx₀ (φ j)) (b.1 + 1)⟩)
  have h_rhs :
      Tendsto
        (fun j ↦ f (Function.update (cyclicPartialSweep C f (cyclicBCDIter C f x₀ (φ j)) b.1) b u))
        atTop (𝓝 (f (Function.update xStar b u))) :=
    (hf.2.2.2.1 (Function.update xStar b u) (update_mem_pi_univ hxStar b hu)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hupd_lim, Eventually.of_forall fun j ↦
        update_mem_pi_univ (cyclicPartialSweep_mem f (cyclicBCDIter_mem f hx₀ (φ j)) b.1) b hu⟩)
  rw [Function.update_eq_self]
  exact le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall hineq)

/-- **Tseng's cluster-point stationarity theorem (`MapClusterPt` form)**: every cluster point
`xStar` of `cyclicBCDIter C f x₀` belongs to `Set.pi Set.univ C` and is a blockwise minimizer of
`f`. -/
theorem isBlockwiseMinimizer_of_mapClusterPt [∀ b, ProperSpace (E b)]
    {C : ∀ b : Fin M, Set (E b)} {m : Fin M → ℝ} {f : (∀ b, E b) → ℝ}
    (hf : HasStronglyConvexBlocks C m f) {x₀ xStar : ∀ b, E b}
    (hx₀ : x₀ ∈ Set.pi Set.univ C) (hcluster : MapClusterPt xStar atTop (cyclicBCDIter C f x₀)) :
    xStar ∈ Set.pi Set.univ C ∧ IsBlockwiseMinimizer C f xStar := by
  obtain ⟨φ, hφ, hlim⟩ := hcluster.tendsto_subseq
  exact isBlockwiseMinimizer_of_tendsto_subseq hf hx₀ hφ hlim

/-- **Existence of stationary cluster points under sublevel boundedness**: if the initial
sublevel set `{x ∈ Set.pi Set.univ C | f x ≤ f x₀}` is bounded, then `cyclicBCDIter C f x₀` has
at least one cluster point `xStar ∈ Set.pi Set.univ C` satisfying `IsBlockwiseMinimizer C f xStar`
and `f xStar ≤ f x₀`. -/
theorem exists_clusterPt_isBlockwiseMinimizer_of_isBounded_sublevel [∀ b, ProperSpace (E b)]
    {C : ∀ b : Fin M, Set (E b)} {m : Fin M → ℝ} {f : (∀ b, E b) → ℝ}
    (hf : HasStronglyConvexBlocks C m f) {x₀ : ∀ b, E b} (hx₀ : x₀ ∈ Set.pi Set.univ C)
    (hbdd : Bornology.IsBounded {x ∈ Set.pi Set.univ C | f x ≤ f x₀}) :
    ∃ xStar ∈ Set.pi Set.univ C,
      MapClusterPt xStar atTop (cyclicBCDIter C f x₀) ∧
      IsBlockwiseMinimizer C f xStar ∧
      f xStar ≤ f x₀ := by
  set L : Set (∀ b, E b) := {x ∈ Set.pi Set.univ C | f x ≤ f x₀}
  have hpi_cl : IsClosed (Set.pi Set.univ C) := isClosed_set_pi fun b _ ↦ hf.2.1 b
  have hL_cl : IsClosed L := by
    have heq : L = Set.pi Set.univ C ∩ f ⁻¹' Iic (f x₀) := rfl
    rw [heq]
    exact hf.2.2.2.1.preimage_isClosed_of_isClosed hpi_cl isClosed_Iic
  have hL_comp : IsCompact L := Metric.isCompact_of_isClosed_isBounded hL_cl hbdd
  have hmem : ∀ k, cyclicBCDIter C f x₀ k ∈ L := fun k ↦
    ⟨cyclicBCDIter_mem f hx₀ k, antitone_f_cyclicBCDIter hf hx₀ (Nat.zero_le k)⟩
  obtain ⟨xStar, hxStarL, φ, hφ, hlim⟩ := hL_comp.tendsto_subseq hmem
  have hcl : MapClusterPt xStar atTop (cyclicBCDIter C f x₀) :=
    MapClusterPt.of_comp hφ.tendsto_atTop hlim.mapClusterPt
  exact ⟨xStar, hxStarL.1, hcl,
    (isBlockwiseMinimizer_of_tendsto_subseq hf hx₀ hφ hlim).2, hxStarL.2⟩

end CyclicBCDConvergence

/-! ### 5. Nonconvex Coupled Witness and Nonsmooth Convexity Sharpness -/

section Witnesses

/-- **Nonconvex coupled witness with strongly convex blocks**: on `Fin 2 → ℝ` with constraints
`C _ = Set.Ici 0`, the smooth nonconvex objective
`f(x) = (1 - x 0 * x 1) ^ 2 + (1 / 4) * (x 0 ^ 2 + x 1 ^ 2)` satisfies
`HasStronglyConvexBlocks C (fun _ ↦ 1 / 2) f`, has `(0, 0)` as both a blockwise minimizer and a
fixed point of `cyclicSweep C f` (`cyclicBCDIter C f 0 k = 0` for all `k`), yet `f (1, 1) < f 0`,
showing that cyclic BCD stationarity does not imply global optimality for nonconvex objectives. -/
theorem exists_stronglyConvexBlocks_stationary_not_globalMin :
    let C : Fin 2 → Set ℝ := fun _ ↦ Ici 0
    let m : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 - x 0 * x 1) ^ 2 + (1 / 4) * (x 0 ^ 2 + x 1 ^ 2)
    HasStronglyConvexBlocks C m f ∧
      (0 : Fin 2 → ℝ) ∈ Set.pi Set.univ C ∧
      IsBlockwiseMinimizer C f 0 ∧
      cyclicSweep C f 0 = 0 ∧
      (∀ k : ℕ, cyclicBCDIter C f 0 k = 0) ∧
      (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ Set.pi Set.univ C ∧
      f (fun _ : Fin 2 ↦ (1 : ℝ)) < f 0 := by
  intro C m f
  have hcont : ContinuousOn f (Set.pi Set.univ C) := by
    have hf_cont : Continuous f := by
      dsimp only [f]
      fun_prop
    exact hf_cont.continuousOn
  have hsc :
      ∀ x ∈ Set.pi Set.univ C, ∀ b : Fin 2,
        StrongConvexOn (C b) (m b) (fun u ↦ f (Function.update x b u)) := by
    intro x _ b
    fin_cases b
    · refine ⟨convex_Ici 0, fun u _ v _ a b' ha hb' hab' ↦ ?_⟩
      dsimp only [f, m]
      have h00 : Function.update x ⟨0, by decide⟩ (a • u + b' • v) 0 = a * u + b' * v := rfl
      have h01 : Function.update x ⟨0, by decide⟩ (a • u + b' • v) 1 = x 1 := rfl
      have hu0 : Function.update x ⟨0, by decide⟩ u 0 = u := rfl
      have hu1 : Function.update x ⟨0, by decide⟩ u 1 = x 1 := rfl
      have hv0 : Function.update x ⟨0, by decide⟩ v 0 = v := rfl
      have hv1 : Function.update x ⟨0, by decide⟩ v 1 = x 1 := rfl
      rw [h00, h01, hu0, hu1, hv0, hv1, Real.norm_eq_abs, sq_abs, smul_eq_mul, smul_eq_mul]
      obtain rfl : a = 1 - b' := eq_sub_of_add_eq hab'
      have hdiff :
          (1 - b') * ((1 - u * x 1) ^ 2 + 1 / 4 * (u ^ 2 + x 1 ^ 2)) +
              b' * ((1 - v * x 1) ^ 2 + 1 / 4 * (v ^ 2 + x 1 ^ 2)) -
              (1 - b') * b' * (1 / 2 / 2 * (u - v) ^ 2) -
              ((1 - ((1 - b') * u + b' * v) * x 1) ^ 2 +
                1 / 4 * (((1 - b') * u + b' * v) ^ 2 + x 1 ^ 2)) =
            (1 - b') * b' * x 1 ^ 2 * (u - v) ^ 2 := by ring
      have hnonneg : 0 ≤ (1 - b') * b' * x 1 ^ 2 * (u - v) ^ 2 := by positivity
      linarith
    · refine ⟨convex_Ici 0, fun u _ v _ a b' ha hb' hab' ↦ ?_⟩
      dsimp only [f, m]
      have h10 : Function.update x ⟨1, by decide⟩ (a • u + b' • v) 0 = x 0 := rfl
      have h11 : Function.update x ⟨1, by decide⟩ (a • u + b' • v) 1 = a * u + b' * v := rfl
      have hu0 : Function.update x ⟨1, by decide⟩ u 0 = x 0 := rfl
      have hu1 : Function.update x ⟨1, by decide⟩ u 1 = u := rfl
      have hv0 : Function.update x ⟨1, by decide⟩ v 0 = x 0 := rfl
      have hv1 : Function.update x ⟨1, by decide⟩ v 1 = v := rfl
      rw [h10, h11, hu0, hu1, hv0, hv1, Real.norm_eq_abs, sq_abs, smul_eq_mul, smul_eq_mul]
      obtain rfl : a = 1 - b' := eq_sub_of_add_eq hab'
      have hdiff :
          (1 - b') * ((1 - x 0 * u) ^ 2 + 1 / 4 * (x 0 ^ 2 + u ^ 2)) +
              b' * ((1 - x 0 * v) ^ 2 + 1 / 4 * (x 0 ^ 2 + v ^ 2)) -
              (1 - b') * b' * (1 / 2 / 2 * (u - v) ^ 2) -
              ((1 - x 0 * ((1 - b') * u + b' * v)) ^ 2 +
                1 / 4 * (x 0 ^ 2 + ((1 - b') * u + b' * v) ^ 2)) =
            (1 - b') * b' * x 0 ^ 2 * (u - v) ^ 2 := by ring
      have hnonneg : 0 ≤ (1 - b') * b' * x 0 ^ 2 * (u - v) ^ 2 := by positivity
      linarith
  have hf_scb : HasStronglyConvexBlocks C m f :=
    ⟨fun _ ↦ ⟨0, le_rfl⟩, fun _ ↦ isClosed_Ici, fun _ ↦ by norm_num [m], hcont, hsc⟩
  have h0_mem : (0 : Fin 2 → ℝ) ∈ Set.pi Set.univ C := fun _ _ ↦ le_rfl
  have hbm0 : IsBlockwiseMinimizer C f 0 := by
    refine ⟨fun _ ↦ le_rfl, fun b ↦ isMinOn_iff.mpr fun u _ ↦ ?_⟩
    rw [Function.update_eq_self]
    fin_cases b
    · dsimp only [f]
      have hu0 : Function.update (0 : Fin 2 → ℝ) ⟨0, by decide⟩ u 0 = u := rfl
      have hu1 : Function.update (0 : Fin 2 → ℝ) ⟨0, by decide⟩ u 1 = 0 := rfl
      rw [hu0, hu1]
      simp only [Pi.zero_apply]
      nlinarith [sq_nonneg u]
    · dsimp only [f]
      have hu0 : Function.update (0 : Fin 2 → ℝ) ⟨1, by decide⟩ u 0 = 0 := rfl
      have hu1 : Function.update (0 : Fin 2 → ℝ) ⟨1, by decide⟩ u 1 = u := rfl
      rw [hu0, hu1]
      simp only [Pi.zero_apply]
      nlinarith [sq_nonneg u]
  have hfix : cyclicSweep C f 0 = 0 :=
    (cyclicSweep_eq_self_iff_isBlockwiseMinimizer hf_scb h0_mem).mpr hbm0
  have hiter : ∀ k : ℕ, cyclicBCDIter C f 0 k = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [cyclicBCDIter_succ, ih, hfix]
  have h1_mem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ Set.pi Set.univ C := fun _ _ ↦ zero_le_one
  have hlt : f (fun _ : Fin 2 ↦ (1 : ℝ)) < f 0 := by
    dsimp only [f]
    norm_num
  exact ⟨hf_scb, h0_mem, hbm0, hfix, hiter, h1_mem, hlt⟩

/-- **Nonsmooth convexity sharpness witness**: on `Fin 2 → ℝ` with `C _ = Set.univ`, the jointly
convex nonsmooth objective `f(x) = |x 0 + x 1 - 2| + |x 0 - x 1|` has `(0, 0)` as a blockwise
minimizer with `f 0 = 2`, admits non-unique block minimizers along `[0, 2]`, and has global minimum
`f (1, 1) = 0 < f 0`, showing sharpness of blockwise strong convexity and smoothness. -/
theorem exists_convex_blockwiseMinimizer_not_globalMin :
    let C : Fin 2 → Set ℝ := fun _ ↦ Set.univ
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ |x 0 + x 1 - 2| + |x 0 - x 1|
    ConvexOn ℝ (Set.univ : Set (Fin 2 → ℝ)) f ∧
      IsBlockwiseMinimizer C f 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 2, IsMinOn (fun u ↦ f (Function.update 0 0 u)) (C 0) t) ∧
      f (fun _ : Fin 2 ↦ (1 : ℝ)) < f 0 := by
  intro C f
  have hconv : ConvexOn ℝ (Set.univ : Set (Fin 2 → ℝ)) f := by
    have hL1 : ConvexOn ℝ (Set.univ : Set (Fin 2 → ℝ)) (fun x ↦ |x 0 + x 1 - 2|) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      dsimp only
      have hid : (a • x + b • y) 0 + (a • x + b • y) 1 - 2 =
          a * (x 0 + x 1 - 2) + b * (y 0 + y 1 - 2) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc
          a * x 0 + b * y 0 + (a * x 1 + b * y 1) - 2
              = a * (x 0 + x 1 - 2) + b * (y 0 + y 1 - 2) + 2 * (a + b - 1) := by ring
          _ = a * (x 0 + x 1 - 2) + b * (y 0 + y 1 - 2) := by rw [hab]; ring
      rw [hid, smul_eq_mul, smul_eq_mul]
      calc
        |a * (x 0 + x 1 - 2) + b * (y 0 + y 1 - 2)|
            ≤ |a * (x 0 + x 1 - 2)| + |b * (y 0 + y 1 - 2)| := abs_add_le _ _
        _ = a * |x 0 + x 1 - 2| + b * |y 0 + y 1 - 2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hL2 : ConvexOn ℝ (Set.univ : Set (Fin 2 → ℝ)) (fun x ↦ |x 0 - x 1|) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      dsimp only
      have hid : (a • x + b • y) 0 - (a • x + b • y) 1 =
          a * (x 0 - x 1) + b * (y 0 - y 1) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hid, smul_eq_mul, smul_eq_mul]
      calc
        |a * (x 0 - x 1) + b * (y 0 - y 1)|
            ≤ |a * (x 0 - x 1)| + |b * (y 0 - y 1)| := abs_add_le _ _
        _ = a * |x 0 - x 1| + b * |y 0 - y 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact hL1.add hL2
  have hbm0 : IsBlockwiseMinimizer C f 0 := by
    refine ⟨fun _ ↦ trivial, fun b ↦ isMinOn_iff.mpr fun u _ ↦ ?_⟩
    rw [Function.update_eq_self]
    fin_cases b
    · dsimp only [f]
      have hu0 : Function.update (0 : Fin 2 → ℝ) ⟨0, by decide⟩ u 0 = u := rfl
      have hu1 : Function.update (0 : Fin 2 → ℝ) ⟨0, by decide⟩ u 1 = 0 := rfl
      rw [hu0, hu1]
      simp only [Pi.zero_apply]
      norm_num
      linarith [neg_abs_le (u - 2), le_abs_self u]
    · dsimp only [f]
      have hu0 : Function.update (0 : Fin 2 → ℝ) ⟨1, by decide⟩ u 0 = 0 := rfl
      have hu1 : Function.update (0 : Fin 2 → ℝ) ⟨1, by decide⟩ u 1 = u := rfl
      rw [hu0, hu1]
      simp only [Pi.zero_apply]
      norm_num
      linarith [neg_abs_le (u - 2), le_abs_self u]
  have hnonuniq : ∀ t ∈ Icc (0 : ℝ) 2, IsMinOn (fun u ↦ f (Function.update 0 0 u)) (C 0) t := by
    intro t ht
    refine isMinOn_iff.mpr fun u _ ↦ ?_
    dsimp only [f]
    have hu0 : Function.update (0 : Fin 2 → ℝ) 0 u 0 = u := rfl
    have hu1 : Function.update (0 : Fin 2 → ℝ) 0 u 1 = 0 := rfl
    have ht0 : Function.update (0 : Fin 2 → ℝ) 0 t 0 = t := rfl
    have ht1 : Function.update (0 : Fin 2 → ℝ) 0 t 1 = 0 := rfl
    rw [hu0, hu1, ht0, ht1]
    norm_num
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonneg ht.1]
    linarith [neg_abs_le (u - 2), le_abs_self u]
  have hlt : f (fun _ : Fin 2 ↦ (1 : ℝ)) < f 0 := by
    dsimp only [f]
    norm_num
  exact ⟨hconv, hbm0, hnonuniq, hlt⟩

end Witnesses

end Optimization
