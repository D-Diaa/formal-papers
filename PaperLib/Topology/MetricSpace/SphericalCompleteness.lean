/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Field.ProperSpace
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Spherical Completeness, Ultrametric Principles, and Open-Set Ball Decompositions

This module develops the foundational analytic and topological structure of ultrametric spaces and
non-archimedean normed groups:

1. **Spherical completeness**: `Metric.SphericallyCompleteSpace` requiring every antitone sequence
   of nonempty closed balls to have nonempty intersection, equivalence with positive-radius closed
   balls and (in ultrametric spaces) positive-radius open balls, implication of `CompleteSpace`, and
   automatic satisfaction on `ProperSpace`.
2. **Basic principles of ultrametric analysis**: field characterization
   `‖(1 + 1 : K)‖ ≤ ‖(1 : K)‖ ↔ IsUltrametricDist K`, Strongest Wins, isosceles Equilibrium, finite
   and infinite Competition principles, summability via term decay `a n → 0`, series rearrangement
   and countable-partition grouping, double-series Fubini interchange, norm stationarity, and a
   `ℚ_[p]` witness of conditional ultrametric convergence without real absolute convergence.
3. **Open-set ball decompositions and ball-radius multiplicity**: general pairwise-disjoint open-
   and closed-ball decompositions of open sets in arbitrary ultrametric spaces, countable ball
   decompositions in separable ultrametric spaces, finite clopen ball decompositions in compact
   ultrametric spaces, an uncountable discrete ultrametric counterexample refuting countability
   without separability (`IsUltrametricDist.not_forall_countable_ball_union`), infinite radius sets
   under distance gaps (including `ℚ_[p]`), and radius uniqueness under dense norm sets.

## Main declarations

* `Metric.SphericallyCompleteSpace`, `Metric.sphericallyCompleteSpace_iff_pos_closedBall`,
  `IsUltrametricDist.sphericallyCompleteSpace_iff_openBall`,
  `Metric.SphericallyCompleteSpace.completeSpace`, `Metric.sphericallyCompleteSpace_of_properSpace`.
* `IsUltrametricDist.norm_one_add_one_le_one_iff`, `IsUltrametricDist.norm_add_eq_left_of_gt`,
  `IsUltrametricDist.norm_eq_of_add_three_eq_zero_of_lt`,
  `IsUltrametricDist.exists_pair_norm_eq_sup_of_sum_eq_zero`,
  `IsUltrametricDist.summable_nat_iff_tendsto_zero`,
  `IsUltrametricDist.exists_pair_norm_eq_iSup_of_hasSum_zero`,
  `IsUltrametricDist.hasSum_comp_equiv`, `IsUltrametricDist.hasSum_partition`,
  `IsUltrametricDist.summable_prod_and_tsum_comm`.
* `IsUltrametricDist.exists_disjoint_openBall_decomposition`,
  `IsUltrametricDist.exists_disjoint_closedBall_decomposition`,
  `IsUltrametricDist.exists_countable_disjoint_openBall_decomposition`,
  `IsUltrametricDist.exists_countable_disjoint_closedBall_decomposition`,
  `IsUltrametricDist.exists_finite_disjoint_closedBall_of_isClopen`,
  `IsUltrametricDist.not_forall_countable_ball_union`,
  `IsUltrametricDist.infinite_closedBall_radii_of_gap`,
  `IsUltrametricDist.infinite_closedBall_radii_padic`,
  `IsUltrametricDist.unique_closedBall_radius_of_dense_norm`.
-/

public section

open Filter Function Metric Set
open scoped Topology NNReal

/-! ### 1. Spherical Completeness -/

namespace Metric

/-- A pseudo-metric space `X` is spherically complete if every antitone sequence of nonempty closed
balls `closedBall (x n) (r n)` (`0 ≤ r n`) has nonempty intersection. -/
class SphericallyCompleteSpace (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Every antitone sequence of closed balls of nonnegative radii has nonempty intersection. -/
  nonempty_iInter_closedBall :
    ∀ (x : ℕ → X) (r : ℕ → ℝ), (∀ n, 0 ≤ r n) →
      Antitone (fun n ↦ closedBall (x n) (r n)) →
      (⋂ n, closedBall (x n) (r n)).Nonempty

/-- Characterization of `SphericallyCompleteSpace` using strictly positive radii `0 < r n`. -/
theorem sphericallyCompleteSpace_iff_pos_closedBall (X : Type*) [MetricSpace X] :
    SphericallyCompleteSpace X ↔
      ∀ (x : ℕ → X) (r : ℕ → ℝ), (∀ n, 0 < r n) →
        Antitone (fun n ↦ closedBall (x n) (r n)) →
        (⋂ n, closedBall (x n) (r n)).Nonempty := by
  constructor
  · intro h x r hr hant
    exact h.nonempty_iInter_closedBall x r (fun n ↦ le_of_lt (hr n)) hant
  · intro h
    refine ⟨fun x r hr hant ↦ ?_⟩
    by_cases hzero : ∃ N, r N = 0
    · rcases hzero with ⟨N, hN⟩
      refine ⟨x N, mem_iInter.mpr fun n ↦ ?_⟩
      rcases le_total n N with hnN | hNn
      · exact hant hnN (mem_closedBall_self (hr N))
      · have hsub : closedBall (x n) (r n) ⊆ closedBall (x N) (r N) := hant hNn
        rw [hN, closedBall_zero] at hsub
        have hxn : x n = x N := mem_singleton_iff.mp (hsub (mem_closedBall_self (hr n)))
        rw [← hxn]
        exact mem_closedBall_self (hr n)
    · push Not at hzero
      exact h x r (fun n ↦ lt_of_le_of_ne (hr n) (hzero n).symm) hant

/-- Every spherically complete metric space is metrically complete (`CompleteSpace`). -/
theorem SphericallyCompleteSpace.completeSpace (X : Type*) [MetricSpace X]
    [hX : SphericallyCompleteSpace X] : CompleteSpace X := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  rw [Metric.cauchySeq_iff] at hu
  choose N hN using fun k : ℕ ↦ hu ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
  let m : ℕ → ℕ := fun k ↦ Nat.rec (N 0) (fun j prev ↦ max (prev + 1) (N (j + 1))) k
  have hm_mono : StrictMono m := by
    refine strictMono_nat_of_lt_succ fun j ↦ ?_
    dsimp [m]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hm_ge : ∀ k, N k ≤ m k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ j => dsimp [m]; exact le_max_right _ _
  let rad : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hrad_nonneg : ∀ k, 0 ≤ rad k := fun k ↦ by positivity
  have hant : Antitone (fun k ↦ closedBall (u (m k)) (rad k)) := by
    refine antitone_nat_of_succ_le fun k z hz ↦ ?_
    rw [mem_closedBall] at hz ⊢
    have hstep : dist (u (m (k + 1))) (u (m k)) < (1 / 2 : ℝ) ^ (k + 1) :=
      hN k (m (k + 1)) (le_trans (hm_ge k) (le_of_lt (hm_mono (Nat.lt_succ_self k))))
        (m k) (hm_ge k)
    have htri : dist z (u (m k)) ≤ dist z (u (m (k + 1))) + dist (u (m (k + 1))) (u (m k)) :=
      dist_triangle z (u (m (k + 1))) (u (m k))
    have hhalf : (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k := by ring
    dsimp [rad] at hz ⊢
    linarith
  rcases hX.nonempty_iInter_closedBall (fun k ↦ u (m k)) rad hrad_nonneg hant with ⟨a, ha⟩
  refine ⟨a, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  rcases exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1) with ⟨k, hk⟩
  refine ⟨max (N k) (m k), fun n hn ↦ ?_⟩
  have ha_k : dist a (u (m k)) ≤ (1 / 2 : ℝ) ^ k := mem_closedBall.mp (mem_iInter.mp ha k)
  have hu_n : dist (u n) (u (m k)) < (1 / 2 : ℝ) ^ (k + 1) :=
    hN k n (le_trans (le_max_left _ _) hn) (m k) (hm_ge k)
  have htri : dist (u n) a ≤ dist (u n) (u (m k)) + dist a (u (m k)) := by
    rw [dist_comm a]
    exact dist_triangle (u n) (u (m k)) a
  have hpow : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
    pow_succ' (1 / 2 : ℝ) k
  linarith

/-- Every `ProperSpace` (in which all closed balls are compact) is spherically complete by Cantor's
intersection theorem. -/
theorem sphericallyCompleteSpace_of_properSpace (X : Type*) [PseudoMetricSpace X]
    [ProperSpace X] : SphericallyCompleteSpace X where
  nonempty_iInter_closedBall x r hr hant :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ closedBall (x n) (r n))
      (fun n ↦ hant (Nat.le_succ n))
      (fun n ↦ ⟨x n, mem_closedBall_self (hr n)⟩)
      (isCompact_closedBall (x 0) (r 0))
      (fun _ ↦ isClosed_closedBall)

end Metric

namespace IsUltrametricDist

/-- In an ultrametric space, `SphericallyCompleteSpace` is equivalent to every antitone sequence of
positive-radius open balls having nonempty intersection. -/
theorem sphericallyCompleteSpace_iff_openBall (X : Type*) [MetricSpace X] [IsUltrametricDist X] :
    SphericallyCompleteSpace X ↔
      ∀ (x : ℕ → X) (r : ℕ → ℝ), (∀ n, 0 < r n) →
        Antitone (fun n ↦ ball (x n) (r n)) →
        (⋂ n, ball (x n) (r n)).Nonempty := by
  rw [sphericallyCompleteSpace_iff_pos_closedBall]
  constructor
  · intro h x r hr hant
    by_cases hstab : ∃ N, ∀ n ≥ N, ball (x n) (r n) = ball (x N) (r N)
    · rcases hstab with ⟨N, hN⟩
      refine ⟨x N, mem_iInter.mpr fun n ↦ ?_⟩
      rcases le_total n N with hnN | hNn
      · exact hant hnN (mem_ball_self (hr N))
      · rw [hN n hNn]
        exact mem_ball_self (hr N)
    · push Not at hstab
      let idx : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun _ prev ↦ (hstab prev).choose) k
      have hidx_le : ∀ k, idx k ≤ idx (k + 1) := fun k ↦ (hstab (idx k)).choose_spec.1
      have hidx_ne : ∀ k, ball (x (idx (k + 1))) (r (idx (k + 1))) ≠
          ball (x (idx k)) (r (idx k)) := fun k ↦ (hstab (idx k)).choose_spec.2
      have hssub : ∀ k, ball (x (idx (k + 1))) (r (idx (k + 1))) ⊂
          ball (x (idx k)) (r (idx k)) := fun k ↦
        lt_of_le_of_ne (hant (hidx_le k)) (hidx_ne k)
      have hcb_sub : ∀ k, closedBall (x (idx (k + 1))) (r (idx (k + 1))) ⊆
          ball (x (idx k)) (r (idx k)) := by
        intro k
        rcases Set.not_subset.mp (hssub k).2 with ⟨y, hy_in, hy_out⟩
        have hlt_rad : r (idx (k + 1)) < r (idx k) := by
          rw [mem_ball] at hy_in hy_out
          push Not at hy_out
          have hcenter : x (idx (k + 1)) ∈ ball (x (idx k)) (r (idx k)) :=
            (hssub k).1 (mem_ball_self (hr (idx (k + 1))))
          rw [mem_ball, dist_comm] at hcenter
          have htri : dist y (x (idx (k + 1))) ≤
              max (dist y (x (idx k))) (dist (x (idx k)) (x (idx (k + 1)))) :=
            dist_triangle_max y (x (idx k)) (x (idx (k + 1)))
          exact lt_of_le_of_lt hy_out (lt_of_le_of_lt htri (max_lt hy_in hcenter))
        intro z hz
        have hcenter : x (idx (k + 1)) ∈ ball (x (idx k)) (r (idx k)) :=
          (hssub k).1 (mem_ball_self (hr (idx (k + 1))))
        rw [mem_ball] at hcenter ⊢
        rw [mem_closedBall] at hz
        exact lt_of_le_of_lt (dist_triangle_max z (x (idx (k + 1))) (x (idx k)))
          (max_lt (lt_of_le_of_lt hz hlt_rad) hcenter)
      have hant_cb : Antitone (fun k ↦ closedBall (x (idx (k + 1))) (r (idx (k + 1)))) :=
        antitone_nat_of_succ_le fun k ↦ (hcb_sub (k + 1)).trans ball_subset_closedBall
      rcases h (fun k ↦ x (idx (k + 1))) (fun k ↦ r (idx (k + 1)))
          (fun k ↦ hr (idx (k + 1))) hant_cb with ⟨z, hz⟩
      have hstrict : StrictMono idx :=
        strictMono_nat_of_lt_succ fun k ↦
          lt_of_le_of_ne (hidx_le k) fun heq ↦ hidx_ne k (by rw [heq])
      exact ⟨z, mem_iInter.mpr fun n ↦ hant (hstrict.id_le n) (hcb_sub n (mem_iInter.mp hz n))⟩
  · intro h x r hr hant
    by_cases hstab : ∃ N, ∀ n ≥ N, closedBall (x n) (r n) = closedBall (x N) (r N)
    · rcases hstab with ⟨N, hN⟩
      refine ⟨x N, mem_iInter.mpr fun n ↦ ?_⟩
      rcases le_total n N with hnN | hNn
      · exact hant hnN (mem_closedBall_self (le_of_lt (hr N)))
      · rw [hN n hNn]
        exact mem_closedBall_self (le_of_lt (hr N))
    · push Not at hstab
      let idx : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun _ prev ↦ (hstab prev).choose) k
      have hidx_le : ∀ k, idx k ≤ idx (k + 1) := fun k ↦ (hstab (idx k)).choose_spec.1
      have hidx_ne : ∀ k, closedBall (x (idx (k + 1))) (r (idx (k + 1))) ≠
          closedBall (x (idx k)) (r (idx k)) := fun k ↦ (hstab (idx k)).choose_spec.2
      have hstrict : StrictMono idx :=
        strictMono_nat_of_lt_succ fun k ↦
          lt_of_le_of_ne (hidx_le k) fun heq ↦ hidx_ne k (by rw [heq])
      have hex_y : ∀ k, ∃ y, y ∈ closedBall (x (idx k)) (r (idx k)) ∧
          y ∉ closedBall (x (idx (k + 1))) (r (idx (k + 1))) := fun k ↦
        Set.not_subset.mp fun hsub ↦ hidx_ne k (Subset.antisymm (hant (hidx_le k)) hsub)
      choose y hy_in hy_out using hex_y
      let rad : ℕ → ℝ := fun k ↦ dist (y k) (x (idx (k + 1)))
      have hrad_gt : ∀ k, r (idx (k + 1)) < rad k := by
        intro k
        have hk := hy_out k
        rw [mem_closedBall, not_le] at hk
        exact hk
      have hrad_le : ∀ k, rad k ≤ r (idx k) := by
        intro k
        have hc : x (idx (k + 1)) ∈ closedBall (x (idx k)) (r (idx k)) :=
          hant (hidx_le k) (mem_closedBall_self (le_of_lt (hr (idx (k + 1)))))
        rw [mem_closedBall] at hc
        exact le_trans (dist_triangle_max (y k) (x (idx k)) (x (idx (k + 1))))
          (max_le (mem_closedBall.mp (hy_in k)) (by rwa [dist_comm]))
      have hrad_pos : ∀ k, 0 < rad k := fun k ↦ lt_trans (hr (idx (k + 1))) (hrad_gt k)
      have hcb_in_ob : ∀ k, closedBall (x (idx (k + 1))) (r (idx (k + 1))) ⊆
          ball (x (idx (k + 1))) (rad k) :=
        fun k ↦ closedBall_subset_ball (hrad_gt k)
      have hob_in_cb : ∀ k, ball (x (idx (k + 1))) (rad k) ⊆
          closedBall (x (idx k)) (r (idx k)) := by
        intro k z hz
        have hc : x (idx (k + 1)) ∈ closedBall (x (idx k)) (r (idx k)) :=
          hant (hidx_le k) (mem_closedBall_self (le_of_lt (hr (idx (k + 1)))))
        rw [mem_ball] at hz
        rw [mem_closedBall] at hc ⊢
        exact le_trans (dist_triangle_max z (x (idx (k + 1))) (x (idx k)))
          (max_le (le_trans (le_of_lt hz) (hrad_le k)) hc)
      have hant_ob : Antitone (fun k ↦ ball (x (idx (k + 1))) (rad k)) :=
        antitone_nat_of_succ_le fun k ↦ (hob_in_cb (k + 1)).trans (hcb_in_ob k)
      rcases h (fun k ↦ x (idx (k + 1))) rad hrad_pos hant_ob with ⟨z, hz⟩
      exact ⟨z, mem_iInter.mpr fun n ↦ hant (hstrict.id_le n) (hob_in_cb n (mem_iInter.mp hz n))⟩

/-! ### 2. Basic Principles of Ultrametric Analysis -/

/-- A normed field `K` is non-archimedean (`IsUltrametricDist K`) if and only if
`‖(1 + 1 : K)‖ ≤ ‖(1 : K)‖`. -/
theorem norm_one_add_one_le_one_iff (K : Type*) [NormedField K] :
    ‖(1 + 1 : K)‖ ≤ ‖(1 : K)‖ ↔ IsUltrametricDist K := by
  rw [norm_one, isUltrametricDist_iff_forall_norm_natCast_le_one]
  constructor
  · intro h2 n
    have htwo : ‖(2 : K)‖ ≤ 1 := by simpa [one_add_one_eq_two] using h2
    have hbin : ∀ m : ℕ, ‖(m : K)‖ ≤ (Nat.log 2 m : ℝ) + 1 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        rcases eq_or_ne m 0 with rfl | hm0
        · simp
        rcases eq_or_ne m 1 with rfl | hm1
        · simp
        have hm2 : 2 ≤ m := by omega
        have hdiv_lt : m / 2 < m := Nat.div_lt_self (by omega) (by omega)
        have hdecomp : (m : K) = 2 * ((m / 2 : ℕ) : K) + ((m % 2 : ℕ) : K) := by
          conv_lhs => rw [← Nat.div_add_mod m 2]
          push_cast
          ring
        have hrem : ‖((m % 2 : ℕ) : K)‖ ≤ 1 := by
          have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
          rcases hmod with h0 | h1
          · simp [h0]
          · simp [h1]
        have htri : ‖(m : K)‖ ≤ ‖(2 : K)‖ * ‖((m / 2 : ℕ) : K)‖ + ‖((m % 2 : ℕ) : K)‖ := by
          rw [hdecomp, ← norm_mul]
          exact norm_add_le _ _
        have hlog : Nat.log 2 m = Nat.log 2 (m / 2) + 1 :=
          Nat.log_of_one_lt_of_le (by omega) hm2
        have hmul : ‖(2 : K)‖ * ‖((m / 2 : ℕ) : K)‖ ≤ ‖((m / 2 : ℕ) : K)‖ :=
          mul_le_of_le_one_left (norm_nonneg _) htwo
        have hih := ih (m / 2) hdiv_lt
        rw [hlog, Nat.cast_add, Nat.cast_one]
        linarith
    rcases le_or_gt n 1 with hn1 | hn1
    · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp
    by_contra hgt
    push Not at hgt
    set r : ℝ := ‖(n : K)‖
    set δ : ℝ := r - 1
    have hδ : 0 < δ := sub_pos.mpr hgt
    have hr_eq : r = 1 + δ := by ring
    have hquad : ∀ k : ℕ, 1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 ≤ r ^ k := by
      intro k
      rw [hr_eq]
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
          rcases k with _ | k
          · simp
          · have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 := by simp
            positivity
        have hcube : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 3 := by positivity
        have hid :
            (1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) -
              (1 + ((k : ℝ) + 1) * δ + ((k : ℝ) + 1) * (((k : ℝ) + 1) - 1) / 2 * δ ^ 2) =
            (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 3 := by ring
        have hstep :
            1 + ((k : ℝ) + 1) * δ + ((k : ℝ) + 1) * (((k : ℝ) + 1) - 1) / 2 * δ ^ 2 ≤
              (1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) := by
          linarith
        exact hstep.trans (mul_le_mul_of_nonneg_right ih (by positivity))
    have hlin : ∀ k : ℕ, r ^ k ≤ (k : ℝ) * (n : ℝ) + 1 := by
      intro k
      have hnk : r ^ k = ‖((n ^ k : ℕ) : K)‖ := by simp [r]
      rw [hnk]
      refine (hbin (n ^ k)).trans ?_
      have hlog_le : Nat.log 2 (n ^ k) ≤ k * n := by
        by_cases hk0 : k = 0
        · subst hk0; simp
        have hpow_lt : n ^ k < 2 ^ (k * n) := by
          rw [pow_mul']
          exact Nat.pow_lt_pow_left Nat.lt_two_pow_self hk0
        exact le_of_lt ((Nat.log_lt_iff_lt_pow (by omega) (by positivity)).mpr hpow_lt)
      exact_mod_cast Nat.add_le_add_right hlog_le 1
    rcases exists_nat_gt (2 * (n : ℝ) / δ ^ 2 + 2) with ⟨k, hk⟩
    have hk_ge2 : (2 : ℝ) < (k : ℝ) := by
      have : (0 : ℝ) ≤ 2 * (n : ℝ) / δ ^ 2 := by positivity
      linarith
    have h1 := hquad k
    have h2' := hlin k
    have hbig : (k : ℝ) * (n : ℝ) < (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 := by
      have hdiv : 2 * (n : ℝ) < ((k : ℝ) - 2) * δ ^ 2 := by
        have := (div_lt_iff₀ (pow_pos hδ 2)).mp (by linarith : 2 * (n : ℝ) / δ ^ 2 < (k : ℝ) - 2)
        linarith
      nlinarith
    nlinarith
  · intro h
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using h 2

/-- *The Strongest Wins*: in an ultrametric normed group, `‖y‖ < ‖x‖` implies `‖x + y‖ = ‖x‖`. -/
theorem norm_add_eq_left_of_gt {G : Type*} [SeminormedAddCommGroup G] [IsUltrametricDist G]
    {x y : G} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  have hne : ‖x‖ ≠ ‖y‖ := ne_of_gt h
  rw [norm_add_eq_max_of_norm_ne_norm hne, max_eq_left (le_of_lt h)]

/-- *Equilibrium* (all ultrametric triangles are isosceles): if `a + b + c = 0` and `‖c‖ < ‖b‖`,
then `‖a‖ = ‖b‖`. -/
theorem norm_eq_of_add_three_eq_zero_of_lt {G : Type*} [SeminormedAddCommGroup G]
    [IsUltrametricDist G] {a b c : G} (hsum : a + b + c = 0) (hlt : ‖c‖ < ‖b‖) :
    ‖a‖ = ‖b‖ := by
  have ha : a = -(b + c) := eq_neg_of_add_eq_zero_left (by rwa [add_assoc] at hsum)
  rw [ha, norm_neg, norm_add_eq_left_of_gt hlt]

/-- *Finite Competition Principle*: if a finite sum over `s` (`2 ≤ s.card`) equals `0`, at least two
distinct indices in `s` attain the maximum norm on `s`. -/
theorem exists_pair_norm_eq_sup_of_sum_eq_zero {ι G : Type*} [SeminormedAddCommGroup G]
    [IsUltrametricDist G] {s : Finset ι} (hs : 2 ≤ s.card) {a : ι → G}
    (hsum : ∑ i ∈ s, a i = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ‖a i‖ = ‖a j‖ ∧ ∀ k ∈ s, ‖a k‖ ≤ ‖a i‖ := by
  classical
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun k ↦ ‖a k‖) hs_ne
  have hs_erase_ne : (s.erase i).Nonempty := by
    rw [Finset.erase_nonempty hi]
    exact Finset.one_lt_card.mp (by omega)
  obtain ⟨j, hj_erase, hmax_j⟩ := (s.erase i).exists_max_image (fun k ↦ ‖a k‖) hs_erase_ne
  have hj : j ∈ s := Finset.mem_of_mem_erase hj_erase
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj_erase).symm
  refine ⟨i, hi, j, hj, hij, ?_, hmax⟩
  apply le_antisymm _ (hmax j hj)
  have hsplit : a i + ∑ k ∈ s.erase i, a k = 0 := by
    rwa [Finset.add_sum_erase s a hi]
  have hneg : a i = -∑ k ∈ s.erase i, a k := eq_neg_of_add_eq_zero_left hsplit
  calc
    ‖a i‖ = ‖∑ k ∈ s.erase i, a k‖ := by rw [hneg, norm_neg]
    _ ≤ ‖a j‖ :=
      norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (a j)) fun k hk ↦ hmax_j k hk

/-- *The Freshman's Dream*: in a complete ultrametric normed group, a sequence `a : ℕ → G` is
summable if and only if `a n → 0` as `n → ∞`. -/
theorem summable_nat_iff_tendsto_zero {G : Type*} [NormedAddCommGroup G] [IsUltrametricDist G]
    [CompleteSpace G] (a : ℕ → G) :
    Summable a ↔ Tendsto a atTop (𝓝 0) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]

/-- *Infinite Competition Principle*: if `HasSum a 0` for `a : ℕ → G` in an ultrametric normed
group, then `⨆ k, ‖a k‖` is attained at two distinct indices `i ≠ j`. -/
theorem exists_pair_norm_eq_iSup_of_hasSum_zero {G : Type*} [NormedAddCommGroup G]
    [IsUltrametricDist G] {a : ℕ → G} (ha : HasSum a 0) :
    ∃ i j : ℕ, i ≠ j ∧ ‖a i‖ = ‖a j‖ ∧ ‖a i‖ = ⨆ k, ‖a k‖ ∧ ∀ k, ‖a k‖ ≤ ‖a i‖ := by
  by_cases hall : ∀ k, a k = 0
  · refine ⟨0, 1, by omega, by simp [hall], ?_, fun k ↦ by simp [hall]⟩
    simp [hall]
  · push Not at hall
    rcases hall with ⟨k₀, hk₀⟩
    have hpos : 0 < ‖a k₀‖ := norm_pos_iff.mpr hk₀
    have htend_term : Tendsto (fun n ↦ ‖a n‖) atTop (𝓝 0) :=
      tendsto_norm_zero.comp ha.summable.tendsto_atTop_zero
    have htend_sum : Tendsto (fun N ↦ ‖∑ n ∈ Finset.range N, a n‖) atTop (𝓝 0) :=
      tendsto_norm_zero.comp ha.tendsto_sum_nat
    rcases eventually_atTop.mp (htend_term.eventually (gt_mem_nhds hpos)) with ⟨N₁, hN₁⟩
    rcases eventually_atTop.mp (htend_sum.eventually (gt_mem_nhds hpos)) with ⟨N₂, hN₂⟩
    let N : ℕ := max 2 (max (k₀ + 1) (max N₁ N₂))
    have hN_ge2 : 2 ≤ N := le_max_left _ _
    have hk₀_lt : k₀ < N := lt_of_lt_of_le (Nat.lt_succ_self k₀)
      (le_trans (le_max_left _ _) (le_max_right _ _))
    have hN_N₁ : N₁ ≤ N :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hN_N₂ : N₂ ≤ N :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    obtain ⟨i, hi_mem, hmax_i⟩ :=
      (Finset.range N).exists_max_image (fun k ↦ ‖a k‖) (Finset.nonempty_range_iff.mpr (by omega))
    have hi_ge_k₀ : ‖a k₀‖ ≤ ‖a i‖ := hmax_i k₀ (Finset.mem_range.mpr hk₀_lt)
    have hall_le_i : ∀ k : ℕ, ‖a k‖ ≤ ‖a i‖ := by
      intro k
      by_cases hkN : k < N
      · exact hmax_i k (Finset.mem_range.mpr hkN)
      · push Not at hkN
        exact le_trans (le_of_lt (hN₁ k (le_trans hN_N₁ hkN))) hi_ge_k₀
    have herase_ne : ((Finset.range N).erase i).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hi_mem, Finset.card_range]
      omega
    obtain ⟨j, hj_erase, hmax_j⟩ :=
      ((Finset.range N).erase i).exists_max_image (fun k ↦ ‖a k‖) herase_ne
    have hj_mem : j ∈ Finset.range N := Finset.mem_of_mem_erase hj_erase
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj_erase).symm
    have hjeq : ‖a i‖ = ‖a j‖ := by
      apply le_antisymm _ (hmax_i j hj_mem)
      by_contra hlt
      push Not at hlt
      have hrest : ‖∑ k ∈ (Finset.range N).erase i, a k‖ ≤ ‖a j‖ :=
        norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (a j)) fun k hk ↦ hmax_j k hk
      have hsum_eq : ‖∑ k ∈ Finset.range N, a k‖ = ‖a i‖ := by
        rw [← Finset.add_sum_erase (Finset.range N) a hi_mem]
        exact norm_add_eq_left_of_gt (lt_of_le_of_lt hrest hlt)
      have hsum_lt : ‖∑ k ∈ Finset.range N, a k‖ < ‖a k₀‖ := hN₂ N hN_N₂
      linarith
    have hbdd : BddAbove (Set.range fun k ↦ ‖a k‖) :=
      ⟨‖a i‖, by rintro _ ⟨k, rfl⟩; exact hall_le_i k⟩
    have hiSup : ‖a i‖ = ⨆ k, ‖a k‖ := le_antisymm (le_ciSup hbdd i) (ciSup_le hall_le_i)
    exact ⟨i, j, hij, hjeq, hiSup, hall_le_i⟩

/-- In `ℚ_[p]`, there exists a sequence `a : ℕ → ℚ_[p]` such that `∑ a n` converges in `ℚ_[p]`
while `∑ ‖a n‖` diverges in `ℝ`. -/
theorem exists_summable_padic_not_summable_norm (p : ℕ) [Fact p.Prime] :
    ∃ a : ℕ → ℚ_[p], Summable a ∧ ¬ Summable (fun n ↦ ‖a n‖) := by
  let a : ℕ → ℚ_[p] := fun n ↦ (p : ℚ_[p]) ^ Nat.log p (n + 1)
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hnorm : ∀ n : ℕ, ‖a n‖ = ((p : ℝ) ^ Nat.log p (n + 1))⁻¹ := by
    intro n
    simp only [a, norm_pow, Padic.norm_p, inv_pow]
  have htend_log : Tendsto (fun n : ℕ ↦ Nat.log p (n + 1)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    refine eventually_atTop.mpr ⟨p ^ b, fun n hn ↦ ?_⟩
    exact Nat.le_log_of_pow_le hp_gt1 (by omega)
  have hsum_a : Summable a := by
    rw [summable_nat_iff_tendsto_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hpow_top : Tendsto (fun k : ℕ ↦ (p : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp_gt1)
    have hinv_zero : Tendsto (fun k : ℕ ↦ ((p : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hpow_top
    exact (hinv_zero.comp htend_log).congr fun n ↦ (hnorm n).symm
  refine ⟨a, hsum_a, fun hsum_norm ↦ ?_⟩
  have hbound : ∀ n : ℕ, ((n + 1 : ℝ))⁻¹ ≤ ‖a n‖ := by
    intro n
    rw [hnorm]
    refine inv_anti₀ (by positivity) ?_
    exact_mod_cast Nat.pow_log_le_self p (Nat.succ_ne_zero n)
  have hharm : Summable (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound hsum_norm
  have hharm' : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) :=
    (summable_nat_add_iff 1).mp (by simpa using hharm)
  exact Real.not_summable_natCast_inv hharm'

/-- Ultrametric series estimate: for any summable sequence `a : ℕ → G`, `‖∑' n, a n‖ ≤ ⨆ n, ‖a n‖`
and the supremum `⨆ n, ‖a n‖` is attained at some index `n₀`. -/
theorem norm_tsum_le_iSup_and_exists_max {G : Type*} [NormedAddCommGroup G] [IsUltrametricDist G]
    {a : ℕ → G} (ha : Summable a) :
    ‖∑' n, a n‖ ≤ (⨆ n, ‖a n‖) ∧ ∃ n₀ : ℕ, ‖a n₀‖ = ⨆ n, ‖a n‖ ∧ ∀ n, ‖a n‖ ≤ ‖a n₀‖ := by
  have htend : Tendsto (fun n ↦ ‖a n‖) atTop (𝓝 0) :=
    tendsto_norm_zero.comp ha.tendsto_atTop_zero
  have hex_max : ∃ n₀ : ℕ, ∀ n : ℕ, ‖a n‖ ≤ ‖a n₀‖ := by
    by_cases hall0 : ∀ n, ‖a n‖ = 0
    · exact ⟨0, fun n ↦ by simp [hall0 n]⟩
    · push Not at hall0
      rcases hall0 with ⟨k₀, hk₀⟩
      have hpos : 0 < ‖a k₀‖ := lt_of_le_of_ne (norm_nonneg _) hk₀.symm
      rcases eventually_atTop.mp (htend.eventually (gt_mem_nhds hpos)) with ⟨N, hN⟩
      let M := max (k₀ + 1) N
      obtain ⟨n₀, _, hn₀_max⟩ :=
        (Finset.range M).exists_max_image (fun n ↦ ‖a n‖)
          (Finset.nonempty_range_iff.mpr (by omega))
      have hk₀_le : ‖a k₀‖ ≤ ‖a n₀‖ :=
        hn₀_max k₀ (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k₀) (le_max_left _ _)))
      refine ⟨n₀, fun n ↦ ?_⟩
      by_cases hnM : n < M
      · exact hn₀_max n (Finset.mem_range.mpr hnM)
      · push Not at hnM
        exact le_trans (le_of_lt (hN n (le_trans (le_max_right _ _) hnM))) hk₀_le
  rcases hex_max with ⟨n₀, hn₀⟩
  have hbdd : BddAbove (Set.range fun n ↦ ‖a n‖) := ⟨‖a n₀‖, by rintro _ ⟨n, rfl⟩; exact hn₀ n⟩
  have hiSup : ‖a n₀‖ = ⨆ n, ‖a n‖ := le_antisymm (le_ciSup hbdd n₀) (ciSup_le hn₀)
  refine ⟨?_, n₀, hiSup, hn₀⟩
  rw [← hiSup]
  exact norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg (a n₀)) hn₀

/-- *Stationarity of the ultrametric norm*: if `a n → L` with `L ≠ 0`, then `‖a n‖ = ‖L‖` for all
sufficiently large `n`. -/
theorem eventually_norm_eq_of_tendsto_ne_zero {G : Type*} [NormedAddCommGroup G]
    [IsUltrametricDist G] {a : ℕ → G} {L : G} (hL : Tendsto a atTop (𝓝 L)) (hne : L ≠ 0) :
    ∀ᶠ n in atTop, ‖a n‖ = ‖L‖ := by
  have hpos : 0 < ‖L‖ := norm_pos_iff.mpr hne
  have hsub : Tendsto (fun n ↦ ‖a n - L‖) atTop (𝓝 0) :=
    tendsto_norm_zero.comp (tendsto_sub_nhds_zero_iff.mpr hL)
  filter_upwards [hsub.eventually (gt_mem_nhds hpos)] with n hn
  have hadd : a n = L + (a n - L) := by abel
  rw [hadd, norm_add_eq_left_of_gt hn]

/-- *Series rearrangement*: in an additive topological group, `HasSum a s` is preserved under every
bijection `σ : ℕ ≃ ℕ`. -/
theorem hasSum_comp_equiv {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {a : ℕ → G} {s : G} (ha : HasSum a s) (σ : ℕ ≃ ℕ) :
    HasSum (a ∘ σ) s :=
  σ.hasSum_iff.mpr ha

/-- *Series grouping along a partition*: in a complete ultrametric normed group, if `HasSum a s` and
`(I k)_{k : ℕ}` partitions `ℕ` into pairwise disjoint sets, then
`HasSum (fun k ↦ ∑' n : I k, a n) s`. -/
theorem hasSum_partition {G : Type*} [NormedAddCommGroup G] [IsUltrametricDist G] [CompleteSpace G]
    {a : ℕ → G} {s : G} (ha : HasSum a s) {I : ℕ → Set ℕ}
    (hcov : ⋃ k, I k = Set.univ) (hdisj : Pairwise (Disjoint on I)) :
    HasSum (fun k ↦ ∑' n : I k, a n) s := by
  let idxOf : ℕ → ℕ := fun n ↦ (mem_iUnion.mp (hcov ▸ mem_univ n)).choose
  have hmem_idx : ∀ n, n ∈ I (idxOf n) :=
    fun n ↦ (mem_iUnion.mp (hcov ▸ mem_univ n)).choose_spec
  have hidx_eq : ∀ k n, n ∈ I k ↔ idxOf n = k := by
    intro k n
    constructor
    · intro hnk
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (hmem_idx n) hnk
    · rintro rfl
      exact hmem_idx n
  let bij : (Σ k : ℕ, I k) ≃ ℕ :=
    { toFun := fun p ↦ p.2.1
      invFun := fun n ↦ ⟨idxOf n, n, hmem_idx n⟩
      left_inv := fun ⟨k, n, hnk⟩ ↦ by
        have hk : idxOf n = k := (hidx_eq k n).mp hnk
        subst hk
        rfl
      right_inv := fun _ ↦ rfl }
  have hbij_sum : HasSum (fun p : Σ k : ℕ, I k ↦ a p.2.1) s := bij.hasSum_iff.mpr ha
  exact hbij_sum.sigma fun k ↦ (ha.summable.comp_injective Subtype.val_injective).hasSum

/-- *Double series interchange*: in a complete ultrametric normed group, if for every `ε > 0` only
finitely many `(m, n) : ℕ × ℕ` satisfy `‖a (m, n)‖ > ε`, then `a` is summable on `ℕ × ℕ` and both
iterated sums equal `∑' p, a p`. -/
theorem summable_prod_and_tsum_comm {G : Type*} [NormedAddCommGroup G] [IsUltrametricDist G]
    [CompleteSpace G] {a : ℕ × ℕ → G}
    (hfin : ∀ ε > 0, {p : ℕ × ℕ | ε < ‖a p‖}.Finite) :
    Summable a ∧
      (∑' p : ℕ × ℕ, a p) = (∑' m : ℕ, ∑' n : ℕ, a (m, n)) ∧
      (∑' m : ℕ, ∑' n : ℕ, a (m, n)) = (∑' n : ℕ, ∑' m : ℕ, a (m, n)) := by
  have hcof : Tendsto a cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_cofinite]
    refine (hfin (ε / 2) (half_pos hε)).subset fun p hp ↦ ?_
    simp only [mem_ofPred_eq, dist_zero_right] at hp ⊢
    push Not at hp
    linarith
  have hsum : Summable a := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hcof
  have hsum_swap : Summable (a ∘ Prod.swap) := hsum.comp_injective Prod.swap_injective
  have hswap_eq : (∑' p : ℕ × ℕ, a p) = ∑' q : ℕ × ℕ, a (Prod.swap q) :=
    (Equiv.prodComm ℕ ℕ).tsum_eq a |>.symm
  exact ⟨hsum, hsum.tsum_prod, hsum.tsum_prod.symm.trans (hswap_eq.trans hsum_swap.tsum_prod)⟩

/-! ### 3. Open-Set Ball Decompositions and Radius Multiplicity -/

/-- *Open Set Decomposition (open balls)*: every open set `U` in an ultrametric space `X` is the
union of a pairwise disjoint family of positive-radius open balls. -/
theorem exists_disjoint_openBall_decomposition {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    {U : Set X} (hU : IsOpen U) :
    ∃ (B : Set (Set X)), (∀ b ∈ B, ∃ x : X, ∃ r > 0, b = ball x r) ∧
      B.PairwiseDisjoint id ∧ ⋃₀ B = U := by
  by_cases hU_emp : U = ∅
  · subst hU_emp
    exact ⟨∅, by simp, pairwiseDisjoint_empty, sUnion_empty⟩
  rcases Set.nonempty_iff_ne_empty.mpr hU_emp with ⟨x₀, _⟩
  by_cases hU_univ : U = Set.univ
  · subst hU_univ
    let bOf : X → Set X := fun x ↦
      if dist x x₀ < 1 then ball x₀ 1 else ball x (dist x x₀)
    have hb_pos : ∀ x : X, ∃ c : X, ∃ r > 0, bOf x = ball c r := by
      intro x
      by_cases hx : dist x x₀ < 1
      · exact ⟨x₀, 1, zero_lt_one, by simp [bOf, hx]⟩
      · have hx_ge : 1 ≤ dist x x₀ := not_lt.mp hx
        exact ⟨x, dist x x₀, lt_of_lt_of_le zero_lt_one hx_ge, by simp [bOf, hx]⟩
    have hmem_self : ∀ x : X, x ∈ bOf x := by
      intro x
      by_cases hx : dist x x₀ < 1
      · simp [bOf, hx]
      · have hx_ge : 1 ≤ dist x x₀ := not_lt.mp hx
        simp [bOf, hx, lt_of_lt_of_le zero_lt_one hx_ge]
    have hdisj : (Set.range bOf).PairwiseDisjoint id := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
      rw [Function.onFun, id_eq, id_eq, Set.disjoint_iff_inter_eq_empty]
      by_contra hinter
      rcases Set.nonempty_iff_ne_empty.mpr hinter with ⟨z, hzx, hzy⟩
      apply hne
      by_cases hx : dist x x₀ < 1 <;> by_cases hy : dist y x₀ < 1
      · simp [bOf, hx, hy]
      · simp only [bOf, hx, hy, ↓reduceIte, mem_ball] at hzx hzy
        have hy_ge : 1 ≤ dist y x₀ := not_lt.mp hy
        have htri : dist y x₀ ≤ max (dist y z) (dist z x₀) := dist_triangle_max y z x₀
        rw [dist_comm y z] at htri
        exact (lt_irrefl _ (lt_of_le_of_lt htri (max_lt hzy (lt_of_lt_of_le hzx hy_ge)))).elim
      · simp only [bOf, hx, hy, ↓reduceIte, mem_ball] at hzx hzy
        have hx_ge : 1 ≤ dist x x₀ := not_lt.mp hx
        have htri : dist x x₀ ≤ max (dist x z) (dist z x₀) := dist_triangle_max x z x₀
        rw [dist_comm x z] at htri
        exact (lt_irrefl _ (lt_of_le_of_lt htri (max_lt hzx (lt_of_lt_of_le hzy hx_ge)))).elim
      · simp only [bOf, hx, hy, ↓reduceIte] at hzx hzy ⊢
        have hzx_lt : dist z x < dist x x₀ := mem_ball.mp hzx
        have hzy_lt : dist z y < dist y x₀ := mem_ball.mp hzy
        have hzx₀ : dist z x₀ = dist x x₀ := by
          rw [dist_eq_max_of_dist_ne_dist z x x₀ (ne_of_lt hzx_lt),
            max_eq_right (le_of_lt hzx_lt)]
        have hzy₀ : dist z x₀ = dist y x₀ := by
          rw [dist_eq_max_of_dist_ne_dist z y x₀ (ne_of_lt hzy_lt),
            max_eq_right (le_of_lt hzy_lt)]
        have hd_eq : dist x x₀ = dist y x₀ := hzx₀.symm.trans hzy₀
        rw [← hd_eq] at hzy ⊢
        exact (ball_eq_of_mem hzx).trans (ball_eq_of_mem hzy).symm
    refine ⟨Set.range bOf, ?_, hdisj, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact hb_pos x
    · ext z; simp only [sUnion_range, mem_iUnion, mem_univ, iff_true]; exact ⟨z, hmem_self z⟩
  · have hcompl_ne : Uᶜ.Nonempty := nonempty_compl.mpr hU_univ
    let rOf : X → ℝ := fun x ↦ Metric.infDist x Uᶜ
    have hr_pos : ∀ x ∈ U, 0 < rOf x := by
      intro x hx
      rw [← hU.isClosed_compl.notMem_iff_infDist_pos hcompl_ne]
      exact fun hxc ↦ hxc hx
    have hsub : ∀ x ∈ U, ball x (rOf x) ⊆ U := by
      intro x _ y hy
      by_contra hyc
      have hle : rOf x ≤ dist x y := Metric.infDist_le_dist_of_mem hyc
      rw [mem_ball, dist_comm] at hy
      linarith
    let B : Set (Set X) := (fun x ↦ ball x (rOf x)) '' U
    have hdisj : B.PairwiseDisjoint id := by
      rintro _ ⟨x, hxU, rfl⟩ _ ⟨y, hyU, rfl⟩ hne
      rw [Function.onFun, id_eq, id_eq, Set.disjoint_iff_inter_eq_empty]
      by_contra hinter
      rcases Set.nonempty_iff_ne_empty.mpr hinter with ⟨z, hzx, hzy⟩
      apply hne
      dsimp only at hzx hzy ⊢
      have hd_eq : ∀ w ∈ Uᶜ, dist x w = dist y w := by
        intro w hw
        have hxz : dist z x < dist x w :=
          lt_of_lt_of_le (mem_ball.mp hzx) (Metric.infDist_le_dist_of_mem hw)
        have hyz : dist z y < dist y w :=
          lt_of_lt_of_le (mem_ball.mp hzy) (Metric.infDist_le_dist_of_mem hw)
        have h1 : dist z w = dist x w := by
          rw [dist_eq_max_of_dist_ne_dist z x w (ne_of_lt hxz), max_eq_right (le_of_lt hxz)]
        have h2 : dist z w = dist y w := by
          rw [dist_eq_max_of_dist_ne_dist z y w (ne_of_lt hyz), max_eq_right (le_of_lt hyz)]
        exact h1.symm.trans h2
      have hr_eq : rOf x = rOf y := by
        dsimp [rOf]
        apply le_antisymm
        · exact (Metric.le_infDist hcompl_ne).mpr fun w hw ↦
            hd_eq w hw ▸ Metric.infDist_le_dist_of_mem hw
        · exact (Metric.le_infDist hcompl_ne).mpr fun w hw ↦
            (hd_eq w hw).symm ▸ Metric.infDist_le_dist_of_mem hw
      rw [← hr_eq] at hzy ⊢
      exact (ball_eq_of_mem hzx).trans (ball_eq_of_mem hzy).symm
    refine ⟨B, ?_, hdisj, ?_⟩
    · rintro _ ⟨x, hxU, rfl⟩; exact ⟨x, rOf x, hr_pos x hxU, rfl⟩
    · apply Subset.antisymm
      · rintro z ⟨_, ⟨x, hxU, rfl⟩, hz⟩; exact hsub x hxU hz
      · intro x hxU
        exact mem_sUnion.mpr
          ⟨ball x (rOf x), ⟨x, hxU, rfl⟩, mem_ball_self (hr_pos x hxU)⟩

/-- *Open Set Decomposition (closed balls)*: every open set `U` in an ultrametric space `X` is the
union of a pairwise disjoint family of positive-radius closed balls. -/
theorem exists_disjoint_closedBall_decomposition {X : Type*} [MetricSpace X] [IsUltrametricDist X]
    {U : Set X} (hU : IsOpen U) :
    ∃ (B : Set (Set X)), (∀ b ∈ B, ∃ x : X, ∃ r > 0, b = closedBall x r) ∧
      B.PairwiseDisjoint id ∧ ⋃₀ B = U := by
  by_cases hU_emp : U = ∅
  · subst hU_emp
    exact ⟨∅, by simp, pairwiseDisjoint_empty, sUnion_empty⟩
  rcases Set.nonempty_iff_ne_empty.mpr hU_emp with ⟨x₀, _⟩
  by_cases hU_univ : U = Set.univ
  · subst hU_univ
    let bOf : X → Set X := fun x ↦
      if dist x x₀ ≤ 1 then closedBall x₀ 1 else closedBall x (dist x x₀ / 2)
    have hb_pos : ∀ x : X, ∃ c : X, ∃ r > 0, bOf x = closedBall c r := by
      intro x
      by_cases hx : dist x x₀ ≤ 1
      · exact ⟨x₀, 1, zero_lt_one, by simp [bOf, hx]⟩
      · have hx_gt : 1 < dist x x₀ := not_le.mp hx
        exact ⟨x, dist x x₀ / 2, by linarith, by simp [bOf, hx]⟩
    have hmem_self : ∀ x : X, x ∈ bOf x := by
      intro x
      by_cases hx : dist x x₀ ≤ 1
      · simp [bOf, hx]
      · have hx_gt : 1 < dist x x₀ := not_le.mp hx
        simp [bOf, hx, le_of_lt (by linarith : 0 < dist x x₀ / 2)]
    have hdisj : (Set.range bOf).PairwiseDisjoint id := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
      rw [Function.onFun, id_eq, id_eq, Set.disjoint_iff_inter_eq_empty]
      by_contra hinter
      rcases Set.nonempty_iff_ne_empty.mpr hinter with ⟨z, hzx, hzy⟩
      apply hne
      by_cases hx : dist x x₀ ≤ 1 <;> by_cases hy : dist y x₀ ≤ 1
      · simp [bOf, hx, hy]
      · simp only [bOf, hx, hy, ↓reduceIte, mem_closedBall] at hzx hzy
        have hy_gt : 1 < dist y x₀ := not_le.mp hy
        have htri : dist y x₀ ≤ max (dist y z) (dist z x₀) := dist_triangle_max y z x₀
        rw [dist_comm y z] at htri
        have hlt_y : max (dist z y) (dist z x₀) < dist y x₀ :=
          max_lt (by linarith) (lt_of_le_of_lt hzx hy_gt)
        exact (lt_irrefl _ (lt_of_le_of_lt htri hlt_y)).elim
      · simp only [bOf, hx, hy, ↓reduceIte, mem_closedBall] at hzx hzy
        have hx_gt : 1 < dist x x₀ := not_le.mp hx
        have htri : dist x x₀ ≤ max (dist x z) (dist z x₀) := dist_triangle_max x z x₀
        rw [dist_comm x z] at htri
        have hlt_x : max (dist z x) (dist z x₀) < dist x x₀ :=
          max_lt (by linarith) (lt_of_le_of_lt hzy hx_gt)
        exact (lt_irrefl _ (lt_of_le_of_lt htri hlt_x)).elim
      · simp only [bOf, hx, hy, ↓reduceIte] at hzx hzy ⊢
        have hx_gt : 1 < dist x x₀ := not_le.mp hx
        have hy_gt : 1 < dist y x₀ := not_le.mp hy
        have hzx_le : dist z x ≤ dist x x₀ / 2 := mem_closedBall.mp hzx
        have hzy_le : dist z y ≤ dist y x₀ / 2 := mem_closedBall.mp hzy
        have hlt_x : dist z x < dist x x₀ := by linarith
        have hlt_y : dist z y < dist y x₀ := by linarith
        have hzx₀ : dist z x₀ = dist x x₀ := by
          rw [dist_eq_max_of_dist_ne_dist z x x₀ (ne_of_lt hlt_x),
            max_eq_right (le_of_lt hlt_x)]
        have hzy₀ : dist z x₀ = dist y x₀ := by
          rw [dist_eq_max_of_dist_ne_dist z y x₀ (ne_of_lt hlt_y),
            max_eq_right (le_of_lt hlt_y)]
        have hd_eq : dist x x₀ = dist y x₀ := hzx₀.symm.trans hzy₀
        rw [← hd_eq] at hzy ⊢
        exact (closedBall_eq_of_mem hzx).trans (closedBall_eq_of_mem hzy).symm
    refine ⟨Set.range bOf, ?_, hdisj, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact hb_pos x
    · ext z; simp only [sUnion_range, mem_iUnion, mem_univ, iff_true]; exact ⟨z, hmem_self z⟩
  · have hcompl_ne : Uᶜ.Nonempty := nonempty_compl.mpr hU_univ
    let rOf : X → ℝ := fun x ↦ Metric.infDist x Uᶜ / 2
    have hr_pos : ∀ x ∈ U, 0 < rOf x := by
      intro x hx
      have hpos : 0 < Metric.infDist x Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hcompl_ne).mp fun hxc ↦ hxc hx
      exact half_pos hpos
    have hsub : ∀ x ∈ U, closedBall x (rOf x) ⊆ U := by
      intro x hx y hy
      by_contra hyc
      have hpos : 0 < Metric.infDist x Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hcompl_ne).mp fun hxc ↦ hxc hx
      have hle : Metric.infDist x Uᶜ ≤ dist x y := Metric.infDist_le_dist_of_mem hyc
      rw [mem_closedBall, dist_comm] at hy
      dsimp [rOf] at hy
      linarith
    let B : Set (Set X) := (fun x ↦ closedBall x (rOf x)) '' U
    have hdisj : B.PairwiseDisjoint id := by
      rintro _ ⟨x, hxU, rfl⟩ _ ⟨y, hyU, rfl⟩ hne
      rw [Function.onFun, id_eq, id_eq, Set.disjoint_iff_inter_eq_empty]
      by_contra hinter
      rcases Set.nonempty_iff_ne_empty.mpr hinter with ⟨z, hzx, hzy⟩
      apply hne
      dsimp only at hzx hzy ⊢
      have hx_pos : 0 < Metric.infDist x Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hcompl_ne).mp fun hxc ↦ hxc hxU
      have hy_pos : 0 < Metric.infDist y Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hcompl_ne).mp fun hyc ↦ hyc hyU
      have hd_eq : ∀ w ∈ Uᶜ, dist x w = dist y w := by
        intro w hw
        have hxz : dist z x < dist x w := by
          have h1 := mem_closedBall.mp hzx
          have h2 := Metric.infDist_le_dist_of_mem hw (x := x)
          dsimp [rOf] at h1
          linarith
        have hyz : dist z y < dist y w := by
          have h1 := mem_closedBall.mp hzy
          have h2 := Metric.infDist_le_dist_of_mem hw (x := y)
          dsimp [rOf] at h1
          linarith
        have eq1 : dist z w = dist x w := by
          rw [dist_eq_max_of_dist_ne_dist z x w (ne_of_lt hxz), max_eq_right (le_of_lt hxz)]
        have eq2 : dist z w = dist y w := by
          rw [dist_eq_max_of_dist_ne_dist z y w (ne_of_lt hyz), max_eq_right (le_of_lt hyz)]
        exact eq1.symm.trans eq2
      have hr_eq : rOf x = rOf y := by
        dsimp [rOf]
        congr 1
        apply le_antisymm
        · exact (Metric.le_infDist hcompl_ne).mpr fun w hw ↦
            hd_eq w hw ▸ Metric.infDist_le_dist_of_mem hw
        · exact (Metric.le_infDist hcompl_ne).mpr fun w hw ↦
            (hd_eq w hw).symm ▸ Metric.infDist_le_dist_of_mem hw
      rw [← hr_eq] at hzy ⊢
      exact (closedBall_eq_of_mem hzx).trans (closedBall_eq_of_mem hzy).symm
    refine ⟨B, ?_, hdisj, ?_⟩
    · rintro _ ⟨x, hxU, rfl⟩; exact ⟨x, rOf x, hr_pos x hxU, rfl⟩
    · apply Subset.antisymm
      · rintro z ⟨_, ⟨x, hxU, rfl⟩, hz⟩; exact hsub x hxU hz
      · intro x hxU
        exact mem_sUnion.mpr
          ⟨closedBall x (rOf x), ⟨x, hxU, rfl⟩, mem_closedBall_self (le_of_lt (hr_pos x hxU))⟩

/-- *Open Set Decomposition (separable ultrametric space, open balls)*: in a separable ultrametric
space `X`, every open set `U` is the union of a countable pairwise-disjoint family of
positive-radius open balls. -/
theorem exists_countable_disjoint_openBall_decomposition {X : Type*} [MetricSpace X]
    [IsUltrametricDist X] [TopologicalSpace.SeparableSpace X] {U : Set X} (hU : IsOpen U) :
    ∃ (B : Set (Set X)), B.Countable ∧ (∀ b ∈ B, ∃ x : X, ∃ r > 0, b = ball x r) ∧
      B.PairwiseDisjoint id ∧ ⋃₀ B = U := by
  rcases exists_disjoint_openBall_decomposition hU with ⟨B, hballs, hdisj, hU_eq⟩
  have hcnt : B.Countable := by
    refine hdisj.countable_of_isOpen (fun b hb ↦ ?_) (fun b hb ↦ ?_)
    · rcases hballs b hb with ⟨_, _, _, rfl⟩; exact isOpen_ball
    · rcases hballs b hb with ⟨x, r, hr, rfl⟩; exact ⟨x, mem_ball_self hr⟩
  exact ⟨B, hcnt, hballs, hdisj, hU_eq⟩

/-- *Open Set Decomposition (separable ultrametric space, closed balls)*: in a separable ultrametric
space `X`, every open set `U` is the union of a countable pairwise-disjoint family of
positive-radius closed balls. -/
theorem exists_countable_disjoint_closedBall_decomposition {X : Type*} [MetricSpace X]
    [IsUltrametricDist X] [TopologicalSpace.SeparableSpace X] {U : Set X} (hU : IsOpen U) :
    ∃ (B : Set (Set X)), B.Countable ∧ (∀ b ∈ B, ∃ x : X, ∃ r > 0, b = closedBall x r) ∧
      B.PairwiseDisjoint id ∧ ⋃₀ B = U := by
  rcases exists_disjoint_closedBall_decomposition hU with ⟨B, hballs, hdisj, hU_eq⟩
  have hcnt : B.Countable := by
    refine hdisj.countable_of_isOpen (fun b hb ↦ ?_) (fun b hb ↦ ?_)
    · rcases hballs b hb with ⟨x, r, hr, rfl⟩
      exact isOpen_closedBall x (ne_of_gt hr)
    · rcases hballs b hb with ⟨x, r, hr, rfl⟩
      exact ⟨x, mem_closedBall_self (le_of_lt hr)⟩
  exact ⟨B, hcnt, hballs, hdisj, hU_eq⟩

/-- *Compact Clopen Ball Decomposition*: in a compact ultrametric space `X`, every clopen subset `U`
is the union of a finite pairwise-disjoint family of positive-radius closed balls. -/
theorem exists_finite_disjoint_closedBall_of_isClopen {X : Type*} [MetricSpace X]
    [IsUltrametricDist X] [CompactSpace X] {U : Set X} (hU : IsClopen U) :
    ∃ (B : Finset (Set X)), (∀ b ∈ B, ∃ x : X, ∃ r > 0, b = closedBall x r) ∧
      (↑B : Set (Set X)).PairwiseDisjoint id ∧ ⋃ b ∈ B, b = U := by
  rcases exists_disjoint_closedBall_decomposition hU.isOpen with ⟨B, hballs, hdisj, hU_eq⟩
  have hopen_B : ∀ b ∈ B, IsOpen b := by
    intro b hb
    rcases hballs b hb with ⟨x, r, hr, rfl⟩
    exact isOpen_closedBall x (ne_of_gt hr)
  have hcov : U ⊆ ⋃ b ∈ B, b := by
    rw [← sUnion_eq_biUnion, hU_eq]
  rcases hU.isClosed.isCompact.elim_finite_subcover_image hopen_B hcov with
    ⟨F, hFB, hF_fin, hU_sub⟩
  refine ⟨hF_fin.toFinset, ?_, ?_, ?_⟩
  · intro b hb
    exact hballs b (hFB (hF_fin.mem_toFinset.mp hb))
  · rw [hF_fin.coe_toFinset]
    exact hdisj.subset hFB
  · simp_rw [hF_fin.mem_toFinset]
    apply Subset.antisymm _ hU_sub
    rintro z hz
    rcases mem_iUnion₂.mp hz with ⟨b, hbF, hzb⟩
    rw [← hU_eq]
    exact mem_sUnion.mpr ⟨b, hFB hbF, hzb⟩

/-- If an ultrametric space has no distances from `x` in the open interval `(r, r₁)` (`0 < r < r₁`),
then infinitely many positive radii `r'` yield the same closed ball
`closedBall x r' = closedBall x r`. -/
theorem infinite_closedBall_radii_of_gap {X : Type*} [PseudoMetricSpace X]
    {x : X} {r r₁ : ℝ} (hr : 0 < r) (hr₁ : r < r₁)
    (hgap : ∀ y : X, dist y x ≤ r ∨ r₁ ≤ dist y x) :
    {r' : ℝ | 0 < r' ∧ closedBall x r' = closedBall x r}.Infinite := by
  have hsub : Set.Ioo r r₁ ⊆ {r' : ℝ | 0 < r' ∧ closedBall x r' = closedBall x r} := by
    intro r' ⟨hrr', hr'r₁⟩
    refine ⟨lt_trans hr hrr', Subset.antisymm ?_ (closedBall_subset_closedBall (le_of_lt hrr'))⟩
    intro y hy
    rw [mem_closedBall] at hy ⊢
    rcases hgap y with hle | hge
    · exact hle
    · linarith
  exact (Set.Ioo_infinite hr₁).mono hsub

/-- In `ℚ_[p]` (and similarly `ℤ_[p]`), for every center `x` and positive radius `r > 0`, infinitely
many positive radii `r'` satisfy `closedBall x r' = closedBall x r`. -/
theorem infinite_closedBall_radii_padic (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) {r : ℝ} (hr : 0 < r) :
    {r' : ℝ | 0 < r' ∧ closedBall x r' = closedBall x r}.Infinite := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let k : ℤ := ⌊Real.log r / Real.log (p : ℝ)⌋
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hk_le : (k : ℝ) ≤ Real.log r / Real.log (p : ℝ) := Int.floor_le _
  have hk_lt : Real.log r / Real.log (p : ℝ) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hr_lt_next : r < (p : ℝ) ^ (k + 1) := by
    have hmul : Real.log r < ((k : ℝ) + 1) * Real.log (p : ℝ) :=
      (div_lt_iff₀ hlog_pos).mp hk_lt
    have hexp := Real.exp_strictMono hmul
    rw [Real.exp_log hr, mul_comm, ← Real.rpow_def_of_pos hp_pos,
      ← Int.cast_one, ← Int.cast_add, Real.rpow_intCast] at hexp
    exact hexp
  refine infinite_closedBall_radii_of_gap hr hr_lt_next fun y ↦ ?_
  by_cases hyx : y = x
  · left; simp [hyx, le_of_lt hr]
  · have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr hyx
    have hval : ‖y - x‖ = (p : ℝ) ^ (-(y - x).valuation) := by
      simpa using Padic.norm_eq_zpow_neg_valuation hsub_ne
    rw [dist_eq_norm, hval]
    rcases le_or_gt (-(y - x).valuation) k with hle | hgt
    · left
      have hpow_le : (p : ℝ) ^ (-(y - x).valuation) ≤ (p : ℝ) ^ k :=
        zpow_le_zpow_right₀ (le_of_lt hp_gt1) hle
      have hpk_le : (p : ℝ) ^ k ≤ r := by
        have hmul : (k : ℝ) * Real.log (p : ℝ) ≤ Real.log r :=
          (le_div_iff₀ hlog_pos).mp hk_le
        have hexp := Real.exp_monotone hmul
        rw [Real.exp_log hr, mul_comm, ← Real.rpow_def_of_pos hp_pos] at hexp
        simpa [Real.rpow_intCast] using hexp
      exact le_trans hpow_le hpk_le
    · right
      have hge1 : k + 1 ≤ -(y - x).valuation := by omega
      exact zpow_le_zpow_right₀ (le_of_lt hp_gt1) hge1

/-- If the set of norms `{‖v‖ | v : E}` in a normed additive group `E` is dense in `(0, ∞)`, then
every positive-radius closed ball `closedBall x r` (`r > 0`) determines its positive radius
uniquely: `{r' : ℝ | 0 < r' ∧ closedBall x r' = closedBall x r} = {r}`. -/
theorem unique_closedBall_radius_of_dense_norm {E : Type*} [SeminormedAddCommGroup E]
    (hdense : ∀ a b : ℝ, 0 < a → a < b → ∃ v : E, a < ‖v‖ ∧ ‖v‖ < b)
    (x : E) {r : ℝ} (hr : 0 < r) :
    {r' : ℝ | 0 < r' ∧ closedBall x r' = closedBall x r} = {r} := by
  ext r'
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hr', heq⟩
    rcases lt_trichotomy r' r with hlt | rfl | hgt
    · rcases hdense r' r hr' hlt with ⟨v, hv₁, hv₂⟩
      have hmem : x + v ∈ closedBall x r := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact le_of_lt hv₂
      rw [← heq, mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hmem
      linarith
    · rfl
    · rcases hdense r r' hr hgt with ⟨v, hv₁, hv₂⟩
      have hmem : x + v ∈ closedBall x r' := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact le_of_lt hv₂
      rw [heq, mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hmem
      linarith
  · rintro rfl
    exact ⟨hr, rfl⟩

private structure DiscreteRealCopy where
  val : ℝ

private instance : TopologicalSpace DiscreteRealCopy := ⊥

private instance : DiscreteTopology DiscreteRealCopy := ⟨rfl⟩

private noncomputable def discreteRealDist (a b : DiscreteRealCopy) : ℝ :=
  @ite ℝ (a = b) (Classical.propDecidable _) 0 1

private noncomputable instance : MetricSpace DiscreteRealCopy :=
  MetricSpace.ofDistTopology discreteRealDist
    (fun a ↦ by simp [discreteRealDist])
    (fun a b ↦ by dsimp [discreteRealDist]; by_cases h : a = b <;> simp [h, eq_comm])
    (fun a b c ↦ by
      dsimp [discreteRealDist]
      by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hac : a = c <;> simp_all)
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ by
        dsimp [discreteRealDist] at hy
        by_cases hxy : x = y
        · rwa [← hxy]
        · exfalso; simp [hxy] at hy; linarith⟩,
      fun _ ↦ isOpen_discrete s⟩)
    (fun a b h ↦ by
      dsimp [discreteRealDist] at h
      by_contra hne
      simp [hne] at h)

private theorem DiscreteRealCopy.dist_eq_one_of_ne {a b : DiscreteRealCopy} (h : a ≠ b) :
    dist a b = 1 := by
  change discreteRealDist a b = 1
  simp [discreteRealDist, h]

private theorem DiscreteRealCopy.dist_le_one (a b : DiscreteRealCopy) : dist a b ≤ 1 := by
  by_cases h : a = b
  · subst h; simp
  · rw [DiscreteRealCopy.dist_eq_one_of_ne h]

private instance : IsUltrametricDist DiscreteRealCopy where
  dist_triangle_max a b c := by
    by_cases hac : a = c
    · subst hac
      rw [dist_self]
      exact le_max_of_le_left dist_nonneg
    · rw [DiscreteRealCopy.dist_eq_one_of_ne hac]
      by_cases hab : a = b
      · subst hab
        rw [DiscreteRealCopy.dist_eq_one_of_ne hac]
        exact le_max_right _ _
      · rw [DiscreteRealCopy.dist_eq_one_of_ne hab]
        exact le_max_left _ _

/-- Separability cannot be omitted from the countable open-set decomposition theorem: it is not
true that in every ultrametric space `X`, every nonempty open set `U` is a countable union of
positive-radius open or closed balls. -/
theorem not_forall_countable_ball_union :
    ¬ (∀ (X : Type) [MetricSpace X] [IsUltrametricDist X] (U : Set X),
      IsOpen U → U.Nonempty →
        ∃ B : Set (Set X), B.Countable ∧
          (∀ b ∈ B, ∃ x : X, ∃ r > 0, b = ball x r ∨ b = closedBall x r) ∧
          ⋃₀ B = U) := by
  intro hall
  let z₀ : DiscreteRealCopy := ⟨0⟩
  let U : Set DiscreteRealCopy := Set.univ \ {z₀}
  have hopen : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro x hx
    refine ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩
    rw [mem_ball] at hy
    have hyx : y = x := by
      by_contra hne
      linarith [DiscreteRealCopy.dist_eq_one_of_ne hne]
    rwa [hyx]
  have hne : U.Nonempty := ⟨⟨1⟩, mem_univ _, fun h ↦ by
    have : (1 : ℝ) = 0 := congrArg DiscreteRealCopy.val (mem_singleton_iff.mp h)
    norm_num at this⟩
  obtain ⟨B, hcnt, hballs, hU_eq⟩ := hall DiscreteRealCopy U hopen hne
  have hb_sub : ∀ b ∈ B, b.Subsingleton := by
    intro b hb
    have hb_in_U : b ⊆ U := fun y hy ↦ hU_eq ▸ mem_sUnion.mpr ⟨b, hb, hy⟩
    rcases hballs b hb with ⟨x, r, hr, rfl | rfl⟩
    · by_cases hr1 : r ≤ 1
      · intro y₁ hy₁ y₂ hy₂
        rw [mem_ball] at hy₁ hy₂
        have h1 : y₁ = x := by
          by_contra hne1; linarith [DiscreteRealCopy.dist_eq_one_of_ne hne1]
        have h2 : y₂ = x := by
          by_contra hne2; linarith [DiscreteRealCopy.dist_eq_one_of_ne hne2]
        exact h1.trans h2.symm
      · push Not at hr1
        exfalso
        have hz₀_in : z₀ ∈ ball x r :=
          mem_ball.mpr (lt_of_le_of_lt (DiscreteRealCopy.dist_le_one z₀ x) hr1)
        exact (hb_in_U hz₀_in).2 (mem_singleton z₀)
    · by_cases hr1 : r < 1
      · intro y₁ hy₁ y₂ hy₂
        rw [mem_closedBall] at hy₁ hy₂
        have h1 : y₁ = x := by
          by_contra hne1; linarith [DiscreteRealCopy.dist_eq_one_of_ne hne1]
        have h2 : y₂ = x := by
          by_contra hne2; linarith [DiscreteRealCopy.dist_eq_one_of_ne hne2]
        exact h1.trans h2.symm
      · push Not at hr1
        exfalso
        have hz₀_in : z₀ ∈ closedBall x r :=
          mem_closedBall.mpr (le_trans (DiscreteRealCopy.dist_le_one z₀ x) hr1)
        exact (hb_in_U hz₀_in).2 (mem_singleton z₀)
  have hU_cnt : U.Countable := by
    rw [← hU_eq]
    exact hcnt.sUnion fun b hb ↦ (hb_sub b hb).countable
  have hR_cnt : (Set.univ : Set ℝ).Countable := by
    have heq : (Set.univ : Set ℝ) = {0} ∪ DiscreteRealCopy.val '' U := by
      ext t
      simp only [mem_univ, mem_union, mem_singleton_iff, mem_image, true_iff]
      by_cases ht : t = 0
      · exact Or.inl ht
      · exact Or.inr ⟨⟨t⟩, ⟨mem_univ _, fun h ↦ ht (congrArg DiscreteRealCopy.val h)⟩, rfl⟩
    rw [heq]
    exact (countable_singleton 0).union (hU_cnt.image DiscreteRealCopy.val)
  exact Cardinal.not_countable_real hR_cnt

end IsUltrametricDist
