module

public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure
public import PaperLib.Combinatorics.SimpleGraph.IntLineAut
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.MeasureTheory.MeasurableSpace.List

import Mathlib.Topology.Order.Basic

/-!
# General Vertex-Reinforced Random Walks and Open Conjectures on $\mathbb{Z}$ and Trees

This module formalizes pathwise occupation observables, one-step transition kernels, and
Ionescu–Tulcea trajectory measures for general vertex-reinforced random walks (VRRW) on locally
finite graphs without isolated vertices, together with canonical open conjectures on the integer
line $\mathbb{Z}$ and homogeneous trees $T_b$:

1. **Pathwise occupation observables**: `PaperLib.ProbabilityTheory.prefixVisitCount`,
   `PaperLib.ProbabilityTheory.walkVisitCount`, `PaperLib.ProbabilityTheory.walkVisitedFinset`,
   `PaperLib.ProbabilityTheory.walkRange`, `PaperLib.ProbabilityTheory.walkMaxVisitCount`, and
   `PaperLib.ProbabilityTheory.walkCondensateFraction`, with monotonicity, total-time
   conservation, and the pigeonhole lower bound $1 < R(t)\,m_1(t)$ ($R(t)^{-1} \le m_1(t)$) for all
   $t \ge 1$.
2. **VRRW transition law and Ionescu–Tulcea path measure**:
   `PaperLib.ProbabilityTheory.vrrwTransitionPMF`, `PaperLib.ProbabilityTheory.vrrwStepKernel`,
   `PaperLib.ProbabilityTheory.instIsMarkovKernelVrrwStepKernel`,
   `PaperLib.ProbabilityTheory.vrrwPathMeasure`,
   `PaperLib.ProbabilityTheory.instIsProbabilityMeasureVrrwPathMeasure`, and
   `PaperLib.ProbabilityTheory.condDistrib_vrrwPathMeasure`.
3. **Canonical open conjectures**:
   - `PaperLib.ProbabilityTheory.ChenKozmaUpperIntervalConjecture`: recurrence question of Chen
     and Kozma (2014) for the sublinear VRRW on `SimpleGraph.intLineGraph` with weight
     $n \mapsto 1 + \beta n^a$ ($1/2 \le a < 1$, $\beta > 0$).
   - `PaperLib.ProbabilityTheory.TreeVRRWCondensationConjecture`: existence of a sharp condensation
     threshold $\beta_c > 0$ on `SimpleGraph.homogeneousTree b` ($b \ge 2$, $0 < a < 1$)
     separating vanishing condensate fraction $m_1(t) \to 0$ from positive $\liminf_{t \to \infty}
     m_1(t)$ with positive probability (Koo & Ju 2026).
   - `PaperLib.ProbabilityTheory.TreeVRRWUnboundedRangeConjecture`: almost-sure divergence of the
     visited range $R(t) \to \infty$ for the sublinear VRRW on `SimpleGraph.homogeneousTree b`
     ($b \ge 2$, $0 < a < 1$, $\beta \ge 0$) (Koo & Ju 2026).
4. **Unconditional witnesses and conditional consequences**: a concrete nearest-neighbor trajectory
   on `SimpleGraph.homogeneousTree 2` realizing $R(3) = 3$, $m_1(3) = 2/3$, and $R(3)\,m_1(3) = 2 >
   1$, together with a $t = 0$ sharpness witness and conditional reciprocal-range convergence
   `PaperLib.ProbabilityTheory.TreeVRRWUnboundedRangeConjecture.ae_tendsto_inv_walkRange_zero`.

## Main declarations

- **Pathwise observables**: `PaperLib.ProbabilityTheory.prefixVisitCount`,
  `PaperLib.ProbabilityTheory.walkVisitCount`, `PaperLib.ProbabilityTheory.walkVisitedFinset`,
  `PaperLib.ProbabilityTheory.walkRange`, `PaperLib.ProbabilityTheory.walkMaxVisitCount`,
  `PaperLib.ProbabilityTheory.walkCondensateFraction`, and
  `PaperLib.ProbabilityTheory.one_lt_walkRange_mul_walkCondensateFraction`.
- **VRRW kernel and path measure**: `PaperLib.ProbabilityTheory.vrrwTransitionPMF`,
  `PaperLib.ProbabilityTheory.vrrwStepKernel`,
  `PaperLib.ProbabilityTheory.instIsMarkovKernelVrrwStepKernel`,
  `PaperLib.ProbabilityTheory.vrrwPathMeasure`,
  `PaperLib.ProbabilityTheory.instIsProbabilityMeasureVrrwPathMeasure`, and
  `PaperLib.ProbabilityTheory.condDistrib_vrrwPathMeasure`.
- **Open conjectures**: `PaperLib.ProbabilityTheory.ChenKozmaUpperIntervalConjecture`,
  `PaperLib.ProbabilityTheory.TreeVRRWCondensationConjecture`, and
  `PaperLib.ProbabilityTheory.TreeVRRWUnboundedRangeConjecture` with `_def` and `_iff`
  characterizations.
- **Witnesses and corollaries**: `PaperLib.ProbabilityTheory.binaryTreeWitnessPath`,
  `PaperLib.ProbabilityTheory.isWalk_binaryTreeWitnessPath`,
  `PaperLib.ProbabilityTheory.binaryTreeWitnessPath_condensate_bound`, and
  `PaperLib.ProbabilityTheory.TreeVRRWUnboundedRangeConjecture.ae_tendsto_inv_walkRange_zero`.

All results are proved under standard Lean axioms.

## References

* R. Pemantle, *Vertex-reinforced random walk*, Probab. Theory Relat. Fields (1992),
  doi:10.1007/bf01205239.
* R. Pemantle and S. Volkov, *Vertex-Reinforced Random Walk on $\mathbb{Z}$ Has Finite
  Range*, Ann. Probab. (1999), doi:10.1214/aop/1022677452.
* S. Volkov, *Vertex-reinforced random walk on arbitrary graphs*, Ann. Probab. (2001),
  doi:10.1214/aop/1008956322.
* B. Davis and S. Volkov, *Vertex-reinforced jump processes on trees and finite graphs*,
  Probab. Theory Relat. Fields (2003), doi:10.1007/s00440-003-0286-y.
* P. Tarrès, *Vertex-reinforced random walk on $\mathbb{Z}$ eventually gets stuck on five
  points*, Ann. Probab. (2004), doi:10.1214/009117907000000694.
* J. Chen and G. Kozma, *Vertex-reinforced random walk on $\mathbb{Z}$ with sub-square-root
  weights is recurrent*, C. R. Math. Acad. Sci. Paris (2014),
  doi:10.1016/j.crma.2014.03.019.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press
  (2016), doi:10.1017/9781316672815.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory

open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Pathwise Visit Counts, Range, and Condensate Fraction -/

section PathObservables

variable {V : Type*}

/-- Number of time indices `i ≤ n` at which the finite prefix `x : Π _i : Finset.Iic n, V`
visits vertex `u`. -/
noncomputable def prefixVisitCount {n : ℕ} (x : Π _i : Finset.Iic n, V) (u : V) : ℕ := by
  classical
  exact #{i : Finset.Iic n | x i = u}

/-- Definitional expansion of `PaperLib.ProbabilityTheory.prefixVisitCount`. -/
theorem prefixVisitCount_def [DecidableEq V] {n : ℕ} (x : Π _i : Finset.Iic n, V) (u : V) :
    prefixVisitCount x u = #{i : Finset.Iic n | x i = u} := by
  classical
  simp only [prefixVisitCount]
  exact congrArg Finset.card (Finset.filter_congr_decidable _ (fun i ↦ x i = u) _)

/-- At time `0`, `prefixVisitCount x u` equals `1` if `x 0 = u` and `0` otherwise. -/
@[simp, grind =]
theorem prefixVisitCount_zero [DecidableEq V] (x : Π _i : Finset.Iic 0, V) (u : V) :
    prefixVisitCount x u = if x ⟨0, Finset.mem_Iic.2 le_rfl⟩ = u then 1 else 0 := by
  classical
  rw [prefixVisitCount_def]
  have huniv : (Finset.univ : Finset (Finset.Iic 0)) = {⟨0, Finset.mem_Iic.2 le_rfl⟩} := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    exact Nat.le_zero.mp (Finset.mem_Iic.mp hi)
  rw [huniv, Finset.filter_singleton]
  split_ifs <;> simp

/-- Any vertex appearing in the prefix `x` has strictly positive `prefixVisitCount`. -/
theorem prefixVisitCount_pos_of_mem {n : ℕ} {x : Π _i : Finset.Iic n, V} {u : V}
    (hu : u ∈ Set.range x) : 0 < prefixVisitCount x u := by
  classical
  obtain ⟨i, rfl⟩ := hu
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

/-- Summing `prefixVisitCount x u` over any finite set containing the range of `x` yields
`n + 1`. -/
theorem sum_prefixVisitCount_eq {n : ℕ} (x : Π _i : Finset.Iic n, V) (s : Finset V)
    (hs : ∀ i : Finset.Iic n, x i ∈ s) :
    ∑ u ∈ s, prefixVisitCount x u = n + 1 := by
  classical
  have hsum : ∑ u ∈ s, prefixVisitCount x u = (Finset.univ : Finset (Finset.Iic n)).card := by
    simpa [prefixVisitCount] using
      (Finset.card_eq_sum_card_fiberwise (f := x) (s := Finset.univ) (t := s)
        (fun i _ ↦ hs i)).symm
  rw [hsum, Finset.card_univ, Fintype.card_coe, Nat.card_Iic]

/-- Number of time steps `i ≤ t` at which an infinite trajectory `x : ℕ → V` visits vertex `u`.
-/
noncomputable def walkVisitCount (x : ℕ → V) (t : ℕ) (u : V) : ℕ := by
  classical
  exact #{i ∈ Finset.Iic t | x i = u}

/-- Definitional expansion of `PaperLib.ProbabilityTheory.walkVisitCount`. -/
theorem walkVisitCount_def [DecidableEq V] (x : ℕ → V) (t : ℕ) (u : V) :
    walkVisitCount x t u = #{i ∈ Finset.Iic t | x i = u} := by
  classical
  simp only [walkVisitCount]
  exact congrArg Finset.card (Finset.filter_congr_decidable _ (fun i ↦ x i = u) _)

/-- At time `0`, `walkVisitCount x 0 u` equals `1` if `x 0 = u` and `0` otherwise. -/
@[simp, grind =]
theorem walkVisitCount_zero [DecidableEq V] (x : ℕ → V) (u : V) :
    walkVisitCount x 0 u = if x 0 = u then 1 else 0 := by
  classical
  rw [walkVisitCount_def]
  have h0 : Finset.Iic 0 = {0} := by decide
  rw [h0, Finset.filter_singleton]
  split_ifs <;> simp

/-- One-step recurrence for `walkVisitCount` from time `t` to time `t + 1`. -/
theorem walkVisitCount_succ [DecidableEq V] (x : ℕ → V) (t : ℕ) (u : V) :
    walkVisitCount x (t + 1) u = walkVisitCount x t u + if x (t + 1) = u then 1 else 0 := by
  classical
  rw [walkVisitCount_def, walkVisitCount_def]
  have hIic : Finset.Iic (t + 1) = insert (t + 1) (Finset.Iic t) := by
    ext i; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
  have hnot : t + 1 ∉ Finset.Iic t := by simp only [Finset.mem_Iic]; omega
  rw [hIic, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun hm ↦ hnot (Finset.mem_filter.mp hm).1)]
  · rw [add_zero]

/-- `walkVisitCount x t u` coincides with `prefixVisitCount` applied to the length-`(t + 1)`
prefix of `x`. -/
theorem walkVisitCount_eq_prefixVisitCount (x : ℕ → V) (t : ℕ) (u : V) :
    walkVisitCount x t u = prefixVisitCount (fun i : Finset.Iic t ↦ x i) u := by
  classical
  simp only [walkVisitCount, prefixVisitCount]
  refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).1⟩)
    (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
  rintro ⟨i, hi⟩ him
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, (Finset.mem_filter.mp him).2⟩, rfl⟩

/-- Summing `walkVisitCount x t u` over any finite set containing `x '' Iic t` yields `t + 1`.
-/
theorem sum_walkVisitCount_eq (x : ℕ → V) (t : ℕ) (s : Finset V)
    (hs : ∀ i ∈ Finset.Iic t, x i ∈ s) :
    ∑ u ∈ s, walkVisitCount x t u = t + 1 := by
  simp_rw [walkVisitCount_eq_prefixVisitCount]
  exact sum_prefixVisitCount_eq (fun i : Finset.Iic t ↦ x i) s fun i ↦ hs i.1 i.2

/-- Finite set of distinct vertices visited by `x : ℕ → V` up to time `t`. -/
noncomputable def walkVisitedFinset (x : ℕ → V) (t : ℕ) : Finset V := by
  classical
  exact (Finset.Iic t).image x

/-- Definitional expansion of `PaperLib.ProbabilityTheory.walkVisitedFinset`. -/
theorem walkVisitedFinset_def [DecidableEq V] (x : ℕ → V) (t : ℕ) :
    walkVisitedFinset x t = (Finset.Iic t).image x := by
  classical
  ext u; simp [walkVisitedFinset]

/-- Membership characterization for `walkVisitedFinset x t`. -/
@[grind =]
theorem mem_walkVisitedFinset_iff (x : ℕ → V) (t : ℕ) (u : V) :
    u ∈ walkVisitedFinset x t ↔ ∃ i ≤ t, x i = u := by
  classical
  simp [walkVisitedFinset]

/-- `walkVisitedFinset x t` is always nonempty since `x 0` is visited at time `0 ≤ t`. -/
theorem walkVisitedFinset_nonempty (x : ℕ → V) (t : ℕ) : (walkVisitedFinset x t).Nonempty :=
  ⟨x 0, (mem_walkVisitedFinset_iff x t (x 0)).mpr ⟨0, Nat.zero_le t, rfl⟩⟩

/-- Total number of visits across all vertices in `walkVisitedFinset x t` equals `t + 1`. -/
theorem sum_walkVisitCount_visitedFinset (x : ℕ → V) (t : ℕ) :
    ∑ u ∈ walkVisitedFinset x t, walkVisitCount x t u = t + 1 :=
  sum_walkVisitCount_eq x t (walkVisitedFinset x t) fun i hi ↦
    (mem_walkVisitedFinset_iff x t (x i)).mpr ⟨i, Finset.mem_Iic.mp hi, rfl⟩

/-- Number of distinct vertices visited by `x : ℕ → V` up to time `t`. -/
noncomputable def walkRange (x : ℕ → V) (t : ℕ) : ℕ := (walkVisitedFinset x t).card

/-- Definitional expansion of `PaperLib.ProbabilityTheory.walkRange`. -/
theorem walkRange_def (x : ℕ → V) (t : ℕ) :
    walkRange x t = (walkVisitedFinset x t).card := by rfl

/-- At every time `t`, at least `1` vertex has been visited. -/
theorem one_le_walkRange (x : ℕ → V) (t : ℕ) : 1 ≤ walkRange x t :=
  Finset.Nonempty.card_pos (walkVisitedFinset_nonempty x t)

/-- At most `t + 1` distinct vertices can be visited by time `t`. -/
theorem walkRange_le_succ (x : ℕ → V) (t : ℕ) : walkRange x t ≤ t + 1 := by
  classical
  rw [walkRange_def, walkVisitedFinset_def]
  exact Finset.card_image_le.trans_eq (Nat.card_Iic t)

/-- The visited range `walkRange x` is nondecreasing in time `t`. -/
theorem monotone_walkRange (x : ℕ → V) : Monotone (walkRange x) := by
  intro s t hst
  refine Finset.card_le_card fun u hu ↦ ?_
  obtain ⟨i, his, rfl⟩ := (mem_walkVisitedFinset_iff x s u).mp hu
  exact (mem_walkVisitedFinset_iff x t (x i)).mpr ⟨i, his.trans hst, rfl⟩

/-- Maximum visit count among all vertices visited by `x` up to time `t`. -/
noncomputable def walkMaxVisitCount (x : ℕ → V) (t : ℕ) : ℕ :=
  (walkVisitedFinset x t).sup (walkVisitCount x t)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.walkMaxVisitCount`. -/
theorem walkMaxVisitCount_def (x : ℕ → V) (t : ℕ) :
    walkMaxVisitCount x t = (walkVisitedFinset x t).sup (walkVisitCount x t) := by rfl

/-- Every vertex's visit count up to time `t` is bounded above by `walkMaxVisitCount x t`. -/
theorem le_walkMaxVisitCount (x : ℕ → V) (t : ℕ) (u : V) :
    walkVisitCount x t u ≤ walkMaxVisitCount x t := by
  by_cases hu : u ∈ walkVisitedFinset x t
  · exact Finset.le_sup (f := walkVisitCount x t) hu
  · have hzero : walkVisitCount x t u = 0 := by
      classical
      rw [walkVisitCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi hxi
      exact hu ((mem_walkVisitedFinset_iff x t u).mpr ⟨i, Finset.mem_Iic.mp hi, hxi⟩)
    rw [hzero]
    exact Nat.zero_le _

/-- There exists a visited vertex realizing `walkMaxVisitCount x t`. -/
theorem exists_walkVisitCount_eq_walkMaxVisitCount (x : ℕ → V) (t : ℕ) :
    ∃ u ∈ walkVisitedFinset x t, walkVisitCount x t u = walkMaxVisitCount x t := by
  obtain ⟨u, hu, hmax⟩ :=
    Finset.exists_mem_eq_sup (walkVisitedFinset x t) (walkVisitedFinset_nonempty x t)
      (walkVisitCount x t)
  exact ⟨u, hu, hmax.symm⟩

/-- The maximum visit count `walkMaxVisitCount x t` is strictly positive for all `t`. -/
theorem walkMaxVisitCount_pos (x : ℕ → V) (t : ℕ) : 0 < walkMaxVisitCount x t := by
  have hpos : 0 < walkVisitCount x t (x 0) := by
    rw [walkVisitCount_eq_prefixVisitCount]
    exact prefixVisitCount_pos_of_mem ⟨⟨0, Finset.mem_Iic.2 (Nat.zero_le t)⟩, rfl⟩
  exact lt_of_lt_of_le hpos (le_walkMaxVisitCount x t (x 0))

/-- Pigeonhole bound: total visits up to time `t` are at most
`walkRange x t * walkMaxVisitCount x t`. -/
theorem sum_walkVisitCount_le_walkRange_mul_walkMaxVisitCount (x : ℕ → V) (t : ℕ) :
    ∑ u ∈ walkVisitedFinset x t, walkVisitCount x t u ≤
      walkRange x t * walkMaxVisitCount x t := by
  simpa [walkRange_def, smul_eq_mul] using
    Finset.sum_le_card_nsmul (walkVisitedFinset x t) (walkVisitCount x t) (walkMaxVisitCount x t)
      fun u _ ↦ le_walkMaxVisitCount x t u

/-- Condensate fraction `m₁(t) = max_u n_u(t) / t` measuring the largest single-vertex occupation
share at time `t` (equal to `0` at `t = 0` by totalized real division). -/
noncomputable def walkCondensateFraction (x : ℕ → V) (t : ℕ) : ℝ :=
  (walkMaxVisitCount x t : ℝ) / (t : ℝ)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.walkCondensateFraction`. -/
theorem walkCondensateFraction_def (x : ℕ → V) (t : ℕ) :
    walkCondensateFraction x t = (walkMaxVisitCount x t : ℝ) / (t : ℝ) := by rfl

/-- The condensate fraction `walkCondensateFraction x t` is always nonnegative. -/
theorem walkCondensateFraction_nonneg (x : ℕ → V) (t : ℕ) : 0 ≤ walkCondensateFraction x t := by
  rw [walkCondensateFraction_def]; positivity

/-- For all `t ≥ 1`, the product `walkRange x t * walkCondensateFraction x t` strictly exceeds
`1`. -/
theorem one_lt_walkRange_mul_walkCondensateFraction (x : ℕ → V) {t : ℕ} (ht : 1 ≤ t) :
    1 < (walkRange x t : ℝ) * walkCondensateFraction x t := by
  have hsum : t + 1 ≤ walkRange x t * walkMaxVisitCount x t :=
    (sum_walkVisitCount_visitedFinset x t).symm.trans_le
      (sum_walkVisitCount_le_walkRange_mul_walkMaxVisitCount x t)
  have hreal : (t : ℝ) < (walkRange x t : ℝ) * (walkMaxVisitCount x t : ℝ) := by
    have h1 : (t : ℝ) < (t : ℝ) + 1 := lt_add_one (t : ℝ)
    have h2 : ((t + 1 : ℕ) : ℝ) ≤ ((walkRange x t * walkMaxVisitCount x t : ℕ) : ℝ) := by
      exact_mod_cast hsum
    push_cast at h2
    exact lt_of_lt_of_le h1 h2
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  rw [walkCondensateFraction_def, mul_div_assoc']
  exact (one_lt_div ht_pos).mpr hreal

/-- For all `t ≥ 1`, the reciprocal visited range `(walkRange x t : ℝ)⁻¹` is bounded above by
`walkCondensateFraction x t`. -/
theorem inv_walkRange_le_walkCondensateFraction (x : ℕ → V) {t : ℕ} (ht : 1 ≤ t) :
    (walkRange x t : ℝ)⁻¹ ≤ walkCondensateFraction x t := by
  have hr_pos : (0 : ℝ) < (walkRange x t : ℝ) := by exact_mod_cast one_le_walkRange x t
  rw [inv_le_iff_one_le_mul₀ hr_pos, mul_comm]
  exact (one_lt_walkRange_mul_walkCondensateFraction x ht).le

/-- Pathwise consequence: if `walkCondensateFraction x t → 0` as `t → ∞`, then the reciprocal
visited range `(walkRange x t : ℝ)⁻¹ → 0` as `t → ∞`. -/
theorem tendsto_inv_walkRange_zero_of_tendsto_condensateFraction {x : ℕ → V}
    (h : Filter.Tendsto (fun t ↦ walkCondensateFraction x t) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t ↦ (walkRange x t : ℝ)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ inv_walkRange_le_walkCondensateFraction x ht⟩)

end PathObservables

/-! ### 2. VRRW One-Step Transition Kernel and Trajectory Measure -/

section VRRWMeasure

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- Total reinforcement weight over the neighbors of `x n` in `G`. -/
theorem vrrwNeighborWeightSum_pos (hdeg : ∀ v, 0 < G.degree v) (w : ℕ → ℝ)
    (hw : ∀ n, 0 < w n) {n : ℕ} (x : Π _i : Finset.Iic n, V) :
    0 < ∑ u' ∈ G.neighborFinset (x ⟨n, Finset.mem_Iic.2 le_rfl⟩),
      w (prefixVisitCount x u') := by
  have hne : (G.neighborFinset (x ⟨n, Finset.mem_Iic.2 le_rfl⟩)).Nonempty :=
    Finset.card_pos.mp ((G.card_neighborFinset_eq_degree _).symm ▸ hdeg _)
  exact Finset.sum_pos (fun u' _ ↦ hw (prefixVisitCount x u')) hne

/-- One-step transition probability mass function for the vertex-reinforced random walk on `G`
with reinforcement weights `w`, given trajectory prefix `x : Π _i : Finset.Iic n, V`. -/
noncomputable def vrrwTransitionPMF (hdeg : ∀ v, 0 < G.degree v) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (n : ℕ) (x : Π _i : Finset.Iic n, V) : PMF V := by
  classical
  let v : V := x ⟨n, Finset.mem_Iic.2 le_rfl⟩
  let S : Finset V := G.neighborFinset v
  let Z : ℝ := ∑ u' ∈ S, w (prefixVisitCount x u')
  have hZ : 0 < Z := vrrwNeighborWeightSum_pos G hdeg w hw x
  refine PMF.ofFinset
    (fun u ↦ if u ∈ S then ENNReal.ofReal (w (prefixVisitCount x u) / Z) else 0)
    S ?_ (fun u hu ↦ ite_eq_right hu)
  have hnonneg : ∀ u ∈ S, 0 ≤ w (prefixVisitCount x u) / Z := fun u _ ↦
    div_nonneg (hw (prefixVisitCount x u)).le hZ.le
  calc
    ∑ u ∈ S, (if u ∈ S then ENNReal.ofReal (w (prefixVisitCount x u) / Z) else 0)
      = ∑ u ∈ S, ENNReal.ofReal (w (prefixVisitCount x u) / Z) :=
        Finset.sum_congr rfl fun u hu ↦ ite_eq_left hu
    _ = ENNReal.ofReal (∑ u ∈ S, w (prefixVisitCount x u) / Z) :=
        (ENNReal.ofReal_sum_of_nonneg hnonneg).symm
    _ = ENNReal.ofReal (Z / Z) := by rw [← Finset.sum_div]
    _ = 1 := by rw [div_self hZ.ne', ENNReal.ofReal_one]

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.vrrwTransitionPMF`. -/
@[simp]
theorem vrrwTransitionPMF_apply (hdeg : ∀ v, 0 < G.degree v) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (n : ℕ) (x : Π _i : Finset.Iic n, V) (u : V)
    [Decidable (G.Adj (x ⟨n, Finset.mem_Iic.2 le_rfl⟩) u)] :
    vrrwTransitionPMF G hdeg w hw n x u =
      if G.Adj (x ⟨n, Finset.mem_Iic.2 le_rfl⟩) u
      then ENNReal.ofReal (w (prefixVisitCount x u) /
        ∑ u' ∈ G.neighborFinset (x ⟨n, Finset.mem_Iic.2 le_rfl⟩), w (prefixVisitCount x u'))
      else 0 := by
  classical
  dsimp only [vrrwTransitionPMF]
  rw [PMF.ofFinset_apply]
  simp only [G.mem_neighborFinset]

/-- Evaluation of `vrrwTransitionPMF` on an adjacent vertex. -/
theorem vrrwTransitionPMF_apply_of_adj (hdeg : ∀ v, 0 < G.degree v) (w : ℕ → ℝ)
    (hw : ∀ n, 0 < w n) (n : ℕ) (x : Π _i : Finset.Iic n, V) {u : V}
    (hu : G.Adj (x ⟨n, Finset.mem_Iic.2 le_rfl⟩) u) :
    vrrwTransitionPMF G hdeg w hw n x u =
      ENNReal.ofReal (w (prefixVisitCount x u) /
        ∑ u' ∈ G.neighborFinset (x ⟨n, Finset.mem_Iic.2 le_rfl⟩), w (prefixVisitCount x u')) := by
  classical
  rw [vrrwTransitionPMF_apply, ite_eq_left hu]

/-- Evaluation of `vrrwTransitionPMF` on a non-adjacent vertex. -/
theorem vrrwTransitionPMF_apply_of_not_adj (hdeg : ∀ v, 0 < G.degree v) (w : ℕ → ℝ)
    (hw : ∀ n, 0 < w n) (n : ℕ) (x : Π _i : Finset.Iic n, V) {u : V}
    (hu : ¬ G.Adj (x ⟨n, Finset.mem_Iic.2 le_rfl⟩) u) :
    vrrwTransitionPMF G hdeg w hw n x u = 0 := by
  classical
  rw [vrrwTransitionPMF_apply, ite_eq_right hu]

/-- Support of `PaperLib.ProbabilityTheory.vrrwTransitionPMF`: all neighbors of `x n`. -/
@[simp]
theorem support_vrrwTransitionPMF (hdeg : ∀ v, 0 < G.degree v) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (n : ℕ) (x : Π _i : Finset.Iic n, V) :
    (vrrwTransitionPMF G hdeg w hw n x).support =
      G.neighborSet (x ⟨n, Finset.mem_Iic.2 le_rfl⟩) := by
  ext u
  rw [PMF.mem_support_iff, SimpleGraph.mem_neighborSet]
  have hZ : 0 < ∑ u' ∈ G.neighborFinset (x ⟨n, Finset.mem_Iic.2 le_rfl⟩),
      w (prefixVisitCount x u') := vrrwNeighborWeightSum_pos G hdeg w hw x
  by_cases hadj : G.Adj (x ⟨n, Finset.mem_Iic.2 le_rfl⟩) u
  · rw [vrrwTransitionPMF_apply_of_adj G hdeg w hw n x hadj]
    have hpos : 0 < w (prefixVisitCount x u) /
        ∑ u' ∈ G.neighborFinset (x ⟨n, Finset.mem_Iic.2 le_rfl⟩), w (prefixVisitCount x u') :=
      div_pos (hw _) hZ
    simp [hadj, hpos]
  · rw [vrrwTransitionPMF_apply_of_not_adj G hdeg w hw n x hadj]
    simp [hadj]

private lemma measurable_nat_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {d : α → ℕ} (hd : Measurable d) (g : ℕ → α → β) (hg : ∀ m, Measurable (g m)) :
    Measurable fun x ↦ g (d x) x := by
  intro U hU
  have heq : (fun x ↦ g (d x) x) ⁻¹' U = ⋃ m : ℕ, (d ⁻¹' {m} ∩ g m ⁻¹' U) := by ext x; simp
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦ (hd (measurableSet_singleton m)).inter (hg m hU)

private noncomputable def graphNeighborAt (k : ℕ) (v : V) : V := by
  classical
  exact if hk : k < (G.neighborFinset v).card
    then ((G.neighborFinset v).equivFin.symm ⟨k, hk⟩).1
    else v

private lemma sum_neighborFinset_eq_range (v : V) (f : V → ℝ) :
    ∑ u ∈ G.neighborFinset v, f u =
      ∑ k ∈ Finset.range (G.degree v), f (graphNeighborAt G k v) := by
  classical
  rw [← G.card_neighborFinset_eq_degree v]
  refine Finset.sum_bij (fun u hu ↦ ((G.neighborFinset v).equivFin ⟨u, hu⟩).1)
    (fun u hu ↦ Finset.mem_range.mpr ((G.neighborFinset v).equivFin ⟨u, hu⟩).2)
    (fun u₁ hu₁ u₂ hu₂ h ↦ Subtype.mk.inj ((G.neighborFinset v).equivFin.injective (Fin.ext h)))
    (fun k hk ↦ by
      have hk' : k < (G.neighborFinset v).card :=
        G.card_neighborFinset_eq_degree v ▸ Finset.mem_range.mp hk
      exact ⟨((G.neighborFinset v).equivFin.symm ⟨k, hk'⟩).1,
        ((G.neighborFinset v).equivFin.symm ⟨k, hk'⟩).2,
        congrArg Fin.val ((G.neighborFinset v).equivFin.apply_symm_apply ⟨k, hk'⟩)⟩)
    (fun u hu ↦ by
      have hk : ((G.neighborFinset v).equivFin ⟨u, hu⟩).1 < (G.neighborFinset v).card :=
        ((G.neighborFinset v).equivFin ⟨u, hu⟩).2
      have hnbr : graphNeighborAt G ((G.neighborFinset v).equivFin ⟨u, hu⟩).1 v =
          ((G.neighborFinset v).equivFin.symm ((G.neighborFinset v).equivFin ⟨u, hu⟩)).1 := by
        dsimp only [graphNeighborAt]; rw [dite_eq_left hk]
      rw [hnbr, Equiv.symm_apply_apply])

/-- Measurability of the transition measure map `x ↦ (vrrwTransitionPMF G hdeg w hw n x).toMeasure`.
-/
theorem measurable_vrrwTransitionPMF_toMeasure
    [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableEq V]
    (hdeg : ∀ v, 0 < G.degree v) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (n : ℕ) :
    Measurable fun x : Π _i : Finset.Iic n, V ↦ (vrrwTransitionPMF G hdeg w hw n x).toMeasure := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  let cur : (Π _i : Finset.Iic n, V) → V :=
    fun x ↦ x (⟨n, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic n)
  have hcur : Measurable cur := measurable_pi_apply (⟨n, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic n)
  have hvisit_meas : ∀ k : ℕ,
      Measurable fun x : Π _i : Finset.Iic n, V ↦
        prefixVisitCount x (graphNeighborAt G k (cur x)) := by
    intro k
    have hnbr : Measurable fun x ↦ graphNeighborAt G k (cur x) :=
      (Measurable.of_discrete (f := graphNeighborAt G k)).comp hcur
    have hsum_eq : (fun x : Π _i : Finset.Iic n, V ↦
          prefixVisitCount x (graphNeighborAt G k (cur x))) =
        fun x ↦ ∑ i : Finset.Iic n, if x i = graphNeighborAt G k (cur x) then 1 else 0 := by
      ext x; simp [prefixVisitCount]
    rw [hsum_eq]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) hnbr)
        measurable_const measurable_const
  let numF : ℕ → (Π _i : Finset.Iic n, V) → ℝ := fun m x ↦
    ∑ k ∈ Finset.range m,
      if graphNeighborAt G k (cur x) ∈ s then w (prefixVisitCount x (graphNeighborAt G k (cur x)))
      else 0
  let denF : ℕ → (Π _i : Finset.Iic n, V) → ℝ := fun m x ↦
    ∑ k ∈ Finset.range m, w (prefixVisitCount x (graphNeighborAt G k (cur x)))
  have hdeg_meas : Measurable fun x : Π _i : Finset.Iic n, V ↦ G.degree (cur x) :=
    (Measurable.of_discrete (f := fun v ↦ G.degree v)).comp hcur
  have hnum : Measurable fun x ↦ numF (G.degree (cur x)) x :=
    measurable_nat_comp hdeg_meas numF fun m ↦
      Finset.measurable_sum (Finset.range m) fun k _ ↦
        Measurable.ite (measurableSet_setOfPred.mpr
          ((Measurable.of_discrete (f := fun v ↦ graphNeighborAt G k v ∈ s)).comp hcur))
          ((Measurable.of_discrete (f := w)).comp (hvisit_meas k)) measurable_const
  have hden : Measurable fun x ↦ denF (G.degree (cur x)) x :=
    measurable_nat_comp hdeg_meas denF fun m ↦
      Finset.measurable_sum (Finset.range m) fun k _ ↦
        (Measurable.of_discrete (f := w)).comp (hvisit_meas k)
  suffices heq : (fun x : Π _i : Finset.Iic n, V ↦
      (vrrwTransitionPMF G hdeg w hw n x).toMeasure s) =
      fun x ↦ ENNReal.ofReal (numF (G.degree (cur x)) x / denF (G.degree (cur x)) x) by
    rw [heq]; exact ENNReal.measurable_ofReal.comp (hnum.div hden)
  ext x
  dsimp only [vrrwTransitionPMF]
  rw [PMF.toMeasure_ofFinset_apply (ht := MeasurableSet.of_discrete)]
  have hden_eq : denF (G.degree (cur x)) x =
      ∑ u' ∈ G.neighborFinset (cur x), w (prefixVisitCount x u') :=
    (sum_neighborFinset_eq_range G (cur x) (fun u' ↦ w (prefixVisitCount x u'))).symm
  have hZ : 0 < ∑ u' ∈ G.neighborFinset (cur x), w (prefixVisitCount x u') :=
    vrrwNeighborWeightSum_pos G hdeg w hw x
  have hnum_eq : numF (G.degree (cur x)) x = ∑ u ∈ G.neighborFinset (cur x),
      if u ∈ s then w (prefixVisitCount x u) else 0 :=
    (sum_neighborFinset_eq_range G (cur x)
      (fun u ↦ if u ∈ s then w (prefixVisitCount x u) else 0)).symm
  rw [hnum_eq, hden_eq]
  have htsum : (∑' u, s.indicator (fun u ↦ if u ∈ G.neighborFinset (cur x)
      then ENNReal.ofReal (w (prefixVisitCount x u) /
        ∑ u' ∈ G.neighborFinset (cur x), w (prefixVisitCount x u'))
      else 0) u) =
      ∑ u ∈ G.neighborFinset (cur x),
        if u ∈ s then ENNReal.ofReal (w (prefixVisitCount x u) /
          ∑ u' ∈ G.neighborFinset (cur x), w (prefixVisitCount x u')) else 0 := by
    rw [tsum_eq_sum (s := G.neighborFinset (cur x))]
    · exact Finset.sum_congr rfl fun u hu ↦
        by by_cases hus : u ∈ s <;> simp [Set.indicator, hus, hu]
    · intro u hu; simp [Set.indicator, hu]
  rw [htsum]
  have hnonneg : ∀ u ∈ G.neighborFinset (cur x),
      0 ≤ (if u ∈ s then w (prefixVisitCount x u) else 0) /
        ∑ u' ∈ G.neighborFinset (cur x), w (prefixVisitCount x u') := by
    intro u _
    split_ifs
    · exact div_nonneg (hw _).le hZ.le
    · simp
  rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg hnonneg]
  exact Finset.sum_congr rfl fun u _ ↦ by by_cases hus : u ∈ s <;> simp [hus]

/-- One-step Markov kernel for the vertex-reinforced random walk on `G` at time `n`. -/
noncomputable def vrrwStepKernel [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableEq V]
    (hdeg : ∀ v, 0 < G.degree v) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (n : ℕ) :
    Kernel (Π _i : Finset.Iic n, V) V where
  toFun x := (vrrwTransitionPMF G hdeg w hw n x).toMeasure
  measurable' := measurable_vrrwTransitionPMF_toMeasure G hdeg w hw n

/-- Each one-step transition kernel `PaperLib.ProbabilityTheory.vrrwStepKernel` is a Markov
kernel. -/
instance instIsMarkovKernelVrrwStepKernel [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [MeasurableEq V] (hdeg : ∀ v, 0 < G.degree v) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (n : ℕ) :
    IsMarkovKernel (vrrwStepKernel G hdeg w hw n) :=
  ⟨fun x ↦ by
    change IsProbabilityMeasure (vrrwTransitionPMF G hdeg w hw n x).toMeasure; infer_instance⟩

/-- Singleton mass under `PaperLib.ProbabilityTheory.vrrwStepKernel`. -/
@[simp]
theorem vrrwStepKernel_apply_singleton [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [MeasurableEq V] (hdeg : ∀ v, 0 < G.degree v) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (n : ℕ) (x : Π _i : Finset.Iic n, V) (u : V)
    [Decidable (G.Adj (x ⟨n, Finset.mem_Iic.2 le_rfl⟩) u)] :
    vrrwStepKernel G hdeg w hw n x {u} =
      if G.Adj (x ⟨n, Finset.mem_Iic.2 le_rfl⟩) u
      then ENNReal.ofReal (w (prefixVisitCount x u) /
        ∑ u' ∈ G.neighborFinset (x ⟨n, Finset.mem_Iic.2 le_rfl⟩), w (prefixVisitCount x u'))
      else 0 := by
  change (vrrwTransitionPMF G hdeg w hw n x).toMeasure {u} = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton u), vrrwTransitionPMF_apply]

/-- Canonical Ionescu–Tulcea path measure on `ℕ → V` for the vertex-reinforced random walk on
`G` with reinforcement weights `w` started at `v₀ : V`. -/
noncomputable def vrrwPathMeasure [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableEq V]
    (hdeg : ∀ v, 0 < G.degree v) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (v₀ : V) :
    Measure (ℕ → V) :=
  Kernel.trajMeasure (Measure.dirac v₀) (vrrwStepKernel G hdeg w hw)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.vrrwPathMeasure`. -/
theorem vrrwPathMeasure_def [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableEq V]
    (hdeg : ∀ v, 0 < G.degree v) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (v₀ : V) :
    vrrwPathMeasure G hdeg w hw v₀ =
      Kernel.trajMeasure (Measure.dirac v₀) (vrrwStepKernel G hdeg w hw) := by rfl

/-- `PaperLib.ProbabilityTheory.vrrwPathMeasure` is a probability measure on `ℕ → V`. -/
instance instIsProbabilityMeasureVrrwPathMeasure [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [MeasurableEq V] (hdeg : ∀ v, 0 < G.degree v) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (v₀ : V) :
    IsProbabilityMeasure (vrrwPathMeasure G hdeg w hw v₀) := by
  rw [vrrwPathMeasure_def]; infer_instance

/-- Regular conditional probability distribution of the position at time `n + 1` given the
trajectory prefix up to time `n` under `PaperLib.ProbabilityTheory.vrrwPathMeasure`. -/
theorem condDistrib_vrrwPathMeasure [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [StandardBorelSpace V] [Nonempty V] (hdeg : ∀ v, 0 < G.degree v) (w : ℕ → ℝ)
    (hw : ∀ n, 0 < w n) (v₀ : V) (n : ℕ) :
    condDistrib (fun x : ℕ → V ↦ x (n + 1)) (Preorder.frestrictLe n)
        (vrrwPathMeasure G hdeg w hw v₀)
      =ᵐ[(vrrwPathMeasure G hdeg w hw v₀).map (Preorder.frestrictLe n)]
        vrrwStepKernel G hdeg w hw n :=
  Kernel.condDistrib_trajMeasure

end VRRWMeasure

/-! ### 3. Canonical Open Conjectures for Sublinear VRRW -/

section OpenConjectures

/-- Every vertex in `SimpleGraph.homogeneousTree b` (`2 ≤ b`) has positive degree. -/
theorem homogeneousTree_degree_pos {b : ℕ} (hb : 2 ≤ b)
    (v : SimpleGraph.SphericallySymmetricVertex (fun _ ↦ b)) :
    0 < (SimpleGraph.homogeneousTree b).degree v := by
  have hb_pos : 0 < b := by omega
  have hadj : (SimpleGraph.homogeneousTree b).Adj v (v.snoc 0 hb_pos) :=
    SimpleGraph.sphericallySymmetricTree_adj.mpr (Or.inl ⟨0, hb_pos, rfl⟩)
  rw [← SimpleGraph.mem_neighborFinset] at hadj
  rw [← (SimpleGraph.homogeneousTree b).card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v.snoc 0 hb_pos, hadj⟩

/-- Sublinear VRRW vertex weight `1 + β * (n : ℝ) ^ a` is strictly positive whenever `0 ≤ β`. -/
theorem sublinearVRRWWeight_pos {β : ℝ} (hβ : 0 ≤ β) (a : ℝ) (n : ℕ) :
    0 < 1 + β * (n : ℝ) ^ a :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hβ (Real.rpow_nonneg (Nat.cast_nonneg n) a))

/-- **Chen–Kozma Upper-Interval Recurrence Conjecture** (Chen & Kozma 2014): for the sublinear
vertex-reinforced random walk on the bi-infinite integer line `SimpleGraph.intLineGraph` with
reinforcement weight `n ↦ 1 + β * (n : ℝ) ^ a` (`1 / 2 ≤ a < 1`, `0 < β`), every integer site
is visited infinitely often almost surely. -/
@[expose] def ChenKozmaUpperIntervalConjecture (a β : ℝ) : Prop :=
  1 / 2 ≤ a → a < 1 → ∀ (hβ : 0 < β),
    ∀ᵐ x ∂vrrwPathMeasure SimpleGraph.intLineGraph
      (fun v ↦ SimpleGraph.degree_intLineGraph v ▸ Nat.zero_lt_two)
      (fun n : ℕ ↦ 1 + β * (n : ℝ) ^ a) (fun n ↦ sublinearVRRWWeight_pos hβ.le a n) (0 : ℤ),
      ∀ v : ℤ, ∃ᶠ t in Filter.atTop, x t = v

/-- Definitional expansion of `PaperLib.ProbabilityTheory.ChenKozmaUpperIntervalConjecture`. -/
lemma chenKozmaUpperIntervalConjecture_def (a β : ℝ) :
    ChenKozmaUpperIntervalConjecture a β =
      (1 / 2 ≤ a → a < 1 → ∀ (hβ : 0 < β),
        ∀ᵐ x ∂vrrwPathMeasure SimpleGraph.intLineGraph
          (fun v ↦ SimpleGraph.degree_intLineGraph v ▸ Nat.zero_lt_two)
          (fun n : ℕ ↦ 1 + β * (n : ℝ) ^ a)
          (fun n ↦ sublinearVRRWWeight_pos hβ.le a n) (0 : ℤ),
          ∀ v : ℤ, ∃ᶠ t in Filter.atTop, x t = v) := rfl

/-- Logical characterization of `PaperLib.ProbabilityTheory.ChenKozmaUpperIntervalConjecture`. -/
@[grind =]
theorem chenKozmaUpperIntervalConjecture_iff (a β : ℝ) :
    ChenKozmaUpperIntervalConjecture a β ↔
      (1 / 2 ≤ a → a < 1 → ∀ (hβ : 0 < β),
        ∀ᵐ x ∂vrrwPathMeasure SimpleGraph.intLineGraph
          (fun v ↦ SimpleGraph.degree_intLineGraph v ▸ Nat.zero_lt_two)
          (fun n : ℕ ↦ 1 + β * (n : ℝ) ^ a)
          (fun n ↦ sublinearVRRWWeight_pos hβ.le a n) (0 : ℤ),
          ∀ v : ℤ, ∃ᶠ t in Filter.atTop, x t = v) := Iff.rfl

/-- **Homogeneous Tree VRRW Condensation Threshold Conjecture** (Koo & Ju 2026): for the
sublinear vertex-reinforced random walk on `SimpleGraph.homogeneousTree b` (`2 ≤ b`, `0 < a < 1`)
with reinforcement weight `n ↦ 1 + β * (n : ℝ) ^ a`, there exists a finite sharp threshold
`βc > 0` such that for `0 ≤ β < βc` the condensate fraction `walkCondensateFraction x t`
converges to `0` almost surely, whereas for `βc < β` the path measure assigns strictly positive
probability to `0 < Filter.liminf (fun t ↦ walkCondensateFraction x t) Filter.atTop`. -/
@[expose] def TreeVRRWCondensationConjecture (b : ℕ) (a : ℝ) : Prop :=
  ∀ (hb : 2 ≤ b), 0 < a → a < 1 →
    ∃ βc : ℝ, ∃ (hβc₀ : 0 < βc),
      (∀ β : ℝ, ∀ (hβ : 0 ≤ β), β < βc →
        ∀ᵐ x ∂vrrwPathMeasure (SimpleGraph.homogeneousTree b) (homogeneousTree_degree_pos hb)
          (fun n : ℕ ↦ 1 + β * (n : ℝ) ^ a) (fun n ↦ sublinearVRRWWeight_pos hβ a n)
          (SimpleGraph.SphericallySymmetricVertex.root _),
          Filter.Tendsto (fun t ↦ walkCondensateFraction x t) Filter.atTop (nhds 0)) ∧
      (∀ β : ℝ, ∀ (hβc : βc < β),
        0 < vrrwPathMeasure (SimpleGraph.homogeneousTree b) (homogeneousTree_degree_pos hb)
          (fun n : ℕ ↦ 1 + β * (n : ℝ) ^ a)
          (fun n ↦ sublinearVRRWWeight_pos (hβc₀.trans hβc).le a n)
          (SimpleGraph.SphericallySymmetricVertex.root _)
          {x | 0 < Filter.liminf (fun t ↦ walkCondensateFraction x t) Filter.atTop})

/-- Definitional expansion of `PaperLib.ProbabilityTheory.TreeVRRWCondensationConjecture`. -/
lemma treeVRRWCondensationConjecture_def (b : ℕ) (a : ℝ) :
    TreeVRRWCondensationConjecture b a =
      (∀ (hb : 2 ≤ b), 0 < a → a < 1 →
        ∃ βc : ℝ, ∃ (hβc₀ : 0 < βc),
          (∀ β : ℝ, ∀ (hβ : 0 ≤ β), β < βc →
            ∀ᵐ x ∂vrrwPathMeasure (SimpleGraph.homogeneousTree b) (homogeneousTree_degree_pos hb)
              (fun n : ℕ ↦ 1 + β * (n : ℝ) ^ a) (fun n ↦ sublinearVRRWWeight_pos hβ a n)
              (SimpleGraph.SphericallySymmetricVertex.root _),
              Filter.Tendsto (fun t ↦ walkCondensateFraction x t) Filter.atTop (nhds 0)) ∧
          (∀ β : ℝ, ∀ (hβc : βc < β),
            0 < vrrwPathMeasure (SimpleGraph.homogeneousTree b) (homogeneousTree_degree_pos hb)
              (fun n : ℕ ↦ 1 + β * (n : ℝ) ^ a)
              (fun n ↦ sublinearVRRWWeight_pos (hβc₀.trans hβc).le a n)
              (SimpleGraph.SphericallySymmetricVertex.root _)
              {x | 0 < Filter.liminf (fun t ↦ walkCondensateFraction x t) Filter.atTop})) := rfl

/-- Logical characterization of `PaperLib.ProbabilityTheory.TreeVRRWCondensationConjecture`. -/
@[grind =]
theorem treeVRRWCondensationConjecture_iff (b : ℕ) (a : ℝ) :
    TreeVRRWCondensationConjecture b a ↔
      (∀ (hb : 2 ≤ b), 0 < a → a < 1 →
        ∃ βc : ℝ, ∃ (hβc₀ : 0 < βc),
          (∀ β : ℝ, ∀ (hβ : 0 ≤ β), β < βc →
            ∀ᵐ x ∂vrrwPathMeasure (SimpleGraph.homogeneousTree b) (homogeneousTree_degree_pos hb)
              (fun n : ℕ ↦ 1 + β * (n : ℝ) ^ a) (fun n ↦ sublinearVRRWWeight_pos hβ a n)
              (SimpleGraph.SphericallySymmetricVertex.root _),
              Filter.Tendsto (fun t ↦ walkCondensateFraction x t) Filter.atTop (nhds 0)) ∧
          (∀ β : ℝ, ∀ (hβc : βc < β),
            0 < vrrwPathMeasure (SimpleGraph.homogeneousTree b) (homogeneousTree_degree_pos hb)
              (fun n : ℕ ↦ 1 + β * (n : ℝ) ^ a)
              (fun n ↦ sublinearVRRWWeight_pos (hβc₀.trans hβc).le a n)
              (SimpleGraph.SphericallySymmetricVertex.root _)
              {x | 0 < Filter.liminf (fun t ↦ walkCondensateFraction x t) Filter.atTop})) :=
  Iff.rfl

/-- **Homogeneous Tree VRRW Unbounded-Range Conjecture** (Koo & Ju 2026): for all parameters
`2 ≤ b`, `0 < a < 1`, and `0 ≤ β`, the visited range `walkRange x t` of the sublinear
vertex-reinforced random walk on `SimpleGraph.homogeneousTree b` diverges to `∞` almost surely
even in the condensed regime. -/
@[expose] def TreeVRRWUnboundedRangeConjecture (b : ℕ) (a β : ℝ) : Prop :=
  ∀ (hb : 2 ≤ b), 0 < a → a < 1 → ∀ (hβ : 0 ≤ β),
    ∀ᵐ x ∂vrrwPathMeasure (SimpleGraph.homogeneousTree b) (homogeneousTree_degree_pos hb)
      (fun n : ℕ ↦ 1 + β * (n : ℝ) ^ a) (fun n ↦ sublinearVRRWWeight_pos hβ a n)
      (SimpleGraph.SphericallySymmetricVertex.root _),
      Filter.Tendsto (fun t ↦ walkRange x t) Filter.atTop Filter.atTop

/-- Definitional expansion of `PaperLib.ProbabilityTheory.TreeVRRWUnboundedRangeConjecture`. -/
lemma treeVRRWUnboundedRangeConjecture_def (b : ℕ) (a β : ℝ) :
    TreeVRRWUnboundedRangeConjecture b a β =
      (∀ (hb : 2 ≤ b), 0 < a → a < 1 → ∀ (hβ : 0 ≤ β),
        ∀ᵐ x ∂vrrwPathMeasure (SimpleGraph.homogeneousTree b) (homogeneousTree_degree_pos hb)
          (fun n : ℕ ↦ 1 + β * (n : ℝ) ^ a) (fun n ↦ sublinearVRRWWeight_pos hβ a n)
          (SimpleGraph.SphericallySymmetricVertex.root _),
          Filter.Tendsto (fun t ↦ walkRange x t) Filter.atTop Filter.atTop) := rfl

/-- Logical characterization of `PaperLib.ProbabilityTheory.TreeVRRWUnboundedRangeConjecture`. -/
@[grind =]
theorem treeVRRWUnboundedRangeConjecture_iff (b : ℕ) (a β : ℝ) :
    TreeVRRWUnboundedRangeConjecture b a β ↔
      (∀ (hb : 2 ≤ b), 0 < a → a < 1 → ∀ (hβ : 0 ≤ β),
        ∀ᵐ x ∂vrrwPathMeasure (SimpleGraph.homogeneousTree b) (homogeneousTree_degree_pos hb)
          (fun n : ℕ ↦ 1 + β * (n : ℝ) ^ a) (fun n ↦ sublinearVRRWWeight_pos hβ a n)
          (SimpleGraph.SphericallySymmetricVertex.root _),
          Filter.Tendsto (fun t ↦ walkRange x t) Filter.atTop Filter.atTop) := Iff.rfl

end OpenConjectures

/-! ### 4. Concrete Binary-Tree Witness and Conditional Corollaries -/

section WitnessesAndCorollaries

/-- Concrete nearest-neighbor trajectory on the binary tree `SimpleGraph.homogeneousTree 2`
visiting `root → child 0 → root → child 1` and then alternating between `root` and `child 1`. -/
def binaryTreeWitnessPath :
    ℕ → SimpleGraph.SphericallySymmetricVertex (fun _ ↦ 2)
  | 0 => SimpleGraph.SphericallySymmetricVertex.root (fun _ ↦ 2)
  | 1 => (SimpleGraph.SphericallySymmetricVertex.root (fun _ ↦ 2)).snoc 0 (by decide)
  | 2 => SimpleGraph.SphericallySymmetricVertex.root (fun _ ↦ 2)
  | t + 3 =>
    if t % 2 = 0
    then (SimpleGraph.SphericallySymmetricVertex.root (fun _ ↦ 2)).snoc 1 (by decide)
    else SimpleGraph.SphericallySymmetricVertex.root (fun _ ↦ 2)

/-- Every step of `PaperLib.ProbabilityTheory.binaryTreeWitnessPath` is an edge of
`SimpleGraph.homogeneousTree 2`. -/
theorem isWalk_binaryTreeWitnessPath (t : ℕ) :
    (SimpleGraph.homogeneousTree 2).Adj
      (binaryTreeWitnessPath t) (binaryTreeWitnessPath (t + 1)) := by
  rcases t with _ | _ | _ | t
  · exact SimpleGraph.sphericallySymmetricTree_adj.mpr (Or.inl ⟨0, by decide, rfl⟩)
  · exact SimpleGraph.sphericallySymmetricTree_adj.mpr (Or.inr ⟨0, by decide, rfl⟩)
  · exact SimpleGraph.sphericallySymmetricTree_adj.mpr (Or.inl ⟨1, by decide, rfl⟩)
  · dsimp only [binaryTreeWitnessPath]
    have hmod : (t + 1) % 2 = 1 - t % 2 := by omega
    rw [hmod]
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · simp only [ht, ↓reduceIte, Nat.sub_zero, one_ne_zero]
      exact SimpleGraph.sphericallySymmetricTree_adj.mpr (Or.inr ⟨1, by decide, rfl⟩)
    · simp only [ht, one_ne_zero, ↓reduceIte, Nat.sub_self]
      exact SimpleGraph.sphericallySymmetricTree_adj.mpr (Or.inl ⟨1, by decide, rfl⟩)

/-- Concrete binary-tree witness at `t = 3`: `binaryTreeWitnessPath` visits `3` distinct vertices
with maximum visit count `2` at the root, condensate fraction `2 / 3`, and satisfies
`1 < (walkRange binaryTreeWitnessPath 3 : ℝ) * walkCondensateFraction binaryTreeWitnessPath 3`. -/
theorem binaryTreeWitnessPath_condensate_bound :
    walkRange binaryTreeWitnessPath 3 = 3 ∧
      walkMaxVisitCount binaryTreeWitnessPath 3 = 2 ∧
      walkCondensateFraction binaryTreeWitnessPath 3 = 2 / 3 ∧
      1 < (walkRange binaryTreeWitnessPath 3 : ℝ) *
        walkCondensateFraction binaryTreeWitnessPath 3 := by
  let o := SimpleGraph.SphericallySymmetricVertex.root (fun _ ↦ 2)
  let c₀ := o.snoc 0 (by decide)
  let c₁ := o.snoc 1 (by decide)
  have hne_snoc : ∀ (k : ℕ) (hk : k < 2), o.snoc k hk ≠ o := fun k hk h ↦ by
    have hlen := congrArg (fun x ↦ x.1.length) h; simp [o] at hlen
  have hsnoc_ne : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ < 2) (hk₂ : k₂ < 2), k₁ ≠ k₂ →
      o.snoc k₁ hk₁ ≠ o.snoc k₂ hk₂ := fun hk₁ hk₂ hne h ↦ by
    have hval := congrArg Subtype.val h
    simp only [SimpleGraph.SphericallySymmetricVertex.snoc_val, List.append_cancel_left_eq,
      List.cons.injEq, and_true] at hval
    exact hne hval
  have hoc₀ : o ≠ c₀ := (hne_snoc 0 (by decide)).symm
  have hoc₁ : o ≠ c₁ := (hne_snoc 1 (by decide)).symm
  have hc₀₁ : c₀ ≠ c₁ := hsnoc_ne (by decide) (by decide) (by decide)
  have hIic : Finset.Iic 3 = {0, 1, 2, 3} := by decide
  have hvis : walkVisitedFinset binaryTreeWitnessPath 3 = {o, c₀, c₁} := by
    rw [walkVisitedFinset_def, hIic]; ext u
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [binaryTreeWitnessPath, o, c₀, c₁]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨3, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
  have hrange : walkRange binaryTreeWitnessPath 3 = 3 := by
    rw [walkRange_def, hvis, Finset.card_insert_of_notMem (by simp [hoc₀, hoc₁]),
      Finset.card_pair hc₀₁]
  have hco : walkVisitCount binaryTreeWitnessPath 3 o = 2 := by
    rw [walkVisitCount_def, hIic, show
      #{i ∈ ({0, 1, 2, 3} : Finset ℕ) | binaryTreeWitnessPath i = o} = ({0, 2} : Finset ℕ).card
      from congrArg Finset.card (by
        ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        rcases i with _ | _ | _ | _ | i <;> simp [binaryTreeWitnessPath, o, hne_snoc]),
      Finset.card_pair (by decide)]
  have hcc₀ : walkVisitCount binaryTreeWitnessPath 3 c₀ = 1 := by
    rw [walkVisitCount_def, hIic, show
      #{i ∈ ({0, 1, 2, 3} : Finset ℕ) | binaryTreeWitnessPath i = c₀} = ({1} : Finset ℕ).card
      from congrArg Finset.card (by
        ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        rcases i with _ | _ | _ | _ | i <;>
          simp [binaryTreeWitnessPath, o, c₀, (hne_snoc _ _).symm, hsnoc_ne]),
      Finset.card_singleton]
  have hcc₁ : walkVisitCount binaryTreeWitnessPath 3 c₁ = 1 := by
    rw [walkVisitCount_def, hIic, show
      #{i ∈ ({0, 1, 2, 3} : Finset ℕ) | binaryTreeWitnessPath i = c₁} = ({3} : Finset ℕ).card
      from congrArg Finset.card (by
        ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        rcases i with _ | _ | _ | _ | i <;>
          simp [binaryTreeWitnessPath, o, c₁, (hne_snoc _ _).symm, hsnoc_ne]),
      Finset.card_singleton]
  have hmax : walkMaxVisitCount binaryTreeWitnessPath 3 = 2 := by
    rw [walkMaxVisitCount_def, hvis]
    simp only [Finset.sup_insert, Finset.sup_singleton, hco, hcc₀, hcc₁]; decide
  have hfrac : walkCondensateFraction binaryTreeWitnessPath 3 = 2 / 3 := by
    rw [walkCondensateFraction_def, hmax]; norm_num
  exact ⟨hrange, hmax, hfrac, one_lt_walkRange_mul_walkCondensateFraction _ (by decide)⟩

/-- Sharpness witness at `t = 0`: `walkCondensateFraction binaryTreeWitnessPath 0 = 0`, showing
that `1 ≤ t` is necessary in `one_lt_walkRange_mul_walkCondensateFraction`. -/
theorem binaryTreeWitnessPath_zero_condensate :
    walkCondensateFraction binaryTreeWitnessPath 0 = 0 ∧
      (walkRange binaryTreeWitnessPath 0 : ℝ) *
        walkCondensateFraction binaryTreeWitnessPath 0 < 1 := by
  have h0 : walkCondensateFraction binaryTreeWitnessPath 0 = 0 := by
    rw [walkCondensateFraction_def, Nat.cast_zero, div_zero]
  exact ⟨h0, by rw [h0, mul_zero]; exact zero_lt_one⟩

/-- Conditional reciprocal-range corollary: if
`PaperLib.ProbabilityTheory.TreeVRRWUnboundedRangeConjecture` holds at `(b, a, β)` (`2 ≤ b`,
`0 < a < 1`, `0 ≤ β`), then `(walkRange x t : ℝ)⁻¹ → 0` as `t → ∞` almost surely under
`PaperLib.ProbabilityTheory.vrrwPathMeasure`. -/
theorem TreeVRRWUnboundedRangeConjecture.ae_tendsto_inv_walkRange_zero
    {b : ℕ} {a β : ℝ} (hb : 2 ≤ b) (ha₀ : 0 < a) (ha₁ : a < 1) (hβ : 0 ≤ β)
    (hconj : TreeVRRWUnboundedRangeConjecture b a β) :
    ∀ᵐ x ∂vrrwPathMeasure (SimpleGraph.homogeneousTree b) (homogeneousTree_degree_pos hb)
      (fun n : ℕ ↦ 1 + β * (n : ℝ) ^ a) (fun n ↦ sublinearVRRWWeight_pos hβ a n)
      (SimpleGraph.SphericallySymmetricVertex.root _),
      Filter.Tendsto (fun t ↦ (walkRange x t : ℝ)⁻¹) Filter.atTop (nhds 0) := by
  have hae := (treeVRRWUnboundedRangeConjecture_iff b a β).mp hconj hb ha₀ ha₁ hβ
  filter_upwards [hae] with x hx
  exact Filter.Tendsto.inv_tendsto_atTop (tendsto_natCast_atTop_atTop.comp hx)

/-- Conditional subcritical range divergence: if
`PaperLib.ProbabilityTheory.TreeVRRWCondensationConjecture` holds at `(b, a)` (`2 ≤ b`,
`0 < a < 1`), then for every subcritical reinforcement parameter `0 ≤ β < βc`, the reciprocal
visited range `(walkRange x t : ℝ)⁻¹` converges to `0` almost surely. -/
theorem TreeVRRWCondensationConjecture.exists_crit_ae_tendsto_inv_walkRange_zero
    {b : ℕ} {a : ℝ} (hb : 2 ≤ b) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hconj : TreeVRRWCondensationConjecture b a) :
    ∃ βc : ℝ, ∃ (_ : 0 < βc), ∀ β : ℝ, ∀ (hβ₀ : 0 ≤ β), β < βc →
      ∀ᵐ x ∂vrrwPathMeasure (SimpleGraph.homogeneousTree b) (homogeneousTree_degree_pos hb)
        (fun n : ℕ ↦ 1 + β * (n : ℝ) ^ a) (fun n ↦ sublinearVRRWWeight_pos hβ₀ a n)
        (SimpleGraph.SphericallySymmetricVertex.root _),
        Filter.Tendsto (fun t ↦ (walkRange x t : ℝ)⁻¹) Filter.atTop (nhds 0) := by
  obtain ⟨βc, hβc_pos, hsub, _⟩ := (treeVRRWCondensationConjecture_iff b a).mp hconj hb ha₀ ha₁
  refine ⟨βc, hβc_pos, fun β hβ₀ hβc ↦ ?_⟩
  filter_upwards [hsub β hβ₀ hβc] with x hx
  exact tendsto_inv_walkRange_zero_of_tendsto_condensateFraction hx

end WitnessesAndCorollaries

end PaperLib.ProbabilityTheory
