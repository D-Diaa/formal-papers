module

public import PaperLib.Optimization.Combinatorial.CorrelationClustering.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases

/-!
# Cluster LP Rounding Algorithms for Correlation Clustering

Foundational definitions, expected-cost formulas, unconditional $2$-approximation guarantee, and
sharpness witnesses for Cluster-Based Rounding, Pivot-Based Rounding, and Hybrid Cluster LP
Rounding on finite simple graphs. All results are proved under standard Lean axioms.

## Main declarations

- `bernoulliWeight`, `sum_powerset_bernoulliWeight`, `sum_powerset_filter_mem_bernoulliWeight`:
  finite product Bernoulli distribution over subsets of a finite ground set.
- `clusterRoundingSepProb`, `clusterRoundingJoinProb`, `clusterRoundingExpectedCost`,
  `clusterRoundingExpectedCost_le_two_mul_lpCost`: pairwise separation and joining probabilities,
  expected cost, and the unconditional $2$-approximation bound for Cluster-Based Rounding.
- `pivotLowPosNeigh`, `pivotMidPosNeigh`, `pivotHighPosNeigh`, `pivotIndSet`, `pivotIndProb`,
  `pivotStepCluster`, `pivotStepExpect`, `pivotRoundingExpectedCost`: single-step neighborhood
  partition, correlated-and-independent sampling step, and recursive expected cost for Pivot-Based
  Rounding.
- `clusterLPRoundingRatio`, `clusterLPRoundingMixProb`, `hybridRoundingExpectedCost`: hybrid
  mixing parameters and expected cost combining Cluster-Based and Pivot-Based Rounding.
- `exists_fractional_hybridRounding_ratio_fin3`, `not_hybridRounding_ratio_without_feasible`:
  fractional positive witness on a $3$-vertex graph and negative sharpness counterexample showing
  Cluster LP feasibility cannot be dropped.
-/

public section

namespace PaperLib.Optimization.CorrelationClustering

open Finset SimpleGraph

/-! ### Finite product Bernoulli weights -/

section BernoulliWeights

variable {V : Type*} [DecidableEq V]

/-- Product Bernoulli weight $\prod_{v \in A} q(v) \prod_{v \in T \setminus A} (1 - q(v))$ of
sampling subset $A \subseteq T$ under independent inclusion probabilities $q$. -/
@[expose] noncomputable def bernoulliWeight (q : V → ℝ) (T A : Finset V) : ℝ :=
  (∏ v ∈ A, q v) * (∏ v ∈ T \ A, (1 - q v))

lemma bernoulliWeight_def (q : V → ℝ) (T A : Finset V) :
    bernoulliWeight q T A = (∏ v ∈ A, q v) * (∏ v ∈ T \ A, (1 - q v)) := rfl

@[simp]
lemma bernoulliWeight_empty (q : V → ℝ) : bernoulliWeight q ∅ ∅ = 1 := by
  simp [bernoulliWeight_def]

lemma bernoulliWeight_nonneg {q : V → ℝ} {T A : Finset V}
    (hq : ∀ v ∈ T, q v ∈ Set.Icc (0 : ℝ) 1) (hAT : A ⊆ T) : 0 ≤ bernoulliWeight q T A :=
  mul_nonneg (prod_nonneg fun v hv ↦ (hq v (hAT hv)).1)
    (prod_nonneg fun v hv ↦ sub_nonneg.mpr (hq v (sdiff_subset hv)).2)

lemma bernoulliWeight_eq_zero_of_mem_of_eq_zero {q : V → ℝ} {T A : Finset V} {v : V}
    (hv : v ∈ A) (hq : q v = 0) : bernoulliWeight q T A = 0 := by
  rw [bernoulliWeight_def, prod_eq_zero hv hq, zero_mul]

lemma bernoulliWeight_eq_zero_of_notMem_of_eq_one {q : V → ℝ} {T A : Finset V} {v : V}
    (hvT : v ∈ T) (hvA : v ∉ A) (hq : q v = 1) : bernoulliWeight q T A = 0 := by
  rw [bernoulliWeight_def, prod_eq_zero (mem_sdiff.mpr ⟨hvT, hvA⟩) (by rw [hq, sub_self]),
    mul_zero]

private lemma bernoulliWeight_insert_notMem (q : V → ℝ) {s A : Finset V} {a : V}
    (ha : a ∉ s) (hAs : A ⊆ s) :
    bernoulliWeight q (insert a s) A = (1 - q a) * bernoulliWeight q s A := by
  have hsdiff : insert a s \ A = insert a (s \ A) := by
    ext x; simp only [mem_sdiff, mem_insert]; constructor
    · rintro ⟨rfl | h, hxA⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨h, hxA⟩]
    · rintro (rfl | ⟨h, hxA⟩) <;>
        [exact ⟨Or.inl rfl, fun hA ↦ ha (hAs hA)⟩; exact ⟨Or.inr h, hxA⟩]
  rw [bernoulliWeight_def, bernoulliWeight_def, hsdiff, prod_insert (fun h ↦ ha (sdiff_subset h))]
  ring

private lemma bernoulliWeight_insert_mem (q : V → ℝ) {s A : Finset V} {a : V}
    (ha : a ∉ s) (hAs : A ⊆ s) :
    bernoulliWeight q (insert a s) (insert a A) = q a * bernoulliWeight q s A := by
  have hsdiff : insert a s \ insert a A = s \ A := by
    ext x; simp only [mem_sdiff, mem_insert, not_or]
    exact ⟨fun ⟨hx, hxa, hxA⟩ ↦ ⟨hx.resolve_left hxa, hxA⟩,
      fun ⟨hxs, hxA⟩ ↦ ⟨Or.inr hxs, fun h ↦ ha (h ▸ hxs), hxA⟩⟩
  rw [bernoulliWeight_def, bernoulliWeight_def, prod_insert (fun h ↦ ha (hAs h)), hsdiff]; ring

private lemma injOn_insert_powerset {s : Finset V} {a : V} (ha : a ∉ s) :
    Set.InjOn (insert a) (s.powerset : Set (Finset V)) := fun B hB C hC heq ↦ by
  simpa [erase_insert (fun h ↦ ha (mem_powerset.mp hB h)),
    erase_insert (fun h ↦ ha (mem_powerset.mp hC h))] using
    congrArg (fun X : Finset V ↦ X.erase a) heq

/-- Total mass of the finite product Bernoulli distribution over `T.powerset` equals `1`. -/
theorem sum_powerset_bernoulliWeight (q : V → ℝ) (T : Finset V) :
    ∑ A ∈ T.powerset, bernoulliWeight q T A = 1 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) :=
      disjoint_left.mpr fun A hAs hAim ↦ by
        rcases mem_image.mp hAim with ⟨B, _, rfl⟩
        exact ha (mem_powerset.mp hAs (mem_insert_self a B))
    rw [powerset_insert, sum_union hdisj, sum_image (injOn_insert_powerset ha),
      sum_congr rfl (fun A hA ↦ bernoulliWeight_insert_notMem q ha (mem_powerset.mp hA)),
      sum_congr rfl (fun A hA ↦ bernoulliWeight_insert_mem q ha (mem_powerset.mp hA)),
      ← mul_sum, ← mul_sum, ih]; ring

/-- Marginal probability that $w \in T$ lies in a subset drawn from `bernoulliWeight q T` is
$q(w)$. -/
theorem sum_powerset_filter_mem_bernoulliWeight (q : V → ℝ) {T : Finset V} {w : V}
    (hw : w ∈ T) : ∑ A ∈ T.powerset.filter (w ∈ ·), bernoulliWeight q T A = q w := by
  set s := T.erase w
  have hws : w ∉ s := notMem_erase w T
  have hT : insert w s = T := insert_erase hw
  have hfilt : T.powerset.filter (w ∈ ·) = s.powerset.image (insert w) := by
    ext A; simp only [mem_filter, mem_powerset, mem_image]
    refine ⟨fun ⟨hAT, hwA⟩ ↦ ⟨A.erase w, fun x hx ↦
      mem_erase.mpr ⟨(mem_erase.mp hx).1, hAT (erase_subset w A hx)⟩, insert_erase hwA⟩, ?_⟩
    rintro ⟨B, hBs, rfl⟩; exact ⟨hT ▸ insert_subset_insert w hBs, mem_insert_self w B⟩
  rw [hfilt, sum_image (injOn_insert_powerset hws), ← hT,
    sum_congr rfl (fun A hA ↦ bernoulliWeight_insert_mem q hws (mem_powerset.mp hA)),
    ← mul_sum, sum_powerset_bernoulliWeight, mul_one]

/-- Joint marginal probability that distinct $v, w \in T$ both lie in a subset drawn from
`bernoulliWeight q T` is $q(v) q(w)$. -/
theorem sum_powerset_filter_mem_and_mem_bernoulliWeight (q : V → ℝ) {T : Finset V} {v w : V}
    (hv : v ∈ T) (hw : w ∈ T) (hvw : v ≠ w) :
    ∑ A ∈ T.powerset.filter (fun A ↦ v ∈ A ∧ w ∈ A), bernoulliWeight q T A = q v * q w := by
  set s := T.erase v
  have hvs : v ∉ s := notMem_erase v T
  have hT : insert v s = T := insert_erase hv
  have hws : w ∈ s := mem_erase.mpr ⟨hvw.symm, hw⟩
  have hfilt : T.powerset.filter (fun A ↦ v ∈ A ∧ w ∈ A) =
      (s.powerset.filter (w ∈ ·)).image (insert v) := by
    ext A; simp only [mem_filter, mem_powerset, mem_image]
    refine ⟨fun ⟨hAT, hvA, hwA⟩ ↦ ⟨A.erase v, ⟨fun x hx ↦
      mem_erase.mpr ⟨(mem_erase.mp hx).1, hAT (erase_subset v A hx)⟩,
      mem_erase.mpr ⟨hvw.symm, hwA⟩⟩, insert_erase hvA⟩, ?_⟩
    rintro ⟨B, ⟨hBs, hwB⟩, rfl⟩
    exact ⟨hT ▸ insert_subset_insert v hBs, mem_insert_self v B, mem_insert_of_mem hwB⟩
  rw [hfilt, sum_image (fun B hB C hC ↦
    injOn_insert_powerset hvs (mem_coe.mpr (mem_filter.mp (mem_coe.mp hB)).1)
      (mem_coe.mpr (mem_filter.mp (mem_coe.mp hC)).1)), ← hT,
    sum_congr rfl (fun A hA ↦
      bernoulliWeight_insert_mem q hvs (mem_powerset.mp (mem_filter.mp hA).1)),
    ← mul_sum, sum_powerset_filter_mem_bernoulliWeight q hws]

end BernoulliWeights

/-! ### Cluster-based rounding probabilities, expected cost, and 2-approximation -/

section ClusterBasedRounding

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pairwise separation probability $\frac{2 x_{uv}}{1 + x_{uv}}$ of Cluster-Based Rounding. -/
@[expose] noncomputable def clusterRoundingSepProb (z : Finset V → ℝ) (u v : V) : ℝ :=
  2 * lpSep z u v / (1 + lpSep z u v)

/-- Pairwise joining probability $\frac{1 - x_{uv}}{1 + x_{uv}}$ of Cluster-Based Rounding. -/
@[expose] noncomputable def clusterRoundingJoinProb (z : Finset V → ℝ) (u v : V) : ℝ :=
  (1 - lpSep z u v) / (1 + lpSep z u v)

lemma clusterRoundingSepProb_def (z : Finset V → ℝ) (u v : V) :
    clusterRoundingSepProb z u v = 2 * lpSep z u v / (1 + lpSep z u v) := rfl

lemma clusterRoundingJoinProb_def (z : Finset V → ℝ) (u v : V) :
    clusterRoundingJoinProb z u v = (1 - lpSep z u v) / (1 + lpSep z u v) := rfl

lemma clusterRoundingSepProb_add_joinProb {z : Finset V → ℝ} (hz : IsClusterLPFeasible z)
    (u v : V) : clusterRoundingSepProb z u v + clusterRoundingJoinProb z u v = 1 := by
  have hpos : (0 : ℝ) < 1 + lpSep z u v := by linarith [(lpSep_mem_Icc hz u v).1]
  rw [clusterRoundingSepProb_def, clusterRoundingJoinProb_def, ← add_div]
  field_simp [hpos.ne']; ring

/-- Upper bound on the pairwise separation probability:
$\frac{2 x_{uv}}{1 + x_{uv}} \le 2 x_{uv}$. -/
theorem clusterRoundingSepProb_le_two_mul {z : Finset V → ℝ} (hz : IsClusterLPFeasible z)
    (u v : V) : clusterRoundingSepProb z u v ≤ 2 * lpSep z u v := by
  rw [clusterRoundingSepProb_def]
  have hx := (lpSep_mem_Icc hz u v).1
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + lpSep z u v)]; nlinarith

/-- Upper bound on the pairwise joining probability:
$\frac{1 - x_{uv}}{1 + x_{uv}} \le 1 - x_{uv}$. -/
theorem clusterRoundingJoinProb_le_one_sub {z : Finset V → ℝ} (hz : IsClusterLPFeasible z)
    (u v : V) : clusterRoundingJoinProb z u v ≤ 1 - lpSep z u v := by
  rw [clusterRoundingJoinProb_def]
  have hx := lpSep_mem_Icc hz u v
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + lpSep z u v)]; nlinarith

/-- Expected correlation clustering cost of Cluster-Based Rounding on $(G, z)$. -/
@[expose] noncomputable def clusterRoundingExpectedCost (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : Finset V → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (∑ u : V, ∑ v ∈ G.neighborFinset u, clusterRoundingSepProb z u v +
      ∑ u : V, ∑ v ∈ Gᶜ.neighborFinset u, clusterRoundingJoinProb z u v)

lemma clusterRoundingExpectedCost_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : Finset V → ℝ) :
    clusterRoundingExpectedCost G z =
      (1 / 2 : ℝ) *
        (∑ u : V, ∑ v ∈ G.neighborFinset u, clusterRoundingSepProb z u v +
          ∑ u : V, ∑ v ∈ Gᶜ.neighborFinset u, clusterRoundingJoinProb z u v) := rfl

/-- Unconditional $2$-approximation guarantee of Cluster-Based Rounding: for any feasible Cluster
LP solution $z$, `clusterRoundingExpectedCost G z ≤ 2 * lpCost G z`. -/
theorem clusterRoundingExpectedCost_le_two_mul_lpCost (G : SimpleGraph V) [DecidableRel G.Adj]
    {z : Finset V → ℝ} (hz : IsClusterLPFeasible z) :
    clusterRoundingExpectedCost G z ≤ 2 * lpCost G z := by
  rw [← lpObj_lpSep_eq_lpCost G hz, clusterRoundingExpectedCost_def, lpObj_def]
  have hpos : (∑ u : V, ∑ v ∈ G.neighborFinset u, clusterRoundingSepProb z u v) ≤
      2 * ∑ u : V, ∑ v ∈ G.neighborFinset u, lpSep z u v := by
    rw [mul_sum]; refine sum_le_sum fun u _ ↦ ?_
    rw [mul_sum]; exact sum_le_sum fun v _ ↦ clusterRoundingSepProb_le_two_mul hz u v
  have hneg : (∑ u : V, ∑ v ∈ Gᶜ.neighborFinset u, clusterRoundingJoinProb z u v) ≤
      ∑ u : V, ∑ v ∈ Gᶜ.neighborFinset u, (1 - lpSep z u v) :=
    sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ clusterRoundingJoinProb_le_one_sub hz u v
  have hneg_nn : 0 ≤ ∑ u : V, ∑ v ∈ Gᶜ.neighborFinset u, (1 - lpSep z u v) :=
    sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ sub_nonneg.mpr (lpSep_mem_Icc hz u v).2
  linarith

end ClusterBasedRounding

/-! ### Pivot-based rounding neighborhood partition and recursive expected cost -/

section PivotBasedRounding

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Low-distance positive neighbors $\{v \in U \cap N(u) \mid x_{uv} \le 0.40\}$. -/
@[expose] noncomputable def pivotLowPosNeigh (z : Finset V → ℝ) (U : Finset V) (u : V) :
    Finset V := by
  classical exact (U ∩ G.neighborFinset u).filter (fun v ↦ lpSep z u v ≤ 2 / 5)

/-- Mid-range positive neighbors $\{v \in U \cap N(u) \mid 0.40 < x_{uv} \le 0.57\}$. -/
@[expose] noncomputable def pivotMidPosNeigh (z : Finset V → ℝ) (U : Finset V) (u : V) :
    Finset V := by
  classical
  exact (U ∩ G.neighborFinset u).filter fun v ↦ 2 / 5 < lpSep z u v ∧ lpSep z u v ≤ 57 / 100

/-- High-distance positive neighbors $\{v \in U \cap N(u) \mid 0.57 < x_{uv}\}$. -/
@[expose] noncomputable def pivotHighPosNeigh (z : Finset V → ℝ) (U : Finset V) (u : V) :
    Finset V := by
  classical exact (U ∩ G.neighborFinset u).filter (fun v ↦ 57 / 100 < lpSep z u v)

lemma mem_pivotLowPosNeigh_iff (z : Finset V → ℝ) (U : Finset V) (u v : V) :
    v ∈ pivotLowPosNeigh G z U u ↔ v ∈ U ∧ G.Adj u v ∧ lpSep z u v ≤ 2 / 5 := by
  classical simp [pivotLowPosNeigh, and_assoc]

lemma mem_pivotMidPosNeigh_iff (z : Finset V → ℝ) (U : Finset V) (u v : V) :
    v ∈ pivotMidPosNeigh G z U u ↔
      v ∈ U ∧ G.Adj u v ∧ 2 / 5 < lpSep z u v ∧ lpSep z u v ≤ 57 / 100 := by
  classical simp [pivotMidPosNeigh, and_assoc]

lemma mem_pivotHighPosNeigh_iff (z : Finset V → ℝ) (U : Finset V) (u v : V) :
    v ∈ pivotHighPosNeigh G z U u ↔ v ∈ U ∧ G.Adj u v ∧ 57 / 100 < lpSep z u v := by
  classical simp [pivotHighPosNeigh, and_assoc]

/-- Residual vertices sampled independently around pivot $u$: $(U \cap N^-(u)) \cup C_h(U, u)$. -/
@[expose] noncomputable def pivotIndSet (z : Finset V → ℝ) (U : Finset V) (u : V) : Finset V :=
  (U ∩ Gᶜ.neighborFinset u) ∪ pivotHighPosNeigh G z U u

lemma pivotIndSet_def (z : Finset V → ℝ) (U : Finset V) (u : V) :
    pivotIndSet G z U u = (U ∩ Gᶜ.neighborFinset u) ∪ pivotHighPosNeigh G z U u := rfl

@[simp]
lemma mem_pivotIndSet_iff (z : Finset V → ℝ) (U : Finset V) (u v : V) :
    v ∈ pivotIndSet G z U u ↔
      v ∈ U ∧ ((u ≠ v ∧ ¬ G.Adj u v) ∨ (G.Adj u v ∧ 57 / 100 < lpSep z u v)) := by
  simp only [pivotIndSet_def, mem_union, mem_inter, mem_neighborFinset, compl_adj,
    mem_pivotHighPosNeigh_iff]; tauto

lemma pivotIndSet_subset (z : Finset V → ℝ) (U : Finset V) (u : V) :
    pivotIndSet G z U u ⊆ U := fun v hv ↦ ((mem_pivotIndSet_iff G z U u v).mp hv).1

/-- Independent-rounding inclusion probability: $1 - x_{uv}$ on positive edges and
$1 - x_{uv}^2$ on negative pairs. -/
@[expose] noncomputable def pivotIndProb (z : Finset V → ℝ) (u v : V) : ℝ :=
  if G.Adj u v then 1 - lpSep z u v else 1 - (lpSep z u v) ^ 2

lemma pivotIndProb_def (z : Finset V → ℝ) (u v : V) :
    pivotIndProb G z u v = if G.Adj u v then 1 - lpSep z u v else 1 - (lpSep z u v) ^ 2 := rfl

lemma pivotIndProb_mem_Icc {z : Finset V → ℝ} (hz : IsClusterLPFeasible z) (u v : V) :
    pivotIndProb G z u v ∈ Set.Icc (0 : ℝ) 1 := by
  have hx := lpSep_mem_Icc hz u v
  rw [pivotIndProb_def]; split_ifs <;> exact ⟨by nlinarith, by nlinarith⟩

/-- Cluster $C = \{u\} \cup C_\ell(U, u) \cup (C_m(U, u) \cap S) \cup A$ formed in one step of
Pivot-Based Rounding on residual set $U$. -/
@[expose] noncomputable def pivotStepCluster (z : Finset V → ℝ) (U : Finset V) (u : V)
    (S A : Finset V) : Finset V :=
  insert u (pivotLowPosNeigh G z U u ∪ (pivotMidPosNeigh G z U u ∩ S) ∪ A)

lemma pivotStepCluster_def (z : Finset V → ℝ) (U : Finset V) (u : V) (S A : Finset V) :
    pivotStepCluster G z U u S A =
      insert u (pivotLowPosNeigh G z U u ∪ (pivotMidPosNeigh G z U u ∩ S) ∪ A) := rfl

@[simp]
lemma self_mem_pivotStepCluster (z : Finset V → ℝ) (U : Finset V) (u : V) (S A : Finset V) :
    u ∈ pivotStepCluster G z U u S A := mem_insert_self u _

lemma pivotStepCluster_nonempty (z : Finset V → ℝ) (U : Finset V) (u : V) (S A : Finset V) :
    (pivotStepCluster G z U u S A).Nonempty := ⟨u, self_mem_pivotStepCluster G z U u S A⟩

lemma pivotStepCluster_subset (z : Finset V → ℝ) {U : Finset V} {u : V} (hu : u ∈ U)
    (S : Finset V) {A : Finset V} (hA : A ⊆ U) : pivotStepCluster G z U u S A ⊆ U :=
  insert_subset hu (union_subset (union_subset
    (fun v hv ↦ ((mem_pivotLowPosNeigh_iff G z U u v).mp hv).1)
    (fun v hv ↦ ((mem_pivotMidPosNeigh_iff G z U u v).mp (mem_inter.mp hv).1).1)) hA)

lemma card_sdiff_pivotStepCluster_lt (z : Finset V → ℝ) {U : Finset V} {u : V} (hu : u ∈ U)
    (S A : Finset V) : #(U \ pivotStepCluster G z U u S A) < #U :=
  card_lt_card ((ssubset_iff_of_subset sdiff_subset).mpr
    ⟨u, hu, fun h ↦ (mem_sdiff.mp h).2 (self_mem_pivotStepCluster G z U u S A)⟩)

/-- Conditional expectation over one random step of Pivot-Based Rounding at pivot $u$ on residual
set $U$, averaging over correlated $S \ni u$ (weight $z_S$) and independent $A \subseteq I(U, u)$
(weight `bernoulliWeight`). -/
@[expose] noncomputable def pivotStepExpect (z : Finset V → ℝ) (U : Finset V) (u : V)
    (f : Finset V → ℝ) : ℝ :=
  ∑ S ∈ (lpSupport z).filter (u ∈ ·), z S *
    ∑ A ∈ (pivotIndSet G z U u).powerset,
      bernoulliWeight (pivotIndProb G z u) (pivotIndSet G z U u) A *
        f (pivotStepCluster G z U u S A)

lemma pivotStepExpect_def (z : Finset V → ℝ) (U : Finset V) (u : V) (f : Finset V → ℝ) :
    pivotStepExpect G z U u f =
      ∑ S ∈ (lpSupport z).filter (u ∈ ·), z S *
        ∑ A ∈ (pivotIndSet G z U u).powerset,
          bernoulliWeight (pivotIndProb G z u) (pivotIndSet G z U u) A *
            f (pivotStepCluster G z U u S A) := rfl

/-- Recursive expected correlation clustering cost of Pivot-Based Rounding on residual set $U$. -/
@[expose] noncomputable def pivotRoundingExpectedCost (z : Finset V → ℝ) (U : Finset V) : ℝ :=
  if U.Nonempty then
    (1 / (#U : ℝ)) * ∑ u ∈ U.attach,
      ∑ S ∈ (lpSupport z).filter (u.1 ∈ ·), z S *
        ∑ A ∈ (pivotIndSet G z U u.1).powerset,
          bernoulliWeight (pivotIndProb G z u.1) (pivotIndSet G z U u.1) A *
            (clusterCost G (pivotStepCluster G z U u.1 S A) +
              pivotRoundingExpectedCost z (U \ pivotStepCluster G z U u.1 S A))
  else 0
termination_by #U
decreasing_by exact card_sdiff_pivotStepCluster_lt G z u.2 S A

@[simp]
lemma pivotRoundingExpectedCost_empty (z : Finset V → ℝ) :
    pivotRoundingExpectedCost G z ∅ = 0 := by
  rw [pivotRoundingExpectedCost]; simp

/-- Unfolding identity for `pivotRoundingExpectedCost` on a nonempty residual set $U$. -/
theorem pivotRoundingExpectedCost_eq_of_nonempty (z : Finset V → ℝ) {U : Finset V}
    (hU : U.Nonempty) :
    pivotRoundingExpectedCost G z U =
      (1 / (#U : ℝ)) * ∑ u ∈ U, pivotStepExpect G z U u fun C ↦
        clusterCost G C + pivotRoundingExpectedCost G z (U \ C) := by
  rw [pivotRoundingExpectedCost]; simp only [hU, ↓reduceIte]; congr 1
  simpa [pivotStepExpect_def] using sum_attach U (fun u ↦ pivotStepExpect G z U u fun C ↦
    clusterCost G C + pivotRoundingExpectedCost G z (U \ C))

end PivotBasedRounding

/-! ### Hybrid Cluster LP rounding parameters and expected cost -/

section HybridRounding

/-- Cluster LP rounding approximation ratio $\alpha = 1.485$. -/
@[expose] noncomputable def clusterLPRoundingRatio : ℝ := 1485 / 1000

/-- Hybrid mixing probability $p = 1.485 / 2 = 0.7425$ assigned to Cluster-Based Rounding. -/
@[expose] noncomputable def clusterLPRoundingMixProb : ℝ := clusterLPRoundingRatio / 2

lemma clusterLPRoundingRatio_def : clusterLPRoundingRatio = 1485 / 1000 := rfl

lemma clusterLPRoundingMixProb_def : clusterLPRoundingMixProb = clusterLPRoundingRatio / 2 := rfl

lemma clusterLPRoundingMixProb_mem_Icc : clusterLPRoundingMixProb ∈ Set.Icc (0 : ℝ) 1 := by
  constructor <;> norm_num [clusterLPRoundingMixProb_def, clusterLPRoundingRatio_def]

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Expected cost of the hybrid rounding algorithm (Cluster-Based Rounding with probability $p$,
Pivot-Based Rounding with probability $1 - p$). -/
@[expose] noncomputable def hybridRoundingExpectedCost (z : Finset V → ℝ) (p : ℝ) : ℝ :=
  p * clusterRoundingExpectedCost G z + (1 - p) * pivotRoundingExpectedCost G z Finset.univ

lemma hybridRoundingExpectedCost_def (z : Finset V → ℝ) (p : ℝ) :
    hybridRoundingExpectedCost G z p =
      p * clusterRoundingExpectedCost G z +
        (1 - p) * pivotRoundingExpectedCost G z Finset.univ := rfl

@[simp]
lemma hybridRoundingExpectedCost_one (z : Finset V → ℝ) :
    hybridRoundingExpectedCost G z 1 = clusterRoundingExpectedCost G z := by
  simp [hybridRoundingExpectedCost_def]

end HybridRounding

/-! ### Positive witness and negative sharpness counterexample -/

section Witnesses

private lemma sum_filter_lpSupport_eq {V : Type*} [Fintype V] (z : Finset V → ℝ)
    (P : Finset V → Prop) [DecidablePred P] :
    ∑ S ∈ (lpSupport z).filter P, z S = ∑ S ∈ Finset.univ.filter P, z S := by
  rw [sum_filter, sum_filter]
  refine sum_subset (subset_univ _) fun S _ hS ↦ ?_
  have hz : z S = 0 := not_ne_iff.mp fun h ↦ hS ((mem_lpSupport_iff z S).mpr h)
  simp [hz]

private lemma sum_lpSupport_filter_mem_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {z : Finset V → ℝ} (hz : IsClusterLPFeasible z) (u : V) :
    ∑ S ∈ (lpSupport z).filter (u ∈ ·), z S = 1 := by
  rw [sum_filter_lpSupport_eq, hz.sum_eq_one u]

private def oneEdgeGraphFin3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp at h⟩

private instance instDecidableRelOneEdgeGraphFin3 : DecidableRel oneEdgeGraphFin3.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable ((_ = 0 ∧ _ = 1) ∨ (_ = 1 ∧ _ = 0)))

private abbrev suppFin3 : Finset (Finset (Fin 3)) := {{0, 1}, {0}, {1}, {2}}

private noncomputable def fracLPFin3 : Finset (Fin 3) → ℝ := fun S ↦
  if S = ({0, 1} : Finset (Fin 3)) then 2 / 3
  else if S = {0} ∨ S = {1} then 1 / 3
  else if S = {2} then 1 else 0

private lemma fracLPFin3_vals :
    fracLPFin3 {0, 1} = 2 / 3 ∧ fracLPFin3 {0} = 1 / 3 ∧ fracLPFin3 {1} = 1 / 3 ∧
      fracLPFin3 {2} = 1 ∧ fracLPFin3 ∅ = 0 := by
  have h : ({0} : Finset (Fin 3)) ≠ {0, 1} ∧ ({1} : Finset (Fin 3)) ≠ {0, 1} ∧
      ({2} : Finset (Fin 3)) ∉ ({{0, 1}, {0}, {1}} : Finset (Finset (Fin 3))) ∧
      (∅ : Finset (Fin 3)) ∉ suppFin3 := by decide
  simp [fracLPFin3, suppFin3] at h ⊢; simp [h]

private lemma lpSupport_fracLPFin3 : lpSupport fracLPFin3 = suppFin3 := by
  ext S; rw [mem_lpSupport_iff]; simp only [suppFin3, mem_insert, mem_singleton]
  have hv := fracLPFin3_vals
  by_cases h01 : S = {0, 1}
  · subst h01; simp [hv.1]
  · by_cases h0 : S = {0} ∨ S = {1}
    · rcases h0 with rfl | rfl <;> simp [hv.2.1, hv.2.2.1]
    · by_cases h2 : S = {2}
      · subst h2; simp [hv.2.2.2.1]
      · simp [fracLPFin3, h01, h0, h2]

private lemma isClusterLPFeasible_fracLPFin3 : IsClusterLPFeasible fracLPFin3 := by
  have hv := fracLPFin3_vals
  refine ⟨hv.2.2.2.2, fun S ↦ by dsimp [fracLPFin3]; split_ifs <;> norm_num, fun u ↦ ?_⟩
  rw [← sum_filter_lpSupport_eq, lpSupport_fracLPFin3]; fin_cases u <;> dsimp only
  · rw [show suppFin3.filter ((⟨0, by decide⟩ : Fin 3) ∈ ·) = {{0, 1}, {0}} by decide,
      sum_pair (by decide : ({0, 1} : Finset (Fin 3)) ≠ {0}), hv.1, hv.2.1]; norm_num
  · rw [show suppFin3.filter ((⟨1, by decide⟩ : Fin 3) ∈ ·) = {{0, 1}, {1}} by decide,
      sum_pair (by decide : ({0, 1} : Finset (Fin 3)) ≠ {1}), hv.1, hv.2.2.1]; norm_num
  · rw [show suppFin3.filter ((⟨2, by decide⟩ : Fin 3) ∈ ·) = {{2}} by decide, sum_singleton,
      hv.2.2.2.1]

private lemma lpSep_fracLPFin3_vals :
    lpSep fracLPFin3 0 1 = 1 / 3 ∧ lpSep fracLPFin3 0 2 = 1 ∧ lpSep fracLPFin3 1 2 = 1 := by
  simp only [lpSep_def, ← sum_filter_lpSupport_eq, lpSupport_fracLPFin3]
  rw [show suppFin3.filter (fun S ↦ (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S) = {{0, 1}} by decide,
    show suppFin3.filter (fun S ↦ (0 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S) = ∅ by decide,
    show suppFin3.filter (fun S ↦ (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S) = ∅ by decide,
    sum_singleton, sum_empty, fracLPFin3_vals.1]; norm_num

private lemma oneEdgeGraphFin3_neighs :
    oneEdgeGraphFin3.neighborFinset 0 = {1} ∧ oneEdgeGraphFin3.neighborFinset 1 = {0} ∧
      oneEdgeGraphFin3.neighborFinset 2 = ∅ ∧ oneEdgeGraphFin3ᶜ.neighborFinset 0 = {2} ∧
      oneEdgeGraphFin3ᶜ.neighborFinset 1 = {2} ∧
      oneEdgeGraphFin3ᶜ.neighborFinset 2 = {0, 1} := by decide

private lemma clusterCost_oneEdgeGraphFin3_pair :
    clusterCost oneEdgeGraphFin3 {0, 1} = 0 := by
  rw [clusterCost_def]
  have h1 : #(oneEdgeGraphFin3.interedges {0, 1} ({0, 1} : Finset (Fin 3))ᶜ) = 0 := by decide
  have h2 : #(oneEdgeGraphFin3ᶜ.interedges {0, 1} {0, 1}) = 0 := by decide
  rw [h1, h2]; norm_num

private lemma pivotStepExpect_fracLPFin3_det {U : Finset (Fin 3)} (C : Finset (Fin 3)) {u : Fin 3}
    (f : Finset (Fin 3) → ℝ)
    (hlow : pivotLowPosNeigh oneEdgeGraphFin3 fracLPFin3 U u = C.erase u) (huC : u ∈ C)
    (hmid : pivotMidPosNeigh oneEdgeGraphFin3 fracLPFin3 U u = ∅)
    (hind : ∀ v ∈ pivotIndSet oneEdgeGraphFin3 fracLPFin3 U u,
      pivotIndProb oneEdgeGraphFin3 fracLPFin3 u v = 0) :
    pivotStepExpect oneEdgeGraphFin3 fracLPFin3 U u f = f C := by
  have hsum0 : ∀ g : Finset (Fin 3) → ℝ,
      ∑ A ∈ (pivotIndSet oneEdgeGraphFin3 fracLPFin3 U u).powerset,
        bernoulliWeight (pivotIndProb oneEdgeGraphFin3 fracLPFin3 u)
          (pivotIndSet oneEdgeGraphFin3 fracLPFin3 U u) A * g A = g ∅ := fun g ↦ by
    rw [sum_eq_single ∅]
    · rw [bernoulliWeight_def, prod_empty, one_mul, sdiff_empty,
        prod_eq_one fun v hv ↦ by rw [hind v hv, sub_zero], one_mul]
    · intro A hA hne; obtain ⟨v, hvA⟩ := nonempty_iff_ne_empty.mpr hne
      rw [bernoulliWeight_eq_zero_of_mem_of_eq_zero hvA (hind v (mem_powerset.mp hA hvA)),
        zero_mul]
    · exact fun h ↦ absurd (empty_mem_powerset _) h
  rw [pivotStepExpect_def]
  simp_rw [hsum0, pivotStepCluster_def, hlow, hmid, empty_inter, union_empty, insert_erase huC,
    ← sum_mul, sum_lpSupport_filter_mem_eq_one isClusterLPFeasible_fracLPFin3 u, one_mul]

private lemma pivotRoundingExpectedCost_fracLPFin3_univ :
    pivotRoundingExpectedCost oneEdgeGraphFin3 fracLPFin3 Finset.univ = 0 := by
  have hadj : ∀ u v : Fin 3,
      oneEdgeGraphFin3.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := fun u v ↦ by
    fin_cases u <;> fin_cases v <;> decide
  have hsep : ∀ u v : Fin 3,
      (oneEdgeGraphFin3.Adj u v → lpSep fracLPFin3 u v = 1 / 3) ∧
      (u ≠ v → ¬ oneEdgeGraphFin3.Adj u v → lpSep fracLPFin3 u v = 1) := fun u v ↦ by
    fin_cases u <;> fin_cases v <;>
      simp [hadj, lpSep_fracLPFin3_vals.1, lpSep_fracLPFin3_vals.2.1,
        lpSep_fracLPFin3_vals.2.2, lpSep_symm fracLPFin3 1 0, lpSep_symm fracLPFin3 2 0,
        lpSep_symm fracLPFin3 2 1]
  have hmid0 : ∀ U u, pivotMidPosNeigh oneEdgeGraphFin3 fracLPFin3 U u = ∅ := fun U u ↦ by
    ext v; simp only [mem_pivotMidPosNeigh_iff, notMem_empty, iff_false, not_and]
    intro _ hadj hgt; rw [(hsep u v).1 hadj] at hgt; norm_num at hgt
  have hind0 : ∀ U u, ∀ v ∈ pivotIndSet oneEdgeGraphFin3 fracLPFin3 U u,
      pivotIndProb oneEdgeGraphFin3 fracLPFin3 u v = 0 := fun U u v hv ↦ by
    rcases (mem_pivotIndSet_iff oneEdgeGraphFin3 fracLPFin3 U u v).mp hv with
      ⟨_, ⟨hne, hnadj⟩ | ⟨hadj, hgt⟩⟩
    · simp [pivotIndProb_def, hnadj, (hsep u v).2 hne hnadj]
    · rw [(hsep u v).1 hadj] at hgt; norm_num at hgt
  have hdet := fun {U : Finset (Fin 3)} (C : Finset (Fin 3)) {u : Fin 3} f hlow huC ↦
    pivotStepExpect_fracLPFin3_det (U := U) C (u := u) f hlow huC (hmid0 U u) (hind0 U u)
  have hlow01 : ∀ U : Finset (Fin 3), ({0, 1} : Finset (Fin 3)) ⊆ U →
      pivotLowPosNeigh oneEdgeGraphFin3 fracLPFin3 U 0 = {1} ∧
      pivotLowPosNeigh oneEdgeGraphFin3 fracLPFin3 U 1 = {0} := fun U hU ↦ by
    have h0U : (0 : Fin 3) ∈ U := hU (by decide); have h1U : (1 : Fin 3) ∈ U := hU (by decide)
    constructor <;>
    · ext v; simp only [mem_pivotLowPosNeigh_iff, mem_singleton]
      fin_cases v <;> simp [hadj, lpSep_symm fracLPFin3 1 0,
        lpSep_fracLPFin3_vals.1, h0U, h1U]; norm_num
  have hlow2 : ∀ U : Finset (Fin 3),
      pivotLowPosNeigh oneEdgeGraphFin3 fracLPFin3 U 2 = ∅ := fun U ↦ by
    ext v; simp only [mem_pivotLowPosNeigh_iff, notMem_empty, iff_false, not_and]
    intro _ hadj; exact absurd hadj (by fin_cases v <;> decide)
  have hc2 : clusterCost oneEdgeGraphFin3 {2} = 0 := by
    rw [clusterCost_singleton, show oneEdgeGraphFin3.degree 2 = 0 by decide]; norm_num
  have h2 : pivotRoundingExpectedCost oneEdgeGraphFin3 fracLPFin3 {2} = 0 := by
    rw [pivotRoundingExpectedCost_eq_of_nonempty _ _ (singleton_nonempty 2), card_singleton,
      Nat.cast_one, div_one, one_mul, sum_singleton,
      hdet {2} _ (by rw [hlow2]; decide) (mem_singleton_self 2),
      sdiff_self, Finset.bot_eq_empty, pivotRoundingExpectedCost_empty, hc2, add_zero]
  have h01 : pivotRoundingExpectedCost oneEdgeGraphFin3 fracLPFin3 {0, 1} = 0 := by
    have hl := hlow01 {0, 1} Subset.rfl
    rw [pivotRoundingExpectedCost_eq_of_nonempty _ _ (by decide),
      show #({0, 1} : Finset (Fin 3)) = 2 by decide, sum_pair (by decide : (0 : Fin 3) ≠ 1),
      hdet {0, 1} _ (by rw [hl.1]; decide) (by decide),
      hdet {0, 1} _ (by rw [hl.2]; decide) (by decide), sdiff_self, Finset.bot_eq_empty,
      pivotRoundingExpectedCost_empty, clusterCost_oneEdgeGraphFin3_pair]; norm_num
  have hl := hlow01 Finset.univ (subset_univ _)
  rw [pivotRoundingExpectedCost_eq_of_nonempty _ _ univ_nonempty, card_univ, Fintype.card_fin,
    Fin.sum_univ_three, hdet {0, 1} _ (by rw [hl.1]; decide) (by decide),
    hdet {0, 1} _ (by rw [hl.2]; decide) (by decide),
    hdet {2} _ (by rw [hlow2]; decide) (mem_singleton_self 2),
    show (Finset.univ : Finset (Fin 3)) \ {0, 1} = {2} by decide,
    show (Finset.univ : Finset (Fin 3)) \ {2} = {0, 1} by decide,
    h2, h01, hc2, clusterCost_oneEdgeGraphFin3_pair]; norm_num

/-- Positive non-degenerate witness on a $3$-vertex graph with a single positive edge $\{0, 1\}$
and strictly fractional Cluster LP solution $z_{\{0,1\}} = 2/3$, $z_{\{0\}} = z_{\{1\}} = 1/3$,
$z_{\{2\}} = 1$: the LP cost equals $1/3$ and hybrid rounding satisfies the $1.485$ ratio bound. -/
theorem exists_fractional_hybridRounding_ratio_fin3 :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (z : Finset (Fin 3) → ℝ),
      (∀ u v : Fin 3, G.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∧
        IsClusterLPFeasible z ∧ z {0, 1} = 2 / 3 ∧ z {0} = 1 / 3 ∧ z {1} = 1 / 3 ∧ z {2} = 1 ∧
        lpCost G z = 1 / 3 ∧
        hybridRoundingExpectedCost G z clusterLPRoundingMixProb ≤
          clusterLPRoundingRatio * lpCost G z := by
  have hn := oneEdgeGraphFin3_neighs
  have hlp : lpCost oneEdgeGraphFin3 fracLPFin3 = 1 / 3 := by
    rw [← lpObj_lpSep_eq_lpCost oneEdgeGraphFin3 isClusterLPFeasible_fracLPFin3, lpObj_def,
      Fin.sum_univ_three, Fin.sum_univ_three, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1,
      hn.2.2.2.2.2, sum_singleton, sum_singleton, sum_empty, sum_singleton, sum_singleton,
      sum_pair (by decide : (0 : Fin 3) ≠ 1), lpSep_symm fracLPFin3 1 0,
      lpSep_symm fracLPFin3 2 0, lpSep_symm fracLPFin3 2 1, lpSep_fracLPFin3_vals.1,
      lpSep_fracLPFin3_vals.2.1, lpSep_fracLPFin3_vals.2.2]; norm_num
  have hclust : clusterRoundingExpectedCost oneEdgeGraphFin3 fracLPFin3 = 1 / 2 := by
    rw [clusterRoundingExpectedCost_def, Fin.sum_univ_three, Fin.sum_univ_three, hn.1, hn.2.1,
      hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2, sum_singleton, sum_singleton, sum_empty,
      sum_singleton, sum_singleton, sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    simp only [clusterRoundingSepProb_def, clusterRoundingJoinProb_def, lpSep_symm fracLPFin3 1 0,
      lpSep_symm fracLPFin3 2 0, lpSep_symm fracLPFin3 2 1, lpSep_fracLPFin3_vals.1,
      lpSep_fracLPFin3_vals.2.1, lpSep_fracLPFin3_vals.2.2]; norm_num
  have hv := fracLPFin3_vals
  refine ⟨oneEdgeGraphFin3, instDecidableRelOneEdgeGraphFin3, fracLPFin3,
    fun _ _ ↦ Iff.rfl, isClusterLPFeasible_fracLPFin3, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1,
    hlp, ?_⟩
  rw [hybridRoundingExpectedCost_def, hclust, pivotRoundingExpectedCost_fracLPFin3_univ, hlp,
    clusterLPRoundingMixProb_def, clusterLPRoundingRatio_def]; norm_num

/-- Negative sharpness counterexample showing that the Cluster LP feasibility hypothesis cannot be
dropped from the hybrid rounding ratio inequality: on $K_2$ with the infeasible zero assignment
$z = 0$, the LP cost vanishes while the hybrid rounding expected cost is strictly positive. -/
theorem not_hybridRounding_ratio_without_feasible :
    ¬ (hybridRoundingExpectedCost (completeGraph (Fin 2)) 0 clusterLPRoundingMixProb ≤
      clusterLPRoundingRatio * lpCost (completeGraph (Fin 2)) 0) := by
  have hsupp : lpSupport (0 : Finset (Fin 2) → ℝ) = ∅ := by
    ext S; simp [mem_lpSupport_iff]
  have hsep : ∀ u v : Fin 2, lpSep (0 : Finset (Fin 2) → ℝ) u v = 1 := fun u v ↦ by
    simp [lpSep_def]
  have hlp : lpCost (completeGraph (Fin 2)) 0 = 0 := by simp [lpCost_def]
  have hpivot : pivotRoundingExpectedCost (completeGraph (Fin 2)) 0 Finset.univ = 0 := by
    rw [pivotRoundingExpectedCost_eq_of_nonempty _ _ univ_nonempty]
    simp [pivotStepExpect_def, hsupp]
  have hclust : clusterRoundingExpectedCost (completeGraph (Fin 2)) 0 = 1 := by
    have hn : (completeGraph (Fin 2)).neighborFinset 0 = {1} ∧
        (completeGraph (Fin 2)).neighborFinset 1 = {0} ∧
        (completeGraph (Fin 2))ᶜ.neighborFinset 0 = ∅ ∧
        (completeGraph (Fin 2))ᶜ.neighborFinset 1 = ∅ := by decide
    rw [clusterRoundingExpectedCost_def, Fin.sum_univ_two, Fin.sum_univ_two, hn.1, hn.2.1,
      hn.2.2.1, hn.2.2.2, sum_singleton, sum_singleton, sum_empty, sum_empty]
    simp only [clusterRoundingSepProb_def, hsep]; norm_num
  rw [hybridRoundingExpectedCost_def, hclust, hpivot, hlp,
    clusterLPRoundingMixProb_def, clusterLPRoundingRatio_def]
  norm_num

end Witnesses


/-! ### Correlated pivot rounding budget upper bound -/

section PivotBudgetAnalysis

private lemma sum_filter_lpSupport_eq' {V : Type*} [Fintype V] (z : Finset V → ℝ)
    (P : Finset V → Prop) [DecidablePred P] :
    ∑ S ∈ (lpSupport z).filter P, z S = ∑ S ∈ Finset.univ.filter P, z S := by
  rw [sum_filter, sum_filter]
  refine sum_subset (subset_univ _) fun S _ hS ↦ ?_
  have hz : z S = 0 := not_ne_iff.mp fun h ↦ hS ((mem_lpSupport_iff z S).mpr h)
  simp [hz]

private lemma pivotStepExpect_const {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {z : Finset V → ℝ} (hz : IsClusterLPFeasible z)
    (U : Finset V) (u : V) (c : ℝ) : pivotStepExpect G z U u (fun _ ↦ c) = c := by
  simp only [pivotStepExpect_def, ← sum_mul, sum_powerset_bernoulliWeight, one_mul,
    sum_filter_lpSupport_eq', hz.sum_eq_one u]

private lemma pivotStepExpect_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : Finset V → ℝ) (U : Finset V) (u : V)
    (f g : Finset V → ℝ) :
    pivotStepExpect G z U u (fun C ↦ f C + g C) =
      pivotStepExpect G z U u f + pivotStepExpect G z U u g := by
  simp only [pivotStepExpect_def, mul_add, sum_add_distrib]

private lemma pivotStepExpect_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : Finset V → ℝ) (U : Finset V) (u : V)
    (f g : Finset V → ℝ) :
    pivotStepExpect G z U u (fun C ↦ f C - g C) =
      pivotStepExpect G z U u f - pivotStepExpect G z U u g := by
  simp only [pivotStepExpect_def, mul_sub, sum_sub_distrib]

private lemma pivotStepExpect_mul_const {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : Finset V → ℝ) (U : Finset V) (u : V)
    (f : Finset V → ℝ) (c : ℝ) :
    pivotStepExpect G z U u (fun C ↦ f C * c) = pivotStepExpect G z U u f * c := by
  simp only [pivotStepExpect_def, ← mul_assoc, ← sum_mul]

private lemma pivotStepExpect_sum {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : Finset V → ℝ) (U : Finset V) (u : V)
    (s : Finset ι) (f : ι → Finset V → ℝ) :
    pivotStepExpect G z U u (fun C ↦ ∑ i ∈ s, f i C) =
      ∑ i ∈ s, pivotStepExpect G z U u (f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp [pivotStepExpect_def]
  | @insert a t ha ih => simp only [sum_insert ha, pivotStepExpect_add, ih]

private lemma pivotStepExpect_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {z : Finset V → ℝ} (hz : IsClusterLPFeasible z)
    (U : Finset V) (u : V) {f g : Finset V → ℝ}
    (hfg : ∀ S ∈ (lpSupport z).filter (u ∈ ·), ∀ A ∈ (pivotIndSet G z U u).powerset,
      f (pivotStepCluster G z U u S A) ≤ g (pivotStepCluster G z U u S A)) :
    pivotStepExpect G z U u f ≤ pivotStepExpect G z U u g := by
  simp only [pivotStepExpect_def]
  refine sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left (sum_le_sum fun A hA ↦
    mul_le_mul_of_nonneg_left (hfg S hS A hA)
      (bernoulliWeight_nonneg (fun v _ ↦ pivotIndProb_mem_Icc G hz u v) (mem_powerset.mp hA)))
    (hz.nonneg S)

private lemma pivotStepExpect_congr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : Finset V → ℝ) (U : Finset V) (u : V)
    {f g : Finset V → ℝ}
    (hfg : ∀ S ∈ (lpSupport z).filter (u ∈ ·), ∀ A ∈ (pivotIndSet G z U u).powerset,
      f (pivotStepCluster G z U u S A) = g (pivotStepCluster G z U u S A)) :
    pivotStepExpect G z U u f = pivotStepExpect G z U u g := by
  simp only [pivotStepExpect_def]
  exact sum_congr rfl fun S hS ↦ congrArg _ (sum_congr rfl fun A hA ↦ congrArg _ (hfg S hS A hA))

private inductive PivotBucket | low | mid | ind

private noncomputable def pivotBucketOf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : Finset V → ℝ) (u v : V) : PivotBucket := by
  classical
  exact if G.Adj u v ∧ lpSep z u v ≤ 2 / 5 then .low
    else if G.Adj u v ∧ lpSep z u v ≤ 57 / 100 then .mid else .ind

private lemma pivotBucket_low {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : Finset V → ℝ) (U : Finset V) {u v : V}
    (hv : v ∈ U.erase u) (hb : pivotBucketOf G z u v = .low) :
    (∀ S A, v ∈ pivotStepCluster G z U u S A) ∧
    pivotProb (decide (G.Adj u v)) (lpSep z u v) = 1 ∧
    ¬ (decide (G.Adj u v) = true ∧ 2 / 5 < lpSep z u v ∧ lpSep z u v ≤ 57 / 100) := by
  classical
  have h : G.Adj u v ∧ lpSep z u v ≤ 2 / 5 := by
    unfold pivotBucketOf at hb; split_ifs at hb with h1 h2; exact h1
  refine ⟨fun S A ↦ ?_, by simp only [h.1, decide_true, pivotProb_true_of_le h.2],
    by simp [not_lt.mpr h.2]⟩
  simp only [pivotStepCluster_def, mem_insert, mem_union]
  exact Or.inr (Or.inl (Or.inl ((mem_pivotLowPosNeigh_iff G z U u v).mpr
    ⟨(mem_erase.mp hv).2, h.1, h.2⟩)))

private lemma pivotBucket_mid {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : Finset V → ℝ) (U : Finset V) {u v : V}
    (hv : v ∈ U.erase u) (hb : pivotBucketOf G z u v = .mid) :
    (∀ S {A}, A ⊆ pivotIndSet G z U u → (v ∈ pivotStepCluster G z U u S A ↔ v ∈ S)) ∧
    pivotProb (decide (G.Adj u v)) (lpSep z u v) = 1 - lpSep z u v ∧
    (decide (G.Adj u v) = true ∧ 2 / 5 < lpSep z u v ∧ lpSep z u v ≤ 57 / 100) := by
  classical
  have h : G.Adj u v ∧ 2 / 5 < lpSep z u v ∧ lpSep z u v ≤ 57 / 100 := by
    unfold pivotBucketOf at hb; split_ifs at hb with h1 h2
    exact ⟨h2.1, lt_of_not_ge fun hle ↦ h1 ⟨h2.1, hle⟩, h2.2⟩
  rcases mem_erase.mp hv with ⟨hvu, hvU⟩
  refine ⟨fun S A hA ↦ ?_, by simp only [h.1, decide_true, pivotProb_true_of_gt h.2.1],
    by simp [h.1, h.2.1, h.2.2]⟩
  have hvA : v ∉ A := fun hm ↦ by
    rcases (mem_pivotIndSet_iff G z U u v).mp (hA hm) with ⟨_, ⟨_, hn⟩ | ⟨_, h57⟩⟩
    · exact hn h.1
    · linarith [h.2.2]
  simp only [pivotStepCluster_def, mem_insert, mem_union, mem_inter, mem_pivotLowPosNeigh_iff,
    mem_pivotMidPosNeigh_iff, hvu, hvU, h.1, h.2.1, h.2.2, hvA, not_le.mpr h.2.1, and_true,
    true_and, false_or, or_false]

private lemma pivotBucket_ind {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : Finset V → ℝ) (U : Finset V) {u v : V}
    (hv : v ∈ U.erase u) (hb : pivotBucketOf G z u v = .ind) :
    v ∈ pivotIndSet G z U u ∧
    (∀ S A, v ∈ pivotStepCluster G z U u S A ↔ v ∈ A) ∧
    pivotIndProb G z u v = pivotProb (decide (G.Adj u v)) (lpSep z u v) ∧
    ¬ (decide (G.Adj u v) = true ∧ 2 / 5 < lpSep z u v ∧ lpSep z u v ≤ 57 / 100) := by
  classical
  have h : ¬ G.Adj u v ∨ 57 / 100 < lpSep z u v := by
    unfold pivotBucketOf at hb; split_ifs at hb with h1 h2
    by_cases ha : G.Adj u v
    · exact Or.inr (lt_of_not_ge fun hle ↦ h2 ⟨ha, hle⟩)
    · exact Or.inl ha
  rcases mem_erase.mp hv with ⟨hvu, hvU⟩
  have hvI : v ∈ pivotIndSet G z U u := by
    rw [mem_pivotIndSet_iff]
    rcases h with hn | h57
    · exact ⟨hvU, Or.inl ⟨hvu.symm, hn⟩⟩
    · by_cases ha : G.Adj u v
      · exact ⟨hvU, Or.inr ⟨ha, h57⟩⟩
      · exact ⟨hvU, Or.inl ⟨hvu.symm, ha⟩⟩
  have hnl : v ∉ pivotLowPosNeigh G z U u := fun hm ↦ by
    rcases (mem_pivotLowPosNeigh_iff G z U u v).mp hm with ⟨_, ha, hle⟩
    exact h.elim (fun hn ↦ hn ha) (fun h57 ↦ by linarith)
  have hnm : v ∉ pivotMidPosNeigh G z U u := fun hm ↦ by
    rcases (mem_pivotMidPosNeigh_iff G z U u v).mp hm with ⟨_, ha, _, hle⟩
    exact h.elim (fun hn ↦ hn ha) (fun h57 ↦ by linarith)
  refine ⟨hvI, fun S A ↦ by simp [pivotStepCluster_def, hvu, hnl, hnm], ?_, ?_⟩
  · rw [pivotIndProb_def]
    rcases h with hn | h57
    · simp only [hn, ↓reduceIte, decide_false, pivotProb_false]
    · by_cases ha : G.Adj u v
      · simp only [ha, ↓reduceIte, decide_true,
          pivotProb_true_of_gt (by linarith : (2 / 5 : ℝ) < lpSep z u v)]
      · simp only [ha, ↓reduceIte, decide_false, pivotProb_false]
  · rcases h with hn | h57
    · simp [hn]
    · intro ⟨_, _, hle⟩; linarith

private lemma pivotStepExpect_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {z : Finset V → ℝ} (hz : IsClusterLPFeasible z)
    (U : Finset V) {u v : V} (hv : v ∈ U.erase u) :
    pivotStepExpect G z U u (fun C ↦ if v ∈ C then 1 else 0) =
      pivotProb (decide (G.Adj u v)) (lpSep z u v) := by
  cases hb : pivotBucketOf G z u v
  · obtain ⟨hmem, hp, _⟩ := pivotBucket_low G z U hv hb
    rw [pivotStepExpect_congr G z U u (g := fun _ ↦ 1) fun S _ A _ ↦ by simp [hmem S A],
      pivotStepExpect_const G hz U u 1, hp]
  · obtain ⟨hiff, hp, _⟩ := pivotBucket_mid G z U hv hb
    rw [pivotStepExpect_def, hp]
    trans ∑ S ∈ (lpSupport z).filter (u ∈ ·), z S * (if v ∈ S then 1 else 0)
    · refine sum_congr rfl fun S _ ↦ congrArg _ ?_
      trans ∑ A ∈ (pivotIndSet G z U u).powerset,
          bernoulliWeight (pivotIndProb G z u) (pivotIndSet G z U u) A * (if v ∈ S then 1 else 0)
      · exact sum_congr rfl fun A hA ↦ by simp [hiff S (mem_powerset.mp hA)]
      · rw [← sum_mul, sum_powerset_bernoulliWeight, one_mul]
    · simp only [mul_ite, mul_one, mul_zero, ← sum_filter, filter_filter,
        sum_filter_lpSupport_eq', ← one_sub_lpSep]
  · obtain ⟨hvI, hiff, hp, _⟩ := pivotBucket_ind G z U hv hb
    rw [pivotStepExpect_def, ← hp]
    trans ∑ S ∈ (lpSupport z).filter (u ∈ ·), z S * pivotIndProb G z u v
    · refine sum_congr rfl fun S _ ↦ congrArg _ ?_
      trans ∑ A ∈ (pivotIndSet G z U u).powerset,
          bernoulliWeight (pivotIndProb G z u) (pivotIndSet G z U u) A * (if v ∈ A then 1 else 0)
      · exact sum_congr rfl fun A _ ↦ by simp [hiff S A]
      · simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
        exact sum_powerset_filter_mem_bernoulliWeight _ hvI
    · rw [← sum_mul, sum_filter_lpSupport_eq', hz.sum_eq_one u, one_mul]

private lemma pivotStepExpect_mem_and_mem_mid_ind {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : Finset V → ℝ) (U : Finset V) {u v w : V}
    (hv : v ∈ U.erase u) (hw : w ∈ U.erase u)
    (hbv : pivotBucketOf G z u v = .mid) (hbw : pivotBucketOf G z u w = .ind) :
    pivotStepExpect G z U u (fun C ↦ if v ∈ C ∧ w ∈ C then 1 else 0) =
      pivotProb (decide (G.Adj u v)) (lpSep z u v) *
        pivotProb (decide (G.Adj u w)) (lpSep z u w) := by
  obtain ⟨hviff, hvp, _⟩ := pivotBucket_mid G z U hv hbv
  obtain ⟨hwI, hwiff, hwp, _⟩ := pivotBucket_ind G z U hw hbw
  rw [pivotStepExpect_def, hvp, ← hwp]
  trans (∑ S ∈ (lpSupport z).filter (u ∈ ·), z S * (if v ∈ S then 1 else 0)) * pivotIndProb G z u w
  · rw [sum_mul]; refine sum_congr rfl fun S _ ↦ ?_; rw [mul_assoc]; congr 1
    have hcongr : ∑ A ∈ (pivotIndSet G z U u).powerset,
        bernoulliWeight (pivotIndProb G z u) (pivotIndSet G z U u) A *
          (if v ∈ pivotStepCluster G z U u S A ∧ w ∈ pivotStepCluster G z U u S A then 1 else 0) =
        ∑ A ∈ (pivotIndSet G z U u).powerset, (if v ∈ S then 1 else 0) *
          (bernoulliWeight (pivotIndProb G z u) (pivotIndSet G z U u) A *
            (if w ∈ A then 1 else 0)) :=
      sum_congr rfl fun A hA ↦ by
        simp only [hviff S (mem_powerset.mp hA), hwiff S A]
        by_cases hvs : v ∈ S <;> by_cases hwa : w ∈ A <;> simp [hvs, hwa]
    rw [hcongr, ← mul_sum]; congr 1
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
    exact sum_powerset_filter_mem_bernoulliWeight _ hwI
  · simp only [mul_ite, mul_one, mul_zero, ← sum_filter, filter_filter,
      sum_filter_lpSupport_eq', ← one_sub_lpSep]

private lemma pivotStepExpect_mem_and_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {z : Finset V → ℝ} (hz : IsClusterLPFeasible z)
    (U : Finset V) {u v w : V} (hv : v ∈ U.erase u) (hw : w ∈ (U.erase u).erase v) :
    pivotStepExpect G z U u (fun C ↦ if v ∈ C ∧ w ∈ C then 1 else 0) =
      pivotJointProb (decide (G.Adj u v)) (decide (G.Adj u w))
        (lpSep z u v) (lpSep z u w) (lpTriJoin z u v w) := by
  have hvw : v ≠ w := (mem_erase.mp hw).1.symm
  have hwU : w ∈ U.erase u := erase_subset v _ hw
  cases hbv : pivotBucketOf G z u v
  · obtain ⟨hmem, hp, hnm⟩ := pivotBucket_low G z U hv hbv
    rw [pivotStepExpect_congr G z U u (g := fun C ↦ if w ∈ C then 1 else 0) fun S _ A _ ↦ by
      simp [hmem S A], pivotStepExpect_mem G hz U hwU, pivotJointProb_of_not_mid_left hnm, hp,
      one_mul]
  · cases hbw : pivotBucketOf G z u w
    · obtain ⟨hmem, hp, hnm⟩ := pivotBucket_low G z U hwU hbw
      rw [pivotStepExpect_congr G z U u (g := fun C ↦ if v ∈ C then 1 else 0) fun S _ A _ ↦ by
        simp [hmem S A], pivotStepExpect_mem G hz U hv, pivotJointProb_of_not_mid_right hnm, hp,
        mul_one]
    · obtain ⟨hviff, _, hvm⟩ := pivotBucket_mid G z U hv hbv
      obtain ⟨hwiff, _, hwm⟩ := pivotBucket_mid G z U hwU hbw
      rw [pivotStepExpect_def]
      trans ∑ S ∈ (lpSupport z).filter (u ∈ ·), z S * (if v ∈ S ∧ w ∈ S then 1 else 0)
      · refine sum_congr rfl fun S _ ↦ congrArg _ ?_
        trans ∑ A ∈ (pivotIndSet G z U u).powerset,
            bernoulliWeight (pivotIndProb G z u) (pivotIndSet G z U u) A *
              (if v ∈ S ∧ w ∈ S then 1 else 0)
        · exact sum_congr rfl fun A hA ↦ by
            simp [hviff S (mem_powerset.mp hA), hwiff S (mem_powerset.mp hA)]
        · rw [← sum_mul, sum_powerset_bernoulliWeight, one_mul]
      · simp only [mul_ite, mul_one, mul_zero, ← sum_filter, filter_filter,
          sum_filter_lpSupport_eq']
        rw [pivotJointProb_of_mid hvm hwm, lpTriJoin_def]
    · obtain ⟨_, _, _, hnm⟩ := pivotBucket_ind G z U hwU hbw
      rw [pivotStepExpect_mem_and_mem_mid_ind G z U hv hwU hbv hbw,
        pivotJointProb_of_not_mid_right hnm]
  · obtain ⟨hvI, hviff, hvp, hvnm⟩ := pivotBucket_ind G z U hv hbv
    cases hbw : pivotBucketOf G z u w
    · obtain ⟨hmem, hp, hnm⟩ := pivotBucket_low G z U hwU hbw
      rw [pivotStepExpect_congr G z U u (g := fun C ↦ if v ∈ C then 1 else 0) fun S _ A _ ↦ by
        simp [hmem S A], pivotStepExpect_mem G hz U hv, pivotJointProb_of_not_mid_right hnm, hp,
        mul_one]
    · rw [pivotStepExpect_congr G z U u (g := fun C ↦ if w ∈ C ∧ v ∈ C then 1 else 0)
        fun _ _ _ _ ↦ by simp [and_comm],
        pivotStepExpect_mem_and_mem_mid_ind G z U hwU hv hbw hbv,
        pivotJointProb_of_not_mid_left hvnm, mul_comm]
    · obtain ⟨hwI, hwiff, hwp, _⟩ := pivotBucket_ind G z U hwU hbw
      rw [pivotStepExpect_def]
      trans ∑ S ∈ (lpSupport z).filter (u ∈ ·), z S * (pivotIndProb G z u v * pivotIndProb G z u w)
      · refine sum_congr rfl fun S _ ↦ congrArg _ ?_
        trans ∑ A ∈ (pivotIndSet G z U u).powerset,
            bernoulliWeight (pivotIndProb G z u) (pivotIndSet G z U u) A *
              (if v ∈ A ∧ w ∈ A then 1 else 0)
        · exact sum_congr rfl fun A _ ↦ by simp [hviff S A, hwiff S A]
        · simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
          exact sum_powerset_filter_mem_and_mem_bernoulliWeight _ hvI hwI hvw
      · rw [← sum_mul, sum_filter_lpSupport_eq', hz.sum_eq_one u, one_mul, hvp, hwp,
          pivotJointProb_of_not_mid_left hvnm]

private lemma pivot_variance_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {z : Finset V → ℝ} (hz : IsClusterLPFeasible z)
    (U : Finset V) (u : V) :
    0 ≤ ∑ v ∈ U.erase u,
          (pivotVarWt (decide (G.Adj u v)) (lpSep z u v)) ^ 2 * (lpSep z u v * (1 - lpSep z u v)) +
        ∑ v ∈ U.erase u, ∑ w ∈ (U.erase u).erase v,
          pivotVarWt (decide (G.Adj u v)) (lpSep z u v) *
            pivotVarWt (decide (G.Adj u w)) (lpSep z u w) *
            (lpTriJoin z u v w - (1 - lpSep z u v) * (1 - lpSep z u w)) := by
  let a : V → ℝ := fun v ↦ pivotVarWt (decide (G.Adj u v)) (lpSep z u v)
  let f : Finset V → V → ℝ := fun S v ↦ (if v ∈ S then 1 else 0) - (1 - lpSep z u v)
  have hnn : 0 ≤ ∑ S ∈ Finset.univ.filter (u ∈ ·), z S * (∑ v ∈ U.erase u, a v * f S v) ^ 2 :=
    sum_nonneg fun S _ ↦ mul_nonneg (hz.nonneg S) (sq_nonneg _)
  have hcov : ∀ v w : V, ∑ S ∈ Finset.univ.filter (u ∈ ·), z S * (f S v * f S w) =
      (if v = w then 1 - lpSep z u v else lpTriJoin z u v w) -
        (1 - lpSep z u v) * (1 - lpSep z u w) := by
    intro v w
    have hsplit : ∀ S : Finset V, z S * (f S v * f S w) =
        z S * (if v ∈ S ∧ w ∈ S then 1 else 0) -
        z S * (if v ∈ S then 1 else 0) * (1 - lpSep z u w) -
        z S * (if w ∈ S then 1 else 0) * (1 - lpSep z u v) +
        z S * ((1 - lpSep z u v) * (1 - lpSep z u w)) := fun S ↦ by
      dsimp only [f]; by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;> simp [hv, hw] <;> ring
    simp_rw [hsplit, sum_add_distrib, sum_sub_distrib, ← sum_mul]
    have hs1 : ∀ x : V, ∑ S ∈ Finset.univ.filter (u ∈ ·), z S * (if x ∈ S then 1 else 0) =
        1 - lpSep z u x := fun x ↦ by
      simp only [mul_ite, mul_one, mul_zero, ← sum_filter, filter_filter, one_sub_lpSep]
    have hs2 : ∑ S ∈ Finset.univ.filter (u ∈ ·), z S * (if v ∈ S ∧ w ∈ S then 1 else 0) =
        if v = w then 1 - lpSep z u v else lpTriJoin z u v w := by
      simp only [mul_ite, mul_one, mul_zero, ← sum_filter, filter_filter]
      split_ifs with hvw
      · subst hvw; rw [one_sub_lpSep]
        exact sum_congr (by ext S; simp only [mem_filter, mem_univ, true_and]; tauto) fun _ _ ↦ rfl
      · rfl
    rw [hz.sum_eq_one u, hs1 v, hs1 w, hs2]; ring
  have hexp : ∑ S ∈ Finset.univ.filter (u ∈ ·), z S * (∑ v ∈ U.erase u, a v * f S v) ^ 2 =
      ∑ v ∈ U.erase u, a v ^ 2 * (lpSep z u v * (1 - lpSep z u v)) +
      ∑ v ∈ U.erase u, ∑ w ∈ (U.erase u).erase v,
        a v * a w * (lpTriJoin z u v w - (1 - lpSep z u v) * (1 - lpSep z u w)) := by
    calc ∑ S ∈ Finset.univ.filter (u ∈ ·), z S * (∑ v ∈ U.erase u, a v * f S v) ^ 2
        = ∑ S ∈ Finset.univ.filter (u ∈ ·), ∑ v ∈ U.erase u, ∑ w ∈ U.erase u,
            a v * a w * (z S * (f S v * f S w)) :=
          sum_congr rfl fun S _ ↦ by
            rw [sq, sum_mul_sum, mul_sum]
            exact sum_congr rfl fun v _ ↦ by rw [mul_sum]; exact sum_congr rfl fun w _ ↦ by ring
      _ = ∑ v ∈ U.erase u, ∑ w ∈ U.erase u,
            a v * a w * ∑ S ∈ Finset.univ.filter (u ∈ ·), z S * (f S v * f S w) := by
          rw [sum_comm]; refine sum_congr rfl fun v _ ↦ ?_
          rw [sum_comm]; exact sum_congr rfl fun w _ ↦ by rw [mul_sum]
      _ = ∑ v ∈ U.erase u, (a v ^ 2 * (lpSep z u v * (1 - lpSep z u v)) +
            ∑ w ∈ (U.erase u).erase v,
              a v * a w * (lpTriJoin z u v w - (1 - lpSep z u v) * (1 - lpSep z u w))) :=
          sum_congr rfl fun v hv ↦ by
            rw [← add_sum_erase _ _ hv, hcov v v]; simp only [↓reduceIte]
            exact congrArg₂ (· + ·) (by ring) (sum_congr rfl fun w hw ↦ by
              rw [hcov v w, ite_eq_right_iff.mpr fun h ↦ absurd h.symm (mem_erase.mp hw).1])
      _ = _ := sum_add_distrib
  linarith

private noncomputable def pairBudget {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : Finset V → ℝ) (u v : V) : ℝ :=
  pivotPairBudget (decide (G.Adj u v)) (lpSep z u v)

private lemma pairBudget_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : Finset V → ℝ) (u v : V) :
    pairBudget G z u v = pairBudget G z v u := by
  simp only [pairBudget, lpSep_symm z u v, G.adj_comm u v]

private noncomputable def pivotBudget {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : Finset V → ℝ) (U : Finset V) : ℝ :=
  (1 / 2 : ℝ) * ∑ v ∈ U, ∑ w ∈ U.erase v, pairBudget G z v w

private noncomputable def inducedPivotCost {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : Finset V → ℝ) (U : Finset V) : ℝ :=
  pivotRoundingExpectedCost G z U - (#(G.interedges U Uᶜ) : ℝ) / 2

private noncomputable def stepCost {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U C : Finset V) : ℝ :=
  (#(G.interedges C (U \ C)) : ℝ) + (#(Gᶜ.interedges C C) : ℝ) / 2

private lemma card_interedges_union_right {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A B₁ B₂ : Finset V) (h : Disjoint B₁ B₂) :
    #(H.interedges A (B₁ ∪ B₂)) = #(H.interedges A B₁) + #(H.interedges A B₂) := by
  rw [show H.interedges A (B₁ ∪ B₂) = H.interedges A B₁ ∪ H.interedges A B₂ by
    ext ⟨a, b⟩; simp only [mk_mem_interedges_iff, mem_union]; tauto]
  refine card_union_of_disjoint (Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 ↦ ?_)
  simp only [mk_mem_interedges_iff] at h1 h2
  exact Finset.disjoint_left.mp h h1.2.1 h2.2.1

private lemma card_interedges_comm {V : Type*}
    (H : SimpleGraph V) [DecidableRel H.Adj] (A B : Finset V) :
    #(H.interedges A B) = #(H.interedges B A) := by
  refine card_nbij Prod.swap ?_ ?_ ?_
  · intro ⟨a, b⟩ h; simp only [mem_coe, Prod.swap_prod_mk, mk_mem_interedges_iff] at h ⊢
    exact ⟨h.2.1, h.1, h.2.2.symm⟩
  · intro _ _ _ _ h; exact Prod.swap_injective h
  · intro ⟨b, a⟩ h; simp only [mem_coe, mk_mem_interedges_iff] at h
    refine ⟨(a, b), ?_, rfl⟩
    simp only [mem_coe, mk_mem_interedges_iff]; exact ⟨h.2.1, h.1, h.2.2.symm⟩

private lemma card_interedges_union_left {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A₁ A₂ B : Finset V) (h : Disjoint A₁ A₂) :
    #(H.interedges (A₁ ∪ A₂) B) = #(H.interedges A₁ B) + #(H.interedges A₂ B) := by
  rw [card_interedges_comm H (A₁ ∪ A₂) B, card_interedges_union_right H B A₁ A₂ h,
    card_interedges_comm H B A₁, card_interedges_comm H B A₂]

private lemma clusterCost_add_interedges_eq_stepCost {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U C : Finset V} (hCU : C ⊆ U) :
    clusterCost G C + (#(G.interedges (U \ C) (U \ C)ᶜ) : ℝ) / 2 -
        (#(G.interedges U Uᶜ) : ℝ) / 2 = stepCost G U C := by
  have hCc : Cᶜ = Uᶜ ∪ (U \ C) := by ext x; simp only [mem_compl, mem_union, mem_sdiff]; tauto
  have hRc : (U \ C)ᶜ = Uᶜ ∪ C := by
    ext x; simp only [mem_compl, mem_union, mem_sdiff]
    by_cases hx : x ∈ U <;> by_cases hc : x ∈ C <;> simp [hx, hc]
  have h1 : #(G.interedges C Cᶜ) = #(G.interedges C Uᶜ) + #(G.interedges C (U \ C)) := by
    rw [hCc]; exact card_interedges_union_right G C Uᶜ (U \ C)
      (Finset.disjoint_left.mpr fun x hx h2 ↦ (mem_compl.mp hx) (sdiff_subset h2))
  have h2 : #(G.interedges (U \ C) (U \ C)ᶜ) =
      #(G.interedges (U \ C) Uᶜ) + #(G.interedges (U \ C) C) := by
    rw [hRc]; exact card_interedges_union_right G (U \ C) Uᶜ C
      (Finset.disjoint_left.mpr fun x hx h2 ↦ (mem_compl.mp hx) (hCU h2))
  have h3 : #(G.interedges U Uᶜ) = #(G.interedges C Uᶜ) + #(G.interedges (U \ C) Uᶜ) := by
    rw [← card_interedges_union_left G C (U \ C) Uᶜ disjoint_sdiff_self_right,
      union_sdiff_of_subset hCU]
  rw [clusterCost_def, stepCost, h1, h2, h3, card_interedges_comm G (U \ C) C]; push_cast; ring

private noncomputable def pairDelta {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : Finset V → ℝ) (C : Finset V) (v w : V) : ℝ :=
  (if G.Adj v w then (if (v ∈ C) ≠ (w ∈ C) then 1 else 0) else (if v ∈ C ∧ w ∈ C then 1 else 0)) -
    (if v ∈ C ∨ w ∈ C then pairBudget G z v w else 0)

private lemma pairDelta_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : Finset V → ℝ) (C : Finset V) (v w : V) :
    pairDelta G z C v w = pairDelta G z C w v := by
  simp only [pairDelta, G.adj_comm v w, ne_comm, and_comm, or_comm, pairBudget_symm G z v w]

private lemma two_mul_stepCost_sub_budget {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : Finset V → ℝ) {U C : Finset V} (hCU : C ⊆ U) :
    2 * (stepCost G U C - (pivotBudget G z U - pivotBudget G z (U \ C))) =
      ∑ v ∈ U, ∑ w ∈ U.erase v, pairDelta G z C v w := by
  have hcard : ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (A B : Finset V), A ⊆ U → B ⊆ U →
      (#(H.interedges A B) : ℝ) =
        ∑ v ∈ U, ∑ w ∈ U.erase v, if H.Adj v w ∧ v ∈ A ∧ w ∈ B then (1 : ℝ) else 0 := by
    intro H _ A B hAU hBU
    rw [SimpleGraph.interedges_def, card_eq_sum_ones, Nat.cast_sum, sum_filter, sum_product]
    trans ∑ v ∈ U, ∑ w ∈ U, if H.Adj v w ∧ v ∈ A ∧ w ∈ B then (1 : ℝ) else 0
    · rw [← sum_subset hAU (fun v _ hvA ↦ sum_eq_zero fun w _ ↦ by simp [hvA])]
      refine sum_congr rfl fun v hvA ↦ ?_
      rw [← sum_subset hBU (fun w _ hwB ↦ by simp [hwB])]
      exact sum_congr rfl fun w hwB ↦ by simp [hvA, hwB]
    · refine sum_congr rfl fun v hv ↦ ?_
      rw [← add_sum_erase _ _ hv, show (if H.Adj v v ∧ v ∈ A ∧ v ∈ B then (1 : ℝ) else 0) = 0 by
        simp, zero_add]
  have hpos : (#(G.interedges C (U \ C)) : ℝ) + (#(G.interedges (U \ C) C) : ℝ) =
      ∑ v ∈ U, ∑ w ∈ U.erase v,
        if G.Adj v w then (if (v ∈ C) ≠ (w ∈ C) then (1 : ℝ) else 0) else 0 := by
    rw [hcard G C (U \ C) hCU sdiff_subset, hcard G (U \ C) C sdiff_subset hCU, ← sum_add_distrib]
    refine sum_congr rfl fun v hv ↦ by
      rw [← sum_add_distrib]; refine sum_congr rfl fun w hw ↦ ?_
      have hwU := (mem_erase.mp hw).2
      by_cases ha : G.Adj v w <;> by_cases hvC : v ∈ C <;> by_cases hwC : w ∈ C <;>
        simp [ha, hvC, hwC, hv, hwU]
  have hneg : (#(Gᶜ.interedges C C) : ℝ) =
      ∑ v ∈ U, ∑ w ∈ U.erase v,
        if G.Adj v w then 0 else (if v ∈ C ∧ w ∈ C then (1 : ℝ) else 0) := by
    rw [hcard Gᶜ C C hCU hCU]
    refine sum_congr rfl fun v _ ↦ sum_congr rfl fun w hw ↦ ?_
    have hne : v ≠ w := (mem_erase.mp hw).1.symm
    by_cases ha : G.Adj v w <;> by_cases hvC : v ∈ C <;> by_cases hwC : w ∈ C <;>
      simp [SimpleGraph.compl_adj, hne, ha, hvC, hwC]
  have hbud : 2 * (pivotBudget G z U - pivotBudget G z (U \ C)) =
      ∑ v ∈ U, ∑ w ∈ U.erase v, if v ∈ C ∨ w ∈ C then pairBudget G z v w else 0 := by
    have hrem : ∑ v ∈ U \ C, ∑ w ∈ (U \ C).erase v, pairBudget G z v w =
        ∑ v ∈ U, ∑ w ∈ U.erase v, if ¬ (v ∈ C ∨ w ∈ C) then pairBudget G z v w else 0 := by
      refine (sum_congr rfl fun v hv ↦ ?_).trans (sum_subset sdiff_subset fun v hv hvs ↦ ?_)
      · have hvC : v ∉ C := (mem_sdiff.mp hv).2
        refine (sum_congr rfl fun w hw ↦ ?_).trans
          (sum_subset (erase_subset_erase v sdiff_subset) fun w hw hws ↦ ?_)
        · have hwC : w ∉ C := (mem_sdiff.mp (mem_erase.mp hw).2).2
          simp [hvC, hwC]
        · rcases mem_erase.mp hw with ⟨hne, hwU⟩
          have hwC : w ∈ C := by
            by_contra h; exact hws (mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨hwU, h⟩⟩)
          simp [hwC]
      · have hvC : v ∈ C := by by_contra h; exact hvs (mem_sdiff.mpr ⟨hv, h⟩)
        exact sum_eq_zero fun w _ ↦ by simp [hvC]
    rw [pivotBudget, pivotBudget, show 2 * ((1 / 2 : ℝ) * _ - (1 / 2 : ℝ) * _) =
      (∑ v ∈ U, ∑ w ∈ U.erase v, pairBudget G z v w) -
        ∑ v ∈ U \ C, ∑ w ∈ (U \ C).erase v, pairBudget G z v w by ring, hrem, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ ↦ by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun w _ ↦ by
        by_cases h : v ∈ C ∨ w ∈ C <;> simp [h]
  rw [mul_sub, hbud, stepCost, show 2 * ((#(G.interedges C (U \ C)) : ℝ) +
      (#(Gᶜ.interedges C C) : ℝ) / 2) =
    (#(G.interedges C (U \ C)) : ℝ) + (#(G.interedges (U \ C) C) : ℝ) +
      (#(Gᶜ.interedges C C) : ℝ) by rw [card_interedges_comm G (U \ C) C]; ring,
    hpos, hneg, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun v _ ↦ by
    rw [← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun w _ ↦ by
      unfold pairDelta; split_ifs <;> ring

private lemma sum_triple_erase_rot {V : Type*} [DecidableEq V] (U : Finset V) (f : V → V → V → ℝ) :
    ∑ u ∈ U, ∑ v ∈ U.erase u, ∑ w ∈ (U.erase u).erase v, f u v w =
      ∑ u ∈ U, ∑ v ∈ U.erase u, ∑ w ∈ (U.erase u).erase v, f v w u := by
  have hrew : ∀ g : V → V → V → ℝ,
      ∑ u ∈ U, ∑ v ∈ U.erase u, ∑ w ∈ (U.erase u).erase v, g u v w =
      ∑ t ∈ (U ×ˢ U ×ˢ U).filter (fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2),
        g t.1 t.2.1 t.2.2 := fun g ↦ by
    simp_rw [sum_filter, sum_product]
    refine sum_congr rfl fun u hu ↦ ?_
    rw [← add_sum_erase _ _ hu, show ∑ w ∈ U, (if u ≠ u ∧ u ≠ w ∧ u ≠ w then g u u w else 0) = 0 by
      simp, zero_add]
    refine sum_congr rfl fun v hv ↦ ?_
    have huv : u ≠ v := (mem_erase.mp hv).1.symm
    rw [← add_sum_erase _ _ hu, ite_eq_right_iff.mpr (by simp), zero_add,
      ← add_sum_erase _ _ (mem_erase.mpr ⟨huv.symm, (mem_erase.mp hv).2⟩),
      ite_eq_right_iff.mpr (by simp), zero_add]
    exact sum_congr rfl fun w hw ↦ by
      have hvw : v ≠ w := (mem_erase.mp hw).1.symm
      have huw : u ≠ w := (mem_erase.mp (mem_erase.mp hw).2).1.symm
      simp [huv, huw, hvw]
  rw [hrew f, hrew (fun u v w ↦ f v w u)]
  refine sum_nbij (fun t ↦ (t.2.2, t.1, t.2.1)) ?_ ?_ ?_ ?_
  · intro ⟨u, v, w⟩ h; simp only [mem_filter, mem_product] at h ⊢
    exact ⟨⟨h.1.2.2, h.1.1, h.1.2.1⟩, h.2.2.1.symm, h.2.2.2.symm, h.2.1⟩
  · intro ⟨u₁, v₁, w₁⟩ _ ⟨u₂, v₂, w₂⟩ _ h
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · intro ⟨a, b, c⟩ h; simp only [mem_coe, mem_filter, mem_product] at h
    exact ⟨(b, c, a), mem_coe.mpr (mem_filter.mpr
      ⟨mem_product.mpr ⟨h.1.2.1, mem_product.mpr ⟨h.1.2.2, h.1.1⟩⟩,
       h.2.2.2, h.2.1.symm, h.2.2.1.symm⟩), rfl⟩
  · intro ⟨u, v, w⟩ _; rfl

private lemma sum_pivotStepExpect_stepDelta_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {z : Finset V → ℝ} (hz : IsClusterLPFeasible z)
    (U : Finset V) :
    ∑ u ∈ U, pivotStepExpect G z U u (fun C ↦
        2 * (stepCost G U C - (pivotBudget G z U - pivotBudget G z (U \ C)))) ≤ 0 := by
  have hexp_u : ∀ u ∈ U, pivotStepExpect G z U u (fun C ↦
      2 * (stepCost G U C - (pivotBudget G z U - pivotBudget G z (U \ C)))) =
      2 * (∑ v ∈ U.erase u,
        ((if decide (G.Adj u v) then 1 - pivotProb (decide (G.Adj u v)) (lpSep z u v)
          else pivotProb (decide (G.Adj u v)) (lpSep z u v)) -
          pivotPairBudget (decide (G.Adj u v)) (lpSep z u v))) +
      ∑ v ∈ U.erase u, ∑ w ∈ (U.erase u).erase v,
        (let p₁ := pivotProb (decide (G.Adj u v)) (lpSep z u v)
         let p₂ := pivotProb (decide (G.Adj u w)) (lpSep z u w)
         let q := pivotJointProb (decide (G.Adj u v)) (decide (G.Adj u w))
           (lpSep z u v) (lpSep z u w) (lpTriJoin z u v w)
         (if decide (G.Adj v w) then p₁ + p₂ - 2 * q else q) -
           (p₁ + p₂ - q) * pivotPairBudget (decide (G.Adj v w)) (lpSep z v w)) := by
    intro u hu
    rw [pivotStepExpect_congr G z U u (g := fun C ↦ ∑ v ∈ U, ∑ w ∈ U.erase v, pairDelta G z C v w)
      fun S _ A hA ↦ two_mul_stepCost_sub_budget G z (pivotStepCluster_subset G z hu S
        ((mem_powerset.mp hA).trans (pivotIndSet_subset G z U u))),
      pivotStepExpect_sum]
    simp_rw [pivotStepExpect_sum]
    rw [← add_sum_erase _ _ hu]
    have hsplit2 : ∑ v ∈ U.erase u, ∑ w ∈ U.erase v,
          pivotStepExpect G z U u (fun C ↦ pairDelta G z C v w) =
        ∑ v ∈ U.erase u, pivotStepExpect G z U u (fun C ↦ pairDelta G z C u v) +
        ∑ v ∈ U.erase u, ∑ w ∈ (U.erase u).erase v,
          pivotStepExpect G z U u (fun C ↦ pairDelta G z C v w) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun v hv ↦ ?_
      have hu_ev : u ∈ U.erase v := mem_erase.mpr ⟨(mem_erase.mp hv).1.symm, hu⟩
      rw [← add_sum_erase _ _ hu_ev, erase_right_comm]
      exact congrArg (· + _) (pivotStepExpect_congr G z U u fun _ _ _ _ ↦ pairDelta_symm G z _ v u)
    rw [hsplit2, ← add_assoc, ← two_mul]
    refine congrArg₂ (· + ·) (congrArg (2 * ·) (sum_congr rfl fun v hv ↦ ?_))
      (sum_congr rfl fun v hv ↦ sum_congr rfl fun w hw ↦ ?_)
    · have hcongr : pivotStepExpect G z U u (fun C ↦ pairDelta G z C u v) =
          pivotStepExpect G z U u (fun C ↦
            (if G.Adj u v then 1 - (if v ∈ C then 1 else 0) else (if v ∈ C then 1 else 0)) -
              pairBudget G z u v) :=
        pivotStepExpect_congr G z U u fun S _ A _ ↦ by
          have huC : u ∈ pivotStepCluster G z U u S A := self_mem_pivotStepCluster G z U u S A
          unfold pairDelta
          by_cases ha : G.Adj u v <;> by_cases hvC : v ∈ pivotStepCluster G z U u S A <;>
            simp [huC, ha, hvC]
      rw [hcongr, pivotStepExpect_sub, pivotStepExpect_const G hz U u]
      by_cases ha : G.Adj u v
      · simp only [ha, decide_true, ↓reduceIte, pivotStepExpect_sub,
          pivotStepExpect_const G hz U u, pivotStepExpect_mem G hz U hv, pairBudget]
      · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte,
          pivotStepExpect_mem G hz U hv, pairBudget]
    · have hwU : w ∈ U.erase u := erase_subset v _ hw
      have hcongr : pivotStepExpect G z U u (fun C ↦ pairDelta G z C v w) =
          pivotStepExpect G z U u (fun C ↦
            (if G.Adj v w then
                (if v ∈ C then 1 else 0) + (if w ∈ C then 1 else 0) -
                  (if v ∈ C ∧ w ∈ C then 1 else 0) * 2
              else (if v ∈ C ∧ w ∈ C then 1 else 0)) -
            ((if v ∈ C then 1 else 0) + (if w ∈ C then 1 else 0) -
              (if v ∈ C ∧ w ∈ C then 1 else 0)) * pairBudget G z v w) :=
        pivotStepExpect_congr G z U u fun S _ A _ ↦ by
          unfold pairDelta
          by_cases ha : G.Adj v w <;> by_cases hvC : v ∈ pivotStepCluster G z U u S A <;>
            by_cases hwC : w ∈ pivotStepCluster G z U u S A <;> simp [ha, hvC, hwC]; ring
      rw [hcongr, pivotStepExpect_sub, pivotStepExpect_mul_const, pivotStepExpect_sub,
        pivotStepExpect_add, pivotStepExpect_mem G hz U hv, pivotStepExpect_mem G hz U hwU,
        pivotStepExpect_mem_and_mem G hz U hv hw]
      by_cases ha : G.Adj v w
      · simp only [ha, decide_true, ↓reduceIte, pivotStepExpect_sub, pivotStepExpect_add,
          pivotStepExpect_mul_const, pivotStepExpect_mem G hz U hv,
          pivotStepExpect_mem G hz U hwU, pivotStepExpect_mem_and_mem G hz U hv hw, pairBudget]
        ring
      · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte,
          pivotStepExpect_mem_and_mem G hz U hv hw, pairBudget]
  have hvar : 0 ≤ ∑ u ∈ U, 2 * (
      ∑ v ∈ U.erase u,
        (pivotVarWt (decide (G.Adj u v)) (lpSep z u v)) ^ 2 * (lpSep z u v * (1 - lpSep z u v)) +
      ∑ v ∈ U.erase u, ∑ w ∈ (U.erase u).erase v,
        pivotVarWt (decide (G.Adj u v)) (lpSep z u v) *
          pivotVarWt (decide (G.Adj u w)) (lpSep z u w) *
          (lpTriJoin z u v w - (1 - lpSep z u v) * (1 - lpSep z u w))) :=
    sum_nonneg fun u _ ↦ mul_nonneg (by norm_num) (pivot_variance_nonneg G hz U u)
  have h2 : ∑ u ∈ U, 2 * ∑ v ∈ U.erase u,
      ((if decide (G.Adj u v) then 1 - pivotProb (decide (G.Adj u v)) (lpSep z u v)
        else pivotProb (decide (G.Adj u v)) (lpSep z u v)) -
        pivotPairBudget (decide (G.Adj u v)) (lpSep z u v) +
        (pivotVarWt (decide (G.Adj u v)) (lpSep z u v)) ^ 2 *
          (lpSep z u v * (1 - lpSep z u v))) ≤ 0 :=
    sum_nonpos fun u _ ↦ mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (sum_nonpos fun v _ ↦ two_vertex_term_nonpos _ (lpSep_mem_Icc hz u v))
  let F : V → V → V → ℝ := fun u v w ↦
    pivotTriTerm pivotPairBudget (decide (G.Adj u v)) (decide (G.Adj u w)) (decide (G.Adj v w))
      (lpSep z u v) (lpSep z u w) (lpSep z v w) (lpTriJoin z u v w)
  have h3 : ∑ u ∈ U, ∑ v ∈ U.erase u, ∑ w ∈ (U.erase u).erase v, F u v w ≤ 0 := by
    have hrot1 := sum_triple_erase_rot U F
    have hrot2 := sum_triple_erase_rot U (fun u v w ↦ F v w u)
    have hsum3 : 3 * ∑ u ∈ U, ∑ v ∈ U.erase u, ∑ w ∈ (U.erase u).erase v, F u v w =
        ∑ u ∈ U, ∑ v ∈ U.erase u, ∑ w ∈ (U.erase u).erase v, (F u v w + F v w u + F w u v) := by
      simp_rw [sum_add_distrib]; linarith
    have hle : ∑ u ∈ U, ∑ v ∈ U.erase u, ∑ w ∈ (U.erase u).erase v,
        (F u v w + F v w u + F w u v) ≤ 0 := by
      refine sum_nonpos fun u _ ↦ sum_nonpos fun v _ ↦ sum_nonpos fun w _ ↦ ?_
      have htri : F u v w + F v w u + F w u v =
          triSum pivotPairBudget (decide (G.Adj u v)) (decide (G.Adj u w)) (decide (G.Adj v w))
            (lpSep z u v) (lpSep z u w) (lpSep z v w) (lpTriJoin z u v w) := by
        simp only [F, triSum_def, G.adj_comm v u, G.adj_comm w u, G.adj_comm w v,
          lpSep_symm z v u, lpSep_symm z w u, lpSep_symm z w v,
          lpTriJoin_rot z v w u, lpTriJoin_rot z w u v]
      rw [htri]
      exact triSum_nonpos _ _ _ (lpSep_mem_Icc hz u v) (lpSep_mem_Icc hz u w)
        (lpSep_mem_Icc hz v w) (lpTriJoin_le_one_sub hz u v w)
        (by rw [lpTriJoin_swap23]; exact lpTriJoin_le_one_sub hz u w v)
        (by rw [lpTriJoin_rot]; exact lpTriJoin_le_one_sub hz v w u)
        (one_sub_lpSep_sub_le_lpTriJoin hz u v w)
        (by rw [lpTriJoin_rot, lpTriJoin_swap23, lpSep_symm z u v]
            exact one_sub_lpSep_sub_le_lpTriJoin hz v u w)
        (by rw [lpTriJoin_rot, lpTriJoin_rot, lpSep_symm z u w, lpSep_symm z v w]
            exact one_sub_lpSep_sub_le_lpTriJoin hz w u v)
    linarith
  have hcombine : ∑ u ∈ U, pivotStepExpect G z U u (fun C ↦
      2 * (stepCost G U C - (pivotBudget G z U - pivotBudget G z (U \ C)))) +
      ∑ u ∈ U, 2 * (
        ∑ v ∈ U.erase u,
          (pivotVarWt (decide (G.Adj u v)) (lpSep z u v)) ^ 2 * (lpSep z u v * (1 - lpSep z u v)) +
        ∑ v ∈ U.erase u, ∑ w ∈ (U.erase u).erase v,
          pivotVarWt (decide (G.Adj u v)) (lpSep z u v) *
            pivotVarWt (decide (G.Adj u w)) (lpSep z u w) *
            (lpTriJoin z u v w - (1 - lpSep z u v) * (1 - lpSep z u w))) =
      (∑ u ∈ U, 2 * ∑ v ∈ U.erase u,
        ((if decide (G.Adj u v) then 1 - pivotProb (decide (G.Adj u v)) (lpSep z u v)
          else pivotProb (decide (G.Adj u v)) (lpSep z u v)) -
          pivotPairBudget (decide (G.Adj u v)) (lpSep z u v) +
          (pivotVarWt (decide (G.Adj u v)) (lpSep z u v)) ^ 2 *
            (lpSep z u v * (1 - lpSep z u v)))) +
      ∑ u ∈ U, ∑ v ∈ U.erase u, ∑ w ∈ (U.erase u).erase v, F u v w := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun u hu ↦ ?_
    have h1 : ∀ a b c d : ℝ, (2 * a + b) + (2 * c + d) = 2 * (a + c) + (b + d) := by intros; ring
    rw [hexp_u u hu, mul_add, h1]
    refine congrArg₂ (· + ·) (congrArg (2 * ·) (by rw [← sum_add_distrib])) ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun w _ ↦ by dsimp only [F]; rw [pivotTriTerm_def]; ring
  linarith

private lemma inducedPivotCost_le_pivotBudget {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {z : Finset V → ℝ} (hz : IsClusterLPFeasible z)
    (U : Finset V) : inducedPivotCost G z U ≤ pivotBudget G z U := by
  induction hn : #U using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    by_cases hU : U.Nonempty
    · have hcard_pos : (0 : ℝ) < (#U : ℝ) := Nat.cast_pos.mpr hU.card_pos
      have h1 : inducedPivotCost G z U = (1 / (#U : ℝ)) * ∑ u ∈ U, pivotStepExpect G z U u
          (fun C ↦ stepCost G U C + inducedPivotCost G z (U \ C)) := by
        rw [inducedPivotCost, pivotRoundingExpectedCost_eq_of_nonempty G z hU]
        have hconst : (#(G.interedges U Uᶜ) : ℝ) / 2 =
            (1 / (#U : ℝ)) * ∑ u ∈ U, pivotStepExpect G z U u
              (fun _ ↦ (#(G.interedges U Uᶜ) : ℝ) / 2) := by
          simp_rw [pivotStepExpect_const G hz U]
          rw [sum_const, nsmul_eq_mul]; field_simp [hcard_pos.ne']
        conv_lhs => rw [hconst]
        rw [← mul_sub, ← sum_sub_distrib]; congr 1
        refine sum_congr rfl fun u hu ↦ ?_
        rw [← pivotStepExpect_sub]
        exact pivotStepExpect_congr G z U u fun S _ A hA ↦ by
          have hsub := pivotStepCluster_subset G z hu S
            ((mem_powerset.mp hA).trans (pivotIndSet_subset G z U u))
          rw [inducedPivotCost, ← clusterCost_add_interedges_eq_stepCost G hsub]; ring
      have h2 : inducedPivotCost G z U ≤ (1 / (#U : ℝ)) * ∑ u ∈ U, pivotStepExpect G z U u
          (fun C ↦ stepCost G U C + pivotBudget G z (U \ C)) := by
        rw [h1]; refine mul_le_mul_of_nonneg_left (sum_le_sum fun u hu ↦
          pivotStepExpect_mono G hz U u fun S _ A _ ↦ add_le_add_right
            (ih _ (hn ▸ card_sdiff_pivotStepCluster_lt G z hu S A) _ rfl) _) (by positivity)
      have h3 : pivotBudget G z U = (1 / (#U : ℝ)) * ∑ u ∈ U, pivotStepExpect G z U u
          (fun _ ↦ pivotBudget G z U) := by
        simp_rw [pivotStepExpect_const G hz U]
        rw [sum_const, nsmul_eq_mul]; field_simp [hcard_pos.ne']
      have hstep := sum_pivotStepExpect_stepDelta_nonpos G hz U
      have hr : (1 / (#U : ℝ)) * ∑ u ∈ U, pivotStepExpect G z U u
          (fun C ↦ stepCost G U C + pivotBudget G z (U \ C)) - pivotBudget G z U =
          (1 / (2 * (#U : ℝ))) * ∑ u ∈ U, pivotStepExpect G z U u
            (fun C ↦ 2 * (stepCost G U C - (pivotBudget G z U - pivotBudget G z (U \ C)))) := by
        conv_lhs => rw [h3]
        rw [← mul_sub, ← sum_sub_distrib]
        have h2eq : ∀ u ∈ U,
            pivotStepExpect G z U u (fun C ↦ stepCost G U C + pivotBudget G z (U \ C)) -
            pivotStepExpect G z U u (fun _ ↦ pivotBudget G z U) =
            (1 / 2 : ℝ) * pivotStepExpect G z U u
              (fun C ↦ 2 * (stepCost G U C - (pivotBudget G z U - pivotBudget G z (U \ C)))) := by
          intro u _
          rw [← pivotStepExpect_sub, show (fun C ↦ 2 * (stepCost G U C -
              (pivotBudget G z U - pivotBudget G z (U \ C)))) =
            (fun C ↦ (stepCost G U C + pivotBudget G z (U \ C) - pivotBudget G z U) * 2) by
            ext; ring, pivotStepExpect_mul_const]; ring
        rw [sum_congr rfl h2eq, ← mul_sum]; ring
      have hnonpos : (1 / (2 * (#U : ℝ))) * ∑ u ∈ U, pivotStepExpect G z U u
          (fun C ↦ 2 * (stepCost G U C - (pivotBudget G z U - pivotBudget G z (U \ C)))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one (by linarith)) hstep
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hU, inducedPivotCost, pivotRoundingExpectedCost_empty,
        pivotBudget]
      simp [SimpleGraph.interedges_def]

/-- **Pivot-Based Rounding budget upper bound** (Cao, Cohen-Addad, Lee, Li, Newman, and Vogl,
STOC 2024): for every finite simple graph $G$ and every feasible Cluster LP solution $z$, the
expected correlation clustering cost of correlated Pivot-Based Rounding is at most the pairwise
charging budget $\frac{1}{2}\sum_{u \in V}\sum_{v \in N_G(u)} b^+(x_{uv}) +
\frac{1}{2}\sum_{u \in V}\sum_{v \in N_{G^c}(u)} b^-(x_{uv})$. -/
theorem pivotRoundingExpectedCost_le_budget {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {z : Finset V → ℝ} (hz : IsClusterLPFeasible z) :
    pivotRoundingExpectedCost G z Finset.univ ≤
      (1 / 2 : ℝ) * (∑ u : V, ∑ v ∈ G.neighborFinset u, pivotPosBudget (lpSep z u v) +
        ∑ u : V, ∑ v ∈ Gᶜ.neighborFinset u, pivotNegBudget (lpSep z u v)) := by
  have hpiv : pivotRoundingExpectedCost G z Finset.univ ≤ pivotBudget G z Finset.univ := by
    have h := inducedPivotCost_le_pivotBudget G hz Finset.univ
    have he : #(G.interedges Finset.univ (Finset.univ : Finset V)ᶜ) = 0 := by
      simp [SimpleGraph.interedges_def]
    rw [inducedPivotCost, he] at h; norm_num at h; exact h
  have hbud_eq : pivotBudget G z Finset.univ =
      (1 / 2 : ℝ) * (∑ u : V, ∑ v ∈ G.neighborFinset u, pivotPosBudget (lpSep z u v) +
        ∑ u : V, ∑ v ∈ Gᶜ.neighborFinset u, pivotNegBudget (lpSep z u v)) := by
    rw [pivotBudget, ← sum_add_distrib]; congr 1
    refine sum_congr rfl fun u _ ↦ ?_
    have hunion : (Finset.univ : Finset V).erase u = G.neighborFinset u ∪ Gᶜ.neighborFinset u := by
      ext v; simp only [mem_erase, mem_univ, and_true, mem_union, SimpleGraph.mem_neighborFinset,
        SimpleGraph.compl_adj]
      exact ⟨fun h ↦ (em (G.Adj u v)).imp_right (fun ha ↦ ⟨h.symm, ha⟩),
        fun h ↦ h.elim (fun ha ↦ (G.ne_of_adj ha).symm) fun h ↦ h.1.symm⟩
    have hdisj : Disjoint (G.neighborFinset u) (Gᶜ.neighborFinset u) :=
      Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj] at h1 h2
        exact h2.2 h1
    rw [hunion, sum_union hdisj]; congr 1
    · exact sum_congr rfl fun v hv ↦ by
        simp only [SimpleGraph.mem_neighborFinset] at hv
        simp only [pairBudget, hv, decide_true, pivotPairBudget_true]
    · exact sum_congr rfl fun v hv ↦ by
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj] at hv
        simp only [pairBudget, hv.2, decide_false, pivotPairBudget_false]
  exact hbud_eq ▸ hpiv

end PivotBudgetAnalysis

end PaperLib.Optimization.CorrelationClustering
