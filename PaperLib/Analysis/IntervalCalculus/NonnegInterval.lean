module

public import PaperLib.Analysis.IntervalCalculus.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hausdorff Metric Bridge and Nonnegative Compact Intervals

This module bridges the endpoint supremum metric on compact real intervals `NonemptyInterval ℝ` with
Mathlib's Hausdorff distance `Metric.hausdorffDist`, establishes metric completeness and
componentwise lattice laws on `NonemptyInterval ℝ`, and develops the metric, `ℝ≥0`-semimodule,
multiplicative, order-theoretic, and infinite-series API on `NonemptyInterval ℝ≥0`.

## Main declarations

* `NonemptyInterval.hausdorffDist_coe_eq_dist`, `NonemptyInterval.hausdorffDist_coe_zero`,
  `NonemptyInterval.dist_zero_left_of_nonneg`, `NonemptyInterval.norm_of_nonneg`,
  `NonemptyInterval.completeSpace`, `NonemptyInterval.compInf`, `NonemptyInterval.compSup`.
* `NonemptyInterval.toRealInterval`, `NonemptyInterval.metricSpaceNNReal`,
  `NonemptyInterval.completeSpaceNNReal`, `NonemptyInterval.instNormNNReal`,
  `NonemptyInterval.dist_nnreal_eq`, `NonemptyInterval.norm_nnreal_eq`,
  `NonemptyInterval.norm_nnreal_eq_dist_zero`, `NonemptyInterval.dist_nnreal_add_le`,
  `NonemptyInterval.dist_nnreal_sum_le`, `NonemptyInterval.tendsto_nnreal_iff_endpoints`,
  `NonemptyInterval.tendsto_nnreal_iff_coe_endpoints`.
* `NonemptyInterval.instSMulNNReal`, `NonemptyInterval.smul_nnreal_def`,
  `NonemptyInterval.instMulActionNNReal`, `NonemptyInterval.instDistribSMulNNReal`,
  `NonemptyInterval.instModuleNNReal`, `NonemptyInterval.add_smul_nnreal`,
  `NonemptyInterval.toRealInterval_mul`, `NonemptyInterval.norm_mul_nnreal`,
  `NonemptyInterval.dist_mul_nnreal_le`.
* `NonemptyInterval.compLeNNReal`, `NonemptyInterval.compInfNNReal`,
  `NonemptyInterval.compSupNNReal`, `NonemptyInterval.exists_compLeNNReal_and_not_le`,
  `NonemptyInterval.exists_le_and_not_compLeNNReal`,
  `NonemptyInterval.compLeNNReal_iff_le_of_fst_eq_zero`,
  `NonemptyInterval.compiInfNNReal`, `NonemptyInterval.compiSupNNReal`,
  `NonemptyInterval.compLiminfNNReal`.
* `NonemptyInterval.HasIntervalSum`, `NonemptyInterval.IntervalSummable`,
  `NonemptyInterval.intervalTsum`, `NonemptyInterval.hasIntervalSum_iff_endpoints`,
  `NonemptyInterval.hasIntervalSum_nat_iff_tendsto_range`,
  `NonemptyInterval.intervalSummable_iff_summable_snd`, `Equiv.hasIntervalSum_iff`,
  `NonemptyInterval.setOf_selection_hasSum_eq`.
-/

@[expose] public section

open Set Filter Topology
open scoped NNReal Pointwise

namespace NonemptyInterval

/-! ### Hausdorff distance bridge and completeness on `NonemptyInterval ℝ` -/

private lemma exists_mem_coe_dist_le (a b : NonemptyInterval ℝ) {x : ℝ} (hx : x ∈ a) :
    ∃ y ∈ (b : Set ℝ), dist x y ≤ dist a b := by
  refine ⟨max b.fst (min x b.snd), ⟨le_max_left _ _, max_le b.fst_le_snd (min_le_right _ _)⟩, ?_⟩
  rw [Real.dist_eq, dist_eq]
  rcases lt_or_ge x b.fst with hlt | hge
  · rw [min_eq_left (hlt.le.trans b.fst_le_snd), max_eq_left hlt.le, abs_of_neg (sub_neg.mpr hlt)]
    exact le_trans (le_trans (by linarith [hx.1]) (neg_le_abs _)) (le_max_left _ _)
  · rcases lt_or_ge b.snd x with hgt | hle
    · rw [min_eq_right hgt.le, max_eq_right b.fst_le_snd, abs_of_pos (sub_pos.mpr hgt)]
      exact le_trans (le_trans (by linarith [hx.2]) (le_abs_self _)) (le_max_right _ _)
    · rw [min_eq_left hle, max_eq_right hge, sub_self, abs_zero]
      exact le_max_of_le_left (abs_nonneg _)

private lemma fst_sub_le_hausdorffDist (a b : NonemptyInterval ℝ)
    (hfin : Metric.hausdorffEDist (a : Set ℝ) (b : Set ℝ) ≠ ⊤) :
    b.fst - a.fst ≤ Metric.hausdorffDist (a : Set ℝ) (b : Set ℝ) := by
  refine le_trans ((Metric.le_infDist b.coe_nonempty).mpr fun y hy ↦ ?_)
    (Metric.infDist_le_hausdorffDist_of_mem (left_mem_Icc.mpr a.fst_le_snd) hfin)
  rw [Real.dist_eq]; exact le_trans (by linarith [hy.1]) (neg_le_abs _)

private lemma snd_sub_le_hausdorffDist (a b : NonemptyInterval ℝ)
    (hfin : Metric.hausdorffEDist (a : Set ℝ) (b : Set ℝ) ≠ ⊤) :
    a.snd - b.snd ≤ Metric.hausdorffDist (a : Set ℝ) (b : Set ℝ) := by
  refine le_trans ((Metric.le_infDist b.coe_nonempty).mpr fun y hy ↦ ?_)
    (Metric.infDist_le_hausdorffDist_of_mem (right_mem_Icc.mpr a.fst_le_snd) hfin)
  rw [Real.dist_eq]; exact le_trans (by linarith [hy.2]) (le_abs_self _)

/-- The Hausdorff distance between coerced compact real intervals equals `dist a b`. -/
@[scoped simp]
theorem hausdorffDist_coe_eq_dist (a b : NonemptyInterval ℝ) :
    Metric.hausdorffDist (a : Set ℝ) (b : Set ℝ) = dist a b := by
  apply le_antisymm
  · refine Metric.hausdorffDist_le_of_mem_dist dist_nonneg
      (fun x hx ↦ exists_mem_coe_dist_le a b hx) (fun y hy ↦ ?_)
    rw [dist_comm a b]; exact exists_mem_coe_dist_le b a hy
  · have hfin : Metric.hausdorffEDist (a : Set ℝ) (b : Set ℝ) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded a.coe_nonempty b.coe_nonempty
        (Metric.isBounded_Icc a.fst a.snd) (Metric.isBounded_Icc b.fst b.snd)
    have hfin' : Metric.hausdorffEDist (b : Set ℝ) (a : Set ℝ) ≠ ⊤ := by
      rwa [Metric.hausdorffEDist_comm]
    rw [dist_eq]
    refine max_le (abs_sub_le_iff.mpr ⟨?_, fst_sub_le_hausdorffDist a b hfin⟩)
      (abs_sub_le_iff.mpr ⟨snd_sub_le_hausdorffDist a b hfin, ?_⟩)
    · rw [Metric.hausdorffDist_comm]; exact fst_sub_le_hausdorffDist b a hfin'
    · rw [Metric.hausdorffDist_comm]; exact snd_sub_le_hausdorffDist b a hfin'

/-- The Hausdorff distance from a compact real interval `a` to `{0}` equals `‖a‖`. -/
theorem hausdorffDist_coe_zero (a : NonemptyInterval ℝ) :
    Metric.hausdorffDist (a : Set ℝ) ({0} : Set ℝ) = ‖a‖ := by
  have h0 : ({0} : Set ℝ) = ((0 : NonemptyInterval ℝ) : Set ℝ) := by
    rw [coe_zero, Set.singleton_zero]
  rw [h0, hausdorffDist_coe_eq_dist, norm_eq_dist_zero]

/-- For compact intervals `[0, s]` and `[0, y]` anchored at `0`, `dist` reduces to `|s - y|`. -/
theorem dist_zero_left_of_nonneg {s y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) :
    dist (⟨(0, s), hs⟩ : NonemptyInterval ℝ) ⟨(0, y), hy⟩ = |s - y| := by
  simp [dist_eq]

/-- For any compact real interval `a` with `0 ≤ a.fst`, the interval norm `‖a‖` equals `a.snd`. -/
theorem norm_of_nonneg {a : NonemptyInterval ℝ} (ha : 0 ≤ a.fst) : ‖a‖ = a.snd := by
  rw [norm_eq, abs_of_nonneg ha, abs_of_nonneg (ha.trans a.fst_le_snd), max_eq_right a.fst_le_snd]

/-- Compact real intervals `NonemptyInterval ℝ` form a complete metric space under `dist`. -/
scoped instance completeSpace : CompleteSpace (NonemptyInterval ℝ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hfst : CauchySeq (fun n ↦ (u n).fst) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ (Metric.cauchySeq_iff.mp hu ε hε).imp
      fun N hN m hm n hn ↦ lt_of_le_of_lt (le_max_left _ _) (hN m hm n hn)
  have hsnd : CauchySeq (fun n ↦ (u n).snd) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ (Metric.cauchySeq_iff.mp hu ε hε).imp
      fun N hN m hm n hn ↦ lt_of_le_of_lt (le_max_right _ _) (hN m hm n hn)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hfst
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hsnd
  exact ⟨⟨(x, y), le_of_tendsto_of_tendsto hx hy
    (Eventually.of_forall fun n ↦ (u n).fst_le_snd)⟩, tendsto_iff_endpoints.mpr ⟨hx, hy⟩⟩

/-! ### Componentwise lattice operations on `NonemptyInterval ℝ` -/

/-- Componentwise infimum `[min a.fst b.fst, min a.snd b.snd]` of two compact real intervals. -/
def compInf (a b : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(min a.fst b.fst, min a.snd b.snd), min_le_min a.fst_le_snd b.fst_le_snd⟩

/-- Componentwise supremum `[max a.fst b.fst, max a.snd b.snd]` of two compact real intervals. -/
def compSup (a b : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(max a.fst b.fst, max a.snd b.snd), max_le_max a.fst_le_snd b.fst_le_snd⟩

theorem compInf_def (a b : NonemptyInterval ℝ) :
    compInf a b = ⟨(min a.fst b.fst, min a.snd b.snd), min_le_min a.fst_le_snd b.fst_le_snd⟩ :=
  rfl

theorem compSup_def (a b : NonemptyInterval ℝ) :
    compSup a b = ⟨(max a.fst b.fst, max a.snd b.snd), max_le_max a.fst_le_snd b.fst_le_snd⟩ :=
  rfl

@[simp, grind =] theorem fst_compInf (a b : NonemptyInterval ℝ) :
    (compInf a b).fst = min a.fst b.fst := rfl

@[simp, grind =] theorem snd_compInf (a b : NonemptyInterval ℝ) :
    (compInf a b).snd = min a.snd b.snd := rfl

@[simp, grind =] theorem fst_compSup (a b : NonemptyInterval ℝ) :
    (compSup a b).fst = max a.fst b.fst := rfl

@[simp, grind =] theorem snd_compSup (a b : NonemptyInterval ℝ) :
    (compSup a b).snd = max a.snd b.snd := rfl

/-- Commutativity of `compInf`. -/
theorem compInf_comm (a b : NonemptyInterval ℝ) : compInf a b = compInf b a := by
  ext <;> simp [min_comm]

@[simp, grind =] theorem compInf_idem (a : NonemptyInterval ℝ) : compInf a a = a := by ext <;> simp

/-- Commutativity of `compSup`. -/
theorem compSup_comm (a b : NonemptyInterval ℝ) : compSup a b = compSup b a := by
  ext <;> simp [max_comm]

@[simp, grind =] theorem compSup_idem (a : NonemptyInterval ℝ) : compSup a a = a := by ext <;> simp

/-- `compInf a b` is a lower bound for `a` under `compLe`. -/
theorem compInf_compLe_left (a b : NonemptyInterval ℝ) : compLe (compInf a b) a :=
  (compLe_def _ _).mpr ⟨min_le_left _ _, min_le_left _ _⟩

/-- `compInf a b` is a lower bound for `b` under `compLe`. -/
theorem compInf_compLe_right (a b : NonemptyInterval ℝ) : compLe (compInf a b) b :=
  (compLe_def _ _).mpr ⟨min_le_right _ _, min_le_right _ _⟩

@[simp, grind =] theorem compLe_compInf_iff {a b c : NonemptyInterval ℝ} :
    compLe c (compInf a b) ↔ compLe c a ∧ compLe c b := by
  simp only [compLe_def, fst_compInf, snd_compInf, le_min_iff]; tauto

/-- Greatest-lower-bound property of `compInf` with respect to `compLe`. -/
theorem compLe_compInf {a b c : NonemptyInterval ℝ} (ha : compLe c a) (hb : compLe c b) :
    compLe c (compInf a b) := compLe_compInf_iff.mpr ⟨ha, hb⟩

/-- `compSup a b` is an upper bound for `a` under `compLe`. -/
theorem compLe_compSup_left (a b : NonemptyInterval ℝ) : compLe a (compSup a b) :=
  (compLe_def _ _).mpr ⟨le_max_left _ _, le_max_left _ _⟩

/-- `compSup a b` is an upper bound for `b` under `compLe`. -/
theorem compLe_compSup_right (a b : NonemptyInterval ℝ) : compLe b (compSup a b) :=
  (compLe_def _ _).mpr ⟨le_max_right _ _, le_max_right _ _⟩

@[simp, grind =] theorem compSup_compLe_iff {a b c : NonemptyInterval ℝ} :
    compLe (compSup a b) c ↔ compLe a c ∧ compLe b c := by
  simp only [compLe_def, fst_compSup, snd_compSup, max_le_iff]; tauto

/-- Least-upper-bound property of `compSup` with respect to `compLe`. -/
theorem compSup_compLe {a b c : NonemptyInterval ℝ} (ha : compLe a c) (hb : compLe b c) :
    compLe (compSup a b) c := compSup_compLe_iff.mpr ⟨ha, hb⟩

/-! ### Embedding, metric, completeness, and norm on `NonemptyInterval ℝ≥0` -/

/-- Canonical inclusion of `a : NonemptyInterval ℝ≥0` into `NonemptyInterval ℝ`. -/
def toRealInterval (a : NonemptyInterval ℝ≥0) : NonemptyInterval ℝ :=
  ⟨((a.fst : ℝ), (a.snd : ℝ)), NNReal.coe_le_coe.mpr a.fst_le_snd⟩

theorem toRealInterval_def (a : NonemptyInterval ℝ≥0) :
    a.toRealInterval = ⟨((a.fst : ℝ), (a.snd : ℝ)), NNReal.coe_le_coe.mpr a.fst_le_snd⟩ := rfl

@[simp, grind =] theorem fst_toRealInterval (a : NonemptyInterval ℝ≥0) :
    a.toRealInterval.fst = (a.fst : ℝ) := rfl

@[simp, grind =] theorem snd_toRealInterval (a : NonemptyInterval ℝ≥0) :
    a.toRealInterval.snd = (a.snd : ℝ) := rfl

/-- `toRealInterval` is injective. -/
theorem toRealInterval_injective : Function.Injective toRealInterval := fun a b h ↦ by
  rw [NonemptyInterval.ext_iff, Prod.ext_iff] at h ⊢
  exact ⟨NNReal.coe_inj.mp h.1, NNReal.coe_inj.mp h.2⟩

@[simp] theorem toRealInterval_inj {a b : NonemptyInterval ℝ≥0} :
    a.toRealInterval = b.toRealInterval ↔ a = b := toRealInterval_injective.eq_iff

@[simp, grind =] theorem toRealInterval_zero :
    (0 : NonemptyInterval ℝ≥0).toRealInterval = 0 := by ext <;> simp

@[simp, grind =] theorem toRealInterval_pure (r : ℝ≥0) :
    (pure r : NonemptyInterval ℝ≥0).toRealInterval = pure (r : ℝ) := by ext <;> simp

@[simp, grind =] theorem toRealInterval_add (a b : NonemptyInterval ℝ≥0) :
    (a + b).toRealInterval = a.toRealInterval + b.toRealInterval := by ext <;> simp

@[simp, grind =] theorem toRealInterval_sum {ι : Type*} (s : Finset ι)
    (f : ι → NonemptyInterval ℝ≥0) :
    (∑ i ∈ s, f i).toRealInterval = ∑ i ∈ s, (f i).toRealInterval :=
  map_sum (⟨⟨toRealInterval, toRealInterval_zero⟩, toRealInterval_add⟩ :
    NonemptyInterval ℝ≥0 →+ NonemptyInterval ℝ) f s

@[scoped simp, scoped grind =] theorem fst_sum_nnreal {ι : Type*} (s : Finset ι)
    (f : ι → NonemptyInterval ℝ≥0) : (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst :=
  map_sum (⟨⟨fun a ↦ a.fst, rfl⟩, fun _ _ ↦ rfl⟩ : NonemptyInterval ℝ≥0 →+ ℝ≥0) f s

@[scoped simp, scoped grind =] theorem snd_sum_nnreal {ι : Type*} (s : Finset ι)
    (f : ι → NonemptyInterval ℝ≥0) : (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd :=
  map_sum (⟨⟨fun a ↦ a.snd, rfl⟩, fun _ _ ↦ rfl⟩ : NonemptyInterval ℝ≥0 →+ ℝ≥0) f s

/-- The Hausdorff-supremum metric on `NonemptyInterval ℝ≥0`, induced via `toRealInterval`. -/
scoped instance metricSpaceNNReal : MetricSpace (NonemptyInterval ℝ≥0) :=
  MetricSpace.induced toRealInterval toRealInterval_injective inferInstance

@[scoped simp, scoped grind =] theorem dist_toRealInterval (a b : NonemptyInterval ℝ≥0) :
    dist a.toRealInterval b.toRealInterval = dist a b := rfl

/-- Explicit endpoint formula for the Hausdorff-supremum distance on `NonemptyInterval ℝ≥0`. -/
theorem dist_nnreal_eq (a b : NonemptyInterval ℝ≥0) :
    dist a b = max |(a.fst : ℝ) - (b.fst : ℝ)| |(a.snd : ℝ) - (b.snd : ℝ)| := rfl

/-- Nonnegative compact intervals `NonemptyInterval ℝ≥0` form a complete metric space. -/
scoped instance completeSpaceNNReal : CompleteSpace (NonemptyInterval ℝ≥0) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (fun n ↦ (u n).toRealInterval) := by
    rw [Metric.cauchySeq_iff] at hu ⊢; exact hu
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hu'
  rcases tendsto_iff_endpoints.mp hb with ⟨hbfst, _⟩
  have hb1 : 0 ≤ b.fst := ge_of_tendsto hbfst (Eventually.of_forall fun n ↦ (u n).fst.coe_nonneg)
  let a : NonemptyInterval ℝ≥0 :=
    ⟨(⟨b.fst, hb1⟩, ⟨b.snd, hb1.trans b.fst_le_snd⟩), NNReal.coe_le_coe.mp b.fst_le_snd⟩
  have hab : a.toRealInterval = b := by ext <;> rfl
  refine ⟨a, ?_⟩
  rw [Metric.tendsto_nhds] at hb ⊢
  rwa [← hab] at hb

/-- The Hausdorff norm `‖a‖ = (a.snd : ℝ)` on `NonemptyInterval ℝ≥0`. -/
scoped instance instNormNNReal : Norm (NonemptyInterval ℝ≥0) := ⟨fun a ↦ (a.snd : ℝ)⟩

/-- Explicit right-endpoint formula for the norm on `NonemptyInterval ℝ≥0`. -/
theorem norm_nnreal_eq (a : NonemptyInterval ℝ≥0) : ‖a‖ = (a.snd : ℝ) := rfl

@[scoped simp, scoped grind =] theorem norm_toRealInterval (a : NonemptyInterval ℝ≥0) :
    ‖a.toRealInterval‖ = ‖a‖ := norm_of_nonneg a.fst.coe_nonneg

/-- On `NonemptyInterval ℝ≥0`, `‖a‖` equals the distance from `a` to `0`. -/
theorem norm_nnreal_eq_dist_zero (a : NonemptyInterval ℝ≥0) : ‖a‖ = dist a 0 := by
  rw [← norm_toRealInterval, norm_eq_dist_zero, ← toRealInterval_zero, dist_toRealInterval]

@[scoped simp] theorem norm_nnreal_zero : ‖(0 : NonemptyInterval ℝ≥0)‖ = 0 := NNReal.coe_zero

@[scoped simp] theorem norm_nnreal_eq_zero {a : NonemptyInterval ℝ≥0} : ‖a‖ = 0 ↔ a = 0 := by
  rw [norm_nnreal_eq_dist_zero, dist_eq_zero]

@[scoped simp, scoped grind =] theorem norm_nnreal_add (a b : NonemptyInterval ℝ≥0) :
    ‖a + b‖ = ‖a‖ + ‖b‖ :=
  NNReal.coe_add a.snd b.snd

/-- Subadditivity of `dist` under Minkowski addition in `NonemptyInterval ℝ≥0`. -/
theorem dist_nnreal_add_le (a₁ a₂ b₁ b₂ : NonemptyInterval ℝ≥0) :
    dist (a₁ + a₂) (b₁ + b₂) ≤ dist a₁ b₁ + dist a₂ b₂ := by
  simp only [dist_nnreal_eq, fst_add, snd_add, NNReal.coe_add]
  refine max_le ?_ ?_
  · rw [add_sub_add_comm]
    exact le_trans (abs_add_le _ _) (add_le_add (le_max_left _ _) (le_max_left _ _))
  · rw [add_sub_add_comm]
    exact le_trans (abs_add_le _ _) (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- Finite-sum subadditivity of `dist` in `NonemptyInterval ℝ≥0`. -/
theorem dist_nnreal_sum_le {ι : Type*} (s : Finset ι) (f g : ι → NonemptyInterval ℝ≥0) :
    dist (∑ i ∈ s, f i) (∑ i ∈ s, g i) ≤ ∑ i ∈ s, dist (f i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact le_trans (dist_nnreal_add_le _ _ _ _) (add_le_add le_rfl ih)

/-- Convergence in `NonemptyInterval ℝ≥0` iff both real-coerced endpoints converge. -/
theorem tendsto_nnreal_iff_coe_endpoints {α : Type*} {l : Filter α}
    {f : α → NonemptyInterval ℝ≥0} {a : NonemptyInterval ℝ≥0} :
    Tendsto f l (𝓝 a) ↔
      Tendsto (fun x ↦ ((f x).fst : ℝ)) l (𝓝 (a.fst : ℝ)) ∧
        Tendsto (fun x ↦ ((f x).snd : ℝ)) l (𝓝 (a.snd : ℝ)) := by
  refine Iff.trans ?_
    (tendsto_iff_endpoints (l := l) (f := fun x ↦ (f x).toRealInterval) (a := a.toRealInterval))
  simp only [Metric.tendsto_nhds, dist_toRealInterval]

/-- Convergence in `NonemptyInterval ℝ≥0` iff both `ℝ≥0` endpoints converge. -/
theorem tendsto_nnreal_iff_endpoints {α : Type*} {l : Filter α}
    {f : α → NonemptyInterval ℝ≥0} {a : NonemptyInterval ℝ≥0} :
    Tendsto f l (𝓝 a) ↔
      Tendsto (fun x ↦ (f x).fst) l (𝓝 a.fst) ∧ Tendsto (fun x ↦ (f x).snd) l (𝓝 a.snd) := by
  rw [tendsto_nnreal_iff_coe_endpoints, NNReal.tendsto_coe, NNReal.tendsto_coe]

/-! ### Scalar action and interval product on `NonemptyInterval ℝ≥0` -/

/-- Nonnegative scalar multiplication `c • a = [c * a.fst, c * a.snd]` on `NonemptyInterval ℝ≥0`. -/
scoped instance instSMulNNReal : SMul ℝ≥0 (NonemptyInterval ℝ≥0) :=
  ⟨fun c a ↦ ⟨(c * a.fst, c * a.snd), mul_le_mul_of_nonneg_left a.fst_le_snd zero_le⟩⟩

theorem smul_nnreal_def (c : ℝ≥0) (a : NonemptyInterval ℝ≥0) :
    c • a = ⟨(c * a.fst, c * a.snd), mul_le_mul_of_nonneg_left a.fst_le_snd zero_le⟩ := rfl

@[scoped simp, scoped grind =] theorem fst_smul_nnreal (c : ℝ≥0) (a : NonemptyInterval ℝ≥0) :
    (c • a).fst = c * a.fst := rfl

@[scoped simp, scoped grind =] theorem snd_smul_nnreal (c : ℝ≥0) (a : NonemptyInterval ℝ≥0) :
    (c • a).snd = c * a.snd := rfl

/-- Multiplicative `ℝ≥0`-action on `NonemptyInterval ℝ≥0`. -/
scoped instance instMulActionNNReal : MulAction ℝ≥0 (NonemptyInterval ℝ≥0) where
  one_smul a := by ext <;> simp
  mul_smul c₁ c₂ a := by ext <;> simp [mul_assoc]

/-- Distributive `ℝ≥0`-scalar multiplication over Minkowski addition on `NonemptyInterval ℝ≥0`. -/
scoped instance instDistribSMulNNReal : DistribSMul ℝ≥0 (NonemptyInterval ℝ≥0) where
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [mul_add]

/-- Exact scalar distributivity `(c₁ + c₂) • a = c₁ • a + c₂ • a` on `NonemptyInterval ℝ≥0`. -/
theorem add_smul_nnreal (c₁ c₂ : ℝ≥0) (a : NonemptyInterval ℝ≥0) :
    (c₁ + c₂) • a = c₁ • a + c₂ • a := by ext <;> simp [add_mul]

/-- Semimodule (`Module ℝ≥0`) structure on `NonemptyInterval ℝ≥0`. -/
scoped instance instModuleNNReal : Module ℝ≥0 (NonemptyInterval ℝ≥0) where
  one_smul := instMulActionNNReal.one_smul
  mul_smul := instMulActionNNReal.mul_smul
  smul_zero := instDistribSMulNNReal.smul_zero
  smul_add := instDistribSMulNNReal.smul_add
  add_smul := add_smul_nnreal
  zero_smul a := by ext <;> simp

@[scoped simp, scoped grind =] theorem toRealInterval_smul (c : ℝ≥0) (a : NonemptyInterval ℝ≥0) :
    (c • a).toRealInterval = (c : ℝ) • a.toRealInterval := by
  rw [smul_of_nonneg c.coe_nonneg]; ext <;> rfl

@[scoped simp, scoped grind =] theorem norm_smul_nnreal (c : ℝ≥0) (a : NonemptyInterval ℝ≥0) :
    ‖c • a‖ = (c : ℝ) * ‖a‖ := NNReal.coe_mul c a.snd

@[scoped simp, scoped grind =] theorem dist_smul_nnreal (c : ℝ≥0)
    (a b : NonemptyInterval ℝ≥0) :
    dist (c • a) (c • b) = (c : ℝ) * dist a b := by
  rw [← dist_toRealInterval, toRealInterval_smul, toRealInterval_smul, dist_smul,
    abs_of_nonneg c.coe_nonneg, dist_toRealInterval]

@[scoped simp, scoped grind =] theorem fst_mul_nnreal (a b : NonemptyInterval ℝ≥0) :
    (a * b).fst = a.fst * b.fst := rfl

@[scoped simp, scoped grind =] theorem snd_mul_nnreal (a b : NonemptyInterval ℝ≥0) :
    (a * b).snd = a.snd * b.snd := rfl

/-- `toRealInterval` preserves interval multiplication. -/
@[simp, grind =] theorem toRealInterval_mul (a b : NonemptyInterval ℝ≥0) :
    (a * b).toRealInterval = a.toRealInterval * b.toRealInterval := by
  have hab : (a.fst : ℝ) ≤ a.snd := NNReal.coe_le_coe.mpr a.fst_le_snd
  have hbb : (b.fst : ℝ) ≤ b.snd := NNReal.coe_le_coe.mpr b.fst_le_snd
  ext
  · rw [fst_toRealInterval, fst_mul_nnreal, NNReal.coe_mul, fst_mul_eq]
    refine (le_min (le_min le_rfl (mul_le_mul_of_nonneg_left hbb a.fst.coe_nonneg))
      (le_min (mul_le_mul_of_nonneg_right hab b.fst.coe_nonneg)
        (mul_le_mul hab hbb b.fst.coe_nonneg a.snd.coe_nonneg))).antisymm ?_
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  · rw [snd_toRealInterval, snd_mul_nnreal, NNReal.coe_mul, snd_mul_eq]
    refine le_antisymm (le_trans (le_max_right _ _) (le_max_right _ _)) ?_
    exact max_le (max_le (mul_le_mul hab hbb b.fst.coe_nonneg a.snd.coe_nonneg)
      (mul_le_mul_of_nonneg_right hab b.snd.coe_nonneg))
      (max_le (mul_le_mul_of_nonneg_left hbb a.snd.coe_nonneg) le_rfl)

/-- Multiplicativity of the Hausdorff norm under interval multiplication on
`NonemptyInterval ℝ≥0`. -/
@[scoped simp, scoped grind =] theorem norm_mul_nnreal (a b : NonemptyInterval ℝ≥0) :
    ‖a * b‖ = ‖a‖ * ‖b‖ :=
  NNReal.coe_mul a.snd b.snd

private lemma abs_mul_sub_mul_le {x₁ x₂ y₁ y₂ M₁ M₂ d₁ d₂ : ℝ}
    (hx1 : 0 ≤ x₁) (hy2 : 0 ≤ y₂) (hM1 : x₁ ≤ M₁) (hM2 : y₂ ≤ M₂)
    (hM10 : 0 ≤ M₁) (hM20 : 0 ≤ M₂) (hd1 : |x₁ - x₂| ≤ d₁) (hd2 : |y₁ - y₂| ≤ d₂) :
    |x₁ * y₁ - x₂ * y₂| ≤ M₁ * d₂ + M₂ * d₁ := by
  calc |x₁ * y₁ - x₂ * y₂|
      = |x₁ * (y₁ - y₂) + y₂ * (x₁ - x₂)| := by ring_nf
    _ ≤ |x₁ * (y₁ - y₂)| + |y₂ * (x₁ - x₂)| := abs_add_le _ _
    _ = x₁ * |y₁ - y₂| + y₂ * |x₁ - x₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hx1, abs_of_nonneg hy2]
    _ ≤ M₁ * d₂ + M₂ * d₁ :=
        add_le_add (mul_le_mul hM1 hd2 (abs_nonneg _) hM10)
          (mul_le_mul hM2 hd1 (abs_nonneg _) hM20)

/-- Bilinear Lipschitz estimate for interval multiplication in `NonemptyInterval ℝ≥0`. -/
theorem dist_mul_nnreal_le (a₁ a₂ b₁ b₂ : NonemptyInterval ℝ≥0) :
    dist (a₁ * b₁) (a₂ * b₂) ≤ ‖a₁‖ * dist b₁ b₂ + ‖b₂‖ * dist a₁ a₂ := by
  simp only [dist_nnreal_eq, fst_mul_nnreal, snd_mul_nnreal, NNReal.coe_mul, norm_nnreal_eq]
  refine max_le
    (abs_mul_sub_mul_le a₁.fst.coe_nonneg b₂.fst.coe_nonneg
      (NNReal.coe_le_coe.mpr a₁.fst_le_snd) (NNReal.coe_le_coe.mpr b₂.fst_le_snd)
      a₁.snd.coe_nonneg b₂.snd.coe_nonneg (le_max_left _ _) (le_max_left _ _))
    (abs_mul_sub_mul_le a₁.snd.coe_nonneg b₂.snd.coe_nonneg le_rfl le_rfl
      a₁.snd.coe_nonneg b₂.snd.coe_nonneg (le_max_right _ _) (le_max_right _ _))

/-! ### Orderings and sequential extrema on `NonemptyInterval ℝ≥0` -/

/-- Weak componentwise ordering (`⪯`) on `NonemptyInterval ℝ≥0`: `a.fst ≤ b.fst ∧ a.snd ≤ b.snd`. -/
def compLeNNReal (a b : NonemptyInterval ℝ≥0) : Prop := a.fst ≤ b.fst ∧ a.snd ≤ b.snd

theorem compLeNNReal_def (a b : NonemptyInterval ℝ≥0) :
    compLeNNReal a b ↔ a.fst ≤ b.fst ∧ a.snd ≤ b.snd := Iff.rfl

@[simp, grind =] theorem compLe_toRealInterval_iff {a b : NonemptyInterval ℝ≥0} :
    compLe a.toRealInterval b.toRealInterval ↔ compLeNNReal a b := by
  simp [compLe_def, compLeNNReal_def]

@[simp] theorem compLeNNReal_refl (a : NonemptyInterval ℝ≥0) : compLeNNReal a a := ⟨le_rfl, le_rfl⟩

/-- Transitivity of `compLeNNReal`. -/
theorem compLeNNReal_trans {a b c : NonemptyInterval ℝ≥0}
    (hab : compLeNNReal a b) (hbc : compLeNNReal b c) : compLeNNReal a c :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

/-- Antisymmetry of `compLeNNReal`. -/
theorem compLeNNReal_antisymm {a b : NonemptyInterval ℝ≥0}
    (hab : compLeNNReal a b) (hba : compLeNNReal b a) : a = b := by
  ext <;> [exact le_antisymm hab.1 hba.1; exact le_antisymm hab.2 hba.2]

/-- Monotonicity of Minkowski addition with respect to `compLeNNReal`. -/
theorem compLeNNReal_add {a₁ b₁ a₂ b₂ : NonemptyInterval ℝ≥0}
    (h₁ : compLeNNReal a₁ b₁) (h₂ : compLeNNReal a₂ b₂) : compLeNNReal (a₁ + a₂) (b₁ + b₂) :=
  ⟨add_le_add h₁.1 h₂.1, add_le_add h₁.2 h₂.2⟩

/-- Monotonicity of scalar multiplication with respect to `compLeNNReal`. -/
theorem compLeNNReal_smul (c : ℝ≥0) {a b : NonemptyInterval ℝ≥0} (h : compLeNNReal a b) :
    compLeNNReal (c • a) (c • b) :=
  ⟨mul_le_mul_of_nonneg_left h.1 zero_le, mul_le_mul_of_nonneg_left h.2 zero_le⟩

/-- Monotonicity of interval multiplication with respect to `compLeNNReal`. -/
theorem compLeNNReal_mul {a₁ b₁ a₂ b₂ : NonemptyInterval ℝ≥0}
    (h₁ : compLeNNReal a₁ b₁) (h₂ : compLeNNReal a₂ b₂) : compLeNNReal (a₁ * a₂) (b₁ * b₂) :=
  ⟨mul_le_mul' h₁.1 h₂.1, mul_le_mul' h₁.2 h₂.2⟩

/-- Componentwise infimum `[min a.fst b.fst, min a.snd b.snd]` on `NonemptyInterval ℝ≥0`. -/
def compInfNNReal (a b : NonemptyInterval ℝ≥0) : NonemptyInterval ℝ≥0 :=
  ⟨(min a.fst b.fst, min a.snd b.snd), min_le_min a.fst_le_snd b.fst_le_snd⟩

/-- Componentwise supremum `[max a.fst b.fst, max a.snd b.snd]` on `NonemptyInterval ℝ≥0`. -/
def compSupNNReal (a b : NonemptyInterval ℝ≥0) : NonemptyInterval ℝ≥0 :=
  ⟨(max a.fst b.fst, max a.snd b.snd), max_le_max a.fst_le_snd b.fst_le_snd⟩

theorem compInfNNReal_def (a b : NonemptyInterval ℝ≥0) :
    compInfNNReal a b =
      ⟨(min a.fst b.fst, min a.snd b.snd), min_le_min a.fst_le_snd b.fst_le_snd⟩ := rfl

theorem compSupNNReal_def (a b : NonemptyInterval ℝ≥0) :
    compSupNNReal a b =
      ⟨(max a.fst b.fst, max a.snd b.snd), max_le_max a.fst_le_snd b.fst_le_snd⟩ := rfl

@[simp, grind =] theorem fst_compInfNNReal (a b : NonemptyInterval ℝ≥0) :
    (compInfNNReal a b).fst = min a.fst b.fst := rfl

@[simp, grind =] theorem snd_compInfNNReal (a b : NonemptyInterval ℝ≥0) :
    (compInfNNReal a b).snd = min a.snd b.snd := rfl

@[simp, grind =] theorem fst_compSupNNReal (a b : NonemptyInterval ℝ≥0) :
    (compSupNNReal a b).fst = max a.fst b.fst := rfl

@[simp, grind =] theorem snd_compSupNNReal (a b : NonemptyInterval ℝ≥0) :
    (compSupNNReal a b).snd = max a.snd b.snd := rfl

@[simp, grind =] theorem toRealInterval_compInfNNReal (a b : NonemptyInterval ℝ≥0) :
    (compInfNNReal a b).toRealInterval = compInf a.toRealInterval b.toRealInterval := by
  ext <;> simp

@[simp, grind =] theorem toRealInterval_compSupNNReal (a b : NonemptyInterval ℝ≥0) :
    (compSupNNReal a b).toRealInterval = compSup a.toRealInterval b.toRealInterval := by
  ext <;> simp

/-- `compInfNNReal a b` is a lower bound for `a` under `compLeNNReal`. -/
theorem compInfNNReal_compLeNNReal_left (a b : NonemptyInterval ℝ≥0) :
    compLeNNReal (compInfNNReal a b) a := ⟨min_le_left _ _, min_le_left _ _⟩

/-- `compInfNNReal a b` is a lower bound for `b` under `compLeNNReal`. -/
theorem compInfNNReal_compLeNNReal_right (a b : NonemptyInterval ℝ≥0) :
    compLeNNReal (compInfNNReal a b) b := ⟨min_le_right _ _, min_le_right _ _⟩

@[simp, grind =] theorem compLeNNReal_compInfNNReal_iff {a b c : NonemptyInterval ℝ≥0} :
    compLeNNReal c (compInfNNReal a b) ↔ compLeNNReal c a ∧ compLeNNReal c b := by
  simp only [compLeNNReal_def, fst_compInfNNReal, snd_compInfNNReal, le_min_iff]; tauto

/-- `compSupNNReal a b` is an upper bound for `a` under `compLeNNReal`. -/
theorem compLeNNReal_compSupNNReal_left (a b : NonemptyInterval ℝ≥0) :
    compLeNNReal a (compSupNNReal a b) := ⟨le_max_left _ _, le_max_left _ _⟩

/-- `compSupNNReal a b` is an upper bound for `b` under `compLeNNReal`. -/
theorem compLeNNReal_compSupNNReal_right (a b : NonemptyInterval ℝ≥0) :
    compLeNNReal b (compSupNNReal a b) := ⟨le_max_right _ _, le_max_right _ _⟩

@[simp, grind =] theorem compSupNNReal_compLeNNReal_iff {a b c : NonemptyInterval ℝ≥0} :
    compLeNNReal (compSupNNReal a b) c ↔ compLeNNReal a c ∧ compLeNNReal b c := by
  simp only [compLeNNReal_def, fst_compSupNNReal, snd_compSupNNReal, max_le_iff]; tauto

/-- Separating witness: `compLeNNReal` does not imply subset inclusion `≤` (`[0, 1] ⪯ [1, 2]`). -/
theorem exists_compLeNNReal_and_not_le :
    ∃ a b : NonemptyInterval ℝ≥0, compLeNNReal a b ∧ ¬ (a ≤ b) := by
  refine ⟨⟨(0, 1), zero_le_one⟩, ⟨(1, 2), by norm_num⟩, ⟨zero_le_one, by norm_num⟩, ?_⟩
  rw [le_def]; norm_num

/-- Separating witness: subset inclusion `≤` does not imply `compLeNNReal` (`[1, 2] ⊆ [0, 2]`). -/
theorem exists_le_and_not_compLeNNReal :
    ∃ a b : NonemptyInterval ℝ≥0, a ≤ b ∧ ¬ compLeNNReal a b := by
  refine ⟨⟨(1, 2), by norm_num⟩, ⟨(0, 2), by norm_num⟩, ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [compLeNNReal_def]; norm_num

/-- On intervals `[0, s]` anchored at `0`, `compLeNNReal` coincides with subset inclusion `≤`. -/
theorem compLeNNReal_iff_le_of_fst_eq_zero {a b : NonemptyInterval ℝ≥0}
    (ha : a.fst = 0) (hb : b.fst = 0) : compLeNNReal a b ↔ a ≤ b := by
  simp [compLeNNReal_def, le_def, ha, hb]

/-- Componentwise sequential infimum `[⨅ n, (u n).fst, ⨅ n, (u n).snd]` on
`NonemptyInterval ℝ≥0`. -/
noncomputable def compiInfNNReal (u : ℕ → NonemptyInterval ℝ≥0) : NonemptyInterval ℝ≥0 :=
  ⟨(⨅ n, (u n).fst, ⨅ n, (u n).snd), ciInf_mono (OrderBot.bddBelow _) fun n ↦ (u n).fst_le_snd⟩

theorem compiInfNNReal_def (u : ℕ → NonemptyInterval ℝ≥0) :
    compiInfNNReal u =
      ⟨(⨅ n, (u n).fst, ⨅ n, (u n).snd),
        ciInf_mono (OrderBot.bddBelow _) fun n ↦ (u n).fst_le_snd⟩ := rfl

@[simp, grind =] theorem fst_compiInfNNReal (u : ℕ → NonemptyInterval ℝ≥0) :
    (compiInfNNReal u).fst = ⨅ n, (u n).fst := rfl

@[simp, grind =] theorem snd_compiInfNNReal (u : ℕ → NonemptyInterval ℝ≥0) :
    (compiInfNNReal u).snd = ⨅ n, (u n).snd := rfl

/-- `compiInfNNReal u` is a componentwise lower bound for every term `u n`. -/
theorem compiInfNNReal_compLeNNReal (u : ℕ → NonemptyInterval ℝ≥0) (n : ℕ) :
    compLeNNReal (compiInfNNReal u) (u n) :=
  ⟨ciInf_le (OrderBot.bddBelow _) n, ciInf_le (OrderBot.bddBelow _) n⟩

/-- Greatest-lower-bound property of `compiInfNNReal` with respect to `compLeNNReal`. -/
theorem compLeNNReal_compiInfNNReal {a : NonemptyInterval ℝ≥0} {u : ℕ → NonemptyInterval ℝ≥0}
    (h : ∀ n, compLeNNReal a (u n)) : compLeNNReal a (compiInfNNReal u) :=
  ⟨le_ciInf fun n ↦ (h n).1, le_ciInf fun n ↦ (h n).2⟩

private lemma bddAbove_fst_of_bddAbove_snd {u : ℕ → NonemptyInterval ℝ≥0}
    (hu : BddAbove (Set.range fun n ↦ (u n).snd)) : BddAbove (Set.range fun n ↦ (u n).fst) := by
  rcases hu with ⟨M, hM⟩
  exact ⟨M, by rintro _ ⟨n, rfl⟩; exact (u n).fst_le_snd.trans (hM ⟨n, rfl⟩)⟩

/-- Componentwise sequential supremum `[⨆ n, (u n).fst, ⨆ n, (u n).snd]` of a bounded sequence in
`NonemptyInterval ℝ≥0`. -/
noncomputable def compiSupNNReal (u : ℕ → NonemptyInterval ℝ≥0)
    (hu : BddAbove (Set.range fun n ↦ (u n).snd)) : NonemptyInterval ℝ≥0 :=
  ⟨(⨆ n, (u n).fst, ⨆ n, (u n).snd), ciSup_mono hu fun n ↦ (u n).fst_le_snd⟩

theorem compiSupNNReal_def (u : ℕ → NonemptyInterval ℝ≥0)
    (hu : BddAbove (Set.range fun n ↦ (u n).snd)) :
    compiSupNNReal u hu =
      ⟨(⨆ n, (u n).fst, ⨆ n, (u n).snd), ciSup_mono hu fun n ↦ (u n).fst_le_snd⟩ := rfl

@[simp, grind =] theorem fst_compiSupNNReal (u : ℕ → NonemptyInterval ℝ≥0)
    (hu : BddAbove (Set.range fun n ↦ (u n).snd)) : (compiSupNNReal u hu).fst = ⨆ n, (u n).fst :=
  rfl

@[simp, grind =] theorem snd_compiSupNNReal (u : ℕ → NonemptyInterval ℝ≥0)
    (hu : BddAbove (Set.range fun n ↦ (u n).snd)) : (compiSupNNReal u hu).snd = ⨆ n, (u n).snd :=
  rfl

/-- `compiSupNNReal u hu` is a componentwise upper bound for every term `u n`. -/
theorem compLeNNReal_compiSupNNReal (u : ℕ → NonemptyInterval ℝ≥0)
    (hu : BddAbove (Set.range fun n ↦ (u n).snd)) (n : ℕ) :
    compLeNNReal (u n) (compiSupNNReal u hu) :=
  ⟨le_ciSup (bddAbove_fst_of_bddAbove_snd hu) n, le_ciSup hu n⟩

/-- Least-upper-bound property of `compiSupNNReal` with respect to `compLeNNReal`. -/
theorem compiSupNNReal_compLeNNReal {a : NonemptyInterval ℝ≥0} {u : ℕ → NonemptyInterval ℝ≥0}
    (hu : BddAbove (Set.range fun n ↦ (u n).snd)) (h : ∀ n, compLeNNReal (u n) a) :
    compLeNNReal (compiSupNNReal u hu) a :=
  ⟨ciSup_le fun n ↦ (h n).1, ciSup_le fun n ↦ (h n).2⟩

/-- For right-endpoint-bounded `u`, `liminf (u n).fst ≤ liminf (u n).snd`. -/
theorem liminf_fst_le_liminf_snd_nnreal {u : ℕ → NonemptyInterval ℝ≥0}
    (hu : BddAbove (Set.range fun n ↦ (u n).snd)) :
    Filter.liminf (fun n ↦ (u n).fst) atTop ≤ Filter.liminf (fun n ↦ (u n).snd) atTop := by
  rcases hu with ⟨M, hM⟩
  rw [Filter.liminf_eq, Filter.liminf_eq]
  refine csSup_le_csSup ⟨M, fun a ha ↦ ?_⟩ ⟨0, Eventually.of_forall fun _ ↦ zero_le⟩
    fun a ha ↦ ha.mono fun n hn ↦ hn.trans (u n).fst_le_snd
  obtain ⟨n, hn⟩ := ha.exists
  exact hn.trans (hM ⟨n, rfl⟩)

/-- Componentwise sequential limit inferior `[liminf (u n).fst, liminf (u n).snd]` of a bounded
sequence in `NonemptyInterval ℝ≥0`. -/
noncomputable def compLiminfNNReal (u : ℕ → NonemptyInterval ℝ≥0)
    (hu : BddAbove (Set.range fun n ↦ (u n).snd)) : NonemptyInterval ℝ≥0 :=
  ⟨(Filter.liminf (fun n ↦ (u n).fst) atTop, Filter.liminf (fun n ↦ (u n).snd) atTop),
    liminf_fst_le_liminf_snd_nnreal hu⟩

theorem compLiminfNNReal_def (u : ℕ → NonemptyInterval ℝ≥0)
    (hu : BddAbove (Set.range fun n ↦ (u n).snd)) :
    compLiminfNNReal u hu =
      ⟨(Filter.liminf (fun n ↦ (u n).fst) atTop, Filter.liminf (fun n ↦ (u n).snd) atTop),
        liminf_fst_le_liminf_snd_nnreal hu⟩ := rfl

@[simp, grind =] theorem fst_compLiminfNNReal (u : ℕ → NonemptyInterval ℝ≥0)
    (hu : BddAbove (Set.range fun n ↦ (u n).snd)) :
    (compLiminfNNReal u hu).fst = Filter.liminf (fun n ↦ (u n).fst) atTop := rfl

@[simp, grind =] theorem snd_compLiminfNNReal (u : ℕ → NonemptyInterval ℝ≥0)
    (hu : BddAbove (Set.range fun n ↦ (u n).snd)) :
    (compLiminfNNReal u hu).snd = Filter.liminf (fun n ↦ (u n).snd) atTop := rfl

/-! ### Infinite series in `NonemptyInterval ℝ≥0` -/

section Series

variable {ι κ : Type*}

/-- Unconditional convergence of `f : ι → NonemptyInterval ℝ≥0` to `s` along finite partial sums. -/
def HasIntervalSum (f : ι → NonemptyInterval ℝ≥0) (s : NonemptyInterval ℝ≥0) : Prop :=
  Filter.Tendsto (fun F : Finset ι ↦ ∑ i ∈ F, f i) Filter.atTop (𝓝 s)

/-- Summability of `f : ι → NonemptyInterval ℝ≥0` in the Hausdorff-supremum metric. -/
def IntervalSummable (f : ι → NonemptyInterval ℝ≥0) : Prop := ∃ s, HasIntervalSum f s

/-- The infinite Minkowski sum of `f : ι → NonemptyInterval ℝ≥0`, or `0` if not summable. -/
noncomputable def intervalTsum (f : ι → NonemptyInterval ℝ≥0) : NonemptyInterval ℝ≥0 := by
  classical
  exact if h : IntervalSummable f then h.choose else 0

theorem hasIntervalSum_def (f : ι → NonemptyInterval ℝ≥0) (s : NonemptyInterval ℝ≥0) :
    HasIntervalSum f s ↔
      Filter.Tendsto (fun F : Finset ι ↦ ∑ i ∈ F, f i) Filter.atTop (𝓝 s) := Iff.rfl

theorem intervalSummable_def (f : ι → NonemptyInterval ℝ≥0) :
    IntervalSummable f ↔ ∃ s, HasIntervalSum f s := Iff.rfl

/-- Uniqueness of limits for `HasIntervalSum`. -/
theorem HasIntervalSum.unique {f : ι → NonemptyInterval ℝ≥0} {s₁ s₂ : NonemptyInterval ℝ≥0}
    (h₁ : HasIntervalSum f s₁) (h₂ : HasIntervalSum f s₂) : s₁ = s₂ := tendsto_nhds_unique h₁ h₂

/-- `HasIntervalSum f s` witnesses `IntervalSummable f`. -/
theorem HasIntervalSum.intervalSummable {f : ι → NonemptyInterval ℝ≥0} {s : NonemptyInterval ℝ≥0}
    (h : HasIntervalSum f s) : IntervalSummable f := ⟨s, h⟩

/-- If `f` is `IntervalSummable`, then `f` has interval sum `intervalTsum f`. -/
theorem IntervalSummable.hasIntervalSum {f : ι → NonemptyInterval ℝ≥0}
    (h : IntervalSummable f) : HasIntervalSum f (intervalTsum f) := by
  unfold intervalTsum; split_ifs; exact h.choose_spec

/-- If `HasIntervalSum f s`, then `intervalTsum f = s`. -/
theorem HasIntervalSum.intervalTsum_eq {f : ι → NonemptyInterval ℝ≥0} {s : NonemptyInterval ℝ≥0}
    (h : HasIntervalSum f s) : intervalTsum f = s := h.intervalSummable.hasIntervalSum.unique h

/-- If `f` is not `IntervalSummable`, then `intervalTsum f = 0`. -/
theorem intervalTsum_eq_zero_of_not_intervalSummable {f : ι → NonemptyInterval ℝ≥0}
    (h : ¬ IntervalSummable f) : intervalTsum f = 0 := by unfold intervalTsum; split_ifs; rfl

@[simp] theorem hasIntervalSum_zero : HasIntervalSum (fun _ : ι ↦ (0 : NonemptyInterval ℝ≥0)) 0 :=
  by simp [HasIntervalSum]

@[simp, grind =] theorem intervalTsum_zero :
    intervalTsum (fun _ : ι ↦ (0 : NonemptyInterval ℝ≥0)) = 0 := hasIntervalSum_zero.intervalTsum_eq

/-- Endpoint characterization of `HasIntervalSum` via `HasSum` of the real-coerced endpoints. -/
theorem hasIntervalSum_iff_endpoints {f : ι → NonemptyInterval ℝ≥0} {s : NonemptyInterval ℝ≥0} :
    HasIntervalSum f s ↔
      HasSum (fun i ↦ ((f i).fst : ℝ)) (s.fst : ℝ) ∧
        HasSum (fun i ↦ ((f i).snd : ℝ)) (s.snd : ℝ) := by
  rw [hasIntervalSum_def, tendsto_nnreal_iff_coe_endpoints]; simp [HasSum]

/-- Endpoint characterization of `HasIntervalSum` via `HasSum` in `ℝ≥0`. -/
theorem hasIntervalSum_iff_endpoints_nnreal {f : ι → NonemptyInterval ℝ≥0}
    {s : NonemptyInterval ℝ≥0} :
    HasIntervalSum f s ↔
      HasSum (fun i ↦ (f i).fst) s.fst ∧ HasSum (fun i ↦ (f i).snd) s.snd := by
  rw [hasIntervalSum_iff_endpoints, NNReal.hasSum_coe, NNReal.hasSum_coe]

/-- On `ℕ`, `HasIntervalSum I s` is equivalent to convergence of `∑ k ∈ Finset.range N, I k`. -/
theorem hasIntervalSum_nat_iff_tendsto_range {I : ℕ → NonemptyInterval ℝ≥0}
    {s : NonemptyInterval ℝ≥0} :
    HasIntervalSum I s ↔
      Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, I k) Filter.atTop (𝓝 s) := by
  rw [hasIntervalSum_iff_endpoints,
    hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ (I k).fst.coe_nonneg),
    hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ (I k).snd.coe_nonneg),
    tendsto_nnreal_iff_coe_endpoints]
  simp

/-- `f` is `IntervalSummable` iff its right-endpoint family `fun i ↦ ((f i).snd : ℝ)` is
`Summable`. -/
theorem intervalSummable_iff_summable_snd {f : ι → NonemptyInterval ℝ≥0} :
    IntervalSummable f ↔ Summable (fun i ↦ ((f i).snd : ℝ)) := by
  refine ⟨fun ⟨_, hs⟩ ↦ (hasIntervalSum_iff_endpoints.mp hs).2.summable, fun hsnd ↦ ?_⟩
  have hsnd' : Summable (fun i ↦ (f i).snd) := NNReal.summable_coe.mp hsnd
  have hfst' : Summable (fun i ↦ (f i).fst) := NNReal.summable_coe.mp <|
    Summable.of_nonneg_of_le (fun i ↦ (f i).fst.coe_nonneg)
      (fun i ↦ NNReal.coe_le_coe.mpr (f i).fst_le_snd) hsnd
  exact ⟨⟨(∑' i, (f i).fst, ∑' i, (f i).snd),
    Summable.tsum_le_tsum (fun i ↦ (f i).fst_le_snd) hfst' hsnd'⟩,
    hasIntervalSum_iff_endpoints_nnreal.mpr ⟨hfst'.hasSum, hsnd'.hasSum⟩⟩

/-- Real left-endpoint evaluation of `intervalTsum` for summable families. -/
theorem coe_fst_intervalTsum {f : ι → NonemptyInterval ℝ≥0} (hf : IntervalSummable f) :
    ((intervalTsum f).fst : ℝ) = ∑' i, ((f i).fst : ℝ) :=
  ((hasIntervalSum_iff_endpoints.mp hf.hasIntervalSum).1.tsum_eq).symm

/-- Real right-endpoint evaluation of `intervalTsum` for summable families. -/
theorem coe_snd_intervalTsum {f : ι → NonemptyInterval ℝ≥0} (hf : IntervalSummable f) :
    ((intervalTsum f).snd : ℝ) = ∑' i, ((f i).snd : ℝ) :=
  ((hasIntervalSum_iff_endpoints.mp hf.hasIntervalSum).2.tsum_eq).symm

/-- `HasIntervalSum` is closed under termwise Minkowski addition. -/
theorem HasIntervalSum.add {f g : ι → NonemptyInterval ℝ≥0} {s t : NonemptyInterval ℝ≥0}
    (hf : HasIntervalSum f s) (hg : HasIntervalSum g t) :
    HasIntervalSum (fun i ↦ f i + g i) (s + t) := by
  rw [hasIntervalSum_iff_endpoints] at hf hg ⊢
  simp only [fst_add, snd_add, NNReal.coe_add]
  exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩

/-- Additivity of `intervalTsum` for summable interval families. -/
theorem intervalTsum_add {f g : ι → NonemptyInterval ℝ≥0}
    (hf : IntervalSummable f) (hg : IntervalSummable g) :
    intervalTsum (fun i ↦ f i + g i) = intervalTsum f + intervalTsum g :=
  (hf.hasIntervalSum.add hg.hasIntervalSum).intervalTsum_eq

/-- `HasIntervalSum` is homogeneous under `ℝ≥0`-scalar multiplication. -/
theorem HasIntervalSum.smul (c : ℝ≥0) {f : ι → NonemptyInterval ℝ≥0} {s : NonemptyInterval ℝ≥0}
    (hf : HasIntervalSum f s) : HasIntervalSum (fun i ↦ c • f i) (c • s) := by
  rw [hasIntervalSum_iff_endpoints] at hf ⊢
  simp only [fst_smul_nnreal, snd_smul_nnreal, NNReal.coe_mul]
  exact ⟨hf.1.mul_left (c : ℝ), hf.2.mul_left (c : ℝ)⟩

/-- Homogeneity of `intervalTsum` under `ℝ≥0`-scalar multiplication. -/
theorem intervalTsum_smul (c : ℝ≥0) (f : ι → NonemptyInterval ℝ≥0) :
    intervalTsum (fun i ↦ c • f i) = c • intervalTsum f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hf : IntervalSummable f
    · exact (hf.hasIntervalSum.smul c).intervalTsum_eq
    · have hcf : ¬ IntervalSummable (fun i ↦ c • f i) := fun h ↦
        hf <| by simpa [inv_smul_smul₀ hc] using (h.hasIntervalSum.smul c⁻¹).intervalSummable
      simp [intervalTsum_eq_zero_of_not_intervalSummable hf,
        intervalTsum_eq_zero_of_not_intervalSummable hcf]

/-- Termwise `compLeNNReal` is preserved by `HasIntervalSum`. -/
theorem HasIntervalSum.compLeNNReal {f g : ι → NonemptyInterval ℝ≥0}
    {s t : NonemptyInterval ℝ≥0} (hf : HasIntervalSum f s) (hg : HasIntervalSum g t)
    (hfg : ∀ i, compLeNNReal (f i) (g i)) : compLeNNReal s t := by
  rw [hasIntervalSum_iff_endpoints] at hf hg
  rw [compLeNNReal_def, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
  exact ⟨hasSum_le (fun i ↦ NNReal.coe_le_coe.mpr (hfg i).1) hf.1 hg.1,
    hasSum_le (fun i ↦ NNReal.coe_le_coe.mpr (hfg i).2) hf.2 hg.2⟩

/-- Termwise subset inclusion `≤` is preserved by `HasIntervalSum`. -/
theorem HasIntervalSum.le {f g : ι → NonemptyInterval ℝ≥0}
    {s t : NonemptyInterval ℝ≥0} (hf : HasIntervalSum f s) (hg : HasIntervalSum g t)
    (hfg : ∀ i, f i ≤ g i) : s ≤ t := by
  rw [hasIntervalSum_iff_endpoints] at hf hg
  rw [le_def, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
  exact ⟨hasSum_le (fun i ↦ NNReal.coe_le_coe.mpr (hfg i).1) hg.1 hf.1,
    hasSum_le (fun i ↦ NNReal.coe_le_coe.mpr (hfg i).2) hf.2 hg.2⟩

/-- Selection-series representation of `intervalTsum`: for any summable family
`I : ι → NonemptyInterval ℝ≥0`, the set of sums `x` of all real selections `y i ∈ I i` coincides
with the compact real interval `(intervalTsum I).toRealInterval`. -/
theorem setOf_selection_hasSum_eq {I : ι → NonemptyInterval ℝ≥0} (hI : IntervalSummable I) :
    {x : ℝ | ∃ y : ι → ℝ, (∀ i, ((I i).fst : ℝ) ≤ y i ∧ y i ≤ ((I i).snd : ℝ)) ∧
      HasSum y x} = ((intervalTsum I).toRealInterval : Set ℝ) := by
  rcases hasIntervalSum_iff_endpoints.mp hI.hasIntervalSum with ⟨hfst, hsnd⟩
  ext x
  simp only [mem_ofPred, coe_def, fst_toRealInterval, snd_toRealInterval, mem_Icc]
  refine ⟨fun ⟨y, hy, hysum⟩ ↦ ⟨hasSum_le (fun i ↦ (hy i).1) hfst hysum,
    hasSum_le (fun i ↦ (hy i).2) hysum hsnd⟩, ?_⟩
  rintro ⟨hx1, hx2⟩
  set a := ((intervalTsum I).fst : ℝ)
  set b := ((intervalTsum I).snd : ℝ)
  rcases eq_or_lt_of_le (hx1.trans hx2) with hab | hab
  · exact ⟨fun i ↦ ((I i).fst : ℝ),
      fun i ↦ ⟨le_rfl, NNReal.coe_le_coe.mpr (I i).fst_le_snd⟩,
      le_antisymm (hx2.trans_eq hab.symm) hx1 ▸ hfst⟩
  · have hd : 0 < b - a := sub_pos.mpr hab
    set t : ℝ := (x - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx1) hd.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hd).mpr (sub_le_sub_right hx2 a))
    refine ⟨fun i ↦ (1 - t) * ((I i).fst : ℝ) + t * ((I i).snd : ℝ), fun i ↦ ?_, ?_⟩
    · have hi : ((I i).fst : ℝ) ≤ (I i).snd := NNReal.coe_le_coe.mpr (I i).fst_le_snd
      exact ⟨by nlinarith, by nlinarith⟩
    · have hsum := (hfst.mul_left (1 - t)).add (hsnd.mul_left t)
      have hmul : t * (b - a) = x - a := div_mul_cancel₀ (x - a) hd.ne'
      rwa [show (1 - t) * a + t * b = x by linarith] at hsum

end Series

end NonemptyInterval

namespace Equiv

/-- Reindexing invariance of `HasIntervalSum` along any equivalence `e : κ ≃ ι`. -/
theorem hasIntervalSum_iff {ι κ : Type*} (e : κ ≃ ι)
    {f : ι → NonemptyInterval ℝ≥0} {s : NonemptyInterval ℝ≥0} :
    NonemptyInterval.HasIntervalSum (f ∘ e) s ↔ NonemptyInterval.HasIntervalSum f s := by
  simp only [NonemptyInterval.hasIntervalSum_iff_endpoints, Function.comp_def]
  exact and_congr (e.hasSum_iff (f := fun i ↦ ((f i).fst : ℝ)))
    (e.hasSum_iff (f := fun i ↦ ((f i).snd : ℝ)))

end Equiv
