/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.BorsukCovering.Basic
public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.Illumination
public import PaperLib.Geometry.Convex.MinkowskiNorm
public import PaperLib.Geometry.Convex.RogersZong

import TauCeti.Analysis.Normed.Module.Convex

/-!
# Metric Borsuk Numbers, Homothetic Covering, and the Rogers–Zong Symmetric Bound

General metric-space and normed-space Borsuk covering theory, homothetic covering numbers, the
Boltyanski–Gohberg homothetic covering bound, and the Rogers–Zong symmetric covering inequality:

1. **General metric-space Borsuk covering, partition, and `PaperLib.Metric.borsukNumber`**:
   `PaperLib.Metric.IsBorsukCover`, `PaperLib.Metric.IsBorsukPartition`,
   `PaperLib.Metric.borsukNumber` (in `ℕ∞`), `PaperLib.Metric.natBorsukNumber`, equivalence for
   bounded sets, invariance under closure, translation, nonzero scaling, and isometries,
   monotonicity under distance-nonincreasing maps and diameter-preserving subsets, convex-hull and
   closed-convex-hull invariance, and bridges to `PaperLib.EuclideanSpace.IsBorsukCover` and
   `PaperLib.EuclideanSpace.IsBorsukPartition` from
   `PaperLib.Geometry.Convex.BorsukCovering.Basic`.
2. **Homothetic covering number, Boltyanski–Gohberg inequality, and Rogers–Zong symmetric bound**:
   `PaperLib.Convex.homotheticCoveringNumber`, identification with
   `Convex.coveringNumberBy K (interior K)` and `Convex.pointIlluminationNumber K` for compact
   convex bodies with nonempty interior, the inequality
   `PaperLib.Metric.borsukNumber S ≤ PaperLib.Convex.homotheticCoveringNumber` on
   `closure (convexHull ℝ S)`, and
   `PaperLib.Convex.homotheticCoveringNumber_le_two_pow_mul_rogersZongFactor` /
   `PaperLib.Convex.coveringNumberBy_le_two_pow_mul_rogersZongFactor` for centrally symmetric
   convex bodies.

## Main declarations

* `PaperLib.Metric.IsBorsukCover`, `PaperLib.Metric.IsBorsukPartition`,
  `PaperLib.Metric.borsukNumber`, `PaperLib.Metric.natBorsukNumber`,
  `PaperLib.Metric.coe_natBorsukNumber`, `PaperLib.Metric.isBorsukPartition_iff_isBorsukCover`,
  `PaperLib.Metric.borsukNumber_closure_eq`, `PaperLib.Metric.borsukNumber_vadd`,
  `PaperLib.Metric.borsukNumber_smul`, `PaperLib.Metric.borsukNumber_image_isometry`,
  `PaperLib.Metric.borsukNumber_image_le_of_dist_le`,
  `PaperLib.Metric.borsukNumber_le_of_subset_of_diam_eq`,
  `PaperLib.Metric.borsukNumber_convexHull_eq`,
  `PaperLib.Metric.borsukNumber_closure_convexHull_eq`.
* `PaperLib.EuclideanSpace.isBorsukCover_iff_metric`,
  `PaperLib.EuclideanSpace.isBorsukPartition_iff_metric`,
  `PaperLib.Metric.borsukNumber_le_euclideanSpace_borsukNumber`.
* `PaperLib.Convex.homotheticCoveringNumber`,
  `PaperLib.Convex.homotheticCoveringNumber_le_coe_iff`,
  `PaperLib.Convex.homotheticCoveringNumber_eq_coveringNumber_interior`,
  `PaperLib.Convex.homotheticCoveringNumber_vadd`,
  `PaperLib.Convex.homotheticCoveringNumber_image`.
* `PaperLib.Metric.borsukNumber_le_homotheticCoveringNumber_closure_convexHull`,
  `PaperLib.Metric.borsukNumber_le_coveringNumber_interior_closure_convexHull`.
* `PaperLib.Convex.homotheticCoveringNumber_le_two_pow_mul_rogersZongFactor`,
  `PaperLib.Convex.coveringNumberBy_le_two_pow_mul_rogersZongFactor`.
-/

public section

open Set Metric
open scoped Function Pointwise Topology

namespace PaperLib.Metric

/-! ### Section 1: General Metric-Space Borsuk Coverings, Partitions, and `borsukNumber` -/

section PseudoMetric

variable {α : Type*} [PseudoMetricSpace α]

private lemma isBounded_of_diam_pos {S : Set α} (hdiam : 0 < diam S) : Bornology.IsBounded S := by
  by_contra h
  exact hdiam.ne' (diam_eq_zero_of_unbounded h)

private lemma iInf_nat_le_coe_iff (P : ℕ → Prop) (n : ℕ) :
    (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) ≤ (n : ℕ∞) ↔ ∃ k : ℕ, k ≤ n ∧ P k := by
  refine ⟨fun hn ↦ ?_, fun ⟨k, hkn, hk⟩ ↦ (iInf₂_le k hk).trans (by exact_mod_cast hkn)⟩
  by_contra h
  push Not at h
  have hge : ((n + 1 : ℕ) : ℕ∞) ≤ ⨅ (k : ℕ) (_ : P k), (k : ℕ∞) :=
    le_iInf₂ fun k hk ↦ by
      exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge fun hkn ↦ h k hkn hk)
  exact not_lt.mpr (hge.trans hn) (by exact_mod_cast Nat.lt_succ_self n)

private lemma iInf_nat_lt_top_iff (P : ℕ → Prop) :
    (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) < ⊤ ↔ ∃ k : ℕ, P k :=
  ⟨fun h ↦ let ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h.ne
    let ⟨k, _, hk⟩ := (iInf_nat_le_coe_iff P n).mp (by rw [← hn]); ⟨k, hk⟩,
   fun ⟨k, hk⟩ ↦ lt_of_le_of_lt (iInf₂_le k hk) (ENat.natCast_lt_top k)⟩

/-- A subset `S` of a pseudometric space `α` admits a **Borsuk cover** of size `k` if `S` is
covered by `k` bounded subsets each of metric diameter strictly less than `Metric.diam S`. -/
def IsBorsukCover (S : Set α) (k : ℕ) : Prop :=
  ∃ C : Fin k → Set α, S ⊆ ⋃ i, C i ∧ ∀ i, Bornology.IsBounded (C i) ∧ diam (C i) < diam S

/-- Definitional unfolding of `PaperLib.Metric.IsBorsukCover`. -/
theorem isBorsukCover_def (S : Set α) (k : ℕ) :
    IsBorsukCover S k ↔
      ∃ C : Fin k → Set α,
        S ⊆ ⋃ i, C i ∧ ∀ i, Bornology.IsBounded (C i) ∧ diam (C i) < diam S :=
  Iff.rfl

@[grind =]
theorem isBorsukCover_iff (S : Set α) (k : ℕ) :
    IsBorsukCover S k ↔
      ∃ C : Fin k → Set α,
        S ⊆ ⋃ i, C i ∧ ∀ i, Bornology.IsBounded (C i) ∧ diam (C i) < diam S :=
  Iff.rfl

/-- A subset `S` of a pseudometric space `α` admits a **Borsuk partition** of size `k` if `S`
is the union of `k` pairwise disjoint subsets each of metric diameter strictly less than
`Metric.diam S`. -/
def IsBorsukPartition (S : Set α) (k : ℕ) : Prop :=
  ∃ C : Fin k → Set α, Pairwise (Disjoint on C) ∧ (⋃ i, C i) = S ∧ ∀ i, diam (C i) < diam S

/-- Definitional unfolding of `PaperLib.Metric.IsBorsukPartition`. -/
theorem isBorsukPartition_def (S : Set α) (k : ℕ) :
    IsBorsukPartition S k ↔
      ∃ C : Fin k → Set α,
        Pairwise (Disjoint on C) ∧ (⋃ i, C i) = S ∧ ∀ i, diam (C i) < diam S :=
  Iff.rfl

@[grind =]
theorem isBorsukPartition_iff (S : Set α) (k : ℕ) :
    IsBorsukPartition S k ↔
      ∃ C : Fin k → Set α,
        Pairwise (Disjoint on C) ∧ (⋃ i, C i) = S ∧ ∀ i, diam (C i) < diam S :=
  Iff.rfl

/-- Every Borsuk partition of a bounded set `S` is in particular a Borsuk cover of `S`. -/
theorem IsBorsukPartition.isBorsukCover {S : Set α} {k : ℕ} (hS : Bornology.IsBounded S)
    (hpart : IsBorsukPartition S k) : IsBorsukCover S k := by
  rcases hpart with ⟨C, -, hUnion, hdiam⟩
  exact ⟨C, hUnion.symm.subset, fun i ↦ ⟨hS.subset (hUnion ▸ subset_iUnion C i), hdiam i⟩⟩

/-- A bounded set `S` in a pseudometric space `α` admits a Borsuk partition of size `k` if and
only if it admits a Borsuk cover of size `k`. -/
theorem isBorsukPartition_iff_isBorsukCover {S : Set α} {k : ℕ} (hS : Bornology.IsBounded S) :
    IsBorsukPartition S k ↔ IsBorsukCover S k := by
  classical
  refine ⟨fun h ↦ h.isBorsukCover hS, ?_⟩
  rintro ⟨C, hcov, hpiece⟩
  refine ⟨fun i ↦ (S ∩ C i) \ ⋃ j : {j : Fin k // j < i}, C j.1, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hxj.2 (mem_iUnion.mpr ⟨⟨i, hlt⟩, hxi.1.2⟩)
    · exact hij rfl
    · exact hxi.2 (mem_iUnion.mpr ⟨⟨j, hgt⟩, hxj.1.2⟩)
  · refine Subset.antisymm (iUnion_subset fun _ ↦ Set.sdiff_subset.trans inter_subset_left) ?_
    intro x hxS
    have hex : ∃ n' : ℕ, ∃ h : n' < k, x ∈ C ⟨n', h⟩ :=
      let ⟨i, hi⟩ := mem_iUnion.mp (hcov hxS); ⟨i.1, i.2, hi⟩
    rcases Nat.find_spec hex with ⟨hn₀_lt, hx₀⟩
    refine mem_iUnion.mpr ⟨⟨Nat.find hex, hn₀_lt⟩, ⟨hxS, hx₀⟩, ?_⟩
    simp only [mem_iUnion, Subtype.exists, not_exists]
    exact fun j hj hxj ↦ Nat.find_min hex hj ⟨j.2, hxj⟩
  · intro i
    exact (diam_mono (Set.sdiff_subset.trans inter_subset_right) (hpiece i).1).trans_lt
      (hpiece i).2

/-- Monotonicity of `PaperLib.Metric.IsBorsukCover` in the number of pieces when
`0 < Metric.diam S`. -/
theorem IsBorsukCover.mono {S : Set α} {k m : ℕ} (hkm : k ≤ m) (hdiam_pos : 0 < diam S)
    (hcov : IsBorsukCover S k) : IsBorsukCover S m := by
  rcases hcov with ⟨C, hcov, hpiece⟩
  refine ⟨fun i : Fin m ↦ if h : i.1 < k then C ⟨i.1, h⟩ else ∅, fun x hxS ↦ ?_, fun i ↦ ?_⟩
  · rcases mem_iUnion.mp (hcov hxS) with ⟨i, hxi⟩
    exact mem_iUnion.mpr ⟨⟨i.1, i.2.trans_le hkm⟩, by dsimp only; rwa [dite_eq_left i.2]⟩
  · dsimp only
    split_ifs with h
    · exact hpiece ⟨i.1, h⟩
    · rw [diam_empty]
      exact ⟨Bornology.isBounded_empty, hdiam_pos⟩

/-- Monotonicity of `PaperLib.Metric.IsBorsukCover` in the number of pieces when `1 ≤ k`. -/
theorem IsBorsukCover.mono_of_pos {S : Set α} {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hcov : IsBorsukCover S k) : IsBorsukCover S m := by
  rcases hcov with ⟨C, hcov, hpiece⟩
  refine ⟨fun i : Fin m ↦ if h : i.1 < k then C ⟨i.1, h⟩ else C ⟨0, hk⟩,
    fun x hxS ↦ ?_, fun i ↦ ?_⟩
  · rcases mem_iUnion.mp (hcov hxS) with ⟨i, hxi⟩
    exact mem_iUnion.mpr ⟨⟨i.1, i.2.trans_le hkm⟩, by dsimp only; rwa [dite_eq_left i.2]⟩
  · dsimp only
    split_ifs with h
    · exact hpiece ⟨i.1, h⟩
    · exact hpiece ⟨0, hk⟩

/-- Monotonicity of `PaperLib.Metric.IsBorsukPartition` in the number of pieces when
`0 < Metric.diam S`. -/
theorem IsBorsukPartition.mono {S : Set α} {k m : ℕ} (hkm : k ≤ m) (hdiam_pos : 0 < diam S)
    (hpart : IsBorsukPartition S k) : IsBorsukPartition S m := by
  have hS : Bornology.IsBounded S := isBounded_of_diam_pos hdiam_pos
  exact (isBorsukPartition_iff_isBorsukCover hS).mpr
    ((hpart.isBorsukCover hS).mono hkm hdiam_pos)

/-- A set `S` admits a Borsuk cover of size `k` if and only if `closure S` does. -/
theorem isBorsukCover_closure_iff {S : Set α} {k : ℕ} :
    IsBorsukCover (closure S) k ↔ IsBorsukCover S k := by
  constructor
  · rintro ⟨C, hcov, hpiece⟩
    refine ⟨C, subset_closure.trans hcov, fun i ↦ ⟨(hpiece i).1, ?_⟩⟩
    simpa [diam_closure] using (hpiece i).2
  · rintro ⟨C, hcov, hpiece⟩
    refine ⟨fun i ↦ closure (C i),
      (closure_mono hcov).trans (closure_iUnion_of_finite (f := C)).subset,
      fun i ↦ ⟨(hpiece i).1.closure, ?_⟩⟩
    simpa [diam_closure] using (hpiece i).2

/-- A bounded set `S` admits a Borsuk partition of size `k` if and only if `closure S` does. -/
theorem isBorsukPartition_closure_iff {S : Set α} {k : ℕ} (hS : Bornology.IsBounded S) :
    IsBorsukPartition (closure S) k ↔ IsBorsukPartition S k := by
  rw [isBorsukPartition_iff_isBorsukCover hS.closure, isBorsukPartition_iff_isBorsukCover hS,
    isBorsukCover_closure_iff]

/-- The **Borsuk number** `PaperLib.Metric.borsukNumber S` in `ℕ∞`: the minimum `k : ℕ` for which
`S` admits a Borsuk partition of size `k` (or `⊤` if no finite Borsuk partition exists). -/
noncomputable def borsukNumber (S : Set α) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : IsBorsukPartition S k), (k : ℕ∞)

/-- Definitional unfolding of `PaperLib.Metric.borsukNumber`. -/
theorem borsukNumber_def (S : Set α) :
    borsukNumber S = ⨅ (k : ℕ) (_ : IsBorsukPartition S k), (k : ℕ∞) := by
  rfl

/-- Any Borsuk partition of `S` of size `k` yields `PaperLib.Metric.borsukNumber S ≤ k`. -/
theorem borsukNumber_le_card {S : Set α} {k : ℕ} (hpart : IsBorsukPartition S k) :
    borsukNumber S ≤ (k : ℕ∞) :=
  iInf₂_le k hpart

/-- Any Borsuk cover of a bounded set `S` of size `k` yields
`PaperLib.Metric.borsukNumber S ≤ k`. -/
theorem IsBorsukCover.borsukNumber_le {S : Set α} {k : ℕ} (hS : Bornology.IsBounded S)
    (hcov : IsBorsukCover S k) : borsukNumber S ≤ (k : ℕ∞) :=
  borsukNumber_le_card ((isBorsukPartition_iff_isBorsukCover hS).mpr hcov)

/-- Characterization of `PaperLib.Metric.borsukNumber S ≤ k` for `k : ℕ`. -/
theorem borsukNumber_le_coe_iff {S : Set α} {k : ℕ} :
    borsukNumber S ≤ (k : ℕ∞) ↔ ∃ m : ℕ, m ≤ k ∧ IsBorsukPartition S m :=
  iInf_nat_le_coe_iff (IsBorsukPartition S) k

/-- For a set `S` of positive diameter, `PaperLib.Metric.borsukNumber S ≤ k` iff
`IsBorsukPartition S k`. -/
theorem borsukNumber_le_coe_iff_of_diam_pos {S : Set α} (hdiam : 0 < diam S) {k : ℕ} :
    borsukNumber S ≤ (k : ℕ∞) ↔ IsBorsukPartition S k :=
  borsukNumber_le_coe_iff.trans
    ⟨fun ⟨_, hmk, hm⟩ ↦ hm.mono hmk hdiam, fun hk ↦ ⟨k, le_rfl, hk⟩⟩

/-- For a set `S` of positive diameter, `PaperLib.Metric.borsukNumber S ≤ k` iff
`IsBorsukCover S k`. -/
theorem borsukNumber_le_coe_iff_isBorsukCover {S : Set α} (hdiam : 0 < diam S) {k : ℕ} :
    borsukNumber S ≤ (k : ℕ∞) ↔ IsBorsukCover S k :=
  (borsukNumber_le_coe_iff_of_diam_pos hdiam).trans
    (isBorsukPartition_iff_isBorsukCover (isBounded_of_diam_pos hdiam))

/-- Lower bound characterization of `PaperLib.Metric.borsukNumber S`. -/
theorem le_borsukNumber_iff {S : Set α} {m : ℕ∞} :
    m ≤ borsukNumber S ↔ ∀ k : ℕ, IsBorsukPartition S k → m ≤ (k : ℕ∞) :=
  le_iInf₂_iff

/-- Finiteness characterization of `PaperLib.Metric.borsukNumber S`. -/
theorem borsukNumber_lt_top_iff {S : Set α} :
    borsukNumber S < ⊤ ↔ ∃ k : ℕ, IsBorsukPartition S k :=
  iInf_nat_lt_top_iff (IsBorsukPartition S)

/-- Finiteness characterization of `PaperLib.Metric.borsukNumber S` in terms of Borsuk covers for
bounded sets. -/
theorem borsukNumber_lt_top_iff_isBorsukCover {S : Set α} (hS : Bornology.IsBounded S) :
    borsukNumber S < ⊤ ↔ ∃ k : ℕ, IsBorsukCover S k :=
  borsukNumber_lt_top_iff.trans
    (exists_congr fun _ ↦ isBorsukPartition_iff_isBorsukCover hS)

private lemma enat_eq_of_forall_le_coe_iff {a b : ℕ∞}
    (h : ∀ m : ℕ, a ≤ (m : ℕ∞) ↔ b ≤ (m : ℕ∞)) : a = b := by
  cases a with
  | top => cases b with | top => rfl | coe n => exact absurd ((h n).mpr le_rfl) (by simp)
  | coe n => cases b with
    | top => exact absurd ((h n).mp le_rfl) (by simp)
    | coe k => exact le_antisymm ((h k).mpr le_rfl) ((h n).mp le_rfl)

/-- `PaperLib.Metric.borsukNumber S = 0` if and only if `S = ∅`. -/
theorem borsukNumber_eq_zero_iff {S : Set α} : borsukNumber S = 0 ↔ S = ∅ := by
  rw [← nonpos_iff_eq_zero, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, borsukNumber_le_coe_iff]
  constructor
  · rintro ⟨m, hm0, C, -, hU, -⟩
    obtain rfl : m = 0 := Nat.le_zero.mp hm0
    simpa using hU.symm
  · rintro rfl
    exact ⟨0, le_rfl, Fin.elim0, fun i ↦ i.elim0, by simp, fun i ↦ i.elim0⟩

@[simp]
theorem borsukNumber_empty : borsukNumber (∅ : Set α) = 0 :=
  borsukNumber_eq_zero_iff.mpr rfl

/-- If `S` is nonempty and `Metric.diam S = 0` (for example a singleton or an unbounded set), then
`PaperLib.Metric.borsukNumber S = ⊤`. -/
theorem borsukNumber_eq_top_of_nonempty_of_diam_eq_zero {S : Set α} (hSne : S.Nonempty)
    (hdiam : diam S = 0) : borsukNumber S = ⊤ := by
  by_contra hne
  obtain ⟨k, C, -, hU, hC⟩ := borsukNumber_lt_top_iff.mp (lt_top_iff_ne_top.mpr hne)
  rcases eq_or_ne k 0 with rfl | hk0
  · obtain ⟨x, hx⟩ := hSne
    have hmem : x ∈ (⋃ i : Fin 0, C i) := hU ▸ hx
    simp at hmem
  · have hlt := hC ⟨0, Nat.pos_of_ne_zero hk0⟩
    rw [hdiam] at hlt
    exact hlt.not_ge diam_nonneg

/-- The `ℕ`-valued Borsuk number `(PaperLib.Metric.borsukNumber S).toNat`. Guard callers with
`PaperLib.Metric.borsukNumber S ≠ ⊤` to avoid the `ENat.toNat ⊤ = 0` totalized default. -/
noncomputable def natBorsukNumber (S : Set α) : ℕ :=
  (borsukNumber S).toNat

/-- Definitional unfolding of `PaperLib.Metric.natBorsukNumber`. -/
theorem natBorsukNumber_def (S : Set α) :
    natBorsukNumber S = (borsukNumber S).toNat := by
  rfl

/-- Casting `PaperLib.Metric.natBorsukNumber S` back to `ℕ∞` recovers
`PaperLib.Metric.borsukNumber S` when finite. -/
theorem coe_natBorsukNumber {S : Set α} (hfin : borsukNumber S ≠ ⊤) :
    (natBorsukNumber S : ℕ∞) = borsukNumber S :=
  ENat.natCast_toNat hfin

/-- Upper bound equivalence between `PaperLib.Metric.natBorsukNumber S` and
`PaperLib.Metric.borsukNumber S` when finite. -/
theorem natBorsukNumber_le_iff {S : Set α} (hfin : borsukNumber S ≠ ⊤) {k : ℕ} :
    natBorsukNumber S ≤ k ↔ borsukNumber S ≤ (k : ℕ∞) := by
  rw [← coe_natBorsukNumber hfin]
  exact_mod_cast Iff.rfl

/-- `PaperLib.Metric.borsukNumber` is invariant under topological closure. -/
theorem borsukNumber_closure_eq (S : Set α) : borsukNumber (closure S) = borsukNumber S := by
  by_cases hS : Bornology.IsBounded S
  · refine enat_eq_of_forall_le_coe_iff fun m ↦ ?_
    simp only [borsukNumber_le_coe_iff]
    exact exists_congr fun k ↦ and_congr_right fun _ ↦ isBorsukPartition_closure_iff hS
  · have hSne : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      exact hS (h ▸ Bornology.isBounded_empty)
    have hcl_unbdd : ¬ Bornology.IsBounded (closure S) := fun h ↦ hS (h.subset subset_closure)
    rw [borsukNumber_eq_top_of_nonempty_of_diam_eq_zero hSne.closure
        (diam_eq_zero_of_unbounded hcl_unbdd),
      borsukNumber_eq_top_of_nonempty_of_diam_eq_zero hSne (diam_eq_zero_of_unbounded hS)]

/-- Distance-nonincreasing maps that preserve diameter do not increase
`PaperLib.Metric.borsukNumber`. -/
theorem borsukNumber_image_le_of_dist_le {β : Type*} [PseudoMetricSpace β]
    {S : Set α} (f : α → β) (hf_dist : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ dist x y)
    (hf_diam : diam S ≤ diam (f '' S)) :
    borsukNumber (f '' S) ≤ borsukNumber S := by
  refine le_borsukNumber_iff.mpr fun k hk ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · obtain ⟨C, -, hU, -⟩ := hk
    have hS_empty : S = ∅ := by simpa using hU.symm
    subst hS_empty
    simp
  · rcases hk with ⟨C, -, hU, hC_diam⟩
    have hdiam_pos : 0 < diam S := diam_nonneg.trans_lt (hC_diam ⟨0, Nat.pos_of_ne_zero hk0⟩)
    have hS_bdd : Bornology.IsBounded S := isBounded_of_diam_pos hdiam_pos
    have hCS : ∀ i, C i ⊆ S := fun i ↦ hU ▸ subset_iUnion C i
    have himg_bdd : Bornology.IsBounded (f '' S) := by
      rw [_root_.Metric.isBounded_iff]
      refine ⟨diam S, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (hf_dist x hx y hy).trans (dist_le_diam_of_mem hS_bdd hx hy)
    refine IsBorsukCover.borsukNumber_le himg_bdd ⟨fun i ↦ f '' C i, ?_, fun i ↦ ?_⟩
    · rw [← hU, image_iUnion]
    · have hCi_bdd : Bornology.IsBounded (f '' C i) :=
        himg_bdd.subset (image_mono (hCS i))
      refine ⟨hCi_bdd, lt_of_le_of_lt ?_ ((hC_diam i).trans_le hf_diam)⟩
      refine diam_le_of_forall_dist_le diam_nonneg ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (hf_dist x (hCS i hx) y (hCS i hy)).trans
        (dist_le_diam_of_mem (hS_bdd.subset (hCS i)) hx hy)

/-- `PaperLib.Metric.borsukNumber` is invariant under isometries. -/
theorem borsukNumber_image_isometry {β : Type*} [PseudoMetricSpace β]
    {f : α → β} (hf : Isometry f) (S : Set α) :
    borsukNumber (f '' S) = borsukNumber S := by
  refine le_antisymm
    (borsukNumber_image_le_of_dist_le f (fun x _ y _ ↦ (hf.dist_eq x y).le)
      (hf.diam_image S).ge)
    (le_borsukNumber_iff.mpr fun k hk ↦ ?_)
  rcases eq_or_ne k 0 with rfl | hk0
  · obtain ⟨C, -, hU, -⟩ := hk
    have hS_empty : S = ∅ := by
      rw [← image_eq_empty (f := f)]
      simpa using hU.symm
    subst hS_empty
    simp
  · rcases hk with ⟨C, hpair, hU, hC_diam⟩
    have hdiam_fS : 0 < diam (f '' S) :=
      diam_nonneg.trans_lt (hC_diam ⟨0, Nat.pos_of_ne_zero hk0⟩)
    have hfS_bdd : Bornology.IsBounded (f '' S) := isBounded_of_diam_pos hdiam_fS
    refine borsukNumber_le_card ⟨fun i ↦ S ∩ f ⁻¹' C i, ?_, ?_, fun i ↦ ?_⟩
    · intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      exact Set.disjoint_left.mp (hpair hij) hxi.2 hxj.2
    · refine Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun x hxS ↦ ?_
      have hx_img : f x ∈ f '' S := mem_image_of_mem f hxS
      rw [← hU] at hx_img
      rcases mem_iUnion.mp hx_img with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨i, hxS, hi⟩
    · rw [← hf.diam_image]
      have hsub : f '' (S ∩ f ⁻¹' C i) ⊆ C i :=
        (image_inter_subset f S (f ⁻¹' C i)).trans
          (inter_subset_right.trans (image_preimage_subset f (C i)))
      refine (diam_mono hsub (hfS_bdd.subset (hU ▸ subset_iUnion C i))).trans_lt ?_
      · rw [hf.diam_image] at hC_diam
        exact hC_diam i

/-- Subset monotonicity of `PaperLib.Metric.borsukNumber` when `S ⊆ T`, `T` is bounded, and
`Metric.diam T ≤ Metric.diam S` (in particular when `Metric.diam S = Metric.diam T`). -/
theorem borsukNumber_le_of_subset_of_diam_eq {S T : Set α} (hsub : S ⊆ T)
    (hT : Bornology.IsBounded T) (hdiam : diam T ≤ diam S) :
    borsukNumber S ≤ borsukNumber T := by
  refine le_borsukNumber_iff.mpr fun k hk ↦ ?_
  have hcov : IsBorsukCover T k := hk.isBorsukCover hT
  rcases hcov with ⟨C, hCT, hpiece⟩
  exact IsBorsukCover.borsukNumber_le (hT.subset hsub)
    ⟨C, hsub.trans hCT, fun i ↦ ⟨(hpiece i).1, (hpiece i).2.trans_le hdiam⟩⟩

/-- Translation invariance of `PaperLib.Metric.borsukNumber`. -/
theorem borsukNumber_vadd {G : Type*} [AddGroup G] [AddAction G α] [IsIsometricVAdd G α]
    (v : G) (S : Set α) : borsukNumber (v +ᵥ S) = borsukNumber S := by
  rw [← image_vadd]
  exact borsukNumber_image_isometry (isometry_vadd (X := α) v) S

end PseudoMetric

private lemma mem_convexHull_partition_repr {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {k : ℕ} (hk : 0 < k) {C : Fin k → Set E} (hU : (⋃ i, C i) = S)
    {z : E} (hz : z ∈ convexHull ℝ S) :
    ∃ (i₀ : Fin k) (w : Fin k → ℝ) (a : Fin k → E),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (1 / (k : ℝ) ≤ w i₀) ∧
      (∀ i, w i ≠ 0 → a i ∈ convexHull ℝ (C i)) ∧ z = ∑ i, w i • a i := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [convexHull_eq] at hz
  rcases hz with ⟨ι, t, w, p, hw0, hw1, hpS, rfl⟩
  have hidx : ∀ j ∈ t, ∃ i : Fin k, p j ∈ C i := fun j hj ↦
    mem_iUnion.mp (hU.symm ▸ hpS j hj)
  choose idx hidx_mem using fun j : {j : ι // j ∈ t} ↦ hidx j.1 j.2
  let α : Fin k → ℝ := fun i ↦ ∑ j ∈ t.attach.filter (fun j ↦ idx j = i), w j.1
  let a : Fin k → E := fun i ↦
    if α i = 0 then 0 else
      (α i)⁻¹ • ∑ j ∈ t.attach.filter (fun j ↦ idx j = i), w j.1 • p j.1
  have hα0 : ∀ i, 0 ≤ α i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hw0 j.1 j.2
  have hα1 : ∑ i : Fin k, α i = 1 := by
    calc ∑ i : Fin k, α i
        = ∑ i : Fin k, ∑ j ∈ t.attach.filter (fun j ↦ idx j = i), w j.1 := rfl
      _ = ∑ j ∈ t.attach, w j.1 := by rw [← Finset.sum_fiberwise t.attach idx (fun j ↦ w j.1)]
      _ = ∑ j ∈ t, w j := Finset.sum_attach t w
      _ = 1 := hw1
  have hmax : ∃ i₀ : Fin k, 1 / (k : ℝ) ≤ α i₀ := by
    by_contra h; push Not at h
    have hlt := Finset.sum_lt_sum (fun i _ ↦ (h i).le) ⟨⟨0, hk⟩, Finset.mem_univ _, h _⟩
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div,
      div_self hk_ne, hα1, lt_self_iff_false] at hlt
  obtain ⟨i₀, hi₀⟩ := hmax
  refine ⟨i₀, α, a, hα0, hα1, hi₀, fun i hαi ↦ ?_, ?_⟩
  · dsimp only [a]
    split_ifs with h
    · exact absurd h hαi
    have hαi_pos : 0 < α i := lt_of_le_of_ne (hα0 i) (Ne.symm hαi)
    simpa [Finset.smul_sum, smul_smul] using (convex_convexHull ℝ (C i)).sum_mem
      (fun j _ ↦ mul_nonneg (inv_nonneg.mpr hαi_pos.le) (hw0 j.1 j.2))
      (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hαi)
      (fun j hj ↦ subset_convexHull ℝ (C i) ((Finset.mem_filter.mp hj).2 ▸ hidx_mem j))
  · calc t.centerMass w p = ∑ j ∈ t, w j • p j := by simp [Finset.centerMass, hw1]
      _ = ∑ j ∈ t.attach, w j.1 • p j.1 := (Finset.sum_attach t (fun j ↦ w j • p j)).symm
      _ = ∑ i : Fin k, ∑ j ∈ t.attach.filter (fun j ↦ idx j = i), w j.1 • p j.1 := by
          rw [← Finset.sum_fiberwise t.attach idx (fun j ↦ w j.1 • p j.1)]
      _ = ∑ i : Fin k, α i • a i := Finset.sum_congr rfl fun i _ ↦ by
          by_cases hαi : α i = 0
          · have hzero : ∀ j ∈ t.attach.filter (fun j ↦ idx j = i), w j.1 = 0 := fun j hj ↦
              le_antisymm ((Finset.single_le_sum (fun m _ ↦ hw0 m.1 m.2) hj).trans hαi.le)
                (hw0 j.1 j.2)
            rw [hαi, zero_smul]
            exact Finset.sum_eq_zero fun j hj ↦ by rw [hzero j hj, zero_smul]
          · simp only [a]; split_ifs
            rw [smul_smul, mul_inv_cancel₀ hαi, one_smul]

section Normed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonzero scaling invariance of `PaperLib.Metric.borsukNumber`. -/
theorem borsukNumber_smul {c : ℝ} (hc : c ≠ 0) (S : Set E) :
    borsukNumber (c • S) = borsukNumber S := by
  have hle : ∀ {r : ℝ} (_ : r ≠ 0) (A : Set E), borsukNumber (r • A) ≤ borsukNumber A := by
    intro r hr A
    refine le_borsukNumber_iff.mpr fun k hk ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · obtain ⟨C, -, hU, -⟩ := hk
      have hA_empty : A = ∅ := by simpa using hU.symm
      subst hA_empty; simp
    · rcases hk with ⟨C, -, hU, hC_diam⟩
      have hA_bdd : Bornology.IsBounded A :=
        isBounded_of_diam_pos (diam_nonneg.trans_lt (hC_diam ⟨0, Nat.pos_of_ne_zero hk0⟩))
      refine IsBorsukCover.borsukNumber_le (hA_bdd.smul₀ r) ⟨fun i ↦ r • C i, ?_, fun i ↦ ?_⟩
      · rintro _ ⟨x, hxA, rfl⟩
        rw [← hU] at hxA
        rcases mem_iUnion.mp hxA with ⟨i, hxi⟩
        exact mem_iUnion.mpr ⟨i, smul_mem_smul_set hxi⟩
      · refine ⟨(hA_bdd.subset (hU ▸ subset_iUnion C i)).smul₀ r, ?_⟩
        rw [diam_smul₀, diam_smul₀, Real.norm_eq_abs]
        exact mul_lt_mul_of_pos_left (hC_diam i) (abs_pos.mpr hr)
  refine le_antisymm (hle hc S) ?_
  simpa [smul_smul, inv_mul_cancel₀ hc, one_smul] using hle (inv_ne_zero hc) (c • S)

private lemma sum_filter_ne_zero {k : ℕ} (w : Fin k → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ w i ≠ 0), w i = ∑ i, w i :=
  Finset.sum_filter_of_ne fun _ _ h h0 ↦ h h0

private lemma sum_filter_smul_ne_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {k : ℕ} (w : Fin k → ℝ) (a : Fin k → E) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ w i ≠ 0), w i • a i = ∑ i, w i • a i :=
  Finset.sum_filter_of_ne fun _ _ h h0 ↦ h (by simp [h0])

private lemma dist_convexHull_partition_piece_le {S : Set E} (hS : Bornology.IsBounded S)
    {k : ℕ} (hk : 0 < k) {C : Fin k → Set E} (hCS : ∀ i, C i ⊆ S) {M δ : ℝ}
    (hM : ∀ i, diam (C i) ≤ M) (hδ : δ = diam S - M) (hδ_nn : 0 ≤ δ) {i₀ : Fin k}
    {w w' : Fin k → ℝ} {a a' : Fin k → E}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hwi₀ : 1 / (k : ℝ) ≤ w i₀)
    (ha : ∀ i, w i ≠ 0 → a i ∈ convexHull ℝ (C i))
    (hw0' : ∀ i, 0 ≤ w' i) (hw1' : ∑ i, w' i = 1) (hwi₀' : 1 / (k : ℝ) ≤ w' i₀)
    (ha' : ∀ i, w' i ≠ 0 → a' i ∈ convexHull ℝ (C i)) :
    dist (∑ i : Fin k, w i • a i) (∑ j : Fin k, w' j • a' j) ≤
      diam S - (1 / (k : ℝ)) ^ 2 * δ := by
  let I : Finset (Fin k) := Finset.univ.filter (fun i ↦ w i ≠ 0)
  let J : Finset (Fin k) := Finset.univ.filter (fun j ↦ w' j ≠ 0)
  have hk_pos_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hi₀I : i₀ ∈ I := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (lt_of_lt_of_le (one_div_pos.mpr hk_pos_real) hwi₀).ne'⟩
  have hi₀J : i₀ ∈ J := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (lt_of_lt_of_le (one_div_pos.mpr hk_pos_real) hwi₀').ne'⟩
  have hI1 : ∑ i ∈ I, w i = 1 := (sum_filter_ne_zero w).trans hw1
  have hJ1 : ∑ j ∈ J, w' j = 1 := (sum_filter_ne_zero w').trans hw1'
  have hdiff : (∑ i : Fin k, w i • a i) - (∑ j : Fin k, w' j • a' j) =
      ∑ p ∈ I ×ˢ J, (w p.1 * w' p.2) • (a p.1 - a' p.2) := by
    rw [← sum_filter_smul_ne_zero w a, ← sum_filter_smul_ne_zero w' a', Finset.sum_product]
    simp_rw [smul_sub, Finset.sum_sub_distrib]
    have hL : (∑ i ∈ I, ∑ j ∈ J, (w i * w' j) • a i) = ∑ i ∈ I, w i • a i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_smul, ← Finset.mul_sum, hJ1, mul_one]
    have hR : (∑ i ∈ I, ∑ j ∈ J, (w i * w' j) • a' j) = ∑ j ∈ J, w' j • a' j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_smul, ← Finset.sum_mul, hI1, one_mul]
    rw [hL, hR]
  have hpair_bd : ∀ p ∈ I ×ˢ J,
      (w p.1 * w' p.2) * dist (a p.1) (a' p.2) ≤
        (w p.1 * w' p.2) * diam S - (if p = (i₀, i₀) then (w i₀ * w' i₀) * δ else 0) := by
    rintro p hp
    rcases Finset.mem_product.mp hp with ⟨hpI, hpJ⟩
    have hw_nn : 0 ≤ w p.1 * w' p.2 := mul_nonneg (hw0 p.1) (hw0' p.2)
    split_ifs with hpeq
    · subst hpeq
      have hle := dist_le_diam_of_mem (isBounded_convexHull.mpr (hS.subset (hCS i₀)))
        (ha i₀ (Finset.mem_filter.mp hi₀I).2) (ha' i₀ (Finset.mem_filter.mp hi₀J).2)
      rw [convexHull_diam] at hle
      have hsub := mul_le_mul_of_nonneg_left
        (show dist (a i₀) (a' i₀) ≤ diam S - δ by linarith [hM i₀]) hw_nn
      linarith
    · rw [sub_zero]
      have hle := dist_le_diam_of_mem (isBounded_convexHull.mpr hS)
        (convexHull_mono (hCS p.1) (ha p.1 (Finset.mem_filter.mp hpI).2))
        (convexHull_mono (hCS p.2) (ha' p.2 (Finset.mem_filter.mp hpJ).2))
      rw [convexHull_diam] at hle
      exact mul_le_mul_of_nonneg_left hle hw_nn
  have hsum_w : ∑ p ∈ I ×ˢ J, w p.1 * w' p.2 = 1 := by
    rw [Finset.sum_product, ← Finset.sum_mul_sum, hI1, hJ1, mul_one]
  have htri : dist (∑ i : Fin k, w i • a i) (∑ j : Fin k, w' j • a' j) ≤
      ∑ p ∈ I ×ˢ J, (w p.1 * w' p.2) * dist (a p.1) (a' p.2) := by
    rw [dist_eq_norm, hdiff]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hw0 p.1) (hw0' p.2)), dist_eq_norm]
  calc dist (∑ i : Fin k, w i • a i) (∑ j : Fin k, w' j • a' j)
      ≤ ∑ p ∈ I ×ˢ J, (w p.1 * w' p.2) * dist (a p.1) (a' p.2) := htri
    _ ≤ ∑ p ∈ I ×ˢ J, ((w p.1 * w' p.2) * diam S -
          (if p = (i₀, i₀) then (w i₀ * w' i₀) * δ else 0)) := Finset.sum_le_sum hpair_bd
    _ = (∑ p ∈ I ×ˢ J, (w p.1 * w' p.2) * diam S) -
          ∑ p ∈ I ×ˢ J, (if p = (i₀, i₀) then (w i₀ * w' i₀) * δ else 0) :=
        Finset.sum_sub_distrib _ _
    _ = diam S - (w i₀ * w' i₀) * δ := by
        rw [← Finset.sum_mul, hsum_w, one_mul, Finset.sum_ite_eq']; simp [hi₀I, hi₀J]
    _ ≤ diam S - (1 / (k : ℝ)) ^ 2 * δ := by
        have hprod : (1 / (k : ℝ)) ^ 2 ≤ w i₀ * w' i₀ := by
          rw [sq]; exact mul_le_mul hwi₀ hwi₀' (by positivity) (hw0 i₀)
        linarith [mul_le_mul_of_nonneg_right hprod hδ_nn]

/-- `PaperLib.Metric.borsukNumber` is invariant under taking the real convex hull in any real
seminormed space. -/
theorem borsukNumber_convexHull_eq (S : Set E) :
    borsukNumber (convexHull ℝ S) = borsukNumber S := by
  by_cases hS : Bornology.IsBounded S
  · refine le_antisymm ?_
      (borsukNumber_le_of_subset_of_diam_eq (subset_convexHull ℝ S)
        (isBounded_convexHull.mpr hS) (convexHull_diam S).le)
    refine le_borsukNumber_iff.mpr fun k hk ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · obtain ⟨C, -, hU, -⟩ := hk
      have hS_empty : S = ∅ := by simpa using hU.symm
      subst hS_empty; simp
    · rcases hk with ⟨C, -, hU, hC_diam⟩
      have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
      let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin k ↦ diam (C i))
      have hM_lt : M < diam S := (Finset.sup'_lt_iff _).mpr fun i _ ↦ hC_diam i
      set δ : ℝ := diam S - M
      have hδ_pos : 0 < δ := sub_pos.mpr hM_lt
      let D : Fin k → Set E := fun i₀ ↦
        {z : E | ∃ (w : Fin k → ℝ) (a : Fin k → E),
          (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (1 / (k : ℝ) ≤ w i₀) ∧
          (∀ i, w i ≠ 0 → a i ∈ convexHull ℝ (C i)) ∧ z = ∑ i, w i • a i}
      have hCS : ∀ i, C i ⊆ S := fun i ↦ hU ▸ subset_iUnion C i
      have hD_sub : ∀ i₀, D i₀ ⊆ convexHull ℝ S := by
        rintro i₀ z ⟨w, a, hw0, hw1, -, ha, rfl⟩
        rw [← sum_filter_smul_ne_zero w a]
        exact (convex_convexHull ℝ S).sum_mem (fun i _ ↦ hw0 i)
          ((sum_filter_ne_zero w).trans hw1)
          fun i hi ↦ convexHull_mono (hCS i) (ha i (Finset.mem_filter.mp hi).2)
      refine IsBorsukCover.borsukNumber_le (isBounded_convexHull.mpr hS) ⟨D, ?_, fun i₀ ↦ ?_⟩
      · intro z hz
        obtain ⟨i₀, w, a, hw0, hw1, hwi₀, ha, rfl⟩ := mem_convexHull_partition_repr hk_pos hU hz
        exact mem_iUnion.mpr ⟨i₀, w, a, hw0, hw1, hwi₀, ha, rfl⟩
      · have hk_pos_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
        have hgap_pos : 0 < (1 / (k : ℝ)) ^ 2 * δ := by positivity
        refine ⟨(isBounded_convexHull.mpr hS).subset (hD_sub i₀), ?_⟩
        refine (diam_le_of_forall_dist_le (C := diam S - (1 / (k : ℝ)) ^ 2 * δ)
          (sub_nonneg.mpr ?_) fun z hz z' hz' ↦ ?_).trans_lt ?_
        · have h01 : 0 ≤ 1 / (k : ℝ) := by positivity
          have h1k : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk_pos) hk_pos_real.le
          have hsq : (1 / (k : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ h01 h1k
          have hM_nn : 0 ≤ M := (diam_nonneg (s := C ⟨0, hk_pos⟩)).trans
            (Finset.le_sup' (fun j ↦ diam (C j)) (Finset.mem_univ ⟨0, hk_pos⟩))
          have hδ_le : δ ≤ diam S := sub_le_self _ hM_nn
          nlinarith [hδ_le]
        · rcases hz with ⟨w, a, hw0, hw1, hwi₀, ha, rfl⟩
          rcases hz' with ⟨w', a', hw0', hw1', hwi₀', ha', rfl⟩
          exact dist_convexHull_partition_piece_le hS hk_pos hCS
            (fun i ↦ Finset.le_sup' (fun j ↦ diam (C j)) (Finset.mem_univ i)) rfl hδ_pos.le
            hw0 hw1 hwi₀ ha hw0' hw1' hwi₀' ha'
        · rw [convexHull_diam]; linarith
  · have hSne : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      exact hS (h ▸ Bornology.isBounded_empty)
    have hch_unbdd : ¬ Bornology.IsBounded (convexHull ℝ S) := fun h ↦
      hS (h.subset (subset_convexHull ℝ S))
    rw [borsukNumber_eq_top_of_nonempty_of_diam_eq_zero (hSne.mono (subset_convexHull ℝ S))
        (diam_eq_zero_of_unbounded hch_unbdd),
      borsukNumber_eq_top_of_nonempty_of_diam_eq_zero hSne (diam_eq_zero_of_unbounded hS)]

/-- `PaperLib.Metric.borsukNumber` is invariant under taking the closed convex hull in any real
seminormed space. -/
theorem borsukNumber_closure_convexHull_eq (S : Set E) :
    borsukNumber (closure (convexHull ℝ S)) = borsukNumber S := by
  rw [borsukNumber_closure_eq, borsukNumber_convexHull_eq]

end Normed

end PaperLib.Metric

namespace PaperLib.EuclideanSpace

/-- `PaperLib.EuclideanSpace.IsBorsukCover` coincides with `PaperLib.Metric.IsBorsukCover`. -/
theorem isBorsukCover_iff_metric {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    PaperLib.EuclideanSpace.IsBorsukCover A k ↔ PaperLib.Metric.IsBorsukCover A k := by
  rw [PaperLib.EuclideanSpace.isBorsukCover_iff, PaperLib.Metric.isBorsukCover_iff]

/-- `PaperLib.EuclideanSpace.IsBorsukPartition` coincides with
`PaperLib.Metric.IsBorsukPartition`. -/
theorem isBorsukPartition_iff_metric {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    PaperLib.EuclideanSpace.IsBorsukPartition A k ↔ PaperLib.Metric.IsBorsukPartition A k := by
  rw [PaperLib.EuclideanSpace.isBorsukPartition_iff, PaperLib.Metric.isBorsukPartition_iff]

end PaperLib.EuclideanSpace

namespace PaperLib.Metric

/-- For every bounded set `S` of positive diameter in `EuclideanSpace ℝ (Fin n)`, its metric
Borsuk number is bounded above by `PaperLib.EuclideanSpace.borsukNumber n`. -/
theorem borsukNumber_le_euclideanSpace_borsukNumber {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : Bornology.IsBounded S) (hdiam : 0 < _root_.Metric.diam S) :
    PaperLib.Metric.borsukNumber S ≤ (PaperLib.EuclideanSpace.borsukNumber n : ℕ∞) :=
  borsukNumber_le_card <| (PaperLib.EuclideanSpace.isBorsukPartition_iff_metric S _).mp
    ((PaperLib.EuclideanSpace.mem_borsukAdmissibleSet_iff n _).mp
      (PaperLib.EuclideanSpace.borsukNumber_mem_borsukAdmissibleSet n) S hS hdiam)

end PaperLib.Metric

/-! ### Section 2: Homothetic Covering Number, Boltyanski–Gohberg, and Rogers–Zong Bound -/

namespace PaperLib.Convex

open _root_.Convex

section HomotheticCovering

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **homothetic covering number** `PaperLib.Convex.homotheticCoveringNumber K` in `ℕ∞`: the
infimum over `lam ∈ (0, 1)` of the minimum number of translates of `lam • K` needed to cover `K`.
-/
noncomputable def homotheticCoveringNumber (K : Set E) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ lam ∈ Ioo (0 : ℝ) 1, m = coveringNumberBy K (lam • K)}

/-- Definitional unfolding of `PaperLib.Convex.homotheticCoveringNumber`. -/
theorem homotheticCoveringNumber_def (K : Set E) :
    homotheticCoveringNumber K =
      sInf {m : ℕ∞ | ∃ lam ∈ Ioo (0 : ℝ) 1, m = coveringNumberBy K (lam • K)} := by
  rfl

/-- Upper bound on `PaperLib.Convex.homotheticCoveringNumber K` from any contraction ratio
`lam ∈ (0, 1)`. -/
theorem homotheticCoveringNumber_le_coveringNumberBy (K : Set E) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    homotheticCoveringNumber K ≤ coveringNumberBy K (lam • K) :=
  sInf_le ⟨lam, hlam, rfl⟩

/-- Characterization of `PaperLib.Convex.homotheticCoveringNumber K ≤ m` for `m : ℕ`. -/
theorem homotheticCoveringNumber_le_coe_iff {K : Set E} {m : ℕ} :
    homotheticCoveringNumber K ≤ (m : ℕ∞) ↔
      ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ X : Finset E, X.card ≤ m ∧ K ⊆ ⋃ x ∈ X, (x +ᵥ (lam • K)) := by
  constructor
  · intro hle
    by_contra hno
    push Not at hno
    have hge : ((m + 1 : ℕ) : ℕ∞) ≤ homotheticCoveringNumber K := by
      refine le_sInf ?_
      rintro a ⟨lam, hlam, rfl⟩
      by_contra hlt
      have hcov : coveringNumberBy K (lam • K) ≤ (m : ℕ∞) := by
        cases hc : coveringNumberBy K (lam • K) with
        | top => simp [hc] at hlt
        | coe k =>
          rw [hc] at hlt
          have hk_lt : k < m + 1 := by exact_mod_cast lt_of_not_ge hlt
          exact_mod_cast Nat.lt_succ_iff.mp hk_lt
      obtain ⟨X, hX_card, hX_cov⟩ := coveringNumberBy_le_coe_iff.mp hcov
      exact hno lam hlam X hX_card hX_cov
    exact not_lt.mpr (hge.trans hle) (by exact_mod_cast Nat.lt_succ_self m)
  · rintro ⟨lam, hlam, X, hcard, hcov⟩
    exact (homotheticCoveringNumber_le_coveringNumberBy K hlam).trans
      (coveringNumberBy_le_coe_iff.mpr ⟨X, hcard, hcov⟩)

/-- Finiteness characterization of `PaperLib.Convex.homotheticCoveringNumber K`. -/
theorem homotheticCoveringNumber_lt_top_iff {K : Set E} :
    homotheticCoveringNumber K < ⊤ ↔
      ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ X : Finset E, K ⊆ ⋃ x ∈ X, (x +ᵥ (lam • K)) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp h.ne
    obtain ⟨lam, hlam, X, -, hcov⟩ := homotheticCoveringNumber_le_coe_iff.mp hm.symm.le
    exact ⟨lam, hlam, X, hcov⟩
  · rintro ⟨lam, hlam, X, hcov⟩
    exact lt_of_le_of_lt
      (homotheticCoveringNumber_le_coe_iff.mpr ⟨lam, hlam, X, le_rfl, hcov⟩)
      (ENat.natCast_lt_top X.card)

/-- `PaperLib.Convex.homotheticCoveringNumber K = 0` if and only if `K = ∅`. -/
theorem homotheticCoveringNumber_eq_zero_iff {K : Set E} :
    homotheticCoveringNumber K = 0 ↔ K = ∅ := by
  rw [← nonpos_iff_eq_zero, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl,
    homotheticCoveringNumber_le_coe_iff]
  constructor
  · rintro ⟨lam, -, X, hX0, hcov⟩
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hX0)] at hcov
    exact subset_empty_iff.mp (by simpa using hcov)
  · rintro rfl
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ∅, le_rfl, empty_subset _⟩

@[simp]
theorem homotheticCoveringNumber_empty : homotheticCoveringNumber (∅ : Set E) = 0 :=
  homotheticCoveringNumber_eq_zero_iff.mpr rfl

/-- Translation invariance of `PaperLib.Convex.homotheticCoveringNumber`. -/
theorem homotheticCoveringNumber_vadd (v : E) (K : Set E) :
    homotheticCoveringNumber (v +ᵥ K) = homotheticCoveringNumber K := by
  have hsmul : ∀ lam : ℝ, lam • (v +ᵥ K) = (lam • v) +ᵥ (lam • K) := fun lam ↦ by
    ext y; simp only [mem_smul_set, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨_, ⟨k, hk, hvk⟩, hy⟩ ↦ ⟨lam • k, ⟨k, hk, rfl⟩, by rw [← hy, ← hvk, smul_add]⟩,
      fun ⟨_, ⟨k, hk, hlk⟩, hy⟩ ↦ ⟨v + k, ⟨k, hk, rfl⟩, by rw [← hy, ← hlk, smul_add]⟩⟩
  simp only [homotheticCoveringNumber_def, hsmul, coveringNumberBy_vadd_left,
    coveringNumberBy_vadd_right]

/-- Affine-equivalence invariance of `PaperLib.Convex.homotheticCoveringNumber`. -/
theorem homotheticCoveringNumber_image {F : Type*} [AddCommGroup F] [Module ℝ F]
    (e : E ≃ᵃ[ℝ] F) (K : Set E) :
    homotheticCoveringNumber (e '' K) = homotheticCoveringNumber K := by
  have hsmul : ∀ lam : ℝ,
      lam • (e '' K) = ((lam - 1) • e 0) +ᵥ (e '' (lam • K)) := fun lam ↦ by
    have he : ∀ x : E, e x = e.linear x + e 0 := fun x ↦ by
      simpa [vadd_eq_add] using e.map_vadd (0 : E) x
    ext y; simp only [mem_smul_set, Set.mem_image, mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨e (lam • x), ⟨lam • x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      rw [he x, he (lam • x), map_smul, smul_add, sub_smul, one_smul]; abel
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨e x, ⟨x, hx, rfl⟩, ?_⟩
      rw [he x, he (lam • x), map_smul, smul_add, sub_smul, one_smul]; abel
  have hcov : ∀ lam : ℝ,
      coveringNumberBy (e '' K) (lam • (e '' K)) = coveringNumberBy K (lam • K) := fun lam ↦ by
    rw [hsmul lam, coveringNumberBy_vadd_right, coveringNumberBy_image]
  simp only [homotheticCoveringNumber_def, hcov]

end Module

/-- Equality of `PaperLib.Convex.homotheticCoveringNumber` and
`Convex.coveringNumberBy K (interior K)` for every compact convex body `K` in a nontrivial real
normed space. -/
theorem homotheticCoveringNumber_eq_coveringNumber_interior {E : Type*} [Nontrivial E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty) :
    homotheticCoveringNumber K = coveringNumberBy K (interior K) := by
  cases eq_or_ne (coveringNumberBy K (interior K)) ⊤ with
  | inl htop =>
    exfalso
    exact (pointIlluminationNumber_lt_top hK_conv hK_comp hK_int).ne
      ((pointIlluminationNumber_eq_coveringNumber_interior hK_conv hK_comp hK_int).trans htop)
  | inr hfin =>
    refine le_antisymm ?_ ?_
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
      have h2 := ((boltyanski_martini_soltan_tfae hK_conv hK_comp hK_int m).out 2 3).mp hm.symm.le
      exact (homotheticCoveringNumber_le_coe_iff.mpr h2).trans hm.le
    · by_cases hht : homotheticCoveringNumber K = ⊤
      · rw [hht]; exact le_top
      · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hht
        have h2 := homotheticCoveringNumber_le_coe_iff.mp hm.symm.le
        have h3 := ((boltyanski_martini_soltan_tfae hK_conv hK_comp hK_int m).out 2 3).mpr h2
        exact h3.trans hm.le

/-- Equality of `PaperLib.Convex.homotheticCoveringNumber` and `Convex.pointIlluminationNumber` for
every compact convex body `K` in a nontrivial real normed space. -/
theorem homotheticCoveringNumber_eq_pointIlluminationNumber {E : Type*} [Nontrivial E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty) :
    homotheticCoveringNumber K = pointIlluminationNumber K := by
  rw [homotheticCoveringNumber_eq_coveringNumber_interior hK_conv hK_comp hK_int,
    pointIlluminationNumber_eq_coveringNumber_interior hK_conv hK_comp hK_int]

end HomotheticCovering

end PaperLib.Convex

namespace PaperLib.Metric

/-- **Boltyanski–Gohberg homothetic covering bound**: for any bounded subset `S` of positive
diameter in a real normed space `E`, `PaperLib.Metric.borsukNumber S` is at most the homothetic
covering number of `closure (convexHull ℝ S)`. -/
theorem borsukNumber_le_homotheticCoveringNumber_closure_convexHull {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hS : Bornology.IsBounded S)
    (hdiam : 0 < diam S) :
    borsukNumber S ≤ PaperLib.Convex.homotheticCoveringNumber (closure (convexHull ℝ S)) := by
  let K : Set E := closure (convexHull ℝ S)
  have hK_bdd : Bornology.IsBounded K := (isBounded_convexHull.mpr hS).closure
  have hK_diam : diam K = diam S := by
    dsimp only [K]
    rw [← closedConvexHull_eq_closure_convexHull]
    exact TauCeti.diam_closedConvexHull
  refine le_sInf ?_
  rintro _ ⟨lam, hlam, rfl⟩
  refine le_iInf₂ fun X hX ↦ ?_
  let e : Fin X.card ≃ X := X.equivFin.symm
  refine IsBorsukCover.borsukNumber_le hS ⟨fun i ↦ (e i : E) +ᵥ (lam • K), ?_, fun i ↦ ?_⟩
  · intro x hxS
    have hxK : x ∈ K := subset_closure (subset_convexHull ℝ S hxS)
    rcases mem_iUnion₂.mp (hX hxK) with ⟨v, hvX, hxv⟩
    exact mem_iUnion.mpr ⟨X.equivFin ⟨v, hvX⟩, by simpa [e] using hxv⟩
  · refine ⟨(hK_bdd.smul₀ lam).vadd _, ?_⟩
    rw [diam_vadd, diam_smul₀, Real.norm_eq_abs, abs_of_pos hlam.1, hK_diam]
    exact mul_lt_of_lt_one_left hdiam hlam.2

/-- Interior-covering corollary of `borsukNumber_le_homotheticCoveringNumber_closure_convexHull`
when `closure (convexHull ℝ S)` is compact with nonempty interior. -/
theorem borsukNumber_le_coveringNumber_interior_closure_convexHull {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (hK_comp : IsCompact (closure (convexHull ℝ S)))
    (hK_int : (interior (closure (convexHull ℝ S))).Nonempty) (hdiam : 0 < diam S) :
    borsukNumber S ≤
      _root_.Convex.coveringNumberBy (closure (convexHull ℝ S))
        (interior (closure (convexHull ℝ S))) := by
  have : Nontrivial E := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hdiam.ne' (diam_subsingleton fun x _ y _ ↦ Subsingleton.elim x y)
  have hS_bdd : Bornology.IsBounded S :=
    hK_comp.isBounded.subset (subset_convexHull ℝ S |>.trans subset_closure)
  rw [← PaperLib.Convex.homotheticCoveringNumber_eq_coveringNumber_interior
    (convex_convexHull ℝ S).closure hK_comp hK_int]
  exact borsukNumber_le_homotheticCoveringNumber_closure_convexHull hS_bdd hdiam

end PaperLib.Metric

namespace PaperLib.Convex

open _root_.Convex

section RogersZongSymmetric

open MeasureTheory

private lemma exists_homothetic_cover_rogers_zong_symmetric {n : ℕ} [NeZero n]
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsConvexBody C)
    (hsym : ∃ c : EuclideanSpace ℝ (Fin n), c +ᵥ (-C) = C) :
    ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ X : Finset (EuclideanSpace ℝ (Fin n)),
      X.card ≤ Nat.floor ((2 : ℝ) ^ n * rogersZongFactor n) ∧
        C ⊆ ⋃ x ∈ X, (x +ᵥ (lam • C)) := by
  let R : ℝ := (2 : ℝ) ^ n * rogersZongFactor n
  let k : ℕ := Nat.floor R
  have hR_lt : R < (k : ℝ) + 1 := Nat.lt_floor_add_one R
  let f : ℝ → ℝ := fun lam ↦ rogersZongFactor n * ((1 + lam) / lam) ^ n
  have hf_at_one : f 1 = R := by dsimp only [f, R]; norm_num [mul_comm]
  have hf_cont : ContinuousAt f 1 := by dsimp only [f]; fun_prop (disch := norm_num)
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := _root_.Metric.continuousAt_iff.mp hf_cont ((k : ℝ) + 1 - R)
    (sub_pos.mpr hR_lt)
  let lam : ℝ := 1 - min (1 / 2 : ℝ) (δ / 2)
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith [min_le_left (1 / 2 : ℝ) (δ / 2)]
  have hlam_lt : lam < 1 := by
    dsimp only [lam]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hδ_pos)]
  have hlam_dist : dist lam 1 < δ := by
    rw [Real.dist_eq]
    dsimp only [lam]
    rw [show 1 - min (1 / 2 : ℝ) (δ / 2) - 1 = -min (1 / 2 : ℝ) (δ / 2) by ring, abs_neg,
      abs_of_nonneg (le_min (by norm_num) (half_pos hδ_pos).le)]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hf_lt : f lam < (k : ℝ) + 1 := by
    have h1 := hδ_lt hlam_dist
    rw [Real.dist_eq, hf_at_one, abs_lt] at h1
    linarith [h1.2]
  obtain ⟨X, hX_cov, hX_card⟩ := exists_finset_cover_rogers_zong hC (hC.smul hlam_pos.ne')
  have hvol_num : volume.real (C - lam • C) ≤ (1 + lam) ^ n * volume.real C := by
    have h1 := volumeReal_sub_smul_le hC.convex hC.isCompact hlam_pos.le
    rw [volumeReal_sub_self_eq_two_pow_mul_of_centrally_symmetric hC.convex hsym,
      finrank_euclideanSpace_fin, mul_div_cancel_left₀ _ (pow_ne_zero n (by norm_num))] at h1
    exact h1
  have hvol_den : volume.real (lam • C) = lam ^ n * volume.real C := by
    rw [volumeReal_smul_nonneg hlam_pos.le, finrank_euclideanSpace_fin]
  have hcard_lt : (X.card : ℝ) < (k : ℝ) + 1 := by
    refine hX_card.trans_lt (lt_of_le_of_lt ?_ hf_lt)
    rw [hvol_den]
    refine mul_le_mul_of_nonneg_left ?_ (rogersZongFactor_nonneg n)
    rw [div_pow, div_le_div_iff₀ (mul_pos (pow_pos hlam_pos n) hC.volumeReal_pos)
      (pow_pos hlam_pos n)]
    calc volume.real (C - lam • C) * lam ^ n
        ≤ ((1 + lam) ^ n * volume.real C) * lam ^ n :=
          mul_le_mul_of_nonneg_right hvol_num (pow_nonneg hlam_pos.le n)
      _ = (1 + lam) ^ n * (lam ^ n * volume.real C) := by ring
  have hcard_le : X.card ≤ k := by
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hcard_lt : (X.card : ℕ) < k + 1)
  exact ⟨lam, ⟨hlam_pos, hlam_lt⟩, X, hcard_le, hX_cov⟩

/-- **Rogers–Zong symmetric homothetic covering bound**: for `[NeZero n]` and every centrally
symmetric convex body `C` in `EuclideanSpace ℝ (Fin n)`,
`PaperLib.Convex.homotheticCoveringNumber C ≤ Nat.floor (2 ^ n * rogersZongFactor n)`. -/
theorem homotheticCoveringNumber_le_two_pow_mul_rogersZongFactor {n : ℕ} [NeZero n]
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsConvexBody C)
    (hsym : ∃ c : EuclideanSpace ℝ (Fin n), c +ᵥ (-C) = C) :
    homotheticCoveringNumber C ≤ (Nat.floor ((2 : ℝ) ^ n * rogersZongFactor n) : ℕ∞) :=
  homotheticCoveringNumber_le_coe_iff.mpr (exists_homothetic_cover_rogers_zong_symmetric hC hsym)

/-- **Rogers–Zong symmetric interior-translate covering bound**: for `[NeZero n]` and every
centrally symmetric convex body `C` in `EuclideanSpace ℝ (Fin n)`,
`Convex.coveringNumberBy C (interior C) ≤ Nat.floor (2 ^ n * rogersZongFactor n)`. -/
theorem coveringNumberBy_le_two_pow_mul_rogersZongFactor {n : ℕ} [NeZero n]
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsConvexBody C)
    (hsym : ∃ c : EuclideanSpace ℝ (Fin n), c +ᵥ (-C) = C) :
    coveringNumberBy C (interior C) ≤ (Nat.floor ((2 : ℝ) ^ n * rogersZongFactor n) : ℕ∞) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨0, _root_.EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1,
      fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, NeZero.pos n⟩) h⟩⟩
  rw [← homotheticCoveringNumber_eq_coveringNumber_interior hC.convex hC.isCompact
    hC.nonempty_interior]
  exact homotheticCoveringNumber_le_two_pow_mul_rogersZongFactor hC hsym

/-- Real-valued bound for the finite homothetic covering number of a centrally symmetric convex
body: `((PaperLib.Convex.homotheticCoveringNumber C).toNat : ℝ) ≤ 2 ^ n * rogersZongFactor n`,
together with finiteness `PaperLib.Convex.homotheticCoveringNumber C ≠ ⊤`. -/
theorem homotheticCoveringNumber_ne_top_and_toNat_le_two_pow_mul_rogersZongFactor
    {n : ℕ} [NeZero n] {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsConvexBody C)
    (hsym : ∃ c : EuclideanSpace ℝ (Fin n), c +ᵥ (-C) = C) :
    homotheticCoveringNumber C ≠ ⊤ ∧
      ((homotheticCoveringNumber C).toNat : ℝ) ≤ (2 : ℝ) ^ n * rogersZongFactor n := by
  have hle := homotheticCoveringNumber_le_two_pow_mul_rogersZongFactor hC hsym
  have hne : homotheticCoveringNumber C ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  refine ⟨hne, ?_⟩
  have hnat : (homotheticCoveringNumber C).toNat ≤
      Nat.floor ((2 : ℝ) ^ n * rogersZongFactor n) := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]
    exact hle
  exact (Nat.cast_le.mpr hnat).trans
    (Nat.floor_le (mul_nonneg (by positivity) (rogersZongFactor_nonneg n)))

/-- Corollary of the Rogers–Zong symmetric bound for `Convex.IsCenteredSymmetricConvexBody`. -/
theorem homotheticCoveringNumber_le_two_pow_mul_rogersZongFactor_of_symmetric {n : ℕ} [NeZero n]
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCenteredSymmetricConvexBody C) :
    homotheticCoveringNumber C ≤ (Nat.floor ((2 : ℝ) ^ n * rogersZongFactor n) : ℕ∞) :=
  homotheticCoveringNumber_le_two_pow_mul_rogersZongFactor
    ⟨hC.convex, _root_.Metric.isCompact_of_isClosed_isBounded hC.isClosed hC.isBounded,
      ⟨0, hC.zero_mem_interior⟩⟩
    ⟨0, by ext x; simp [hC.neg_mem_iff]⟩

end RogersZongSymmetric

end PaperLib.Convex
