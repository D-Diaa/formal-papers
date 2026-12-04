/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure
public import PaperLib.Probability.Combinatorics.BinarySearchTree.AncestorBounds

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Quantile

/-!
# Infinite Sequential Binary Search Trees and Subtree-Size Limits

This module develops subtree-size limit profiles `ProbabilityTheory.IsSubtreeSizeLimit`, the
stabilizing infinite sequential binary search tree `ProbabilityTheory.infiniteBst` on `ℕ → α`,
infinite ancestor bounds and interval gaps (`infiniteBstLeftBound`, `infiniteBstRightBound`,
`infiniteBstGap`), Borel measurability on `ℕ → ℝ`, and Devroye's almost-sure completeness and
subtree-size limit theorem under infinite product measures `Measure.infinitePi (fun _ ↦ m)` for
atomless Borel probability measures `m` on `ℝ`, all proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `ProbabilityTheory.IsSubtreeSizeLimit`: predicate for normalized prefix-additive binary-word
  profiles `ψ : List Bool → ℝ` satisfying `ψ [] = 1`, `ψ w ∈ [0, 1]`, and
  `ψ w = ψ (w ++ [false]) + ψ (w ++ [true])`.
- `ProbabilityTheory.infiniteBst`: infinite sequential binary search tree built from `y : ℕ → α`
  by finite-prefix stabilization.
- `ProbabilityTheory.infiniteBstLeftBound`, `ProbabilityTheory.infiniteBstRightBound`,
  `ProbabilityTheory.infiniteBstGap`: infinite left/right ancestor bounds starting from `(0, 1)`
  and their interval gap.

## Main results

- `ProbabilityTheory.IsSubtreeSizeLimit.antitone_prefix`,
  `ProbabilityTheory.isSubtreeSizeLimit_half_pow`, `ProbabilityTheory.isSubtreeSizeLimit_dyadic`:
  prefix antitonicity and balanced dyadic subtree-size limit profiles.
- `ProbabilityTheory.getWord?_ofSeq_range_mono`, `ProbabilityTheory.infiniteBst_eq_some_iff`,
  `ProbabilityTheory.infiniteBst_isSome_iff`,
  `ProbabilityTheory.infiniteBst_eq_getWord?_of_mem_wordDom`,
  `ProbabilityTheory.infiniteBstLeftBound_eq_bstLeftBound`,
  `ProbabilityTheory.infiniteBstRightBound_eq_bstRightBound`: finite-prefix monotonicity and
  stabilization identities.
- `ProbabilityTheory.measurable_infiniteBstLeftBound`,
  `ProbabilityTheory.measurable_infiniteBstRightBound`,
  `ProbabilityTheory.measurable_infiniteBstGap`: Borel measurability of infinite ancestor bounds
  and gaps on `ℕ → ℝ`.
- `ProbabilityTheory.ae_injective_and_mem_Ioo_infinitePi`,
  `ProbabilityTheory.ae_infiniteBst_isSome_infinitePi`,
  `ProbabilityTheory.ae_isSubtreeSizeLimit_infiniteBstGap`,
  `ProbabilityTheory.ae_infiniteBst_devroye`: almost-sure injectivity, `(0, 1)`-range, full
  word occupancy, and subtree-size limit property under `m^ℕ`.

## Implementation notes

Paired 1-to-1.

## References

- L. Devroye, *A note on the height of binary search trees*, J. ACM **33** (1986), no. 3,
  489–498, `doi:10.1145/5925.5930`.
- M. Drmota, *Random Trees: An Interplay between Combinatorics and Probability*, Springer, 2009,
  `doi:10.1007/978-3-211-75357-6`.
- R. Grübel and U. Rösler, *Asymptotic distribution theory for Hoare's selection algorithm*,
  Adv. in Appl. Probab. **28** (1996), no. 1, 252–269, `doi:10.1017/s000186780002735x`.
- H. M. Mahmoud, *Evolution of Random Search Trees*, John Wiley & Sons, 1992.

## Tags

binary search tree, infinite search tree, subtree-size limit, Devroye theorem, product measure
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

section SubtreeSizeLimitSpace

/-- Subtree-size limit profile `ψ : List Bool → ℝ` satisfying `ψ [] = 1`, `ψ w ∈ [0, 1]`, and
`ψ w = ψ (w ++ [false]) + ψ (w ++ [true])`. -/
@[expose] def IsSubtreeSizeLimit (ψ : List Bool → ℝ) : Prop :=
  ψ [] = 1 ∧ (∀ w, ψ w ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ w, ψ w = ψ (w ++ [false]) + ψ (w ++ [true])

/-- Definitional unfolding of `ProbabilityTheory.IsSubtreeSizeLimit`. -/
theorem isSubtreeSizeLimit_def (ψ : List Bool → ℝ) :
    IsSubtreeSizeLimit ψ =
      (ψ [] = 1 ∧ (∀ w, ψ w ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ w, ψ w = ψ (w ++ [false]) + ψ (w ++ [true])) := rfl

/-- Characterization of `ProbabilityTheory.IsSubtreeSizeLimit`. -/
theorem isSubtreeSizeLimit_iff {ψ : List Bool → ℝ} :
    IsSubtreeSizeLimit ψ ↔
      ψ [] = 1 ∧ (∀ w, ψ w ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ w, ψ w = ψ (w ++ [false]) + ψ (w ++ [true]) := Iff.rfl

/-- Every subtree-size limit profile is antitone with respect to word prefixes. -/
theorem IsSubtreeSizeLimit.antitone_prefix {ψ : List Bool → ℝ} (hψ : IsSubtreeSizeLimit ψ)
    {u v : List Bool} (hpre : u <+: v) : ψ v ≤ ψ u := by
  rcases hpre with ⟨d, rfl⟩
  induction d using List.reverseRecOn with
  | nil => simp
  | append_singleton d b ih =>
    rw [← List.append_assoc]
    have hsplit := hψ.2.2 (u ++ d)
    have h0 := (hψ.2.1 (u ++ d ++ [false])).1
    have h1 := (hψ.2.1 (u ++ d ++ [true])).1
    cases b <;> linarith

/-- The balanced dyadic profile `w ↦ (1 / 2) ^ w.length` belongs to `IsSubtreeSizeLimit`. -/
theorem isSubtreeSizeLimit_half_pow :
    IsSubtreeSizeLimit (fun w : List Bool ↦ (1 / 2 : ℝ) ^ w.length) := by
  refine ⟨by simp, fun w ↦ ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩, fun w ↦ ?_⟩
  simp only [List.length_append, List.length_singleton, pow_add, pow_one]
  ring

/-- The balanced dyadic profile `w ↦ ((2 : ℝ) ^ w.length)⁻¹` belongs to `IsSubtreeSizeLimit`. -/
theorem isSubtreeSizeLimit_dyadic :
    IsSubtreeSizeLimit (fun w : List Bool ↦ ((2 : ℝ) ^ w.length)⁻¹) := by
  convert isSubtreeSizeLimit_half_pow using 1
  ext w
  rw [one_div, inv_pow]

end SubtreeSizeLimitSpace

section InfiniteBst

/-- Infinite sequential binary search tree built from an infinite sequence `y : ℕ → α` by finite
prefix stabilization. -/
@[expose] noncomputable def infiniteBst {α : Type*} [LinearOrder α] (y : ℕ → α)
    (w : List Bool) : Option α := by
  classical
  exact if h : ∃ K : ℕ, w ∈ (BinaryTree.ofSeq ((List.range K).map y)).wordDom then
    (BinaryTree.ofSeq ((List.range (Nat.find h)).map y)).getWord? w
  else none

/-- Infinite left ancestor bound of `y : ℕ → ℝ` at `w` starting from `(0, 1)`. -/
@[expose] noncomputable def infiniteBstLeftBound (y : ℕ → ℝ) (w : List Bool) : ℝ :=
  (BinaryTree.wordMapBounds 0 1 (infiniteBst y) w).1

/-- Definitional unfolding of `ProbabilityTheory.infiniteBstLeftBound`. -/
theorem infiniteBstLeftBound_def (y : ℕ → ℝ) (w : List Bool) :
    infiniteBstLeftBound y w = (BinaryTree.wordMapBounds 0 1 (infiniteBst y) w).1 := rfl

/-- At the empty word, `infiniteBstLeftBound y [] = 0`. -/
@[simp]
theorem infiniteBstLeftBound_nil (y : ℕ → ℝ) : infiniteBstLeftBound y [] = 0 := rfl

/-- Infinite right ancestor bound of `y : ℕ → ℝ` at `w` starting from `(0, 1)`. -/
@[expose] noncomputable def infiniteBstRightBound (y : ℕ → ℝ) (w : List Bool) : ℝ :=
  (BinaryTree.wordMapBounds 0 1 (infiniteBst y) w).2

/-- Definitional unfolding of `ProbabilityTheory.infiniteBstRightBound`. -/
theorem infiniteBstRightBound_def (y : ℕ → ℝ) (w : List Bool) :
    infiniteBstRightBound y w = (BinaryTree.wordMapBounds 0 1 (infiniteBst y) w).2 := rfl

/-- At the empty word, `infiniteBstRightBound y [] = 1`. -/
@[simp]
theorem infiniteBstRightBound_nil (y : ℕ → ℝ) : infiniteBstRightBound y [] = 1 := rfl

/-- Infinite ancestor interval gap `infiniteBstRightBound y w - infiniteBstLeftBound y w`. -/
@[expose] noncomputable def infiniteBstGap (y : ℕ → ℝ) (w : List Bool) : ℝ :=
  infiniteBstRightBound y w - infiniteBstLeftBound y w

/-- Definitional unfolding of `ProbabilityTheory.infiniteBstGap`. -/
theorem infiniteBstGap_def (y : ℕ → ℝ) (w : List Bool) :
    infiniteBstGap y w = infiniteBstRightBound y w - infiniteBstLeftBound y w := rfl

/-- At the empty word, `infiniteBstGap y [] = 1`. -/
@[simp]
theorem infiniteBstGap_nil (y : ℕ → ℝ) : infiniteBstGap y [] = 1 := by
  simp [infiniteBstGap]

/-- Extending the prefix length from `K₁` to `K₂ ≥ K₁` preserves all occupied node labels. -/
theorem getWord?_ofSeq_range_mono {α : Type*} [LinearOrder α] {y : ℕ → α} {K₁ K₂ : ℕ}
    (hK : K₁ ≤ K₂) {w : List Bool} {a : α}
    (hw : (BinaryTree.ofSeq ((List.range K₁).map y)).getWord? w = some a) :
    (BinaryTree.ofSeq ((List.range K₂).map y)).getWord? w = some a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
  rw [List.range_add, List.map_append]
  exact BinaryTree.getWord?_ofSeq_append_of_eq_some hw _

/-- `infiniteBst y w = some a` iff some finite prefix tree assigns `a` at `w`. -/
theorem infiniteBst_eq_some_iff {α : Type*} [LinearOrder α] {y : ℕ → α} {w : List Bool}
    {a : α} :
    infiniteBst y w = some a ↔
      ∃ K : ℕ, (BinaryTree.ofSeq ((List.range K).map y)).getWord? w = some a := by
  classical
  dsimp [infiniteBst]
  constructor
  · intro h
    split_ifs at h with hex
    exact ⟨Nat.find hex, h⟩
  · rintro ⟨K, hK⟩
    have hex : ∃ M : ℕ, w ∈ (BinaryTree.ofSeq ((List.range M).map y)).wordDom :=
      ⟨K, BinaryTree.mem_wordDom.mpr (by simp [hK])⟩
    simp only [hex, ↓reduceDIte]
    have hfind := Nat.find_spec hex
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (BinaryTree.mem_wordDom.mp hfind)
    have hle : Nat.find hex ≤ K := Nat.find_min' hex (BinaryTree.mem_wordDom.mpr (by simp [hK]))
    have hbK := getWord?_ofSeq_range_mono hle hb
    rw [hb]
    exact hK.symm.trans hbK |>.symm

/-- `(infiniteBst y w).isSome` iff `w` belongs to `wordDom` of some finite prefix tree. -/
theorem infiniteBst_isSome_iff {α : Type*} [LinearOrder α] {y : ℕ → α} {w : List Bool} :
    (infiniteBst y w).isSome ↔
      ∃ K : ℕ, w ∈ (BinaryTree.ofSeq ((List.range K).map y)).wordDom := by
  simp only [Option.isSome_iff_exists, infiniteBst_eq_some_iff, BinaryTree.mem_wordDom]
  exact ⟨fun ⟨a, K, h⟩ ↦ ⟨K, a, h⟩, fun ⟨K, a, h⟩ ↦ ⟨a, K, h⟩⟩

/-- Whenever `w` is occupied at prefix `K`, `infiniteBst y w` agrees with the prefix lookup. -/
theorem infiniteBst_eq_getWord?_of_mem_wordDom {α : Type*} [LinearOrder α] {y : ℕ → α} {K : ℕ}
    {w : List Bool} (hw : w ∈ (BinaryTree.ofSeq ((List.range K).map y)).wordDom) :
    infiniteBst y w = (BinaryTree.ofSeq ((List.range K).map y)).getWord? w := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (BinaryTree.mem_wordDom.mp hw)
  rw [ha]
  exact infiniteBst_eq_some_iff.mpr ⟨K, ha⟩

/-- Finite-prefix stabilization for `infiniteBstLeftBound`. -/
theorem infiniteBstLeftBound_eq_bstLeftBound {y : ℕ → ℝ} {K : ℕ} {w : List Bool}
    (hpre : ∀ v, v <+: w → v ≠ w → v ∈ (BinaryTree.ofSeq ((List.range K).map y)).wordDom) :
    infiniteBstLeftBound y w = (BinaryTree.ofSeq ((List.range K).map y)).bstLeftBound w := by
  rw [infiniteBstLeftBound_def, BinaryTree.bstLeftBound_def,
    BinaryTree.bstBoundsAux_eq_wordMapBounds]
  exact congrArg Prod.fst
    (BinaryTree.wordMapBounds_congr 0 1 fun v hv hne ↦
      infiniteBst_eq_getWord?_of_mem_wordDom (hpre v hv hne))

/-- Finite-prefix stabilization for `infiniteBstRightBound`. -/
theorem infiniteBstRightBound_eq_bstRightBound {y : ℕ → ℝ} {K : ℕ} {w : List Bool}
    (hpre : ∀ v, v <+: w → v ≠ w → v ∈ (BinaryTree.ofSeq ((List.range K).map y)).wordDom) :
    infiniteBstRightBound y w = (BinaryTree.ofSeq ((List.range K).map y)).bstRightBound w := by
  rw [infiniteBstRightBound_def, BinaryTree.bstRightBound_def,
    BinaryTree.bstBoundsAux_eq_wordMapBounds]
  exact congrArg Prod.snd
    (BinaryTree.wordMapBounds_congr 0 1 fun v hv hne ↦
      infiniteBst_eq_getWord?_of_mem_wordDom (hpre v hv hne))

private def MeasurableOpt {Ω : Type*} [MeasurableSpace Ω] (F : Ω → Option ℝ) : Prop :=
  MeasurableSet {ω | (F ω).isSome} ∧ Measurable fun ω ↦ (F ω).getD 0

private def treeChild (b : Bool) : BinaryTree ℝ → BinaryTree ℝ
  | .nil => .nil
  | .node _ l r => if b then r else l

private lemma treeChild_getWord? (b : Bool) (t : BinaryTree ℝ) (v : List Bool) :
    (treeChild b t).getWord? v = t.getWord? (b :: v) := by
  cases t with
  | nil => simp [treeChild]
  | node a l r => cases b <;> simp [treeChild]

private lemma bstInsert_getWord?_nil (t : BinaryTree ℝ) (x : ℝ) :
    ((t.bstInsert x).getWord? []).isSome = true ∧
      ((t.bstInsert x).getWord? []).getD 0 =
        if (t.getWord? []).isSome then (t.getWord? []).getD 0 else x := by
  cases t with
  | nil => simp
  | node a l r =>
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · rw [BinaryTree.bstInsert_node_lt l r hlt]; simp
    · rw [BinaryTree.bstInsert_node_eq]; simp
    · rw [BinaryTree.bstInsert_node_gt l r hgt]; simp

private lemma bstInsert_getWord?_cons (t : BinaryTree ℝ) (x : ℝ) (b : Bool) (u : List Bool) :
    (t.bstInsert x).getWord? (b :: u) =
      if (t.getWord? []).isSome ∧
          (if b then (t.getWord? []).getD 0 < x else x < (t.getWord? []).getD 0) then
        ((treeChild b t).bstInsert x).getWord? u
      else
        t.getWord? (b :: u) := by
  cases t with
  | nil => cases b <;> simp
  | node a l r =>
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · rw [BinaryTree.bstInsert_node_lt l r hlt]
      cases b <;> simp [treeChild, hlt, not_lt_of_gt hlt]
    · rw [BinaryTree.bstInsert_node_eq]
      cases b <;> simp
    · rw [BinaryTree.bstInsert_node_gt l r hgt]
      cases b <;> simp [treeChild, hgt, not_lt_of_gt hgt]

private lemma measurableOpt_bstInsert {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : Measurable f) (w : List Bool) :
    ∀ {T : Ω → BinaryTree ℝ},
      (∀ u : List Bool, MeasurableOpt fun ω ↦ (T ω).getWord? u) →
      MeasurableOpt fun ω ↦ ((T ω).bstInsert (f ω)).getWord? w := by
  induction w with
  | nil =>
    intro T hT
    refine ⟨?_, ?_⟩
    · have huniv : {ω : Ω | (((T ω).bstInsert (f ω)).getWord? []).isSome} = Set.univ := by
        ext ω
        simpa using (bstInsert_getWord?_nil (T ω) (f ω)).1
      rw [huniv]
      exact MeasurableSet.univ
    · have heq : (fun ω ↦ (((T ω).bstInsert (f ω)).getWord? []).getD 0) =
          fun ω ↦ if ((T ω).getWord? []).isSome then ((T ω).getWord? []).getD 0 else f ω :=
        funext fun ω ↦ (bstInsert_getWord?_nil (T ω) (f ω)).2
      rw [heq]
      exact Measurable.ite (hT []).1 (hT []).2 hf
  | cons b u ih =>
    intro T hT
    have hroot := hT []
    let shiftT : Ω → BinaryTree ℝ := fun ω ↦ treeChild b (T ω)
    have hshift : ∀ v : List Bool, MeasurableOpt fun ω ↦ (shiftT ω).getWord? v := fun v ↦ by
      have heq : (fun ω ↦ (shiftT ω).getWord? v) = fun ω ↦ (T ω).getWord? (b :: v) :=
        funext fun ω ↦ treeChild_getWord? b (T ω) v
      simpa only [heq] using hT (b :: v)
    have hrec := ih hshift
    let route : Set Ω :=
      {ω | ((T ω).getWord? []).isSome ∧
        if b then ((T ω).getWord? []).getD 0 < f ω
        else f ω < ((T ω).getWord? []).getD 0}
    have hroute : MeasurableSet route := by
      have hr_eq : route = {ω | ((T ω).getWord? []).isSome} ∩
          {ω | if b then ((T ω).getWord? []).getD 0 < f ω
               else f ω < ((T ω).getWord? []).getD 0} := rfl
      rw [hr_eq]
      refine hroot.1.inter ?_
      cases b
      · exact measurableSet_lt hf hroot.2
      · exact measurableSet_lt hroot.2 hf
    have hlookup : ∀ ω, ((T ω).bstInsert (f ω)).getWord? (b :: u) =
        if ω ∈ route then ((shiftT ω).bstInsert (f ω)).getWord? u
        else (T ω).getWord? (b :: u) := fun ω ↦
      bstInsert_getWord?_cons (T ω) (f ω) b u
    refine ⟨?_, ?_⟩
    · have heq : {ω | (((T ω).bstInsert (f ω)).getWord? (b :: u)).isSome} =
          (route ∩ {ω | (((shiftT ω).bstInsert (f ω)).getWord? u).isSome}) ∪
            (routeᶜ ∩ {ω | ((T ω).getWord? (b :: u)).isSome}) := by
        ext ω
        change (((T ω).bstInsert (f ω)).getWord? (b :: u)).isSome = true ↔ _
        rw [hlookup ω]
        by_cases hω : ω ∈ route <;> simp [hω]
      rw [heq]
      exact (hroute.inter hrec.1).union (hroute.compl.inter (hT (b :: u)).1)
    · have heq : (fun ω ↦ (((T ω).bstInsert (f ω)).getWord? (b :: u)).getD 0) =
          fun ω ↦ if ω ∈ route then (((shiftT ω).bstInsert (f ω)).getWord? u).getD 0
            else ((T ω).getWord? (b :: u)).getD 0 := by
        ext ω
        rw [hlookup ω]
        by_cases hω : ω ∈ route <;> simp [hω]
      rw [heq]
      exact Measurable.ite hroute hrec.2 (hT (b :: u)).2

private lemma measurableOpt_ofSeq_range (K : ℕ) (w : List Bool) :
    MeasurableOpt fun y : ℕ → ℝ ↦ (BinaryTree.ofSeq ((List.range K).map y)).getWord? w := by
  induction K generalizing w with
  | zero => exact ⟨by simp, measurable_const⟩
  | succ K ih =>
    have heq : (fun y : ℕ → ℝ ↦ (BinaryTree.ofSeq ((List.range (K + 1)).map y)).getWord? w) =
        fun y ↦ ((BinaryTree.ofSeq ((List.range K).map y)).bstInsert (y K)).getWord? w := by
      ext y
      rw [List.range_succ, List.map_append, List.map_singleton, BinaryTree.ofSeq_append_singleton]
    rw [heq]
    exact measurableOpt_bstInsert (measurable_pi_apply K) w ih

private lemma measurableOpt_infiniteBst (w : List Bool) :
    MeasurableOpt fun y : ℕ → ℝ ↦ infiniteBst y w := by
  refine ⟨?_, ?_⟩
  · have heq : {y : ℕ → ℝ | (infiniteBst y w).isSome} =
        ⋃ K : ℕ, {y | ((BinaryTree.ofSeq ((List.range K).map y)).getWord? w).isSome} := by
      ext y; simp [infiniteBst_isSome_iff]
    rw [heq]
    exact MeasurableSet.iUnion fun K ↦ (measurableOpt_ofSeq_range K w).1
  · refine measurable_of_tendsto_metrizable
      (fun K ↦ (measurableOpt_ofSeq_range K w).2) (tendsto_pi_nhds.mpr fun y ↦ ?_)
    by_cases hocc : (infiniteBst y w).isSome
    · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hocc
      obtain ⟨K₀, hK₀⟩ := infiniteBst_eq_some_iff.mp ha
      dsimp only
      rw [ha]
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop K₀).mono fun K hK ↦ ?_)
      dsimp only
      rw [getWord?_ofSeq_range_mono hK hK₀]
    · have hnone : infiniteBst y w = none := Option.not_isSome_iff_eq_none.mp hocc
      dsimp only
      rw [hnone]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun K ↦ ?_)
      have hK_none : (BinaryTree.ofSeq ((List.range K).map y)).getWord? w = none := by
        rw [← Option.not_isSome_iff_eq_none]
        intro hs
        exact hocc (infiniteBst_isSome_iff.mpr ⟨K, BinaryTree.mem_wordDom.mpr hs⟩)
      simp [hK_none]

private lemma wordMapBounds_cons_eq {α : Type*} (l₀ r₀ : α) (g : List Bool → Option α)
    (b : Bool) (w : List Bool) :
    BinaryTree.wordMapBounds l₀ r₀ g (b :: w) =
      match g [] with
      | none => (l₀, r₀)
      | some a =>
        if b then BinaryTree.wordMapBounds a r₀ (fun v ↦ g (true :: v)) w
        else BinaryTree.wordMapBounds l₀ a (fun v ↦ g (false :: v)) w := by
  cases hg0 : g [] with
  | none =>
    let g' : List Bool → Option α
      | [] => none
      | c :: u => g (c :: u)
    have hcongr : BinaryTree.wordMapBounds l₀ r₀ g (b :: w) =
        BinaryTree.wordMapBounds l₀ r₀ g' (b :: w) :=
      BinaryTree.wordMapBounds_congr l₀ r₀ fun v _ _ ↦ by
        cases v with
        | nil => exact hg0
        | cons _ _ => rfl
    exact hcongr
  | some a =>
    let g' : List Bool → Option α
      | [] => some a
      | c :: u => g (c :: u)
    have hcongr : BinaryTree.wordMapBounds l₀ r₀ g (b :: w) =
        BinaryTree.wordMapBounds l₀ r₀ g' (b :: w) :=
      BinaryTree.wordMapBounds_congr l₀ r₀ fun v _ _ ↦ by
        cases v with
        | nil => exact hg0
        | cons _ _ => rfl
    cases b <;> exact hcongr

private lemma measurable_wordMapBounds {Ω : Type*} [MeasurableSpace Ω] (w : List Bool) :
    ∀ {l₀ r₀ : Ω → ℝ} {g : Ω → List Bool → Option ℝ},
      Measurable l₀ → Measurable r₀ → (∀ u, MeasurableOpt fun ω ↦ g ω u) →
      Measurable fun ω ↦ BinaryTree.wordMapBounds (l₀ ω) (r₀ ω) (g ω) w := by
  induction w with
  | nil =>
    intro l₀ r₀ g hl₀ hr₀ _
    exact hl₀.prodMk hr₀
  | cons b w ih =>
    intro l₀ r₀ g hl₀ hr₀ hg
    have hroot := hg []
    have heq : (fun ω ↦ BinaryTree.wordMapBounds (l₀ ω) (r₀ ω) (g ω) (b :: w)) =
        fun ω ↦ if (g ω []).isSome then
          if b then
            BinaryTree.wordMapBounds ((g ω []).getD 0) (r₀ ω) (fun v ↦ g ω (true :: v)) w
          else
            BinaryTree.wordMapBounds (l₀ ω) ((g ω []).getD 0) (fun v ↦ g ω (false :: v)) w
        else (l₀ ω, r₀ ω) := by
      funext ω
      rw [wordMapBounds_cons_eq]
      cases hg0 : g ω [] <;> cases b <;> simp
    rw [heq]
    refine Measurable.ite hroot.1 ?_ (hl₀.prodMk hr₀)
    cases b
    · simpa using ih hl₀ hroot.2 fun u ↦ hg (false :: u)
    · simpa using ih hroot.2 hr₀ fun u ↦ hg (true :: u)

/-- Borel measurability of `y ↦ infiniteBstLeftBound y w` on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_infiniteBstLeftBound (w : List Bool) :
    Measurable fun y : ℕ → ℝ ↦ infiniteBstLeftBound y w :=
  continuous_fst.measurable.comp
    (measurable_wordMapBounds w measurable_const measurable_const measurableOpt_infiniteBst)

/-- Borel measurability of `y ↦ infiniteBstRightBound y w` on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_infiniteBstRightBound (w : List Bool) :
    Measurable fun y : ℕ → ℝ ↦ infiniteBstRightBound y w :=
  continuous_snd.measurable.comp
    (measurable_wordMapBounds w measurable_const measurable_const measurableOpt_infiniteBst)

/-- Borel measurability of `y ↦ infiniteBstGap y w` on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_infiniteBstGap (w : List Bool) :
    Measurable fun y : ℕ → ℝ ↦ infiniteBstGap y w :=
  (measurable_infiniteBstRightBound w).sub (measurable_infiniteBstLeftBound w)

end InfiniteBst

section AlmostSureCompleteness

private lemma ae_pair_not_mem_infinitePi (m : Measure ℝ) [IsProbabilityMeasure m]
    {B : Set (ℝ × ℝ)} (hB_meas : MeasurableSet B)
    (hslice : ∀ x : ℝ, m (Prod.mk x ⁻¹' B) = 0) :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ ↦ m), ∀ i j : ℕ, i ≠ j → (y i, y j) ∉ B := by
  have hB_null : (m.prod m) B = 0 := by
    rw [Measure.prod_apply hB_meas]
    simp_rw [hslice]
    simp
  have hp : ∀ p : ℕ × ℕ, ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ ↦ m),
      p.1 ≠ p.2 → (y p.1, y p.2) ∉ B := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne ↦ absurd hij hne
    · have hpull : (Measure.infinitePi fun _ : ℕ ↦ m) {y | (y i, y j) ∈ B} = 0 := by
        have hm : Measurable fun y : ℕ → ℝ ↦ (y i, y j) :=
          (measurable_pi_apply i).prodMk (measurable_pi_apply j)
        rw [show {y : ℕ → ℝ | (y i, y j) ∈ B} = (fun y : ℕ → ℝ ↦ (y i, y j)) ⁻¹' B from rfl,
          ← Measure.map_apply hm hB_meas, Measure.infinitePi_map_eval_prod hij, hB_null]
      have hae_B : ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ ↦ m), (y i, y j) ∉ B := by
        rw [ae_iff]; simp only [Classical.not_not]; exact hpull
      filter_upwards [hae_B] with y hy _
      exact hy
  filter_upwards [ae_all_iff.mpr hp] with y hy i j hij
  exact hy (i, j) hij

private lemma ae_injective_infinitePi (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ ↦ m), Function.Injective y := by
  have hdiag_meas : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hslice : ∀ x : ℝ, m (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0 := fun x ↦ by
    have : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} := by ext z; simp [eq_comm]
    rw [this, measure_singleton]
  filter_upwards [ae_pair_not_mem_infinitePi m hdiag_meas hslice] with y hy i j heq
  by_contra hne
  exact hy i j hne heq

/-- Under `m^ℕ` with atomless `m` supported on `[0, 1]`, almost every sequence is injective and
takes values in `(0, 1)`. -/
theorem ae_injective_and_mem_Ioo_infinitePi (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] (hm : m (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ ↦ m),
      Function.Injective y ∧ ∀ k : ℕ, y k ∈ Set.Ioo (0 : ℝ) 1 := by
  have hm_Ioo : m (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    have hsub : (Set.Ioo (0 : ℝ) 1)ᶜ ⊆ (Set.Icc (0 : ℝ) 1)ᶜ ∪ {(0 : ℝ)} ∪ {(1 : ℝ)} := by
      intro x hx
      simp only [mem_compl_iff, mem_Ioo, mem_union, mem_Icc, mem_singleton_iff] at hx ⊢
      by_cases h01 : 0 ≤ x ∧ x ≤ 1
      · rcases eq_or_lt_of_le h01.1 with rfl | h0
        · exact Or.inl (Or.inr rfl)
        · rcases eq_or_lt_of_le h01.2 with rfl | h1
          · exact Or.inr rfl
          · exact absurd ⟨h0, h1⟩ hx
      · exact Or.inl (Or.inl h01)
    exact measure_mono_null hsub (measure_union_null (measure_union_null hm (measure_singleton 0))
      (measure_singleton 1))
  have hk_all : ∀ k : ℕ, ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ ↦ m), y k ∈ Set.Ioo (0 : ℝ) 1 := by
    intro k
    have hpull : (Measure.infinitePi fun _ : ℕ ↦ m) {y | y k ∉ Set.Ioo (0 : ℝ) 1} = 0 := by
      have : {y : ℕ → ℝ | y k ∉ Set.Ioo (0 : ℝ) 1} = (fun y : ℕ → ℝ ↦ y k) ⁻¹' (Ioo 0 1)ᶜ := rfl
      rw [this, ← Measure.map_apply (measurable_pi_apply k) measurableSet_Ioo.compl,
        Measure.infinitePi_map_eval _ k, hm_Ioo]
    exact ae_iff.mpr hpull
  filter_upwards [ae_injective_infinitePi m, ae_all_iff.mpr hk_all] with y hinj hIoo
  exact ⟨hinj, hIoo⟩

private lemma ae_dense_unit_infinitePi :
    ∀ᵐ u ∂(Measure.infinitePi fun _ : ℕ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∀ k : ℕ, u k ∈ Set.Ioo (0 : ℝ) 1) ∧
        ∀ (K : ℕ) (p q : ℚ), (0 : ℝ) < p → (p : ℝ) < q → (q : ℝ) < 1 →
          ∃ n ≥ K, u n ∈ Set.Ioo (p : ℝ) q := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have _ : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hcompl : μ₀ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    simp [μ₀, Measure.restrict_apply measurableSet_Icc.compl]
  have hae_Ioo := ae_injective_and_mem_Ioo_infinitePi μ₀ hcompl
  have hrat : ∀ t : ℕ × ℚ × ℚ, ∀ᵐ u ∂(Measure.infinitePi fun _ : ℕ ↦ μ₀),
      (0 : ℝ) < t.2.1 → (t.2.1 : ℝ) < t.2.2 → (t.2.2 : ℝ) < 1 →
        ∃ n ≥ t.1, u n ∈ Set.Ioo (t.2.1 : ℝ) t.2.2 := by
    rintro ⟨K, p, q⟩
    by_cases hpq : (0 : ℝ) < p ∧ (p : ℝ) < q ∧ (q : ℝ) < 1
    · rcases hpq with ⟨hp0, hpq, hq1⟩
      let S : Set (ℕ → ℝ) := {u | ∀ n ≥ K, u n ∉ Set.Ioo (p : ℝ) q}
      have hμ_Ioo : μ₀ (Set.Ioo (p : ℝ) q) = ENNReal.ofReal ((q : ℝ) - p) := by
        rw [Measure.restrict_apply measurableSet_Ioo,
          inter_eq_left.mpr (Ioo_subset_Icc_self.trans (Icc_subset_Icc hp0.le hq1.le)),
          Real.volume_Ioo]
      have hμ_compl : μ₀ (Set.Ioo (p : ℝ) q)ᶜ = ENNReal.ofReal (1 - ((q : ℝ) - p)) := by
        rw [prob_compl_eq_one_sub measurableSet_Ioo, hμ_Ioo, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub 1 (by linarith)]
      have hS_le : ∀ N : ℕ,
          (Measure.infinitePi fun _ : ℕ ↦ μ₀) S ≤
            ENNReal.ofReal ((1 - ((q : ℝ) - p)) ^ N) := by
        intro N
        let F : Finset ℕ := Finset.Ico K (K + N)
        have hsub : S ⊆ Set.pi (F : Set ℕ) (fun _ ↦ (Set.Ioo (p : ℝ) q)ᶜ) := fun u hu n hn ↦
          hu n (Finset.mem_Ico.mp hn).1
        refine (measure_mono hsub).trans ?_
        rw [Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_Ioo.compl), Finset.prod_const,
          Nat.card_Ico, Nat.add_sub_cancel_left, hμ_compl,
          ENNReal.ofReal_pow (by linarith)]
      have hlim : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((1 - ((q : ℝ) - p)) ^ N)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith))
      have hS0 : (Measure.infinitePi fun _ : ℕ ↦ μ₀) S = 0 :=
        le_antisymm (ge_of_tendsto' hlim hS_le) (by positivity)
      have hae_S : ∀ᵐ u ∂(Measure.infinitePi fun _ : ℕ ↦ μ₀), u ∉ S := by
        rw [ae_iff]; simp only [Classical.not_not]; exact hS0
      filter_upwards [hae_S] with u hu _ _ _
      change ¬ ∀ n ≥ K, u n ∉ Set.Ioo (p : ℝ) q at hu
      push Not at hu
      exact hu
    · exact Eventually.of_forall fun _ h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hpq
  filter_upwards [hae_Ioo, ae_all_iff.mpr hrat] with u hu hrat'
  exact ⟨hu.2, fun K p q h1 h2 h3 ↦ hrat' (K, p, q) h1 h2 h3⟩

private lemma infiniteBst_isSome_of_dense {u : ℕ → ℝ}
    (hu_Ioo : ∀ k : ℕ, u k ∈ Set.Ioo (0 : ℝ) 1)
    (hdense : ∀ (K : ℕ) (p q : ℚ), (0 : ℝ) < p → (p : ℝ) < q → (q : ℝ) < 1 →
      ∃ n ≥ K, u n ∈ Set.Ioo (p : ℝ) q) (w : List Bool) :
    (infiniteBst u w).isSome := by
  induction w using List.reverseRecOn with
  | nil =>
    obtain ⟨n, _, _⟩ := hdense 0 (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
    refine infiniteBst_isSome_iff.mpr ⟨n + 1, ?_⟩
    have hne : ((List.range (n + 1)).map u) ≠ [] := by simp
    cases h : BinaryTree.ofSeq ((List.range (n + 1)).map u) with
    | nil => exact absurd (BinaryTree.ofSeq_eq_nil_iff.mp h) hne
    | node _ _ _ => simp
  | append_singleton v b ih =>
    -- Step 1: Stabilize all proper prefixes of `v ++ [b]` at some prefix length `K`.
    obtain ⟨K, hK⟩ := infiniteBst_isSome_iff.mp ih
    let T_fn (m : ℕ) := BinaryTree.ofSeq ((List.range m).map u)
    have hbst (m : ℕ) : BinaryTree.IsBstOn 0 1 (T_fn m) :=
      BinaryTree.isBstOn_ofSeq fun z hz ↦ by
        rcases List.mem_map.mp hz with ⟨k, _, rfl⟩; exact hu_Ioo k
    have hpre (m : ℕ) (hm : K ≤ m) :
        ∀ p, p <+: v ++ [b] → p ≠ v ++ [b] → p ∈ (T_fn m).wordDom := by
      intro p hp hne
      have hpv : p <+: v := by
        rcases hp with ⟨s, hs⟩
        induction s using List.reverseRecOn with
        | nil => rw [List.append_nil] at hs; exact absurd hs hne
        | append_singleton s' _ _ =>
          rw [← List.append_assoc] at hs
          exact ⟨s', List.append_inj_left' hs rfl⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      dsimp [T_fn]
      rw [List.range_add, List.map_append]
      exact BinaryTree.wordDom_ofSeq_append_subset _ _ (BinaryTree.wordDom_prefix_closed hpv hK)
    -- Step 2: Pick a later index `n ≥ K` whose value `u n` falls inside `(L, R)`.
    set L := (T_fn K).bstLeftBound (v ++ [b])
    set R := (T_fn K).bstRightBound (v ++ [b])
    have hbnds := (hbst K).bounds_lt (v ++ [b])
    have hLR : L < R := hbnds.2.1
    have hL0 : 0 ≤ L := hbnds.1
    have hR1 : R ≤ 1 := hbnds.2.2
    obtain ⟨p, hpL, hp_mid⟩ := exists_rat_btwn (show L < (L + R) / 2 by linarith)
    obtain ⟨q, hq_mid, hqR⟩ := exists_rat_btwn (show (L + R) / 2 < R by linarith)
    obtain ⟨n, hnK, hun⟩ :=
      hdense K p q (by linarith) (by exact_mod_cast hp_mid.trans hq_mid) (by linarith)
    -- Step 3: Conclude `v ++ [b]` is occupied by index `n + 1`.
    refine infiniteBst_isSome_iff.mpr ⟨n + 1, ?_⟩
    by_cases h_already : v ++ [b] ∈ (T_fn n).wordDom
    · rw [List.range_succ, List.map_append, List.map_singleton]
      exact BinaryTree.wordDom_ofSeq_append_subset _ _ h_already
    · have hstep : T_fn (n + 1) = (T_fn n).bstInsert (u n) := by
        dsimp [T_fn]
        rw [List.range_succ, List.map_append, List.map_singleton,
          BinaryTree.ofSeq_append_singleton]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnK
      have hLn : (T_fn (K + d)).bstLeftBound (v ++ [b]) = L := by
        dsimp [T_fn, L]
        rw [List.range_add, List.map_append]
        exact BinaryTree.bstLeftBound_ofSeq_append (hpre K le_rfl) _
      have hRn : (T_fn (K + d)).bstRightBound (v ++ [b]) = R := by
        dsimp [T_fn, R]
        rw [List.range_add, List.map_append]
        exact BinaryTree.bstRightBound_ofSeq_append (hpre K le_rfl) _
      change v ++ [b] ∈ (T_fn (K + d + 1)).wordDom
      rw [hstep]
      refine (hbst (K + d)).mem_wordDom_bstInsert (hpre (K + d) (Nat.le_add_right K d))
        h_already ?_
      rw [← BinaryTree.bstLeftBound_def, ← BinaryTree.bstRightBound_def, hLn, hRn]
      exact ⟨hpL.trans hun.1, hun.2.trans hqR⟩

private lemma measurableSet_denseUnit :
    MeasurableSet
      {u : ℕ → ℝ | (∀ k : ℕ, u k ∈ Set.Ioo (0 : ℝ) 1) ∧
        ∀ (K : ℕ) (p q : ℚ), (0 : ℝ) < p → (p : ℝ) < q → (q : ℝ) < 1 →
          ∃ n ≥ K, u n ∈ Set.Ioo (p : ℝ) q} := by
  have heq_set : {u : ℕ → ℝ | (∀ k : ℕ, u k ∈ Set.Ioo (0 : ℝ) 1) ∧
        ∀ (K : ℕ) (p q : ℚ), (0 : ℝ) < p → (p : ℝ) < q → (q : ℝ) < 1 →
          ∃ n ≥ K, u n ∈ Set.Ioo (p : ℝ) q} =
      (⋂ k : ℕ, (fun u : ℕ → ℝ ↦ u k) ⁻¹' Set.Ioo (0 : ℝ) 1) ∩
        ⋂ (K : ℕ) (p : ℚ) (q : ℚ), {u : ℕ → ℝ | (0 : ℝ) < p → (p : ℝ) < q → (q : ℝ) < 1 →
          ∃ n ≥ K, u n ∈ Set.Ioo (p : ℝ) q} := by
    ext u; simp [Set.mem_iInter]
  rw [heq_set]
  refine (MeasurableSet.iInter fun k ↦ measurableSet_Ioo.preimage (measurable_pi_apply k)).inter
    (MeasurableSet.iInter fun K ↦ MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun q ↦ ?_)
  by_cases h : (0 : ℝ) < p ∧ (p : ℝ) < q ∧ (q : ℝ) < 1
  · have heq_u : {u : ℕ → ℝ | (0 : ℝ) < p → (p : ℝ) < q → (q : ℝ) < 1 →
          ∃ n ≥ K, u n ∈ Set.Ioo (p : ℝ) q} =
        ⋃ n : ℕ, if K ≤ n then (fun u : ℕ → ℝ ↦ u n) ⁻¹' Set.Ioo (p : ℝ) q else ∅ := by
      ext u
      simp only [h.1, h.2.1, h.2.2, forall_const, mem_ofPred, mem_iUnion]
      refine ⟨fun ⟨n, hn, hun⟩ ↦ ⟨n, by simp [hn, hun]⟩, fun ⟨n, hn⟩ ↦ ?_⟩
      by_cases hkn : K ≤ n
      · simp only [hkn, ↓reduceIte, mem_preimage] at hn
        exact ⟨n, hkn, hn⟩
      · simp [hkn] at hn
    rw [heq_u]
    refine MeasurableSet.iUnion fun n ↦ ?_
    by_cases hkn : K ≤ n <;> simp only [hkn, ↓reduceIte]
    · exact measurableSet_Ioo.preimage (measurable_pi_apply n)
    · exact MeasurableSet.empty
  · have : {u : ℕ → ℝ | (0 : ℝ) < p → (p : ℝ) < q → (q : ℝ) < 1 →
        ∃ n ≥ K, u n ∈ Set.Ioo (p : ℝ) q} = Set.univ := by
      ext u; simp only [mem_ofPred, mem_univ, iff_true]
      intro h1 h2 h3; exact absurd ⟨h1, h2, h3⟩ h
    rw [this]; exact MeasurableSet.univ

/-- Under `m^ℕ` for any atomless Borel probability measure `m` on `ℝ`, almost surely every binary
word `w` is eventually occupied in `infiniteBst y`. -/
theorem ae_infiniteBst_isSome_infinitePi (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ ↦ m), ∀ w : List Bool, (infiniteBst y w).isSome := by
  -- Step 1: Push forward `m^ℕ` along `cdf m` to the uniform product measure and pull back density.
  let Φ : (ℕ → ℝ) → (ℕ → ℝ) := fun y n ↦ cdf m (y n)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun n ↦ (monotone_cdf m).measurable.comp (measurable_pi_apply n)
  have hΦ_map :
      (Measure.infinitePi fun _ : ℕ ↦ m).map Φ =
        Measure.infinitePi fun _ : ℕ ↦ volume.restrict (Set.Icc (0 : ℝ) 1) := by
    rw [Measure.infinitePi_map_pi _ fun _ ↦ (monotone_cdf m).measurable]
    simp_rw [m.cdf_map_eq_volume_restrict]
  have hae_dense : ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ ↦ m),
      (∀ k : ℕ, Φ y k ∈ Set.Ioo (0 : ℝ) 1) ∧
        ∀ (K : ℕ) (p q : ℚ), (0 : ℝ) < p → (p : ℝ) < q → (q : ℝ) < 1 →
          ∃ n ≥ K, Φ y n ∈ Set.Ioo (p : ℝ) q :=
    (ae_map_iff hΦ_meas.aemeasurable measurableSet_denseUnit).mp
      (hΦ_map ▸ ae_dense_unit_infinitePi)
  -- Step 2: Exclude pairs falling on a flat plateau of `cdf m`.
  let B : Set (ℝ × ℝ) := {q | q.1 < q.2 ∧ cdf m q.1 = cdf m q.2}
  have hB_meas : MeasurableSet B :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_eq_fun ((monotone_cdf m).measurable.comp measurable_fst)
        ((monotone_cdf m).measurable.comp measurable_snd))
  have hB_slice : ∀ x : ℝ, m (Prod.mk x ⁻¹' B) = 0 := fun x ↦ by
    simpa [B] using Measure.measure_plateau_eq_zero (ν := m) (y := x)
  -- Step 3: Transfer completeness from `Φ y` to `y` via strict-order invariance of `wordDom`.
  filter_upwards [ae_injective_infinitePi m, hae_dense,
    ae_pair_not_mem_infinitePi m hB_meas hB_slice] with y hinj hd hnoplat w
  have hord : ∀ i j : ℕ, cdf m (y i) < cdf m (y j) ↔ y i < y j := by
    have hf : ∀ i j : ℕ, y i < y j → cdf m (y i) < cdf m (y j) := fun i j hlt ↦ by
      have hle := monotone_cdf m hlt.le
      exact lt_of_le_of_ne hle fun heq ↦ hnoplat i j (hinj.ne_iff.mp hlt.ne) ⟨hlt, heq⟩
    intro i j
    refine ⟨fun hlt ↦ ?_, hf i j⟩
    rcases lt_trichotomy (y i) (y j) with hij | heq | hji
    · exact hij
    · rw [heq] at hlt; exact absurd hlt (lt_irrefl _)
    · exact absurd hlt (not_lt_of_gt (hf j i hji))
  have hoccΦ := infiniteBst_isSome_of_dense hd.1 hd.2 w
  obtain ⟨K, hK⟩ := infiniteBst_isSome_iff.mp hoccΦ
  refine infiniteBst_isSome_iff.mpr ⟨K, ?_⟩
  have hmap_eq : (List.range K).map (Φ y) = ((List.range K).map y).map (cdf m) := by
    rw [List.map_map]; rfl
  have hdom_eq :
      (BinaryTree.ofSeq (((List.range K).map y).map (cdf m))).wordDom =
        (BinaryTree.ofSeq ((List.range K).map y)).wordDom := by
    rw [← BinaryTree.wordDom_map (fun _ ↦ ()),
      BinaryTree.map_unit_ofSeq_map_of_lt_iff (fun a ha b hb ↦ by
        rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
        rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
        exact hord i j),
      BinaryTree.wordDom_map]
  rwa [hmap_eq, hdom_eq] at hK

private lemma isSubtreeSizeLimit_infiniteBstGap_of_complete {y : ℕ → ℝ}
    (hy_Ioo : ∀ k : ℕ, y k ∈ Set.Ioo (0 : ℝ) 1)
    (hocc : ∀ w : List Bool, (infiniteBst y w).isSome) :
    IsSubtreeSizeLimit (infiniteBstGap y) := by
  have hbnds_some : ∀ {w : List Bool} {a : ℝ}, infiniteBst y w = some a →
      0 ≤ infiniteBstLeftBound y w ∧ infiniteBstLeftBound y w < a ∧
        a < infiniteBstRightBound y w ∧ infiniteBstRightBound y w ≤ 1 := by
    intro w a ha
    obtain ⟨K, hK⟩ := infiniteBst_eq_some_iff.mp ha
    have hpre : ∀ v, v <+: w → v ≠ w →
        v ∈ (BinaryTree.ofSeq ((List.range K).map y)).wordDom :=
      fun _ hv _ ↦ BinaryTree.wordDom_prefix_closed hv
        (BinaryTree.mem_wordDom.mpr (by simp [hK]))
    rw [infiniteBstLeftBound_eq_bstLeftBound hpre, infiniteBstRightBound_eq_bstRightBound hpre]
    exact BinaryTree.bstLeftBound_ofSeq_bounds
      (fun z hz ↦ by rcases List.mem_map.mp hz with ⟨k, _, rfl⟩; exact hy_Ioo k) hK
  refine ⟨by simp, fun w ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hocc w)
    obtain ⟨h1, h2, h3, h4⟩ := hbnds_some ha
    rw [infiniteBstGap_def]
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hocc w)
    obtain ⟨hBf, hBt⟩ := BinaryTree.wordMapBounds_append_singleton 0 1 (fun p _ ↦ hocc p) ha
    simp only [infiniteBstGap_def, infiniteBstLeftBound_def, infiniteBstRightBound_def, hBf, hBt]
    ring

/-- Under `m^ℕ` for an atomless probability measure `m` supported on `[0, 1]`, almost surely
`infiniteBstGap y` belongs to `IsSubtreeSizeLimit`. -/
theorem ae_isSubtreeSizeLimit_infiniteBstGap (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] (hm : m (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ ↦ m), IsSubtreeSizeLimit (infiniteBstGap y) := by
  filter_upwards [ae_injective_and_mem_Ioo_infinitePi m hm, ae_infiniteBst_isSome_infinitePi m]
    with y hy hocc
  exact isSubtreeSizeLimit_infiniteBstGap_of_complete hy.2 hocc

/-- Devroye's combined almost-sure theorem on infinite binary search trees under `m^ℕ` for an
atomless probability measure `m` supported on `[0, 1]`. -/
theorem ae_infiniteBst_devroye (m : Measure ℝ) [IsProbabilityMeasure m]
    [NullSingletonClass m] (hm : m (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ ↦ m),
      (Function.Injective y ∧ ∀ k : ℕ, y k ∈ Set.Ioo (0 : ℝ) 1) ∧
        (∀ w : List Bool, (infiniteBst y w).isSome) ∧
        IsSubtreeSizeLimit (infiniteBstGap y) := by
  filter_upwards [ae_injective_and_mem_Ioo_infinitePi m hm, ae_infiniteBst_isSome_infinitePi m]
    with y hy hocc
  exact ⟨hy, hocc, isSubtreeSizeLimit_infiniteBstGap_of_complete hy.2 hocc⟩

end AlmostSureCompleteness

end ProbabilityTheory
