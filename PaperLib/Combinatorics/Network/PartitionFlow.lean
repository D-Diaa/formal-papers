/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Network.MultiCommodity
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Vertex Partitions, Cut-Crossing Parity, and Interflow–Interdemand Bounds

This module develops cut-crossing counts for directed walks (`TauCeti.ArrowWalk`), two-partition
parity and single-crossing characterizations, partition cut flows
(`Combinatorics.Network.cutFlow`), and inter-partition multi-commodity demands
(`Combinatorics.Network.interPartitionDemand`) on explicit arrow families `Q : V → V → Type*`
(`TauCeti.Assignment`, `TauCeti.SimplePath`, `TauCeti.pathFlowToArc`, `TauCeti.totalArcFlow`).

## Main declarations

* `Combinatorics.Network.cutCrossings`, `Combinatorics.Network.cutCrossings_def`,
  `Combinatorics.Network.cutCrossings_nil`, `Combinatorics.Network.cutCrossings_cons`,
  `Combinatorics.Network.cutCrossings_comp`, `Combinatorics.Network.cutCrossings_eq_zero_iff`,
  `Combinatorics.Network.cutCrossings_ge_ite`, `Combinatorics.Network.cutCrossings_eq_one_iff`.
* `Combinatorics.Network.twoPartition_cutCrossings_mod_two`,
  `Combinatorics.Network.twoPartition_even_cutCrossings_sub`,
  `Combinatorics.Network.twoPartition_cutCrossings_eq_one_iff`,
  `Combinatorics.Network.twoPartition_cutCrossings_eq_ite_iff`,
  `Combinatorics.Network.exists_sublist_three_vertices_iff_exists_comp`.
* `Combinatorics.Network.cutFlow`, `Combinatorics.Network.cutFlow_def`,
  `Combinatorics.Network.cutFlow_zero`, `Combinatorics.Network.cutFlow_add`,
  `Combinatorics.Network.cutFlow_sum`, `Combinatorics.Network.cutFlow_nonneg`,
  `Combinatorics.Network.cutFlow_mono`, `Combinatorics.Network.cutFlow_single`,
  `Combinatorics.Network.cutFlow_walkAssignment`, `Combinatorics.Network.cutFlow_totalArcFlow`,
  `Combinatorics.Network.cutFlow_pathFlowToArc_single`,
  `Combinatorics.Network.cutFlow_pathFlowToArc`, `Combinatorics.Network.cutFlow_pathFlowToArc_mul`.
* `Combinatorics.Network.interPartitionDemand`,
  `Combinatorics.Network.interPartitionDemand_def`,
  `Combinatorics.Network.interPartitionDemand_eq_sum_ite`,
  `Combinatorics.Network.interPartitionDemand_zero`,
  `Combinatorics.Network.interPartitionDemand_add`,
  `Combinatorics.Network.interPartitionDemand_nonneg`,
  `Combinatorics.Network.interPartitionDemand_mono`.
* `Combinatorics.Network.interPartitionDemand_le_cutFlow_pathFlowToArc`,
  `Combinatorics.Network.interPartitionDemand_le_cutFlow_totalArcFlow`,
  `Combinatorics.Network.cutFlow_pathFlowToArc_sub_interPartitionDemand_eq`,
  `Combinatorics.Network.cutFlow_pathFlowToArc_sub_interPartitionDemand_eq_mul`,
  `Combinatorics.Network.twoPartition_cutFlow_pathFlowToArc_sub_interPartitionDemand_eq_two_smul`,
  `Combinatorics.Network.cutFlow_pathFlowToArc_eq_interPartitionDemand_iff`,
  `Combinatorics.Network.twoPartition_cutFlow_pathFlowToArc_eq_interPartitionDemand_iff`.
* `Combinatorics.Network.exists_nontrivial_twoPartition_equal_fin4`,
  `Combinatorics.Network.exists_nontrivial_twoPartition_reentry_fin4`,
  `Combinatorics.Network.exists_nontrivial_threePartition_fin3`.
-/

@[expose] public section

namespace Combinatorics.Network

open Finset TauCeti

/-! ### Cut crossings along directed walks -/

section CutCrossings

variable {V : Type*} {Q : V → V → Type*} {α : Type*} [DecidableEq α] (P : V → α)

/-- Number of cut-crossing arrows `(x ⟶ y)` along a directed walk `w` with `P x ≠ P y`. -/
def cutCrossings {u v : V} (w : ArrowWalk Q u v) : ℕ :=
  w.arrows.countP fun a ↦ decide (P a.1 ≠ P a.2.1)

/-- Definitional unfolding of `Combinatorics.Network.cutCrossings`. -/
theorem cutCrossings_def {u v : V} (w : ArrowWalk Q u v) :
    cutCrossings P w = w.arrows.countP (fun a ↦ decide (P a.1 ≠ P a.2.1)) := rfl

/-- An empty walk makes zero cut crossings. -/
@[simp, grind =] theorem cutCrossings_nil (u : V) :
    cutCrossings P (ArrowWalk.nil u : ArrowWalk Q u u) = 0 := by
  simp [cutCrossings_def]

/-- Extending a walk by `e : Q x v` increases `Combinatorics.Network.cutCrossings` by `1` iff
`P x ≠ P v`. -/
@[simp, grind =] theorem cutCrossings_cons {u x v : V} (w : ArrowWalk Q u x) (e : Q x v) :
    cutCrossings P (w.cons e) = cutCrossings P w + if P x = P v then 0 else 1 := by
  by_cases h : P x = P v <;> simp [cutCrossings_def, h]

/-- Cut crossings are additive under walk concatenation. -/
@[simp, grind =] theorem cutCrossings_comp {u x v : V} (w₁ : ArrowWalk Q u x)
    (w₂ : ArrowWalk Q x v) :
    cutCrossings P (w₁.comp w₂) = cutCrossings P w₁ + cutCrossings P w₂ := by
  simp [cutCrossings_def, ArrowWalk.arrows_comp, List.countP_append]

/-- Expressing `Combinatorics.Network.cutCrossings` as `TauCeti.walkCost` of the cut-indicator
assignment. -/
theorem cutCrossings_eq_walkCost {u v : V} (w : ArrowWalk Q u v) :
    cutCrossings P w = walkCost (fun x y _ ↦ if P x ≠ P y then (1 : ℕ) else 0) w := by
  induction w with
  | nil => simp
  | @cons x y w e ih =>
    change cutCrossings P (ArrowWalk.cons w e) =
      walkCost (fun x y _ ↦ if P x ≠ P y then (1 : ℕ) else 0) (ArrowWalk.cons w e)
    rw [cutCrossings_cons, walkCost_cons, ih]
    by_cases h : P x = P y <;> simp [h]

private lemma cutCrossings_eq_zero_iff_aux {u : V} :
    ∀ {v : V} (w : ArrowWalk Q u v),
      cutCrossings P w = 0 ↔ ∀ z ∈ w.vertices, P z = P u
  | _, @Quiver.Path.nil _ .(_) _ => by simp
  | _, @Quiver.Path.cons _ .(_) _ x y w e => by
    let _ : Quiver V := ⟨Q⟩
    change cutCrossings P (ArrowWalk.cons w e) = 0 ↔
      ∀ z ∈ (ArrowWalk.cons w e).vertices, P z = P u
    rw [cutCrossings_cons, Nat.add_eq_zero_iff, cutCrossings_eq_zero_iff_aux w,
      ArrowWalk.vertices_cons, List.concat_eq_append]
    have hx : x ∈ w.vertices := @Quiver.Path.end_mem_vertices V ⟨Q⟩ u x w
    constructor
    · rintro ⟨hw, hxy⟩
      have hxy_eq : P x = P y := by
        by_contra hne
        simp [hne] at hxy
      intro z hz
      rw [List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hw z hz
      · exact hxy_eq.symm.trans (hw x hx)
    · intro h
      have hwu : ∀ z ∈ w.vertices, P z = P u := fun z hz ↦
        h z (List.mem_append_left _ hz)
      have hy : P y = P u := h y (List.mem_append_right _ (List.mem_singleton_self y))
      have hxy : P x = P y := (hwu x hx).trans hy.symm
      exact ⟨hwu, by simp [hxy]⟩

/-- A walk makes zero cut crossings iff all vertices it visits have the same `P`-image. -/
theorem cutCrossings_eq_zero_iff {u v : V} (w : ArrowWalk Q u v) :
    cutCrossings P w = 0 ↔ ∀ z ∈ w.vertices, P z = P u :=
  cutCrossings_eq_zero_iff_aux P w

/-- Any walk between vertices in distinct parts crosses the partition at least once. -/
theorem cutCrossings_ge_ite {u v : V} (w : ArrowWalk Q u v) :
    (if P u = P v then 0 else 1) ≤ cutCrossings P w := by
  split_ifs with huv
  · exact Nat.zero_le _
  · rw [Nat.one_le_iff_ne_zero]
    intro h0
    exact huv ((cutCrossings_eq_zero_iff P w).mp h0 v
      (@Quiver.Path.end_mem_vertices V ⟨Q⟩ u v w)).symm

private lemma vertices_comp_single_comp {u a b v : V} (w₁ : ArrowWalk Q u a) (e : Q a b)
    (w₂ : ArrowWalk Q b v) :
    (w₁.comp (((ArrowWalk.nil a).cons e).comp w₂)).vertices = w₁.vertices ++ w₂.vertices := by
  have hend : w₁.vertices.dropLast ++ [a] = w₁.vertices :=
    @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ u a w₁
  rw [ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp, ← List.singleton_append,
    ← List.append_assoc, hend]

/-- A walk from `u` to `v` with `P u ≠ P v` makes exactly one cut crossing iff it decomposes at a
single cut arrow `e : Q a b` (`P a = P u`, `P b = P v`) into a prefix staying in `P u` and a
suffix staying in `P v`. -/
theorem cutCrossings_eq_one_iff {u v : V} (huv : P u ≠ P v) (w : ArrowWalk Q u v) :
    cutCrossings P w = 1 ↔
      ∃ (a b : V) (e : Q a b) (w₁ : ArrowWalk Q u a) (w₂ : ArrowWalk Q b v),
        w = w₁.comp (((ArrowWalk.nil a).cons e).comp w₂) ∧
          P a = P u ∧ P b = P v ∧
          (∀ z ∈ w₁.vertices, P z = P u) ∧
          (∀ z ∈ w₂.vertices, P z = P v) := by
  constructor
  · intro h1
    induction w with
    | nil => exact absurd rfl huv
    | @cons x y w' e' ih =>
      change ArrowWalk Q u x at w'
      change Q x y at e'
      change cutCrossings P (ArrowWalk.cons w' e') = 1 at h1
      rw [cutCrossings_cons] at h1
      by_cases hxy : P x = P y
      · simp only [hxy, ↓reduceIte, add_zero] at h1
        have hux : P u ≠ P x := fun h ↦ huv (h.trans hxy)
        obtain ⟨a, b, e, w₁, w₂, rfl, hpa, hpb, hw₁, hw₂⟩ := ih hux h1
        refine ⟨a, b, e, w₁, w₂.cons e', ?_, hpa, hpb.trans hxy, hw₁, fun z hz ↦ ?_⟩
        · exact (@Quiver.Path.comp_cons V ⟨Q⟩ _ _ _ _ w₁ (((ArrowWalk.nil a).cons e).comp w₂)
            e').symm
        · rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
            List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact (hw₂ z hz).trans hxy
          · rfl
      · simp only [hxy, ↓reduceIte, Nat.add_eq_right] at h1
        have hw' : ∀ z ∈ w'.vertices, P z = P u := (cutCrossings_eq_zero_iff P w').mp h1
        have hpx : P x = P u := hw' x (@Quiver.Path.end_mem_vertices V ⟨Q⟩ u x w')
        refine ⟨x, y, e', w', ArrowWalk.nil y, rfl, hpx, rfl, hw', fun z hz ↦ ?_⟩
        simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hz
        rw [hz]
  · rintro ⟨a, b, e, w₁, w₂, rfl, hpa, hpb, hw₁, hw₂⟩
    have h1 : cutCrossings P w₁ = 0 := (cutCrossings_eq_zero_iff P w₁).mpr hw₁
    have h2 : cutCrossings P w₂ = 0 :=
      (cutCrossings_eq_zero_iff P w₂).mpr fun z hz ↦ (hw₂ z hz).trans hpb.symm
    have hab : P a ≠ P b := fun h ↦ huv (hpa.symm.trans (h.trans hpb))
    simp [cutCrossings_comp, cutCrossings_cons, h1, h2, hab]

end CutCrossings

/-! ### Two-partition parity, single-crossing, and no-reentry characterizations -/

section TwoPartition

variable {V : Type*} {Q : V → V → Type*}

/-- **Two-partition crossing parity.** Along any walk `w` from `u` to `v`, the number of crossings
of a two-partition `P : V → Bool` has parity `0` when `P u = P v` and `1` when `P u ≠ P v`. -/
theorem twoPartition_cutCrossings_mod_two (P : V → Bool) {u v : V} (w : ArrowWalk Q u v) :
    cutCrossings P w % 2 = if P u = P v then 0 else 1 := by
  induction w with
  | nil => simp
  | @cons x y w e ih =>
    change ArrowWalk Q u x at w
    change cutCrossings P (ArrowWalk.cons w e) % 2 = if P u = P y then 0 else 1
    rw [cutCrossings_cons, Nat.add_mod, ih]
    cases P u <;> cases P x <;> cases P y <;> simp

/-- For any two-partition `P : V → Bool` and walk `w` from `u` to `v`, the excess crossings
`cutCrossings P w - (if P u = P v then 0 else 1)` are even. -/
theorem twoPartition_even_cutCrossings_sub (P : V → Bool) {u v : V} (w : ArrowWalk Q u v) :
    Even (cutCrossings P w - if P u = P v then 0 else 1) := by
  rw [Nat.even_iff]
  have hge := cutCrossings_ge_ite P w
  have hmod := twoPartition_cutCrossings_mod_two P w
  split_ifs at hge hmod ⊢ <;> omega

/-- **Two-partition single-crossing decomposition.** When `P : V → Bool` separates `u` and `v`
(`P u ≠ P v`), `w` crosses the partition once iff it splits at a cut arrow `e : Q a b` with
`P a = P u` and `P b = P v` into a prefix staying in `P u` and a suffix staying in `P v` (no
re-entry into `P u`). -/
theorem twoPartition_cutCrossings_eq_one_iff (P : V → Bool) {u v : V} (huv : P u ≠ P v)
    (w : ArrowWalk Q u v) :
    cutCrossings P w = 1 ↔
      ∃ (a b : V) (e : Q a b) (w₁ : ArrowWalk Q u a) (w₂ : ArrowWalk Q b v),
        w = w₁.comp (((ArrowWalk.nil a).cons e).comp w₂) ∧
          P a = P u ∧ P b = P v ∧
          (∀ z ∈ w₁.vertices, P z = P u) ∧
          (∀ z ∈ w₂.vertices, P z = P v) :=
  cutCrossings_eq_one_iff P huv w

private lemma start_mem_dropLast_of_ne {u v : V} (w : ArrowWalk Q u v) (huv : u ≠ v) :
    u ∈ w.vertices.dropLast := by
  have h0 : w.vertices.dropLast ≠ [] := by
    intro hnil
    have hend : w.vertices.dropLast ++ [v] = w.vertices :=
      @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ u v w
    rw [hnil, List.nil_append] at hend
    have hu : u ∈ w.vertices := @Quiver.Path.start_mem_vertices V ⟨Q⟩ u v w
    rw [← hend, List.mem_singleton] at hu
    exact huv hu
  have hhead : w.vertices.dropLast.head? = some u := by
    have hend : w.vertices.dropLast ++ [v] = w.vertices :=
      @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ u v w
    have hwhead : w.vertices.head? = some u := @Quiver.Path.vertices_head? V ⟨Q⟩ u v w
    rw [← hend, List.head?_append_of_ne_nil _ h0] at hwhead
    exact hwhead
  exact List.mem_of_head? hhead

private lemma sublist_two_of_ne {u v : V} (w : ArrowWalk Q u v) (huv : u ≠ v) :
    List.Sublist [u, v] w.vertices := by
  have hend : w.vertices.dropLast ++ [v] = w.vertices :=
    @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ u v w
  rw [← hend]
  exact List.Sublist.append (List.singleton_sublist.mpr (start_mem_dropLast_of_ne w huv))
    (List.Sublist.refl [v])

private lemma exists_comp_of_sublist_two {u v a b : V} (w : ArrowWalk Q u v)
    (hab : List.Sublist [a, b] w.vertices) :
    ∃ (w₁ : ArrowWalk Q u a) (w₂ : ArrowWalk Q a b) (w₃ : ArrowWalk Q b v),
      w = w₁.comp (w₂.comp w₃) := by
  let _ : Quiver V := ⟨Q⟩
  induction w with
  | nil =>
    exfalso
    have hlen := hab.length_le
    simp at hlen
  | @cons x y w' e ih =>
    change ArrowWalk Q u x at w'
    change Q x y at e
    rw [ArrowWalk.vertices_cons, List.concat_eq_append] at hab
    rw [List.sublist_append_iff] at hab
    rcases hab with ⟨l₁, l₂, hl, h₁, h₂⟩
    rcases l₁ with _ | ⟨z₁, _ | ⟨z₂, _ | l₁'⟩⟩
    · simp only [List.nil_append] at hl
      subst hl
      have hlen := h₂.length_le
      simp at hlen
    · simp only [List.singleton_append] at hl
      injection hl with hza hzb
      subst hza
      have hbm : b ∈ [y] := h₂.subset (by simp [← hzb])
      simp only [List.mem_singleton] at hbm
      subst hbm
      have ha : a ∈ w'.vertices := h₁.subset (by simp)
      obtain ⟨w₁, w₂, rfl⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ u x w' a ha
      refine ⟨w₁, w₂.cons e, ArrowWalk.nil b, ?_⟩
      exact (@Quiver.Path.comp_cons V ⟨Q⟩ _ _ _ _ w₁ w₂ e).symm
    · simp only [List.cons_append, List.nil_append] at hl
      injection hl with hza hzb
      injection hzb with hzb' hl2
      subst hza hzb'
      obtain ⟨w₁, w₂, w₃, rfl⟩ := ih h₁
      refine ⟨w₁, w₂, w₃.cons e, ?_⟩
      exact (@Quiver.Path.comp_cons V ⟨Q⟩ _ _ _ _ w₁ (w₂.comp w₃) e).symm
    · exfalso
      have hlen := congrArg List.length hl
      simp at hlen

private lemma exists_comp_of_sublist_three {u v a b c : V} (w : ArrowWalk Q u v)
    (habc : List.Sublist [a, b, c] w.vertices) :
    ∃ (w₁ : ArrowWalk Q u a) (w₂ : ArrowWalk Q a b) (w₃ : ArrowWalk Q b c)
      (w₄ : ArrowWalk Q c v), w = w₁.comp (w₂.comp (w₃.comp w₄)) := by
  let _ : Quiver V := ⟨Q⟩
  induction w with
  | nil =>
    exfalso
    have hlen := habc.length_le
    simp at hlen
  | @cons x y w' e ih =>
    change ArrowWalk Q u x at w'
    change Q x y at e
    rw [ArrowWalk.vertices_cons, List.concat_eq_append] at habc
    rw [List.sublist_append_iff] at habc
    rcases habc with ⟨l₁, l₂, hl, h₁, h₂⟩
    rcases l₁ with _ | ⟨z₁, _ | ⟨z₂, _ | ⟨z₃, _ | l₁'⟩⟩⟩
    · simp only [List.nil_append] at hl
      subst hl
      have hlen := h₂.length_le
      simp at hlen
    · simp only [List.singleton_append] at hl
      injection hl with _ hl2
      have hlen := h₂.length_le
      rw [← hl2] at hlen
      simp at hlen
    · simp only [List.cons_append, List.nil_append] at hl
      injection hl with hza hrem
      injection hrem with hzb hl2
      subst hza hzb
      have hcm : c ∈ [y] := h₂.subset (by simp [← hl2])
      simp only [List.mem_singleton] at hcm
      subst hcm
      obtain ⟨w₁, w₂, w₃, rfl⟩ := exists_comp_of_sublist_two w' h₁
      refine ⟨w₁, w₂, w₃.cons e, ArrowWalk.nil c, ?_⟩
      exact (@Quiver.Path.comp_cons V ⟨Q⟩ _ _ _ _ w₁ (w₂.comp w₃) e).symm
    · simp only [List.cons_append, List.nil_append] at hl
      injection hl with hza hrem
      injection hrem with hzb hrem2
      injection hrem2 with hzc hl2
      subst hza hzb hzc
      obtain ⟨w₁, w₂, w₃, w₄, rfl⟩ := ih h₁
      refine ⟨w₁, w₂, w₃, w₄.cons e, ?_⟩
      exact (@Quiver.Path.comp_cons V ⟨Q⟩ _ _ _ _ w₁ (w₂.comp (w₃.comp w₄)) e).symm
    · exfalso
      have hlen := congrArg List.length hl
      simp at hlen

/-- A walk `w` visits distinct vertices `a ≠ b ≠ c` in order along `w.vertices`
(`List.Sublist [a, b, c] w.vertices`) iff `w` decomposes through `a`, `b`, and `c` as a
four-segment concatenation. -/
theorem exists_sublist_three_vertices_iff_exists_comp {u v a b c : V} (hab : a ≠ b) (hbc : b ≠ c)
    (w : ArrowWalk Q u v) :
    List.Sublist [a, b, c] w.vertices ↔
      ∃ (w₁ : ArrowWalk Q u a) (w₂ : ArrowWalk Q a b) (w₃ : ArrowWalk Q b c)
        (w₄ : ArrowWalk Q c v), w = w₁.comp (w₂.comp (w₃.comp w₄)) := by
  constructor
  · exact exists_comp_of_sublist_three w
  · rintro ⟨w₁, w₂, w₃, w₄, rfl⟩
    have ha₂ : a ∈ w₂.vertices.dropLast := start_mem_dropLast_of_ne w₂ hab
    have hb₃ : b ∈ w₃.vertices.dropLast := start_mem_dropLast_of_ne w₃ hbc
    have hc₄ : c ∈ w₄.vertices := @Quiver.Path.start_mem_vertices V ⟨Q⟩ c v w₄
    have hv : (w₁.comp (w₂.comp (w₃.comp w₄))).vertices =
        w₁.vertices.dropLast ++
          (w₂.vertices.dropLast ++ (w₃.vertices.dropLast ++ w₄.vertices)) := by
      simp
    rw [hv]
    refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
    exact List.Sublist.append (List.singleton_sublist.mpr ha₂)
      (List.Sublist.append (List.singleton_sublist.mpr hb₃)
        (List.singleton_sublist.mpr hc₄))

private lemma no_reentry_of_partition_split {α : Type*} (P : V → α) {l₁ l₂ : List V} {c₁ c₂ : α}
    (hc : c₁ ≠ c₂) (h₁ : ∀ z ∈ l₁, P z = c₁) (h₂ : ∀ z ∈ l₂, P z = c₂) :
    ¬ ∃ a b c, List.Sublist [a, b, c] (l₁ ++ l₂) ∧ P a ≠ P b ∧ P c = P a := by
  rintro ⟨a, b, c, hsub, hab, hca⟩
  rw [List.sublist_append_iff] at hsub
  rcases hsub with ⟨p₁, p₂, hp, hp₁, hp₂⟩
  rcases p₁ with _ | ⟨z₁, _ | ⟨z₂, _ | ⟨z₃, _ | p₁'⟩⟩⟩
  · simp only [List.nil_append] at hp
    subst hp
    have ha := h₂ a (hp₂.subset (by simp))
    have hb := h₂ b (hp₂.subset (by simp))
    exact hab (ha.trans hb.symm)
  · simp only [List.singleton_append] at hp
    injection hp with hza hp2
    subst hza
    have ha := h₁ a (hp₁.subset (by simp))
    have hc_mem : c ∈ p₂ := by rw [← hp2]; simp
    have hc_eq := h₂ c (hp₂.subset hc_mem)
    exact hc (ha.symm.trans (hca.symm.trans hc_eq))
  · simp only [List.cons_append, List.nil_append] at hp
    injection hp with hza hp2
    injection hp2 with hzb _
    subst hza hzb
    have ha := h₁ a (hp₁.subset (by simp))
    have hb := h₁ b (hp₁.subset (by simp))
    exact hab (ha.trans hb.symm)
  · simp only [List.cons_append, List.nil_append] at hp
    injection hp with hza hp2
    injection hp2 with hzb _
    subst hza hzb
    have ha := h₁ a (hp₁.subset (by simp))
    have hb := h₁ b (hp₁.subset (by simp))
    exact hab (ha.trans hb.symm)
  · have hlen := congrArg List.length hp
    simp at hlen

/-- **Minimal two-partition crossing iff no re-entry.** For a two-partition `P : V → Bool`, a walk
`w` from `u` to `v` achieves the lower bound `cutCrossings P w = if P u = P v then 0 else 1` iff it
never leaves a subnetwork and enters back again (no `List.Sublist [a, b, c] w.vertices` with
`P a ≠ P b` and `P c = P a`). -/
theorem twoPartition_cutCrossings_eq_ite_iff (P : V → Bool) {u v : V} (w : ArrowWalk Q u v) :
    cutCrossings P w = (if P u = P v then 0 else 1) ↔
      ¬ ∃ a b c, List.Sublist [a, b, c] w.vertices ∧ P a ≠ P b ∧ P c = P a := by
  constructor
  · intro hcut
    by_cases huv : P u = P v
    · simp only [huv, ↓reduceIte] at hcut
      have hw := (cutCrossings_eq_zero_iff P w).mp hcut
      rintro ⟨a, b, c, hsub, hab, -⟩
      exact hab ((hw a (hsub.subset (by simp))).trans (hw b (hsub.subset (by simp))).symm)
    · simp only [huv, ↓reduceIte] at hcut
      obtain ⟨a, b, e, w₁, w₂, rfl, -, -, hw₁, hw₂⟩ :=
        (twoPartition_cutCrossings_eq_one_iff P huv w).mp hcut
      rw [vertices_comp_single_comp]
      exact no_reentry_of_partition_split P huv hw₁ hw₂
  · intro hno
    induction w with
    | nil => simp
    | @cons x y w' e ih =>
      change ArrowWalk Q u x at w'
      change Q x y at e
      have hno' : ¬ ∃ a b c, List.Sublist [a, b, c] w'.vertices ∧ P a ≠ P b ∧ P c = P a := by
        rintro ⟨a, b, c, hsub, hab, hca⟩
        apply hno
        refine ⟨a, b, c, ?_, hab, hca⟩
        rw [ArrowWalk.vertices_cons, List.concat_eq_append]
        exact List.Sublist.trans hsub (List.sublist_append_left _ _)
      have ih' := ih hno'
      change cutCrossings P (ArrowWalk.cons w' e) = if P u = P y then 0 else 1
      rw [cutCrossings_cons, ih']
      by_cases hux : P u = P x <;> by_cases hxy : P x = P y
      · simp [hux, hxy]
      · have huy : P u ≠ P y := fun h ↦ hxy (hux.symm.trans h)
        simp [hux, hxy]
      · have huy : P u ≠ P y := fun h ↦ hux (h.trans hxy.symm)
        simp [hxy, huy]
      · exfalso
        have huy : P u = P y := by
          cases hpu : P u <;> cases hpx : P x <;> cases hpy : P y <;> simp_all
        have hux_ne : u ≠ x := fun h ↦ hux (congrArg P h)
        have hsub2 : List.Sublist [u, x] w'.vertices := sublist_two_of_ne w' hux_ne
        have hsub3 : List.Sublist [u, x, y] (w'.cons e).vertices := by
          rw [ArrowWalk.vertices_cons, List.concat_eq_append]
          exact List.Sublist.append hsub2 (List.Sublist.refl [y])
        exact hno ⟨u, x, y, hsub3, hux, huy.symm⟩

end TwoPartition

/-! ### Cut flows and inter-partition demands -/

section CutFlow

variable {V : Type*} (Q : V → V → Type*) {K α : Type*} [Fintype V] [∀ u v, Fintype (Q u v)]

section AddCommMonoid
variable [AddCommMonoid K] [DecidableEq α] (P : V → α)

/-- Total flow carried by an arrow assignment `f` across arrows `(u ⟶ v)` separating distinct
parts `P u ≠ P v` of a vertex partition `P : V → α`. -/
def cutFlow (f : Assignment Q K) : K :=
  ∑ u, ∑ v, if P u ≠ P v then ∑ e : Q u v, f e else 0

/-- Definitional unfolding of `Combinatorics.Network.cutFlow`. -/
theorem cutFlow_def (f : Assignment Q K) :
    cutFlow Q P f = ∑ u, ∑ v, if P u ≠ P v then ∑ e : Q u v, f e else 0 := rfl

/-- The zero assignment has zero cut flow. -/
@[simp, grind =] theorem cutFlow_zero : cutFlow Q P (0 : Assignment Q K) = 0 := by
  simp [cutFlow_def]

/-- `Combinatorics.Network.cutFlow` is additive in the arrow assignment. -/
@[simp, grind =] theorem cutFlow_add (f g : Assignment Q K) :
    cutFlow Q P (f + g) = cutFlow Q P f + cutFlow Q P g := by
  rw [cutFlow_def, cutFlow_def, cutFlow_def, ← sum_add_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp [sum_add_distrib]

/-- `Combinatorics.Network.cutFlow` commutes with finite sums of arrow assignments. -/
theorem cutFlow_sum {ι : Type*} (s : Finset ι) (f : ι → Assignment Q K) :
    cutFlow Q P (∑ i ∈ s, f i) = ∑ i ∈ s, cutFlow Q P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, cutFlow_add, ih]

/-- Nonnegative arrow assignments have nonnegative `Combinatorics.Network.cutFlow`. -/
theorem cutFlow_nonneg [PartialOrder K] [IsOrderedAddMonoid K] {f : Assignment Q K}
    (hf : 0 ≤ f) : 0 ≤ cutFlow Q P f := by
  rw [cutFlow_def]
  exact sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ by
    split_ifs
    · exact sum_nonneg fun e _ ↦ hf u v e
    · exact le_rfl

/-- Monotonicity of `Combinatorics.Network.cutFlow` in the arrow assignment. -/
@[gcongr] theorem cutFlow_mono [Preorder K] [AddLeftMono K] {f g : Assignment Q K} (h : f ≤ g) :
    cutFlow Q P f ≤ cutFlow Q P g := by
  rw [cutFlow_def, cutFlow_def]
  refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
  split_ifs
  · exact sum_le_sum fun e _ ↦ h u v e
  · exact le_rfl

/-- Cut flow of a single-arrow assignment `Assignment.single e q`. -/
@[simp, grind =] theorem cutFlow_single {x y : V} (e : Q x y) (q : K) :
    cutFlow Q P (Assignment.single e q) = if P x = P y then 0 else q := by
  classical
  rw [cutFlow_def, Fintype.sum_eq_single x fun u hu ↦ sum_eq_zero fun v _ ↦ by
      split_ifs
      · exact sum_eq_zero fun e' _ ↦
          Assignment.single_apply_of_ne e q fun h ↦ hu (congrArg Sigma.fst h)
      · rfl,
    Fintype.sum_eq_single y fun v hv ↦ by
      split_ifs
      · exact sum_eq_zero fun e' _ ↦
          Assignment.single_apply_of_ne e q fun h ↦ hv (congrArg (fun a ↦ a.2.1) h)
      · rfl]
  split_ifs with hne hxy <;> try contradiction
  · rw [Fintype.sum_eq_single e fun e' he' ↦
        Assignment.single_apply_of_ne e q (by simpa using he'),
      Assignment.single_apply_self]
  · rfl

/-- **Walk-assignment cut-flow identity.** The cut flow of `walkAssignment w q` equals
`cutCrossings P w • q`. -/
@[simp, grind =] theorem cutFlow_walkAssignment {u v : V} (w : ArrowWalk Q u v) (q : K) :
    cutFlow Q P (walkAssignment w q) = cutCrossings P w • q := by
  induction w with
  | nil => simp
  | @cons x y w e ih =>
    change cutFlow Q P (walkAssignment (ArrowWalk.cons w e) q) =
      cutCrossings P (ArrowWalk.cons w e) • q
    rw [walkAssignment_cons, cutFlow_add, ih, cutFlow_single, cutCrossings_cons, add_nsmul]
    split_ifs <;> simp

/-- Cut flow of an aggregate multi-commodity arc flow `totalArcFlow f` equals the sum of per-
commodity cut flows. -/
theorem cutFlow_totalArcFlow {ι : Type*} [Fintype ι] (f : ι → Assignment Q K) :
    cutFlow Q P (totalArcFlow f) = ∑ k, cutFlow Q P (f k) := by
  have hsum : totalArcFlow f = ∑ k : ι, f k := by
    funext u v e
    simp [totalArcFlow_apply]
  rw [hsum, cutFlow_sum]

/-- Cut flow of a single commodity's projected path flow `pathFlowToArc x k`. -/
theorem cutFlow_pathFlowToArc_single {ι : Type*} {s t : ι → V}
    (x : ∀ k, SimplePath Q (s k) (t k) → K) (k : ι) :
    cutFlow Q P (pathFlowToArc x k) =
      ∑ p ∈ simplePathFinset Q (s k) (t k), cutCrossings P p.1 • x k p := by
  rw [pathFlowToArc_def, cutFlow_sum]
  exact sum_congr rfl fun p _ ↦ cutFlow_walkAssignment Q P p.1 (x k p)

/-- **Multi-commodity cut-flow path identity.** The cut flow of `totalArcFlow (pathFlowToArc x)`
equals the sum over all commodities and simple paths of `cutCrossings P p.1 • x k p`. -/
theorem cutFlow_pathFlowToArc {ι : Type*} [Fintype ι] {s t : ι → V}
    (x : ∀ k, SimplePath Q (s k) (t k) → K) :
    cutFlow Q P (totalArcFlow (pathFlowToArc x)) =
      ∑ k, ∑ p ∈ simplePathFinset Q (s k) (t k), cutCrossings P p.1 • x k p := by
  rw [cutFlow_totalArcFlow]
  exact sum_congr rfl fun k _ ↦ cutFlow_pathFlowToArc_single Q P x k

end AddCommMonoid

section AddCommGroup
variable [AddCommGroup K] [DecidableEq α] (P : V → α)

/-- Negating an arrow assignment negates its `Combinatorics.Network.cutFlow`. -/
@[simp, grind =] theorem cutFlow_neg (f : Assignment Q K) :
    cutFlow Q P (-f) = -cutFlow Q P f := by
  rw [cutFlow_def, cutFlow_def, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp [Finset.sum_neg_distrib]

/-- `Combinatorics.Network.cutFlow` preserves subtraction of arrow assignments. -/
@[simp, grind =] theorem cutFlow_sub (f g : Assignment Q K) :
    cutFlow Q P (f - g) = cutFlow Q P f - cutFlow Q P g := by
  rw [sub_eq_add_neg, cutFlow_add, cutFlow_neg, sub_eq_add_neg]

end AddCommGroup

section NonAssocSemiring
variable [NonAssocSemiring K] [DecidableEq α] (P : V → α)

/-- Ring-multiplication version of `Combinatorics.Network.cutFlow_pathFlowToArc`. -/
theorem cutFlow_pathFlowToArc_mul {ι : Type*} [Fintype ι] {s t : ι → V}
    (x : ∀ k, SimplePath Q (s k) (t k) → K) :
    cutFlow Q P (totalArcFlow (pathFlowToArc x)) =
      ∑ k, ∑ p ∈ simplePathFinset Q (s k) (t k), (cutCrossings P p.1 : K) * x k p := by
  simp only [cutFlow_pathFlowToArc, nsmul_eq_mul]

end NonAssocSemiring

end CutFlow

section InterPartitionDemand

variable {V ι K α : Type*} [Fintype ι] [AddCommMonoid K] [DecidableEq α]

/-- Total inter-partition demand of commodities `(s k, t k)` with demand `d k` whose endpoints lie
in distinct parts `P (s k) ≠ P (t k)`. -/
def interPartitionDemand (P : V → α) (d : ι → K) (s t : ι → V) : K :=
  ∑ k ∈ Finset.univ.filter (fun k ↦ P (s k) ≠ P (t k)), d k

/-- Definitional unfolding of `Combinatorics.Network.interPartitionDemand`. -/
theorem interPartitionDemand_def (P : V → α) (d : ι → K) (s t : ι → V) :
    interPartitionDemand P d s t =
      ∑ k ∈ Finset.univ.filter (fun k ↦ P (s k) ≠ P (t k)), d k := rfl

/-- Indicator-sum formula for `Combinatorics.Network.interPartitionDemand`. -/
theorem interPartitionDemand_eq_sum_ite (P : V → α) (d : ι → K) (s t : ι → V) :
    interPartitionDemand P d s t = ∑ k, if P (s k) ≠ P (t k) then d k else 0 := by
  rw [interPartitionDemand_def, ← Finset.sum_filter]

/-- Zero demands yield zero inter-partition demand. -/
@[simp, grind =] theorem interPartitionDemand_zero (P : V → α) (s t : ι → V) :
    interPartitionDemand P (0 : ι → K) s t = 0 := by
  simp [interPartitionDemand_def]

/-- `Combinatorics.Network.interPartitionDemand` is additive in the demand vector. -/
@[simp, grind =] theorem interPartitionDemand_add (P : V → α) (d₁ d₂ : ι → K) (s t : ι → V) :
    interPartitionDemand P (d₁ + d₂) s t =
      interPartitionDemand P d₁ s t + interPartitionDemand P d₂ s t := by
  simp [interPartitionDemand_def, Finset.sum_add_distrib]

/-- Nonnegative commodity demands produce nonnegative
`Combinatorics.Network.interPartitionDemand`. -/
theorem interPartitionDemand_nonneg [PartialOrder K] [IsOrderedAddMonoid K] (P : V → α)
    {d : ι → K} (hd : ∀ k, 0 ≤ d k) (s t : ι → V) :
    0 ≤ interPartitionDemand P d s t := by
  rw [interPartitionDemand_def]
  exact Finset.sum_nonneg fun k _ ↦ hd k

/-- Monotonicity of `Combinatorics.Network.interPartitionDemand` in the demand vector. -/
@[gcongr] theorem interPartitionDemand_mono [Preorder K] [AddLeftMono K] (P : V → α)
    {d₁ d₂ : ι → K} (hd : ∀ k, d₁ k ≤ d₂ k) (s t : ι → V) :
    interPartitionDemand P d₁ s t ≤ interPartitionDemand P d₂ s t := by
  rw [interPartitionDemand_def, interPartitionDemand_def]
  exact Finset.sum_le_sum fun k _ ↦ hd k

/-- Expansion of `Combinatorics.Network.interPartitionDemand` over simple-path flows realizing
demand `d`. -/
theorem interPartitionDemand_eq_sum_simplePath {Q : V → V → Type*} [Finite V]
    [∀ u v, Finite (Q u v)] (P : V → α) (d : ι → K) {s t : ι → V}
    (x : ∀ k, SimplePath Q (s k) (t k) → K)
    (hd : ∀ k, ∑ p ∈ simplePathFinset Q (s k) (t k), x k p = d k) :
    interPartitionDemand P d s t =
      ∑ k, ∑ p ∈ simplePathFinset Q (s k) (t k),
        (if P (s k) = P (t k) then 0 else 1) • x k p := by
  rw [interPartitionDemand_eq_sum_ite]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hst : P (s k) = P (t k)
  · simp [hst]
  · simp [hst, hd k]

end InterPartitionDemand

/-! ### Main interflow–interdemand bounds and equality characterizations -/

section MainTheorems

variable {V ι K α : Type*} {Q : V → V → Type*}
  [Fintype V] [∀ u v, Fintype (Q u v)] [Fintype ι] [DecidableEq α]

/-- **Interflow–interdemand inequality for path flows.** Whenever a nonnegative simple-path flow
`x` meets all commodity demands `d`, the cut flow of the projected aggregate arc flow is at least
the inter-partition demand. -/
theorem interPartitionDemand_le_cutFlow_pathFlowToArc [AddCommMonoid K] [PartialOrder K]
    [IsOrderedAddMonoid K] (P : V → α) {d : ι → K} {s t : ι → V}
    {x : ∀ k, SimplePath Q (s k) (t k) → K} (hx : ∀ k p, 0 ≤ x k p)
    (hd : ∀ k, ∑ p ∈ simplePathFinset Q (s k) (t k), x k p = d k) :
    interPartitionDemand P d s t ≤ cutFlow Q P (totalArcFlow (pathFlowToArc x)) := by
  rw [interPartitionDemand_eq_sum_simplePath P d x hd, cutFlow_pathFlowToArc]
  exact sum_le_sum fun k _ ↦ sum_le_sum fun p _ ↦
    nsmul_le_nsmul_left (hx k p) (cutCrossings_ge_ite P p.1)

/-- **Interflow–interdemand inequality for conserved arc flows.** Any nonnegative multi-commodity
arc flow `f` realizing demands `d ≥ 0` between `s` and `t` has cut flow at least the
inter-partition demand. -/
theorem interPartitionDemand_le_cutFlow_totalArcFlow [AddCommGroup K] [LinearOrder K]
    [IsOrderedAddMonoid K] [DecidableEq V] (P : V → α) {d : ι → K} {s t : ι → V}
    {f : ι → Assignment Q K} (hf : ∀ k, 0 ≤ f k) (hd : ∀ k, 0 ≤ d k)
    (hex : ∀ k v, excessAt (f k) v = (if v = t k then d k else 0) - (if v = s k then d k else 0)) :
    interPartitionDemand P d s t ≤ cutFlow Q P (totalArcFlow f) := by
  classical
  obtain ⟨x, hx_nonneg, hx_sum, hx_le, _⟩ := exists_pathFlow_of_arcFlow hf hd hex
  exact (interPartitionDemand_le_cutFlow_pathFlowToArc P hx_nonneg hx_sum).trans
    (cutFlow_mono Q P (totalArcFlow_mono hx_le))

/-- **Exact interflow–interdemand gap identity.** Over any additive commutative group, the excess of
the cut flow over the inter-partition demand equals the sum of `(cutCrossings P p.1 - if P (s k) =
P (t k) then 0 else 1) • x k p`. -/
theorem cutFlow_pathFlowToArc_sub_interPartitionDemand_eq [AddCommGroup K] (P : V → α)
    {d : ι → K} {s t : ι → V} {x : ∀ k, SimplePath Q (s k) (t k) → K}
    (hd : ∀ k, ∑ p ∈ simplePathFinset Q (s k) (t k), x k p = d k) :
    cutFlow Q P (totalArcFlow (pathFlowToArc x)) - interPartitionDemand P d s t =
      ∑ k, ∑ p ∈ simplePathFinset Q (s k) (t k),
        (cutCrossings P p.1 - if P (s k) = P (t k) then 0 else 1) • x k p := by
  rw [cutFlow_pathFlowToArc, interPartitionDemand_eq_sum_simplePath P d x hd,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  refine sub_eq_of_eq_add ?_
  rw [← add_nsmul, Nat.sub_add_cancel (cutCrossings_ge_ite P p.1)]

/-- Ring-multiplication version of
`Combinatorics.Network.cutFlow_pathFlowToArc_sub_interPartitionDemand_eq`. -/
theorem cutFlow_pathFlowToArc_sub_interPartitionDemand_eq_mul [Ring K] (P : V → α)
    {d : ι → K} {s t : ι → V} {x : ∀ k, SimplePath Q (s k) (t k) → K}
    (hd : ∀ k, ∑ p ∈ simplePathFinset Q (s k) (t k), x k p = d k) :
    cutFlow Q P (totalArcFlow (pathFlowToArc x)) - interPartitionDemand P d s t =
      ∑ k, ∑ p ∈ simplePathFinset Q (s k) (t k),
        ((cutCrossings P p.1 - if P (s k) = P (t k) then 0 else 1 : ℕ) : K) * x k p := by
  simp only [cutFlow_pathFlowToArc_sub_interPartitionDemand_eq P hd, nsmul_eq_mul]

/-- **Evenness factor for two-partition cut-flow excess.** Over a two-partition `P : V → Bool`, the
interflow–interdemand gap equals twice the half-excess-crossings weighted path sum. -/
theorem twoPartition_cutFlow_pathFlowToArc_sub_interPartitionDemand_eq_two_smul [AddCommGroup K]
    (P : V → Bool) {d : ι → K} {s t : ι → V} {x : ∀ k, SimplePath Q (s k) (t k) → K}
    (hd : ∀ k, ∑ p ∈ simplePathFinset Q (s k) (t k), x k p = d k) :
    cutFlow Q P (totalArcFlow (pathFlowToArc x)) - interPartitionDemand P d s t =
      2 • ∑ k, ∑ p ∈ simplePathFinset Q (s k) (t k),
        ((cutCrossings P p.1 - if P (s k) = P (t k) then 0 else 1) / 2) • x k p := by
  rw [cutFlow_pathFlowToArc_sub_interPartitionDemand_eq P hd, smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← mul_nsmul]
  have hev := Nat.even_iff.mp (twoPartition_even_cutCrossings_sub P p.1)
  have hmul : ((cutCrossings P p.1 - if P (s k) = P (t k) then 0 else 1) / 2) * 2 =
      cutCrossings P p.1 - if P (s k) = P (t k) then 0 else 1 := by omega
  rw [hmul]

/-- **Exact interflow–interdemand equality criterion.** Over any ordered cancellative commutative
monoid (in particular any linearly ordered strict semiring or `ℝ`), a nonnegative path flow
satisfies `cutFlow = interPartitionDemand` iff every strictly positive path carries the minimal
number of crossings (`0` within a part, `1` between distinct parts). -/
theorem cutFlow_pathFlowToArc_eq_interPartitionDemand_iff [AddCommMonoid K] [PartialOrder K]
    [IsOrderedCancelAddMonoid K] (P : V → α) {d : ι → K} {s t : ι → V}
    {x : ∀ k, SimplePath Q (s k) (t k) → K} (hx : ∀ k p, 0 ≤ x k p)
    (hd : ∀ k, ∑ p ∈ simplePathFinset Q (s k) (t k), x k p = d k) :
    cutFlow Q P (totalArcFlow (pathFlowToArc x)) = interPartitionDemand P d s t ↔
      ∀ k p, 0 < x k p → cutCrossings P p.1 = if P (s k) = P (t k) then 0 else 1 := by
  rw [eq_comm, cutFlow_pathFlowToArc, interPartitionDemand_eq_sum_simplePath P d x hd]
  have hle_k : ∀ k ∈ (Finset.univ : Finset ι),
      (∑ p ∈ simplePathFinset Q (s k) (t k), (if P (s k) = P (t k) then 0 else 1) • x k p) ≤
        ∑ p ∈ simplePathFinset Q (s k) (t k), cutCrossings P p.1 • x k p :=
    fun k _ ↦ sum_le_sum fun p _ ↦ nsmul_le_nsmul_left (hx k p) (cutCrossings_ge_ite P p.1)
  rw [Finset.sum_eq_sum_iff_of_le hle_k]
  constructor
  · intro heq k p hpos
    have hk := Finset.sum_eq_sum_iff_of_le
      (fun p' _ ↦ nsmul_le_nsmul_left (hx k p') (cutCrossings_ge_ite P p'.1)) |>.mp
      (heq k (mem_univ k)) p (mem_simplePathFinset p)
    have hm_le := cutCrossings_ge_ite P p.1
    by_contra hne
    have h1 : 1 ≤ cutCrossings P p.1 - if P (s k) = P (t k) then 0 else 1 := by omega
    have hsplit : cutCrossings P p.1 • x k p =
        (if P (s k) = P (t k) then 0 else 1) • x k p +
          (cutCrossings P p.1 - if P (s k) = P (t k) then 0 else 1) • x k p := by
      rw [← add_nsmul, Nat.add_sub_of_le hm_le]
    rw [hsplit] at hk
    have h0 : (cutCrossings P p.1 - if P (s k) = P (t k) then 0 else 1) • x k p = 0 :=
      (add_left_cancel ((add_zero _).trans hk)).symm
    have hxp_le : x k p ≤ 0 := by
      calc x k p = 1 • x k p := (one_nsmul _).symm
        _ ≤ (cutCrossings P p.1 - if P (s k) = P (t k) then 0 else 1) • x k p :=
          nsmul_le_nsmul_left (hx k p) h1
        _ = 0 := h0
    exact hpos.not_ge hxp_le
  · intro h k _
    refine sum_congr rfl fun p _ ↦ ?_
    by_cases h0 : x k p = 0
    · simp [h0]
    · have hpos : 0 < x k p := lt_of_le_of_ne (hx k p) (Ne.symm h0)
      rw [h k p hpos]

/-- **Two-partition no-reentry characterization of tight cut flow.** For a two-partition
`P : V → Bool`, a nonnegative path flow achieves `cutFlow = interPartitionDemand` iff no
strictly positive path leaves a subnetwork and enters back again. -/
theorem twoPartition_cutFlow_pathFlowToArc_eq_interPartitionDemand_iff [AddCommMonoid K]
    [PartialOrder K] [IsOrderedCancelAddMonoid K] (P : V → Bool) {d : ι → K} {s t : ι → V}
    {x : ∀ k, SimplePath Q (s k) (t k) → K} (hx : ∀ k p, 0 ≤ x k p)
    (hd : ∀ k, ∑ p ∈ simplePathFinset Q (s k) (t k), x k p = d k) :
    cutFlow Q P (totalArcFlow (pathFlowToArc x)) = interPartitionDemand P d s t ↔
      ∀ k p, 0 < x k p →
        ¬ ∃ a b c, List.Sublist [a, b, c] p.1.vertices ∧ P a ≠ P b ∧ P c = P a := by
  rw [cutFlow_pathFlowToArc_eq_interPartitionDemand_iff P hx hd]
  refine forall₂_congr fun k p ↦ ?_
  rw [twoPartition_cutCrossings_eq_ite_iff P p.1]

end MainTheorems

/-! ### Nontrivial `Fin 4` and `Fin 3` witnesses -/

section Witnesses

private def fin4PartHom (u v : Fin 4) : Type :=
  PLift ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3))

private instance instFintypeFin4PartHom (u v : Fin 4) : Fintype (fin4PartHom u v) := by
  unfold fin4PartHom; infer_instance

private def fin4TwoPart : Fin 4 → Bool := fun v ↦ decide (2 ≤ v.val)

private def fin3PartHom (u v : Fin 3) : Type :=
  PLift ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2))

private instance instFintypeFin3PartHom (u v : Fin 3) : Fintype (fin3PartHom u v) := by
  unfold fin3PartHom; infer_instance

/-- **Witness 1: Positive `Fin 4` two-partition witness with tight equality `cutFlow =
interPartitionDemand > 0`.** Features both an inter-partition commodity (`0 → 3`, demand `5`, along
`0 → 1 → 2 → 3`) and a positive intra-partition commodity (`0 → 1`, demand `3`, along `0 → 1`) over
`ℝ`. -/
theorem exists_nontrivial_twoPartition_equal_fin4 :
    ∃ (Q : Fin 4 → Fin 4 → Type) (_ : ∀ u v, Fintype (Q u v)) (P : Fin 4 → Bool)
      (s t : Fin 2 → Fin 4) (d : Fin 2 → ℝ) (x : ∀ k, SimplePath Q (s k) (t k) → ℝ),
      P 0 = false ∧ P 1 = false ∧ P 2 = true ∧ P 3 = true ∧
      P (s 1) = P (t 1) ∧ 0 < d 1 ∧
      (∀ k p, 0 ≤ x k p) ∧
      (∀ k, ∑ p ∈ simplePathFinset Q (s k) (t k), x k p = d k) ∧
      0 < interPartitionDemand P d s t ∧
      cutFlow Q P (totalArcFlow (pathFlowToArc x)) = interPartitionDemand P d s t := by
  classical
  let s : Fin 2 → Fin 4 := fun _ ↦ 0
  let t : Fin 2 → Fin 4 := fun k ↦ if k = 0 then 3 else 1
  let d : Fin 2 → ℝ := fun k ↦ if k = 0 then 5 else 3
  have e01 : fin4PartHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  have e12 : fin4PartHom 1 2 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have e23 : fin4PartHom 2 3 := ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hp0 : ((((ArrowWalk.nil (0 : Fin 4)).cons e01).cons e12).cons e23).IsPath := by
    rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, ArrowWalk.vertices_cons,
      ArrowWalk.vertices_cons, ArrowWalk.vertices_nil]; decide
  have hp1 : ((ArrowWalk.nil (0 : Fin 4)).cons e01).IsPath := by
    rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil]; decide
  let p0 : SimplePath fin4PartHom (s 0) (t 0) :=
    ⟨(((ArrowWalk.nil (0 : Fin 4)).cons e01).cons e12).cons e23, hp0⟩
  let p1 : SimplePath fin4PartHom (s 1) (t 1) :=
    ⟨(ArrowWalk.nil (0 : Fin 4)).cons e01, hp1⟩
  let x : ∀ k : Fin 2, SimplePath fin4PartHom (s k) (t k) → ℝ
    | 0, p => if p = p0 then d 0 else 0
    | 1, p => if p = p1 then d 1 else 0
  have hx : ∀ k p, 0 ≤ x k p := fun k p ↦ by
    fin_cases k <;> dsimp [x, d] <;> split_ifs <;> norm_num
  have hd : ∀ k, ∑ p ∈ simplePathFinset fin4PartHom (s k) (t k), x k p = d k := fun k ↦ by
    fin_cases k
    · simp [x, mem_simplePathFinset]
    · simp [x, mem_simplePathFinset]
  have hdem : interPartitionDemand fin4TwoPart d s t = 5 := by
    rw [interPartitionDemand_eq_sum_ite, Fin.sum_univ_two]
    simp [fin4TwoPart, s, t, d]
  have hcut0 : cutCrossings fin4TwoPart p0.1 = 1 := by
    change cutCrossings fin4TwoPart ((((ArrowWalk.nil (0 : Fin 4)).cons e01).cons e12).cons e23) = 1
    simp [fin4TwoPart]
  have hcut1 : cutCrossings fin4TwoPart p1.1 = 0 := by
    change cutCrossings fin4TwoPart ((ArrowWalk.nil (0 : Fin 4)).cons e01) = 0
    simp [fin4TwoPart]
  have heq : cutFlow fin4PartHom fin4TwoPart (totalArcFlow (pathFlowToArc x)) =
      interPartitionDemand fin4TwoPart d s t := by
    rw [cutFlow_pathFlowToArc, Fin.sum_univ_two, hdem]
    have hs0 : ∑ p ∈ simplePathFinset fin4PartHom (s 0) (t 0),
        cutCrossings fin4TwoPart p.1 • x 0 p = 5 := by
      rw [Finset.sum_eq_single p0]
      · simp [x, hcut0, d]
      · intro p _ hp; simp [x, hp]
      · intro h; exact absurd (mem_simplePathFinset p0) h
    have hs1 : ∑ p ∈ simplePathFinset fin4PartHom (s 1) (t 1),
        cutCrossings fin4TwoPart p.1 • x 1 p = 0 := by
      rw [Finset.sum_eq_single p1]
      · simp [x, hcut1]
      · intro p _ hp; simp [x, hp]
      · intro h; exact absurd (mem_simplePathFinset p1) h
    rw [hs0, hs1, add_zero]
  refine ⟨fin4PartHom, instFintypeFin4PartHom, fin4TwoPart, s, t, d, x,
    rfl, rfl, rfl, rfl, rfl, by norm_num [d], hx, hd, by norm_num [hdem], heq⟩

/-- **Witness 2: Strict-reentry `Fin 4` two-partition witness with `interPartitionDemand <
cutFlow`.** Across `P = (false, false, true, true)`, the simple path `0 → 2 → 1 → 3` crosses the
partition `3` times, exhibits an explicit re-entry sublist `[0, 2, 1]`, and produces strict gap
`interPartitionDemand = 2 < 6 = cutFlow` over `ℝ`. -/
theorem exists_nontrivial_twoPartition_reentry_fin4 :
    ∃ (Q : Fin 4 → Fin 4 → Type) (_ : ∀ u v, Fintype (Q u v)) (P : Fin 4 → Bool)
      (s t : Fin 1 → Fin 4) (d : Fin 1 → ℝ) (x : ∀ k, SimplePath Q (s k) (t k) → ℝ)
      (q : SimplePath Q (s 0) (t 0)),
      P 0 = false ∧ P 1 = false ∧ P 2 = true ∧ P 3 = true ∧
      cutCrossings P q.1 = 3 ∧
      (List.Sublist [0, 2, 1] q.1.vertices ∧ P 0 ≠ P 2 ∧ P 1 = P 0) ∧
      (∀ k p, 0 ≤ x k p) ∧
      (∀ k, ∑ p ∈ simplePathFinset Q (s k) (t k), x k p = d k) ∧
      interPartitionDemand P d s t < cutFlow Q P (totalArcFlow (pathFlowToArc x)) := by
  classical
  let s : Fin 1 → Fin 4 := fun _ ↦ 0
  let t : Fin 1 → Fin 4 := fun _ ↦ 3
  let d : Fin 1 → ℝ := fun _ ↦ 2
  have e02 : fin4PartHom 0 2 := ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  have e21 : fin4PartHom 2 1 := ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  have e13 : fin4PartHom 1 3 := ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
  have hq : ((((ArrowWalk.nil (0 : Fin 4)).cons e02).cons e21).cons e13).IsPath := by
    rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, ArrowWalk.vertices_cons,
      ArrowWalk.vertices_cons, ArrowWalk.vertices_nil]; decide
  let q : SimplePath fin4PartHom (s 0) (t 0) :=
    ⟨(((ArrowWalk.nil (0 : Fin 4)).cons e02).cons e21).cons e13, hq⟩
  let x : ∀ k : Fin 1, SimplePath fin4PartHom (s k) (t k) → ℝ := fun _ p ↦
    if p = q then d 0 else 0
  have hx : ∀ k p, 0 ≤ x k p := fun k p ↦ by
    dsimp [x, d]; split_ifs <;> norm_num
  have hd : ∀ k, ∑ p ∈ simplePathFinset fin4PartHom (s k) (t k), x k p = d k := fun k ↦ by
    fin_cases k
    simp [x, mem_simplePathFinset]
  have hcross : cutCrossings fin4TwoPart q.1 = 3 := by
    change cutCrossings fin4TwoPart ((((ArrowWalk.nil (0 : Fin 4)).cons e02).cons e21).cons e13) = 3
    simp [fin4TwoPart]
  have hsub : List.Sublist [0, 2, 1] q.1.vertices := by
    have hverts : q.1.vertices = [0, 2, 1, 3] := by
      change ((((ArrowWalk.nil (0 : Fin 4)).cons e02).cons e21).cons e13).vertices = [0, 2, 1, 3]
      simp
    rw [hverts]
    exact List.Sublist.cons_cons 0
      (List.Sublist.cons_cons 2 (List.Sublist.cons_cons 1 (List.nil_sublist _)))
  have hdem : interPartitionDemand fin4TwoPart d s t = 2 := by
    rw [interPartitionDemand_eq_sum_ite, Fin.sum_univ_one]
    simp [fin4TwoPart, s, t, d]
  have hcut : cutFlow fin4PartHom fin4TwoPart (totalArcFlow (pathFlowToArc x)) = 6 := by
    rw [cutFlow_pathFlowToArc, Fin.sum_univ_one]
    rw [Finset.sum_eq_single q]
    · simp [x, hcross, d]; norm_num
    · intro p _ hp; simp [x, hp]
    · intro h; exact absurd (mem_simplePathFinset q) h
  refine ⟨fin4PartHom, instFintypeFin4PartHom, fin4TwoPart, s, t, d, x, q,
    rfl, rfl, rfl, rfl, hcross, ⟨hsub, by decide, rfl⟩, hx, hd, ?_⟩
  rw [hdem, hcut]
  norm_num

/-- **Witness 3: Three-partition `Fin 3` witness (`P = id : Fin 3 → Fin 3`).** Demonstrates:
(1) a closed walk `0 → 1 → 2 → 0` with odd crossing count `3` (two-partition parity fails for
three-partitions), (2) a simple path `0 → 1 → 2` with no partition re-entry yet `cutCrossings = 2 >
1` and `interPartitionDemand = 4 < 8 = cutFlow`, and (3) a direct routing along `0 → 2` achieving
`0 < cutFlow = interPartitionDemand = 4`. -/
theorem exists_nontrivial_threePartition_fin3 :
    ∃ (Q : Fin 3 → Fin 3 → Type) (_ : ∀ u v, Fintype (Q u v)) (P : Fin 3 → Fin 3)
      (c : ArrowWalk Q 0 0) (s t : Fin 1 → Fin 3) (d : Fin 1 → ℝ)
      (p : SimplePath Q (s 0) (t 0))
      (x₁ x₂ : ∀ k, SimplePath Q (s k) (t k) → ℝ),
      P = id ∧
      cutCrossings P c = 3 ∧
      cutCrossings P p.1 = 2 ∧
      (¬ ∃ a b z, List.Sublist [a, b, z] p.1.vertices ∧ P a ≠ P b ∧ P z = P a) ∧
      (∀ k q, 0 ≤ x₁ k q) ∧ (∀ k, ∑ q ∈ simplePathFinset Q (s k) (t k), x₁ k q = d k) ∧
      interPartitionDemand P d s t < cutFlow Q P (totalArcFlow (pathFlowToArc x₁)) ∧
      (∀ k q, 0 ≤ x₂ k q) ∧ (∀ k, ∑ q ∈ simplePathFinset Q (s k) (t k), x₂ k q = d k) ∧
      0 < interPartitionDemand P d s t ∧
      cutFlow Q P (totalArcFlow (pathFlowToArc x₂)) = interPartitionDemand P d s t := by
  classical
  let s : Fin 1 → Fin 3 := fun _ ↦ 0
  let t : Fin 1 → Fin 3 := fun _ ↦ 2
  let d : Fin 1 → ℝ := fun _ ↦ 4
  have e01 : fin3PartHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  have e12 : fin3PartHom 1 2 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have e20 : fin3PartHom 2 0 := ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have e02 : fin3PartHom 0 2 := ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  let cyc : ArrowWalk fin3PartHom 0 0 :=
    (((ArrowWalk.nil (0 : Fin 3)).cons e01).cons e12).cons e20
  have hp : (((ArrowWalk.nil (0 : Fin 3)).cons e01).cons e12).IsPath := by
    rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, ArrowWalk.vertices_cons,
      ArrowWalk.vertices_nil]; decide
  have hp_dir : ((ArrowWalk.nil (0 : Fin 3)).cons e02).IsPath := by
    rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil]; decide
  let p : SimplePath fin3PartHom (s 0) (t 0) :=
    ⟨((ArrowWalk.nil (0 : Fin 3)).cons e01).cons e12, hp⟩
  let p_dir : SimplePath fin3PartHom (s 0) (t 0) :=
    ⟨(ArrowWalk.nil (0 : Fin 3)).cons e02, hp_dir⟩
  let x₁ : ∀ k : Fin 1, SimplePath fin3PartHom (s k) (t k) → ℝ := fun _ q ↦
    if q = p then d 0 else 0
  let x₂ : ∀ k : Fin 1, SimplePath fin3PartHom (s k) (t k) → ℝ := fun _ q ↦
    if q = p_dir then d 0 else 0
  have hx₁ : ∀ k q, 0 ≤ x₁ k q := fun k q ↦ by dsimp [x₁, d]; split_ifs <;> norm_num
  have hx₂ : ∀ k q, 0 ≤ x₂ k q := fun k q ↦ by dsimp [x₂, d]; split_ifs <;> norm_num
  have hd₁ : ∀ k, ∑ q ∈ simplePathFinset fin3PartHom (s k) (t k), x₁ k q = d k := fun k ↦ by
    fin_cases k; simp [x₁, mem_simplePathFinset]
  have hd₂ : ∀ k, ∑ q ∈ simplePathFinset fin3PartHom (s k) (t k), x₂ k q = d k := fun k ↦ by
    fin_cases k; simp [x₂, mem_simplePathFinset]
  have hcyc : cutCrossings (id : Fin 3 → Fin 3) cyc = 3 := by simp [cyc]
  have hcross : cutCrossings (id : Fin 3 → Fin 3) p.1 = 2 := by
    change cutCrossings (id : Fin 3 → Fin 3) (((ArrowWalk.nil (0 : Fin 3)).cons e01).cons e12) = 2
    simp
  have hcross_dir : cutCrossings (id : Fin 3 → Fin 3) p_dir.1 = 1 := by
    change cutCrossings (id : Fin 3 → Fin 3) ((ArrowWalk.nil (0 : Fin 3)).cons e02) = 1
    simp
  have hno : ¬ ∃ a b z, List.Sublist [a, b, z] p.1.vertices ∧ id a ≠ id b ∧ id z = id a := by
    have hverts : p.1.vertices = [0, 1, 2] := by
      change (((ArrowWalk.nil (0 : Fin 3)).cons e01).cons e12).vertices = [0, 1, 2]
      simp
    rw [hverts]
    rintro ⟨a, b, z, hsub, -, hza⟩
    have hlen : ([a, b, z] : List (Fin 3)).length = ([0, 1, 2] : List (Fin 3)).length := rfl
    have heq := hsub.eq_of_length hlen
    injection heq with ha hrem
    injection hrem with hb hz
    injection hz with hz' _
    subst ha hz'
    exact absurd hza (by decide)
  have hdem : interPartitionDemand (id : Fin 3 → Fin 3) d s t = 4 := by
    rw [interPartitionDemand_eq_sum_ite, Fin.sum_univ_one]
    simp [s, t, d]
  have hcut₁ : cutFlow fin3PartHom (id : Fin 3 → Fin 3) (totalArcFlow (pathFlowToArc x₁)) = 8 := by
    rw [cutFlow_pathFlowToArc, Fin.sum_univ_one, Finset.sum_eq_single p]
    · simp [x₁, hcross, d]; norm_num
    · intro q _ hq; simp [x₁, hq]
    · intro h; exact absurd (mem_simplePathFinset p) h
  have hcut₂ : cutFlow fin3PartHom (id : Fin 3 → Fin 3) (totalArcFlow (pathFlowToArc x₂)) = 4 := by
    rw [cutFlow_pathFlowToArc, Fin.sum_univ_one, Finset.sum_eq_single p_dir]
    · simp [x₂, hcross_dir, d]
    · intro q _ hq; simp [x₂, hq]
    · intro h; exact absurd (mem_simplePathFinset p_dir) h
  refine ⟨fin3PartHom, instFintypeFin3PartHom, id, cyc, s, t, d, p, x₁, x₂,
    rfl, hcyc, hcross, hno, hx₁, hd₁, ?_, hx₂, hd₂, ?_, ?_⟩
  · rw [hdem, hcut₁]; norm_num
  · norm_num [hdem]
  · rw [hdem, hcut₂]

end Witnesses

end Combinatorics.Network
