/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Computability.Circuit.ReadKBranchingProgram.SyntacticReadK
public import PaperLib.Computability.Circuit.ReadKBranchingProgram.EmbeddedRectangle

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Borodin–Razborov–Smolensky Trail-Partition Theorem

Formalization of segment variable sets, segment locality, greedy trail decomposition, and the
Borodin–Razborov–Smolensky trail-partition theorems for nondeterministic and deterministic
syntactic read-`k` branching programs, proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Computability.Circuit.ReadKBranchingProgram.nbpSegVars`:
  coordinates queried on at least one syntactic NBP path between two vertices.
* `PaperLib.Computability.Circuit.ReadKBranchingProgram.bpSegVars`,
  `PaperLib.Computability.Circuit.ReadKBranchingProgram.bpSinkVars`:
  segment and sink-reachable coordinate sets for deterministic branching programs.
* `PaperLib.Computability.Circuit.ReadKBranchingProgram.NBPTraceStep`:
  sum of contact wire indices and rectifier vertex pairs of an NBP (`P.size + V ^ 2`).

## Main results

* `PaperLib.Computability.Circuit.ReadKBranchingProgram.nbpSegVars_self`,
  `PaperLib.Computability.Circuit.ReadKBranchingProgram.nbpHasOnPath_congr`,
  `PaperLib.Computability.Circuit.ReadKBranchingProgram.bpSegVars_self`,
  `PaperLib.Computability.Circuit.ReadKBranchingProgram.bpHasOnPath_congr`,
  `PaperLib.Computability.Circuit.ReadKBranchingProgram.bpSinkOf_congr`:
  empty self-segments and segment/sink locality.
* `PaperLib.Computability.Circuit.ReadKBranchingProgram.card_nbpTraceStep`:
  exact cardinality `Fintype.card (NBPTraceStep P) = P.size + V ^ 2`.
* `PaperLib.Computability.Circuit.ReadKBranchingProgram.nbp_trailPartition`,
  `PaperLib.Computability.Circuit.ReadKBranchingProgram.nbp_trailPartition_div`:
  nondeterministic Borodin–Razborov–Smolensky covering by `m`-embedded rectangles.
* `PaperLib.Computability.Circuit.ReadKBranchingProgram.bp_trailPartition`,
  `PaperLib.Computability.Circuit.ReadKBranchingProgram.bp_trailPartition_div`:
  deterministic Borodin–Razborov–Smolensky partition into monochromatic `m`-embedded rectangles.

## References

* A. Borodin, A. A. Razborov, and R. Smolensky, *On lower bounds for read-`k`-times branching
  programs*, Computational Complexity 3 (1993), 1–18, doi:10.1007/BF01200404, Zbl 0782.68055.
* S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012,
  Section 15.2, ISBN 978-3-642-24507-7, doi:10.1007/978-3-642-24508-4, Zbl 1235.94005.

## Tags

branching programs, syntactic read-k, trail partition, embedded rectangles, BRS theorem
-/

public section

namespace PaperLib.Computability.Circuit.ReadKBranchingProgram

open Cslib.BranchingPrograms

universe u v

/-! ### Section 1: Segment Variable Sets and Locality -/

section SegVars

variable {ι : Type u} {α : Type v}

private theorem nbpPath_head_le {V : ℕ} {P : NBP ι α V} :
    ∀ {u v : Fin V}, NBPPath P u v → v.val ≤ u.val
  | _, _, .nil _ => le_rfl
  | _, _, .cons w _ rest => le_trans (nbpPath_head_le rest) w.head.isLt.le

private theorem nbpPath_nil_of_self {V : ℕ} {P : NBP ι α V} {u : Fin V}
    (p : NBPPath P u u) : p = .nil u := by
  cases p with
  | nil _ => rfl
  | cons w _ rest =>
    exfalso; have hle := nbpPath_head_le rest; have hlt := w.head.isLt; dsimp only at hle; omega

/-- Coordinates queried on at least one syntactic NBP path from `u` to `v`. -/
noncomputable def nbpSegVars [Fintype ι] [DecidableEq ι] {V : ℕ} (P : NBP ι α V)
    (u v : Fin V) : Finset ι := by
  classical exact Finset.univ.filter fun i ↦ ∃ p : NBPPath P u v, 0 < p.queryCount i

/-- Membership characterization for `nbpSegVars`. -/
theorem mem_nbpSegVars_iff [Fintype ι] [DecidableEq ι] {V : ℕ} (P : NBP ι α V)
    (u v : Fin V) (i : ι) :
    i ∈ nbpSegVars P u v ↔ ∃ p : NBPPath P u v, 0 < p.queryCount i := by
  classical simp only [nbpSegVars, Finset.mem_filter, Finset.mem_univ, true_and]

/-- No coordinate is queried along any syntactic NBP path from a vertex to itself. -/
@[simp]
theorem nbpSegVars_self [Fintype ι] [DecidableEq ι] {V : ℕ} (P : NBP ι α V) (u : Fin V) :
    nbpSegVars P u u = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
  obtain ⟨p, hp⟩ := (mem_nbpSegVars_iff P u u i).mp hi
  rw [nbpPath_nil_of_self p, NBPPath.queryCount_nil] at hp; omega

/-- Path acceptance on an NBP depends only on coordinates queried by the path. -/
theorem nbpPath_isOn_congr [DecidableEq ι] [DecidableEq α] {V : ℕ} {P : NBP ι α V}
    {u v : Fin V} {p : NBPPath P u v} {x y : ι → α}
    (hxy : ∀ i, 0 < p.queryCount i → x i = y i) : p.IsOn x ↔ p.IsOn y := by
  induction p with
  | nil _ => simp only [NBPPath.isOn_nil]
  | @cons u _ w hw rest ih =>
    simp only [NBPPath.isOn_cons]
    have hw_on : w.on x = w.on y := by
      cases hlab : w.label with
      | none => simp only [NBP.Wire.on, hlab, Option.all_none]
      | some p0 =>
        have hi : 0 < (NBPPath.cons w hw rest).queryCount p0.1 := by
          rw [NBPPath.queryCount_cons, hlab]; simp only [Option.map_some, ↓reduceIte]; omega
        simp only [NBP.Wire.on, hlab, Option.all_some, hxy p0.1 hi]
    rw [hw_on, ih fun i hi ↦ hxy i (by rw [NBPPath.queryCount_cons]; omega)]

/-- **Segment locality for NBPs**: reachability from `u` to `v` depends only on
`nbpSegVars P u v`. -/
theorem nbpHasOnPath_congr [Fintype ι] [DecidableEq ι] [DecidableEq α] {V : ℕ}
    (P : NBP ι α V) (u v : Fin V) {x y : ι → α}
    (hxy : ∀ i ∈ nbpSegVars P u v, x i = y i) :
    (∃ p : NBPPath P u v, p.IsOn x) ↔ (∃ p : NBPPath P u v, p.IsOn y) := by
  constructor <;> rintro ⟨p, hp⟩ <;> refine ⟨p, ?_⟩
  · exact (nbpPath_isOn_congr fun i hi ↦ hxy i ((mem_nbpSegVars_iff P u v i).mpr ⟨p, hi⟩)).mp hp
  · exact (nbpPath_isOn_congr fun i hi ↦ hxy i ((mem_nbpSegVars_iff P u v i).mpr ⟨p, hi⟩)).mpr hp

private theorem bpPath_head_le {P : BranchingProgram ι α} :
    ∀ {u v : Fin P.size}, BPPath P u v → v.val ≤ u.val
  | _, _, .nil _ => le_rfl
  | _, _, .step (next := next) _ a rest => le_trans (bpPath_head_le rest) (next a).isLt.le

private theorem bpPath_nil_of_self {P : BranchingProgram ι α} {u : Fin P.size}
    (p : BPPath P u u) : p = .nil u := by
  cases p with
  | nil _ => rfl
  | @step _ _ _ next _ a rest =>
    exfalso; have hle := bpPath_head_le rest; have hlt := (next a).isLt; dsimp only at hle; omega

/-- Coordinates queried on at least one syntactic deterministic path from `u` to `v`. -/
noncomputable def bpSegVars [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α)
    (u v : Fin P.size) : Finset ι := by
  classical exact Finset.univ.filter fun i ↦ ∃ p : BPPath P u v, 0 < p.queryCount i

/-- Membership characterization for `bpSegVars`. -/
theorem mem_bpSegVars_iff [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α)
    (u v : Fin P.size) (i : ι) :
    i ∈ bpSegVars P u v ↔ ∃ p : BPPath P u v, 0 < p.queryCount i := by
  classical simp only [bpSegVars, Finset.mem_filter, Finset.mem_univ, true_and]

/-- No coordinate is queried along any syntactic deterministic path from a vertex to itself. -/
@[simp]
theorem bpSegVars_self [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α) (u : Fin P.size) :
    bpSegVars P u u = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
  obtain ⟨p, hp⟩ := (mem_bpSegVars_iff P u u i).mp hi
  rw [bpPath_nil_of_self p, BPPath.queryCount_nil] at hp; omega

/-- Deterministic path acceptance depends only on coordinates queried by the path. -/
theorem bpPath_isOn_congr [DecidableEq ι] {P : BranchingProgram ι α} {u v : Fin P.size}
    {p : BPPath P u v} {x y : ι → α} (hxy : ∀ i, 0 < p.queryCount i → x i = y i) :
    p.IsOn x ↔ p.IsOn y := by
  induction p with
  | nil _ => simp only [BPPath.isOn_nil]
  | @step u _ i next hstep a rest ih =>
    simp only [BPPath.isOn_step]
    have hi : 0 < (BPPath.step hstep a rest).queryCount i := by
      rw [BPPath.queryCount_step]; simp only [↓reduceIte]; omega
    rw [hxy i hi, ih fun j hj ↦ hxy j (by rw [BPPath.queryCount_step]; omega)]

/-- **Segment locality for deterministic branching programs**. -/
theorem bpHasOnPath_congr [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α)
    (u v : Fin P.size) {x y : ι → α} (hxy : ∀ i ∈ bpSegVars P u v, x i = y i) :
    (∃ p : BPPath P u v, p.IsOn x) ↔ (∃ p : BPPath P u v, p.IsOn y) := by
  constructor <;> rintro ⟨p, hp⟩ <;> refine ⟨p, ?_⟩
  · exact (bpPath_isOn_congr fun i hi ↦ hxy i ((mem_bpSegVars_iff P u v i).mpr ⟨p, hi⟩)).mp hp
  · exact (bpPath_isOn_congr fun i hi ↦ hxy i ((mem_bpSegVars_iff P u v i).mpr ⟨p, hi⟩)).mpr hp

/-- Union of `bpSegVars P w v` over all sink vertices `v` of `P`. -/
noncomputable def bpSinkVars [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α)
    (w : Fin P.size) : Finset ι := by
  classical exact (Finset.univ.filter fun v : Fin P.size ↦ bpIsSink P v).biUnion (bpSegVars P w)

/-- Membership characterization for `bpSinkVars`. -/
theorem mem_bpSinkVars_iff [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α)
    (w : Fin P.size) (i : ι) :
    i ∈ bpSinkVars P w ↔ ∃ v : Fin P.size, bpIsSink P v ∧ i ∈ bpSegVars P w v := by
  classical simp only [bpSinkVars, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Any segment variable set ending at a sink `v` is contained in `bpSinkVars P w`. -/
theorem bpSegVars_subset_bpSinkVars [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α)
    {w v : Fin P.size} (hv : bpIsSink P v) : bpSegVars P w v ⊆ bpSinkVars P w :=
  fun i hi ↦ (mem_bpSinkVars_iff P w i).mpr ⟨v, hv, hi⟩

/-- **Sink locality for deterministic branching programs**. -/
theorem bpSinkOf_congr [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α)
    (w : Fin P.size) {x y : ι → α} (hxy : ∀ i ∈ bpSinkVars P w, x i = y i) :
    bpSinkOf P w x = bpSinkOf P w y := by
  have hp_on : (bpExecPath P w x).IsOn y :=
    (bpPath_isOn_congr fun i hi ↦ hxy i (bpSegVars_subset_bpSinkVars P
      (bpIsSink_bpSinkOf P w x) ((mem_bpSegVars_iff P w _ i).mpr ⟨bpExecPath P w x, hi⟩))).mp
      (bpExecPath_isOn P w x)
  exact bpPath_eq_sinkOf_of_isOn (bpExecPath P w x) hp_on (bpIsSink_bpSinkOf P w x)

/-- If `x` and `y` agree on `bpSinkVars P w`, then `P.nodes.eval x w = P.nodes.eval y w`. -/
theorem bpNodesEval_congr [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α)
    (w : Fin P.size) {x y : ι → α} (hxy : ∀ i ∈ bpSinkVars P w, x i = y i) :
    P.nodes.eval x w = P.nodes.eval y w := by
  have hsink := bpSinkOf_congr P w hxy
  have hx := bpStepAt_bpSinkOf_eval P w x; have hy := bpStepAt_bpSinkOf_eval P w y
  rw [hsink] at hx; rw [hx] at hy; injection hy

end SegVars

/-! ### Section 2: Shared Counting and Partition Helpers -/

section Helpers

private theorem sum_card_eq_sum_filter_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (Z : Fin r → Finset ι) :
    ∑ j : Fin r, (Z j).card = ∑ i : ι, (Finset.univ.filter fun j : Fin r ↦ i ∈ Z j).card := by
  classical simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Finset.sum_ite_mem, Finset.univ_inter]

private theorem nat_le_mul_of_mul_div_succ_le {r k a n : ℕ} (ha : 1 ≤ a)
    (h : r * (n / a + 1) ≤ n * k) : r ≤ k * a := by
  by_cases hr : r = 0
  · simp only [hr, Nat.zero_le]
  · have hk : 0 < k := by
      by_contra hk0
      have hk' : k = 0 := by omega
      rw [hk', mul_zero] at h
      have hp : 0 < r * (n / a + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hr) (Nat.succ_pos _)
      omega
    have hlt : n * k < (k * a) * (n / a + 1) := by
      calc n * k < (a * (n / a + 1)) * k :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_mul_div_succ n ha) hk
        _ = (k * a) * (n / a + 1) := by ring
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h hlt))

private def padTraceSteps {β : Type*} (m : ℕ) (l : List β) : Fin m → Option β :=
  fun j ↦ if _ : j.val < l.length then some l[j.val] else none

private theorem padTraceSteps_injective {β : Type*} {m : ℕ} {l₁ l₂ : List β}
    (hl₁ : l₁.length ≤ m) (hl₂ : l₂.length ≤ m)
    (heq : padTraceSteps m l₁ = padTraceSteps m l₂) : l₁ = l₂ := by
  have hlen : l₁.length = l₂.length := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hj := congr_fun heq ⟨l₁.length, lt_of_lt_of_le hlt hl₂⟩
      simp only [padTraceSteps, lt_irrefl, ↓reduceDIte, hlt] at hj; cases hj
    · have hj := congr_fun heq ⟨l₂.length, lt_of_lt_of_le hgt hl₁⟩
      simp only [padTraceSteps, hgt, ↓reduceDIte, lt_irrefl] at hj; cases hj
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have hj := congr_fun heq ⟨i, lt_of_lt_of_le hi₁ hl₁⟩
  simp only [padTraceSteps, hi₁, ↓reduceDIte, hi₂, Option.some.injEq] at hj; exact hj

private theorem two_mul_trailPartition_m_le_card (n k a : ℕ) :
    2 * (if 8 * k * 2 ^ k * (n / a) < n - k * a then (n - k * a) / 2 ^ (k + 2) else 0) ≤ n := by
  split_ifs
  · have hpow : 4 ≤ 2 ^ (k + 2) :=
      le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have hdiv := Nat.div_le_div_left (a := n - k * a) hpow (by omega); omega
  · exact Nat.zero_le _

private theorem two_mul_div_pow_add_three_le (n k : ℕ) : 2 * (n / 2 ^ (k + 3)) ≤ n := by
  have hpow : 8 ≤ 2 ^ (k + 3) :=
    le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
  have hdiv := Nat.div_le_div_left (a := n) hpow (by omega); omega

private theorem trailPartition_div_cond_and_le {n k a : ℕ} (hk0 : k ≠ 0)
    (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ n) :
    1 ≤ a ∧ n / 2 ^ (k + 3) ≤
        if 8 * k * 2 ^ k * (n / a) < n - k * a then (n - k * a) / 2 ^ (k + 2) else 0 := by
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have h1pow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have ha1 : 1 ≤ a := by nlinarith
  have h10ka : 10 * (k * a) ≤ n := by linarith
  have hcond : 8 * k * 2 ^ k * (n / a) < n - k * a := by
    by_cases hn0 : n = 0
    · nlinarith
    · have h10_lhs : 10 * (8 * k * 2 ^ k * (n / a)) ≤ 8 * n := by
        calc 10 * (8 * k * 2 ^ k * (n / a)) = 8 * ((10 * k * 2 ^ k) * (n / a)) := by ring
          _ ≤ 8 * (a * (n / a)) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ ha)
          _ ≤ 8 * n := Nat.mul_le_mul_left 8 (Nat.mul_div_le _ _)
      omega
  refine ⟨ha1, ?_⟩; simp only [hcond, ↓reduceIte]
  have hhalf : n / 2 ≤ n - k * a := by omega
  calc n / 2 ^ (k + 3) = (n / 2) / 2 ^ (k + 2) := by
        rw [pow_succ, mul_comm, Nat.div_div_eq_div_mul]
    _ ≤ (n - k * a) / 2 ^ (k + 2) := Nat.div_le_div_right hhalf

private theorem combine_agree_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (Part : VariablePartition ι m) (xA₁ xA₂ xB₁ xB₂ xW : _) (S : Finset ι)
    (hS : Disjoint S Part.A ∨ Disjoint S Part.B) :
    (∀ i ∈ S, Part.combine xA₂ xB₂ xW i = Part.combine xA₁ xB₂ xW i) ∨
      (∀ i ∈ S, Part.combine xA₁ xB₁ xW i = Part.combine xA₁ xB₂ xW i) := by
  rcases hS with hA | hB
  · left; intro i hi; have hiA := Finset.disjoint_left.mp hA hi
    by_cases hiB : i ∈ Part.B
    · simp only [Part.combine_apply_mem_B _ _ _ hiB]
    · simp only [Part.combine_apply_mem_W _ _ _ (Part.mem_W_of_notMem hiA hiB)]
  · right; intro i hi; have hiB := Finset.disjoint_left.mp hB hi
    by_cases hiA : i ∈ Part.A
    · simp only [Part.combine_apply_mem_A _ _ _ hiA]
    · simp only [Part.combine_apply_mem_W _ _ _ (Part.mem_W_of_notMem hiA hiB)]

private theorem isEmbeddedRectangle_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 2 * m ≤ Fintype.card ι) :
    IsEmbeddedRectangle m (Set.univ : Set (ι → Bool)) := by
  rw [isEmbeddedRectangle_iff_cross_closed]
  obtain ⟨P⟩ := VariablePartition.exists_of_two_mul_le_card (ι := ι) hm
  exact ⟨P, fun _ _ _ _ _ _ _ ↦ Set.mem_univ _⟩

private theorem isEmbeddedRectangle_shrink_set {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m₁ m₂ : ℕ} (hm : m₂ ≤ m₁) {S : Set (ι → Bool)} (hS : IsEmbeddedRectangle m₁ S) :
    IsEmbeddedRectangle m₂ S := by
  rw [isEmbeddedRectangle_iff_cross_closed] at hS ⊢
  obtain ⟨Part, hPart⟩ := hS
  obtain ⟨P', hWsub, hAsub, hBsub⟩ := VariablePartition.exists_shrink hm Part
  refine ⟨P', fun xA₁ xA₂ xB₁ xB₂ xW hx hy ↦ ?_⟩
  let x := P'.combine xA₁ xB₁ xW; let y := P'.combine xA₂ xB₂ xW; let z := P'.combine xA₁ xB₂ xW
  have hAx : Part.restrictA z = Part.restrictA x := by
    refine funext fun ⟨i, hi⟩ ↦ ?_
    have hiP' := fun hiB ↦ Finset.disjoint_left.mp Part.disjoint_AB hi (hBsub hiB)
    by_cases hiA' : i ∈ P'.A
    · exact (P'.combine_apply_mem_A _ _ _ hiA').trans (P'.combine_apply_mem_A _ _ _ hiA').symm
    · exact (P'.combine_apply_mem_W _ _ _ (P'.mem_W_of_notMem hiA' hiP')).trans
        (P'.combine_apply_mem_W _ _ _ (P'.mem_W_of_notMem hiA' hiP')).symm
  have hBy : Part.restrictB z = Part.restrictB y := by
    refine funext fun ⟨i, hi⟩ ↦ ?_
    have hiP' := fun hiA ↦ Finset.disjoint_left.mp Part.disjoint_AB (hAsub hiA) hi
    by_cases hiB' : i ∈ P'.B
    · exact (P'.combine_apply_mem_B _ _ _ hiB').trans (P'.combine_apply_mem_B _ _ _ hiB').symm
    · exact (P'.combine_apply_mem_W _ _ _ (P'.mem_W_of_notMem hiP' hiB')).trans
        (P'.combine_apply_mem_W _ _ _ (P'.mem_W_of_notMem hiP' hiB')).symm
  have hWx : Part.restrictW z = Part.restrictW x := funext fun ⟨i, hi⟩ ↦
    (P'.combine_apply_mem_W _ _ _ (hWsub hi)).trans (P'.combine_apply_mem_W _ _ _ (hWsub hi)).symm
  have hWy : Part.restrictW y = Part.restrictW x := funext fun ⟨i, hi⟩ ↦
    (P'.combine_apply_mem_W _ _ _ (hWsub hi)).trans (P'.combine_apply_mem_W _ _ _ (hWsub hi)).symm
  have hz' := hPart (Part.restrictA x) (Part.restrictA y) (Part.restrictB x) (Part.restrictB y)
    (Part.restrictW x) (by rwa [Part.combine_restrict]) (by rwa [← hWy, Part.combine_restrict])
  rwa [← hAx, ← hBy, ← hWx, Part.combine_restrict] at hz'

private theorem exists_variablePartition_avoiding_nat_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r k a : ℕ} (Z : Fin r → Finset ι) (W₀ : Finset ι) (hW₀ : W₀.card ≤ k * a)
    (hZ : ∀ j, (Z j).card ≤ Fintype.card ι / a)
    (hk : ∀ i ∈ Finset.univ \ W₀, (Finset.univ.filter fun j ↦ i ∈ Z j).card ≤ k) :
    ∃ P : VariablePartition ι
      (if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
        (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0),
      W₀ ⊆ P.W ∧ ∀ j : Fin r, Disjoint (Z j) P.A ∨ Disjoint (Z j) P.B := by
  let m := if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
    (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0
  by_cases hm0 : m = 0
  · obtain ⟨P⟩ := VariablePartition.exists_of_two_mul_le_card (ι := ι) (by omega : 2 * m ≤ _)
    have hP0 : P.A = ∅ ∧ P.B = ∅ := by
      rw [← Finset.card_eq_zero, ← Finset.card_eq_zero]
      exact ⟨P.card_A.trans hm0, P.card_B.trans hm0⟩
    exact ⟨P, fun i _ ↦ P.mem_W_of_notMem (by simp [hP0.left]) (by simp [hP0.right]),
      fun _ ↦ Or.inl (by rw [hP0.left]; exact Finset.disjoint_empty_right _)⟩
  · have hcond : 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a := by
      by_contra hnot; exact hm0 (by dsimp only [m]; simp only [hnot, ↓reduceIte])
    have hU : Fintype.card ι - k * a ≤ (Finset.univ \ W₀).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ W₀), Finset.card_univ]; omega
    obtain ⟨P, hPW, hPZ⟩ := exists_variablePartition_avoiding Z W₀ hZ hk (lt_of_lt_of_le hcond hU)
    have hm_le : m ≤ (Finset.univ \ W₀).card / 2 ^ (k + 2) := by
      dsimp only [m]; simp only [hcond, ↓reduceIte]; exact Nat.div_le_div_right hU
    obtain ⟨P', hWsub, hAsub, hBsub⟩ := VariablePartition.exists_shrink hm_le P
    exact ⟨P', hPW.trans hWsub, fun j ↦ (hPZ j).elim
      (fun hA ↦ Or.inl (hA.mono_right hAsub)) (fun hB ↦ Or.inr (hB.mono_right hBsub))⟩

end Helpers

/-! ### Section 3: Nondeterministic Trail-Partition Theorem -/

section NBPTrailPartition

/-- A trace step of an NBP `P` is either an explicit contact wire index `(u, idx)` or a
rectifier vertex pair `(u, v)`. -/
inductive NBPTraceStep {ι : Type u} {α : Type v} {V : ℕ} (P : NBP ι α V) : Type where
  /-- Explicit contact wire `(u, idx)` whose label is `some _`. -/
  | contact (u : Fin V) (idx : Fin (nbpWiresAt P u).length)
      (h : ((nbpWiresAt P u)[idx]).label.isSome = true) : NBPTraceStep P
  /-- Unlabeled rectifier edge between vertices `u` and `v`. -/
  | rectifier (u v : Fin V) : NBPTraceStep P

private def nbpTraceStepEquiv {ι : Type u} {α : Type v} {V : ℕ} (P : NBP ι α V) :
    NBPTraceStep P ≃
      (Σ u : Fin V, { idx : Fin (nbpWiresAt P u).length //
          ((nbpWiresAt P u)[idx]).label.isSome = true }) ⊕
        (Fin V × Fin V) where
  toFun | .contact u idx h => Sum.inl ⟨u, ⟨idx, h⟩⟩ | .rectifier u v => Sum.inr (u, v)
  invFun | Sum.inl ⟨u, ⟨idx, h⟩⟩ => .contact u idx h | Sum.inr (u, v) => .rectifier u v
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with ⟨_, ⟨_, _⟩⟩ | ⟨_, _⟩ <;> rfl

instance instDecidableEqNBPTraceStep {ι : Type u} {α : Type v} {V : ℕ} (P : NBP ι α V) :
    DecidableEq (NBPTraceStep P)
  | .contact u₁ i₁ _, .contact u₂ i₂ _ =>
    if h : u₁ = u₂ then by subst h; exact decidable_of_iff (i₁ = i₂) (by simp)
    else isFalse fun eq ↦ by cases eq; exact h rfl
  | .rectifier u₁ v₁, .rectifier u₂ v₂ => decidable_of_iff (u₁ = u₂ ∧ v₁ = v₂) (by simp)
  | .contact _ _ _, .rectifier _ _ => isFalse fun h ↦ by cases h
  | .rectifier _ _, .contact _ _ _ => isFalse fun h ↦ by cases h

instance instFintypeNBPTraceStep {ι : Type u} {α : Type v} {V : ℕ} (P : NBP ι α V) :
    Fintype (NBPTraceStep P) :=
  Fintype.ofEquiv ((Σ u : Fin V, { idx : Fin (nbpWiresAt P u).length //
      ((nbpWiresAt P u)[idx]).label.isSome = true }) ⊕ (Fin V × Fin V))
    { toFun := Sum.elim (fun s ↦ .contact s.fst s.snd.val s.snd.property)
        (fun s ↦ .rectifier s.fst s.snd)
      invFun := fun | .contact u i h => Sum.inl ⟨u, i, h⟩ | .rectifier u v => Sum.inr (u, v)
      left_inv := fun s ↦ by rcases s with ⟨_, _, _⟩ | ⟨_, _⟩ <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }

private theorem card_subtype_fin_list_eq_countP {β : Type*} (l : List β) (p : β → Bool) :
    Fintype.card { idx : Fin l.length // p l[idx] = true } = l.countP p := by
  induction l with
  | nil =>
    have : IsEmpty { idx : Fin ([] : List β).length // p ([] : List β)[idx] = true } :=
      ⟨fun x ↦ x.val.elim0⟩
    simp only [List.countP_nil, Fintype.card_eq_zero]
  | cons a l ih =>
    rw [Fintype.card_subtype, Finset.card_filter]
    have hsum : (∑ i : Fin (l.length + 1), if p (a :: l)[i] = true then 1 else 0) =
        (if p a = true then 1 else 0) + ∑ i : Fin l.length, if p l[i] = true then 1 else 0 := by
      rw [Fin.sum_univ_succ]; rfl
    have hih : (∑ i : Fin l.length, if p l[i] = true then 1 else 0) = l.countP p := by
      rw [← ih, Fintype.card_subtype, Finset.card_filter]
    change (∑ i : Fin (l.length + 1), if p (a :: l)[i] = true then 1 else 0) = (a :: l).countP p
    rw [hsum, hih, List.countP_cons]
    cases p a <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, add_comm]

private theorem nbp_size_eq_sum_countP {ι : Type u} {α : Type v} {V : ℕ} (P : NBP ι α V) :
    P.size = ∑ u : Fin V, (nbpWiresAt P u).countP (·.label.isSome) := by
  induction P with
  | target => simp only [NBP.size, Fin.sum_univ_one, nbpWiresAt_target, List.countP_nil]
  | node P wires ih =>
    simp only [NBP.size, Fin.sum_univ_castSucc, nbpWiresAt_node_castSucc, nbpWiresAt_node_last, ih]
    rfl

/-- Exact cardinality of `NBPTraceStep P`: `P.size + V ^ 2`. -/
theorem card_nbpTraceStep {ι : Type u} {α : Type v} {V : ℕ} (P : NBP ι α V) :
    Fintype.card (NBPTraceStep P) = P.size + V ^ 2 := by
  rw [Fintype.card_congr (nbpTraceStepEquiv P), Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, ← sq, Fintype.card_sigma, nbp_size_eq_sum_countP]
  congr 1; exact Finset.sum_congr rfl fun u _ ↦
    card_subtype_fin_list_eq_countP (nbpWiresAt P u) (·.label.isSome)

section NBPDecomposition

variable {ι : Type u} {α : Type v}

private structure NBPSegment {V : ℕ} (P : NBP ι α V) where
  startV : Fin V
  endV : Fin V
  segPath : NBPPath P startV endV
  wire : NBP.Wire ι α endV.val
  wireMem : wire ∈ nbpWiresAt P endV

private def NBPSegment.nextV {V : ℕ} {P : NBP ι α V} (s : NBPSegment P) : Fin V :=
  ⟨s.wire.head.val, Nat.lt_trans s.wire.head.isLt s.endV.isLt⟩

private structure NBPTrail {V : ℕ} (P : NBP ι α V) (z : Fin V) where
  segs : List (NBPSegment P)
  lastV : Fin V
  lastPath : NBPPath P lastV z

private def nbpSegsChained {V : ℕ} {P : NBP ι α V} : Fin V → List (NBPSegment P) → Fin V → Prop
  | w, [], lastV => w = lastV
  | w, s :: rest, lastV => s.startV = w ∧ nbpSegsChained s.nextV rest lastV

private noncomputable def nbpGreedyTrailAux [Fintype ι] [DecidableEq ι] {V : ℕ}
    (P : NBP ι α V) (L : ℕ) {z : Fin V} (w u : Fin V) (pre : NBPPath P w u) :
    NBPPath P u z → NBPTrail P z
  | .nil _ => ⟨[], w, pre⟩
  | .cons e he rest =>
    let u' : Fin V := ⟨e.head.val, Nat.lt_trans e.head.isLt u.isLt⟩
    if (nbpSegVars P w u').card ≤ L then
      nbpGreedyTrailAux P L w u' (pre.append (.cons e he (.nil u'))) rest
    else
      let tr := nbpGreedyTrailAux P L u' u' (.nil u') rest
      ⟨⟨w, u, pre, e, he⟩ :: tr.segs, tr.lastV, tr.lastPath⟩

private theorem nbpGreedyTrailAux_spec [Fintype ι] [DecidableEq ι] [DecidableEq α] {V : ℕ}
    (P : NBP ι α V) (L : ℕ) {z : Fin V} (w u : Fin V) (pre : NBPPath P w u)
    (suf : NBPPath P u z) (x : ι → α)
    (hwu : (nbpSegVars P w u).card ≤ L) (hpre : pre.IsOn x) (hsuf : suf.IsOn x) :
    let tr := nbpGreedyTrailAux P L w u pre suf
    nbpSegsChained w tr.segs tr.lastV ∧
      (∀ s ∈ tr.segs, (nbpSegVars P s.startV s.endV).card ≤ L ∧
        L < (nbpSegVars P s.startV s.nextV).card ∧ s.segPath.IsOn x ∧ s.wire.on x = true) ∧
      (nbpSegVars P tr.lastV z).card ≤ L ∧ tr.lastPath.IsOn x := by
  induction suf generalizing w with
  | nil _ =>
    simp only [nbpGreedyTrailAux, nbpSegsChained, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, true_and]; exact ⟨hwu, hpre⟩
  | @cons u _ e he rest ih =>
    simp only [NBPPath.isOn_cons] at hsuf
    by_cases hle : (nbpSegVars P w ⟨e.head.val, Nat.lt_trans e.head.isLt u.isLt⟩).card ≤ L
    · have htr : nbpGreedyTrailAux P L w u pre (.cons e he rest) =
          nbpGreedyTrailAux P L w _ (pre.append (.cons e he (.nil _))) rest := by
        dsimp only [nbpGreedyTrailAux]; split_ifs with h <;> [rfl; exact absurd hle h]
      have hpre' : (pre.append (.cons e he (.nil _))).IsOn x := by
        simp only [NBPPath.isOn_append, NBPPath.isOn_cons, NBPPath.isOn_nil, and_true]
        exact ⟨hpre, hsuf.left⟩
      rw [htr]; exact ih w _ hle hpre' hsuf.right
    · have ih' := ih _ (.nil _)
        (by rw [nbpSegVars_self, Finset.card_empty]; exact Nat.zero_le _) trivial hsuf.right
      have htr : nbpGreedyTrailAux P L w u pre (.cons e he rest) =
          let tr := nbpGreedyTrailAux P L ⟨e.head.val, Nat.lt_trans e.head.isLt u.isLt⟩
            ⟨e.head.val, Nat.lt_trans e.head.isLt u.isLt⟩ (.nil _) rest
          ⟨⟨w, u, pre, e, he⟩ :: tr.segs, tr.lastV, tr.lastPath⟩ := by
        dsimp only [nbpGreedyTrailAux]; split_ifs with h <;> [exact absurd h hle; rfl]
      rw [htr]; exact ⟨⟨rfl, ih'.1⟩, fun s hs ↦ (List.mem_cons.mp hs).elim
        (fun h ↦ h ▸ ⟨hwu, Nat.lt_of_not_ge hle, hpre, hsuf.left⟩) (ih'.2.1 s), ih'.2.2⟩

private noncomputable def wireToTraceStep {V : ℕ} {P : NBP ι α V} {u : Fin V}
    (w : NBP.Wire ι α u.val) (hw : w ∈ nbpWiresAt P u) : NBPTraceStep P :=
  if hsome : w.label.isSome = true then
    let ex := List.mem_iff_getElem.mp hw
    .contact u ⟨ex.choose, ex.choose_spec.1⟩ (by
      have hg := ex.choose_spec.2
      change ((nbpWiresAt P u)[ex.choose]'ex.choose_spec.1).label.isSome = true
      rw [hg]; exact hsome)
  else .rectifier u ⟨w.head.val, Nat.lt_trans w.head.isLt u.isLt⟩

private def traceStepStart {V : ℕ} {P : NBP ι α V} : NBPTraceStep P → Fin V
  | .contact u _ _ => u | .rectifier u _ => u

private def traceStepEnd {V : ℕ} {P : NBP ι α V} : NBPTraceStep P → Fin V
  | .contact u idx _ =>
    ⟨((nbpWiresAt P u)[idx]).head.val, Nat.lt_trans ((nbpWiresAt P u)[idx]).head.isLt u.isLt⟩
  | .rectifier _ v => v

private def traceStepVar {V : ℕ} {P : NBP ι α V} : NBPTraceStep P → Option ι
  | .contact u idx _ => ((nbpWiresAt P u)[idx]).label.map Prod.fst | .rectifier _ _ => none

private def traceStepWireExists {V : ℕ} {P : NBP ι α V} : NBPTraceStep P → Prop
  | .contact _ _ _ => True
  | .rectifier u v => ∃ w ∈ nbpWiresAt P u, w.head.val = v.val ∧ w.label = none

private def traceStepIsOn [DecidableEq α] {V : ℕ} {P : NBP ι α V} :
    NBPTraceStep P → (ι → α) → Prop
  | .contact u idx _, x => ((nbpWiresAt P u)[idx]).on x = true | .rectifier _ _, _ => True

private theorem wireToTraceStep_spec [DecidableEq α] {V : ℕ} {P : NBP ι α V} {u : Fin V}
    (w : NBP.Wire ι α u.val) (hw : w ∈ nbpWiresAt P u) (x : ι → α) :
    traceStepStart (wireToTraceStep w hw) = u ∧
      traceStepEnd (wireToTraceStep w hw) = ⟨w.head.val, Nat.lt_trans w.head.isLt u.isLt⟩ ∧
      traceStepWireExists (wireToTraceStep w hw) ∧
      (w.on x = true → traceStepIsOn (wireToTraceStep w hw) x) := by
  dsimp only [wireToTraceStep]; split_ifs with hsome
  · refine ⟨rfl, ?_, trivial, fun hx ↦ ?_⟩
    · simp only [traceStepEnd]; ext; simp only [Fin.getElem_fin]
      rw [(List.mem_iff_getElem.mp hw).choose_spec.2]
    · simp only [traceStepIsOn, Fin.getElem_fin]
      rw [(List.mem_iff_getElem.mp hw).choose_spec.2]; exact hx
  · refine ⟨rfl, rfl, ⟨w, hw, rfl, ?_⟩, fun _ ↦ trivial⟩
    cases hlab : w.label with | none => rfl | some _ => exfalso; exact hsome (by simp [hlab])

private theorem traceStepIsOn_congr [DecidableEq α] {V : ℕ} {P : NBP ι α V}
    (step : NBPTraceStep P) {x y : ι → α} (hxy : ∀ i, traceStepVar step = some i → x i = y i) :
    traceStepIsOn step x ↔ traceStepIsOn step y := by
  cases step with
  | rectifier _ _ => simp only [traceStepIsOn]
  | contact u idx h =>
    simp only [traceStepIsOn, NBP.Wire.on]
    cases hlab : ((nbpWiresAt P u)[idx]).label with
    | none => exfalso; simp only [hlab, Option.isSome_none, Bool.false_eq_true] at h
    | some p0 =>
      have hi : traceStepVar (NBPTraceStep.contact u idx h) = some p0.1 := by
        simp only [traceStepVar, hlab, Option.map_some]
      rw [Option.all_some, Option.all_some, hxy p0.1 hi]

private noncomputable def traceStepPath {V : ℕ} (P : NBP ι α V) :
    (step : NBPTraceStep P) → traceStepWireExists step →
      NBPPath P (traceStepStart step) (traceStepEnd step)
  | .contact u idx _, _ => .cons ((nbpWiresAt P u)[idx]) (List.getElem_mem _) (.nil _)
  | .rectifier u v, hex =>
    let hhead : (⟨hex.choose.head.val, Nat.lt_trans hex.choose.head.isLt u.isLt⟩ : Fin V) = v :=
      Fin.ext hex.choose_spec.2.1
    .cons hex.choose hex.choose_spec.1 (hhead.ndrec (motive := fun z ↦
      NBPPath P ⟨hex.choose.head.val, Nat.lt_trans hex.choose.head.isLt u.isLt⟩ z) (.nil _))

private theorem traceStepIsOn_implies_pathIsOn [DecidableEq α] {V : ℕ} (P : NBP ι α V)
    (step : NBPTraceStep P) (hw : traceStepWireExists step) (x : ι → α)
    (hx : traceStepIsOn step x) : (traceStepPath P step hw).IsOn x := by
  cases step with
  | contact u idx _ =>
    dsimp only [traceStepPath]
    exact (NBPPath.isOn_cons ..).mpr ⟨hx, (NBPPath.isOn_nil ..).mpr trivial⟩
  | rectifier u v =>
    dsimp only [traceStepPath]; have hspec := hw.choose_spec
    have hon : hw.choose.on x = true := by simp only [NBP.Wire.on, hspec.2.2, Option.all_none]
    have hcast : ∀ {a b : Fin V} (h : a = b),
        (h.ndrec (motive := fun z ↦ NBPPath P a z) (NBPPath.nil a)).IsOn x := by
      intro a b h; subst h; exact trivial
    exact ⟨hon, hcast (Fin.ext hspec.2.1)⟩

private def IsValidNBPTrace [Fintype ι] [DecidableEq ι] {V : ℕ} (P : NBP ι α V) (L : ℕ) :
    Fin V → List (NBPTraceStep P) → Prop
  | w, [] => Nonempty (NBPPath P w (nbpTarget P)) ∧ (nbpSegVars P w (nbpTarget P)).card ≤ L
  | w, step :: rest =>
    Nonempty (NBPPath P w (traceStepStart step)) ∧ (nbpSegVars P w (traceStepStart step)).card ≤ L ∧
      traceStepWireExists step ∧ IsValidNBPTrace P L (traceStepEnd step) rest

private def nbpTraceFiber [DecidableEq α] {V : ℕ} (P : NBP ι α V) :
    Fin V → List (NBPTraceStep P) → Set (ι → α)
  | w, [] => {x | ∃ p : NBPPath P w (nbpTarget P), p.IsOn x}
  | w, step :: rest =>
    {x | (∃ p : NBPPath P w (traceStepStart step), p.IsOn x) ∧
      traceStepIsOn step x ∧ x ∈ nbpTraceFiber P (traceStepEnd step) rest}

private noncomputable def nbpTraceSegVars [Fintype ι] [DecidableEq ι] {V : ℕ} (P : NBP ι α V) :
    Fin V → List (NBPTraceStep P) → List (Finset ι)
  | w, [] => [nbpSegVars P w (nbpTarget P)]
  | w, step :: rest =>
    nbpSegVars P w (traceStepStart step) :: nbpTraceSegVars P (traceStepEnd step) rest

private def nbpTraceCutVars {V : ℕ} (P : NBP ι α V) [DecidableEq ι] :
    List (NBPTraceStep P) → Finset ι
  | [] => ∅
  | step :: rest => match traceStepVar step with
    | none => nbpTraceCutVars P rest | some i => insert i (nbpTraceCutVars P rest)

private theorem nbpTraceCutVars_card_le {V : ℕ} (P : NBP ι α V) [DecidableEq ι]
    (steps : List (NBPTraceStep P)) : (nbpTraceCutVars P steps).card ≤ steps.length := by
  induction steps with
  | nil => simp only [nbpTraceCutVars, Finset.card_empty, List.length_nil, le_rfl]
  | cons step rest ih =>
    simp only [nbpTraceCutVars, List.length_cons]
    cases traceStepVar step with
    | none => exact Nat.le_succ_of_le ih
    | some i => exact Nat.le_trans (Finset.card_insert_le i _) (Nat.succ_le_succ ih)

private theorem mem_nbpTraceCutVars_of_mem {V : ℕ} (P : NBP ι α V) [DecidableEq ι]
    {steps : List (NBPTraceStep P)} {step : NBPTraceStep P} (hs : step ∈ steps)
    {i : ι} (hi : traceStepVar step = some i) : i ∈ nbpTraceCutVars P steps := by
  induction steps with
  | nil => cases hs
  | cons s rest ih =>
    simp only [nbpTraceCutVars]; rcases List.mem_cons.mp hs with rfl | hrest
    · rw [hi]; exact Finset.mem_insert_self i _
    · cases traceStepVar s with
      | none => exact ih hrest | some _ => exact Finset.mem_insert_of_mem (ih hrest)

private theorem nbpTraceSegVars_card_le [Fintype ι] [DecidableEq ι] {V : ℕ} (P : NBP ι α V)
    {L : ℕ} {w : Fin V} {steps : List (NBPTraceStep P)} (hv : IsValidNBPTrace P L w steps)
    (j : Fin (nbpTraceSegVars P w steps).length) : (nbpTraceSegVars P w steps)[j].card ≤ L := by
  induction steps generalizing w with
  | nil => rcases j with ⟨jv, hjv⟩; cases jv with
    | zero => exact hv.right
    | succ _ => exfalso; simp only [nbpTraceSegVars, List.length_singleton] at hjv; omega
  | cons step rest ih => rcases j with ⟨jv, hjv⟩; cases jv with
    | zero => exact hv.right.left
    | succ j' => exact ih hv.right.right.right ⟨j', Nat.lt_of_succ_lt_succ hjv⟩

private theorem exists_nbpPath_splice_trace [Fintype ι] [DecidableEq ι] {V : ℕ} (P : NBP ι α V)
    {L : ℕ} (i : ι) :
    ∀ (w : Fin V) (steps : List (NBPTraceStep P)), IsValidNBPTrace P L w steps →
      ∃ p : NBPPath P w (nbpTarget P),
        (nbpTraceSegVars P w steps).countP (fun S ↦ decide (i ∈ S)) ≤ p.queryCount i
  | w, [], hv => by
    simp only [nbpTraceSegVars, List.countP_cons, List.countP_nil]
    by_cases hi : i ∈ nbpSegVars P w (nbpTarget P)
    · obtain ⟨p, hp⟩ := (mem_nbpSegVars_iff P w (nbpTarget P) i).mp hi
      exact ⟨p, by simp only [decide_eq_true_eq, hi, ↓reduceIte, zero_add]; exact hp⟩
    · obtain ⟨p⟩ := hv.left
      exact ⟨p, by simp only [decide_eq_true_eq, hi, ↓reduceIte, zero_add, Nat.zero_le]⟩
  | w, step :: rest, hv => by
    obtain ⟨hpath, _, hwire, hrest⟩ := hv
    obtain ⟨p_rest, hp_rest⟩ := exists_nbpPath_splice_trace P i (traceStepEnd step) rest hrest
    by_cases hi : i ∈ nbpSegVars P w (traceStepStart step)
    · obtain ⟨p_seg, hp_seg⟩ := (mem_nbpSegVars_iff P w (traceStepStart step) i).mp hi
      refine ⟨p_seg.append ((traceStepPath P step hwire).append p_rest), ?_⟩
      simp only [nbpTraceSegVars, List.countP_cons, decide_eq_true_eq, hi, ↓reduceIte,
        NBPPath.queryCount_append]; omega
    · obtain ⟨p_seg⟩ := hpath
      refine ⟨p_seg.append ((traceStepPath P step hwire).append p_rest), ?_⟩
      simp only [nbpTraceSegVars, List.countP_cons, decide_eq_true_eq, hi, ↓reduceIte,
        Nat.add_zero, NBPPath.queryCount_append]; omega

private theorem countP_list_eq_filter_card {β : Type*} (l : List β) (p : β → Bool) :
    l.countP p = (Finset.univ.filter fun j : Fin l.length ↦ p l[j] = true).card := by
  rw [← card_subtype_fin_list_eq_countP, Fintype.card_subtype]

private theorem nbpTraceFiber_subset_accepts [DecidableEq α] {V : ℕ} (P : NBP ι α V)
    {L : ℕ} [Fintype ι] [DecidableEq ι] :
    ∀ (w : Fin V) (steps : List (NBPTraceStep P)), IsValidNBPTrace P L w steps →
      ∀ x ∈ nbpTraceFiber P w steps, ∃ p : NBPPath P w (nbpTarget P), p.IsOn x
  | _, [], _, _, hx => hx
  | _, step :: rest, hv, x, hx => by
    obtain ⟨⟨p_seg, hp_seg⟩, hstep_on, hx_rest⟩ := hx
    obtain ⟨p_rest, hp_rest⟩ := nbpTraceFiber_subset_accepts P (traceStepEnd step) rest
      hv.right.right.right x hx_rest
    refine ⟨p_seg.append ((traceStepPath P step hv.right.right.left).append p_rest), ?_⟩
    simp only [NBPPath.isOn_append]
    exact ⟨hp_seg, traceStepIsOn_implies_pathIsOn P step hv.right.right.left x hstep_on, hp_rest⟩

private theorem nbpGreedyTrail_toSteps_spec [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {V : ℕ} (P : NBP ι α V) {k a : ℕ} (hP : NBPIsSyntacticReadK P k) (ha : 1 ≤ a)
    {x : ι → α} (hx : P.Accepts x) :
    ∃ steps : List (NBPTraceStep P), steps.length ≤ k * a ∧
      IsValidNBPTrace P (Fintype.card ι / a) (nbpSource P) steps ∧
      x ∈ nbpTraceFiber P (nbpSource P) steps := by
  let L := Fintype.card ι / a; obtain ⟨p, hp⟩ := (nbpAccepts_iff_exists_isOn P x).mp hx
  let tr := nbpGreedyTrailAux P L (nbpSource P) (nbpSource P) (.nil (nbpSource P)) p
  have hspec := nbpGreedyTrailAux_spec P L (nbpSource P) (nbpSource P) (.nil (nbpSource P)) p x
    (by rw [nbpSegVars_self, Finset.card_empty]; exact Nat.zero_le _) trivial hp
  let steps := tr.segs.map fun s ↦ wireToTraceStep s.wire s.wireMem
  have hlen : steps.length ≤ k * a := by
    rw [List.length_map]
    let Z : Fin tr.segs.length → Finset ι := fun j ↦ nbpSegVars P tr.segs[j].startV tr.segs[j].nextV
    have hlow : tr.segs.length * (L + 1) ≤ ∑ j : Fin tr.segs.length, (Z j).card := by
      calc tr.segs.length * (L + 1) = ∑ _j : Fin tr.segs.length, (L + 1) := by simp
        _ ≤ ∑ j : Fin tr.segs.length, (Z j).card :=
            Finset.sum_le_sum fun j _ ↦ (hspec.2.1 tr.segs[j] (List.getElem_mem _)).2.1
    have splice_aux : ∀ (i : ι) (w : Fin V) (segs : List (NBPSegment P)),
        nbpSegsChained w segs tr.lastV → ∃ q : NBPPath P w (nbpTarget P),
          (segs.countP fun s ↦ decide (i ∈ nbpSegVars P s.startV s.nextV)) ≤ q.queryCount i := by
      intro i w segs hch'; induction segs generalizing w with
      | nil => exact ⟨hch' ▸ tr.lastPath, by simp⟩
      | cons s rest ih =>
        obtain ⟨hsw, hrest⟩ := hch'; obtain ⟨q_rest, hq_rest⟩ := ih s.nextV hrest
        by_cases hi : i ∈ nbpSegVars P s.startV s.nextV
        · obtain ⟨q_seg, hq_seg⟩ := (mem_nbpSegVars_iff P s.startV s.nextV i).mp hi
          refine ⟨(hsw ▸ q_seg).append q_rest, ?_⟩
          simp only [List.countP_cons, decide_eq_true_eq, hi, ↓reduceIte, NBPPath.queryCount_append]
          have : (hsw ▸ q_seg).queryCount i = q_seg.queryCount i := by cases hsw; rfl
          omega
        · refine ⟨(hsw ▸ (s.segPath.append (.cons s.wire s.wireMem (.nil s.nextV)))).append
              q_rest, ?_⟩
          simp only [List.countP_cons, decide_eq_true_eq, hi, ↓reduceIte, Nat.add_zero,
            NBPPath.queryCount_append]; omega
    have hup : ∑ j : Fin tr.segs.length, (Z j).card ≤ Fintype.card ι * k := by
      rw [sum_card_eq_sum_filter_card]
      calc ∑ i : ι, (Finset.univ.filter fun j : Fin tr.segs.length ↦ i ∈ Z j).card
          ≤ ∑ _i : ι, k := Finset.sum_le_sum fun i _ ↦ by
            obtain ⟨q, hq⟩ := splice_aux i (nbpSource P) tr.segs hspec.1
            have hcnt := countP_list_eq_filter_card tr.segs
              (fun s ↦ decide (i ∈ nbpSegVars P s.startV s.nextV))
            simp only [decide_eq_true_eq] at hcnt
            exact le_trans (hcnt ▸ hq) ((nbpIsSyntacticReadK_iff P k).mp hP q i)
        _ = Fintype.card ι * k := by simp
    exact nat_le_mul_of_mul_div_succ_le ha (le_trans hlow hup)
  have hvf : ∀ (w : Fin V) (segs : List (NBPSegment P)), nbpSegsChained w segs tr.lastV →
      (∀ s ∈ segs, (nbpSegVars P s.startV s.endV).card ≤ L ∧
        s.segPath.IsOn x ∧ s.wire.on x = true) →
      IsValidNBPTrace P L w (segs.map fun s ↦ wireToTraceStep s.wire s.wireMem) ∧
        x ∈ nbpTraceFiber P w (segs.map fun s ↦ wireToTraceStep s.wire s.wireMem) := by
    intro w segs hch' hs'; induction segs generalizing w with
    | nil =>
      simp only [List.map_nil, IsValidNBPTrace, nbpTraceFiber, Set.mem_ofPred_eq]
      have hlast : tr.lastV = w := hch'.symm
      exact ⟨⟨⟨hlast ▸ tr.lastPath⟩, by cases hlast; exact hspec.2.2.1⟩,
        ⟨hlast ▸ tr.lastPath, by cases hlast; exact hspec.2.2.2⟩⟩
    | cons s rest ih =>
      obtain ⟨hsw, hrest⟩ := hch'
      have ih' := ih s.nextV hrest (fun t ht ↦ hs' t (List.mem_cons_of_mem s ht))
      have hw := wireToTraceStep_spec s.wire s.wireMem x; have hs0 := hs' s List.mem_cons_self
      simp only [List.map_cons, IsValidNBPTrace, nbpTraceFiber, Set.mem_ofPred_eq]
      rw [hw.1, hw.2.1]
      exact ⟨⟨⟨hsw ▸ s.segPath⟩, by cases hsw; exact hs0.1, hw.2.2.1, ih'.left⟩,
        ⟨⟨hsw ▸ s.segPath, by cases hsw; exact hs0.2.1⟩, hw.2.2.2 hs0.2.2, ih'.right⟩⟩
  have hres := hvf (nbpSource P) tr.segs hspec.1
    (fun s hs ↦ ⟨(hspec.2.1 s hs).1, (hspec.2.1 s hs).2.2.1, (hspec.2.1 s hs).2.2.2⟩)
  exact ⟨steps, hlen, hres.left, hres.right⟩

private theorem isEmbeddedRectangle_nbpTraceFiber [Fintype ι] [DecidableEq ι] {V k a : ℕ}
    (P : NBP ι Bool V) (hP : NBPIsSyntacticReadK P k) (steps : List (NBPTraceStep P))
    (hlen : steps.length ≤ k * a)
    (hv : IsValidNBPTrace P (Fintype.card ι / a) (nbpSource P) steps) :
    IsEmbeddedRectangle
      (if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
        (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0)
      (nbpTraceFiber P (nbpSource P) steps) := by
  let Zlist := nbpTraceSegVars P (nbpSource P) steps
  let Z : Fin Zlist.length → Finset ι := fun j ↦ Zlist[j]; let W₀ := nbpTraceCutVars P steps
  have hk : ∀ i ∈ Finset.univ \ W₀,
      (Finset.univ.filter fun j : Fin Zlist.length ↦ i ∈ Z j).card ≤ k := fun i _ ↦ by
    obtain ⟨p, hp⟩ := exists_nbpPath_splice_trace P i (nbpSource P) steps hv
    have hcnt := countP_list_eq_filter_card Zlist (fun S ↦ decide (i ∈ S))
    simp only [decide_eq_true_eq] at hcnt
    exact le_trans (hcnt ▸ hp) ((nbpIsSyntacticReadK_iff P k).mp hP p i)
  obtain ⟨Part, hPW₀, hPZ⟩ := exists_variablePartition_avoiding_nat_bound Z W₀
    (le_trans (nbpTraceCutVars_card_le P steps) hlen) (nbpTraceSegVars_card_le P hv) hk
  rw [isEmbeddedRectangle_iff_cross_closed]
  refine ⟨Part, fun xA₁ xA₂ xB₁ xB₂ xW hx hy ↦ ?_⟩
  have hfiber : ∀ (w : Fin V) (sts : List (NBPTraceStep P)),
      IsValidNBPTrace P (Fintype.card ι / a) w sts → nbpTraceCutVars P sts ⊆ Part.W →
      (∀ j : Fin (nbpTraceSegVars P w sts).length,
        Disjoint (nbpTraceSegVars P w sts)[j] Part.A ∨
          Disjoint (nbpTraceSegVars P w sts)[j] Part.B) →
      Part.combine xA₁ xB₁ xW ∈ nbpTraceFiber P w sts →
      Part.combine xA₂ xB₂ xW ∈ nbpTraceFiber P w sts →
      Part.combine xA₁ xB₂ xW ∈ nbpTraceFiber P w sts := by
    intro w sts hsts hWsub hZdisj hx0 hy0; induction sts generalizing w with
    | nil =>
      rcases combine_agree_disjoint Part xA₁ xA₂ xB₁ xB₂ xW _ (hZdisj ⟨0, Nat.zero_lt_one⟩) with
        h1 | h2
      · exact (nbpHasOnPath_congr P w (nbpTarget P) h1).mp hy0
      · exact (nbpHasOnPath_congr P w (nbpTarget P) h2).mp hx0
    | cons step rest ih =>
      simp only [nbpTraceFiber, Set.mem_ofPred_eq] at hx0 hy0 ⊢; refine ⟨?_, ?_, ?_⟩
      · rcases combine_agree_disjoint Part xA₁ xA₂ xB₁ xB₂ xW _
            (hZdisj ⟨0, Nat.zero_lt_succ _⟩) with h1 | h2
        · exact (nbpHasOnPath_congr P w (traceStepStart step) h1).mp hy0.left
        · exact (nbpHasOnPath_congr P w (traceStepStart step) h2).mp hx0.left
      · refine (traceStepIsOn_congr step fun i hi ↦ ?_).mp hx0.right.left
        simp only [Part.combine_apply_mem_W _ _ _
          (hWsub (mem_nbpTraceCutVars_of_mem P List.mem_cons_self hi))]
      · have hWrest : nbpTraceCutVars P rest ⊆ Part.W := fun i hi ↦ by
          apply hWsub; simp only [nbpTraceCutVars]
          cases traceStepVar step with
          | none => exact hi | some _ => exact Finset.mem_insert_of_mem hi
        exact ih (traceStepEnd step) hsts.right.right.right hWrest
          (fun j ↦ hZdisj ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) hx0.right.right hy0.right.right
  exact hfiber (nbpSource P) steps hv hPW₀ hPZ hx hy

private noncomputable def nbpTraceFiberOfKey [Fintype ι] [DecidableEq ι] {V : ℕ}
    (P : NBP ι Bool V) (L bound : ℕ) (τ : Fin bound → Option (NBPTraceStep P)) :
    Set (ι → Bool) := by
  classical
  exact if h : ∃ steps : List (NBPTraceStep P),
      steps.length ≤ bound ∧ padTraceSteps bound steps = τ ∧ IsValidNBPTrace P L (nbpSource P) steps
    then nbpTraceFiber P (nbpSource P) h.choose else ∅

end NBPDecomposition

/-- **Borodin–Razborov–Smolensky Trail-Partition Theorem (Nondeterministic)**:
the accepting set of a syntactic read-`k` nondeterministic branching program `P` on `V` vertices
is covered by at most `(P.size + V ^ 2 + 1) ^ (k * a)` `m`-embedded combinatorial rectangles. -/
theorem nbp_trailPartition {ι : Type u} [Fintype ι] [DecidableEq ι] {V k a : ℕ}
    (P : NBP ι Bool V) (hP : NBPIsSyntacticReadK P k) (ha : 1 ≤ a) :
    ∃ (N : ℕ) (R : Fin N → Set (ι → Bool)),
      N ≤ (P.size + V ^ 2 + 1) ^ (k * a) ∧
        (∀ j : Fin N, IsEmbeddedRectangle (if 8 * k * 2 ^ k * (Fintype.card ι / a) <
            Fintype.card ι - k * a then (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0) (R j)) ∧
        {x : ι → Bool | P.Accepts x} = ⋃ j : Fin N, R j := by
  let Key := Fin (k * a) → Option (NBPTraceStep P)
  let N := Fintype.card Key; let e := Fintype.equivFin Key; let L := Fintype.card ι / a
  let R : Fin N → Set (ι → Bool) := fun j ↦ nbpTraceFiberOfKey P L (k * a) (e.symm j)
  refine ⟨N, R, ?_, ?_, ?_⟩
  · dsimp only [N, Key]
    rw [Fintype.card_fun, Fintype.card_option, card_nbpTraceStep, Fintype.card_fin]
  · intro j; dsimp only [R, nbpTraceFiberOfKey]
    by_cases h : ∃ steps : List (NBPTraceStep P),
        steps.length ≤ k * a ∧ padTraceSteps (k * a) steps = e.symm j ∧
          IsValidNBPTrace P L (nbpSource P) steps
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      exact isEmbeddedRectangle_nbpTraceFiber P hP h.choose h.choose_spec.1 h.choose_spec.2.2
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      exact isEmbeddedRectangle_empty (two_mul_trailPartition_m_le_card (Fintype.card ι) k a)
  · ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; constructor
    · intro hx; obtain ⟨steps, hlen, hvalid, hmem⟩ := nbpGreedyTrail_toSteps_spec P hP ha hx
      let τ := padTraceSteps (k * a) steps; refine ⟨e τ, ?_⟩
      dsimp only [R, nbpTraceFiberOfKey]
      have hex : ∃ s : List (NBPTraceStep P), s.length ≤ k * a ∧
          padTraceSteps (k * a) s = e.symm (e τ) ∧ IsValidNBPTrace P L (nbpSource P) s :=
        ⟨steps, hlen, by rw [e.symm_apply_apply], hvalid⟩
      rw [dite_eq_left_of_eq_true (eq_true hex), padTraceSteps_injective hex.choose_spec.1 hlen
        (hex.choose_spec.2.1.trans (e.symm_apply_apply _))]
      exact hmem
    · rintro ⟨j, hj⟩; dsimp only [R, nbpTraceFiberOfKey] at hj; split_ifs at hj with h
      · obtain ⟨p, hp⟩ :=
          nbpTraceFiber_subset_accepts P (nbpSource P) h.choose h.choose_spec.2.2 x hj
        exact (nbpAccepts_iff_exists_isOn P x).mpr ⟨p, hp⟩
      · exact False.elim hj

/-- **Division specialization of the nondeterministic trail-partition theorem**. -/
theorem nbp_trailPartition_div {ι : Type u} [Fintype ι] [DecidableEq ι] {V k a : ℕ}
    (P : NBP ι Bool V) (hP : NBPIsSyntacticReadK P k)
    (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι) :
    ∃ (N : ℕ) (R : Fin N → Set (ι → Bool)),
      N ≤ (P.size + V ^ 2 + 1) ^ (k * a) ∧
        (∀ j : Fin N, IsEmbeddedRectangle (Fintype.card ι / 2 ^ (k + 3)) (R j)) ∧
        {x : ι → Bool | P.Accepts x} = ⋃ j : Fin N, R j := by
  by_cases hk0 : k = 0
  · subst hk0; have hm_le := two_mul_div_pow_add_three_le (Fintype.card ι) 0
    refine ⟨1, fun _ ↦ {x | P.Accepts x}, by simp, ?_, by ext x; simp⟩
    intro _; by_cases hacc : ∃ x : ι → Bool, P.Accepts x
    · obtain ⟨x₀, hx₀⟩ := hacc; obtain ⟨p, hp⟩ := (nbpAccepts_iff_exists_isOn P x₀).mp hx₀
      have huniv : {x : ι → Bool | P.Accepts x} = Set.univ := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        refine (nbpAccepts_iff_exists_isOn P y).mpr ⟨p, (nbpPath_isOn_congr fun i hi ↦ ?_).mp hp⟩
        have hq := (nbpIsSyntacticReadK_iff P 0).mp hP p i; omega
      rw [huniv]; exact isEmbeddedRectangle_univ hm_le
    · have hempty : {x : ι → Bool | P.Accepts x} = ∅ := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hy ↦ hacc ⟨y, hy⟩
      rw [hempty]; exact isEmbeddedRectangle_empty hm_le
  · obtain ⟨ha1, hm_le⟩ := trailPartition_div_cond_and_le hk0 ha hn
    obtain ⟨N, R, hN, hR, hcov⟩ := nbp_trailPartition P hP ha1
    exact ⟨N, R, hN, fun j ↦ isEmbeddedRectangle_shrink_set hm_le (hR j), hcov⟩

end NBPTrailPartition

/-! ### Section 4: Deterministic Trail-Partition Theorem -/

section BPTrailPartition

section BPDecomposition

variable {ι : Type u} {α : Type v}

private structure BPSegment (P : BranchingProgram ι α) where
  startV : Fin P.size
  endV : Fin P.size
  segPath : BPPath P startV endV
  stepI : ι
  stepNext : α → Fin endV.val
  stepEq : bpStepAt P endV = .branch stepI stepNext
  branchVal : α

private def BPSegment.nextV {P : BranchingProgram ι α} (s : BPSegment P) : Fin P.size :=
  ⟨(s.stepNext s.branchVal).val, Nat.lt_trans (s.stepNext s.branchVal).isLt s.endV.isLt⟩

private structure BPTrail (P : BranchingProgram ι α) (v : Fin P.size) where
  segs : List (BPSegment P)
  lastV : Fin P.size
  lastPath : BPPath P lastV v

private def bpSegsChained {P : BranchingProgram ι α} :
    Fin P.size → List (BPSegment P) → Fin P.size → Prop
  | w, [], lastV => w = lastV
  | w, s :: rest, lastV => s.startV = w ∧ bpSegsChained s.nextV rest lastV

private def bpTrailReconstruct {P : BranchingProgram ι α} :
    (w : Fin P.size) → (segs : List (BPSegment P)) → (lastV sinkV : Fin P.size) →
    bpSegsChained w segs lastV → BPPath P lastV sinkV → BPPath P w sinkV
  | _, [], _, _, h, lp => h ▸ lp
  | _, s :: rest, lastV, sinkV, ⟨hsw, hrest⟩, lp =>
    (hsw ▸ s.segPath).append
      (.step s.stepEq s.branchVal (bpTrailReconstruct s.nextV rest lastV sinkV hrest lp))

private def IsUncutBPPath [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α) (L : ℕ)
    (w : Fin P.size) : {u v : Fin P.size} → BPPath P u v → Prop
  | _, _, .nil _ => True
  | u, _, .step (next := next) _ a rest =>
    (bpSegVars P w ⟨(next a).val, Nat.lt_trans (next a).isLt u.isLt⟩).card ≤ L ∧
      IsUncutBPPath P L w rest

private theorem isUncutBPPath_append [Fintype ι] [DecidableEq ι] {P : BranchingProgram ι α}
    {L : ℕ} {w u v z : Fin P.size} (p : BPPath P u v) (q : BPPath P v z) :
    IsUncutBPPath P L w (p.append q) ↔ IsUncutBPPath P L w p ∧ IsUncutBPPath P L w q := by
  induction p with
  | nil _ => simp only [BPPath.nil_append, IsUncutBPPath, true_and]
  | step hstep a rest ih => simp only [BPPath.step_append, IsUncutBPPath, ih, and_assoc]

private noncomputable def bpGreedyTrailAux [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α)
    (L : ℕ) {v : Fin P.size} (w u : Fin P.size) (pre : BPPath P w u) :
    BPPath P u v → BPTrail P v
  | .nil _ => ⟨[], w, pre⟩
  | .step (next := next) hstep a rest =>
    let u' : Fin P.size := ⟨(next a).val, Nat.lt_trans (next a).isLt u.isLt⟩
    if (bpSegVars P w u').card ≤ L then
      bpGreedyTrailAux P L w u' (pre.append (.step hstep a (.nil u'))) rest
    else
      let tr := bpGreedyTrailAux P L u' u' (.nil u') rest
      ⟨⟨w, u, pre, _, _, hstep, a⟩ :: tr.segs, tr.lastV, tr.lastPath⟩

private theorem bpGreedyTrailAux_step_le [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α)
    (L : ℕ) {v w u : Fin P.size} (pre : BPPath P w u) {i : ι} {next : α → Fin u.val}
    (hstep : bpStepAt P u = .branch i next) (a : α)
    (rest : BPPath P ⟨(next a).val, Nat.lt_trans (next a).isLt u.isLt⟩ v)
    (hle : (bpSegVars P w ⟨(next a).val, Nat.lt_trans (next a).isLt u.isLt⟩).card ≤ L) :
    bpGreedyTrailAux P L w u pre (.step hstep a rest) =
      bpGreedyTrailAux P L w _ (pre.append (.step hstep a (.nil _))) rest := by
  dsimp only [bpGreedyTrailAux]; split_ifs with h <;> [rfl; exact absurd hle h]

private theorem bpGreedyTrailAux_step_gt [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α)
    (L : ℕ) {v w u : Fin P.size} (pre : BPPath P w u) {i : ι} {next : α → Fin u.val}
    (hstep : bpStepAt P u = .branch i next) (a : α)
    (rest : BPPath P ⟨(next a).val, Nat.lt_trans (next a).isLt u.isLt⟩ v)
    (hgt : ¬ (bpSegVars P w ⟨(next a).val, Nat.lt_trans (next a).isLt u.isLt⟩).card ≤ L) :
    bpGreedyTrailAux P L w u pre (.step hstep a rest) =
      let tr := bpGreedyTrailAux P L ⟨(next a).val, Nat.lt_trans (next a).isLt u.isLt⟩
        ⟨(next a).val, Nat.lt_trans (next a).isLt u.isLt⟩ (.nil _) rest
      ⟨⟨w, u, pre, i, next, hstep, a⟩ :: tr.segs, tr.lastV, tr.lastPath⟩ := by
  dsimp only [bpGreedyTrailAux]; split_ifs with h <;> [exact absurd h hgt; rfl]

private theorem bpGreedyTrailAux_spec [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α)
    (L : ℕ) {v : Fin P.size} (w u : Fin P.size) (pre : BPPath P w u) (suf : BPPath P u v)
    (x : ι → α) (hwu : (bpSegVars P w u).card ≤ L) (hpre_u : IsUncutBPPath P L w pre)
    (hpre_on : pre.IsOn x) (hsuf_on : suf.IsOn x) :
    let tr := bpGreedyTrailAux P L w u pre suf
    bpSegsChained w tr.segs tr.lastV ∧
      (∀ s ∈ tr.segs, IsUncutBPPath P L s.startV s.segPath ∧
        (bpSegVars P s.startV s.endV).card ≤ L ∧ L < (bpSegVars P s.startV s.nextV).card ∧
        s.segPath.IsOn x ∧ x s.stepI = s.branchVal) ∧
      IsUncutBPPath P L tr.lastV tr.lastPath ∧ (bpSegVars P tr.lastV v).card ≤ L ∧
      tr.lastPath.IsOn x := by
  induction suf generalizing w with
  | nil _ =>
    simp only [bpGreedyTrailAux, bpSegsChained, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, true_and]; exact ⟨hpre_u, hwu, hpre_on⟩
  | @step u _ i next hstep a rest ih =>
    simp only [BPPath.isOn_step] at hsuf_on
    by_cases hle : (bpSegVars P w ⟨(next a).val, Nat.lt_trans (next a).isLt u.isLt⟩).card ≤ L
    · rw [bpGreedyTrailAux_step_le P L pre hstep a rest hle]
      have hpre' : (pre.append (.step hstep a (.nil _))).IsOn x := by
        simp only [BPPath.isOn_append, BPPath.isOn_step, BPPath.isOn_nil, and_true]
        exact ⟨hpre_on, hsuf_on.left⟩
      exact ih w _ hle (by rw [isUncutBPPath_append]; exact ⟨hpre_u, ⟨hle, trivial⟩⟩)
        hpre' hsuf_on.right
    · have ih' := ih _ (.nil _)
        (by rw [bpSegVars_self, Finset.card_empty]; exact Nat.zero_le _)
        trivial trivial hsuf_on.right
      rw [bpGreedyTrailAux_step_gt P L pre hstep a rest hle]
      exact ⟨⟨rfl, ih'.1⟩, fun s hs ↦ (List.mem_cons.mp hs).elim
        (fun h ↦ h ▸ ⟨hpre_u, hwu, Nat.lt_of_not_ge hle, hpre_on, hsuf_on.left⟩) (ih'.2.1 s),
        ih'.2.2⟩

private theorem bpGreedyTrailAux_append_uncut [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι α) (L : ℕ) (w : Fin P.size) {u₁ u₂ : Fin P.size}
    (pre : BPPath P w u₁) (p : BPPath P u₁ u₂) :
    ∀ {v : Fin P.size} (suf : BPPath P u₂ v), IsUncutBPPath P L w p →
      bpGreedyTrailAux P L w u₁ pre (p.append suf) =
        bpGreedyTrailAux P L w u₂ (pre.append p) suf := by
  induction p with
  | nil _ => intro _ _ _; simp only [BPPath.nil_append, BPPath.append_nil]
  | @step u₁ u₂ i next hstep a rest ih =>
    intro _ suf hp; simp only [IsUncutBPPath] at hp
    rw [BPPath.step_append, bpGreedyTrailAux_step_le P L pre hstep a (rest.append suf) hp.left,
      ih (pre.append (.step hstep a (.nil _))) suf hp.right, BPPath.append_assoc,
      BPPath.step_append, BPPath.nil_append]

private theorem bpGreedyTrailAux_of_segments [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι α) (L : ℕ) (w lastV sinkV : Fin P.size)
    (segs : List (BPSegment P)) (hch : bpSegsChained w segs lastV)
    (lastPath : BPPath P lastV sinkV) (hsegs : ∀ s ∈ segs, IsUncutBPPath P L s.startV s.segPath ∧
      L < (bpSegVars P s.startV s.nextV).card) (hlast : IsUncutBPPath P L lastV lastPath) :
    (bpGreedyTrailAux P L w w (.nil w)
      (bpTrailReconstruct w segs lastV sinkV hch lastPath)).segs.map
      (fun s ↦ (s.endV, s.branchVal)) = segs.map (fun s ↦ (s.endV, s.branchVal)) := by
  induction segs generalizing w with
  | nil =>
    cases hch; simp only [bpTrailReconstruct]
    have h0 := bpGreedyTrailAux_append_uncut P L lastV (.nil lastV) lastPath (.nil sinkV) hlast
    rw [BPPath.append_nil] at h0; rw [h0]; simp only [bpGreedyTrailAux, List.map_nil]
  | cons s rest ih =>
    obtain ⟨hsw, hrest⟩ := hch; have hs := hsegs s List.mem_cons_self; subst hsw
    simp only [bpTrailReconstruct]
    rw [bpGreedyTrailAux_append_uncut P L s.startV (.nil s.startV) s.segPath
      (.step s.stepEq s.branchVal (bpTrailReconstruct s.nextV rest lastV sinkV hrest lastPath))
      hs.left, BPPath.nil_append]
    have hgt : ¬ (bpSegVars P s.startV ⟨(s.stepNext s.branchVal).val,
        Nat.lt_trans (s.stepNext s.branchVal).isLt s.endV.isLt⟩).card ≤ L :=
      Nat.not_le_of_lt hs.right
    dsimp only [BPSegment.nextV] at hgt ⊢
    rw [bpGreedyTrailAux_step_gt P L s.segPath s.stepEq s.branchVal _ hgt]
    simp only [List.map_cons, List.cons.injEq, true_and]
    exact ih s.nextV hrest (fun t ht ↦ hsegs t (List.mem_cons_of_mem s ht))

private theorem bpGreedyTrailAux_congr_of_isOn [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι α) (L : ℕ) {w u v₁ : Fin P.size} (pre : BPPath P w u)
    (p₁ : BPPath P u v₁) (x : ι → α) (hp₁ : p₁.IsOn x) (hv₁ : bpIsSink P v₁) :
    ∀ {v₂ : Fin P.size} (p₂ : BPPath P u v₂), p₂.IsOn x → bpIsSink P v₂ →
      v₁ = v₂ ∧
        (bpGreedyTrailAux P L w u pre p₁).segs.map (fun s ↦ (s.endV, s.branchVal)) =
          (bpGreedyTrailAux P L w u pre p₂).segs.map (fun s ↦ (s.endV, s.branchVal)) := by
  induction p₁ generalizing w with
  | nil u =>
    intro _ p₂ _ _; obtain ⟨_, hb₁⟩ := (bpIsSink_iff P u).mp hv₁
    cases p₂ with | nil _ => exact ⟨rfl, rfl⟩ | step hstep _ _ => rw [hb₁] at hstep; cases hstep
  | @step u v₁ i₁ next₁ hstep₁ a₁ rest₁ ih =>
    intro _ p₂ hp₂ hv₂; cases p₂ with
    | nil _ => obtain ⟨_, hb₂⟩ := (bpIsSink_iff P u).mp hv₂; rw [hb₂] at hstep₁; cases hstep₁
    | @step _ _ i₂ next₂ hstep₂ a₂ rest₂ =>
      simp only [BPPath.isOn_step] at hp₁ hp₂
      have hbr : BranchingProgram.Step.branch i₁ next₁ =
          BranchingProgram.Step.branch i₂ next₂ := by rw [← hstep₁, hstep₂]
      injection hbr with hi hnext; subst hi; subst hnext
      have ha : a₁ = a₂ := by rw [← hp₁.left, hp₂.left]
      subst ha
      by_cases hle : (bpSegVars P w ⟨(next₁ a₁).val, Nat.lt_trans (next₁ a₁).isLt u.isLt⟩).card ≤ L
      · rw [bpGreedyTrailAux_step_le P L pre hstep₁ a₁ rest₁ hle,
          bpGreedyTrailAux_step_le P L pre hstep₂ a₁ rest₂ hle]
        exact ih (pre.append (.step hstep₁ a₁ (.nil _))) hp₁.right hv₁ rest₂ hp₂.right hv₂
      · have ih' := ih (.nil _) hp₁.right hv₁ rest₂ hp₂.right hv₂
        rw [bpGreedyTrailAux_step_gt P L pre hstep₁ a₁ rest₁ hle,
          bpGreedyTrailAux_step_gt P L pre hstep₂ a₁ rest₂ hle]
        simp only [List.map_cons, List.cons.injEq, true_and]; exact ih'

private theorem bpTrailReconstruct_isOn {P : BranchingProgram ι α} (x : ι → α) :
    ∀ (w : Fin P.size) (segs : List (BPSegment P)) (lastV sinkV : Fin P.size)
      (hch : bpSegsChained w segs lastV) (lp : BPPath P lastV sinkV),
      (∀ s ∈ segs, s.segPath.IsOn x ∧ x s.stepI = s.branchVal) → lp.IsOn x →
      (bpTrailReconstruct w segs lastV sinkV hch lp).IsOn x
  | _, [], _, _, h, lp, _, hlp => by cases h; exact hlp
  | _, s :: rest, lastV, sinkV, ⟨hsw, hrest⟩, lp, hsegs, hlp => by
    simp only [bpTrailReconstruct, BPPath.isOn_append]
    have hs := hsegs s List.mem_cons_self
    refine ⟨by cases hsw; exact hs.left, ?_⟩
    change x s.stepI = s.branchVal ∧ _
    exact ⟨hs.right, bpTrailReconstruct_isOn x s.nextV rest lastV sinkV hrest lp
      (fun t ht ↦ hsegs t (List.mem_cons_of_mem s ht)) hlp⟩

private theorem bpSegment_step_congr {P : BranchingProgram ι α} {s₁ s₂ : BPSegment P}
    (hend : s₁.endV = s₂.endV) (hval : s₁.branchVal = s₂.branchVal) :
    s₁.stepI = s₂.stepI ∧ s₁.nextV = s₂.nextV := by
  cases s₁ with | mk _ ev₁ _ i₁ n₁ eq₁ bv₁ =>
  cases s₂ with | mk _ ev₂ _ i₂ n₂ eq₂ bv₂ =>
  dsimp only at hend hval; subst hend; subst hval
  rw [eq₁] at eq₂; injection eq₂ with hi hn; subst hi; subst hn; exact ⟨rfl, rfl⟩

private theorem bpSegs_splice_count [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι α) (sinkV : Fin P.size) (segEnd : BPSegment P → Fin P.size)
    (segPathOf : ∀ s : BPSegment P, BPPath P s.startV (segEnd s))
    (addStep : ∀ s : BPSegment P, BPPath P (segEnd s) s.nextV) (i : ι) :
    ∀ (w : Fin P.size) (ss : List (BPSegment P)) (lastV : Fin P.size)
      (lp : BPPath P lastV sinkV) (lastCnt : ℕ), lastCnt ≤ lp.queryCount i →
      bpSegsChained w ss lastV → ∃ q : BPPath P w sinkV,
        lastCnt + (ss.countP fun s ↦ decide (i ∈ bpSegVars P s.startV (segEnd s))) ≤ q.queryCount i
  | _, [], _, lp, _, hlast, hc =>
    ⟨hc ▸ lp, by simp only [List.countP_nil, Nat.add_zero]; cases hc; exact hlast⟩
  | _, s :: rest, lastV, lp, lastCnt, hlast, ⟨hsw, hrest⟩ => by
    obtain ⟨q_rest, hq_rest⟩ := bpSegs_splice_count P sinkV segEnd segPathOf addStep i
      s.nextV rest lastV lp lastCnt hlast hrest
    by_cases hi : i ∈ bpSegVars P s.startV (segEnd s)
    · obtain ⟨q_seg, hq_seg⟩ := (mem_bpSegVars_iff P s.startV (segEnd s) i).mp hi
      refine ⟨(hsw ▸ q_seg).append ((addStep s).append q_rest), ?_⟩
      simp only [List.countP_cons, decide_eq_true_eq, hi, ↓reduceIte, BPPath.queryCount_append]
      have : (hsw ▸ q_seg).queryCount i = q_seg.queryCount i := by cases hsw; rfl
      omega
    · refine ⟨(hsw ▸ segPathOf s).append ((addStep s).append q_rest), ?_⟩
      simp only [List.countP_cons, decide_eq_true_eq, hi, ↓reduceIte, Nat.add_zero,
        BPPath.queryCount_append]; omega

private theorem bpGreedyTrail_card_le [Fintype ι] [DecidableEq ι] {k a : ℕ}
    (P : BranchingProgram ι α) (hP : BPIsSyntacticReadK P k) (ha : 1 ≤ a) (x : ι → α) :
    (bpGreedyTrailAux P (Fintype.card ι / a) P.start P.start (.nil P.start)
      (bpExecPath P P.start x)).segs.length ≤ k * a := by
  let L := Fintype.card ι / a
  let tr := bpGreedyTrailAux P L P.start P.start (.nil P.start) (bpExecPath P P.start x)
  have hspec := bpGreedyTrailAux_spec P L P.start P.start (.nil P.start)
    (bpExecPath P P.start x) x (by rw [bpSegVars_self, Finset.card_empty]; exact Nat.zero_le _)
    trivial trivial (bpExecPath_isOn P P.start x)
  let Z : Fin tr.segs.length → Finset ι := fun j ↦ bpSegVars P tr.segs[j].startV tr.segs[j].nextV
  have hlow : tr.segs.length * (L + 1) ≤ ∑ j : Fin tr.segs.length, (Z j).card := by
    calc tr.segs.length * (L + 1) = ∑ _j : Fin tr.segs.length, (L + 1) := by simp
      _ ≤ ∑ j : Fin tr.segs.length, (Z j).card :=
          Finset.sum_le_sum fun j _ ↦ (hspec.2.1 tr.segs[j] (List.getElem_mem _)).2.2.1
  have hup : ∑ j : Fin tr.segs.length, (Z j).card ≤ Fintype.card ι * k := by
    rw [sum_card_eq_sum_filter_card]
    calc ∑ i : ι, (Finset.univ.filter fun j : Fin tr.segs.length ↦ i ∈ Z j).card
        ≤ ∑ _i : ι, k := Finset.sum_le_sum fun i _ ↦ by
          obtain ⟨q, hq⟩ := bpSegs_splice_count P (bpSinkOf P P.start x) (·.nextV)
            (fun s ↦ s.segPath.append (.step s.stepEq s.branchVal (.nil s.nextV)))
            (fun s ↦ .nil s.nextV) i P.start tr.segs tr.lastV tr.lastPath 0 (Nat.zero_le _) hspec.1
          have hcnt := countP_list_eq_filter_card tr.segs
            (fun s ↦ decide (i ∈ bpSegVars P s.startV s.nextV))
          simp only [decide_eq_true_eq, zero_add] at hcnt hq
          exact le_trans (hcnt ▸ hq)
            ((bpIsSyntacticReadK_iff P k).mp hP _ (bpIsSink_bpSinkOf P P.start x) q i)
      _ = Fintype.card ι * k := by simp
  exact nat_le_mul_of_mul_div_succ_le ha (le_trans hlow hup)

private noncomputable def bpTraceKey [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι Bool)
    (k a : ℕ) (x : ι → Bool) :
    (Fin (k * a) → Option (Fin P.size × Bool)) × (Fin P.size × Bool) :=
  let tr := bpGreedyTrailAux P (Fintype.card ι / a) P.start P.start (.nil P.start)
    (bpExecPath P P.start x)
  (padTraceSteps (k * a) (tr.segs.map fun s ↦ (s.endV, s.branchVal)),
    (bpSinkOf P P.start x, P.eval x))

private noncomputable def bpTrailSegVars [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι α) (segs : List (BPSegment P))
    (lastV sinkV : Fin P.size) : Fin (segs.length + 1) → Finset ι :=
  fun j ↦ if _ : j.val < segs.length then bpSegVars P segs[j.val].startV segs[j.val].endV
    else bpSegVars P lastV sinkV

private theorem bpTrail_splice_count_le [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι α) {k : ℕ} (hP : BPIsSyntacticReadK P k)
    (sinkV : Fin P.size) (hsink : bpIsSink P sinkV) (segs : List (BPSegment P))
    (lastV : Fin P.size) (lp : BPPath P lastV sinkV) (hch : bpSegsChained P.start segs lastV)
    (i : ι) :
    (Finset.univ.filter fun j : Fin (segs.length + 1) ↦
      i ∈ bpTrailSegVars P segs lastV sinkV j).card ≤ k := by
  have hfilter : (Finset.univ.filter fun j : Fin (segs.length + 1) ↦
        i ∈ bpTrailSegVars P segs lastV sinkV j).card =
      (if i ∈ bpSegVars P lastV sinkV then 1 else 0) +
        (segs.countP fun s ↦ decide (i ∈ bpSegVars P s.startV s.endV)) := by
    rw [Finset.card_filter, Fin.sum_univ_castSucc, countP_list_eq_filter_card, Finset.card_filter,
      add_comm]
    congr 1
    · simp only [bpTrailSegVars, Fin.val_last, lt_irrefl, ↓reduceDIte]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [bpTrailSegVars, Fin.val_castSucc, j.isLt, ↓reduceDIte, decide_eq_true_eq,
        Fin.getElem_fin]
  rw [hfilter]; by_cases hi : i ∈ bpSegVars P lastV sinkV
  · obtain ⟨lp', hlp'⟩ := (mem_bpSegVars_iff P lastV sinkV i).mp hi
    obtain ⟨q, hq⟩ := bpSegs_splice_count P sinkV (·.endV) (·.segPath)
      (fun s ↦ .step s.stepEq s.branchVal (.nil s.nextV)) i P.start segs lastV lp' 1 hlp' hch
    simp only [hi, ↓reduceIte]
    exact le_trans hq ((bpIsSyntacticReadK_iff P k).mp hP sinkV hsink q i)
  · obtain ⟨q, hq⟩ := bpSegs_splice_count P sinkV (·.endV) (·.segPath)
      (fun s ↦ .step s.stepEq s.branchVal (.nil s.nextV)) i P.start segs lastV lp 0
      (Nat.zero_le _) hch
    simp only [hi, ↓reduceIte]
    exact le_trans hq ((bpIsSyntacticReadK_iff P k).mp hP sinkV hsink q i)

private theorem bpTrail_build_z [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι Bool) (L : ℕ) {m : ℕ} (Part : VariablePartition ι m)
    (v₀ vx vy : Fin P.size) (x y z : ι → Bool) (last₀ lastx lasty : Fin P.size)
    (lpx : BPPath P lastx vx) (lpy : BPPath P lasty vy)
    (hlpx_u : IsUncutBPPath P L lastx lpx) (hlpy_u : IsUncutBPPath P L lasty lpy)
    (hlpx_on : lpx.IsOn x) (hlpy_on : lpy.IsOn y) (hx_sink : vx = v₀) (hy_sink : vy = v₀)
    (hcomb_x : ∀ i ∉ Part.B, z i = x i) (hcomb_y : ∀ i ∉ Part.A, z i = y i)
    (hcomb_W : ∀ i ∈ Part.W, z i = x i ∧ z i = y i) :
    ∀ (w : Fin P.size) (s₀ sx sy : List (BPSegment P)),
      bpSegsChained w s₀ last₀ → bpSegsChained w sx lastx → bpSegsChained w sy lasty →
      sx.map (fun s ↦ (s.endV, s.branchVal)) = s₀.map (fun s ↦ (s.endV, s.branchVal)) →
      sy.map (fun s ↦ (s.endV, s.branchVal)) = s₀.map (fun s ↦ (s.endV, s.branchVal)) →
      (∀ s ∈ sx, IsUncutBPPath P L s.startV s.segPath ∧ L < (bpSegVars P s.startV s.nextV).card) →
      (∀ s ∈ sy, IsUncutBPPath P L s.startV s.segPath ∧ L < (bpSegVars P s.startV s.nextV).card) →
      (∀ s ∈ sx, s.segPath.IsOn x ∧ x s.stepI = s.branchVal) →
      (∀ s ∈ sy, s.segPath.IsOn y ∧ y s.stepI = s.branchVal) →
      (∀ s ∈ s₀, s.stepI ∈ Part.W) →
      (∀ (j : ℕ) (_ : j < s₀.length), Disjoint (bpSegVars P s₀[j].startV s₀[j].endV) Part.A ∨
        Disjoint (bpSegVars P s₀[j].startV s₀[j].endV) Part.B) →
      (Disjoint (bpSegVars P last₀ v₀) Part.A ∨ Disjoint (bpSegVars P last₀ v₀) Part.B) →
      ∃ (sz : List (BPSegment P)) (lz : Fin P.size) (_ : bpSegsChained w sz lz)
        (lpz : BPPath P lz v₀),
        sz.map (fun s ↦ (s.endV, s.branchVal)) = s₀.map (fun s ↦ (s.endV, s.branchVal)) ∧
        (∀ s ∈ sz, IsUncutBPPath P L s.startV s.segPath ∧ L < (bpSegVars P s.startV s.nextV).card) ∧
        IsUncutBPPath P L lz lpz ∧ (∀ s ∈ sz, s.segPath.IsOn z ∧ z s.stepI = s.branchVal) ∧
        lpz.IsOn z := by
  intro w s₀; induction s₀ generalizing w with
  | nil =>
    intro sx sy hc₀ hcx hcy hmx hmy _ _ _ _ _ _ hZlast
    cases sx with
    | cons _ _ => simp only [List.map_nil, List.map_cons, List.cons_ne_nil] at hmx
    | nil =>
      cases sy with
      | cons _ _ => simp only [List.map_nil, List.map_cons, List.cons_ne_nil] at hmy
      | nil =>
        have hw₀ : w = last₀ := hc₀; have hwx : w = lastx := hcx; have hwy : w = lasty := hcy
        cases hw₀; rcases hZlast with hA | hB
        · refine ⟨[], last₀, rfl, hwy ▸ hy_sink ▸ lpy, rfl, fun _ h ↦ absurd h List.not_mem_nil,
            by cases hwy; cases hy_sink; exact hlpy_u, fun _ h ↦ absurd h List.not_mem_nil, ?_⟩
          refine (bpPath_isOn_congr fun i hi ↦ (hcomb_y i ?_).symm).mp
            (by cases hwy; cases hy_sink; exact hlpy_on)
          exact Finset.disjoint_left.mp hA ((mem_bpSegVars_iff P last₀ v₀ i).mpr ⟨_, hi⟩)
        · refine ⟨[], last₀, rfl, hwx ▸ hx_sink ▸ lpx, rfl, fun _ h ↦ absurd h List.not_mem_nil,
            by cases hwx; cases hx_sink; exact hlpx_u, fun _ h ↦ absurd h List.not_mem_nil, ?_⟩
          refine (bpPath_isOn_congr fun i hi ↦ (hcomb_x i ?_).symm).mp
            (by cases hwx; cases hx_sink; exact hlpx_on)
          exact Finset.disjoint_left.mp hB ((mem_bpSegVars_iff P last₀ v₀ i).mpr ⟨_, hi⟩)
  | cons s rest ih =>
    intro sx sy hc₀ hcx hcy hmx hmy hbx hby hox hoy hWsub hZseg hZlast
    cases sx with
    | nil => simp only [List.map_nil, List.map_cons] at hmx; cases hmx
    | cons sx₀ rx =>
      cases sy with
      | nil => simp only [List.map_nil, List.map_cons] at hmy; cases hmy
      | cons sy₀ ry =>
        obtain ⟨hs₀w, hrest₀⟩ := hc₀; obtain ⟨hsxw, hresx⟩ := hcx; obtain ⟨hsyw, hresy⟩ := hcy
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hmx hmy
        have hsx_eq := bpSegment_step_congr hmx.left.left hmx.left.right
        have hsy_eq := bpSegment_step_congr hmy.left.left hmy.left.right
        obtain ⟨rz, lz, hcz, lpz, hmz, hbz, hlz, hoz, holz⟩ :=
          ih s.nextV rx ry hrest₀ (hsx_eq.right ▸ hresx) (hsy_eq.right ▸ hresy)
            hmx.right hmy.right (fun t ht ↦ hbx t (List.mem_cons_of_mem sx₀ ht))
            (fun t ht ↦ hby t (List.mem_cons_of_mem sy₀ ht))
            (fun t ht ↦ hox t (List.mem_cons_of_mem sx₀ ht))
            (fun t ht ↦ hoy t (List.mem_cons_of_mem sy₀ ht))
            (fun t ht ↦ hWsub t (List.mem_cons_of_mem s ht))
            (fun j hj ↦ hZseg (j + 1) (Nat.succ_lt_succ hj)) hZlast
        have pick : ∀ {sc : BPSegment P} (_ : sc.startV = w)
            (_ : sc.endV = s.endV ∧ sc.branchVal = s.branchVal)
            (hs_eq : sc.stepI = s.stepI ∧ sc.nextV = s.nextV)
            (_ : IsUncutBPPath P L sc.startV sc.segPath ∧
              L < (bpSegVars P sc.startV sc.nextV).card)
            {x_c : ι → Bool} (ho_c : sc.segPath.IsOn x_c ∧ x_c sc.stepI = sc.branchVal)
            (_ : z s.stepI = x_c s.stepI)
            (hagree : ∀ i, 0 < sc.segPath.queryCount i → x_c i = z i),
            ∃ (sz : List (BPSegment P)) (lz : Fin P.size) (_ : bpSegsChained w sz lz)
              (lpz : BPPath P lz v₀),
              sz.map (fun s ↦ (s.endV, s.branchVal)) =
                (s :: rest).map (fun s ↦ (s.endV, s.branchVal)) ∧
              (∀ s ∈ sz, IsUncutBPPath P L s.startV s.segPath ∧
                L < (bpSegVars P s.startV s.nextV).card) ∧
              IsUncutBPPath P L lz lpz ∧
              (∀ s ∈ sz, s.segPath.IsOn z ∧ z s.stepI = s.branchVal) ∧ lpz.IsOn z :=
          fun {sc} hcw hce hs_eq hb_c {x_c} ho_c hz_c hagree ↦
          ⟨sc :: rz, lz, ⟨hcw, hs_eq.right ▸ hcz⟩, lpz,
            by simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq]; exact ⟨hce, hmz⟩,
            fun t ht ↦ (List.mem_cons.mp ht).elim (fun h ↦ h ▸ hb_c) (hbz t), hlz,
            fun t ht ↦ (List.mem_cons.mp ht).elim (fun h ↦ h ▸
              ⟨(bpPath_isOn_congr hagree).mp ho_c.left,
               by rw [hs_eq.left, hz_c, ← hs_eq.left]; exact ho_c.right⟩) (hoz t), holz⟩
        have hiW := hWsub s List.mem_cons_self
        have hZ0 := hZseg 0 (Nat.zero_lt_succ _); dsimp only [List.getElem_cons_zero] at hZ0
        rcases hZ0 with hA | hB
        · exact pick hsyw hmy.left hsy_eq (hby sy₀ List.mem_cons_self) (hoy sy₀ List.mem_cons_self)
            (hcomb_W s.stepI hiW).right fun i hi ↦ (hcomb_y i (Finset.disjoint_left.mp hA (by
              rw [hs₀w, ← hsyw, ← hmy.left.left]
              exact (mem_bpSegVars_iff P _ _ i).mpr ⟨_, hi⟩))).symm
        · exact pick hsxw hmx.left hsx_eq (hbx sx₀ List.mem_cons_self) (hox sx₀ List.mem_cons_self)
            (hcomb_W s.stepI hiW).left fun i hi ↦ (hcomb_x i (Finset.disjoint_left.mp hB (by
              rw [hs₀w, ← hsxw, ← hmx.left.left]
              exact (mem_bpSegVars_iff P _ _ i).mpr ⟨_, hi⟩))).symm

private theorem isEmbeddedRectangle_bpFiber [Fintype ι] [DecidableEq ι] {k a : ℕ}
    (P : BranchingProgram ι Bool) (hP : BPIsSyntacticReadK P k) (ha : 1 ≤ a)
    (τ : (Fin (k * a) → Option (Fin P.size × Bool)) × (Fin P.size × Bool)) :
    IsEmbeddedRectangle
      (if 8 * k * 2 ^ k * (Fintype.card ι / a) < Fintype.card ι - k * a then
        (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0)
      {x : ι → Bool | bpTraceKey P k a x = τ} := by
  by_cases hne : ({x : ι → Bool | bpTraceKey P k a x = τ} : Set (ι → Bool)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne; let L := Fintype.card ι / a
    let tr₀ := bpGreedyTrailAux P L P.start P.start (.nil P.start) (bpExecPath P P.start x₀)
    have hlen₀ := bpGreedyTrail_card_le P hP ha x₀
    have hself₀ : (bpSegVars P P.start P.start).card ≤ L := by
      rw [bpSegVars_self, Finset.card_empty]; exact Nat.zero_le _
    have hs₀ := bpGreedyTrailAux_spec P L P.start P.start (.nil P.start)
      (bpExecPath P P.start x₀) x₀ hself₀ trivial trivial (bpExecPath_isOn P P.start x₀)
    let Z := bpTrailSegVars P tr₀.segs tr₀.lastV (bpSinkOf P P.start x₀)
    let W₀ : Finset ι := (tr₀.segs.map (·.stepI)).toFinset
    have hZ : ∀ j : Fin (tr₀.segs.length + 1), (Z j).card ≤ L := fun j ↦ by
      dsimp only [Z, bpTrailSegVars]; split_ifs with hlt
      · exact (hs₀.2.1 tr₀.segs[j.val] (List.getElem_mem hlt)).2.1
      · exact hs₀.2.2.2.1
    obtain ⟨Part, hPW₀, hPZ⟩ := exists_variablePartition_avoiding_nat_bound Z W₀
      (le_trans (List.toFinset_card_le _) (by rw [List.length_map]; exact hlen₀)) hZ
      (fun i _ ↦ bpTrail_splice_count_le P hP (bpSinkOf P P.start x₀)
        (bpIsSink_bpSinkOf P P.start x₀) tr₀.segs tr₀.lastV tr₀.lastPath hs₀.1 i)
    rw [isEmbeddedRectangle_iff_cross_closed]; refine ⟨Part, fun xA₁ xA₂ xB₁ xB₂ xW hx hy ↦ ?_⟩
    let x := Part.combine xA₁ xB₁ xW; let y := Part.combine xA₂ xB₂ xW
    let z := Part.combine xA₁ xB₂ xW
    change bpTraceKey P k a x = τ at hx; change bpTraceKey P k a y = τ at hy
    change bpTraceKey P k a z = τ
    have hx_eq := hx.trans hx₀.symm; have hy_eq := hy.trans hx₀.symm
    let trx := bpGreedyTrailAux P L P.start P.start (.nil P.start) (bpExecPath P P.start x)
    let try_ := bpGreedyTrailAux P L P.start P.start (.nil P.start) (bpExecPath P P.start y)
    have hsx := bpGreedyTrailAux_spec P L P.start P.start (.nil P.start)
      (bpExecPath P P.start x) x hself₀ trivial trivial (bpExecPath_isOn P P.start x)
    have hsy := bpGreedyTrailAux_spec P L P.start P.start (.nil P.start)
      (bpExecPath P P.start y) y hself₀ trivial trivial (bpExecPath_isOn P P.start y)
    have hZlast : Disjoint (bpSegVars P tr₀.lastV (bpSinkOf P P.start x₀)) Part.A ∨
        Disjoint (bpSegVars P tr₀.lastV (bpSinkOf P P.start x₀)) Part.B := by
      have h := hPZ ⟨tr₀.segs.length, Nat.lt_succ_self _⟩; dsimp only [Z, bpTrailSegVars] at h
      rwa [dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl _))] at h
    have hZseg : ∀ (j : ℕ) (_ : j < tr₀.segs.length),
        Disjoint (bpSegVars P tr₀.segs[j].startV tr₀.segs[j].endV) Part.A ∨
          Disjoint (bpSegVars P tr₀.segs[j].startV tr₀.segs[j].endV) Part.B := fun j hj ↦ by
      have h := hPZ ⟨j, Nat.lt_succ_of_lt hj⟩; dsimp only [Z, bpTrailSegVars] at h
      rwa [dite_eq_left_of_eq_true (eq_true hj)] at h
    obtain ⟨sz, lz, hcz, lpz, hmz, hbz, hlz, hoz, holz⟩ :=
      bpTrail_build_z P L Part (bpSinkOf P P.start x₀) (bpSinkOf P P.start x)
        (bpSinkOf P P.start y) x y z tr₀.lastV trx.lastV try_.lastV trx.lastPath try_.lastPath
        hsx.2.2.1 hsy.2.2.1 hsx.2.2.2.2 hsy.2.2.2.2
        (congrArg (·.snd.fst) hx_eq) (congrArg (·.snd.fst) hy_eq)
        (fun i hiB ↦ by
          by_cases hiA : i ∈ Part.A
          · simp only [z, x, Part.combine_apply_mem_A _ _ _ hiA]
          · simp only [z, x, Part.combine_apply_mem_W _ _ _ (Part.mem_W_of_notMem hiA hiB)])
        (fun i hiA ↦ by
          by_cases hiB : i ∈ Part.B
          · simp only [z, y, Part.combine_apply_mem_B _ _ _ hiB]
          · simp only [z, y, Part.combine_apply_mem_W _ _ _ (Part.mem_W_of_notMem hiA hiB)])
        (fun i hiW ↦ ⟨by simp only [z, x, Part.combine_apply_mem_W _ _ _ hiW],
          by simp only [z, y, Part.combine_apply_mem_W _ _ _ hiW]⟩)
        P.start tr₀.segs trx.segs try_.segs hs₀.1 hsx.1 hsy.1
        (padTraceSteps_injective (by rw [List.length_map]; exact bpGreedyTrail_card_le P hP ha x)
          (by rw [List.length_map]; exact hlen₀) (congrArg Prod.fst hx_eq))
        (padTraceSteps_injective (by rw [List.length_map]; exact bpGreedyTrail_card_le P hP ha y)
          (by rw [List.length_map]; exact hlen₀) (congrArg Prod.fst hy_eq))
        (fun s hs ↦ ⟨(hsx.2.1 s hs).1, (hsx.2.1 s hs).2.2.1⟩)
        (fun s hs ↦ ⟨(hsy.2.1 s hs).1, (hsy.2.1 s hs).2.2.1⟩)
        (fun s hs ↦ ⟨(hsx.2.1 s hs).2.2.2.1, (hsx.2.1 s hs).2.2.2.2⟩)
        (fun s hs ↦ ⟨(hsy.2.1 s hs).2.2.2.1, (hsy.2.1 s hs).2.2.2.2⟩)
        (fun s hs ↦ hPW₀ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩))) hZseg hZlast
    let Q := bpTrailReconstruct P.start sz lz (bpSinkOf P P.start x₀) hcz lpz
    have hcongr := bpGreedyTrailAux_congr_of_isOn P L (.nil P.start) Q z
      (bpTrailReconstruct_isOn z P.start sz lz (bpSinkOf P P.start x₀) hcz lpz hoz holz)
      (bpIsSink_bpSinkOf P P.start x₀) (bpExecPath P P.start z)
      (bpExecPath_isOn P P.start z) (bpIsSink_bpSinkOf P P.start z)
    have hz_map : (bpGreedyTrailAux P L P.start P.start (.nil P.start)
        (bpExecPath P P.start z)).segs.map (fun s ↦ (s.endV, s.branchVal)) =
        tr₀.segs.map (fun s ↦ (s.endV, s.branchVal)) := by
      rw [← hcongr.right, bpGreedyTrailAux_of_segments P L P.start lz (bpSinkOf P P.start x₀)
        sz hcz lpz hbz hlz, hmz]
    have hz_sink : bpSinkOf P P.start z = bpSinkOf P P.start x₀ := hcongr.left.symm
    have hz_eval : P.eval z = P.eval x₀ := by
      have hz_st := bpStepAt_bpSinkOf_start P z
      rw [hz_sink, bpStepAt_bpSinkOf_start P x₀] at hz_st
      injection hz_st with hval; exact hval.symm
    have hz_eq : bpTraceKey P k a z = bpTraceKey P k a x₀ := by
      dsimp only [bpTraceKey]; rw [hz_map, hz_sink, hz_eval]
    exact hz_eq.trans hx₀
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [show {x : ι → Bool | bpTraceKey P k a x = τ} = ∅ from hne]
    exact isEmbeddedRectangle_empty (two_mul_trailPartition_m_le_card (Fintype.card ι) k a)

end BPDecomposition

/-- **Borodin–Razborov–Smolensky Trail-Partition Theorem (Deterministic)**. -/
theorem bp_trailPartition {ι : Type u} [Fintype ι] [DecidableEq ι] {k a : ℕ}
    (P : BranchingProgram ι Bool) (hP : BPIsSyntacticReadK P k) (ha : 1 ≤ a) :
    ∃ (N : ℕ) (R : Fin N → Set (ι → Bool)) (out : Fin N → Bool),
      N ≤ (2 * P.size + 1) ^ (k * a + 1) ∧
        (∀ j : Fin N, IsEmbeddedRectangle (if 8 * k * 2 ^ k * (Fintype.card ι / a) <
            Fintype.card ι - k * a then (Fintype.card ι - k * a) / 2 ^ (k + 2) else 0) (R j)) ∧
        (∀ j : Fin N, IsConstOn P.eval (R j) (out j)) ∧
        Pairwise (fun i j ↦ Disjoint (R i) (R j)) ∧ (⋃ j : Fin N, R j) = Set.univ := by
  let Key := (Fin (k * a) → Option (Fin P.size × Bool)) × (Fin P.size × Bool)
  let N := Fintype.card Key; let e := Fintype.equivFin Key
  let R : Fin N → Set (ι → Bool) := fun j ↦ {x | bpTraceKey P k a x = e.symm j}
  let out : Fin N → Bool := fun j ↦ (e.symm j).snd.snd
  refine ⟨N, R, out, ?_, fun j ↦ isEmbeddedRectangle_bpFiber P hP ha (e.symm j), ?_, ?_, ?_⟩
  · dsimp only [N, Key]
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, pow_succ, Nat.mul_comm P.size 2]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  · intro j x hx
    change bpTraceKey P k a x = e.symm j at hx; exact congrArg (·.snd.snd) hx
  · intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
    change bpTraceKey P k a x = e.symm i at hxi; change bpTraceKey P k a x = e.symm j at hxj
    exact hij (e.symm.injective (hxi.symm.trans hxj))
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨e (bpTraceKey P k a x), ?_⟩
    change bpTraceKey P k a x = e.symm (e (bpTraceKey P k a x)); rw [e.symm_apply_apply]

/-- **Division specialization of the deterministic trail-partition theorem**. -/
theorem bp_trailPartition_div {ι : Type u} [Fintype ι] [DecidableEq ι] {k a : ℕ}
    (P : BranchingProgram ι Bool) (hP : BPIsSyntacticReadK P k)
    (ha : 10 * k * 2 ^ k ≤ a) (hn : 10 * k * a ≤ Fintype.card ι) :
    ∃ (N : ℕ) (R : Fin N → Set (ι → Bool)) (out : Fin N → Bool),
      N ≤ (2 * P.size + 1) ^ (k * a + 1) ∧
        (∀ j : Fin N, IsEmbeddedRectangle (Fintype.card ι / 2 ^ (k + 3)) (R j)) ∧
        (∀ j : Fin N, IsConstOn P.eval (R j) (out j)) ∧
        Pairwise (fun i j ↦ Disjoint (R i) (R j)) ∧ (⋃ j : Fin N, R j) = Set.univ := by
  by_cases hk0 : k = 0
  · subst hk0; have hm_le := two_mul_div_pow_add_three_le (Fintype.card ι) 0
    refine ⟨1, fun _ ↦ Set.univ, fun _ ↦ P.eval (fun _ ↦ false),
      by simp only [zero_mul, zero_add, pow_one]; omega, fun _ ↦ isEmbeddedRectangle_univ hm_le, ?_,
      fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij,
      by ext x; simp only [Set.mem_iUnion, Fin.exists_fin_one, Set.mem_univ]⟩
    intro _ x _
    have hp_on : (bpExecPath P P.start x).IsOn (fun _ ↦ false) := by
      refine (bpPath_isOn_congr fun i hi ↦ ?_).mp (bpExecPath_isOn P P.start x)
      have hq := (bpIsSyntacticReadK_iff P 0).mp hP (bpSinkOf P P.start x)
        (bpIsSink_bpSinkOf P P.start x) (bpExecPath P P.start x) i; omega
    have hsink := bpPath_eq_sinkOf_of_isOn (bpExecPath P P.start x) hp_on
      (bpIsSink_bpSinkOf P P.start x)
    have hx_st := bpStepAt_bpSinkOf_start P x
    rw [hsink, bpStepAt_bpSinkOf_start P (fun _ ↦ false)] at hx_st
    injection hx_st with hval; exact hval.symm
  · obtain ⟨ha1, hm_le⟩ := trailPartition_div_cond_and_le hk0 ha hn
    obtain ⟨N, R, out, hN, hR, hconst, hdisj, hcov⟩ := bp_trailPartition P hP ha1
    exact ⟨N, R, out, hN, fun j ↦ isEmbeddedRectangle_shrink_set hm_le (hR j),
      hconst, hdisj, hcov⟩

end BPTrailPartition

/-! ### Section 5: Non-Vacuity Examples -/

section Examples
private noncomputable def parityBP200 : BranchingProgram (Fin 200) Bool :=
  robpToBranchingProgram (PaperLib.Computability.parityROBP 200) id

example :
    ∃ (N : ℕ) (R : Fin N → Set (Fin 200 → Bool)),
      N ≤ (parityBP200.toNBP.size + (parityBP200.size + 2) ^ 2 + 1) ^ 20 ∧
        (∀ j : Fin N, IsEmbeddedRectangle 12 (R j)) ∧
        {x : Fin 200 → Bool | parityBP200.toNBP.Accepts x} = ⋃ j : Fin N, R j := by
  simpa only [Fintype.card_fin, one_mul, show 200 / 2 ^ (1 + 3) = 12 by decide] using
    nbp_trailPartition_div (a := 20) parityBP200.toNBP
      (isSyntacticReadOne_robp_toNBP (PaperLib.Computability.parityROBP 200) id)
      (by simp only [mul_one, pow_one]; omega) (by rw [Fintype.card_fin])

example :
    ∃ (N : ℕ) (R : Fin N → Set (Fin 200 → Bool)) (out : Fin N → Bool),
      N ≤ (2 * parityBP200.size + 1) ^ 21 ∧ (∀ j : Fin N, IsEmbeddedRectangle 12 (R j)) ∧
        (∀ j : Fin N, IsConstOn parityBP200.eval (R j) (out j)) ∧
        Pairwise (fun i j ↦ Disjoint (R i) (R j)) ∧ (⋃ j : Fin N, R j) = Set.univ := by
  simpa only [Fintype.card_fin, one_mul, show 200 / 2 ^ (1 + 3) = 12 by decide] using
    bp_trailPartition_div (a := 20) parityBP200
      (isSyntacticReadOne_robpToBranchingProgram (PaperLib.Computability.parityROBP 200) id)
      (by simp only [mul_one, pow_one]; omega) (by rw [Fintype.card_fin])
end Examples

end PaperLib.Computability.Circuit.ReadKBranchingProgram
