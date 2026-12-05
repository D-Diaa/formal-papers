/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import PaperLib.Optimization.Combinatorial.UnrelatedMachineRounding.Basic
public import PaperLib.Optimization.Combinatorial.UnrelatedMachineRounding.PhaseOne
public import PaperLib.Optimization.Combinatorial.UnrelatedMachineRounding.PhaseTwo

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PaperLib.Optimization.Combinatorial.UnrelatedMachineRounding.PhaseOneComplexity
import PaperLib.Optimization.Combinatorial.UnrelatedMachineRounding.PhaseTwoComplexity

/-!
# Constructive Polynomial-Time Lenstra–Shmoys–Tardos LP Rounding over `ℚ`

This module combines Phase 1 (`phase1Support`) and Phase 2 (`phase2Assign`) into the end-to-end
deterministic polynomial-time rounding algorithm `lstRound` on finitely encoded rational instances
`RationalRoundingInstance`, proves its polynomial-time certificate and additive load guarantee
`C_j + supportMaxProc p x j`, and gives a non-vacuity witness example and sharpness theorem under
standard Lean axioms.

## Main definitions

- `PaperLib.Optimization.UnrelatedMachineRounding.lstRound`: two-phase Lenstra–Shmoys–Tardos LP
  rounding algorithm over `ℚ`.

## Main results

- `PaperLib.Optimization.UnrelatedMachineRounding.lstRound_computableInPolyTime`: deterministic
  multi-tape polynomial-time certificate for `lstRound`.
- `PaperLib.Optimization.UnrelatedMachineRounding.lstRound_spec`: positive-support validity and
  `C_j + supportMaxProc p x j` machine-load guarantee for every well-formed feasible instance.
- `PaperLib.Optimization.UnrelatedMachineRounding.lstRound_sharpness`: Archimedean sharpness of
  the unit coefficient on `supportMaxProc`.

## References

- J. K. Lenstra, D. B. Shmoys, and É. Tardos, *Approximation algorithms for scheduling unrelated
  parallel machines*, Mathematical Programming **46** (1990), 259–271,
  `doi:10.1007/BF01585745`.
- B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, Springer, 2012,
  `doi:10.1007/3-540-29297-7`.
-/

public section

namespace PaperLib.Optimization.UnrelatedMachineRounding

open Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

section MainAlgorithm

/-- End-to-end deterministic polynomial-time Lenstra–Shmoys–Tardos LP rounding algorithm over `ℚ`:
runs Phase 1 common-denominator support reduction on `(n, m, p, x)` and Phase 2 layered bipartite
matching on `(n, m, G)`. -/
@[expose]
def lstRound (inst : RationalRoundingInstance) : List ℕ :=
  phase2Assign ⟨inst.numJobs, inst.numMachines,
    phase1Support inst.numJobs inst.numMachines inst.procTimes inst.assignment⟩

section PolyTime

open scoped RationalRoundingInstance MatchingInput

attribute [local irreducible] encUnary MatchingInput.enc RationalRoundingInstance.enc

/-- **Deterministic polynomial-time computability of `lstRound`**. -/
@[fun_prop]
theorem lstRound_computableInPolyTime :
    ComputableInPolyTime lstRound RationalRoundingInstance.enc (encList encUnary) := by
  unfold lstRound
  fun_prop

end PolyTime

private theorem lstRound_deg_eq (n m : ℕ) (xStar : Fin n → Fin m → ℚ) (G : List (List Bool))
    (hGiff : ∀ (i : Fin n) (j : Fin m),
      ((G.getD i.val []).getD j.val false = true) ↔ (i, j) ∈ supportEdges xStar)
    (i : Fin n) :
    degG m G i.val = (machineSupport xStar i).card := by
  rw [degG_eq_card_filter]
  have hset : ((Finset.range m).filter fun j ↦ adjAt G i.val j) =
      (machineSupport xStar i).map Fin.valEmbedding := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map,
      Fin.valEmbedding_apply, mem_machineSupport]
    constructor
    · rintro ⟨hj, hadj⟩
      exact ⟨⟨j, hj⟩, mem_supportEdges.mp ((hGiff i ⟨j, hj⟩).mp hadj), rfl⟩
    · rintro ⟨j', hj', rfl⟩
      exact ⟨j'.isLt, (hGiff i j').mpr (mem_supportEdges.mpr hj')⟩
  rw [hset, Finset.card_map]

private theorem lstRound_matching_hyps (inst : RationalRoundingInstance)
    (xStar : Fin inst.numJobs → Fin inst.numMachines → ℚ) (G : List (List Bool))
    (hxStar_feas : IsFeasibleFractional (procFun inst) (capFun inst) xStar)
    (hxStar_ker : (supportConstraintMap (procFun inst) (supportEdges xStar)).ker = ⊥)
    (hGiff : ∀ (i : Fin inst.numJobs) (j : Fin inst.numMachines),
      ((G.getD i.val []).getD j.val false = true) ↔ (i, j) ∈ supportEdges xStar) :
    (∀ i < inst.numJobs, 1 ≤ degG inst.numMachines G i) ∧
    ∀ S : Finset ℕ,
      (∀ i ∈ S, i < inst.numJobs ∧ 2 ≤ degG inst.numMachines G i) →
      S.card ≤ (S.biUnion fun i ↦
        (Finset.range inst.numMachines).filter fun j ↦ adjAt G i j).card := by
  have hdeg_eq := lstRound_deg_eq inst.numJobs inst.numMachines xStar G hGiff
  refine ⟨fun i hi ↦ ?_, fun S hS ↦ ?_⟩
  · change 1 ≤ degG inst.numMachines G (⟨i, hi⟩ : Fin inst.numJobs).val
    rw [hdeg_eq ⟨i, hi⟩]
    exact Finset.card_pos.mpr (machineSupport_nonempty hxStar_feas ⟨i, hi⟩)
  · let S' : Finset (Fin inst.numJobs) := Finset.univ.filter fun i ↦ i.val ∈ S
    have hS'_card : S'.card = S.card := by
      refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ heq ↦ Fin.ext heq) (fun i hi ↦ ?_)
      exact ⟨⟨i, (hS i hi).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
    have hS'_deg : ∀ i ∈ S', 2 ≤ (machineSupport xStar i).card := by
      intro i hi
      rw [← hdeg_eq i]
      exact (hS i.val (Finset.mem_filter.mp hi).2).2
    have hN_card : (S'.biUnion (machineSupport xStar)).card ≤
        (S.biUnion fun i ↦
          (Finset.range inst.numMachines).filter fun j ↦ adjAt G i j).card := by
      rw [← Finset.card_map Fin.valEmbedding]
      refine Finset.card_le_card fun j hj ↦ ?_
      simp only [Finset.mem_map, Finset.mem_biUnion, Finset.mem_filter, S',
        mem_machineSupport, Fin.valEmbedding_apply, Finset.mem_range] at hj ⊢
      obtain ⟨j', ⟨i, hiS, hij⟩, rfl⟩ := hj
      exact ⟨i.val, hiS.2, j'.isLt, (hGiff i j').mpr (mem_supportEdges.mpr hij)⟩
    rw [← hS'_card]
    exact (hall_condition_of_ker_eq_bot hxStar_ker hS'_deg).trans hN_card

private theorem lstRound_spec_core (inst : RationalRoundingInstance)
    (hwf : IsWellFormedFeasible inst)
    (xStar : Fin inst.numJobs → Fin inst.numMachines → ℚ) (G : List (List Bool)) (σ : List ℕ)
    (hxStar_feas : IsFeasibleFractional (procFun inst) (capFun inst) xStar)
    (hxStar_sub : supportEdges xStar ⊆ supportEdges (assignFun inst))
    (hGiff : ∀ (i : Fin inst.numJobs) (j : Fin inst.numMachines),
      ((G.getD i.val []).getD j.val false = true) ↔ (i, j) ∈ supportEdges xStar)
    (hσ_len : σ.length = inst.numJobs)
    (hσ_edge : ∀ i < inst.numJobs, σ.getD i 0 < inst.numMachines ∧ adjAt G i (σ.getD i 0) = true)
    (hσ_inj : ∀ i₁ i₂ : ℕ, i₁ < inst.numJobs → i₂ < inst.numJobs →
      2 ≤ degG inst.numMachines G i₁ → 2 ≤ degG inst.numMachines G i₂ →
      σ.getD i₁ 0 = σ.getD i₂ 0 → i₁ = i₂) :
    σ.length = inst.numJobs ∧
    (∀ i : Fin inst.numJobs, σ.getD i.val 0 < inst.numMachines) ∧
    ∃ σFun : Fin inst.numJobs → Fin inst.numMachines,
      (∀ i : Fin inst.numJobs, (σFun i).val = σ.getD i.val 0) ∧
      (∀ i : Fin inst.numJobs, 0 < assignFun inst i (σFun i)) ∧
      ∀ j : Fin inst.numMachines,
        assignedLoad (procFun inst) σFun j ≤
          capFun inst j + supportMaxProc (procFun inst) (assignFun inst) j := by
  have hdeg_eq := lstRound_deg_eq inst.numJobs inst.numMachines xStar G hGiff
  let σFun : Fin inst.numJobs → Fin inst.numMachines := fun i ↦
    ⟨σ.getD i.val 0, (hσ_edge i.val i.isLt).1⟩
  have hσ_star : ∀ i : Fin inst.numJobs, 0 < xStar i (σFun i) := fun i ↦
    mem_supportEdges.mp ((hGiff i (σFun i)).mp (hσ_edge i.val i.isLt).2)
  have hσ_orig : ∀ i : Fin inst.numJobs, 0 < assignFun inst i (σFun i) := fun i ↦
    (mem_supportEdges (x := assignFun inst) (e := (i, σFun i))).mp
      (hxStar_sub ((mem_supportEdges (x := xStar) (e := (i, σFun i))).mpr (hσ_star i)))
  refine ⟨hσ_len, fun i ↦ (hσ_edge i.val i.isLt).1, σFun, fun _ ↦ rfl, hσ_orig,
    assignedLoad_le_add_supportMaxProc_of_injOn hwf.2.2.2.2.2.1 hxStar_feas hxStar_sub hσ_star
      fun i₁ i₂ hd₁ hd₂ heq ↦ ?_⟩
  exact Fin.ext (hσ_inj i₁.val i₂.val i₁.isLt i₂.isLt
    ((hdeg_eq i₁).symm ▸ hd₁) ((hdeg_eq i₂).symm ▸ hd₂) (congrArg Fin.val heq))

/-- **Correctness of the constructive Lenstra–Shmoys–Tardos rounding algorithm**:
on every well-formed feasible rational instance, `lstRound` outputs a list `σ` of length `n`
defining an integral assignment `σFun : Fin n → Fin m` using only positive-support pairs
(`0 < x_{i, σFun(i)}`) with machine loads at most `C_j + supportMaxProc p x j`. -/
theorem lstRound_spec (inst : RationalRoundingInstance) (hwf : IsWellFormedFeasible inst) :
    let σ := lstRound inst
    σ.length = inst.numJobs ∧
    (∀ i : Fin inst.numJobs, σ.getD i.val 0 < inst.numMachines) ∧
    ∃ σFun : Fin inst.numJobs → Fin inst.numMachines,
      (∀ i : Fin inst.numJobs, (σFun i).val = σ.getD i.val 0) ∧
      (∀ i : Fin inst.numJobs, 0 < assignFun inst i (σFun i)) ∧
      ∀ j : Fin inst.numMachines,
        assignedLoad (procFun inst) σFun j ≤
          capFun inst j + supportMaxProc (procFun inst) (assignFun inst) j := by
  dsimp only [lstRound]
  obtain ⟨_, _, _, _, hxStar_feas, hxStar_sub, _, hxStar_ker, hGiff⟩ :=
    phase1Support_spec inst hwf
  obtain ⟨hdegPos, hhall⟩ := lstRound_matching_hyps inst _ _ hxStar_feas hxStar_ker hGiff
  obtain ⟨_, _, _, _, _, hσ_len, hσ_edge, hσ_inj⟩ := phase2Assign_spec
    ⟨inst.numJobs, inst.numMachines,
      phase1Support inst.numJobs inst.numMachines inst.procTimes inst.assignment⟩
    hdegPos hhall
  exact lstRound_spec_core inst hwf _ _ _ hxStar_feas hxStar_sub hGiff hσ_len hσ_edge hσ_inj

section NonVacuityAndSharpness

/-- **Non-vacuity and strict support reduction witness**:
on a concrete `2 × 3` rational instance with full support (`6 > 2 + 3`), Phase 1 strictly reduces
the support while `lstRound` produces a valid integral assignment within the additive load
bound. -/
example :
    let inst : RationalRoundingInstance :=
      ⟨2, 3, [[1, 2, 3], [3, 2, 1]], [4 / 3, 4 / 3, 4 / 3],
        [[1 / 3, 1 / 3, 1 / 3], [1 / 3, 1 / 3, 1 / 3]]⟩
    let xStar := stateAssignFun inst.numJobs inst.numMachines
      (phase1Run inst.numJobs inst.numMachines inst.procTimes inst.assignment)
    let σ := lstRound inst
    IsWellFormedFeasible inst ∧
    inst.numJobs + inst.numMachines < (supportEdges (assignFun inst)).card ∧
    (supportEdges xStar).card < (supportEdges (assignFun inst)).card ∧
    supportMaxProc (procFun inst) (assignFun inst) ⟨0, by decide⟩ = 3 ∧
    supportMaxProc (procFun inst) (assignFun inst) ⟨1, by decide⟩ = 2 ∧
    supportMaxProc (procFun inst) (assignFun inst) ⟨2, by decide⟩ = 3 ∧
    σ.length = 2 ∧
    ∃ σFun : Fin 2 → Fin 3,
      (∀ i : Fin 2, (σFun i).val = σ.getD i.val 0) ∧
      (∀ i : Fin 2, 0 < assignFun inst i (σFun i)) ∧
      ∀ j : Fin 3,
        assignedLoad (procFun inst) σFun j ≤
          capFun inst j + supportMaxProc (procFun inst) (assignFun inst) j := by
  let inst : RationalRoundingInstance :=
    ⟨2, 3, [[1, 2, 3], [3, 2, 1]], [4 / 3, 4 / 3, 4 / 3],
      [[1 / 3, 1 / 3, 1 / 3], [1 / 3, 1 / 3, 1 / 3]]⟩
  have hpf : ∀ (i : Fin 2) (j : Fin 3),
      procFun inst i j = match i.val, j.val with
        | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
        | _, 0 => 3 | _, 1 => 2 | _, _ => 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> rfl
  have hcf : ∀ j : Fin 3, capFun inst j = 4 / 3 := fun j ↦ by fin_cases j <;> rfl
  have haf : ∀ (i : Fin 2) (j : Fin 3), assignFun inst i j = 1 / 3 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> rfl
  have hwf : IsWellFormedFeasible inst := by
    refine ⟨rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr; simp only [inst, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rfl
    · intro r hr; simp only [inst, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rfl
    · intro i j; change 0 ≤ procFun inst i j; rw [hpf]; fin_cases i <;> fin_cases j <;> norm_num
    · intro j; change 0 ≤ capFun inst j; rw [hcf]; norm_num
    · intro i j; rw [haf]; norm_num
    · intro i; change ∑ j : Fin 3, assignFun inst i j = 1; simp only [Fin.sum_univ_three, haf]
      norm_num
    · intro j; change ∑ i : Fin 2, procFun inst i j * assignFun inst i j ≤ capFun inst j
      simp only [Fin.sum_univ_two, hpf, hcf, haf]; fin_cases j <;> norm_num
  have hfull : supportEdges (assignFun inst) = Finset.univ := by
    ext ⟨i, j⟩
    simp only [mem_supportEdges, Finset.mem_univ, iff_true]
    rw [haf]
    norm_num
  have hcard6 : (supportEdges (assignFun inst)).card = 6 := by
    rw [hfull]; decide
  obtain ⟨_, _, _, _, _, _, _, hxStar_ker, _⟩ := phase1Support_spec inst hwf
  have hred_card : (supportEdges (stateAssignFun inst.numJobs inst.numMachines
      (phase1Run inst.numJobs inst.numMachines inst.procTimes inst.assignment))).card ≤
      inst.numJobs + inst.numMachines := by
    have hle := card_inter_supportEdges_le hxStar_ker (Finset.univ : Finset (Fin 2))
      (Finset.univ : Finset (Fin 3))
    have hfilter : ((supportEdges (stateAssignFun inst.numJobs inst.numMachines
        (phase1Run inst.numJobs inst.numMachines inst.procTimes inst.assignment))).filter
        fun e ↦ e.1 ∈ (Finset.univ : Finset (Fin 2)) ∧ e.2 ∈ (Finset.univ : Finset (Fin 3))) =
        supportEdges (stateAssignFun inst.numJobs inst.numMachines
          (phase1Run inst.numJobs inst.numMachines inst.procTimes inst.assignment)) := by
      ext e; simp
    rw [hfilter] at hle
    exact hle.trans (by simp [inst])
  have hmax0 : supportMaxProc (procFun inst) (assignFun inst) ⟨0, by decide⟩ = 3 :=
    le_antisymm
      (supportMaxProc_le (by norm_num) fun i _ ↦ by rw [hpf]; fin_cases i <;> norm_num)
      (by
        have hle := le_supportMaxProc (p := procFun inst) (x := assignFun inst)
          (i := ⟨1, by decide⟩) (j := ⟨0, by decide⟩) (by rw [haf]; norm_num)
        rw [hpf] at hle; exact hle)
  have hmax1 : supportMaxProc (procFun inst) (assignFun inst) ⟨1, by decide⟩ = 2 :=
    le_antisymm
      (supportMaxProc_le (by norm_num) fun i _ ↦ by rw [hpf]; fin_cases i <;> norm_num)
      (by
        have hle := le_supportMaxProc (p := procFun inst) (x := assignFun inst)
          (i := ⟨0, by decide⟩) (j := ⟨1, by decide⟩) (by rw [haf]; norm_num)
        rw [hpf] at hle; exact hle)
  have hmax2 : supportMaxProc (procFun inst) (assignFun inst) ⟨2, by decide⟩ = 3 :=
    le_antisymm
      (supportMaxProc_le (by norm_num) fun i _ ↦ by rw [hpf]; fin_cases i <;> norm_num)
      (by
        have hle := le_supportMaxProc (p := procFun inst) (x := assignFun inst)
          (i := ⟨0, by decide⟩) (j := ⟨2, by decide⟩) (by rw [haf]; norm_num)
        rw [hpf] at hle; exact hle)
  obtain ⟨hlen, _, σFun, hσ_val, hσ_pos, hσ_load⟩ := lstRound_spec inst hwf
  refine ⟨hwf, by rw [hcard6]; decide,
    by rw [hcard6]; exact Nat.lt_of_le_of_lt hred_card (by decide),
    hmax0, hmax1, hmax2, hlen, σFun, hσ_val, hσ_pos, hσ_load⟩

/-- **Sharpness of the unit coefficient on `supportMaxProc`**:
for every `α < 1`, there exist `m ≥ 1` and a feasible single-job instance over `ℝ` with
`p_{0j} = 1`, `x_{0j} = 1 / m`, and `C_j = 1 / m` on which every integral assignment violates
`C_j + α * supportMaxProc p x j`. -/
theorem lstRound_sharpness {α : ℝ} (hα : α < 1) :
    ∃ (m : ℕ) (p : Fin 1 → Fin m → ℝ) (C : Fin m → ℝ) (x : Fin 1 → Fin m → ℝ),
      0 < m ∧
      (∀ i j, 0 ≤ p i j) ∧
      (∀ j, 0 ≤ C j) ∧
      IsFeasibleFractional p C x ∧
      (∀ j : Fin m, supportMaxProc p x j = 1) ∧
      ∀ σ : Fin 1 → Fin m,
        C (σ 0) + α * supportMaxProc p x (σ 0) < assignedLoad p σ (σ 0) := by
  have hdiff : 0 < 1 - α := sub_pos.mpr hα
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - α))
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := lt_trans (one_div_pos.mpr hdiff) hm
  have hm_pos : 0 < m := Nat.cast_pos.mp hm_pos_real
  let p : Fin 1 → Fin m → ℝ := fun _ _ ↦ 1
  let C : Fin m → ℝ := fun _ ↦ (1 : ℝ) / m
  let x : Fin 1 → Fin m → ℝ := fun _ _ ↦ (1 : ℝ) / m
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos_real
  have hfeas : IsFeasibleFractional p C x := by
    refine ⟨fun _ _ ↦ by positivity, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · simp [x, hm_ne]
    · simp [p, x, C]
  have hmax : ∀ j : Fin m, supportMaxProc p x j = 1 := fun j ↦
    le_antisymm (supportMaxProc_le zero_le_one fun _ _ ↦ le_rfl)
      (le_supportMaxProc (p := p) (x := x) (i := (0 : Fin 1)) (by positivity))
  refine ⟨m, p, C, x, hm_pos, fun _ _ ↦ zero_le_one, fun _ ↦ by positivity, hfeas, hmax, ?_⟩
  intro σ
  have hinv_lt : (1 : ℝ) / m < 1 - α := (div_lt_iff₀ hm_pos_real).mpr
    (by simpa [mul_comm] using (div_lt_iff₀ hdiff).mp hm)
  have hload : assignedLoad p σ (σ 0) = 1 := assignedLoad_of_unique p σ
  rw [hmax (σ 0), hload]
  dsimp only [C]
  linarith

end NonVacuityAndSharpness

end MainAlgorithm

end PaperLib.Optimization.UnrelatedMachineRounding
