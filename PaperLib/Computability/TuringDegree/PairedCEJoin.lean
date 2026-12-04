/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TuringDegree.CEDegree
public import PaperLib.Computability.Weihrauch.Reduction

import Mathlib.Computability.Partrec
import Mathlib.Computability.RE
import Mathlib.Computability.Reduce
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.MetricSpace.PiNat
import TauCeti.Computability.Join
import TauCeti.Computability.Jump.Basic
import TauCeti.Computability.RE
import TauCeti.Computability.TuringDegree

/-!
# Cantor-Paired C.E. Joins, Cylinder Completeness, and Baire Density

This module relates Cantor sequence pairing (`Weihrauch.pairSeq` / `Weihrauch.unpairSeq`) of
characteristic indicators to countable uniform joins (`Set.uniformJoin`) and binary c.e. Turing
joins, proves many-one and Turing equivalence of the alternating Cantor-paired join
`pairJoinSet U V` with `U.join V`, establishes c.e. Turing completeness transfer across binary
and uniform countable joins, and proves that every `{0, 1}`-valued Baire prefix cylinder (and
every open neighborhood of a `{0, 1}`-valued sequence) contains the paired indicator of a c.e.
Turing-complete set.

## Main declarations

* **Cantor-paired slice indicators and alternating join**:
  `baireUnpairSlice`, `pairSeq_indicator_eq_uniformJoin_indicator`,
  `unpairSeq_indicator_eq_slice_indicator`, `baireUnpairSlice_indicator_uniformJoin`,
  `pairJoinSet`, `manyOneEquiv_pairJoinSet_join`, `rePred_pairJoinSet`,
  `turingEquivalent_pairJoinSet_join`, `ofSet_pairJoinSet`, `ofSet_pairJoinSet_eq_sup`,
  `isCETuringComplete_pairJoinSet_iff`, `isCETuringComplete_join_left`,
  `isCETuringComplete_join_right`, `isCETuringComplete_pairJoinSet_left`,
  `isCETuringComplete_pairJoinSet_right`, `rePred_uniformJoin`, and
  `isCETuringComplete_uniformJoin_of_slice`.
* **Constant-slice cylinders, Baire density, and incomplete/complete examples**:
  `pairCylinderSet`, `manyOneEquiv_pairCylinderSet`, `turingEquivalent_pairCylinderSet`,
  `ofSet_pairCylinderSet`, `isCETuringComplete_pairCylinderSet_iff`,
  `isCETuringComplete_pairSeq_cylinder`, `exists_isCETuringComplete_pairSeq_mem_open`,
  `exists_pairJoinSet_isCETuringComplete`, `exists_pairJoinSet_incomplete`, and
  `exists_pairJoinSet_complete_and_incomplete`.
-/

public section

namespace PaperLib.Computability.TuringDegree

open _root_.Computability Weihrauch

/-! ### 1. Cantor Sequence Pairing of C.E. Sets and Parity-Join Equivalence -/

section CEJoinEquivalence

/-- The `n`-th Cantor-unpaired support slice of a Baire sequence `w : ℕ → ℕ`. -/
def baireUnpairSlice (w : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {k | unpairSeq w n k ≠ 0}

/-- Definitional unfolding of `baireUnpairSlice`. -/
theorem baireUnpairSlice_def (w : ℕ → ℕ) (n : ℕ) :
    baireUnpairSlice w n = {k | unpairSeq w n k ≠ 0} := by rfl

/-- Membership in `baireUnpairSlice w n` is non-vanishing of `unpairSeq w n`. -/
@[simp, grind =]
theorem mem_baireUnpairSlice_iff (w : ℕ → ℕ) (n k : ℕ) :
    k ∈ baireUnpairSlice w n ↔ unpairSeq w n k ≠ 0 := Iff.rfl

/-- Pairing the `{0, 1}`-indicators of a countable family `F : ℕ → Set ℕ` via `Weihrauch.pairSeq`
equals the `{0, 1}`-indicator of the uniform countable join `Set.uniformJoin F`. -/
theorem pairSeq_indicator_eq_uniformJoin_indicator (F : ℕ → Set ℕ) :
    pairSeq (fun i ↦ (F i).indicator (1 : ℕ → ℕ)) = (Set.uniformJoin F).indicator (1 : ℕ → ℕ) := by
  funext m
  rw [pairSeq_apply]
  by_cases h : (Nat.unpair m).2 ∈ F (Nat.unpair m).1
  · have h' : m ∈ Set.uniformJoin F := Set.mem_uniformJoin.mpr h
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h', Pi.one_apply, Pi.one_apply]
  · have h' : m ∉ Set.uniformJoin F := mt Set.mem_uniformJoin.mp h
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']

/-- Unpairing the `{0, 1}`-indicator of `Set.uniformJoin F` recovers the `{0, 1}`-indicator of
each slice `F n`. -/
theorem unpairSeq_indicator_eq_slice_indicator (F : ℕ → Set ℕ) (n : ℕ) :
    unpairSeq ((Set.uniformJoin F).indicator (1 : ℕ → ℕ)) n = (F n).indicator (1 : ℕ → ℕ) := by
  rw [← pairSeq_indicator_eq_uniformJoin_indicator F, unpairSeq_pairSeq]

/-- Extracting the `n`-th `baireUnpairSlice` of the indicator of `Set.uniformJoin F` recovers
`F n`. -/
@[simp, grind =]
theorem baireUnpairSlice_indicator_uniformJoin (F : ℕ → Set ℕ) (n : ℕ) :
    baireUnpairSlice ((Set.uniformJoin F).indicator (1 : ℕ → ℕ)) n = F n := by
  ext k
  rw [mem_baireUnpairSlice_iff, unpairSeq_indicator_eq_slice_indicator]
  by_cases hk : k ∈ F n <;> simp [hk]

/-- The Cantor-paired alternating join of two sets `U V : Set ℕ`, placing `U` on even Cantor
slices and `V` on odd Cantor slices via `Set.uniformJoin`. -/
def pairJoinSet (U V : Set ℕ) : Set ℕ :=
  Set.uniformJoin (fun n ↦ if n % 2 = 0 then U else V)

/-- `pairJoinSet U V` coincides with the uniform countable join of the parity-alternating family
`fun n ↦ if n % 2 = 0 then U else V`. -/
theorem pairJoinSet_eq_uniformJoin (U V : Set ℕ) :
    pairJoinSet U V = Set.uniformJoin (fun n ↦ if n % 2 = 0 then U else V) := by
  rfl

/-- Characterization of `pairJoinSet` as the support of `Weihrauch.pairSeq` applied to
parity-alternating indicators. -/
theorem pairJoinSet_def (U V : Set ℕ) :
    pairJoinSet U V =
      {m : ℕ |
        pairSeq (fun n ↦ if n % 2 = 0 then (U.indicator 1 : ℕ → ℕ) else V.indicator 1) m ≠ 0} := by
  ext m
  change m ∈ pairJoinSet U V ↔
    pairSeq (fun n ↦ if n % 2 = 0 then (U.indicator 1 : ℕ → ℕ) else V.indicator 1) m ≠ 0
  rw [pairJoinSet_eq_uniformJoin, Set.mem_uniformJoin, pairSeq_apply]
  split_ifs with h
  · by_cases hm : (Nat.unpair m).2 ∈ U <;> simp [hm]
  · by_cases hm : (Nat.unpair m).2 ∈ V <;> simp [hm]

/-- Membership characterization of `pairJoinSet U V` via `Nat.unpair`. -/
theorem mem_pairJoinSet_iff (U V : Set ℕ) (m : ℕ) :
    m ∈ pairJoinSet U V ↔
      if (Nat.unpair m).1 % 2 = 0 then (Nat.unpair m).2 ∈ U else (Nat.unpair m).2 ∈ V := by
  rw [pairJoinSet_eq_uniformJoin, Set.mem_uniformJoin]
  split_ifs <;> rfl

/-- Membership of a Cantor pair `Nat.pair n k` in `pairJoinSet U V`. -/
@[simp, grind =]
theorem pair_mem_pairJoinSet_iff (U V : Set ℕ) (n k : ℕ) :
    Nat.pair n k ∈ pairJoinSet U V ↔ if n % 2 = 0 then k ∈ U else k ∈ V := by
  rw [mem_pairJoinSet_iff, Nat.unpair_pair]

/-- The `{0, 1}`-indicator of `pairJoinSet U V` equals `Weihrauch.pairSeq` of the
parity-alternating indicators of `U` and `V`. -/
theorem indicator_pairJoinSet (U V : Set ℕ) :
    (pairJoinSet U V).indicator (1 : ℕ → ℕ) =
      pairSeq (fun n ↦ if n % 2 = 0 then (U.indicator 1 : ℕ → ℕ) else V.indicator 1) := by
  rw [pairJoinSet_eq_uniformJoin, ← pairSeq_indicator_eq_uniformJoin_indicator]
  congr 1
  funext n
  split_ifs <;> rfl

/-- The `n`-th unpaired support slice of `(pairJoinSet U V).indicator 1` is `U` for even `n` and
`V` for odd `n`. -/
@[simp, grind =]
theorem baireUnpairSlice_indicator_pairJoinSet (U V : Set ℕ) (n : ℕ) :
    baireUnpairSlice ((pairJoinSet U V).indicator (1 : ℕ → ℕ)) n =
      if n % 2 = 0 then U else V := by
  rw [pairJoinSet_eq_uniformJoin, baireUnpairSlice_indicator_uniformJoin]

/-- `pairJoinSet U V` is many-one equivalent to the binary join `U.join V`. -/
theorem manyOneEquiv_pairJoinSet_join (U V : Set ℕ) :
    ManyOneEquiv (· ∈ pairJoinSet U V) (· ∈ U.join V) := by
  constructor
  · refine ⟨fun m ↦ if (Nat.unpair m).1 % 2 = 0 then 2 * (Nat.unpair m).2
      else 2 * (Nat.unpair m).2 + 1, ?_, ?_⟩
    · have hcond : PrimrecPred (fun m : ℕ ↦ (Nat.unpair m).1 % 2 = 0) :=
        Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2))
          (Primrec.const 0)
      have heven : Primrec (fun m : ℕ ↦ 2 * (Nat.unpair m).2) :=
        Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.unpair)
      have hodd : Primrec (fun m : ℕ ↦ 2 * (Nat.unpair m).2 + 1) :=
        Primrec.succ.comp heven
      exact (Primrec.ite hcond heven hodd).to_comp
    · intro m
      dsimp only
      rw [mem_pairJoinSet_iff]
      split_ifs with h
      · exact Set.two_mul_mem_join.symm
      · exact Set.two_mul_add_one_mem_join.symm
  · refine ⟨fun n ↦ if n % 2 = 0 then Nat.pair 0 (n / 2) else Nat.pair 1 (n / 2), ?_, ?_⟩
    · have hcond : PrimrecPred (fun n : ℕ ↦ n % 2 = 0) :=
        Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
      have hdiv : Primrec (fun n : ℕ ↦ n / 2) :=
        Primrec.nat_div.comp Primrec.id (Primrec.const 2)
      have h0 : Primrec (fun n : ℕ ↦ Nat.pair 0 (n / 2)) :=
        Primrec₂.natPair.comp (Primrec.const 0) hdiv
      have h1 : Primrec (fun n : ℕ ↦ Nat.pair 1 (n / 2)) :=
        Primrec₂.natPair.comp (Primrec.const 1) hdiv
      exact (Primrec.ite hcond h0 h1).to_comp
    · intro n
      dsimp only
      rw [Set.mem_join]
      split_ifs with h
      · simp [h]
      · have h1 : n % 2 = 1 := by omega
        simp [h1]

/-- The Cantor-paired alternating join `pairJoinSet U V` of two c.e. sets is computably
enumerable. -/
theorem rePred_pairJoinSet {U V : Set ℕ} (hU : REPred (· ∈ U)) (hV : REPred (· ∈ V)) :
    REPred (· ∈ pairJoinSet U V) :=
  (manyOneEquiv_pairJoinSet_join U V).rePred_iff.mpr (Set.rePred_join hU hV)

/-- The oracle of `pairJoinSet U V` is Turing equivalent to the oracle of `U.join V`. -/
theorem turingEquivalent_pairJoinSet_join (U V : Set ℕ) :
    (pairJoinSet U V).oracle ≡ᵀ (U.join V).oracle :=
  ⟨(manyOneEquiv_pairJoinSet_join U V).1.turingReducible_oracle,
    (manyOneEquiv_pairJoinSet_join U V).2.turingReducible_oracle⟩

/-- The Turing degree of the Cantor-paired alternating join `pairJoinSet U V` coincides with the
Turing degree of the binary join `U.join V`. -/
@[simp]
theorem ofSet_pairJoinSet (U V : Set ℕ) :
    _root_.TuringDegree.ofSet (pairJoinSet U V) = _root_.TuringDegree.ofSet (U.join V) :=
  _root_.TuringDegree.ofSet_eq_ofSet_iff.mpr (turingEquivalent_pairJoinSet_join U V)

/-- The Turing degree of `pairJoinSet U V` is the join `ofSet U ⊔ ofSet V`. -/
theorem ofSet_pairJoinSet_eq_sup (U V : Set ℕ) :
    _root_.TuringDegree.ofSet (pairJoinSet U V) =
      _root_.TuringDegree.ofSet U ⊔ _root_.TuringDegree.ofSet V := by
  rw [ofSet_pairJoinSet, _root_.TuringDegree.ofSet_join]

/-- `pairJoinSet U V` is c.e. Turing complete if and only if `U.join V` is c.e. Turing complete. -/
theorem isCETuringComplete_pairJoinSet_iff {U V : Set ℕ} :
    (pairJoinSet U V).IsCETuringComplete ↔ (U.join V).IsCETuringComplete := by
  rw [Set.isCETuringComplete_iff_ofSet_eq_halting, Set.isCETuringComplete_iff_ofSet_eq_halting,
    ofSet_pairJoinSet, (manyOneEquiv_pairJoinSet_join U V).rePred_iff]

/-- Joining a c.e. Turing-complete set on the left with any c.e. set yields a c.e. Turing-complete
binary join. -/
theorem isCETuringComplete_join_left {U V : Set ℕ} (hU : U.IsCETuringComplete)
    (hV : REPred (· ∈ V)) :
    (U.join V).IsCETuringComplete := by
  rw [Set.isCETuringComplete_iff_jump_empty_turingReducible]
  exact ⟨Set.rePred_join hU.rePred hV,
    ((Set.isCETuringComplete_iff_jump_empty_turingReducible.mp hU).2).trans
      Set.turingReducible_join_left⟩

/-- Joining any c.e. set on the left with a c.e. Turing-complete set on the right yields a c.e.
Turing-complete binary join. -/
theorem isCETuringComplete_join_right {U V : Set ℕ} (hU : REPred (· ∈ U))
    (hV : V.IsCETuringComplete) :
    (U.join V).IsCETuringComplete := by
  rw [Set.isCETuringComplete_iff_jump_empty_turingReducible]
  exact ⟨Set.rePred_join hU hV.rePred,
    ((Set.isCETuringComplete_iff_jump_empty_turingReducible.mp hV).2).trans
      Set.turingReducible_join_right⟩

/-- If `U` is c.e. Turing complete and `V` is c.e., then `pairJoinSet U V` is c.e. Turing
complete. -/
theorem isCETuringComplete_pairJoinSet_left {U V : Set ℕ} (hU : U.IsCETuringComplete)
    (hV : REPred (· ∈ V)) :
    (pairJoinSet U V).IsCETuringComplete :=
  isCETuringComplete_pairJoinSet_iff.mpr (isCETuringComplete_join_left hU hV)

/-- If `U` is c.e. and `V` is c.e. Turing complete, then `pairJoinSet U V` is c.e. Turing
complete. -/
theorem isCETuringComplete_pairJoinSet_right {U V : Set ℕ} (hU : REPred (· ∈ U))
    (hV : V.IsCETuringComplete) :
    (pairJoinSet U V).IsCETuringComplete :=
  isCETuringComplete_pairJoinSet_iff.mpr (isCETuringComplete_join_right hU hV)

/-- The uniform countable join of a uniformly c.e. family of sets is computably enumerable. -/
theorem rePred_uniformJoin {F : ℕ → Set ℕ} (hF : REPred (fun p : ℕ × ℕ ↦ p.2 ∈ F p.1)) :
    REPred (· ∈ Set.uniformJoin F) :=
  hF.of_manyOneReducible ⟨Nat.unpair, Primrec.unpair.to_comp, fun _ ↦ Set.mem_uniformJoin⟩

/-- If a uniformly c.e. family `F : ℕ → Set ℕ` has at least one c.e. Turing-complete slice `F i`,
then its uniform countable join `Set.uniformJoin F` is c.e. Turing complete. -/
theorem isCETuringComplete_uniformJoin_of_slice {F : ℕ → Set ℕ}
    (hF : REPred (fun p : ℕ × ℕ ↦ p.2 ∈ F p.1)) {i : ℕ} (hi : (F i).IsCETuringComplete) :
    (Set.uniformJoin F).IsCETuringComplete := by
  rw [Set.isCETuringComplete_iff_jump_empty_turingReducible]
  exact ⟨rePred_uniformJoin hF,
    ((Set.isCETuringComplete_iff_jump_empty_turingReducible.mp hi).2).trans
      (Set.turingReducible_uniformJoin F i)⟩

end CEJoinEquivalence

/-! ### 2. Constant-Slice Cylinders, Baire Density, and Completeness Examples -/

section CylinderDensity

/-- The constant-slice Cantor cylinder set `Set.uniformJoin (fun _ ↦ A)`, repeating `A` along
every Cantor slice. -/
def pairCylinderSet (A : Set ℕ) : Set ℕ :=
  Set.uniformJoin (fun _ ↦ A)

/-- Definitional unfolding of `pairCylinderSet`. -/
theorem pairCylinderSet_def (A : Set ℕ) :
    pairCylinderSet A = Set.uniformJoin (fun _ ↦ A) := by rfl

/-- A Cantor pair `Nat.pair i x` belongs to `pairCylinderSet A` if and only if `x ∈ A`. -/
@[simp, grind =]
theorem pair_mem_pairCylinderSet_iff (A : Set ℕ) (i x : ℕ) :
    Nat.pair i x ∈ pairCylinderSet A ↔ x ∈ A :=
  Set.pair_mem_uniformJoin (fun _ ↦ A) i x

/-- The `{0, 1}`-indicator of `pairCylinderSet A` equals `Weihrauch.pairSeq` of the constant
family `fun _ ↦ A.indicator 1`. -/
theorem indicator_pairCylinderSet (A : Set ℕ) :
    (pairCylinderSet A).indicator (1 : ℕ → ℕ) = pairSeq (fun _ ↦ (A.indicator 1 : ℕ → ℕ)) :=
  (pairSeq_indicator_eq_uniformJoin_indicator (fun _ ↦ A)).symm

/-- `pairCylinderSet A` is many-one equivalent to `A`. -/
theorem manyOneEquiv_pairCylinderSet (A : Set ℕ) :
    ManyOneEquiv (· ∈ pairCylinderSet A) (· ∈ A) :=
  ⟨⟨fun m ↦ (Nat.unpair m).2, (Primrec.snd.comp Primrec.unpair).to_comp,
      fun _ ↦ by simp [pairCylinderSet_def, Set.mem_uniformJoin]⟩,
    ⟨fun x ↦ Nat.pair 0 x, (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id).to_comp,
      fun x ↦ (pair_mem_pairCylinderSet_iff A 0 x).symm⟩⟩

/-- The oracle of `pairCylinderSet A` is Turing equivalent to the oracle of `A`. -/
theorem turingEquivalent_pairCylinderSet (A : Set ℕ) :
    (pairCylinderSet A).oracle ≡ᵀ A.oracle :=
  ⟨(manyOneEquiv_pairCylinderSet A).1.turingReducible_oracle,
    (manyOneEquiv_pairCylinderSet A).2.turingReducible_oracle⟩

/-- `pairCylinderSet A` has the same Turing degree as `A`. -/
@[simp]
theorem ofSet_pairCylinderSet (A : Set ℕ) :
    _root_.TuringDegree.ofSet (pairCylinderSet A) = _root_.TuringDegree.ofSet A :=
  _root_.TuringDegree.ofSet_eq_ofSet_iff.mpr (turingEquivalent_pairCylinderSet A)

/-- `pairCylinderSet A` is c.e. Turing complete if and only if `A` is c.e. Turing complete. -/
theorem isCETuringComplete_pairCylinderSet_iff (A : Set ℕ) :
    (pairCylinderSet A).IsCETuringComplete ↔ A.IsCETuringComplete := by
  rw [Set.isCETuringComplete_iff_ofSet_eq_halting, Set.isCETuringComplete_iff_ofSet_eq_halting,
    ofSet_pairCylinderSet, (manyOneEquiv_pairCylinderSet A).rePred_iff]

private lemma left_le_natPair (a b : ℕ) : a ≤ Nat.pair a b := by
  rw [Nat.pair]
  split_ifs with h
  · exact Nat.le_add_left a (b * b)
  · have h1 : a ≤ a * a + a := Nat.le_add_left a (a * a)
    exact le_trans h1 (Nat.le_add_right _ b)

private lemma right_le_natPair (a b : ℕ) : b ≤ Nat.pair a b := by
  rw [Nat.pair]
  split_ifs with h
  · have hb : b ≤ b * b := Nat.le_mul_self b
    exact le_trans hb (Nat.le_add_right _ a)
  · exact Nat.le_add_left b (a * a + a)

/-- Every `{0, 1}`-valued Baire prefix cylinder `PiNat.cylinder u n` contains the indicator of a
c.e. Turing-complete set `W` realized via `Weihrauch.pairSeq` of a uniformly c.e. family of slice
indicators. -/
theorem isCETuringComplete_pairSeq_cylinder {u : ℕ → ℕ} {n : ℕ} (hu : ∀ k < n, u k ≤ 1) :
    ∃ (W : Set ℕ) (F : ℕ → Set ℕ),
      W.IsCETuringComplete ∧
      REPred (fun p : ℕ × ℕ ↦ p.2 ∈ F p.1) ∧
      pairSeq (fun i ↦ (F i).indicator 1) = W.indicator 1 ∧
      W.indicator 1 ∈ PiNat.cylinder u n := by
  let F : ℕ → Set ℕ := fun i ↦
    if i < n then {x : ℕ | Nat.pair i x < n ∧ u (Nat.pair i x) = 1} else (∅ : Set ℕ).jump
  let W : Set ℕ := Set.uniformJoin F
  have hSfin : ({p : ℕ × ℕ | p.1 < n ∧ Nat.pair p.1 p.2 < n ∧ u (Nat.pair p.1 p.2) = 1}).Finite :=
    by
    refine ((Set.finite_lt_nat n).prod (Set.finite_lt_nat n)).subset fun p hp ↦ ?_
    exact ⟨hp.1, lt_of_le_of_lt (right_le_natPair p.1 p.2) hp.2.1⟩
  have hre1 : REPred (fun p : ℕ × ℕ ↦ p.1 < n ∧ Nat.pair p.1 p.2 < n ∧ u (Nat.pair p.1 p.2) = 1) :=
    hSfin.computablePred.to_re
  have hge : REPred (fun p : ℕ × ℕ ↦ n ≤ p.1) :=
    let ⟨_, hp⟩ := Primrec.nat_le.comp (Primrec.const n) Primrec.fst
    ComputablePred.to_re ⟨_, hp.to_comp⟩
  have hjump : REPred (fun p : ℕ × ℕ ↦ p.2 ∈ (∅ : Set ℕ).jump) :=
    Set.rePred_mem_jump_empty.of_manyOneReducible ⟨Prod.snd, Computable.snd, fun _ ↦ Iff.rfl⟩
  have hreF : REPred (fun p : ℕ × ℕ ↦ p.2 ∈ F p.1) := by
    have heq : (fun p : ℕ × ℕ ↦ p.2 ∈ F p.1) =
        fun p : ℕ × ℕ ↦
          (p.1 < n ∧ Nat.pair p.1 p.2 < n ∧ u (Nat.pair p.1 p.2) = 1) ∨
            (n ≤ p.1 ∧ p.2 ∈ (∅ : Set ℕ).jump) := by
      funext p
      apply propext
      by_cases hlt : p.1 < n
      · have hnot : ¬ n ≤ p.1 := by omega
        simp [F, hlt, hnot]
      · have hle : n ≤ p.1 := by omega
        simp [F, hlt, hle]
    rw [heq]
    exact hre1.or (hge.and hjump)
  have hcompW : W.IsCETuringComplete := by
    have hFn : F n = (∅ : Set ℕ).jump := by simp [F]
    exact isCETuringComplete_uniformJoin_of_slice hreF
      (hFn.symm ▸ Set.isCETuringComplete_jump_empty)
  refine ⟨W, F, hcompW, hreF, pairSeq_indicator_eq_uniformJoin_indicator F, ?_⟩
  intro k hk
  have hleft : (Nat.unpair k).1 < n := by
    have hle : (Nat.unpair k).1 ≤ k := by
      simpa [Nat.pair_unpair] using left_le_natPair (Nat.unpair k).1 (Nat.unpair k).2
    exact lt_of_le_of_lt hle hk
  have hmem : k ∈ W ↔ u k = 1 := by
    simp only [W, Set.mem_uniformJoin, F, hleft, ↓reduceIte, Set.mem_ofPred_eq, Nat.pair_unpair, hk,
      true_and]
  have huk := hu k hk
  by_cases h1 : u k = 1
  · have hkw : k ∈ W := hmem.mpr h1
    simp [hkw, h1]
  · have h0 : u k = 0 := by omega
    have hkw : k ∉ W := fun h ↦ h1 (hmem.mp h)
    simp [hkw, h0]

/-- Every open neighborhood in Baire space containing a `{0, 1}`-valued sequence contains the
indicator of a c.e. Turing-complete set represented via `Weihrauch.pairSeq` of a uniformly c.e.
family of slice indicators. -/
theorem exists_isCETuringComplete_pairSeq_mem_open {U : Set (ℕ → ℕ)} (hU : IsOpen U)
    {u : ℕ → ℕ} (huU : u ∈ U) (hu01 : ∀ k, u k ≤ 1) :
    ∃ (W : Set ℕ) (F : ℕ → Set ℕ),
      W.IsCETuringComplete ∧
      REPred (fun p : ℕ × ℕ ↦ p.2 ∈ F p.1) ∧
      pairSeq (fun i ↦ (F i).indicator 1) = W.indicator 1 ∧
      W.indicator 1 ∈ U := by
  rcases exists_prefix_cylinder_subset_of_isOpen hU huU with ⟨n, hn⟩
  rcases isCETuringComplete_pairSeq_cylinder (u := u) (n := n) (fun k _ ↦ hu01 k) with
    ⟨W, F, hcomp, hre, hpair, hcyl⟩
  exact ⟨W, F, hcomp, hre, hpair, hn hcyl⟩

/-- Existence of both complete and incomplete nontrivial c.e. paired joins: `(∅ : Set ℕ).jump`
paired with `∅` gives a c.e. Turing-complete `pairJoinSet` of halting degree, whereas a low simple
c.e. set paired with `∅` gives a non-computable, c.e., non-complete `pairJoinSet` strictly between
`⊥` and `TuringDegree.halting`. -/
theorem exists_pairJoinSet_complete_and_incomplete :
    (∃ U V : Set ℕ, REPred (· ∈ U) ∧ REPred (· ∈ V) ∧
      (pairJoinSet U V).IsCETuringComplete ∧
      _root_.TuringDegree.ofSet (pairJoinSet U V) = _root_.TuringDegree.halting) ∧
    (∃ U V : Set ℕ, REPred (· ∈ U) ∧ REPred (· ∈ V) ∧
      REPred (· ∈ pairJoinSet U V) ∧
      ⊥ < _root_.TuringDegree.ofSet (pairJoinSet U V) ∧
      _root_.TuringDegree.ofSet (pairJoinSet U V) < _root_.TuringDegree.halting ∧
      ¬ (pairJoinSet U V).IsCETuringComplete) := by
  have hEmp : REPred (· ∈ (∅ : Set ℕ)) := Set.finite_empty.computablePred.to_re
  constructor
  · refine ⟨(∅ : Set ℕ).jump, ∅, Set.rePred_mem_jump_empty, hEmp, ?_, ?_⟩
    · exact isCETuringComplete_pairJoinSet_left Set.isCETuringComplete_jump_empty hEmp
    · rw [ofSet_pairJoinSet_eq_sup, _root_.TuringDegree.ofSet_jump_empty,
        _root_.TuringDegree.ofSet_empty, sup_bot_eq]
  · rcases _root_.TuringDegree.exists_simple_isLow_one with ⟨A, hAsimple, _, hbot_lt, hlt_halt⟩
    have hAre : REPred (· ∈ A) := hAsimple.rePred
    have hdeg : _root_.TuringDegree.ofSet (pairJoinSet A ∅) = _root_.TuringDegree.ofSet A := by
      rw [ofSet_pairJoinSet_eq_sup, _root_.TuringDegree.ofSet_empty, sup_bot_eq]
    refine ⟨A, ∅, hAre, hEmp, rePred_pairJoinSet hAre hEmp, ?_, ?_, ?_⟩
    · rwa [hdeg]
    · rwa [hdeg]
    · intro hcomp
      have heq := (Set.isCETuringComplete_iff_ofSet_eq_halting.mp hcomp).2
      rw [hdeg] at heq
      exact (ne_of_lt hlt_halt) heq

end CylinderDensity

end PaperLib.Computability.TuringDegree

end
