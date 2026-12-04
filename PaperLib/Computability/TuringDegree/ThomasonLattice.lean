/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TuringDegree.ThomasonInvariants

import Mathlib.Data.Set.Finite.Lattice
import TauCeti.Computability.RecursiveIn

/-!
# Thomason's Lattice Embedding into the Computably Enumerable Turing Degrees

This module proves Thomason's (1971) embedding of the distributive lattice `(Finset ℕ, ⊆, ∅, ∪, ∩)`
of finite subsets of `ℕ` into the computably enumerable Turing degrees (`TuringDegree.IsCE`) and
the total Turing degrees (`TuringDegree.IsTotal`), preserving `∅`, `∪`, order, and finite infima
(`F ∩ G`), strictly below `TuringDegree.halting`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). All public declarations live in
`namespace PaperLib.TuringDegree`.

## Main definitions

* `PaperLib.TuringDegree.thomasonFinsetEmbedding`: order embedding `(Finset ℕ) ↪o TuringDegree`
  given by `F ↦ thomasonDeg F`.

## Main results

* `PaperLib.TuringDegree.thomasonDeg_mono`, `PaperLib.TuringDegree.thomasonDeg_union`,
  `PaperLib.TuringDegree.thomasonDeg_le_iff`,
  `PaperLib.TuringDegree.bot_lt_thomasonDeg_singleton`,
  `PaperLib.TuringDegree.thomasonDeg_lt_halting`,
  `PaperLib.TuringDegree.not_thomasonDeg_singleton_le`: order and upper-semilattice embedding of
  `(Finset ℕ, ⊆, ∅, ∪)` strictly below `TuringDegree.halting`.
* `PaperLib.TuringDegree.le_thomasonDeg_inter_of_isTotal`,
  `PaperLib.TuringDegree.isGLB_thomasonDeg_inter_isTotal`,
  `PaperLib.TuringDegree.isGLB_thomasonDeg_inter_isCE`: preservation of finite infima (`F ∩ G`) in
  both the total Turing degrees and the computably enumerable Turing degrees.

## References

* S. K. Thomason, *Sublattices of the Recursively Enumerable Degrees*, Zeitschrift für
  Mathematische Logik und Grundlagen der Mathematik **17** (1971), 273–280,
  doi:10.1002/malq.19710170131.
* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Perspectives in Mathematical Logic,
  Springer-Verlag, Berlin, 1987, ISBN 3-540-15299-7.
* M. Lerman, *Degrees of Unsolvability*, Perspectives in Mathematical Logic, Springer-Verlag,
  Berlin, 1983, doi:10.1007/978-3-662-21755-9.
* P. Odifreddi, *Classical Recursion Theory*, Studies in Logic and the Foundations of
  Mathematics **143**, North-Holland, Amsterdam, 1999, doi:10.1016/s0049-237x(99)x8037-2.
-/

public section

namespace PaperLib.TuringDegree

open scoped Computability
open Encodable Denumerable TauCeti.Oracle.Single PaperLib.Priority
open _root_.TuringDegree _root_.TuringDegree.ThomasonLattice

/-! ### Monotonicity, finite joins, and raw-join equivalences -/

private theorem computableIn_finset_indicator (O : ℕ →. ℕ) (F : Finset ℕ) :
    ComputableIn {O} (fun z : ℕ ↦ if z.unpair.1 ∈ F then 1 else 0) :=
  ((Primrec.ite (Primrec.mem_equivBitIndices.comp (Primrec.const (Finset.equivBitIndices.symm F))
    (Primrec.fst.comp Primrec.unpair)) (Primrec.const 1) (Primrec.const 0)).computableIn).of_eq
    fun z ↦ by simp

private theorem thomasonJoin_turingReducible_of_subset {F G : Finset ℕ} (h : F ⊆ G) :
    (Set.thomasonJoin F).oracle ≤ᵀ (Set.thomasonJoin G).oracle := by
  rw [Set.turingReducible_iff_computableIn_indicator]
  have hG := ((Set.thomasonJoin G).turingReducible_iff_computableIn_indicator
    (Set.thomasonJoin G).oracle).mp (TuringReducible.refl _)
  refine (Primrec.nat_mul.computableIn.comp
    (ComputableIn.pair (computableIn_finset_indicator _ F) hG)).of_eq fun z ↦ ?_
  by_cases h1 : z.unpair.1 ∈ F <;> by_cases h2 : z ∈ Set.thomasonJoin G
  · simp [h1, h2, Set.mem_thomasonJoin.mpr ⟨h1, (Set.mem_thomasonJoin.mp h2).2⟩]
  · simp [h1, h2, show z ∉ Set.thomasonJoin F from
      fun hz ↦ h2 (Set.mem_thomasonJoin.mpr ⟨h (Set.mem_thomasonJoin.mp hz).1,
        (Set.mem_thomasonJoin.mp hz).2⟩)]
  · simp [h1, h2, show z ∉ Set.thomasonJoin F from fun hz ↦ h1 (Set.mem_thomasonJoin.mp hz).1]
  · simp [h1, h2, show z ∉ Set.thomasonJoin F from fun hz ↦ h1 (Set.mem_thomasonJoin.mp hz).1]

/-- Monotonicity of `thomasonDeg` under finset inclusion. -/
@[gcongr]
theorem thomasonDeg_mono {F G : Finset ℕ} (h : F ⊆ G) : thomasonDeg F ≤ thomasonDeg G := by
  rw [thomasonDeg_def, thomasonDeg_def, ofSet_le_ofSet_iff]
  exact thomasonJoin_turingReducible_of_subset h

/-- `thomasonDeg` preserves binary joins (`F ∪ G`). -/
@[simp] theorem thomasonDeg_union (F G : Finset ℕ) :
    thomasonDeg (F ∪ G) = thomasonDeg F ⊔ thomasonDeg G := by
  apply le_antisymm
  · rw [thomasonDeg_def, thomasonDeg_def, thomasonDeg_def, ofSet_sup_ofSet,
      ofSet_le_ofSet_iff, Set.thomasonJoin_union]
    exact Set.union_turingReducible
      (Set.oracle_turingReducible_turingJoin_left _ _)
      (Set.oracle_turingReducible_turingJoin_right _ _)
  · exact sup_le (thomasonDeg_mono Finset.subset_union_left)
      (thomasonDeg_mono Finset.subset_union_right)

private def thomasonRawJoin (F : Finset ℕ) : Set ℕ :=
  {z | z.unpair.1 ∈ F ∧ z.unpair.2 ∈ thomasonRawSet z.unpair.1}

private theorem mem_thomasonRawJoin_iff_enum {H : Finset ℕ} {z : ℕ} :
    z ∈ thomasonRawJoin H ↔
      z.unpair.1 ∈ H ∧ ∃ t, enumAt t = some (z.unpair.1, z.unpair.2) := by
  simp only [thomasonRawJoin, Set.mem_ofPred_eq, thomasonRawSet_def]

private theorem thomasonRawSet_turingReducible_thomasonSet (i : ℕ) :
    (thomasonRawSet i).oracle ≤ᵀ (Set.thomasonSet i).oracle := by
  rw [Set.turingReducible_iff_computableIn_indicator]
  have hS := ((Set.thomasonSet i).turingReducible_iff_computableIn_indicator
    (Set.thomasonSet i).oracle).mp (TuringReducible.refl _)
  refine (hS.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).computableIn).of_eq
    fun x ↦ ?_
  have hiff : x ∈ thomasonRawSet i ↔ 2 * x ∈ Set.thomasonSet i := by
    rw [Set.thomasonSet_def]
    refine ⟨fun hx ↦ Or.inl ⟨x, hx, rfl⟩, ?_⟩
    rintro (⟨w, hw, h2w⟩ | ⟨_, hk⟩)
    · obtain rfl : w = x := by omega
      exact hw
    · omega
  by_cases hx : x ∈ thomasonRawSet i
  · simp [hx, hiff.mp hx]
  · simp [hx, mt hiff.mpr hx]

private theorem thomasonSet_turingReducible_thomasonJoin_singleton (i : ℕ) :
    (Set.thomasonSet i).oracle ≤ᵀ (Set.thomasonJoin {i}).oracle := by
  rw [Set.turingReducible_iff_computableIn_indicator]
  have hJ := ((Set.thomasonJoin {i}).turingReducible_iff_computableIn_indicator
    (Set.thomasonJoin {i}).oracle).mp (TuringReducible.refl _)
  refine (hJ.comp (Primrec₂.natPair.comp (Primrec.const i) Primrec.id).computableIn).of_eq
    fun y ↦ ?_
  by_cases hy : y ∈ Set.thomasonSet i <;> simp [hy]

private theorem thomasonJoin_turingReducible_thomasonRawJoin (F : Finset ℕ) :
    (Set.thomasonJoin F).oracle ≤ᵀ (thomasonRawJoin F).oracle := by
  rw [Set.turingReducible_iff_computableIn_indicator]
  have hR := ((thomasonRawJoin F).turingReducible_iff_computableIn_indicator
    (thomasonRawJoin F).oracle).mp (TuringReducible.refl _)
  have heven := hR.comp (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.nat_div.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 2))).computableIn
  have hodd : ComputableIn {(thomasonRawJoin F).oracle} (fun z : ℕ ↦ z.unpair.2 % 2) :=
    (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 2)).computableIn
  have hsub : ComputableIn {(thomasonRawJoin F).oracle}
      (fun z : ℕ ↦ if z.unpair.2 % 2 = 1 then 1 else
        (thomasonRawJoin F).indicator (1 : ℕ → ℕ) (Nat.pair z.unpair.1 (z.unpair.2 / 2))) :=
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 1)) (Primrec.const 1)
      Primrec.snd).computableIn.comp (ComputableIn.pair hodd heven)
  refine (Primrec.nat_mul.computableIn.comp
    (ComputableIn.pair (computableIn_finset_indicator _ F) hsub)).of_eq fun z ↦ ?_
  by_cases h1 : z.unpair.1 ∈ F
  · by_cases hmod : z.unpair.2 % 2 = 1
    · have hmem : z ∈ Set.thomasonJoin F := Set.mem_thomasonJoin.mpr
        ⟨h1, by rw [Set.thomasonSet_def]; exact Or.inr ⟨z.unpair.2 / 2, by omega⟩⟩
      simp [h1, hmod, hmem]
    · have h2 : z.unpair.2 = 2 * (z.unpair.2 / 2) := by omega
      have hiff : z ∈ Set.thomasonJoin F ↔
          Nat.pair z.unpair.1 (z.unpair.2 / 2) ∈ thomasonRawJoin F := by
        simp only [Set.mem_thomasonJoin, thomasonRawJoin, Set.mem_ofPred_eq, Nat.unpair_pair,
          Set.thomasonSet_def]
        refine ⟨fun ⟨_, hz⟩ ↦ ⟨h1, ?_⟩, fun ⟨_, hz⟩ ↦ ⟨h1, Or.inl ⟨_, hz, h2⟩⟩⟩
        rcases hz with ⟨w, hw, hw2⟩ | ⟨_, hk⟩
        · obtain rfl : w = z.unpair.2 / 2 := by omega
          exact hw
        · omega
      by_cases hz : z ∈ Set.thomasonJoin F
      · simp [h1, hmod, hz, hiff.mp hz]
      · simp [h1, hmod, hz, mt hiff.mpr hz]
  · simp [h1, show z ∉ Set.thomasonJoin F from fun h ↦ h1 (Set.mem_thomasonJoin.mp h).1]

/-! ### Stage-wise `joinAnswers` agreement and diagonalization (`R_k`) -/

private theorem exists_code_rawSet_of_thomasonDeg_le {i : ℕ} {F : Finset ℕ}
    (h : thomasonDeg {i} ≤ thomasonDeg F) :
    ∃ c : Code, Code.eval (thomasonRawJoin F).oracle c = (thomasonRawSet i).oracle := by
  rw [thomasonDeg_def, thomasonDeg_def, ofSet_le_ofSet_iff] at h
  have hred : (thomasonRawSet i).oracle ≤ᵀ (thomasonRawJoin F).oracle :=
    (thomasonRawSet_turingReducible_thomasonSet i).trans <|
      (thomasonSet_turingReducible_thomasonJoin_singleton i).trans <|
        h.trans (thomasonJoin_turingReducible_thomasonRawJoin F)
  exact Code.turingReducible_iff_exists_code.mp hred

private theorem mem_thomasonRawJoin_iff_testBit_of_no_later {H : Finset ℕ} {s z : ℕ}
    (hno : ∀ t, s ≤ t → enumAt t = some (z.unpair.1, z.unpair.2) → z.unpair.1 ∉ H) :
    (z.unpair.1 ∈ H ∧ (state s).entries.testBit z = true) ↔ z ∈ thomasonRawJoin H := by
  rw [mem_thomasonRawJoin_iff_enum]
  refine and_congr_right fun hzH ↦ ?_
  conv_lhs => rw [← Nat.pair_unpair z]
  rw [entries_testBit_iff_enum]
  refine ⟨fun ⟨t, _, ht⟩ ↦ ⟨t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨t, ?_, ht⟩⟩
  by_contra hge
  exact hno t (Nat.not_lt.mp hge) ht hzH

private theorem exists_evaln_at_stage (F : Finset ℕ) {c : Code} {x v : ℕ}
    (hv : v ∈ Code.eval (thomasonRawJoin F).oracle c x) :
    ∃ s_ev : ℕ, ∃ d : Code.Halt, d.output = v ∧
      ∀ s ≥ s_ev, Code.evaln (joinAnswers (state s).entries (Finset.equivBitIndices.symm F))
        s c x = some d := by
  classical
  obtain ⟨kf, d, hd_eval, hd_out⟩ := Code.exists_evaln_eq_some_of_mem_eval
    (σ := Code.setAnswers (thomasonRawJoin F)) (fun z y hy ↦ by
      rw [Code.setAnswers_apply]
      simp only [Set.oracle_apply, Part.mem_some_iff] at hy
      rw [hy]) hv
  let S : Finset ℕ := (Finset.range d.use).filter fun z ↦ z ∈ thomasonRawJoin F
  have hS : ∀ z ∈ S, ∃ t, enumAt t = some (z.unpair.1, z.unpair.2) := fun z hz ↦
    (mem_thomasonRawJoin_iff_enum.mp (Finset.mem_filter.mp hz).2).2
  choose tf htf using hS
  let s_ent := S.attach.sup (fun z ↦ tf z.1 z.2 + 1)
  refine ⟨max kf s_ent, d, hd_out, fun s hs ↦ ?_⟩
  have hEqOn : Set.EqOn (Code.setAnswers (thomasonRawJoin F))
      (joinAnswers (state s).entries (Finset.equivBitIndices.symm F)) (Set.Iio d.use) := by
    intro z hz
    rw [joinAnswers_eq_setAnswers s F, Code.setAnswers_apply, Code.setAnswers_apply]
    congr 1
    have hiff : z ∈ thomasonRawJoin F ↔ (z.unpair.1 ∈ F ∧ (state s).entries.testBit z = true) := by
      rw [mem_thomasonRawJoin_iff_enum]
      refine and_congr_right fun hzF ↦ ?_
      conv_rhs => rw [← Nat.pair_unpair z]
      rw [entries_testBit_iff_enum]
      constructor
      · rintro ⟨t, ht⟩
        have hzS : z ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Set.mem_Iio.mp hz),
            mem_thomasonRawJoin_iff_enum.mpr ⟨hzF, t, ht⟩⟩
        have hle : tf z hzS + 1 ≤ s_ent :=
          Finset.le_sup (f := fun x : {y // y ∈ S} ↦ tf x.1 x.2 + 1)
            (Finset.mem_attach S ⟨z, hzS⟩)
        exact ⟨tf z hzS, by omega, htf z hzS⟩
      · rintro ⟨t, -, ht⟩; exact ⟨t, ht⟩
    by_cases hzL : z ∈ thomasonRawJoin F
    · simp [hzL, hiff.mp hzL]
    · simp [hzL, mt hiff.mpr hzL]
  exact Code.evaln_mono ((le_max_left kf s_ent).trans hs)
    (Code.evaln_eq_some_of_eqOn hd_eval hEqOn)

private theorem false_of_eligibleOdd_true_at_stabilized {n s₀ s : ℕ}
    (hn : n % 2 = 1) (hs : s₀ ≤ s) (hvis : thomasonTruePath n <+: accPath s)
    (helig : eligibleOdd (state s) s (thomasonTruePath n) = true)
    (hs₀_act : ∀ t ≥ s₀, ∀ γ i w, actNodeAt t = some (γ, i, w) → ¬ (γ <+: thomasonTruePath n))
    (hs₀_app : ∀ t ≥ s₀, ∀ γ, appointAt t = some γ → ¬ (γ <+: thomasonTruePath n)) : False := by
  have hlen : (thomasonTruePath n).length = n := length_thomasonTruePath n
  have hlen_le : n ≤ s := by
    have := hvis.length_le; rwa [length_accPath, hlen] at this
  have htake : (accPath s).take n = thomasonTruePath n := by
    rcases hvis with ⟨ξ, hξ⟩
    have := congrArg (List.take n) hξ
    simpa [List.take_append_of_le_length, hlen] using this.symm
  obtain ⟨j', hj'_le, hactIdx⟩ := exists_actIdx_le_of_eligible hn hlen_le
    (by simpa [htake] using helig)
  have hpref_j' : (accPath s).take j' <+: thomasonTruePath n := by
    have hmin : min j' n = j' := Nat.min_eq_left hj'_le
    rw [← hmin, ← List.take_take, htake]
    exact List.take_prefix _ _
  cases hnode : ((state s).node ((accPath s).take j')).witness with
  | none => exact absurd hpref_j' (hs₀_app s hs _ (appointAt_of_actIdx hactIdx hnode))
  | some w' => exact absurd hpref_j' (hs₀_act s hs _ _ _ (actNodeAt_of_actIdx hactIdx hnode))

private theorem joinAnswers_eqOn_rawJoin_of_no_enum {s bound : ℕ} {F : Finset ℕ}
    (hno : ∀ t, s ≤ t → ∀ i' w', enumAt t = some (i', w') →
      i' ∈ F → bound ≤ Nat.pair i' w') :
    Set.EqOn (joinAnswers (state s).entries (Finset.equivBitIndices.symm F))
      (Code.setAnswers (thomasonRawJoin F)) (Set.Iio bound) := by
  intro z hz
  rw [Set.mem_Iio] at hz
  rw [joinAnswers_eq_setAnswers s F, Code.setAnswers_apply, Code.setAnswers_apply]
  congr 1
  have hiff := mem_thomasonRawJoin_iff_testBit_of_no_later (H := F) (s := s) (z := z)
    fun t ht henum hiF ↦ by
      have hle := hno t ht z.unpair.1 z.unpair.2 henum hiF
      rw [Nat.pair_unpair z] at hle
      omega
  by_cases hL : z.unpair.1 ∈ F ∧ (state s).entries.testBit z = true
  · simp [hL, hiff.mp hL]
  · simp [hL, mt hiff.mpr hL]

/-- **Diagonalization requirement (`R_k`).** If `i ∉ F`, then `thomasonDeg {i} ≰ thomasonDeg F`. -/
theorem not_thomasonDeg_singleton_le {i : ℕ} {F : Finset ℕ} (hi : i ∉ F) :
    ¬ thomasonDeg {i} ≤ thomasonDeg F := by
  intro hle
  obtain ⟨c, hc⟩ := exists_code_rawSet_of_thomasonDeg_le hle
  let k := encodeR i F c
  let γ := thomasonTruePath (2 * k + 1)
  have hlenγ : γ.length = 2 * k + 1 := length_thomasonTruePath (2 * k + 1)
  have hdivγ : γ.length / 2 = k := by omega
  have hidxγ : negIdx (γ.length / 2) = i := by rw [hdivγ]; exact negIdx_encodeR i F c
  have hsetγ : Finset.equivBitIndices (negSetCode (γ.length / 2)) = F := by
    rw [hdivγ]; exact negSetCode_encodeR i F c
  have hbitγ : (negSetCode (γ.length / 2)).testBit (negIdx (γ.length / 2)) = false := by
    rw [hidxγ]
    cases hb : (negSetCode (γ.length / 2)).testBit i with
    | false => rfl
    | true =>
      have him : i ∈ Finset.equivBitIndices (negSetCode (γ.length / 2)) := by
        simp [Finset.equivBitIndices_apply, Nat.mem_bitIndices, hb]
      rw [hsetγ] at him; exact absurd him hi
  have hcodeγ : negCode (γ.length / 2) = c := by rw [hdivγ]; exact negCode_encodeR i F c
  have hset_symm : negSetCode (γ.length / 2) = Finset.equivBitIndices.symm F := by
    rw [← hsetγ, Finset.equivBitIndices.symm_apply_apply]
  obtain ⟨s₀, hs₀_init, hs₀_act, hs₀_app⟩ := exists_stabilization_stage (2 * k + 1)
  obtain ⟨s₁, hs₁_vis, hs₁_ge⟩ : ∃ s₁, γ <+: accPath s₁ ∧ s₀ ≤ s₁ := by
    obtain ⟨s₁, hs₁⟩ := ((infinite_visitStages_thomasonTruePath (2 * k + 1)).sdiff
      (Set.finite_Iio s₀)).nonempty
    exact ⟨s₁, hs₁.1, Nat.not_lt.mp hs₁.2⟩
  -- Step 1: If `γ` already acted by `s₁`, no smaller `F`-entry appeared later, so `c` outputs `0`.
  by_cases hacted : ((state s₁).node γ).acted = true
  · obtain ⟨t_act, _ht_act_lt, ⟨i', w', hact⟩, hno_sub⟩ := acted_true_backward hacted
    have hspec := actNodeAt_spec hact
    rw [hspec.2.2.1.trans hidxγ] at hact
    have hno_all : ∀ t, t_act ≤ t → ¬ initialized t γ := fun t ht ↦ by
      by_cases hts₁ : t < s₁
      · exact hno_sub t ht hts₁
      · exact hs₀_init t (hs₁_ge.trans (Nat.not_lt.mp hts₁))
    obtain ⟨d, hd_eval, hd_out⟩ := hspec.2.2.2.2.2.2
    rw [hcodeγ] at hd_eval
    have hd_use : d.use ≤ t_act := Code.evaln_use_le hd_eval
    have hEqOn : Set.EqOn (joinAnswers (state t_act).entries (negSetCode (γ.length / 2)))
        (Code.setAnswers (thomasonRawJoin F)) (Set.Iio d.use) := by
      rw [hset_symm]
      refine joinAnswers_eqOn_rawJoin_of_no_enum fun t ht i₂ w₂ henum hi₂F ↦ ?_
      rcases eq_or_lt_of_le ht with rfl | hgt
      · rw [enumAt_eq_some_iff.mpr ⟨γ, hact⟩] at henum
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj henum)
        exact absurd hi₂F hi
      · obtain ⟨γ₂, hact₂⟩ := enumAt_eq_some_iff.mp henum
        have hw₂ := witness_gt_of_ge hact hact₂ hno_all hgt
        have hpair : w₂ ≤ Nat.pair i₂ w₂ := Nat.right_le_pair i₂ w₂
        omega
    have heval_out : d.output ∈ Code.eval (thomasonRawJoin F).oracle c w' := by
      refine Code.evaln_sound hd_eval fun z hz y hy ↦ ?_
      have hset := hEqOn (Set.mem_Iio.mpr hz)
      rw [hset, Code.setAnswers_apply, Option.some.injEq] at hy
      rw [← hy, Set.oracle_apply]; exact Part.mem_some _
    have hw'_mem : w' ∈ thomasonRawSet i := by
      rw [thomasonRawSet_def]; exact ⟨t_act, enumAt_eq_some_iff.mpr ⟨γ, hact⟩⟩
    have h1 : Code.eval (thomasonRawJoin F).oracle c w' = Part.some 1 := by
      rw [hc, Set.oracle_apply, Set.indicator_of_mem hw'_mem]; rfl
    rw [h1, Part.mem_some_iff, hd_out] at heval_out
    cases heval_out
  -- Step 2: Otherwise `γ` holds a permanent witness `w ∉ thomasonRawSet i`, forcing action.
  · have hacted_false : ((state s₁).node γ).acted = false :=
      Bool.eq_false_of_not_eq_true hacted
    have hw_some : ∃ w, ((state s₁).node γ).witness = some w := by
      cases hw : ((state s₁).node γ).witness with
      | some w => exact ⟨w, rfl⟩
      | none =>
        exact absurd (eligibleOdd_of_default hbitγ hacted_false hw) fun helig ↦
          false_of_eligibleOdd_true_at_stabilized (by omega) hs₁_ge hs₁_vis helig hs₀_act hs₀_app
    obtain ⟨w, hw⟩ := hw_some
    obtain ⟨_, happ_w, hfor_w⟩ := witness_backward hw
    have hw_not_mem : w ∉ thomasonRawSet i := by
      rw [thomasonRawSet_def]
      rintro ⟨t, ht⟩
      obtain ⟨γ'', hact''⟩ := enumAt_eq_some_iff.mp ht
      obtain ⟨_, happ_w'', -⟩ := actNodeAt_interval hact''
      have hγ'' : γ'' = γ := Option.some.inj (happ_w''.symm.trans happ_w)
      subst hγ''
      by_cases hts₁ : t < s₁
      · have htrue := acted_true_forward (fun u _ hu2 ↦ by
          simpa using (hfor_w (u + 1) (by omega) hu2).1) (odd_node_succ_of_actNodeAt hact'').1 hts₁
        rw [htrue] at hacted_false; cases hacted_false
      · exact hs₀_act t (hs₁_ge.trans (Nat.not_lt.mp hts₁)) γ i w hact'' (List.prefix_refl _)
    have h0 : (0 : ℕ) ∈ Code.eval (thomasonRawJoin F).oracle c w := by
      rw [hc]; simp [Set.oracle_apply, hw_not_mem]
    obtain ⟨s_ev, d, hd_out, hd_eval⟩ := exists_evaln_at_stage F h0
    obtain ⟨s₂, hs₂_vis, hs₂_ge⟩ :
        ∃ s₂, γ <+: accPath s₂ ∧ max s₁ s_ev ≤ s₂ := by
      obtain ⟨s₂, hs₂⟩ := ((infinite_visitStages_thomasonTruePath (2 * k + 1)).sdiff
        (Set.finite_Iio (max s₁ s_ev))).nonempty
      exact ⟨s₂, hs₂.1, Nat.not_lt.mp hs₂.2⟩
    have hno_s₁_s₂ : ∀ t, s₁ ≤ t → t < s₂ → ¬ initialized t γ := fun t ht1 _ ↦
      hs₀_init t (hs₁_ge.trans ht1)
    have hno_act_s₁_s₂ : ∀ t, s₁ ≤ t → t < s₂ → ∀ i' w', actNodeAt t ≠ some (γ, i', w') :=
      fun t ht1 _ i' w' hact ↦ hs₀_act t (hs₁_ge.trans ht1) γ i' w' hact (List.prefix_refl _)
    have hw_s₂ := witness_some_forward hno_s₁_s₂ hw (le_trans (le_max_left _ _) hs₂_ge)
    have hact_s₂ := acted_false_forward hno_act_s₁_s₂ hno_s₁_s₂ hacted_false
      (le_trans (le_max_left _ _) hs₂_ge)
    have hd_s₂ := hd_eval s₂ ((le_max_right s₁ s_ev).trans hs₂_ge)
    have helig₂ : eligibleOdd (state s₂) s₂ γ = true :=
      eligibleOdd_of_witness hbitγ hact_s₂ hw_s₂ (hcodeγ ▸ hset_symm ▸ hd_s₂) hd_out
    exact false_of_eligibleOdd_true_at_stabilized (by omega)
      (hs₁_ge.trans ((le_max_left _ _).trans hs₂_ge)) hs₂_vis helig₂ hs₀_act hs₀_app

/-- `thomasonDeg` is an order embedding: `thomasonDeg F ≤ thomasonDeg G ↔ F ⊆ G`. -/
@[simp, grind =] theorem thomasonDeg_le_iff {F G : Finset ℕ} :
    thomasonDeg F ≤ thomasonDeg G ↔ F ⊆ G := by
  refine ⟨fun h i hi ↦ ?_, thomasonDeg_mono⟩
  by_contra hiG
  exact not_thomasonDeg_singleton_le hiG
    ((thomasonDeg_mono (Finset.singleton_subset_iff.mpr hi)).trans h)

/-- Thomason's order embedding `(Finset ℕ) ↪o TuringDegree`. -/
@[expose] noncomputable def thomasonFinsetEmbedding : Finset ℕ ↪o TuringDegree where
  toFun := thomasonDeg
  inj' _ _ h := Finset.Subset.antisymm (thomasonDeg_le_iff.mp h.le) (thomasonDeg_le_iff.mp h.ge)
  map_rel_iff' := thomasonDeg_le_iff

/-- Every singleton image `thomasonDeg {i}` lies strictly above `⊥`. -/
theorem bot_lt_thomasonDeg_singleton (i : ℕ) : ⊥ < thomasonDeg {i} := by
  refine bot_lt_iff_ne_bot.mpr fun h ↦ ?_
  have hle : thomasonDeg {i} ≤ thomasonDeg ∅ := by simpa [thomasonDeg_empty] using h.le
  exact not_thomasonDeg_singleton_le (by simp) hle

/-- Every finite subset degree `thomasonDeg F` lies strictly below `TuringDegree.halting`. -/
theorem thomasonDeg_lt_halting (F : Finset ℕ) : thomasonDeg F < halting := by
  refine lt_of_le_of_ne (isCE_thomasonDeg F).le_halting fun heq ↦ ?_
  let i := F.sup id + 1
  have hiF : i ∉ F := fun him ↦ by
    have hle : i ≤ F.sup id := Finset.le_sup (f := id) him
    omega
  have hle : thomasonDeg {i} ≤ thomasonDeg F :=
    heq ▸ (isCE_thomasonDeg {i}).le_halting
  exact not_thomasonDeg_singleton_le hiF hle

/-! ### Infimum preservation (`M_m` tree agreement and nested-witness preservation) -/

private theorem thomasonRawJoin_turingReducible_thomasonJoin (H : Finset ℕ) :
    (thomasonRawJoin H).oracle ≤ᵀ (Set.thomasonJoin H).oracle := by
  rw [Set.turingReducible_iff_computableIn_indicator]
  have hJ := ((Set.thomasonJoin H).turingReducible_iff_computableIn_indicator
    (Set.thomasonJoin H).oracle).mp (TuringReducible.refl _)
  have hpair : ComputableIn {(Set.thomasonJoin H).oracle}
      (fun z : ℕ ↦ Nat.pair z.unpair.1 (2 * z.unpair.2)) :=
    (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.unpair))).computableIn
  refine (Primrec.nat_mul.computableIn.comp
    (ComputableIn.pair (computableIn_finset_indicator _ H) (hJ.comp hpair))).of_eq fun z ↦ ?_
  have hiff : z ∈ thomasonRawJoin H ↔
      z.unpair.1 ∈ H ∧ Nat.pair z.unpair.1 (2 * z.unpair.2) ∈ Set.thomasonJoin H := by
    simp only [thomasonRawJoin, Set.mem_thomasonJoin, Nat.unpair_pair,
      Set.thomasonSet_def, thomasonRawSet_def, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, t, ht⟩ ↦ ⟨h1, h1, Or.inl ⟨z.unpair.2, ⟨t, ht⟩, rfl⟩⟩, ?_⟩
    rintro ⟨h1, -, ⟨w, hw, hw2⟩ | ⟨_, hk⟩⟩
    · obtain rfl : w = z.unpair.2 := by omega
      exact ⟨h1, hw⟩
    · omega
  by_cases h1 : z.unpair.1 ∈ H <;> by_cases hz : z ∈ thomasonRawJoin H
  · simp [h1, hz, (hiff.mp hz).2]
  · simp [h1, hz, show Nat.pair z.unpair.1 (2 * z.unpair.2) ∉ Set.thomasonJoin H from
      fun hp ↦ hz (hiff.mpr ⟨h1, hp⟩)]
  · exact absurd (hiff.mp hz).1 h1
  · simp [h1, hz]

private theorem exists_code_pair_of_le_thomasonDeg {h : ℕ → ℕ} {F G : Finset ℕ}
    (hF : ofFun h ≤ thomasonDeg F) (hG : ofFun h ≤ thomasonDeg G) :
    ∃ c₁ c₂ : Code, Code.eval (thomasonRawJoin F).oracle c₁ = (h : ℕ →. ℕ) ∧
      Code.eval (thomasonRawJoin G).oracle c₂ = (h : ℕ →. ℕ) := by
  rw [thomasonDeg_def, ofFun_eq_ofPFun_coe, ofSet_eq_ofPFun_oracle, ofPFun_le_ofPFun_iff] at hF hG
  obtain ⟨c₁, hc₁⟩ := Code.turingReducible_iff_exists_code.mp
    (hF.trans (thomasonJoin_turingReducible_thomasonRawJoin F))
  obtain ⟨c₂, hc₂⟩ := Code.turingReducible_iff_exists_code.mp
    (hG.trans (thomasonJoin_turingReducible_thomasonRawJoin G))
  exact ⟨c₁, c₂, hc₁, hc₂⟩

private theorem thomasonTruePath_even_false {h : ℕ → ℕ} {F G : Finset ℕ} {c₁ c₂ : Code}
    (hc₁ : Code.eval (thomasonRawJoin F).oracle c₁ = (h : ℕ →. ℕ))
    (hc₂ : Code.eval (thomasonRawJoin G).oracle c₂ = (h : ℕ →. ℕ)) :
    {s : ℕ | thomasonTruePath (2 * encodeM F G c₁ c₂) ++ [false] <+: accPath s}.Infinite ∧
      thomasonTruePath (2 * encodeM F G c₁ c₂ + 1) =
        thomasonTruePath (2 * encodeM F G c₁ c₂) ++ [false] := by
  let m := encodeM F G c₁ c₂; let α := thomasonTruePath (2 * m)
  have hlenα : α.length = 2 * m := length_thomasonTruePath (2 * m)
  have hinf : {s : ℕ | α ++ [false] <+: accPath s}.Infinite := by
    by_contra hfin
    have hfin' : {s : ℕ | α ++ [false] <+: accPath s}.Finite := Set.not_infinite.mp hfin
    obtain ⟨s₀_st, hs₀_init, -, -⟩ := exists_stabilization_stage (2 * m)
    let s₀ := max s₀_st (hfin'.toFinset.sup id + 1)
    have hno_vis : ∀ t ≥ s₀, ¬ (α ++ [false] <+: accPath t) := fun t ht hvis ↦ by
      have hle : t ≤ hfin'.toFinset.sup id := Finset.le_sup (f := id) (hfin'.mem_toFinset.mpr hvis)
      omega
    have hconst : ∀ t ≥ s₀, ((state t).node α).record = ((state s₀).node α).record := by
      intro t ht; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← Nat.add_assoc, record_succ_of_not_visit_even (by simp [hlenα])
          (hno_vis _ (by omega)) (hs₀_init _ (by omega))]
        exact ih (by omega)
    let R := ((state s₀).node α).record
    have hagree : ∀ x ≤ R, ∃ sx d₁ d₂, d₁.output = h x ∧ d₂.output = h x ∧
        ∀ s ≥ sx, Code.evaln (joinAnswers (state s).entries (reqFCode m)) s c₁ x = some d₁ ∧
          Code.evaln (joinAnswers (state s).entries (reqGCode m)) s c₂ x = some d₂ := by
      intro x _
      obtain ⟨s₁, d₁, hd₁, he₁⟩ := exists_evaln_at_stage F (x := x) (v := h x)
        (by rw [hc₁]; exact Part.mem_some _)
      obtain ⟨s₂, d₂, hd₂, he₂⟩ := exists_evaln_at_stage G (x := x) (v := h x)
        (by rw [hc₂]; exact Part.mem_some _)
      refine ⟨max s₁ s₂, d₁, d₂, hd₁, hd₂, fun s hs ↦ ?_⟩
      have hF : reqFCode m = Finset.equivBitIndices.symm F := by
        rw [← reqFCode_encodeM F G c₁ c₂, Finset.equivBitIndices.symm_apply_apply]
      have hG : reqGCode m = Finset.equivBitIndices.symm G := by
        rw [← reqGCode_encodeM F G c₁ c₂, Finset.equivBitIndices.symm_apply_apply]
      rw [hF, hG]
      exact ⟨he₁ s ((le_max_left _ _).trans hs), he₂ s ((le_max_right _ _).trans hs)⟩
    classical
    choose sx d₁ d₂ hd₁ hd₂ hev using hagree
    let M := max s₀ (max (R + 1) (max (2 * m + 1) ((Finset.range (R + 1)).attach.sup fun x ↦
      sx x.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp x.2)))))
    obtain ⟨s₁, hs₁_vis, hs₁_ge⟩ : ∃ s₁, α <+: accPath s₁ ∧ M ≤ s₁ := by
      obtain ⟨s₁, hs₁⟩ := ((infinite_visitStages_thomasonTruePath (2 * m)).sdiff
        (Set.finite_Iio M)).nonempty
      exact ⟨s₁, hs₁.1, Nat.not_lt.mp hs₁.2⟩
    have hlen_le : R + 1 ≤ lengthAgree (state s₁).entries m s₁ := by
      refine le_lengthAgree_of_forall (by omega) fun x hx ↦ ?_
      have hxR : x ≤ R := Nat.lt_succ_iff.mp hx
      have hsx : sx x hxR ≤ s₁ := le_trans (Finset.le_sup (f :=
        fun y : {y // y ∈ Finset.range (R + 1)} ↦
          sx y.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp y.2)))
        (Finset.mem_attach _ ⟨x, Finset.mem_range.mpr hx⟩)) (by omega)
      obtain ⟨he₁, he₂⟩ := hev x hxR s₁ hsx
      rw [agreeBoth_true_iff, reqCode1_encodeM, reqCode2_encodeM]
      exact ⟨d₁ x hxR, d₂ x hxR, he₁, he₂, (hd₁ x hxR).trans (hd₂ x hxR).symm⟩
    have hout : stageOutcome s₁ α = false := by
      rw [stageOutcome_even (by omega), show α.length / 2 = m by omega, hconst s₁ (by omega)]
      simp only [decide_eq_false_iff_not, not_le]
      exact Nat.lt_of_succ_le hlen_le
    exact hno_vis s₁ (by omega) (by
      rw [accPath_def] at hs₁_vis ⊢
      rw [← mem_visitStages_iff]
      exact mem_visitStages_append_singleton_iff.mpr ⟨mem_visitStages_iff.mpr hs₁_vis,
        by omega, hout⟩)
  refine ⟨hinf, ?_⟩
  have htp : truePath stageOutcome (2 * m) = false := by
    by_contra htrue
    have hbt := Bool.eq_true_of_not_eq_false htrue
    have hfin := ((isTruePath_iff_forall_succ.mp (isTruePath_truePath stageOutcome)) (2 * m)).2
    exact hinf (hfin.subset fun s hs ↦ Set.mem_iUnion₂.mpr ⟨false, by simp [hbt], by
      rw [mem_visitStages_iff, ← accPath_def, ← thomasonTruePath_def]; exact hs⟩)
  rw [thomasonTruePath_succ (2 * m), htp]

private theorem negIdx_le_of_actNodeAt {t : ℕ} {γ : List Bool} {i w : ℕ}
    (hact : actNodeAt t = some (γ, i, w)) : i ≤ w := by
  have hi := (actNodeAt_spec hact).2.2.1
  have hle : γ.length ≤ w := by
    have := (appointAt_spec (actNodeAt_interval hact).2.1).1.length_le
    rwa [length_accPath] at this
  have hu := negIdx_le (γ.length / 2)
  omega

private theorem natPair_lt_sq {a b u : ℕ} (ha : a < u) (hb : b < u) : Nat.pair a b < u * u := by
  unfold Nat.pair; split_ifs with hlt
  · have h1 : b * b + a < (b + 1) * (b + 1) := by rw [Nat.add_mul, Nat.mul_add]; omega
    exact h1.trans_le (Nat.mul_le_mul hb hb)
  · have h1 : a * a + a + b < (a + 1) * (a + 1) := by rw [Nat.add_mul, Nat.mul_add]; omega
    exact h1.trans_le (Nat.mul_le_mul ha ha)

private theorem isStrictSuffix_of_lt_of_gt {m s₀ s t : ℕ} {γ : List Bool} {i w : ℕ}
    (hβ : thomasonTruePath (2 * m + 1) = thomasonTruePath (2 * m) ++ [false])
    (hs₀_init : ∀ u ≥ s₀, ¬ initialized u (thomasonTruePath (2 * m + 1)))
    (hs₀_act : ∀ u ≥ s₀, ∀ γ' i' w', actNodeAt u = some (γ', i', w') →
      ¬ (γ' <+: thomasonTruePath (2 * m + 1)))
    (hs : s₀ ≤ s) (hvis : thomasonTruePath (2 * m + 1) <+: accPath s)
    (ht : s < t) (hw : w < s) (hact : actNodeAt t = some (γ, i, w)) :
    thomasonTruePath (2 * m) ++ [false] <+: γ ∧ γ ≠ thomasonTruePath (2 * m) ++ [false] := by
  let β := thomasonTruePath (2 * m + 1)
  rcases eq_or_isPrefix_or_strictLeftOf β γ with rfl | ⟨hP, hne⟩ | ⟨hP, -⟩ | hL | hL
  · exact absurd (List.prefix_refl _) (hs₀_act t (hs.trans ht.le) β i w hact)
  · exact ⟨hβ ▸ hP, hβ ▸ hne.symm⟩
  · exact absurd hP (hs₀_act t (hs.trans ht.le) γ i w hact)
  · have hinit : initialized s γ :=
      (initialized_iff s γ).mpr (Or.inl (hL.of_isPrefix hvis (List.prefix_refl _)))
    have hno := ((actNodeAt_interval hact).2.2 (s + 1) (Nat.lt_succ_of_lt hw) ht).1
    rw [Nat.add_sub_cancel] at hno
    exact absurd hinit hno
  · exact absurd ((initialized_iff _ _).mpr (Or.inl
      (hL.of_isPrefix (actNodeAt_spec hact).1 (List.prefix_refl _)))) (hs₀_init t (hs.trans ht.le))

private theorem evaln_joinAnswers_survives {H : Finset ℕ} {c : Code} {x u k v : ℕ}
    {d : Code.Halt} (h1 : Code.evaln (joinAnswers (state u).entries
      (Finset.equivBitIndices.symm H)) k c x = some d)
    (huv : u ≤ v) (hkv : k ≤ v)
    (hno : ∀ t, u ≤ t → t < v → ∀ i w, enumAt t = some (i, w) → i ∈ H → d.use ≤ Nat.pair i w) :
    Code.evaln (joinAnswers (state v).entries (Finset.equivBitIndices.symm H)) v c x = some d := by
  refine Code.evaln_mono hkv (Code.evaln_eq_some_of_eqOn h1 fun z hz ↦ ?_)
  rw [joinAnswers_eq_setAnswers u H, joinAnswers_eq_setAnswers v H]
  have hiff : (z.unpair.1 ∈ H ∧ (state u).entries.testBit z = true) ↔
      (z.unpair.1 ∈ H ∧ (state v).entries.testBit z = true) := by
    refine and_congr_right fun hzH ↦ ⟨fun hb ↦ entries_testBit_mono huv hb, fun hb ↦ ?_⟩
    rw [← Nat.pair_unpair z] at hb ⊢
    obtain ⟨t, htv, henum⟩ := entries_testBit_iff_enum.mp hb
    refine entries_testBit_iff_enum.mpr ⟨t, ?_, henum⟩
    by_contra htu
    have hle := hno t (Nat.not_lt.mp htu) htv z.unpair.1 z.unpair.2 henum hzH
    rw [Nat.pair_unpair z] at hle; exact absurd (Set.mem_Iio.mp hz) (not_lt_of_ge hle)
  by_cases hL : z.unpair.1 ∈ H ∧ (state u).entries.testBit z = true
  · simp [hL, hiff.mp hL]
  · simp [hL, mt hiff.mpr hL]

private theorem evaln_sound_of_no_later_enum {h : ℕ → ℕ} {H : Finset ℕ} {c : Code} {x u k : ℕ}
    {d : Code.Halt} (hc : Code.eval (thomasonRawJoin H).oracle c = (h : ℕ →. ℕ))
    (h1 : Code.evaln (joinAnswers (state u).entries (Finset.equivBitIndices.symm H)) k c x = some d)
    (hno : ∀ t, u ≤ t → ∀ i w, enumAt t = some (i, w) → i ∈ H → d.use ≤ Nat.pair i w) :
    d.output = h x := by
  have heval : d.output ∈ Code.eval (thomasonRawJoin H).oracle c x := by
    refine Code.evaln_sound h1 fun z hz y hy ↦ ?_
    rw [joinAnswers_eq_setAnswers u H, Code.setAnswers_apply, Option.some.injEq] at hy
    have hiff := mem_thomasonRawJoin_iff_testBit_of_no_later (H := H) (s := u) (z := z)
      fun t ht henum hiH ↦ by
        have hle := hno t ht z.unpair.1 z.unpair.2 henum hiH
        rw [Nat.pair_unpair z] at hle
        exact absurd (Set.mem_Iio.mp hz) (not_lt_of_ge hle)
    by_cases hL : z.unpair.1 ∈ H ∧ (state u).entries.testBit z = true
    · rw [Set.indicator_of_mem hL] at hy; change 1 = y at hy
      rw [← hy, Set.oracle_apply, Set.indicator_of_mem (hiff.mp hL), Part.mem_some_iff]; rfl
    · rw [Set.indicator_of_notMem hL] at hy
      rw [← hy, Set.oracle_apply, Set.indicator_of_notMem (mt hiff.mpr hL), Part.mem_some_iff]
  rw [hc] at heval; exact Part.mem_some_iff.mp heval

private theorem joinAnswers_next_of_not_mem {H : Finset ℕ} {t i w : ℕ}
    (he : enumAt t = some (i, w)) (hi : i ∉ H) :
    ∀ z, joinAnswers (state (t + 1)).entries (Finset.equivBitIndices.symm H) z =
      joinAnswers (state t).entries (Finset.equivBitIndices.symm H) z := by
  intro z
  simp only [joinAnswers_eq_setAnswers, Code.setAnswers_apply, Set.indicator_apply,
    Set.mem_ofPred_eq]
  by_cases hz : z.unpair.1 ∈ H
  · by_cases hb : (state (t + 1)).entries.testBit z = (state t).entries.testBit z
    · simp [hz, hb]
    · exfalso; obtain ⟨i', w', he', hp⟩ := entries_testBit_succ_ne hb
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans he'))
      rw [hp, Nat.unpair_pair] at hz; exact hi hz
  · simp [hz]

private theorem agreeBoth_at_act_of_visit {m s₀ s t u x : ℕ} {γ : List Bool} {i w : ℕ}
    (hβ : thomasonTruePath (2 * m + 1) = thomasonTruePath (2 * m) ++ [false])
    (hs₀_init : ∀ t ≥ s₀, ¬ initialized t (thomasonTruePath (2 * m + 1)))
    (hs₀_act : ∀ t ≥ s₀, ∀ γ i w, actNodeAt t = some (γ, i, w) →
      ¬ (γ <+: thomasonTruePath (2 * m + 1)))
    (hs : s₀ ≤ s) (hvis : thomasonTruePath (2 * m + 1) <+: accPath s)
    (hx : x < lengthAgree (state s).entries m s) (ht : s < t) (hw : w < u) (hus : u ≤ s)
    (hact : actNodeAt t = some (γ, i, w)) :
    agreeBoth (state t).entries m t x = true := by
  have hlenα : (thomasonTruePath (2 * m)).length = 2 * m := length_thomasonTruePath (2 * m)
  obtain ⟨hsub, -⟩ := isStrictSuffix_of_lt_of_gt hβ hs₀_init hs₀_act hs hvis ht
    (hw.trans_le hus) hact
  have hacc_t : thomasonTruePath (2 * m) ++ [false] <+: accPath t :=
    hsub.trans (actNodeAt_spec hact).1
  have hout := stageOutcome_of_append_singleton_isPrefix hacc_t
  rw [stageOutcome_even (by omega), show (thomasonTruePath (2 * m)).length / 2 = m by omega] at hout
  simp only [decide_eq_false_iff_not, not_le] at hout
  have hno_α : ∀ a, s ≤ a → a < t → ¬ initialized a (thomasonTruePath (2 * m)) := fun a ha _ hi ↦
    hs₀_init a (hs.trans ha) (initialized_mono_isPrefix
      (hβ ▸ List.prefix_append _ [false]) hi)
  have hrec := record_ge_of_visit (by omega) (hβ ▸ hvis) ht hno_α
  rw [show (thomasonTruePath (2 * m)).length / 2 = m by omega] at hrec
  exact agreeBoth_of_lt_lengthAgree ((hx.trans_le hrec).trans hout)

private theorem survive_from_act {h : ℕ → ℕ} {F G : Finset ℕ} {c₁ c₂ : Code} {m s₀ s u x v : ℕ}
    (hc₁ : Code.eval (thomasonRawJoin F).oracle c₁ = (h : ℕ →. ℕ))
    (hc₂ : Code.eval (thomasonRawJoin G).oracle c₂ = (h : ℕ →. ℕ))
    (hβ : thomasonTruePath (2 * m + 1) = thomasonTruePath (2 * m) ++ [false])
    (hs₀_init : ∀ t ≥ s₀, ¬ initialized t (thomasonTruePath (2 * m + 1)))
    (hs₀_act : ∀ t ≥ s₀, ∀ γ i w, actNodeAt t = some (γ, i, w) →
      ¬ (γ <+: thomasonTruePath (2 * m + 1)))
    (hs : s₀ ≤ s) (hvis : thomasonTruePath (2 * m + 1) <+: accPath s)
    (hx : x < lengthAgree (state s).entries m s) (hus : u ≤ s)
    (hF : reqFCode m = Finset.equivBitIndices.symm F)
    (hG : reqGCode m = Finset.equivBitIndices.symm G)
    (hcF : reqCode1 m = c₁) (hcG : reqCode2 m = c₂)
    (hno_inter : ∀ t ≥ s, ∀ i w, enumAt t = some (i, w) → i ∈ F ∩ G → u * u ≤ Nat.pair i w)
    (side : Bool) (w_p t_p : ℕ) (hw_p : w_p < u) (ht_p : s ≤ t_p)
    (γ_p : List Bool) (i_p : ℕ) (hact_p : actNodeAt t_p = some (γ_p, i_p, w_p))
    (dp : Code.Halt) (hdp_out : dp.output = v)
    (hdp_eval : Code.evaln (joinAnswers (state (t_p + 1)).entries
      (Finset.equivBitIndices.symm (if side then F else G))) t_p
      (if side then c₁ else c₂) x = some dp) : v = h x := by
  classical
  revert hw_p
  induction w_p using Nat.strong_induction_on generalizing side t_p γ_p i_p dp with
  | _ w_p ih =>
    intro hw_p
    by_cases hclear : ∃ t, t_p < t ∧ ∃ γ_n i_n w_n,
        actNodeAt t = some (γ_n, i_n, w_n) ∧ i_n ∈ (if side then F else G) ∧
          Nat.pair i_n w_n < dp.use
    · let t_n := Nat.find hclear
      obtain ⟨htn_gt, γ_n, i_n, w_n, hact_n, hin_side, hpair_lt⟩ := Nat.find_spec hclear
      have hsurv := evaln_joinAnswers_survives hdp_eval (Nat.succ_le_of_lt htn_gt) htn_gt.le
        fun t ht1 ht2 i' w' he hi' ↦ by
          by_contra hlt
          obtain ⟨γ', hact'⟩ := enumAt_eq_some_iff.mp he
          exact Nat.find_min hclear ht2
            ⟨by omega, γ', i', w', hact', hi', Nat.lt_of_not_ge hlt⟩
      have hdp_use : dp.use ≤ t_p := Code.evaln_use_le hdp_eval
      have hw_n_le : w_n ≤ t_p := ((Nat.right_le_pair i_n w_n).trans hpair_lt.le).trans hdp_use
      have hw_n_lt : w_n < w_p := witness_lt_of_witness_le hact_p hact_n htn_gt hw_n_le
      have hw_n_u : w_n < u := hw_n_lt.trans hw_p
      have hi_n_u : i_n < u := (negIdx_le_of_actNodeAt hact_n).trans_lt hw_n_u
      have hnot_other : i_n ∉ (if !side then F else G) := fun hi_o ↦ by
        have hfg : i_n ∈ F ∩ G := by cases side <;> simp_all
        have hge := hno_inter t_n (ht_p.trans htn_gt.le) i_n w_n
          (enumAt_eq_some_iff.mpr ⟨γ_n, hact_n⟩) hfg
        exact absurd (natPair_lt_sq hi_n_u hw_n_u) (not_lt_of_ge hge)
      have hag := agreeBoth_at_act_of_visit hβ hs₀_init hs₀_act hs hvis hx
        (ht_p.trans_lt htn_gt) hw_n_u hus hact_n
      obtain ⟨dF, dG, hdF, hdG, hd_eq⟩ := agreeBoth_true_iff.mp hag
      rw [hF, hcF] at hdF; rw [hG, hcG] at hdG
      have hd_other : ∃ d_o : Code.Halt, d_o.output = v ∧
          Code.evaln (joinAnswers (state t_n).entries
            (Finset.equivBitIndices.symm (if !side then F else G))) t_n
            (if !side then c₁ else c₂) x = some d_o := by
        cases side
        · obtain rfl := Code.evaln_unique hdG hsurv; exact ⟨dF, hdp_out ▸ hd_eq, hdF⟩
        · obtain rfl := Code.evaln_unique hdF hsurv; exact ⟨dG, hdp_out ▸ hd_eq.symm, hdG⟩
      obtain ⟨d_o, hdo_out, hdo_eval⟩ := hd_other
      have hdo_next := Code.evaln_eq_some_of_eqOn hdo_eval fun z _ ↦
        (joinAnswers_next_of_not_mem (enumAt_eq_some_iff.mpr ⟨γ_n, hact_n⟩) hnot_other z).symm
      exact ih w_n hw_n_lt (!side) t_n (ht_p.trans htn_gt.le) γ_n i_n hact_n
        d_o hdo_out hdo_next hw_n_u
    · push Not at hclear
      rw [← hdp_out]
      have hno_later : ∀ t, t_p + 1 ≤ t → ∀ i w, enumAt t = some (i, w) →
          i ∈ (if side then F else G) → dp.use ≤ Nat.pair i w := fun t ht i w he hi ↦ by
        obtain ⟨γ', hact'⟩ := enumAt_eq_some_iff.mp he
        exact hclear t ht γ' i w hact' hi
      cases side
      · exact evaln_sound_of_no_later_enum hc₂ hdp_eval hno_later
      · exact evaln_sound_of_no_later_enum hc₁ hdp_eval hno_later

section InfimumSearch

private noncomputable def stageEval (F : Finset ℕ) (c : Code) (p : ℕ × ℕ) : Option Code.Halt :=
  Code.evaln (joinAnswers (state p.2).entries (Finset.equivBitIndices.symm F)) p.2 c p.1

private noncomputable def stageUseBound (F G : Finset ℕ) (c₁ c₂ : Code) (p : ℕ × ℕ) : ℕ :=
  max (((stageEval F c₁ p).map Code.Halt.use).getD 0)
    (((stageEval G c₂ p).map Code.Halt.use).getD 0)

private noncomputable def infBaseCond (F G : Finset ℕ) (c₁ c₂ : Code) (m s₀ : ℕ)
    (β : List Bool) (p : ℕ × ℕ) : Bool :=
  decide (s₀ ≤ p.2) && decide (p.1 < p.2) && decide (2 * m + 1 ≤ p.2) &&
    decide ((accPath p.2).take (2 * m + 1) = β) &&
    decide (p.1 < lengthAgree (state p.2).entries m p.2) &&
    (stageEval F c₁ p).isSome && (stageEval G c₂ p).isSome

private noncomputable def infBitOk (F G : Finset ℕ) (s z : ℕ) : Bool := by
  classical
  exact if z.unpair.1 ∈ F ∩ G then
    ((state s).entries.testBit z == decide ((thomasonRawJoin (F ∩ G)).indicator 1 z = 1))
  else true

private noncomputable def infAllBitOk (F G : Finset ℕ) (q : ℕ × ℕ) : Bool :=
  Nat.rec true (fun k acc ↦ acc && infBitOk F G q.1 k) q.2

private noncomputable def infSearchCond (F G : Finset ℕ) (c₁ c₂ : Code) (m s₀ : ℕ)
    (β : List Bool) (p : ℕ × ℕ) : Bool :=
  infBaseCond F G c₁ c₂ m s₀ β p && infAllBitOk F G (p.2, stageUseBound F G c₁ c₂ p ^ 2)

private theorem infAllBitOk_iff (F G : Finset ℕ) (s n : ℕ) :
    infAllBitOk F G (s, n) = true ↔ ∀ z < n, infBitOk F G s z = true := by
  induction n with
  | zero => simp [infAllBitOk]
  | succ n ih =>
    simp only [infAllBitOk, Bool.and_eq_true] at ih ⊢
    exact ⟨fun ⟨h1, h2⟩ z hz ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hz' | rfl
      · exact ih.mp h1 z hz'
      · exact h2,
      fun H ↦ ⟨ih.mpr fun z hz ↦ H z (Nat.lt_succ_of_lt hz), H n (Nat.lt_succ_self n)⟩⟩

private theorem exists_infSearchCond {h : ℕ → ℕ} {F G : Finset ℕ} {c₁ c₂ : Code}
    (hc₁ : Code.eval (thomasonRawJoin F).oracle c₁ = (h : ℕ →. ℕ))
    (hc₂ : Code.eval (thomasonRawJoin G).oracle c₂ = (h : ℕ →. ℕ))
    (m s₀ : ℕ) (hinf : {s : ℕ | thomasonTruePath (2 * m) ++ [false] <+: accPath s}.Infinite)
    (hβ : thomasonTruePath (2 * m + 1) = thomasonTruePath (2 * m) ++ [false])
    (hF_symm : reqFCode m = Finset.equivBitIndices.symm F)
    (hG_symm : reqGCode m = Finset.equivBitIndices.symm G)
    (hcF : reqCode1 m = c₁) (hcG : reqCode2 m = c₂) (x : ℕ) :
    ∃ s, infSearchCond F G c₁ c₂ m s₀ (thomasonTruePath (2 * m + 1)) (x, s) = true := by
  classical
  have hy : ∀ y ≤ x, ∃ sy d₁ d₂, d₁.output = h y ∧ d₂.output = h y ∧
      ∀ s ≥ sy, stageEval F c₁ (y, s) = some d₁ ∧ stageEval G c₂ (y, s) = some d₂ := by
    intro y _
    obtain ⟨s₁, d₁, hd₁, he₁⟩ := exists_evaln_at_stage F (x := y) (v := h y)
      (by rw [hc₁]; exact Part.mem_some _)
    obtain ⟨s₂, d₂, hd₂, he₂⟩ := exists_evaln_at_stage G (x := y) (v := h y)
      (by rw [hc₂]; exact Part.mem_some _)
    exact ⟨max s₁ s₂, d₁, d₂, hd₁, hd₂, fun s hs ↦
      ⟨he₁ s ((le_max_left _ _).trans hs), he₂ s ((le_max_right _ _).trans hs)⟩⟩
  choose sy d₁ d₂ hd₁ hd₂ hev using hy
  let s_ev := (Finset.range (x + 1)).attach.sup fun y ↦
    sy y.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp y.2))
  let ux := max (d₁ x le_rfl).use (d₂ x le_rfl).use
  let S : Finset ℕ := (Finset.range (ux * ux)).filter fun z ↦ z ∈ thomasonRawJoin (F ∩ G)
  have hS : ∀ z ∈ S, ∃ t, enumAt t = some (z.unpair.1, z.unpair.2) := fun z hz ↦
    (mem_thomasonRawJoin_iff_enum.mp (Finset.mem_filter.mp hz).2).2
  choose tf htf using hS
  let s_ent := S.attach.sup fun z ↦ tf z.1 z.2 + 1
  let M := max s₀ (max (x + 1) (max (2 * m + 1) (max s_ev s_ent)))
  obtain ⟨s, hs⟩ := (hinf.sdiff (Set.finite_Iio M)).nonempty
  have hs_vis : thomasonTruePath (2 * m + 1) <+: accPath s := by
    rw [hβ]; exact hs.1
  have hs_ge : M ≤ s := Nat.not_lt.mp hs.2
  have hs_ev_le : s_ev ≤ s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs_ge)))
  have hs_ev : ∀ y (hyx : y ≤ x), stageEval F c₁ (y, s) = some (d₁ y hyx) ∧
      stageEval G c₂ (y, s) = some (d₂ y hyx) := fun y hyx ↦
    hev y hyx s (le_trans (Finset.le_sup (f := fun z : {z // z ∈ Finset.range (x + 1)} ↦
      sy z.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp z.2)))
      (Finset.mem_attach _ ⟨y, Finset.mem_range.mpr (Nat.lt_succ_of_le hyx)⟩)) hs_ev_le)
  have hlen_lt : x < lengthAgree (state s).entries m s := by
    refine Nat.lt_of_succ_le (le_lengthAgree_of_forall (by omega) fun y hyy ↦ ?_)
    obtain ⟨he₁, he₂⟩ := hs_ev y (Nat.lt_succ_iff.mp hyy)
    rw [agreeBoth_true_iff, hF_symm, hG_symm, hcF, hcG]
    exact ⟨d₁ y _, d₂ y _, he₁, he₂, (hd₁ y _).trans (hd₂ y _).symm⟩
  have hbase : infBaseCond F G c₁ c₂ m s₀ (thomasonTruePath (2 * m + 1)) (x, s) = true := by
    have htake : (accPath s).take (2 * m + 1) = thomasonTruePath (2 * m + 1) := by
      rcases hs_vis with ⟨ξ, hξ⟩
      have hlenβ : (thomasonTruePath (2 * m + 1)).length = 2 * m + 1 :=
        length_thomasonTruePath (2 * m + 1)
      simpa [hlenβ, List.take_append_of_le_length] using
        (congrArg (List.take (2 * m + 1)) hξ).symm
    obtain ⟨he₁, he₂⟩ := hs_ev x le_rfl
    simp [infBaseCond, show s₀ ≤ s by omega, show x < s by omega, show 2 * m < s by omega,
      htake, hlen_lt, he₁, he₂]
  have huFn : stageUseBound F G c₁ c₂ (x, s) = ux := by
    obtain ⟨he₁, he₂⟩ := hs_ev x le_rfl; simp [stageUseBound, ux, he₁, he₂]
  have hall : infAllBitOk F G (s, stageUseBound F G c₁ c₂ (x, s) ^ 2) = true := by
    rw [sq, huFn, infAllBitOk_iff]; intro z hz
    dsimp only [infBitOk]; split_ifs with hzFG
    · by_cases hmem : z ∈ thomasonRawJoin (F ∩ G)
      · have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz, hmem⟩
        have hle : tf z hzS + 1 ≤ s_ent := Finset.le_sup (f := fun a : {b // b ∈ S} ↦
          tf a.1 a.2 + 1) (Finset.mem_attach S ⟨z, hzS⟩)
        have hbit : (state s).entries.testBit z = true := by
          rw [← Nat.pair_unpair z]
          exact entries_testBit_iff_enum.mpr ⟨tf z hzS, by omega, htf z hzS⟩
        simp [hbit, hmem]
      · have hbit : (state s).entries.testBit z = false :=
          Bool.eq_false_of_not_eq_true fun ht ↦ by
            rw [← Nat.pair_unpair z, entries_testBit_iff_enum] at ht
            obtain ⟨t, -, henum⟩ := ht
            exact hmem (mem_thomasonRawJoin_iff_enum.mpr ⟨hzFG, t, henum⟩)
        simp [hbit, hmem]
    · rfl
  exact ⟨s, by simp [infSearchCond, hbase, hall]⟩

private theorem infSearchCond_correct {h : ℕ → ℕ} {F G : Finset ℕ} {c₁ c₂ : Code}
    (hc₁ : Code.eval (thomasonRawJoin F).oracle c₁ = (h : ℕ →. ℕ))
    (hc₂ : Code.eval (thomasonRawJoin G).oracle c₂ = (h : ℕ →. ℕ))
    (m s₀ : ℕ) (hβ : thomasonTruePath (2 * m + 1) = thomasonTruePath (2 * m) ++ [false])
    (hs₀_init : ∀ t ≥ s₀, ¬ initialized t (thomasonTruePath (2 * m + 1)))
    (hs₀_act : ∀ t ≥ s₀, ∀ γ i w, actNodeAt t = some (γ, i, w) →
      ¬ (γ <+: thomasonTruePath (2 * m + 1)))
    (hF_symm : reqFCode m = Finset.equivBitIndices.symm F)
    (hG_symm : reqGCode m = Finset.equivBitIndices.symm G)
    (hcF : reqCode1 m = c₁) (hcG : reqCode2 m = c₂) (x s : ℕ)
    (hsc : infSearchCond F G c₁ c₂ m s₀ (thomasonTruePath (2 * m + 1)) (x, s) = true) :
    (((stageEval F c₁ (x, s)).map Code.Halt.output).getD 0) = h x := by
  classical
  simp only [infSearchCond, Bool.and_eq_true] at hsc
  rcases hsc with ⟨hbase, hall⟩
  simp only [infBaseCond, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hbase
  rcases hbase with ⟨⟨⟨⟨⟨⟨hs₀s, _⟩, _⟩, htake⟩, hx_ag⟩, d₁, hd₁⟩, d₂, hd₂⟩
  have hvis : thomasonTruePath (2 * m + 1) <+: accPath s := by
    rw [← htake]; exact List.take_prefix _ _
  let u := max d₁.use d₂.use
  have huFn : stageUseBound F G c₁ c₂ (x, s) = u := by simp [stageUseBound, u, hd₁, hd₂]
  have hu_le_s : u ≤ s := max_le (Code.evaln_use_le hd₁) (Code.evaln_use_le hd₂)
  have hno_inter : ∀ t ≥ s, ∀ i w, enumAt t = some (i, w) → i ∈ F ∩ G → u * u ≤ Nat.pair i w := by
    intro t ht i w henum hiFG
    by_contra hlt
    have hbitOk := (infAllBitOk_iff F G s (u * u)).mp (by simpa [huFn, sq] using hall)
      (Nat.pair i w) (Nat.lt_of_not_ge hlt)
    dsimp only [infBitOk] at hbitOk
    rw [Nat.unpair_pair] at hbitOk
    have hmem : Nat.pair i w ∈ thomasonRawJoin (F ∩ G) := by
      rw [mem_thomasonRawJoin_iff_enum, Nat.unpair_pair]
      exact ⟨hiFG, t, henum⟩
    have htest : (state s).entries.testBit (Nat.pair i w) = false :=
      Bool.eq_false_of_not_eq_true fun htrue ↦ by
        obtain ⟨t', ht', henum'⟩ := entries_testBit_iff_enum.mp htrue
        exact absurd (enumAt_injective_witness henum henum').1 (by omega)
    simp [hiFG, htest, hmem] at hbitOk
  by_cases hclear : ∃ t ≥ s, ∃ γ₀ i₀ w₀,
      actNodeAt t = some (γ₀, i₀, w₀) ∧ i₀ ∈ F ∧ Nat.pair i₀ w₀ < d₁.use
  · let t₀ := Nat.find hclear
    obtain ⟨ht₀_ge, γ₀, i₀, w₀, hact₀, hi₀F, hpair₀⟩ := Nat.find_spec hclear
    have hsurv₁ := evaln_joinAnswers_survives hd₁ ht₀_ge ht₀_ge fun t ht1 ht2 i' w' he hi' ↦ by
      by_contra hlt; obtain ⟨γ', hact'⟩ := enumAt_eq_some_iff.mp he
      exact Nat.find_min hclear ht2 ⟨ht1, γ', i', w', hact', hi', Nat.lt_of_not_ge hlt⟩
    have hw₀_lt : w₀ < u := ((Nat.right_le_pair i₀ w₀).trans_lt hpair₀).trans_le (le_max_left _ _)
    have hi₀_lt : i₀ < u := (negIdx_le_of_actNodeAt hact₀).trans_lt hw₀_lt
    have hi₀_nG : i₀ ∉ G := fun hi₀G ↦
      absurd (natPair_lt_sq hi₀_lt hw₀_lt)
        (not_lt_of_ge (hno_inter t₀ ht₀_ge i₀ w₀ (enumAt_eq_some_iff.mpr ⟨γ₀, hact₀⟩)
          (Finset.mem_inter.mpr ⟨hi₀F, hi₀G⟩)))
    have hag_t₀ : agreeBoth (state t₀).entries m t₀ x = true := by
      rcases eq_or_lt_of_le ht₀_ge with heq | hgt
      · change agreeBoth (state (Nat.find hclear)).entries m (Nat.find hclear) x = true
        rw [← heq]; exact agreeBoth_of_lt_lengthAgree hx_ag
      · exact agreeBoth_at_act_of_visit hβ hs₀_init hs₀_act hs₀s hvis hx_ag hgt hw₀_lt hu_le_s
          hact₀
    obtain ⟨dF', dG', hdF', hdG', hd_eq'⟩ := agreeBoth_true_iff.mp hag_t₀
    rw [hF_symm, hcF] at hdF'
    rw [hG_symm, hcG] at hdG'
    obtain rfl := Code.evaln_unique hdF' hsurv₁
    have hdG_next := Code.evaln_eq_some_of_eqOn hdG' fun z _ ↦
      (joinAnswers_next_of_not_mem (enumAt_eq_some_iff.mpr ⟨γ₀, hact₀⟩) hi₀_nG z).symm
    have heq := survive_from_act hc₁ hc₂ hβ hs₀_init hs₀_act hs₀s hvis hx_ag hu_le_s hF_symm
      hG_symm hcF hcG hno_inter false w₀ t₀ hw₀_lt ht₀_ge γ₀ i₀ hact₀ dG' rfl hdG_next
    simpa [hd₁] using hd_eq'.trans heq
  · push Not at hclear
    simpa [hd₁] using evaln_sound_of_no_later_enum hc₁ hd₁ fun t ht i w he hi ↦ by
      obtain ⟨γ', hact'⟩ := enumAt_eq_some_iff.mp he
      exact hclear t ht γ' i w hact' hi

private theorem primrec_stageEval (F : Finset ℕ) (c : Code) : Primrec (stageEval F c) :=
  (primrec_evaln_joinAnswers.comp
    (((primrec_state_entries_at.comp Primrec.snd).pair
      (Primrec.const (Finset.equivBitIndices.symm F))).pair
      (Primrec.snd.pair ((Primrec.const c).pair Primrec.fst)))).of_eq fun _ ↦ rfl

private theorem computableIn_infSearchCond (F G : Finset ℕ) (c₁ c₂ : Code) (m s₀ : ℕ)
    (β : List Bool) :
    ComputableIn {(thomasonRawJoin (F ∩ G)).oracle} (infSearchCond F G c₁ c₂ m s₀ β) := by
  let O := (thomasonRawJoin (F ∩ G)).oracle
  have hevalF_pr : Primrec (stageEval F c₁) := primrec_stageEval F c₁
  have hevalG_pr : Primrec (stageEval G c₂) := primrec_stageEval G c₂
  have huFn_pr : Primrec (stageUseBound F G c₁ c₂) :=
    Primrec.nat_max.comp
      (Primrec.option_getD.comp (Primrec.option_map hevalF_pr
        (Code.Halt.primrec_use.comp Primrec.snd).to₂) (Primrec.const 0))
      (Primrec.option_getD.comp (Primrec.option_map hevalG_pr
        (Code.Halt.primrec_use.comp Primrec.snd).to₂) (Primrec.const 0))
  have hbase_pr : Primrec (infBaseCond F G c₁ c₂ m s₀ β) := by
    have h1 : PrimrecPred fun p : ℕ × ℕ ↦ s₀ ≤ p.2 :=
      Primrec.nat_le.comp (Primrec.const s₀) Primrec.snd
    have h2 : PrimrecPred fun p : ℕ × ℕ ↦ p.1 < p.2 := Primrec.nat_lt.comp Primrec.fst Primrec.snd
    have h3 : PrimrecPred fun p : ℕ × ℕ ↦ 2 * m + 1 ≤ p.2 :=
      Primrec.nat_le.comp (Primrec.const (2 * m + 1)) Primrec.snd
    have h4 : PrimrecPred fun p : ℕ × ℕ ↦ (accPath p.2).take (2 * m + 1) = β :=
      Primrec.eq.comp (Primrec.list_take.comp (Primrec.const (2 * m + 1))
        (primrec_accPath.comp Primrec.snd)) (Primrec.const β)
    have h5 : PrimrecPred fun p : ℕ × ℕ ↦ p.1 < lengthAgree (state p.2).entries m p.2 :=
      Primrec.nat_lt.comp Primrec.fst (primrec_lengthAgree.comp
        ((primrec_state_entries_at.comp Primrec.snd).pair
          ((Primrec.const m).pair Primrec.snd)))
    have h6 : Primrec fun p : ℕ × ℕ ↦ (stageEval F c₁ p).isSome :=
      Primrec.option_isSome.comp hevalF_pr
    have h7 : Primrec fun p : ℕ × ℕ ↦ (stageEval G c₂ p).isSome :=
      Primrec.option_isSome.comp hevalG_pr
    have h15 : Primrec fun p : ℕ × ℕ ↦
        decide (s₀ ≤ p.2) && decide (p.1 < p.2) && decide (2 * m + 1 ≤ p.2) &&
          decide ((accPath p.2).take (2 * m + 1) = β) &&
          decide (p.1 < lengthAgree (state p.2).entries m p.2) :=
      ((((h1.and h2).and h3).and h4).and h5).decide.of_eq fun _ ↦ by simp [Bool.and_assoc]
    exact (Primrec.and.comp (Primrec.and.comp h15 h6) h7).of_eq fun _ ↦ rfl
  have hind : ComputableIn {O} ((thomasonRawJoin (F ∩ G)).indicator (1 : ℕ → ℕ)) :=
    ((thomasonRawJoin (F ∩ G)).turingReducible_iff_computableIn_indicator O).mp
      (TuringReducible.refl _)
  have hbit_comp : ComputableIn₂ {O} (infBitOk F G) := by
    have hs := primrec₂_state_testBit.to_comp.computableIn (O := {O})
    have hb : ComputableIn {O} fun p : ℕ × ℕ ↦
        decide ((thomasonRawJoin (F ∩ G)).indicator 1 p.2 = 1) :=
      (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide.computableIn.comp
        (hind.comp ComputableIn.snd)
    have hm : ComputableIn {O} fun p : ℕ × ℕ ↦ decide (p.2.unpair.1 ∈ F ∩ G) :=
      ((Primrec.mem_equivBitIndices.comp (Primrec.const (Finset.equivBitIndices.symm (F ∩ G)))
        (Primrec.fst.comp Primrec.unpair)).decide.computableIn.comp ComputableIn.snd).of_eq
        fun p ↦ by simp
    have heqB : Primrec fun q : Bool × Bool × Bool ↦ bif q.1 then (q.2.1 == q.2.2) else true :=
      Primrec.cond Primrec.fst (Primrec.beq.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)) (Primrec.const true)
    exact (heqB.computableIn.comp (hm.pair (hs.pair hb))).of_eq fun p ↦ by
      dsimp only [infBitOk]; split_ifs with hfg <;> simp [hfg]
  have hall_comp : ComputableIn {O} (infAllBitOk F G) := by
    have hstep : ComputableIn₂ {O} fun (q : ℕ × ℕ) (r : ℕ × Bool) ↦ r.2 && infBitOk F G q.1 r.1 :=
      (Primrec.and.to_comp.computableIn.comp
        ((ComputableIn.snd.comp ComputableIn.snd).pair
          (hbit_comp.comp ((ComputableIn.fst.comp ComputableIn.fst).pair
            (ComputableIn.fst.comp ComputableIn.snd))))).of_eq fun _ ↦ rfl
    exact ComputableIn.nat_rec ComputableIn.snd (ComputableIn.const true) hstep
  exact (Primrec.and.to_comp.computableIn.comp (hbase_pr.computableIn.pair
    (hall_comp.comp (ComputableIn.snd.pair
      ((Primrec.nat_mul.comp huFn_pr huFn_pr).computableIn))))).of_eq fun p ↦ by
    simp [infSearchCond, sq]

end InfimumSearch

/-- **Preservation of infima over total degrees.** Any total Turing degree `d` bounded above by
both `thomasonDeg F` and `thomasonDeg G` lies below `thomasonDeg (F ∩ G)`. -/
theorem le_thomasonDeg_inter_of_isTotal {d : TuringDegree} (hd : d.IsTotal)
    {F G : Finset ℕ} (hF : d ≤ thomasonDeg F) (hG : d ≤ thomasonDeg G) :
    d ≤ thomasonDeg (F ∩ G) := by
  classical
  -- Step 1: Extract codes `c₁, c₂` computing a total representative `h` of `d`.
  obtain ⟨h, rfl⟩ := isTotal_iff_exists_ofFun.mp hd
  obtain ⟨c₁, c₂, hc₁, hc₂⟩ := exists_code_pair_of_le_thomasonDeg hF hG
  let m := encodeM F G c₁ c₂
  let β := thomasonTruePath (2 * m + 1)
  obtain ⟨hinf, hβ⟩ := thomasonTruePath_even_false hc₁ hc₂
  obtain ⟨s₀, hs₀_init, hs₀_act, -⟩ := exists_stabilization_stage (2 * m + 1)
  have hF_symm : reqFCode m = Finset.equivBitIndices.symm F := by
    rw [← reqFCode_encodeM F G c₁ c₂, Finset.equivBitIndices.symm_apply_apply]
  have hG_symm : reqGCode m = Finset.equivBitIndices.symm G := by
    rw [← reqGCode_encodeM F G c₁ c₂, Finset.equivBitIndices.symm_apply_apply]
  -- Step 2: Establish existence and soundness of the bounded-agreement stage search.
  have hsearch_ex := exists_infSearchCond hc₁ hc₂ m s₀ hinf hβ hF_symm hG_symm
    (reqCode1_encodeM F G c₁ c₂) (reqCode2_encodeM F G c₁ c₂)
  have hcorrect := infSearchCond_correct hc₁ hc₂ m s₀ hβ hs₀_init hs₀_act hF_symm hG_symm
    (reqCode1_encodeM F G c₁ c₂) (reqCode2_encodeM F G c₁ c₂)
  -- Step 3: Show `h` is recursive in `(thomasonRawJoin (F ∩ G)).oracle` via `rfind`.
  let O := (thomasonRawJoin (F ∩ G)).oracle
  have hsearch_comp := computableIn_infSearchCond F G c₁ c₂ m s₀ β
  have hg_rec : Nat.RecursiveIn {O} fun p : ℕ ↦
      Part.some (if infSearchCond F G c₁ c₂ m s₀ β p.unpair then 0 else 1) := by
    have hc := (Primrec.cond Primrec.id (Primrec.const 0) (Primrec.const 1)).computableIn.comp
      (hsearch_comp.comp Primrec.unpair.computableIn)
    unfold ComputableIn RecursiveIn at hc
    exact hc.of_eq fun p ↦ by simp
  have hrfind : Nat.RecursiveIn {O} fun x : ℕ ↦ Part.some (Nat.find (hsearch_ex x)) := by
    refine hg_rec.rfind.of_eq fun x ↦ ?_
    let p : ℕ →. Bool := fun n ↦
      (fun k ↦ decide (k = 0)) <$>
        Part.some (if infSearchCond F G c₁ c₂ m s₀ β (Nat.unpair (Nat.pair x n)) then 0 else 1)
    exact Part.eq_some_iff.mpr ((Nat.mem_rfind (p := p)).mpr
      ⟨by simp [p, β, Nat.find_spec (hsearch_ex x)],
       fun {n} hn ↦ by simp [p, β, Bool.eq_false_iff.mpr (Nat.find_min (hsearch_ex x) hn)]⟩)
  have houtF_pr : Primrec fun p : ℕ ↦
      ((stageEval F c₁ p.unpair).map Code.Halt.output).getD 0 :=
    Primrec.option_getD.comp (Primrec.option_map
      ((primrec_stageEval F c₁).comp Primrec.unpair)
      (Code.Halt.primrec_output.comp Primrec.snd).to₂) (Primrec.const 0)
  have hh_rec : (h : ℕ →. ℕ) ≤ᵀ O := by
    refine (((Nat.Primrec.id.recursiveIn (O := {O})).pair hrfind).map_primrec
      (Primrec.nat_iff.mp houtF_pr)).of_eq fun x ↦ ?_
    simp [Seq.seq, Nat.unpair_pair,
      hcorrect x (Nat.find (hsearch_ex x)) (Nat.find_spec (hsearch_ex x))]
  -- Step 4: Conclude via `thomasonRawJoin (F ∩ G) ≤ᵀ Set.thomasonJoin (F ∩ G)`.
  rw [thomasonDeg_def, ofFun_eq_ofPFun_coe, ofSet_eq_ofPFun_oracle, ofPFun_le_ofPFun_iff]
  exact hh_rec.trans (thomasonRawJoin_turingReducible_thomasonJoin (F ∩ G))

/-- `thomasonDeg (F ∩ G)` is the greatest lower bound of `{thomasonDeg F, thomasonDeg G}` in the
partial order `{d : TuringDegree // d.IsTotal}` of total Turing degrees. -/
theorem isGLB_thomasonDeg_inter_isTotal (F G : Finset ℕ) :
    IsGLB
      ({⟨thomasonDeg F, (isCE_thomasonDeg F).isTotal⟩,
        ⟨thomasonDeg G, (isCE_thomasonDeg G).isTotal⟩} : Set {d : TuringDegree // d.IsTotal})
      ⟨thomasonDeg (F ∩ G), (isCE_thomasonDeg (F ∩ G)).isTotal⟩ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hd⟩ (heq | heq)
    · change thomasonDeg (F ∩ G) ≤ d
      rw [show d = thomasonDeg F from congrArg Subtype.val heq]
      exact thomasonDeg_mono Finset.inter_subset_left
    · change thomasonDeg (F ∩ G) ≤ d
      rw [show d = thomasonDeg G from congrArg Subtype.val heq]
      exact thomasonDeg_mono Finset.inter_subset_right
  · rintro ⟨d, hd⟩ hmem
    exact le_thomasonDeg_inter_of_isTotal hd
      (hmem (Set.mem_insert _ _)) (hmem (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- `thomasonDeg (F ∩ G)` is the greatest lower bound of `{thomasonDeg F, thomasonDeg G}` in the
partial order `{d : TuringDegree // d.IsCE}` of computably enumerable Turing degrees. -/
theorem isGLB_thomasonDeg_inter_isCE (F G : Finset ℕ) :
    IsGLB
      ({⟨thomasonDeg F, isCE_thomasonDeg F⟩,
        ⟨thomasonDeg G, isCE_thomasonDeg G⟩} : Set {d : TuringDegree // d.IsCE})
      ⟨thomasonDeg (F ∩ G), isCE_thomasonDeg (F ∩ G)⟩ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hd⟩ (heq | heq)
    · change thomasonDeg (F ∩ G) ≤ d
      rw [show d = thomasonDeg F from congrArg Subtype.val heq]
      exact thomasonDeg_mono Finset.inter_subset_left
    · change thomasonDeg (F ∩ G) ≤ d
      rw [show d = thomasonDeg G from congrArg Subtype.val heq]
      exact thomasonDeg_mono Finset.inter_subset_right
  · rintro ⟨d, hd⟩ hmem
    exact le_thomasonDeg_inter_of_isTotal hd.isTotal
      (hmem (Set.mem_insert _ _)) (hmem (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

end PaperLib.TuringDegree
