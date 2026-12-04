/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Computability.Complexity.UniformlySparse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.WordTransducers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.StreamFold
import CslibFrontier.Foundations.Data.BitString.WordsOfLength
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Oblivious Simulation of Symmetric Alternation via Uniformly-Sparse Extensions

This module proves that any language in `S₂TIME[t]` admitting a `t`-uniformly-sparse extension
belongs to `O₂TIME[t²]`, using binary-search recovery of the uniform time parameter from the
certificate length and two single-pass streaming folds, together with the polynomial collapse `S₂P`
to `O₂P` and the exponential equivalence `S₂E = O₂E`, all under standard Lean axioms.

## Main results

* `PaperLib.Complexity.O2TIME_sq_of_S2TIME_of_uniformlySparseExtension`: if `L ∈ S₂TIME[t]` has a
  `t`-uniformly-sparse extension, then `L ∈ O₂TIME[t²]`.
* `PaperLib.Complexity.O2P_of_S2P_of_uniformlySparseExtension`: if `L ∈ S₂P` has a uniformly-
  sparse extension, then `L ∈ O₂P`.
* `PaperLib.Complexity.S2E_eq_O2E`: `S₂E = O₂E`.

## References

* V. T. Chakaravarthy and S. Roy, *Oblivious symmetric alternation*, in STACS 2006, LNCS 3884,
  Springer (2006), 230–241, doi:10.1007/11672142_18.
* O. Goldreich and O. Meir, *Input-oblivious proof systems and a uniform complexity perspective on
  P/poly*, ACM Trans. Comput. Theory 7(4) (2015), Article 16, doi:10.1145/2799649.
-/

namespace PaperLib.Complexity

open Cslib Cslib.Complexity Filter Turing Turing.MultiTapeTM

public section

/-! ### Binary search for the inverse quadratic certificate bound -/

private def invQuadStep (c' : ℕ) (st : (ℕ × ℕ) × ℕ) : (ℕ × ℕ) × ℕ :=
  let lo := st.1.1
  let hi := st.1.2
  let m := st.2
  if lo + 1 < hi then
    let mid := (lo + hi) >>> 1
    if c' * mid * mid + c' ≤ m then ((mid, hi), m) else ((lo, mid), m)
  else st

private def invQuad (c' m : ℕ) : ℕ :=
  ((invQuadStep c')^[m.size] ((0, m + 1), m)).1.1

private def invQuadInv (c' m i : ℕ) (st : (ℕ × ℕ) × ℕ) : Prop :=
  st.2 = m ∧
  st.1.1 < st.1.2 ∧
  st.1.2 ≤ m + 1 ∧
  (st.1.1 = 0 ∨ c' * st.1.1 * st.1.1 + c' ≤ m) ∧
  (∀ u ≤ m, c' * u * u + c' ≤ m → u < st.1.2) ∧
  st.1.2 - st.1.1 ≤ 2 ^ (m.size - i)

private lemma invQuadStep_polyTime (c' : ℕ) :
    ComputableInPolyTime (invQuadStep c')
      (encPair (encPair encNat encNat) encNat)
      (encPair (encPair encNat encNat) encNat) := by
  let encState := encPair (encPair encNat encNat) encNat
  have hst : ComputableInPolyTime (fun st : (ℕ × ℕ) × ℕ => st) encState encState :=
    ComputableInPolyTime.id'
  have hlo : ComputableInPolyTime (fun st : (ℕ × ℕ) × ℕ => st.1.1) encState encNat :=
    hst.fst'.fst'
  have hhi : ComputableInPolyTime (fun st : (ℕ × ℕ) × ℕ => st.1.2) encState encNat :=
    hst.fst'.snd'
  have hm : ComputableInPolyTime (fun st : (ℕ × ℕ) × ℕ => st.2) encState encNat :=
    hst.snd'
  have hcond1 : ComputableInPolyTime
      (fun st : (ℕ × ℕ) × ℕ => decide (st.1.1 + 1 < st.1.2)) encState encBool :=
    ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.binary_add' hlo (ComputableInPolyTime.const 1)) hhi
  have hmid : ComputableInPolyTime (fun st : (ℕ × ℕ) × ℕ => (st.1.1 + st.1.2) >>> 1)
      encState encNat :=
    ComputableInPolyTime.binary_shiftRight'
      (ComputableInPolyTime.binary_add' hlo hhi) (ComputableInPolyTime.const 1)
  have hquad : ComputableInPolyTime
      (fun st : (ℕ × ℕ) × ℕ =>
        c' * ((st.1.1 + st.1.2) >>> 1) * ((st.1.1 + st.1.2) >>> 1) + c')
      encState encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const c') hmid) hmid)
      (ComputableInPolyTime.const c')
  have hcond2 : ComputableInPolyTime
      (fun st : (ℕ × ℕ) × ℕ =>
        decide (c' * ((st.1.1 + st.1.2) >>> 1) * ((st.1.1 + st.1.2) >>> 1) + c' ≤ st.2))
      encState encBool :=
    ComputableInPolyTime.binary_le' hquad hm
  have hbr1 : ComputableInPolyTime
      (fun st : (ℕ × ℕ) × ℕ => (((st.1.1 + st.1.2) >>> 1, st.1.2), st.2))
      encState encState :=
    (hmid.prod hhi).prod hm
  have hbr2 : ComputableInPolyTime
      (fun st : (ℕ × ℕ) × ℕ => ((st.1.1, (st.1.1 + st.1.2) >>> 1), st.2))
      encState encState :=
    (hlo.prod hmid).prod hm
  exact ComputableInPolyTime.ite_decide hcond1
    (ComputableInPolyTime.ite_decide hcond2 hbr1 hbr2) hst

private lemma invQuadInit_polyTime :
    ComputableInPolyTime (fun m : ℕ => ((0, m + 1), m))
      encNat (encPair (encPair encNat encNat) encNat) := by
  have hm : ComputableInPolyTime (fun m : ℕ => m) encNat encNat := ComputableInPolyTime.id'
  have hm1 : ComputableInPolyTime (fun m : ℕ => m + 1) encNat encNat :=
    ComputableInPolyTime.binary_add' hm (ComputableInPolyTime.const 1)
  exact ((ComputableInPolyTime.const 0).prod hm1).prod hm

private lemma invQuad_preserve (c' m i : ℕ) (st : (ℕ × ℕ) × ℕ) (hi : i < m.size)
    (hinv : invQuadInv c' m i st) : invQuadInv c' m (i + 1) (invQuadStep c' st) := by
  rcases hinv with ⟨hm, hlt, hhi, hlo, hmax, hdiff⟩
  rcases st with ⟨⟨lo, hi_v⟩, m'⟩
  dsimp only at hm hlt hhi hlo hmax hdiff
  subst hm
  have hpow : m'.size - i = (m'.size - (i + 1)) + 1 := by omega
  rw [hpow, pow_succ'] at hdiff
  dsimp only [invQuadStep, invQuadInv]
  split_ifs with h1 h2 <;> dsimp only
  · have hmid : (lo + hi_v) >>> 1 = (lo + hi_v) / 2 := Nat.shiftRight_one _
    rw [hmid] at h2 ⊢
    refine ⟨rfl, by omega, hhi, Or.inr h2, hmax, by omega⟩
  · have hmid : (lo + hi_v) >>> 1 = (lo + hi_v) / 2 := Nat.shiftRight_one _
    rw [hmid] at h2 ⊢
    refine ⟨rfl, by omega, by omega, hlo, fun u hu hle => ?_, by omega⟩
    by_contra hnot
    have hmu : (lo + hi_v) / 2 ≤ u := by omega
    have hmul : c' * ((lo + hi_v) / 2) * ((lo + hi_v) / 2) + c' ≤ c' * u * u + c' := by
      have h1' : c' * ((lo + hi_v) / 2) ≤ c' * u := Nat.mul_le_mul_left c' hmu
      exact Nat.add_le_add_right (Nat.mul_le_mul h1' hmu) c'
    exact h2 (hmul.trans hle)
  · have hpos : 1 ≤ 2 ^ (m'.size - (i + 1)) := Nat.one_le_two_pow
    exact ⟨rfl, hlt, hhi, hlo, hmax, by omega⟩

private lemma invQuad_iterate_spec (c' : ℕ) :
    ComputableInPolyTime (fun m => (invQuadStep c')^[m.size] ((0, m + 1), m))
      encNat (encPair (encPair encNat encNat) encNat) ∧
    ∀ m, invQuadInv c' m m.size ((invQuadStep c')^[m.size] ((0, m + 1), m)) := by
  refine ComputableInPolyTime.iterate_spec ComputableInPolyTime.binary_size
    invQuadInit_polyTime (invQuadStep_polyTime c') (invQuadInv c') ?_ (invQuad_preserve c')
    (size := fun m => 7 * (encNat m).length + 9) ?_ ?_
  · intro m
    dsimp only [invQuadInv]
    refine ⟨rfl, Nat.succ_pos m, le_rfl, Or.inl rfl, fun u hu _ => by omega, ?_⟩
    have hm_lt : m < 2 ^ m.size := Nat.size_le.1 le_rfl
    simpa using hm_lt
  · exact PolyBounded.of_forall_le 9 1 fun m => by simp only [pow_one]; omega
  · intro m i st _ ⟨hm, hlt, hhi, _, _, _⟩
    have hlo_le : (encNat st.1.1).length ≤ (encNat m).length + 1 := by
      have hm_lt : m < 2 ^ m.size := Nat.size_le.1 le_rfl
      have h1 : st.1.1 < 2 ^ (m.size + 1) := by rw [pow_succ']; omega
      simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le.2 h1
    have hhi_le : (encNat st.1.2).length ≤ (encNat m).length + 1 := by
      have hm_lt : m < 2 ^ m.size := Nat.size_le.1 le_rfl
      have h1 : st.1.2 < 2 ^ (m.size + 1) := by rw [pow_succ']; omega
      simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le.2 h1
    simp only [length_encPair, hm]
    omega

private theorem computableInPolyTime_invQuad (c' : ℕ) :
    ComputableInPolyTime (invQuad c') encNat encNat :=
  (invQuad_iterate_spec c').1.fst'.fst'

private theorem computableInO_invQuad_length (c' : ℕ) :
    ComputableInO (fun w : List Bool => invQuad c' w.length) encBits encNat
      (fun w => w.length + 1) (fun w => w.length + 1) :=
  ((computableInO_of_computableInPolyTime_encNat (computableInPolyTime_invQuad c')).comp
    ComputableInO.lengthNat).mono 2 (fun _ => by omega) (fun _ => by omega)

private lemma invQuad_spec_props (c' m : ℕ) :
    invQuad c' m ≤ m ∧
    (invQuad c' m = 0 ∨ c' * invQuad c' m * invQuad c' m + c' ≤ m) ∧
    (∀ u ≤ m, c' * u * u + c' ≤ m → u ≤ invQuad c' m) := by
  obtain ⟨_, hlt, hhi, hlo, hmax, hdiff⟩ := (invQuad_iterate_spec c').2 m
  rw [Nat.sub_self, pow_zero] at hdiff
  dsimp only [invQuad] at *
  refine ⟨by omega, hlo, fun u hu hle => ?_⟩
  have hult := hmax u hu hle
  omega

private lemma invQuad_sq_le {c' m : ℕ} (hc' : 1 ≤ c') :
    (invQuad c' m) ^ 2 ≤ m := by
  obtain ⟨_, hlo, _⟩ := invQuad_spec_props c' m
  rcases hlo with h0 | hle
  · simp [h0]
  · have h1 : 1 * (invQuad c' m * invQuad c' m) ≤ c' * (invQuad c' m * invQuad c' m) :=
      Nat.mul_le_mul_right _ hc'
    calc (invQuad c' m) ^ 2 = 1 * (invQuad c' m * invQuad c' m) := by ring
      _ ≤ c' * invQuad c' m * invQuad c' m + c' := by nlinarith
      _ ≤ m := hle

private lemma invQuad_exact {c' T : ℕ} (hc' : 1 ≤ c') :
    invQuad c' (c' * T ^ 2 + c') = T := by
  set m := c' * T ^ 2 + c'
  obtain ⟨_, hlo, hmax⟩ := invQuad_spec_props c' m
  have hT_le_m : T ≤ m := by
    have h1 : T ≤ T ^ 2 := by nlinarith
    have h2 : T ^ 2 ≤ c' * T ^ 2 := Nat.le_mul_of_pos_left _ hc'
    dsimp [m]; omega
  have hT_mem : c' * T * T + c' ≤ m := by dsimp [m]; nlinarith
  have hT_le : T ≤ invQuad c' m := hmax T hT_le_m hT_mem
  have hle_T : invQuad c' m ≤ T := by
    rcases hlo with h0 | hle
    · rw [h0]; exact Nat.zero_le T
    · have h1 : c' * (invQuad c' m) ^ 2 ≤ c' * T ^ 2 := by dsimp [m] at hle; nlinarith
      have h2 : (invQuad c' m) ^ 2 ≤ T ^ 2 := Nat.le_of_mul_le_mul_left h1 hc'
      nlinarith
  omega


/-! ### Streaming Pass 1 (table lookup) and Pass 2 (adversary scan) -/

private lemma sum_getElem_length_le_encList (l : List (List Bool)) :
    ∑ j ∈ Finset.range l.length, l[j]!.length ≤ (encList encBits l).length := by
  induction l with
  | nil => simp [encList_nil]
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', encList_cons, List.length_append, length_frame]
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, encBits_apply]
    omega

private abbrev LookupState := (List Bool × ℕ) × (Bool × List Bool)

private abbrev encLookupState : LookupState ↪ List Bool :=
  encPair (encPair encBits encNat) (encPair encBool encBits)

private def lookupStep (p : LookupState × List Bool) : LookupState :=
  if p.1.2.1 then p.1
  else if decide (extractFirstFramed p.2 = p.1.1.1) &&
      decide ((dropFirstFramed p.2).length = p.1.1.2) then
    (p.1.1, (true, dropFirstFramed p.2))
  else p.1

private lemma lookupStep_fst (st : LookupState) (e : List Bool) :
    (lookupStep (st, e)).1 = st.1 := by
  unfold lookupStep
  split_ifs <;> rfl

private lemma lookupFold_spec (x : List Bool) (L₀ : ℕ) (entries : List (List Bool)) :
    let res := (entries.foldl (fun s e => lookupStep (s, e)) ((x, L₀), (false, []))).2
    (res.1 = true → res.2.length = L₀ ∧
      ∃ e ∈ entries, extractFirstFramed e = x ∧ dropFirstFramed e = res.2) ∧
    (∀ e ∈ entries, extractFirstFramed e = x → (dropFirstFramed e).length = L₀ → res.1 = true) := by
  have hgen : ∀ (es : List (List Bool)) (st : LookupState),
      st.1 = (x, L₀) →
      (st.2.1 = true → st.2.2.length = L₀) →
      let st' := es.foldl (fun s e => lookupStep (s, e)) st
      st'.1 = (x, L₀) ∧
      (st.2.1 = true → st' = st) ∧
      (st'.2.1 = true → st'.2.2.length = L₀ ∧
        (st.2.1 = true ∨ ∃ e ∈ es, extractFirstFramed e = x ∧ dropFirstFramed e = st'.2.2)) ∧
      (∀ e ∈ es, extractFirstFramed e = x → (dropFirstFramed e).length = L₀ → st'.2.1 = true) := by
    intro es
    induction es with
    | nil =>
      intro st h1 hlen
      exact ⟨h1, fun _ => rfl, fun ht => ⟨hlen ht, Or.inl ht⟩, fun _ he => nomatch he⟩
    | cons e es ih =>
      intro st h1 hlen
      have hstep1 : (lookupStep (st, e)).1 = (x, L₀) := by rw [lookupStep_fst, h1]
      have hstepLen : (lookupStep (st, e)).2.1 = true → (lookupStep (st, e)).2.2.length = L₀ := by
        unfold lookupStep
        split_ifs with ha hb
        · exact hlen
        · intro _; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; rw [hb.2, h1]
        · exact hlen
      obtain ⟨hA, hB, hC, hD⟩ := ih (lookupStep (st, e)) hstep1 hstepLen
      refine ⟨hA, fun ht => ?_, fun ht => ?_, fun e' he' hux hvx => ?_⟩
      · have hstEq : lookupStep (st, e) = st := by simp [lookupStep, ht]
        simp only [List.foldl_cons]
        have hB' := hB (by rw [hstEq]; exact ht)
        rw [hstEq] at hB' ⊢
        exact hB'
      · obtain ⟨hL, hOr⟩ := hC ht
        refine ⟨hL, ?_⟩
        rcases hOr with hst2 | ⟨e', he', hu', hv'⟩
        · unfold lookupStep at hst2
          split_ifs at hst2 with ha hb
          · exact Or.inl ha
          · have ha' : st.2.1 ≠ true := ha
            have hstEq : lookupStep (st, e) = (st.1, (true, dropFirstFramed e)) := by
              simp [lookupStep, ha', hb]
            have hkeep := hB (by simp [hstEq])
            simp only [List.foldl_cons]
            rw [hkeep, hstEq]
            simp only [Bool.and_eq_true, decide_eq_true_eq, h1] at hb
            exact Or.inr ⟨e, List.mem_cons_self .., hb.1, rfl⟩
          · exact Or.inl hst2
        · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hu', hv'⟩
      · rcases List.mem_cons.mp he' with rfl | he'
        · by_cases ha : st.2.1 = true
          · have hstEq : lookupStep (st, e') = st := by simp [lookupStep, ha]
            have hkeep := hB (by rw [hstEq]; exact ha)
            simp only [List.foldl_cons]
            rw [hkeep, hstEq]; exact ha
          · have hb : (decide (extractFirstFramed e' = st.1.1) &&
                decide ((dropFirstFramed e').length = st.1.2)) = true := by
              simp [h1, hux, hvx]
            have hstEq : lookupStep (st, e') = (st.1, (true, dropFirstFramed e')) := by
              simp [lookupStep, ha, hb]
            have hkeep := hB (by simp [hstEq])
            simp only [List.foldl_cons]
            rw [hkeep, hstEq]
        · exact hD e' he' hux hvx
  obtain ⟨_, _, hC, hD⟩ := hgen entries ((x, L₀), (false, [])) rfl (fun h => Bool.noConfusion h)
  refine ⟨fun ht => ?_, hD⟩
  obtain ⟨hL, hOr⟩ := hC ht
  rcases hOr with hbad | hex
  · exact Bool.noConfusion hbad
  · exact ⟨hL, hex⟩

private theorem computableInO_lookupStep :
    ComputableInO lookupStep (encPair encLookupState encBits) encLookupState
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) := by
  have hst := ComputableInO.fst encLookupState encBits
  have he := ComputableInO.snd encLookupState encBits
  have hfnd : ComputableInO (fun p : LookupState × List Bool => p.1.2.1)
      (encPair encLookupState encBits) encBool
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) :=
    (((ComputableInO.fst encBool encBits).comp_linear
      (ComputableInO.snd (encPair encBits encNat) (encPair encBool encBits))).comp_linear
        hst).mono 4
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
  have hst1 : ComputableInO (fun p : LookupState × List Bool => p.1.1)
      (encPair encLookupState encBits) (encPair encBits encNat)
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) :=
    ((ComputableInO.fst (encPair encBits encNat) (encPair encBool encBits)).comp_linear hst).mono 4
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
  have hx := (ComputableInO.fst encBits encNat).comp_linear hst1
  have hL0 := (ComputableInO.snd encBits encNat).comp_linear hst1
  have hu : ComputableInO (fun p : LookupState × List Bool => extractFirstFramed p.2)
      (encPair encLookupState encBits) encBits
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) :=
    (computableInO_extractFirstFramed.comp he).mono 4
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
  have hv : ComputableInO (fun p : LookupState × List Bool => dropFirstFramed p.2)
      (encPair encLookupState encBits) encBits
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) :=
    (computableInO_dropFirstFramed.comp he).mono 4
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
  have heqU : ComputableInO (fun p : LookupState × List Bool =>
      decide (extractFirstFramed p.2 = p.1.1.1))
      (encPair encLookupState encBits) encBool
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) :=
    (computableInO_eqWords_linear.comp (hu.prod hx)).mono 6
      (fun p => by
        have h1 := length_extractFirstFramed_le p.2
        simp only [Function.comp_apply, length_encPair, encBits_apply]; omega)
      (fun p => by
        have h1 := length_extractFirstFramed_le p.2
        simp only [Function.comp_apply, length_encPair, encBits_apply]; omega)
  have heqV : ComputableInO (fun p : LookupState × List Bool =>
      decide ((dropFirstFramed p.2).length = p.1.1.2))
      (encPair encLookupState encBits) encBool
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) :=
    ((computableInO_eq_linear encNat).comp ((ComputableInO.lengthNat.comp hv).prod hL0)).mono 8
      (fun p => by
        have h1 := length_dropFirstFramed_le p.2
        have h2 := Universal.length_encNat_le (dropFirstFramed p.2).length
        simp only [Function.comp_apply, length_encPair, encBits_apply]; omega)
      (fun p => by
        have h1 := length_dropFirstFramed_le p.2
        have h2 := Universal.length_encNat_le (dropFirstFramed p.2).length
        simp only [Function.comp_apply, length_encPair, encBits_apply]; omega)
  have hand : ComputableInO (fun b : Bool × Bool => b.1 && b.2) (encPair encBool encBool) encBool
      (fun b => (encPair encBool encBool b).length) (fun b => (encPair encBool encBool b).length) :=
    ComputableInO.of_linear (ComputableInDegree.of_finite (fun b : Bool × Bool => b.1 && b.2))
  have hcond : ComputableInO
      (fun p : LookupState × List Bool =>
        decide (extractFirstFramed p.2 = p.1.1.1) &&
          decide ((dropFirstFramed p.2).length = p.1.1.2))
      (encPair encLookupState encBits) encBool
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) :=
    (hand.comp_linear (heqU.prod heqV)).mono 2 (fun _ => by omega) (fun _ => by omega)
  have hnew : ComputableInO
      (fun p : LookupState × List Bool => (p.1.1, (true, dropFirstFramed p.2)))
      (encPair encLookupState encBits) encLookupState
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) :=
    (hst1.prod ((ComputableInO.constZero true).prod hv)).mono 4
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
  have hst' : ComputableInO (fun p : LookupState × List Bool => p.1)
      (encPair encLookupState encBits) encLookupState
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) :=
    hst.mono 4
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
  have hinner : ComputableInO
      (fun p : LookupState × List Bool =>
        if (decide (extractFirstFramed p.2 = p.1.1.1) &&
            decide ((dropFirstFramed p.2).length = p.1.1.2)) = true
        then (p.1.1, (true, dropFirstFramed p.2)) else p.1)
      (encPair encLookupState encBits) encLookupState
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) :=
    (hcond.ite hnew hst').mono 4 (fun _ => by split_ifs <;> omega)
      (fun _ => by split_ifs <;> omega)
  refine (hfnd.ite hst' hinner).mono 4
    (fun _ => by split_ifs <;> omega) (fun _ => by split_ifs <;> omega)

private theorem computableInO_lookupTable :
    ComputableInO (fun p : (List Bool × ℕ) × List (List Bool) =>
        (p.2.foldl (fun s e => lookupStep (s, e)) (p.1, (false, []))).2)
      (encPair (encPair encBits encNat) (encList encBits)) (encPair encBool encBits)
      (fun p => (encPair (encPair encBits encNat) (encList encBits) p).length +
        (p.2.length + 1) * (p.1.1.length + p.1.2 + 1))
      (fun p => (encPair (encPair encBits encNat) (encList encBits) p).length +
        p.1.1.length + p.1.2 + 1) := by
  let g : LookupState × List (List Bool) → Bool × List Bool :=
    fun q => (q.2.foldl (fun s e => lookupStep (s, e)) q.1).2
  have hinit : ComputableInO
      (fun p : (List Bool × ℕ) × List (List Bool) => ((p.1, (false, [])), p.2))
      (encPair (encPair encBits encNat) (encList encBits))
      (encPair encLookupState (encList encBits))
      (fun p => (encPair (encPair encBits encNat) (encList encBits) p).length)
      (fun p => (encPair (encPair encBits encNat) (encList encBits) p).length) := by
    have hp1 := ComputableInO.fst (encPair encBits encNat) (encList encBits)
    have hp2 := ComputableInO.snd (encPair encBits encNat) (encList encBits)
    have hc0 := ComputableInO.constZero
      (encIn := encPair (encPair encBits encNat) (encList encBits))
      (encMid := encPair encBool encBits) (false, ([] : List Bool))
    exact ((hp1.prod hc0).prod hp2).mono 4 (fun _ => by omega) (fun _ => by omega)
  obtain ⟨cN, ⟨kN, SN, _, tmN, htmN⟩, -⟩ := Internal.NormalForm.inO computableInO_lookupStep
  obtain ⟨cE, ⟨kE, SE, _, tmE, htmE⟩, -⟩ := Internal.NormalForm.inO
    (ComputableInO.constZero (encIn := encPair encLookupState encBits) (encMid := encUnit) ())
  obtain ⟨cF, ⟨kF, SF, _, tmF, htmF⟩, -⟩ := Internal.NormalForm.inO
    (ComputableInO.snd (encPair encBits encNat) (encPair encBool encBits))
  let S := fun (q : LookupState × List (List Bool)) =>
    4 * q.1.1.1.length + 4 * (encNat q.1.1.2).length + 2 * max q.1.1.2 q.1.2.2.length + 12
  have hst_bound : ∀ (q : LookupState × List (List Bool)) (j : ℕ),
      (encLookupState (streamState q.1 lookupStep q.2 j)).length ≤ S q := by
    intro q j
    have haux : ∀ (l : List (List Bool)) (s : LookupState),
        (l.foldl (fun a e => lookupStep (a, e)) s).1 = s.1 ∧
        (l.foldl (fun a e => lookupStep (a, e)) s).2.2.length ≤ max s.1.2 s.2.2.length := by
      intro l
      induction l with
      | nil => intro s; exact ⟨rfl, le_max_right _ _⟩
      | cons e l ihl =>
        intro s
        have hs1 : (lookupStep (s, e)).1 = s.1 := lookupStep_fst s e
        have hs2 : (lookupStep (s, e)).2.2.length ≤ max s.1.2 s.2.2.length := by
          unfold lookupStep
          split_ifs with h1 h2
          · exact le_max_right _ _
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
            rw [h2.2]; exact le_max_left _ _
          · exact le_max_right _ _
        obtain ⟨hA, hB⟩ := ihl (lookupStep (s, e))
        refine ⟨hA.trans hs1, hB.trans ?_⟩
        rw [hs1]; exact max_le (le_max_left _ _) hs2
    obtain ⟨hA, hB⟩ := haux (q.2.take j) q.1
    rw [streamState]
    simp only [encLookupState, length_encPair, encBits_apply, encBool_apply, List.length_singleton,
      hA, S]
    omega
  let D := cN + cE + cF + 4
  obtain ⟨c, ⟨kC, SC, hfinC, tmC, htmC⟩⟩ := ComputableTidilyInTimeAndSpace.streamFold_pair_sum
    (g := g) (encIn := encPair encLookupState (encList encBits))
    (encOut := encPair encBool encBits) (encA := encBits) (encS := encLookupState)
    (encE := encUnit) (encF := encPair encBool encBits)
    Internal.NativeCompiler.frameValueReader
    (fun a => frame a) (fun a => frame_ne_nil a)
    (fun a rest => Internal.NativeCompiler.read_frameValueReader a rest)
    Prod.fst Prod.snd (fun _ => rfl)
    ⟨kN, SN, inferInstance, tmN, htmN⟩
    ⟨kE, SE, inferInstance, tmE, htmE⟩
    ⟨kF, SF, inferInstance, tmF, htmF⟩
    (fun q => by
      have hemit : ∀ (s : LookupState) (l : List (List Bool)),
          streamEmit lookupStep (fun _ => encUnit ()) s l = [] := by
        intro s l
        induction l generalizing s with
        | nil => rfl
        | cons e l ihl => exact ihl _
      rw [hemit, List.nil_append]
      simp only [g, streamState, List.take_length])
    (roundCost := fun q j => 4 * D * (S q + q.2[j]!.length + 1))
    (sMax := fun q => 4 * D * (S q + (encList encBits q.2).length + 1))
    (lMax := fun q => S q + (encList encBits q.2).length)
    (fun q j hj => by
      have h0 := hst_bound q j
      have h1 := hst_bound q (j + 1)
      have hpair : (encPair encLookupState encBits
          (streamState q.1 lookupStep q.2 j, q.2[j])).length =
          2 * (encLookupState (streamState q.1 lookupStep q.2 j)).length + 1 + q.2[j].length := by
        simp [encBits_apply]
      have hget : q.2[j]! = q.2[j] := by simp [hj]
      rw [hget, hpair]
      simp only [encBits_apply, D]
      nlinarith)
    (fun q j hj => by
      have h0 := hst_bound q j
      have ha := length_le_encList_of_mem encBits (List.getElem_mem hj)
      simp only [encBits_apply] at ha
      simp only [D]
      nlinarith)
    (fun q j _ => (hst_bound q j).trans (Nat.le_add_right _ _))
    (fun q j hj => by
      have ha := length_le_encList_of_mem encBits (List.getElem_mem hj)
      simp only [encBits_apply] at ha ⊢
      omega)
  have hfoldO : ComputableInO g (encPair encLookupState (encList encBits))
      (encPair encBool encBits)
      (fun q => (encPair encLookupState (encList encBits) q).length +
        (q.2.length + 1) * (S q + 1))
      (fun q => (encPair encLookupState (encList encBits) q).length + S q + 1) := by
    refine ComputableInO.of_bounds
      ⟨kC, SC, hfinC, tmC, fun q => (htmC q).computesInTimeAndSpace⟩
      (c * (12 * D + 10) + 1) (fun q => ?_) (fun q => ?_) (fun q => ?_)
    · have hstF := hst_bound q q.2.length
      have hlist : (encList encBits q.2).length ≤
          (encPair encLookupState (encList encBits) q).length := by simp
      have hsum : ∑ j ∈ Finset.range q.2.length, 4 * D * (S q + q.2[j]!.length + 1) ≤
          4 * D * (q.2.length * (S q + 1) + (encList encBits q.2).length) := by
        rw [← Finset.mul_sum]
        refine Nat.mul_le_mul_left (4 * D) ?_
        calc ∑ j ∈ Finset.range q.2.length, (S q + q.2[j]!.length + 1)
            = (∑ _ ∈ Finset.range q.2.length, (S q + 1)) +
              (∑ j ∈ Finset.range q.2.length, q.2[j]!.length) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun _ _ => by omega
          _ ≤ q.2.length * (S q + 1) + (encList encBits q.2).length := by
                rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
                exact Nat.add_le_add_left (sum_getElem_length_le_encList q.2) _
      set E := (encPair encLookupState (encList encBits) q).length
      set ProdTerm := (q.2.length + 1) * (S q + 1)
      have hSqP : S q ≤ ProdTerm := by dsimp [ProdTerm]; nlinarith
      have hqP : q.2.length * (S q + 1) ≤ ProdTerm := by dsimp [ProdTerm]; nlinarith
      have hcf : cF * ((encLookupState (streamState q.1 lookupStep q.2 q.2.length)).length + 1) ≤
          D * (S q + 1) := by
        have : cF ≤ D := by dsimp [D]; omega
        exact Nat.mul_le_mul this (Nat.add_le_add_right hstF 1)
      have hinner : cF * ((encLookupState (streamState q.1 lookupStep q.2
          q.2.length)).length + 1) + E +
          (∑ j ∈ Finset.range q.2.length, 4 * D * (S q + q.2[j]!.length + 1)) +
          (S q + (encList encBits q.2).length) + 1 ≤ (12 * D + 10) * (E + ProdTerm + 1) := by
        nlinarith
      have hmul := Nat.mul_le_mul_left c hinner
      rw [← Nat.mul_assoc] at hmul
      exact hmul.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · have hstF := hst_bound q q.2.length
      have hlist : (encList encBits q.2).length ≤
          (encPair encLookupState (encList encBits) q).length := by simp
      set E := (encPair encLookupState (encList encBits) q).length
      have hcf : cF * ((encLookupState (streamState q.1 lookupStep q.2 q.2.length)).length + 1) ≤
          D * (S q + 1) := by
        have : cF ≤ D := by dsimp [D]; omega
        exact Nat.mul_le_mul this (Nat.add_le_add_right hstF 1)
      have hinner : cF * ((encLookupState (streamState q.1 lookupStep q.2
          q.2.length)).length + 1) + 4 * D * (S q + (encList encBits q.2).length + 1) +
          (S q + (encList encBits q.2).length) + 1 ≤ (12 * D + 10) * (E + S q + 1 + 1) := by
        nlinarith
      have hmul := Nat.mul_le_mul_left c hinner
      rw [← Nat.mul_assoc] at hmul
      exact hmul.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · have hstF := hst_bound q q.2.length
      have hout : (encPair encBool encBits (g q)).length ≤
          (encLookupState (streamState q.1 lookupStep q.2 q.2.length)).length := by
        simp [g, streamState, encLookupState]
      have h1 : S q ≤ (c * (12 * D + 10) + 1) *
          ((encPair encLookupState (encList encBits) q).length + S q + 1 + 1) :=
        (by omega : S q ≤ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      omega
  refine (hfoldO.comp hinit).mono 32 (fun p => ?_) (fun p => ?_)
  · simp only [S, encLookupState, length_encPair, encBits_apply, encBool_apply,
      List.length_singleton, List.length_nil, Nat.max_zero]
    have hL := Universal.length_encNat_le p.1.2
    have hS_le : 4 * p.1.1.length + 4 * (encNat p.1.2).length + 2 * p.1.2 + 12 + 1 ≤
        16 * (p.1.1.length + p.1.2 + 1) := by omega
    have hmul : (p.2.length + 1) *
        (4 * p.1.1.length + 4 * (encNat p.1.2).length + 2 * p.1.2 + 12 + 1) ≤
        16 * ((p.2.length + 1) * (p.1.1.length + p.1.2 + 1)) := by
      calc _ ≤ (p.2.length + 1) * (16 * (p.1.1.length + p.1.2 + 1)) :=
            Nat.mul_le_mul_left _ hS_le
        _ = _ := by ring
    omega
  · simp only [S, encLookupState, length_encPair, encBits_apply, encBool_apply,
      List.length_singleton, List.length_nil, Nat.max_zero]
    have hL := Universal.length_encNat_le p.1.2
    omega

private abbrev CheckState := (List Bool × List Bool) × (ℕ × Bool)

private abbrev encCheckState : CheckState ↪ List Bool :=
  encPair (encPair encBits encBits) (encPair encNat encBool)

private def checkStep (P : List Bool × List Bool × List Bool → Bool)
    (p : CheckState × List Bool) : CheckState :=
  if p.1.2.2 && decide (p.2.length = p.1.2.1) then (p.1.1, (p.1.2.1, P (p.1.1.1, p.1.1.2, p.2)))
  else p.1

private lemma checkStep_const (P : List Bool × List Bool × List Bool → Bool)
    (st : CheckState) (z : List Bool) :
    (checkStep P (st, z)).1 = st.1 ∧ (checkStep P (st, z)).2.1 = st.2.1 := by
  unfold checkStep
  split_ifs <;> exact ⟨rfl, rfl⟩

private lemma checkFold_eq_true_iff (P : List Bool × List Bool × List Bool → Bool)
    (x y : List Bool) (L₀ : ℕ) (zs : List (List Bool)) :
    (zs.foldl (fun s z => checkStep P (s, z)) ((x, y), (L₀, true))).2.2 = true ↔
      ∀ z ∈ zs, z.length = L₀ → P (x, y, z) = true := by
  have hgen : ∀ (l : List (List Bool)) (b : Bool),
      (l.foldl (fun s z => checkStep P (s, z)) ((x, y), (L₀, b))).2.2 = true ↔
        (b = true ∧ ∀ z ∈ l, z.length = L₀ → P (x, y, z) = true) := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons z l ih =>
      intro b
      rw [List.foldl_cons]
      by_cases hb : b = true
      · subst hb
        by_cases hz : z.length = L₀
        · have hst : checkStep P (((x, y), (L₀, true)), z) = ((x, y), (L₀, P (x, y, z))) := by
            simp [checkStep, hz]
          rw [hst, ih]
          constructor
          · rintro ⟨hPz, hall⟩
            refine ⟨rfl, fun z' hz' hlen => ?_⟩
            rcases List.mem_cons.mp hz' with rfl | hz'
            · exact hPz
            · exact hall z' hz' hlen
          · rintro ⟨_, hall⟩
            exact ⟨hall z (List.mem_cons_self ..) hz,
              fun z' hz' hlen => hall z' (List.mem_cons_of_mem _ hz') hlen⟩
        · have hst : checkStep P (((x, y), (L₀, true)), z) = ((x, y), (L₀, true)) := by
            simp [checkStep, hz]
          rw [hst, ih]
          constructor
          · rintro ⟨_, hall⟩
            refine ⟨rfl, fun z' hz' hlen => ?_⟩
            rcases List.mem_cons.mp hz' with rfl | hz'
            · exact absurd hlen hz
            · exact hall z' hz' hlen
          · rintro ⟨_, hall⟩
            exact ⟨rfl, fun z' hz' hlen => hall z' (List.mem_cons_of_mem _ hz') hlen⟩
      · have hbf : b = false := Bool.eq_false_iff.mpr hb
        subst hbf
        have hst : checkStep P (((x, y), (L₀, false)), z) = ((x, y), (L₀, false)) := by
          simp [checkStep]
        rw [hst, ih]
        simp
  simpa using hgen zs true

private theorem computableInO_checkAllZ {t : ℕ → ℕ}
    {P : List Bool × List Bool × List Bool → Bool}
    (hP : ComputableInO P encTripleBits encBool
      (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length)
      (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length)) :
    ComputableInO
      (fun q : ((List Bool × List Bool) × ℕ) × List (List Bool) =>
        (q.2.foldl (fun s z => checkStep P (s, z)) (q.1.1, (q.1.2, true))).2.2)
      (encPair (encPair (encPair encBits encBits) encNat) (encList encBits)) encBool
      (fun q => (encPair (encPair (encPair encBits encBits) encNat) (encList encBits) q).length +
        (q.2.length + 1) * (q.1.1.1.length + t q.1.1.1.length + q.1.1.2.length + q.1.2 + 1))
      (fun q => (encPair (encPair (encPair encBits encBits) encNat) (encList encBits) q).length +
        t q.1.1.1.length + q.1.2 + 1) := by
  have hstepO : ComputableInO (checkStep P) (encPair encCheckState encBits) encCheckState
      (fun p => (encCheckState p.1).length + t p.1.1.1.length + p.2.length)
      (fun p => (encCheckState p.1).length + t p.1.1.1.length + p.2.length) := by
    have hst := ComputableInO.fst encCheckState encBits
    have hz := ComputableInO.snd encCheckState encBits
    have hxy :=
      (ComputableInO.fst (encPair encBits encBits) (encPair encNat encBool)).comp_linear hst
    have hLb :=
      (ComputableInO.snd (encPair encBits encBits) (encPair encNat encBool)).comp_linear hst
    have hx := (ComputableInO.fst encBits encBits).comp_linear hxy
    have hy := (ComputableInO.snd encBits encBits).comp_linear hxy
    have hL0 := (ComputableInO.fst encNat encBool).comp_linear hLb
    have hok := (ComputableInO.snd encNat encBool).comp_linear hLb
    have hlenEq := (computableInO_eq_linear encNat).comp
      ((ComputableInO.lengthNat.comp hz).prod hL0)
    have hcond : ComputableInO
        (fun p : CheckState × List Bool => p.1.2.2 && decide (p.2.length = p.1.2.1))
        (encPair encCheckState encBits) encBool
        (fun p => (encCheckState p.1).length + p.2.length)
        (fun p => (encCheckState p.1).length + p.2.length) := by
      refine (ComputableInO.and' hok hlenEq).mono 16 (fun p => ?_) (fun p => ?_) <;>
        · have := Universal.length_encNat_le p.2.length
          simp only [Function.comp_apply, encCheckState, length_encPair, encBits_apply]; omega
    have htrip := hx.prod (hy.prod hz)
    have hP_call := hP.comp htrip
    have hnew := hxy.prod (hL0.prod hP_call)
    refine (hcond.ite hnew hst).mono 16 (fun p => ?_) (fun p => ?_) <;>
      · simp only [Function.comp_apply, encCheckState, length_encPair, encBits_apply]
        split_ifs <;> omega
  obtain ⟨cN, ⟨kN, SN, _, tmN, htmN⟩, -⟩ := Internal.NormalForm.inO hstepO
  obtain ⟨cE, ⟨kE, SE, _, tmE, htmE⟩, -⟩ := Internal.NormalForm.inO
    (ComputableInO.constZero (encIn := encPair encCheckState encBits) (encMid := encUnit) ())
  obtain ⟨cF, ⟨kF, SF, _, tmF, htmF⟩, -⟩ := Internal.NormalForm.inO
    ((ComputableInO.snd encNat encBool).comp_linear
      (ComputableInO.snd (encPair encBits encBits) (encPair encNat encBool)))
  have hst_len : ∀ (q : CheckState × List (List Bool)) (j : ℕ),
      (encCheckState (streamState q.1 (checkStep P) q.2 j)).length =
        (encCheckState q.1).length := by
    intro q j
    have haux : ∀ (l : List (List Bool)) (s : CheckState),
        (l.foldl (fun a z => checkStep P (a, z)) s).1 = s.1 ∧
        (l.foldl (fun a z => checkStep P (a, z)) s).2.1 = s.2.1 := by
      intro l
      induction l with
      | nil => intro s; exact ⟨rfl, rfl⟩
      | cons z l ihl =>
        intro s
        obtain ⟨h1, h2⟩ := checkStep_const P s z
        obtain ⟨hA, hB⟩ := ihl (checkStep P (s, z))
        exact ⟨hA.trans h1, hB.trans h2⟩
    obtain ⟨hA, hB⟩ := haux (q.2.take j) q.1
    rw [streamState]
    simp only [encCheckState, length_encPair, encBits_apply, encBool_apply, List.length_singleton,
      hA, hB]
  have hst_x : ∀ (q : CheckState × List (List Bool)) (j : ℕ),
      (streamState q.1 (checkStep P) q.2 j).1.1 = q.1.1.1 := by
    intro q j
    have haux : ∀ (l : List (List Bool)) (s : CheckState),
        (l.foldl (fun a z => checkStep P (a, z)) s).1 = s.1 := by
      intro l
      induction l with
      | nil => intro s; rfl
      | cons z l ihl => intro s; exact (ihl _).trans (checkStep_const P s z).1
    exact congrArg Prod.fst (haux (q.2.take j) q.1)
  let g : CheckState × List (List Bool) → Bool :=
    fun q => (q.2.foldl (fun s z => checkStep P (s, z)) q.1).2.2
  let D := cN + cE + cF + 4
  obtain ⟨c, ⟨kC, SC, hfinC, tmC, htmC⟩⟩ := ComputableTidilyInTimeAndSpace.streamFold_pair_sum
    (g := g) (encIn := encPair encCheckState (encList encBits)) (encOut := encBool)
    (encA := encBits) (encS := encCheckState) (encE := encUnit) (encF := encBool)
    Internal.NativeCompiler.frameValueReader
    (fun a => frame a) (fun a => frame_ne_nil a)
    (fun a rest => Internal.NativeCompiler.read_frameValueReader a rest)
    Prod.fst Prod.snd (fun _ => rfl)
    ⟨kN, SN, inferInstance, tmN, htmN⟩
    ⟨kE, SE, inferInstance, tmE, htmE⟩
    ⟨kF, SF, inferInstance, tmF, htmF⟩
    (fun q => by
      have hemit : ∀ (s : CheckState) (l : List (List Bool)),
          streamEmit (checkStep P) (fun _ => encUnit ()) s l = [] := by
        intro s l
        induction l generalizing s with
        | nil => rfl
        | cons z l ihl => exact ihl _
      rw [hemit, List.nil_append]
      simp only [g, streamState, List.take_length, Function.comp_apply])
    (roundCost := fun q j =>
      4 * D * ((encCheckState q.1).length + t q.1.1.1.length + q.2[j]!.length + 1))
    (sMax := fun q =>
      4 * D * ((encCheckState q.1).length + t q.1.1.1.length + (encList encBits q.2).length + 1))
    (lMax := fun q => (encCheckState q.1).length + (encList encBits q.2).length)
    (fun q j hj => by
      have h0 := hst_len q j
      have h1 := hst_len q (j + 1)
      have hx0 := hst_x q j
      have hpair : (encPair encCheckState encBits
          (streamState q.1 (checkStep P) q.2 j, q.2[j])).length =
          2 * (encCheckState (streamState q.1 (checkStep P) q.2 j)).length + 1 + q.2[j].length := by
        simp [encBits_apply]
      have hget : q.2[j]! = q.2[j] := by simp [hj]
      rw [hget, hpair, h0, h1, hx0]
      simp only [encBits_apply, D]
      nlinarith)
    (fun q j hj => by
      have h0 := hst_len q j
      have hx0 := hst_x q j
      have ha := length_le_encList_of_mem encBits (List.getElem_mem hj)
      simp only [encBits_apply] at ha
      rw [h0, hx0]
      simp only [D]
      nlinarith)
    (fun q j _ => by rw [hst_len q j]; exact Nat.le_add_right _ _)
    (fun q j hj => by
      have ha := length_le_encList_of_mem encBits (List.getElem_mem hj)
      simp only [encBits_apply] at ha ⊢
      omega)
  have hfoldO : ComputableInO g (encPair encCheckState (encList encBits)) encBool
      (fun q => (encPair encCheckState (encList encBits) q).length +
        (q.2.length + 1) * ((encCheckState q.1).length + t q.1.1.1.length + 1))
      (fun q => (encPair encCheckState (encList encBits) q).length + t q.1.1.1.length + 1) := by
    refine ComputableInO.of_bounds
      ⟨kC, SC, hfinC, tmC, fun q => (htmC q).computesInTimeAndSpace⟩
      (c * (12 * D + 10) + 1) (fun q => ?_) (fun q => ?_) (fun q => ?_)
    · have hstF := hst_len q q.2.length
      have hlist : (encList encBits q.2).length ≤
          (encPair encCheckState (encList encBits) q).length := by simp
      have hst_le : (encCheckState q.1).length ≤
          (encPair encCheckState (encList encBits) q).length := by
        have := length_encPair (enc₁ := encCheckState) (enc₂ := encList encBits) q; omega
      have hsum : ∑ j ∈ Finset.range q.2.length,
            4 * D * ((encCheckState q.1).length + t q.1.1.1.length + q.2[j]!.length + 1) ≤
          4 * D * (q.2.length * ((encCheckState q.1).length + t q.1.1.1.length + 1) +
            (encList encBits q.2).length) := by
        rw [← Finset.mul_sum]
        refine Nat.mul_le_mul_left (4 * D) ?_
        calc ∑ j ∈ Finset.range q.2.length,
              ((encCheckState q.1).length + t q.1.1.1.length + q.2[j]!.length + 1)
            = (∑ _ ∈ Finset.range q.2.length,
                ((encCheckState q.1).length + t q.1.1.1.length + 1)) +
              (∑ j ∈ Finset.range q.2.length, q.2[j]!.length) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun _ _ => by omega
          _ ≤ q.2.length * ((encCheckState q.1).length + t q.1.1.1.length + 1) +
              (encList encBits q.2).length := by
                rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
                exact Nat.add_le_add_left (sum_getElem_length_le_encList q.2) _
      set E := (encPair encCheckState (encList encBits) q).length
      set ProdTerm := (q.2.length + 1) * ((encCheckState q.1).length + t q.1.1.1.length + 1)
      have hqP : q.2.length * ((encCheckState q.1).length + t q.1.1.1.length + 1) ≤ ProdTerm := by
        dsimp [ProdTerm]; nlinarith
      have hcf : cF * ((encCheckState (streamState q.1 (checkStep P) q.2
          q.2.length)).length + 1) ≤ D * (E + 1) := by
        rw [hstF]
        exact Nat.mul_le_mul (by dsimp [D]; omega) (Nat.add_le_add_right hst_le 1)
      have hinner : cF * ((encCheckState (streamState q.1 (checkStep P) q.2
          q.2.length)).length + 1) + E + (∑ j ∈ Finset.range q.2.length,
            4 * D * ((encCheckState q.1).length + t q.1.1.1.length + q.2[j]!.length + 1)) +
          ((encCheckState q.1).length + (encList encBits q.2).length) + 1 ≤
          (12 * D + 10) * (E + ProdTerm + 1) := by nlinarith
      have hmul := Nat.mul_le_mul_left c hinner
      rw [← Nat.mul_assoc] at hmul
      exact hmul.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · have hstF := hst_len q q.2.length
      have hlist : (encList encBits q.2).length ≤
          (encPair encCheckState (encList encBits) q).length := by simp
      have hst_le : (encCheckState q.1).length ≤
          (encPair encCheckState (encList encBits) q).length := by
        have := length_encPair (enc₁ := encCheckState) (enc₂ := encList encBits) q; omega
      set E := (encPair encCheckState (encList encBits) q).length
      have hcf : cF * ((encCheckState (streamState q.1 (checkStep P) q.2
          q.2.length)).length + 1) ≤ D * (E + 1) := by
        rw [hstF]
        exact Nat.mul_le_mul (by dsimp [D]; omega) (Nat.add_le_add_right hst_le 1)
      have hinner : cF * ((encCheckState (streamState q.1 (checkStep P) q.2
          q.2.length)).length + 1) +
          4 * D * ((encCheckState q.1).length + t q.1.1.1.length +
            (encList encBits q.2).length + 1) +
          ((encCheckState q.1).length + (encList encBits q.2).length) + 1 ≤
          (12 * D + 10) * (E + t q.1.1.1.length + 1 + 1) := by nlinarith
      have hmul := Nat.mul_le_mul_left c hinner
      rw [← Nat.mul_assoc] at hmul
      exact hmul.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · simp only [encBool_apply, List.length_singleton]
      exact (by omega : 1 ≤ (encPair encCheckState (encList encBits) q).length +
          t q.1.1.1.length + 1 + 1).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  let encInC := encPair (encPair (encPair encBits encBits) encNat) (encList encBits)
  have hinit : ComputableInO
      (fun q : ((List Bool × List Bool) × ℕ) × List (List Bool) => ((q.1.1, (q.1.2, true)), q.2))
      encInC (encPair encCheckState (encList encBits))
      (fun q => (encInC q).length) (fun q => (encInC q).length) := by
    have hq1 := ComputableInO.fst (encPair (encPair encBits encBits) encNat) (encList encBits)
    have hq2 := ComputableInO.snd (encPair (encPair encBits encBits) encNat) (encList encBits)
    have hxy := (ComputableInO.fst (encPair encBits encBits) encNat).comp_linear hq1
    have hL0 := (ComputableInO.snd (encPair encBits encBits) encNat).comp_linear hq1
    have ht0 := ComputableInO.constZero (encIn := encInC) (encMid := encBool) true
    exact ((hxy.prod (hL0.prod ht0)).prod hq2).mono 4
      (fun _ => by dsimp only [encInC]; omega) (fun _ => by dsimp only [encInC]; omega)
  refine (hfoldO.comp hinit).mono 32 (fun q => ?_) (fun q => ?_)
  · simp only [encInC, encCheckState, length_encPair, encBits_apply, encBool_apply,
      List.length_singleton]
    have hL := Universal.length_encNat_le q.1.2
    have h1 : 2 * (2 * q.1.1.1.length + 1 + q.1.1.2.length) + 1 +
        (2 * (encNat q.1.2).length + 1 + 1) + t q.1.1.1.length + 1 ≤
        8 * (q.1.1.1.length + t q.1.1.1.length + q.1.1.2.length + q.1.2 + 1) := by omega
    have hmul : (q.2.length + 1) * (2 * (2 * q.1.1.1.length + 1 + q.1.1.2.length) + 1 +
        (2 * (encNat q.1.2).length + 1 + 1) + t q.1.1.1.length + 1) ≤
        8 * ((q.2.length + 1) *
          (q.1.1.1.length + t q.1.1.1.length + q.1.1.2.length + q.1.2 + 1)) := by
      calc _ ≤ (q.2.length + 1) *
            (8 * (q.1.1.1.length + t q.1.1.1.length + q.1.1.2.length + q.1.2 + 1)) :=
            Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    omega
  · simp only [encInC, encCheckState, length_encPair, encBits_apply, encBool_apply,
      List.length_singleton]
    omega

/-! ### Oblivious simulation of `S₂TIME[t]` with a `t`-uniformly-sparse extension -/

private lemma length_encList_bits_le (l : List (List Bool)) (M : ℕ)
    (hM : ∀ w ∈ l, w.length ≤ M) :
    (encList encBits l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => simp [encList_nil]
  | cons a l ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons, encBits_apply]
    have ha : a.length ≤ M := hM a (List.mem_cons_self ..)
    have hl := ih fun w hw => hM w (List.mem_cons_of_mem _ hw)
    have : (l.length + 1) * (2 * M + 1) = l.length * (2 * M + 1) + (2 * M + 1) := by ring
    omega

private lemma amgm_prod_bound {B T Y C₀ x L₀ t Cs cℓ a : ℕ}
    (hTsq : T ^ 2 ≤ Y) (hx : x ≤ C₀ * t + C₀) (hB : B = Cs * T + Cs) (hL₀ : L₀ = cℓ * T + cℓ)
    (ha : a ≤ 2) :
    (B + 1) * (x + t + a * L₀ + 1) ≤
      (Cs + 1) * (C₀ + 2 * cℓ + 1) * (4 * Y + 2 * t ^ 2 + 1) := by
  have hB1 : B + 1 ≤ (Cs + 1) * (T + 1) := by rw [hB]; nlinarith
  have hR : x + t + a * L₀ + 1 ≤ (C₀ + 2 * cℓ + 1) * (T + t + 1) := by
    have haL : a * L₀ ≤ 2 * (cℓ * T + cℓ) := by rw [hL₀]; exact Nat.mul_le_mul_right _ ha
    nlinarith
  have hAMGM : (T + 1) * (T + t + 1) ≤ 4 * Y + 2 * t ^ 2 + 1 := by
    have hTt : 2 * T * t ≤ T ^ 2 + t ^ 2 := by
      rcases le_total T t with h | h <;> nlinarith
    have hT1 : T ≤ T ^ 2 := by nlinarith
    have ht1 : t ≤ t ^ 2 := by nlinarith
    nlinarith
  calc (B + 1) * (x + t + a * L₀ + 1)
      ≤ ((Cs + 1) * (T + 1)) * ((C₀ + 2 * cℓ + 1) * (T + t + 1)) := Nat.mul_le_mul hB1 hR
    _ = (Cs + 1) * (C₀ + 2 * cℓ + 1) * ((T + 1) * (T + t + 1)) := by ring
    _ ≤ (Cs + 1) * (C₀ + 2 * cℓ + 1) * (4 * Y + 2 * t ^ 2 + 1) :=
      Nat.mul_le_mul_left _ hAMGM

private def o2HeaderOk (F : List Bool → Bool) (q : List Bool × List Bool × List Bool) : Bool :=
  F q.1

private def o2TruncY (c' Cs : ℕ) (q : List Bool × List Bool × List Bool) : List (List Bool) :=
  (parseFramedList (extractFirstFramed q.2.1)).take (Cs * invQuad c' q.2.1.length + Cs)

private def o2TruncZ (c' Cs : ℕ) (q : List Bool × List Bool × List Bool) : List (List Bool) :=
  (parseFramedList (extractFirstFramed q.2.2)).take (Cs * invQuad c' q.2.1.length + Cs)

private def o2LookupRes (c' cℓ Cs : ℕ) (q : List Bool × List Bool × List Bool) : Bool × List Bool :=
  ((o2TruncY c' Cs q).foldl (fun s e => lookupStep (s, e))
    ((q.1, cℓ * invQuad c' q.2.1.length + cℓ), (false, []))).2

private def o2SimVerifier (c' cℓ Cs : ℕ) (F : List Bool → Bool)
    (P : List Bool × List Bool × List Bool → Bool) (q : List Bool × List Bool × List Bool) :
    Bool :=
  if o2HeaderOk F q then
    let res := o2LookupRes c' cℓ Cs q
    if res.1 then
      ((o2TruncZ c' Cs q).foldl (fun s z => checkStep P (s, z))
        ((q.1, res.2), (cℓ * invQuad c' q.2.1.length + cℓ, true))).2.2
    else false
  else false

private theorem computableInO_affine_encNat (a : ℕ) :
    ComputableInO (fun n : ℕ => a * n + a) encNat encNat (fun n => n + 1) (fun n => n + 1) :=
  computableInO_of_computableInPolyTime_encNat
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const a) ComputableInPolyTime.id')
      (ComputableInPolyTime.const a))

private theorem computableInO_o2SimVerifier {t : ℕ → ℕ} {L' : Language Bool}
    {P : List Bool × List Bool × List Bool → Bool} {C₀ : ℕ} (c' cℓ Cs : ℕ) (hc' : 1 ≤ c')
    (hC₀ : ∀ x : List Bool, x ∈ L' → x.length ≤ C₀ * t x.length + C₀)
    (hF_O : ComputableInO (indicator (L' : Set (List Bool))) encBits encBool
      (fun x => t (encBits x).length) (fun x => t (encBits x).length))
    (hP : ComputableInO P encTripleBits encBool
      (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length)
      (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length)) :
    ComputableInO (o2SimVerifier c' cℓ Cs (indicator (L' : Set (List Bool))) P)
      encTripleBits encBool
      (fun q => q.1.length + t q.1.length ^ 2 + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + t q.1.length ^ 2 + q.2.1.length + q.2.2.length) := by
  let F : List Bool → Bool := indicator (L' : Set (List Bool))
  let Tfn : List Bool × List Bool × List Bool → ℕ := fun q => invQuad c' q.2.1.length
  let Bfn : List Bool × List Bool × List Bool → ℕ := fun q => Cs * Tfn q + Cs
  let L0fn : List Bool × List Bool × List Bool → ℕ := fun q => cℓ * Tfn q + cℓ
  have hT_le : ∀ w : List Bool, invQuad c' w.length ≤ w.length := fun w => by
    have hsq : (invQuad c' w.length) ^ 2 ≤ w.length := invQuad_sq_le hc'
    have hlin : invQuad c' w.length ≤ (invQuad c' w.length) ^ 2 := by nlinarith
    exact hlin.trans hsq
  have hx := ComputableInO.fst encBits (encPair encBits encBits)
  have hyz := ComputableInO.snd encBits (encPair encBits encBits)
  have hy := (ComputableInO.fst encBits encBits).comp_linear hyz
  have hz := (ComputableInO.snd encBits encBits).comp_linear hyz
  have hT : ComputableInO Tfn encTripleBits encNat
      (fun q => q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.2.1.length + q.2.2.length) := by
    refine ((computableInO_invQuad_length c').comp hy).mono 4 (fun q => ?_) (fun q => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encBits_apply]; omega
  have hB : ComputableInO Bfn encTripleBits encNat
      (fun q => q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.2.1.length + q.2.2.length) := by
    refine ((computableInO_affine_encNat Cs).comp hT).mono 4 (fun q => ?_) (fun q => ?_) <;>
      · have := hT_le q.2.1; dsimp only [Tfn]; omega
  have hL0 : ComputableInO L0fn encTripleBits encNat
      (fun q => q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.2.1.length + q.2.2.length) := by
    refine ((computableInO_affine_encNat cℓ).comp hT).mono 4 (fun q => ?_) (fun q => ?_) <;>
      · have := hT_le q.2.1; dsimp only [Tfn]; omega
  have hhdr : ComputableInO (o2HeaderOk F) encTripleBits encBool
      (fun q => q.1.length + t q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + t q.1.length + q.2.1.length + q.2.2.length) := by
    refine (hF_O.comp hx).mono 4 (fun q => ?_) (fun q => ?_) <;>
      · simp only [length_encPair, encBits_apply]; omega
  have hparseY : ComputableInO
      (fun q : List Bool × List Bool × List Bool => parseFramedList (extractFirstFramed q.2.1))
      encTripleBits (encList encBits) (fun q => q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.2.1.length + q.2.2.length) := by
    refine ((computableInO_parseFramedList.comp computableInO_extractFirstFramed).comp hy).mono 8
      (fun q => ?_) (fun q => ?_) <;>
      · have := length_extractFirstFramed_le q.2.1
        simp only [Function.comp_apply, length_encPair, encBits_apply]; omega
  have hparseZ : ComputableInO
      (fun q : List Bool × List Bool × List Bool => parseFramedList (extractFirstFramed q.2.2))
      encTripleBits (encList encBits) (fun q => q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.2.1.length + q.2.2.length) := by
    refine ((computableInO_parseFramedList.comp computableInO_extractFirstFramed).comp hz).mono 8
      (fun q => ?_) (fun q => ?_) <;>
      · have := length_extractFirstFramed_le q.2.2
        simp only [Function.comp_apply, length_encPair, encBits_apply]; omega
  have hBmul : ∀ w : List Bool,
      (Cs * invQuad c' w.length + Cs) * ((encNat (Cs * invQuad c' w.length + Cs)).length + 1) ≤
        2 * (Cs + 1) ^ 2 * (w.length + 1) := fun w => by
    have hsq : (invQuad c' w.length) ^ 2 ≤ w.length := invQuad_sq_le hc'
    have hlen := Universal.length_encNat_le (Cs * invQuad c' w.length + Cs)
    have hB1 : Cs * invQuad c' w.length + Cs ≤ (Cs + 1) * (invQuad c' w.length + 1) := by
      nlinarith
    have hB2 : Cs * invQuad c' w.length + Cs + 1 ≤ (Cs + 1) * (invQuad c' w.length + 1) := by
      nlinarith
    have hsq2 : (invQuad c' w.length + 1) ^ 2 ≤ 2 * (w.length + 1) := by nlinarith
    calc (Cs * invQuad c' w.length + Cs) *
          ((encNat (Cs * invQuad c' w.length + Cs)).length + 1)
        ≤ (Cs * invQuad c' w.length + Cs) * (Cs * invQuad c' w.length + Cs + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ ((Cs + 1) * (invQuad c' w.length + 1)) * ((Cs + 1) * (invQuad c' w.length + 1)) :=
          Nat.mul_le_mul hB1 hB2
      _ = (Cs + 1) ^ 2 * (invQuad c' w.length + 1) ^ 2 := by ring
      _ ≤ (Cs + 1) ^ 2 * (2 * (w.length + 1)) := Nat.mul_le_mul_left _ hsq2
      _ = 2 * (Cs + 1) ^ 2 * (w.length + 1) := by ring
  let K_tr : ℕ := 8 * (Cs + 1) ^ 2 + 32
  have htrunc_bd : ∀ (w1 w2 : List Bool),
      (encPair encNat (encList encBits)
        (Cs * invQuad c' w1.length + Cs, parseFramedList (extractFirstFramed w2))).length +
        (Cs * invQuad c' w1.length + Cs) *
          ((encNat (Cs * invQuad c' w1.length + Cs)).length + 1) ≤
        K_tr * (w1.length + w2.length + 1) := by
    intro w1 w2
    have h1 := length_encList_parseFramedList_le (extractFirstFramed w2)
    have h2 := length_extractFirstFramed_le w2
    have h3 := hBmul w1
    have h4 := Universal.length_encNat_le (Cs * invQuad c' w1.length + Cs)
    have h5 := hT_le w1
    set A := (Cs + 1) ^ 2 * (w1.length + w2.length + 1)
    have h6 : 2 * (Cs * invQuad c' w1.length + Cs) ≤ 2 * A := by
      have hB1 : Cs * invQuad c' w1.length + Cs ≤ (Cs + 1) * (w1.length + 1) := by nlinarith
      have hB2 : Cs + 1 ≤ (Cs + 1) ^ 2 := by nlinarith
      calc 2 * (Cs * invQuad c' w1.length + Cs)
          ≤ 2 * ((Cs + 1) * (w1.length + 1)) := by omega
        _ ≤ 2 * ((Cs + 1) ^ 2 * (w1.length + w2.length + 1)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul hB2 (by omega))
    have h3' : (Cs * invQuad c' w1.length + Cs) *
        ((encNat (Cs * invQuad c' w1.length + Cs)).length + 1) ≤ 2 * A :=
      h3.trans (by calc 2 * (Cs + 1) ^ 2 * (w1.length + 1)
          ≤ 2 * (Cs + 1) ^ 2 * (w1.length + w2.length + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * A := by dsimp [A]; ring)
    have hK_eq : 8 * A + 32 * (w1.length + w2.length + 1) = K_tr * (w1.length + w2.length + 1) := by
      dsimp [A, K_tr]; ring
    simp only [length_encPair]; omega
  have htruncY : ComputableInO (o2TruncY c' Cs) encTripleBits (encList encBits)
      (fun q => q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.2.1.length + q.2.2.length) := by
    refine (computableInO_takeFramedList.comp (hB.prod hparseY)).mono (2 * K_tr + 16) ?_ ?_ <;>
      · intro q; have hbd := htrunc_bd q.2.1 q.2.1
        have hmul : K_tr * (q.2.1.length + q.2.1.length + 1) ≤
            K_tr * (2 * (q.1.length + q.2.1.length + q.2.2.length + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        have hlin : K_tr * (2 * (q.1.length + q.2.1.length + q.2.2.length + 1)) +
            16 * (q.1.length + q.2.1.length + q.2.2.length + 1) =
            (2 * K_tr + 16) * (q.1.length + q.2.1.length + q.2.2.length + 1) := by ring
        dsimp only [Bfn, Tfn] at *; omega
  have htruncZ : ComputableInO (o2TruncZ c' Cs) encTripleBits (encList encBits)
      (fun q => q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.2.1.length + q.2.2.length) := by
    refine (computableInO_takeFramedList.comp (hB.prod hparseZ)).mono (2 * K_tr + 16) ?_ ?_ <;>
      · intro q; have hbd := htrunc_bd q.2.1 q.2.2
        have hmul : K_tr * (q.2.1.length + q.2.2.length + 1) ≤
            K_tr * (2 * (q.1.length + q.2.1.length + q.2.2.length + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        have hlin : K_tr * (2 * (q.1.length + q.2.1.length + q.2.2.length + 1)) +
            16 * (q.1.length + q.2.1.length + q.2.2.length + 1) =
            (2 * K_tr + 16) * (q.1.length + q.2.1.length + q.2.2.length + 1) := by ring
        dsimp only [Bfn, Tfn] at *; omega
  have hx_lin : ComputableInO (fun q : List Bool × List Bool × List Bool => q.1)
      encTripleBits encBits (fun q => q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.2.1.length + q.2.2.length) :=
    hx.mono 4 (fun q => by simp only [length_encPair, encBits_apply]; omega)
      (fun q => by simp only [length_encPair, encBits_apply]; omega)
  have hlookup : ComputableInO (o2LookupRes c' cℓ Cs) encTripleBits (encPair encBool encBits)
      (fun q => q.1.length + q.2.1.length + q.2.2.length +
        (Bfn q + 1) * (q.1.length + L0fn q + 1))
      (fun q => q.1.length + q.2.1.length + q.2.2.length + L0fn q + 1) := by
    have hencT : ∀ q : List Bool × List Bool × List Bool,
        (encList encBits (o2TruncY c' Cs q)).length ≤ q.2.1.length + 2 := fun q =>
      (length_encList_take_le encBits _ _).trans ((length_encList_parseFramedList_le _).trans
        (Nat.add_le_add_right (length_extractFirstFramed_le q.2.1) 2))
    refine (computableInO_lookupTable.comp ((hx_lin.prod hL0).prod htruncY)).mono
      (4 * cℓ + 16) (fun q => ?_) (fun q => ?_)
    · simp only [length_encPair, encBits_apply]
      have hmul : ((o2TruncY c' Cs q).length + 1) * (q.1.length + L0fn q + 1) ≤
          (Bfn q + 1) * (q.1.length + L0fn q + 1) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right (List.length_take_le _ _) 1)
      have hT_enc := hencT q; have hLn := Universal.length_encNat_le (L0fn q)
      have hT1 := hT_le q.2.1; set E := q.1.length + q.2.1.length + q.2.2.length
      have hL_bd : 4 * L0fn q ≤ 4 * cℓ * (E + 1) := by dsimp [L0fn, Tfn, E]; nlinarith
      have hP1 : (Bfn q + 1) * (q.1.length + L0fn q + 1) ≤
          (4 * cℓ + 16) * ((Bfn q + 1) * (q.1.length + L0fn q + 1)) :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hR : 4 * cℓ * (E + 1) + 16 * (E + 1) +
            (4 * cℓ + 16) * ((Bfn q + 1) * (q.1.length + L0fn q + 1)) =
          (4 * cℓ + 16) * (E + (Bfn q + 1) * (q.1.length + L0fn q + 1) + 1) := by ring
      omega
    · simp only [length_encPair, encBits_apply]
      have hT_enc := hencT q; have hLn := Universal.length_encNat_le (L0fn q)
      have hT1 := hT_le q.2.1; set E := q.1.length + q.2.1.length + q.2.2.length
      have hL_bd : 4 * L0fn q ≤ 4 * cℓ * (E + 1) := by dsimp [L0fn, Tfn, E]; nlinarith
      have hR : 4 * cℓ * (E + 1) + 16 * (E + 1) ≤ (4 * cℓ + 16) * (E + L0fn q + 1 + 1) :=
        (by ring : 4 * cℓ * (E + 1) + 16 * (E + 1) = (4 * cℓ + 16) * (E + 1)).trans_le
          (Nat.mul_le_mul_left _ (by omega))
      omega
  have hlookupFst := (ComputableInO.fst encBool encBits).comp_linear hlookup
  have hlookupSnd := (ComputableInO.snd encBool encBits).comp_linear hlookup
  have hcheckAll := (computableInO_checkAllZ hP).comp
    (((hx_lin.prod hlookupSnd).prod hL0).prod htruncZ)
  have hinner := hlookupFst.ite hcheckAll (ComputableInO.constZero false)
  have hV_ite := hhdr.ite hinner (ComputableInO.constZero false)
  let K_prod : ℕ := (Cs + 1) * (C₀ + 2 * cℓ + 1) * 4
  let K : ℕ := 64 * K_prod + 64 * cℓ + 128
  let Sfn : List Bool × List Bool × List Bool → ℕ :=
    fun q => q.1.length + t q.1.length ^ 2 + q.2.1.length + q.2.2.length
  have hAux : ∀ q : List Bool × List Bool × List Bool,
      t q.1.length ≤ t q.1.length ^ 2 ∧
      L0fn q ≤ cℓ * q.2.1.length + cℓ ∧
      (encNat (L0fn q)).length ≤ L0fn q ∧
      (encList encBits (o2TruncZ c' Cs q)).length ≤ q.2.2.length + 2 ∧
      16 * L0fn q ≤ 16 * cℓ * (Sfn q + 1) ∧
      16 * cℓ * (Sfn q + 1) + 128 * (Sfn q + 1) ≤ K * (Sfn q + 1) := fun q =>
    ⟨by nlinarith, by have := hT_le q.2.1; dsimp [L0fn, Tfn]; nlinarith,
      Universal.length_encNat_le _,
      (length_encList_take_le encBits _ _).trans ((length_encList_parseFramedList_le _).trans
        (Nat.add_le_add_right (length_extractFirstFramed_le q.2.2) 2)),
      by have hL1 : L0fn q ≤ cℓ * (q.2.1.length + 1) := by
           have := hT_le q.2.1; dsimp [L0fn, Tfn]; nlinarith
         calc 16 * L0fn q ≤ 16 * (cℓ * (q.2.1.length + 1)) := by omega
           _ = 16 * cℓ * (q.2.1.length + 1) := by ring
           _ ≤ 16 * cℓ * (Sfn q + 1) := Nat.mul_le_mul_left _ (by dsimp [Sfn]; omega),
      (by ring : 16 * cℓ * (Sfn q + 1) + 128 * (Sfn q + 1) =
          (16 * cℓ + 128) * (Sfn q + 1)).trans_le
        (Nat.mul_le_mul_right _ (by dsimp [K]; omega))⟩
  refine hV_ite.mono K (fun q => ?_) (fun q => ?_)
  · simp only [Function.comp_apply, length_encPair, encBits_apply]
    obtain ⟨ht_le, hL_bd, hLn, hencTZ, hL_S, hKlin⟩ := hAux q
    have hqS : q.1.length + t q.1.length + q.2.1.length + q.2.2.length ≤ Sfn q := by
      dsimp [Sfn]; omega
    have hKprod : 3 * (K_prod * (q.2.1.length + t q.1.length ^ 2 + 1)) +
        16 * cℓ * (Sfn q + 1) + 128 * (Sfn q + 1) ≤ K * (Sfn q + 1) := by
      have h2 : K_prod * (q.2.1.length + t q.1.length ^ 2 + 1) ≤ K_prod * (Sfn q + 1) :=
        Nat.mul_le_mul_left _ (by dsimp [Sfn]; omega)
      have hle : (3 * K_prod + 16 * cℓ + 128) * (Sfn q + 1) ≤ K * (Sfn q + 1) :=
        Nat.mul_le_mul_right _ (by dsimp [K]; omega)
      calc 3 * (K_prod * (q.2.1.length + t q.1.length ^ 2 + 1)) +
            16 * cℓ * (Sfn q + 1) + 128 * (Sfn q + 1)
          ≤ 3 * (K_prod * (Sfn q + 1)) + 16 * cℓ * (Sfn q + 1) + 128 * (Sfn q + 1) := by omega
        _ = (3 * K_prod + 16 * cℓ + 128) * (Sfn q + 1) := by ring
        _ ≤ K * (Sfn q + 1) := hle
    by_cases hh : o2HeaderOk F q = true
    · simp only [hh, ↓reduceIte]
      have hxL' : q.1 ∈ L' := by
        have hF1 : indicator (L' : Set (List Bool)) q.1 = true := hh
        simp only [indicator, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not] at hF1
        exact hF1
      have hTsq : (Tfn q) ^ 2 ≤ q.2.1.length := invQuad_sq_le hc'
      have hK4 : (Cs + 1) * (C₀ + 2 * cℓ + 1) * (4 * q.2.1.length + 2 * t q.1.length ^ 2 + 1) ≤
          K_prod * (q.2.1.length + t q.1.length ^ 2 + 1) := by
        dsimp [K_prod]
        calc (Cs + 1) * (C₀ + 2 * cℓ + 1) * (4 * q.2.1.length + 2 * t q.1.length ^ 2 + 1)
            ≤ (Cs + 1) * (C₀ + 2 * cℓ + 1) * (4 * (q.2.1.length + t q.1.length ^ 2 + 1)) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = (Cs + 1) * (C₀ + 2 * cℓ + 1) * 4 * (q.2.1.length + t q.1.length ^ 2 + 1) := by ring
      have hprod1' : (Bfn q + 1) * (q.1.length + L0fn q + 1) ≤
          K_prod * (q.2.1.length + t q.1.length ^ 2 + 1) := by
        have h0 := amgm_prod_bound hTsq (hC₀ q.1 hxL') (rfl : Bfn q = Cs * Tfn q + Cs)
          (rfl : L0fn q = cℓ * Tfn q + cℓ) (by decide : 1 ≤ 2)
        exact ((Nat.mul_le_mul_left (Bfn q + 1) (by omega)).trans h0).trans hK4
      split_ifs with hf
      · have hresLen : (o2LookupRes c' cℓ Cs q).2.length = L0fn q :=
          ((lookupFold_spec q.1 (L0fn q) (o2TruncY c' Cs q)).1 hf).1
        have hlenTZ : (o2TruncZ c' Cs q).length ≤ Bfn q := List.length_take_le _ _
        have hprod2' : ((o2TruncZ c' Cs q).length + 1) *
            (q.1.length + t q.1.length + (o2LookupRes c' cℓ Cs q).2.length + L0fn q + 1) ≤
            K_prod * (q.2.1.length + t q.1.length ^ 2 + 1) := by
          rw [hresLen]
          have h0 := amgm_prod_bound hTsq (hC₀ q.1 hxL') (rfl : Bfn q = Cs * Tfn q + Cs)
            (rfl : L0fn q = cℓ * Tfn q + cℓ) (le_rfl : 2 ≤ 2)
          exact ((Nat.mul_le_mul (Nat.add_le_add_right hlenTZ 1) (by omega)).trans h0).trans hK4
        rw [hresLen] at hprod2' ⊢; dsimp [Sfn] at *; omega
      · dsimp [Sfn] at *; omega
    · simp only [hh, Bool.false_eq_true, ↓reduceIte]; dsimp [Sfn] at *; omega
  · simp only [Function.comp_apply, length_encPair, encBits_apply]
    obtain ⟨ht_le, hL_bd, hLn, hencTZ, hL_S, hKlin⟩ := hAux q
    have hqS : q.1.length + t q.1.length + q.2.1.length + q.2.2.length ≤ Sfn q := by
      dsimp [Sfn]; omega
    split_ifs with hh hf
    · have hresLen : (o2LookupRes c' cℓ Cs q).2.length = L0fn q :=
        ((lookupFold_spec q.1 (L0fn q) (o2TruncY c' Cs q)).1 hf).1
      rw [hresLen]; dsimp [Sfn] at *; omega
    · dsimp [Sfn] at *; omega
    · dsimp [Sfn] at *; omega

/-- **Oblivious simulation under a uniformly-sparse extension**: if `L ∈ S₂TIME[t]` and `L`
admits a `t`-uniformly-sparse extension `L' ∈ DTIME[t] ∩ SparseTime[t]`, then `L ∈ O₂TIME[t²]`. -/
theorem O2TIME_sq_of_S2TIME_of_uniformlySparseExtension {t : ℕ → ℕ} {L : Language Bool}
    (hL : L ∈ S2TIME t) (hext : HasUniformlySparseExtensionTime t L) :
    L ∈ O2TIME (fun n => t n ^ 2) := by
  classical
  obtain ⟨cℓ, P, hP, hY_S2, hZ_S2⟩ := mem_S2TIME_iff.mp hL
  obtain ⟨L', hsub, hL'_U⟩ := hext
  obtain ⟨hL'_D, hL'_S⟩ := mem_UniformlySparseTime_iff.mp hL'_U
  obtain ⟨Cs, hCs⟩ := mem_SparseTime_iff.mp hL'_S
  obtain ⟨C₀, hC₀⟩ := exists_length_le_of_mem_DTIME_of_sparse hL'_U
  have hF_O := computableInO_indicator_of_mem_DTIME (A := (L' : Set (List Bool))) hL'_D
  let F : List Bool → Bool := indicator (L' : Set (List Bool))
  let M : ℕ := (Cs + 1) * (4 * C₀ + 2 * cℓ + 3)
  let c' : ℕ := 8 * M + 1
  have hc' : 1 ≤ c' := by dsimp [c']; omega
  have hV_O : ComputableInO (o2SimVerifier c' cℓ Cs F P) encTripleBits encBool
      (fun q => q.1.length + t q.1.length ^ 2 + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + t q.1.length ^ 2 + q.2.1.length + q.2.2.length) :=
    computableInO_o2SimVerifier c' cℓ Cs hc' hC₀ hF_O hP
  refine mem_O2TIME_iff.mpr ⟨c', o2SimVerifier c' cℓ Cs F P, hV_O, fun n => ?_⟩
  by_cases hne : {w : List Bool | w ∈ L' ∧ w.length = n}.Nonempty
  · have hfinS : {w : List Bool | w ∈ L' ∧ w.length = n}.Finite :=
      (BitString.wordsOfLength n).finite_toSet.subset fun _ hw =>
        BitString.mem_wordsOfLength.mpr hw.2
    let xs : List (List Bool) := hfinS.toFinset.toList
    have hxs_mem : ∀ u, u ∈ xs ↔ u ∈ L' ∧ u.length = n := fun u => by
      simp [xs, hfinS.mem_toFinset]
    have hxs_len : xs.length = {w : List Bool | w ∈ L' ∧ w.length = n}.ncard := by
      simp only [xs, Finset.length_toList, Set.ncard_def, hfinS.encard_eq_coe_toFinset_card,
        ENat.toNat_natCast]
    obtain ⟨x₀, hx₀L', hx₀len⟩ := hne
    have hn_bd : n ≤ C₀ * t n + C₀ := by simpa [hx₀len] using hC₀ x₀ hx₀L'
    have hcard_bd : xs.length ≤ Cs * t n + Cs := by rw [hxs_len]; exact hCs n
    let L₀ : ℕ := cℓ * t n + cℓ
    let B : ℕ := Cs * t n + Cs
    let yWit : List Bool → List Bool := fun u =>
      if h : u ∈ L then (hY_S2 u h).choose else List.replicate (cℓ * t u.length + cℓ) false
    have hyWit_len : ∀ u, (yWit u).length = cℓ * t u.length + cℓ := fun u => by
      by_cases h : u ∈ L
      · simp only [yWit, dite_eq_left h]; exact (hY_S2 u h).choose_spec.1
      · simp only [yWit, dite_eq_right h, List.length_replicate]
    let zWit : List Bool → List Bool := fun u =>
      if h : u ∉ L then (hZ_S2 u h).choose else List.replicate (cℓ * t u.length + cℓ) false
    have hzWit_len : ∀ u, (zWit u).length = cℓ * t u.length + cℓ := fun u => by
      by_cases h : u ∉ L
      · simp only [zWit, dite_eq_left h]; exact (hZ_S2 u h).choose_spec.1
      · simp only [zWit, dite_eq_right h, List.length_replicate]
    let tableY : List (List Bool) := xs.map fun u => encPair encBits encBits (u, yWit u)
    let listZ : List (List Bool) := xs.map zWit
    let rawY := frame (encList encBits tableY)
    let rawZ := frame (encList encBits listZ)
    have hlen_sq : 2 * M * (t n + 1) ^ 2 + 1 ≤ c' * t n ^ 2 + c' := by
      have htsq : (t n + 1) ^ 2 ≤ 2 * t n ^ 2 + 2 := by nlinarith
      dsimp [c']; nlinarith
    have hxs_le : xs.length ≤ (Cs + 1) * (t n + 1) := by
      have hCs1 : Cs * t n + Cs = Cs * (t n + 1) := by ring
      have hCs2 : Cs * (t n + 1) ≤ (Cs + 1) * (t n + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hrawY_le : rawY.length ≤ c' * t n ^ 2 + c' := by
      let E := (2 * C₀ + cℓ + 1) * (t n + 1)
      have htable : (encList encBits tableY).length ≤ xs.length * (2 * E + 1) := by
        rw [show xs.length = tableY.length from (List.length_map ..).symm]
        refine length_encList_bits_le tableY E fun e he => ?_
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
        have hu_len : u.length = n := (hxs_mem u).mp hu |>.2
        simp only [length_encPair, encBits_apply, hyWit_len, hu_len]
        dsimp [E]; nlinarith
      have h2E1 : 2 * E + 1 ≤ (4 * C₀ + 2 * cℓ + 3) * (t n + 1) := by dsimp [E]; nlinarith
      have hprod : (encList encBits tableY).length ≤ M * (t n + 1) ^ 2 :=
        htable.trans ((Nat.mul_le_mul hxs_le h2E1).trans_eq (by dsimp [M]; ring))
      calc rawY.length = 2 * (encList encBits tableY).length + 1 := length_frame _
        _ ≤ 2 * (M * (t n + 1) ^ 2) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hprod) 1
        _ = 2 * M * (t n + 1) ^ 2 + 1 := by ring
        _ ≤ c' * t n ^ 2 + c' := hlen_sq
    have hrawZ_le : rawZ.length ≤ c' * t n ^ 2 + c' := by
      let E := cℓ * (t n + 1)
      have hlist : (encList encBits listZ).length ≤ xs.length * (2 * E + 1) := by
        rw [show xs.length = listZ.length from (List.length_map ..).symm]
        refine length_encList_bits_le listZ E fun z hz => ?_
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
        have hu_len : u.length = n := (hxs_mem u).mp hu |>.2
        rw [hzWit_len, hu_len]; dsimp [E]; nlinarith
      have h2E1 : 2 * E + 1 ≤ (4 * C₀ + 2 * cℓ + 3) * (t n + 1) := by dsimp [E]; nlinarith
      have hprod : (encList encBits listZ).length ≤ M * (t n + 1) ^ 2 :=
        hlist.trans ((Nat.mul_le_mul hxs_le h2E1).trans_eq (by dsimp [M]; ring))
      calc rawZ.length = 2 * (encList encBits listZ).length + 1 := length_frame _
        _ ≤ 2 * (M * (t n + 1) ^ 2) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hprod) 1
        _ = 2 * M * (t n + 1) ^ 2 + 1 := by ring
        _ ≤ c' * t n ^ 2 + c' := hlen_sq
    let Ystar := rawY ++ List.replicate (c' * t n ^ 2 + c' - rawY.length) false
    let Zstar := rawZ ++ List.replicate (c' * t n ^ 2 + c' - rawZ.length) false
    have hYstar_len : Ystar.length = c' * t n ^ 2 + c' := by
      simp only [Ystar, List.length_append, List.length_replicate]; omega
    have hZstar_len : Zstar.length = c' * t n ^ 2 + c' := by
      simp only [Zstar, List.length_append, List.length_replicate]; omega
    have hinvY : invQuad c' Ystar.length = t n := by
      rw [hYstar_len]; exact invQuad_exact hc'
    refine ⟨Ystar, Zstar, hYstar_len, hZstar_len, ?_, ?_⟩
    · intro x hx hxL z _
      have hxL' : x ∈ L' := hsub hxL
      have hFx : F x = true := by
        change (if x ∈ (L' : Set (List Bool)) then true else false) = true
        exact ite_eq_left hxL'
      have hhdr : o2HeaderOk F (x, Ystar, z) = true := by simp only [o2HeaderOk, hFx]
      have htrY : o2TruncY c' Cs (x, Ystar, z) = tableY := by
        simp only [o2TruncY, hinvY, Ystar, rawY, extractFirstFramed_frame_append,
          parseFramedList_encList]
        exact List.take_of_length_le (by dsimp [tableY]; rw [List.length_map]; exact hcard_bd)
      have hspecL := lookupFold_spec x L₀ (o2TruncY c' Cs (x, Ystar, z))
      have hx_xs : x ∈ xs := (hxs_mem x).mpr ⟨hxL', hx⟩
      have he_mem : encPair encBits encBits (x, yWit x) ∈ o2TruncY c' Cs (x, Ystar, z) := by
        rw [htrY]; exact List.mem_map.mpr ⟨x, hx_xs, rfl⟩
      have hfnd : (o2LookupRes c' cℓ Cs (x, Ystar, z)).1 = true := by
        unfold o2LookupRes; rw [hinvY]
        exact hspecL.2 _ he_mem (by simp [encPair_apply, extractFirstFramed_frame_append])
          (by simp [encPair_apply, dropFirstFramed_frame_append, hyWit_len, hx, L₀])
      have hspecL' : (o2LookupRes c' cℓ Cs (x, Ystar, z)).1 = true →
          (o2LookupRes c' cℓ Cs (x, Ystar, z)).2.length = L₀ ∧
            ∃ e ∈ o2TruncY c' Cs (x, Ystar, z),
              extractFirstFramed e = x ∧
                dropFirstFramed e = (o2LookupRes c' cℓ Cs (x, Ystar, z)).2 := by
        simpa [o2LookupRes, hinvY] using hspecL.1
      obtain ⟨_, e, he, hux, hvy⟩ := hspecL' hfnd
      rw [htrY] at he
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp he
      have hux' : u = x := by
        simpa [encPair_apply, extractFirstFramed_frame_append] using hux
      subst hux'
      have hres2 : (o2LookupRes c' cℓ Cs (u, Ystar, z)).2 = yWit u := by
        simpa [encPair_apply, dropFirstFramed_frame_append] using hvy.symm
      simp only [o2SimVerifier, hhdr, ↓reduceIte, hfnd, hinvY]
      rw [hres2, checkFold_eq_true_iff]
      intro w _ hw
      have hwu : w.length = cℓ * t u.length + cℓ := by rw [hw, hx]
      have hyEq : yWit u = (hY_S2 u hxL).choose := by simp [yWit, hxL]
      rw [hyEq]; exact (hY_S2 u hxL).choose_spec.2 w hwu
    · intro x hx hxnotL y hy
      by_cases hhdr : o2HeaderOk F (x, y, Zstar) = true
      · have hxL' : x ∈ L' := by
          have hF1 : indicator (L' : Set (List Bool)) x = true := hhdr
          simp only [indicator, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not] at hF1
          exact hF1
        have hinv_y : invQuad c' y.length = t n := by rw [hy]; exact invQuad_exact hc'
        simp only [o2SimVerifier, hhdr, ↓reduceIte, hinv_y]
        by_cases hfnd : (o2LookupRes c' cℓ Cs (x, y, Zstar)).1 = true
        · simp only [hfnd, ↓reduceIte]
          have hresLen : (o2LookupRes c' cℓ Cs (x, y, Zstar)).2.length = cℓ * t x.length + cℓ := by
            unfold o2LookupRes
            have h1 := ((lookupFold_spec x (cℓ * invQuad c' y.length + cℓ)
              (o2TruncY c' Cs (x, y, Zstar))).1 hfnd).1
            rw [h1, hinv_y, hx]
          have htrZ : o2TruncZ c' Cs (x, y, Zstar) = listZ := by
            simp only [o2TruncZ, hinv_y, Zstar, rawZ, extractFirstFramed_frame_append,
              parseFramedList_encList]
            exact List.take_of_length_le (by dsimp [listZ]; rw [List.length_map]; exact hcard_bd)
          rw [Bool.eq_false_iff, ne_eq, checkFold_eq_true_iff]
          intro hall
          have hx_xs : x ∈ xs := (hxs_mem x).mpr ⟨hxL', hx⟩
          have hz_mem : zWit x ∈ o2TruncZ c' Cs (x, y, Zstar) := by
            rw [htrZ]; exact List.mem_map.mpr ⟨x, hx_xs, rfl⟩
          have hPt := hall (zWit x) hz_mem (by rw [hzWit_len, hx])
          have hzEq : zWit x = (hZ_S2 x hxnotL).choose := by simp [zWit, hxnotL]
          have hPf := (hZ_S2 x hxnotL).choose_spec.2
            (o2LookupRes c' cℓ Cs (x, y, Zstar)).2 hresLen
          rw [← hzEq, hPt] at hPf
          exact Bool.noConfusion hPf
        · simp [hfnd]
      · simp [o2SimVerifier, hhdr]
  · refine ⟨List.replicate (c' * t n ^ 2 + c') false,
      List.replicate (c' * t n ^ 2 + c') false,
      List.length_replicate, List.length_replicate, ?_, ?_⟩
    · intro x hx hxL _ _
      exact absurd ⟨x, hsub hxL, hx⟩ hne
    · intro x hx _ y _
      have hxnotL' : x ∉ L' := fun h => hne ⟨x, h, hx⟩
      have hFx : F x = false := by
        change (if x ∈ (L' : Set (List Bool)) then true else false) = false
        exact ite_eq_right hxnotL'
      simp [o2SimVerifier, o2HeaderOk, hFx]

private theorem computableInO_pow_length (k : ℕ) :
    ComputableInO (fun x : List Bool => x.length ^ k) encBits encNat
      (fun x => x.length + 1) (fun x => x.length + 1) := by
  have hp : ComputableInPolyTime (fun n : ℕ => n ^ k) encNat encNat :=
    ComputableInPolyTime.binary_pow' ComputableInPolyTime.id' (ComputableInPolyTime.const k)
  exact ((computableInO_of_computableInPolyTime_encNat hp).comp ComputableInO.lengthNat).mono 2
    (fun _ => by omega) (fun _ => by omega)

/-- **`S₂P` with a uniformly-sparse extension collapses to `O₂P`**. -/
theorem O2P_of_S2P_of_uniformlySparseExtension {L : Language Bool}
    (hL : L ∈ S2P) (hext : HasUniformlySparseExtension L) : L ∈ O2P := by
  obtain ⟨k₁, hk₁⟩ := mem_S2P_iff.mp hL
  obtain ⟨k₂, hk₂⟩ := hasUniformlySparseExtension_iff_exists_poly.mp hext
  let k := max k₁ k₂
  have hpow : ∀ a n, a ≤ k → n ^ a ≤ 1 * n ^ k + 1 := fun a n ha => by
    rcases n with _ | m
    · rcases a with _ | a <;> simp
    · have := Nat.pow_le_pow_right (by omega : 0 < m + 1) ha; omega
  have ht₁ : ComputableInO (fun x : List Bool => x.length ^ k₁) encBits encNat
      (fun x => x.length + x.length ^ k) (fun x => x.length + x.length ^ k) :=
    (computableInO_pow_length k₁).mono 2 (fun _ => by omega) (fun _ => by omega)
  have hS2 : L ∈ S2TIME (fun n => n ^ k) :=
    S2TIME_mono_of_le_mul_add ht₁ (C := 1) (fun n => hpow k₁ n (le_max_left k₁ k₂)) hk₁
  have hExt : HasUniformlySparseExtensionTime (fun n => n ^ k) L :=
    hk₂.mono_of_le_mul_add (C := 1) fun n => hpow k₂ n (le_max_right k₁ k₂)
  refine mem_O2P_iff.mpr ⟨2 * k, ?_⟩
  rw [← O2TIME_congr_eq (fun n => show (n ^ k) ^ 2 = n ^ (2 * k) by rw [← pow_mul, mul_comm k 2])]
  exact O2TIME_sq_of_S2TIME_of_uniformlySparseExtension hS2 hExt

private lemma encNat_two_pow (r : ℕ) : encNat (2 ^ r) = List.replicate r false ++ [true] := by
  induction r with
  | zero => simp [encNat_apply]
  | succ r ih =>
    simp only [encNat_apply, pow_succ', List.replicate_succ, List.cons_append] at ih ⊢
    rw [Nat.bit0_bits (2 ^ r) (by positivity), ih]

/-- **`S₂E = O₂E`**: symmetric and oblivious-symmetric linear-exponential time coincide. -/
theorem S2E_eq_O2E : S2E = O2E := by
  refine Set.Subset.antisymm ?_ O2E_subset_S2E
  intro L hL
  obtain ⟨k, hk⟩ := mem_S2E_iff.mp hL
  let m := max k 1
  have hm1 : 1 ≤ m := le_max_right k 1
  have hpow_poly : ComputableInPolyTime (fun x : List Bool => 2 ^ (k * x.length)) encBits encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const k)
        ComputableInPolyTime.length_bits)
  have ht₁ : ComputableInO (fun x : List Bool => 2 ^ (k * x.length)) encBits encNat
      (fun x => x.length + 2 ^ (m * x.length)) (fun x => x.length + 2 ^ (m * x.length)) := by
    obtain ⟨c0, d0, kTM, State, hfin, tm, htm⟩ := Internal.NormalForm.polyTime hpow_poly
    have hpb : Cslib.PolynomiallyBounded (fun n => c0 * (n + 1) ^ d0) := by fun_prop
    obtain ⟨C, hC⟩ := hpb.exists_le_mul_two_pow
    have htime : ∀ x : List Bool,
        c0 * ((encBits x).length + 1) ^ d0 ≤ (C + k + 1) * (x.length + 2 ^ (m * x.length) + 1) :=
      fun x => by
      have h2 : 2 ^ x.length ≤ 2 ^ (m * x.length) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left x.length hm1)
      simp only [encBits_apply]
      calc c0 * (x.length + 1) ^ d0 ≤ C * 2 ^ x.length := hC x.length
        _ ≤ C * 2 ^ (m * x.length) := Nat.mul_le_mul_left C h2
        _ ≤ (C + k + 1) * (x.length + 2 ^ (m * x.length) + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
    refine ComputableInO.of_bounds
      ⟨kTM, State, hfin, tm, fun x => (htm x).computesInTimeAndSpace⟩ (C + k + 1)
      htime htime fun x => ?_
    rw [encNat_two_pow, List.length_append, List.length_replicate, List.length_singleton]
    calc k * x.length + 1 ≤ (k + 1) * (x.length + 1) := by nlinarith
      _ ≤ (C + k + 1) * (x.length + 2 ^ (m * x.length) + 1) :=
          Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.add_le_add_right (Nat.le_add_right _ _) 1)
  have hS2 : L ∈ S2TIME (fun n => 2 ^ (m * n)) :=
    S2TIME_mono ht₁ (fun n => Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right n (le_max_left k 1))) hk
  have hExt : HasUniformlySparseExtensionTime (fun n => 2 ^ (m * n)) L :=
    (hasUniformlySparseExtensionTime_two_pow L).mono_of_le_mul_add (C := 1) fun n => by
      have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_mul_of_pos_left n hm1)
      omega
  refine mem_O2E_iff.mpr ⟨2 * m, ?_⟩
  rw [← O2TIME_congr_eq (fun n => show (2 ^ (m * n)) ^ 2 = 2 ^ (2 * m * n) by
    rw [← pow_mul]; exact congrArg (2 ^ ·) (by ring))]
  exact O2TIME_sq_of_S2TIME_of_uniformlySparseExtension hS2 hExt

end

end PaperLib.Complexity
