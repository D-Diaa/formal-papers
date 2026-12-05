/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.DirectedDisjointPaths.Algorithm
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Directed Disjoint Paths: Polynomial-Time Complexity Certificates

This module certifies deterministic multi-tape Turing machine polynomial-time computability
(`Turing.MultiTapeTM.ComputableInPolyTime`) with respect to `encDDP` for the constructive search
solvers `constructDisjointPaths` and `maxDisjointPaths`, the Boolean decision solver
`decideDisjointPaths`, and membership of `ddpLanguage` in `Cslib.Complexity.P encDDP`.

## Main results

- `PaperLib.Computability.DirectedDisjointPaths.computableInPolyTime_constructDisjointPaths`:
  `constructDisjointPaths` is computable in polynomial time from `encDDP` to
  `encOption (encList (encList encNat))`.
- `PaperLib.Computability.DirectedDisjointPaths.computableInPolyTime_maxDisjointPaths`:
  `maxDisjointPaths` is computable in polynomial time from `encDDP` to
  `encOption (encPair (encList (encList encNat)) (encList encNat))`.
- `PaperLib.Computability.DirectedDisjointPaths.computableInPolyTime_decideDisjointPaths`:
  `decideDisjointPaths` is computable in polynomial time from `encDDP` to `encBool`.
- `PaperLib.Computability.DirectedDisjointPaths.ddpLanguage_mem_P`:
  `ddpLanguage ∈ Cslib.Complexity.P encDDP`.

## References

- Alexander Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*,
  Springer-Verlag, Berlin, 2003, Section 9.1.
- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, Definition 1.13.
-/

public section

namespace PaperLib.Computability.DirectedDisjointPaths

open Cslib Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Encoding Size Bounds and Input Field Projections -/

section BoundsAndFields

private lemma length_encList_bits_le (M : List (List Bool)) {r c : ℕ}
    (hr : M.length ≤ r) (hc : ∀ row ∈ M, row.length ≤ c) :
    (encList encBits M).length ≤ r * (2 * c + 1) := by
  have h1 := length_encList_le encBits M (b := c) fun row hrow => by
    simpa only [encBits_apply] using hc row hrow
  exact le_trans h1 (Nat.mul_le_mul_right _ hr)

private lemma length_encList_optUnary_le (tbl : List (Option ℕ)) {k m : ℕ}
    (hk : tbl.length ≤ k) (hm : ∀ o ∈ tbl, ∀ u, o = some u → u ≤ m) :
    (encList (encOption encUnary) tbl).length ≤ k * (2 * m + 3) := by
  have h1 := length_encList_le (encOption encUnary) tbl (b := m + 1) fun o ho => by
    cases o with
    | none => simp [encOption_none]
    | some u =>
      simp only [encOption_some, List.length_cons, encUnary_apply, List.length_replicate]
      have hu := hm (some u) ho u rfl
      omega
  have hmul := Nat.mul_le_mul_right (2 * (m + 1) + 1) hk
  have heq : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
  rw [heq] at hmul
  exact le_trans (by simpa only [heq] using h1) hmul

private lemma length_encList_unary_le (l : List ℕ) {k m : ℕ}
    (hk : l.length ≤ k) (hm : ∀ u ∈ l, u ≤ m) :
    (encList encUnary l).length ≤ k * (2 * m + 1) := by
  have h1 := length_encList_le encUnary l (b := m) fun u hu => by
    simpa only [encUnary_apply, List.length_replicate] using hm u hu
  exact le_trans h1 (Nat.mul_le_mul_right _ hk)

private lemma n_le_length_encDDP (I : DDPInstance) : I.n ≤ (encDDP I).length := by
  enc_len [encDDP_apply]

private lemma splitSize_le_encDDP (I : DDPInstance) :
    splitSize I.n ≤ 2 * (encDDP I).length + 2 := by
  have hn := n_le_length_encDDP I; rw [splitSize_eq]; omega

private lemma poly_ddpTuple :
    ComputableInPolyTime
      (fun I : DDPInstance => (I.n, I.adjMatrix, I.aMask, I.bMask, I.target))
      encDDP
      (encPair encUnary
        (encPair (encList encBits) (encPair encBits (encPair encBits encIntBin)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private lemma poly_n : ComputableInPolyTime DDPInstance.n encDDP encUnary := fst' poly_ddpTuple

private lemma poly_adjMatrix :
    ComputableInPolyTime DDPInstance.adjMatrix encDDP (encList encBits) :=
  fst' (snd' poly_ddpTuple)

private lemma poly_aMask : ComputableInPolyTime DDPInstance.aMask encDDP encBits :=
  fst' (snd' (snd' poly_ddpTuple))

private lemma poly_bMask : ComputableInPolyTime DDPInstance.bMask encDDP encBits :=
  fst' (snd' (snd' (snd' poly_ddpTuple)))

private lemma poly_target : ComputableInPolyTime DDPInstance.target encDDP encIntBin :=
  snd' (snd' (snd' (snd' poly_ddpTuple)))

end BoundsAndFields

/-! ### 2. Well-Formedness, Matrix Operations, and Residual Graph -/

section PrimitivesPoly

private lemma poly_isWellFormedBool :
    ComputableInPolyTime DDPInstance.isWellFormedBool encDDP encBool := by
  have hn := poly_n
  have hM := poly_adjMatrix
  have ha := poly_aMask
  have hb := poly_bMask
  have h1 : ComputableInPolyTime (fun I : DDPInstance => decide (I.adjMatrix.length = I.n))
      encDDP encBool :=
    decide_eq' (length_list encBits |>.comp hM) hn
  have h2 : ComputableInPolyTime
      (fun I : DDPInstance => I.adjMatrix.all fun row => decide (row.length = I.n))
      encDDP encBool := by
    refine allWith (encA := encBits) (encP := encUnary)
      (test := fun p : ℕ × List Bool => decide (p.2.length = p.1))
      (par := DDPInstance.n) (list := DDPInstance.adjMatrix) ?_ hn hM
    exact decide_eq' (length_bits.comp (snd encUnary encBits)) (fst encUnary encBits)
  have h3 : ComputableInPolyTime (fun I : DDPInstance => decide (I.aMask.length = I.n))
      encDDP encBool :=
    decide_eq' (length_bits.comp ha) hn
  have h4 : ComputableInPolyTime (fun I : DDPInstance => decide (I.bMask.length = I.n))
      encDDP encBool :=
    decide_eq' (length_bits.comp hb) hn
  exact (bool_and.comp ((bool_and.comp ((bool_and.comp (h1.prod h2)).prod h3)).prod h4)).of_enc_eq
    fun _ => rfl

private lemma poly_matGet :
    ComputableInPolyTime (fun p : List (List Bool) × (ℕ × ℕ) => matGet p.1 p.2.1 p.2.2)
      (encPair (encList encBits) (encPair encUnary encUnary)) encBool := by
  let encM := encList encBits
  let encCoords := encPair encUnary encUnary
  exact (bitsGetDWithInput
    (listGetDWithInput (fst encM encCoords) (fst' (snd encM encCoords)) [])
    (snd' (snd encM encCoords)) false).of_enc_eq fun _ => rfl

private lemma poly_matGet' {α : Type} {enc : α ↪ List Bool}
    {M : α → List (List Bool)} {i j : α → ℕ}
    (hM : ComputableInPolyTime M enc (encList encBits))
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => matGet (M x) (i x) (j x)) enc encBool :=
  poly_matGet.comp (hM.prod (hi.prod hj))

private lemma poly_matSet :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × ((ℕ × ℕ) × Bool) =>
        matSet p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair encUnary (encList encBits)) (encPair (encPair encUnary encUnary) encBool))
      (encList encBits) := by
  let encP0 := encPair (encPair encUnary (encList encBits))
    (encPair (encPair encUnary encUnary) encBool)
  let encP1 := encPair encP0 encUnary
  let encP2 := encPair encP1 encUnary
  change ComputableInPolyTime
    (fun p : (ℕ × List (List Bool)) × ((ℕ × ℕ) × Bool) =>
      (List.range p.1.1).map fun i => (List.range p.1.1).map fun j =>
        if decide (i = p.2.1.1) && decide (j = p.2.1.2) then p.2.2 else matGet p.1.2 i j)
    encP0 (encList encBits)
  refine mapWithInput (range.comp (fst' (fst (encPair encUnary (encList encBits))
    (encPair (encPair encUnary encUnary) encBool)))) ?_
  refine mapToBitsWithInput (range.comp (fst' (fst' (fst encP0 encUnary)))) ?_
  have hi : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × ((ℕ × ℕ) × Bool)) × ℕ) × ℕ => q.1.2)
      encP2 encUnary :=
    snd' (fst encP1 encUnary)
  have hj : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × ((ℕ × ℕ) × Bool)) × ℕ) × ℕ => q.2)
      encP2 encUnary :=
    snd encP1 encUnary
  have hp0 : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × ((ℕ × ℕ) × Bool)) × ℕ) × ℕ => q.1.1)
      encP2 encP0 :=
    fst' (fst encP1 encUnary)
  have hx := fst' (fst' (snd' hp0))
  have hy := snd' (fst' (snd' hp0))
  have hval := snd' (snd' hp0)
  have hM := snd' (fst' hp0)
  exact ite (bool_and.comp ((decide_eq' hi hx).prod (decide_eq' hj hy)))
    hval (poly_matGet' hM hi hj)

private lemma poly_zeroMat :
    ComputableInPolyTime zeroMat encUnary (encList encBits) :=
  (replicate id' (bitsReplicate false)).of_enc_eq fun _ => rfl

private lemma poly_splitSize' {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => splitSize (n x)) enc encUnary :=
  (unary_add' (unary_mul' (const 2) hn) (const 2)).of_enc_eq fun _ => rfl

private lemma poly_vIn' {α : Type} {enc : α ↪ List Bool} {v : α → ℕ}
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => vIn (v x)) enc encUnary :=
  (unary_add' (const 2) hv).of_enc_eq fun _ => rfl

private lemma poly_vOut' {α : Type} {enc : α ↪ List Bool} {n v : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => vOut (n x) (v x)) enc encUnary :=
  (unary_add' (unary_add' (const 2) hn) hv).of_enc_eq fun _ => rfl

private lemma poly_adj' {α : Type} {enc : α ↪ List Bool}
    {I : α → DDPInstance} {u v : α → ℕ}
    (hI : ComputableInPolyTime I enc encDDP)
    (hu : ComputableInPolyTime u enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => (I x).adj (u x) (v x)) enc encBool :=
  (bitsGetDWithInput (listGetDWithInput (poly_adjMatrix.comp hI) hu []) hv false).of_enc_eq
    fun _ => rfl

private lemma poly_inA' {α : Type} {enc : α ↪ List Bool}
    {I : α → DDPInstance} {v : α → ℕ}
    (hI : ComputableInPolyTime I enc encDDP) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => (I x).inA (v x)) enc encBool :=
  (bool_and.comp ((unary_lt' hv (poly_n.comp hI)).prod
    (bitsGetDWithInput (poly_aMask.comp hI) hv false))).of_enc_eq fun _ => rfl

private lemma poly_inB' {α : Type} {enc : α ↪ List Bool}
    {I : α → DDPInstance} {v : α → ℕ}
    (hI : ComputableInPolyTime I enc encDDP) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => (I x).inB (v x)) enc encBool :=
  (bool_and.comp ((unary_lt' hv (poly_n.comp hI)).prod
    (bitsGetDWithInput (poly_bMask.comp hI) hv false))).of_enc_eq fun _ => rfl

private lemma poly_splitCap :
    ComputableInPolyTime (fun p : (DDPInstance × ℕ) × ℕ => splitCap p.1.1 p.1.2 p.2)
      (encPair (encPair encDDP encUnary) encUnary) encBool := by
  let encIU := encPair encDDP encUnary
  let encIn := encPair encIU encUnary
  have hI : ComputableInPolyTime (fun p : (DDPInstance × ℕ) × ℕ => p.1.1) encIn encDDP :=
    fst' (fst encIU encUnary)
  have hn := poly_n.comp hI
  have hx : ComputableInPolyTime (fun p : (DDPInstance × ℕ) × ℕ => p.1.2) encIn encUnary :=
    snd' (fst encIU encUnary)
  have hy : ComputableInPolyTime (fun p : (DDPInstance × ℕ) × ℕ => p.2) encIn encUnary :=
    snd encIU encUnary
  have h2n := unary_add' (const 2) hn
  have hs := poly_splitSize' hn
  have hx_lt_s := unary_lt' hx hs
  have h2n_le_x := unary_le' h2n hx
  have hc1 := bool_and.comp ((bool_and.comp ((bool_and.comp
    ((decide_eq' hx (const 0)).prod (unary_le' (const 2) hy))).prod
    (unary_lt' hy h2n))).prod (poly_inA' hI (unary_sub' hy (const 2))))
  have hc2 := bool_and.comp ((bool_and.comp
    ((unary_le' (const 2) hx).prod (unary_lt' hx h2n))).prod
    (decide_eq' hy (unary_add' hx hn)))
  have hc3 := bool_and.comp ((bool_and.comp ((bool_and.comp ((bool_and.comp
    (h2n_le_x.prod hx_lt_s)).prod (unary_le' (const 2) hy))).prod
    (unary_lt' hy h2n))).prod
    (poly_adj' hI (unary_sub' hx h2n) (unary_sub' hy (const 2))))
  have hc4 := bool_and.comp ((bool_and.comp ((bool_and.comp
    (h2n_le_x.prod hx_lt_s)).prod (decide_eq' hy (const 1)))).prod
    (poly_inB' hI (unary_sub' hx h2n)))
  exact (bool_or.comp ((bool_or.comp ((bool_or.comp (hc1.prod hc2)).prod hc3)).prod hc4)).of_enc_eq
    fun _ => rfl

private lemma poly_splitCapMat :
    ComputableInPolyTime splitCapMat encDDP (encList encBits) := by
  change ComputableInPolyTime
    (fun I : DDPInstance => (List.range (splitSize I.n)).map fun x =>
      (List.range (splitSize I.n)).map fun y => splitCap I x y)
    encDDP (encList encBits)
  refine mapWithInput (range.comp (poly_splitSize' poly_n)) ?_
  refine mapToBitsWithInput (range.comp (poly_splitSize' (poly_n.comp (fst encDDP encUnary)))) ?_
  exact poly_splitCap

private lemma poly_optSet :
    ComputableInPolyTime
      (fun p : (ℕ × List (Option ℕ)) × (ℕ × Option ℕ) =>
        optSet p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary (encList (encOption encUnary)))
        (encPair encUnary (encOption encUnary)))
      (encList (encOption encUnary)) := by
  let encTbl := encList (encOption encUnary)
  let encLeft := encPair encUnary encTbl
  let encRight := encPair encUnary (encOption encUnary)
  let encP0 := encPair encLeft encRight
  change ComputableInPolyTime
    (fun p : (ℕ × List (Option ℕ)) × (ℕ × Option ℕ) =>
      (List.range p.1.1).map fun x => if decide (x = p.2.1) then p.2.2 else p.1.2.getD x none)
    encP0 encTbl
  refine mapWithInput (range.comp (fst' (fst encLeft encRight))) ?_
  have hp0 : ComputableInPolyTime
      (fun q : ((ℕ × List (Option ℕ)) × (ℕ × Option ℕ)) × ℕ => q.1)
      (encPair encP0 encUnary) encP0 :=
    fst encP0 encUnary
  have hk : ComputableInPolyTime
      (fun q : ((ℕ × List (Option ℕ)) × (ℕ × Option ℕ)) × ℕ => q.2)
      (encPair encP0 encUnary) encUnary :=
    snd encP0 encUnary
  have hcond := decide_eq' hk (fst' (snd' hp0))
  have hval := snd' (snd' hp0)
  have htbl := listGetDWithInput (snd' (fst' hp0)) hk none
  exact ite hcond hval htbl

private lemma poly_resAdj :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × (ℕ × ℕ) =>
        resAdj p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encList encBits) (encList encBits)) (encPair encUnary encUnary))
      encBool := by
  let encMats := encPair (encList encBits) (encList encBits)
  let encCoords := encPair encUnary encUnary
  have hcap := poly_matGet' (fst' (fst encMats encCoords))
    (fst' (snd encMats encCoords)) (snd' (snd encMats encCoords))
  have hf1 := poly_matGet' (snd' (fst encMats encCoords))
    (fst' (snd encMats encCoords)) (snd' (snd encMats encCoords))
  have hf2 := poly_matGet' (snd' (fst encMats encCoords))
    (snd' (snd encMats encCoords)) (fst' (snd encMats encCoords))
  exact (bool_or.comp ((bool_and.comp (hcap.prod (bool_not.comp hf1))).prod hf2)).of_enc_eq
    fun _ => rfl

end PrimitivesPoly

/-! ### 3. Polynomial-Time BFS and Path Reconstruction -/

section BFSPoly

private lemma optSet_mem_cases {N : ℕ} {tbl : List (Option ℕ)} {v : ℕ} {val o : Option ℕ}
    (ho : o ∈ optSet N tbl v val) :
    o = none ∨ o ∈ tbl ∨ o = val := by
  have ho' : o ∈ (List.range N).map fun x =>
      if decide (x = v) then val else tbl.getD x none := ho
  simp only [List.mem_map, List.mem_range] at ho'
  obtain ⟨k, _, hk⟩ := ho'
  by_cases hkv : decide (k = v) = true
  · simp only [hkv, ↓reduceIte] at hk
    exact Or.inr (Or.inr hk.symm)
  · simp only [hkv, Bool.false_eq_true, ↓reduceIte] at hk
    rw [List.getD_eq_getElem?_getD] at hk
    cases hget : tbl[k]? with
    | none =>
      rw [hget] at hk
      exact Or.inl hk.symm
    | some x =>
      rw [hget] at hk
      simp only [Option.getD_some] at hk
      exact Or.inr (Or.inl (hk ▸ List.mem_of_getElem? hget))

private lemma bfsPairStep_foldl_bound (cap f : List (List Bool)) (N u : ℕ) :
    ∀ (L : List ℕ) (st : List (Option ℕ) × List ℕ),
      (∀ v ∈ L, v < N) →
      let res := L.foldl (bfsPairStep cap f N u) st
      res.1.length ≤ max st.1.length N ∧
      (∀ o ∈ res.1, o = none ∨ o ∈ st.1 ∨ o = some u) ∧
      res.2.length ≤ st.2.length + L.length ∧
      (∀ w ∈ res.2, w ∈ st.2 ∨ w ∈ L)
  | [], st, _ => ⟨le_max_left _ _, fun _ ho => Or.inr (Or.inl ho), by simp, fun _ hw => Or.inl hw⟩
  | v :: vs, st, hL => by
    have hv : v < N := hL v List.mem_cons_self
    have hvs : ∀ x ∈ vs, x < N := fun x hx => hL x (List.mem_cons_of_mem v hx)
    let st1 := bfsPairStep cap f N u st v
    have hst1 : st1 =
        if resAdj cap f u v && (st.1.getD v none).isNone then
          (optSet N st.1 v (some u), v :: st.2)
        else st := rfl
    have hstep1 : st1.1.length ≤ max st.1.length N ∧
        (∀ o ∈ st1.1, o = none ∨ o ∈ st.1 ∨ o = some u) ∧
        st1.2.length ≤ st.2.length + 1 ∧
        (∀ w ∈ st1.2, w ∈ st.2 ∨ w = v) := by
      rw [hst1]
      split_ifs
      · refine ⟨by rw [optSet_length]; exact le_max_right _ _, fun _ ho => optSet_mem_cases ho,
          by simp, fun w hw => by simpa [List.mem_cons, or_comm] using hw⟩
      · exact ⟨le_max_left _ _, fun _ ho => Or.inr (Or.inl ho), by omega, fun _ hw => Or.inl hw⟩
    have ih := bfsPairStep_foldl_bound cap f N u vs st1 hvs
    dsimp only at ih ⊢
    change (vs.foldl (bfsPairStep cap f N u) st1).1.length ≤ max st.1.length N ∧
      (∀ o ∈ (vs.foldl (bfsPairStep cap f N u) st1).1, o = none ∨ o ∈ st.1 ∨ o = some u) ∧
      (vs.foldl (bfsPairStep cap f N u) st1).2.length ≤ st.2.length + (v :: vs).length ∧
      (∀ w ∈ (vs.foldl (bfsPairStep cap f N u) st1).2, w ∈ st.2 ∨ w ∈ v :: vs)
    refine ⟨le_trans ih.1 (max_le_iff.mpr ⟨hstep1.1, le_max_right _ _⟩), fun o ho => ?_,
      by simp only [List.length_cons]; omega, fun w hw => ?_⟩
    · rcases ih.2.1 o ho with rfl | ho1 | rfl
      · exact Or.inl rfl
      · exact hstep1.2.1 o ho1
      · exact Or.inr (Or.inr rfl)
    · rcases ih.2.2.2 w hw with hw1 | hwvs
      · rcases hstep1.2.2.2 w hw1 with hw0 | rfl
        · exact Or.inl hw0
        · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem v hwvs)

private lemma poly_bfsPairStep :
    ComputableInPolyTime
      (fun p : (((List (List Bool) × List (List Bool)) × ℕ) × ℕ) ×
          ((List (Option ℕ) × List ℕ) × ℕ) =>
        bfsPairStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair (encList encBits) (encList encBits)) encUnary) encUnary)
        (encPair (encPair (encList (encOption encUnary)) (encList encUnary)) encUnary))
      (encPair (encList (encOption encUnary)) (encList encUnary)) := by
  let encMats := encPair (encList encBits) (encList encBits)
  let encCFN := encPair encMats encUnary
  let encLeft := encPair encCFN encUnary
  let encSt := encPair (encList (encOption encUnary)) (encList encUnary)
  let encRight := encPair encSt encUnary
  have hL : ComputableInPolyTime Prod.fst (encPair encLeft encRight) encLeft :=
    fst encLeft encRight
  have hR : ComputableInPolyTime Prod.snd (encPair encLeft encRight) encRight :=
    snd encLeft encRight
  have hcf := fst' (fst' hL)
  have hN := snd' (fst' hL)
  have hu := snd' hL
  have htbl := fst' (fst' hR)
  have hfront := snd' (fst' hR)
  have hv := snd' hR
  have hadj := poly_resAdj.comp (hcf.prod (hu.prod hv))
  have hget := listGetDWithInput htbl hv none
  have hisNone : ComputableInPolyTime
      (fun p : (((List (List Bool) × List (List Bool)) × ℕ) × ℕ) ×
          ((List (Option ℕ) × List ℕ) × ℕ) => (p.2.1.1.getD p.2.2 none).isNone)
      (encPair encLeft encRight) encBool :=
    (bool_not.comp (optionIsSome hget)).of_enc_eq fun p => by
      dsimp only [Function.comp_def]
      cases p.2.1.1.getD p.2.2 none <;> rfl
  have hopt := poly_optSet.comp ((hN.prod htbl).prod (hv.prod (optionSome encUnary |>.comp hu)))
  have hthen := hopt.prod (cons encUnary |>.comp (hv.prod hfront))
  exact (ite (bool_and.comp (hadj.prod hisNone)) hthen (fst' hR)).of_enc_eq fun _ => rfl

private lemma poly_bfsExpandVertex :
    ComputableInPolyTime
      (fun p : ((List (List Bool) × List (List Bool)) × ℕ) ×
          ((List (Option ℕ) × List ℕ) × ℕ) =>
        bfsExpandVertex p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encList encBits) (encList encBits)) encUnary)
        (encPair (encPair (encList (encOption encUnary)) (encList encUnary)) encUnary))
      (encPair (encList (encOption encUnary)) (encList encUnary)) := by
  let encMats := encPair (encList encBits) (encList encBits)
  let encCFN := encPair encMats encUnary
  let encSt := encPair (encList (encOption encUnary)) (encList encUnary)
  let encStU := encPair encSt encUnary
  let encIn := encPair encCFN encStU
  let encPar := encPair encCFN encUnary
  have hpar : ComputableInPolyTime (fun p : _ => (p.1, p.2.2)) encIn encPar :=
    (fst encCFN encStU).prod (snd' (snd encCFN encStU))
  have hlist : ComputableInPolyTime (fun p : _ => List.range p.1.2) encIn (encList encUnary) :=
    range.comp (snd' (fst encCFN encStU))
  have hinit : ComputableInPolyTime (fun p : _ => p.2.1) encIn encSt :=
    fst' (snd encCFN encStU)
  let step : (((List (List Bool) × List (List Bool)) × ℕ) × ℕ) →
      (List (Option ℕ) × List ℕ) → ℕ → (List (Option ℕ) × List ℕ) :=
    fun par st v => bfsPairStep par.1.1.1 par.1.1.2 par.1.2 par.2 st v
  have hstep : ComputableInPolyTime
      (fun q : ((((List (List Bool) × List (List Bool)) × ℕ) × ℕ) ×
          (List (Option ℕ) × List ℕ)) × ℕ =>
        step q.1.1 q.1.2 q.2)
      (encPair (encPair encPar encSt) encUnary) encSt :=
    (poly_bfsPairStep.comp
      ((fst' (fst (encPair encPar encSt) encUnary)).prod
        ((snd' (fst (encPair encPar encSt) encUnary)).prod
          (snd (encPair encPar encSt) encUnary)))).of_enc_eq fun _ => rfl
  let B := fun p : ((List (List Bool) × List (List Bool)) × ℕ) ×
      ((List (Option ℕ) × List ℕ) × ℕ) => 50 * ((encIn p).length + 1) ^ 2
  have hB : PolyBounded (fun p => (encIn p).length) B :=
    PolyBounded.of_forall_le 50 2 fun _ => le_rfl
  change ComputableInPolyTime
    (fun p : ((List (List Bool) × List (List Bool)) × ℕ) ×
        ((List (Option ℕ) × List ℕ) × ℕ) =>
      (List.range p.1.2).foldl (step (p.1, p.2.2)) p.2.1)
    encIn encSt
  refine foldlWith (encIn := encIn) (encA := encUnary) (encB := encSt) (encL := encList encUnary)
    (encP := encPar) (step := step) hpar hlist hinit hstep hB fun p i hi => ?_
  have hstep_eq : step (p.1, p.2.2) = bfsPairStep p.1.1.1 p.1.1.2 p.1.2 p.2.2 := rfl
  rw [hstep_eq]
  set L := (List.range p.1.2).take i
  have hL_lt : ∀ v ∈ L, v < p.1.2 := fun v hv => List.mem_range.mp (List.mem_of_mem_take hv)
  have hb := bfsPairStep_foldl_bound p.1.1.1 p.1.1.2 p.1.2 p.2.2 L p.2.1 hL_lt
  set res := L.foldl (bfsPairStep p.1.1.1 p.1.1.2 p.1.2 p.2.2) p.2.1
  set m := (encIn p).length
  have hN_le : p.1.2 ≤ m := by
    have h0 : p.1.2 = (encUnary p.1.2).length := by simp [encUnary_apply]
    exact h0 ▸ le_trans (length_le_encPair_right encMats encUnary p.1)
      (length_le_encPair_left encCFN encStU p)
  have hu_le : p.2.2 ≤ m := by
    have h0 : p.2.2 = (encUnary p.2.2).length := by simp [encUnary_apply]
    exact h0 ▸ le_trans (length_le_encPair_right encSt encUnary p.2)
      (length_le_encPair_right encCFN encStU p)
  have htbl_le : (encList (encOption encUnary) p.2.1.1).length ≤ m :=
    le_trans (length_le_encPair_left (encList (encOption encUnary)) (encList encUnary) p.2.1)
      (le_trans (length_le_encPair_left encSt encUnary p.2)
        (length_le_encPair_right encCFN encStU p))
  have hfront_le : (encList encUnary p.2.1.2).length ≤ m :=
    le_trans (length_le_encPair_right (encList (encOption encUnary)) (encList encUnary) p.2.1)
      (le_trans (length_le_encPair_left encSt encUnary p.2)
        (length_le_encPair_right encCFN encStU p))
  have hlen1 : p.2.1.1.length ≤ m :=
    le_trans ((inferInstance : SizedListEncoding (encOption encUnary)
      (encList (encOption encUnary))).length_le p.2.1.1) htbl_le
  have hlen2 : p.2.1.2.length ≤ m :=
    le_trans ((inferInstance : SizedListEncoding encUnary (encList encUnary)).length_le p.2.1.2)
      hfront_le
  have hres1_len : res.1.length ≤ m + m := by omega
  have hres1_el : ∀ o ∈ res.1, (encOption encUnary o).length ≤ m + m + 1 := by
    intro o ho
    rcases hb.2.1 o ho with rfl | ho_st | rfl
    · simp [encOption_none]
    · have := (inferInstance : SizedListEncoding (encOption encUnary)
        (encList (encOption encUnary))).length_elem_le p.2.1.1 o ho_st; omega
    · simp only [encOption_some, List.length_cons, encUnary_apply, List.length_replicate]; omega
  have henc1 : (encList (encOption encUnary) res.1).length ≤ (m + m) * (2 * (m + m + 1) + 1) :=
    le_trans (length_encList_le (encOption encUnary) res.1 hres1_el)
      (Nat.mul_le_mul_right _ hres1_len)
  have hL_len : L.length ≤ p.1.2 := by
    have h1 := List.length_take_le i (List.range p.1.2)
    rw [List.length_range] at hi; exact le_trans h1 hi
  have hres2_len : res.2.length ≤ m + m := by omega
  have hres2_el : ∀ w ∈ res.2, w ≤ m + m := fun w hw => by
    rcases hb.2.2.2 w hw with hw_st | hw_L
    · have := (inferInstance : SizedListEncoding encUnary
        (encList encUnary)).length_elem_le p.2.1.2 w hw_st
      simpa only [encUnary_apply, List.length_replicate] using le_trans this (by omega)
    · exact le_trans (le_of_lt (hL_lt w hw_L)) (by omega)
  have henc2 := length_encList_unary_le res.2 hres2_len hres2_el
  have hquad : 2 * ((m + m) * (2 * (m + m + 1) + 1)) + 1 + (m + m) * (2 * (m + m) + 1) ≤
      50 * (m + 1) ^ 2 := by nlinarith [Nat.zero_le m]
  rw [length_encPair]; dsimp only [B]; linarith

private lemma bfsExpandVertex_foldl_bound (cap f : List (List Bool)) (N : ℕ)
    (tbl0 : List (Option ℕ)) :
    ∀ (L : List ℕ) (st : List (Option ℕ) × List ℕ),
      st.1.length ≤ max tbl0.length N →
      (∀ o ∈ st.1, o = none ∨ o ∈ tbl0 ∨ ∃ u, o = some u ∧ u ∈ L) →
      ∀ (M : List ℕ),
        let res := M.foldl (bfsExpandVertex cap f N) st
        res.1.length ≤ max tbl0.length N ∧
        (∀ o ∈ res.1, o = none ∨ o ∈ tbl0 ∨ ∃ u, o = some u ∧ (u ∈ L ∨ u ∈ M)) ∧
        res.2.length ≤ st.2.length + M.length * N ∧
        (∀ w ∈ res.2, w ∈ st.2 ∨ w < N)
  | L, st, hslen, hsel, [] =>
    ⟨hslen, fun o ho => by
      rcases hsel o ho with rfl | hot | ⟨u, rfl, huL⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hot)
      · exact Or.inr (Or.inr ⟨u, rfl, Or.inl huL⟩), by simp, fun _ hw => Or.inl hw⟩
  | L, st, hslen, hsel, u :: us => by
    let st1 := bfsExpandVertex cap f N st u
    have hb1 := bfsPairStep_foldl_bound cap f N u (List.range N) st
      (fun v hv => List.mem_range.mp hv)
    dsimp only at hb1
    have hst1_len : st1.1.length ≤ max tbl0.length N :=
      le_trans hb1.1 (max_le_iff.mpr ⟨hslen, le_max_right _ _⟩)
    have hst1_el : ∀ o ∈ st1.1,
        o = none ∨ o ∈ tbl0 ∨ ∃ u', o = some u' ∧ u' ∈ (u :: us ++ L) := by
      intro o ho
      rcases hb1.2.1 o ho with rfl | ho1 | rfl
      · exact Or.inl rfl
      · rcases hsel o ho1 with rfl | hot | ⟨u', rfl, hu'L⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hot)
        · exact Or.inr (Or.inr ⟨u', rfl, List.mem_append.mpr (Or.inr hu'L)⟩)
      · exact Or.inr (Or.inr ⟨u, rfl, List.mem_append.mpr (Or.inl List.mem_cons_self)⟩)
    have ih := bfsExpandVertex_foldl_bound cap f N tbl0 (u :: us ++ L) st1 hst1_len hst1_el us
    dsimp only at ih
    change (us.foldl (bfsExpandVertex cap f N) st1).1.length ≤ max tbl0.length N ∧
      (∀ o ∈ (us.foldl (bfsExpandVertex cap f N) st1).1,
        o = none ∨ o ∈ tbl0 ∨ ∃ u', o = some u' ∧ (u' ∈ L ∨ u' ∈ u :: us)) ∧
      (us.foldl (bfsExpandVertex cap f N) st1).2.length ≤ st.2.length + (u :: us).length * N ∧
      (∀ w ∈ (us.foldl (bfsExpandVertex cap f N) st1).2, w ∈ st.2 ∨ w < N)
    refine ⟨ih.1, fun o ho => ?_, ?_, fun w hw => ?_⟩
    · rcases ih.2.1 o ho with rfl | hot | ⟨u', rfl, hu'⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hot)
      · rcases hu' with hu'1 | hu'2
        · rcases List.mem_append.mp hu'1 with hu'u | hu'L
          · exact Or.inr (Or.inr ⟨u', rfl, Or.inr hu'u⟩)
          · exact Or.inr (Or.inr ⟨u', rfl, Or.inl hu'L⟩)
        · exact Or.inr (Or.inr ⟨u', rfl, Or.inr (List.mem_cons_of_mem u hu'2)⟩)
    · have hlen_st1 : st1.2.length ≤ st.2.length + N := by
        have h := hb1.2.2.1
        rwa [List.length_range] at h
      have hlen_mul : (u :: us).length * N = us.length * N + N := by
        simp only [List.length_cons, Nat.succ_mul]
      omega
    · rcases ih.2.2.2 w hw with hw1 | hwN
      · rcases hb1.2.2.2 w hw1 with hw0 | hwR
        · exact Or.inl hw0
        · exact Or.inr (List.mem_range.mp hwR)
      · exact Or.inr hwN

private lemma poly_bfsLayer :
    ComputableInPolyTime
      (fun p : ((List (List Bool) × List (List Bool)) × ℕ) × (List (Option ℕ) × List ℕ) =>
        bfsLayer p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encBits) (encList encBits)) encUnary)
        (encPair (encList (encOption encUnary)) (encList encUnary)))
      (encPair (encList (encOption encUnary)) (encList encUnary)) := by
  let encMats := encPair (encList encBits) (encList encBits)
  let encCFN := encPair encMats encUnary
  let encSt := encPair (encList (encOption encUnary)) (encList encUnary)
  let encIn := encPair encCFN encSt
  have hpar : ComputableInPolyTime Prod.fst encIn encCFN := fst encCFN encSt
  have hlist : ComputableInPolyTime (fun p : _ => p.2.2) encIn (encList encUnary) :=
    snd' (snd encCFN encSt)
  have hinit : ComputableInPolyTime (fun p : _ => (p.2.1, ([] : List ℕ))) encIn encSt :=
    (fst' (snd encCFN encSt)).prod (const [])
  let step : ((List (List Bool) × List (List Bool)) × ℕ) →
      (List (Option ℕ) × List ℕ) → ℕ → (List (Option ℕ) × List ℕ) :=
    fun par st u => bfsExpandVertex par.1.1 par.1.2 par.2 st u
  have hstep : ComputableInPolyTime
      (fun q : (((List (List Bool) × List (List Bool)) × ℕ) ×
          (List (Option ℕ) × List ℕ)) × ℕ => step q.1.1 q.1.2 q.2)
      (encPair (encPair encCFN encSt) encUnary) encSt :=
    (poly_bfsExpandVertex.comp
      ((fst' (fst (encPair encCFN encSt) encUnary)).prod
        ((snd' (fst (encPair encCFN encSt) encUnary)).prod
          (snd (encPair encCFN encSt) encUnary)))).of_enc_eq fun _ => rfl
  let B := fun p : ((List (List Bool) × List (List Bool)) × ℕ) ×
      (List (Option ℕ) × List ℕ) => 30 * ((encIn p).length + 1) ^ 3
  have hB : PolyBounded (fun p => (encIn p).length) B :=
    PolyBounded.of_forall_le 30 3 fun _ => le_rfl
  change ComputableInPolyTime
    (fun p : ((List (List Bool) × List (List Bool)) × ℕ) × (List (Option ℕ) × List ℕ) =>
      p.2.2.foldl (step p.1) (p.2.1, []))
    encIn encSt
  refine foldlWith (encIn := encIn) (encA := encUnary) (encB := encSt) (encL := encList encUnary)
    (encP := encCFN) (step := step) hpar hlist hinit hstep hB fun p i hi => ?_
  have hstep_eq : step p.1 = bfsExpandVertex p.1.1.1 p.1.1.2 p.1.2 := rfl
  rw [hstep_eq]
  set M := p.2.2.take i
  have hb := bfsExpandVertex_foldl_bound p.1.1.1 p.1.1.2 p.1.2 p.2.1 [] (p.2.1, [])
    (le_max_left _ _) (fun _ ho => Or.inr (Or.inl ho)) M
  dsimp only at hb
  set res := M.foldl (bfsExpandVertex p.1.1.1 p.1.1.2 p.1.2) (p.2.1, [])
  set m := (encIn p).length
  have hN_le : p.1.2 ≤ m := by
    have h0 : p.1.2 = (encUnary p.1.2).length := by simp [encUnary_apply]
    exact h0 ▸ le_trans (length_le_encPair_right encMats encUnary p.1)
      (length_le_encPair_left encCFN encSt p)
  have htbl_le : (encList (encOption encUnary) p.2.1).length ≤ m :=
    le_trans (length_le_encPair_left (encList (encOption encUnary)) (encList encUnary) p.2)
      (length_le_encPair_right encCFN encSt p)
  have hfront_le : (encList encUnary p.2.2).length ≤ m :=
    le_trans (length_le_encPair_right (encList (encOption encUnary)) (encList encUnary) p.2)
      (length_le_encPair_right encCFN encSt p)
  have hlen1 : p.2.1.length ≤ m :=
    le_trans ((inferInstance : SizedListEncoding (encOption encUnary)
      (encList (encOption encUnary))).length_le p.2.1) htbl_le
  have hres1_len : res.1.length ≤ m + m := by omega
  have hres1_el : ∀ o ∈ res.1, (encOption encUnary o).length ≤ m + m + 1 := by
    intro o ho
    rcases hb.2.1 o ho with rfl | hot | ⟨u, rfl, hu⟩
    · simp [encOption_none]
    · have := (inferInstance : SizedListEncoding (encOption encUnary)
        (encList (encOption encUnary))).length_elem_le p.2.1 o hot; omega
    · rcases hu with hnil | huM
      · simp at hnil
      · have := (inferInstance : SizedListEncoding encUnary (encList encUnary)).length_elem_le
          p.2.2 u (List.mem_of_mem_take huM)
        simp only [encOption_some, List.length_cons, encUnary_apply,
          List.length_replicate] at this ⊢
        omega
  have henc1 : (encList (encOption encUnary) res.1).length ≤ (m + m) * (2 * (m + m + 1) + 1) :=
    le_trans (length_encList_le (encOption encUnary) res.1 hres1_el)
      (Nat.mul_le_mul_right _ hres1_len)
  have hM_len : M.length ≤ m := le_trans (List.length_take_le i p.2.2)
    (le_trans hi (le_trans ((inferInstance : SizedListEncoding encUnary
      (encList encUnary)).length_le p.2.2) hfront_le))
  have hres2_len : res.2.length ≤ m * m := by
    simp only [List.length_nil, zero_add] at hb
    exact le_trans hb.2.2.1 (Nat.mul_le_mul hM_len hN_le)
  have hres2_el : ∀ w ∈ res.2, w ≤ m := fun w hw => by
    rcases hb.2.2.2 w hw with hnil | hwN
    · simp at hnil
    · exact le_trans (le_of_lt hwN) hN_le
  have henc2 := length_encList_unary_le res.2 hres2_len hres2_el
  have hcub : 2 * ((m + m) * (2 * (m + m + 1) + 1)) + 1 + (m * m) * (2 * m + 1) ≤
      30 * (m + 1) ^ 3 := by nlinarith [Nat.zero_le m]
  rw [length_encPair]; dsimp only [B]; linarith

private lemma bfsPairStep_inv (cap f : List (List Bool)) (N u : ℕ) (hu : u < N) :
    ∀ (L : List ℕ) (st : List (Option ℕ) × List ℕ),
      (∀ v ∈ L, v < N) →
      st.1.length ≤ N →
      (∀ o ∈ st.1, ∀ w, o = some w → w < N) →
      st.2.Nodup →
      (∀ v ∈ st.2, v < N ∧ (st.1.getD v none).isSome = true) →
      let res := L.foldl (bfsPairStep cap f N u) st
      res.1.length ≤ N ∧
      (∀ o ∈ res.1, ∀ w, o = some w → w < N) ∧
      res.2.Nodup ∧
      (∀ v ∈ res.2, v < N ∧ (res.1.getD v none).isSome = true)
  | [], st, _, h1, h2, h3, h4 => ⟨h1, h2, h3, h4⟩
  | v :: vs, st, hL, h1, h2, h3, h4 => by
    have hv : v < N := hL v List.mem_cons_self
    have hvs : ∀ x ∈ vs, x < N := fun x hx => hL x (List.mem_cons_of_mem v hx)
    let st1 := bfsPairStep cap f N u st v
    have hst1 : st1 =
        if resAdj cap f u v && (st.1.getD v none).isNone then
          (optSet N st.1 v (some u), v :: st.2)
        else st := rfl
    have hstep1 : st1.1.length ≤ N ∧
        (∀ o ∈ st1.1, ∀ w, o = some w → w < N) ∧
        st1.2.Nodup ∧
        (∀ x ∈ st1.2, x < N ∧ (st1.1.getD x none).isSome = true) := by
      rw [hst1]
      split_ifs with hcond
      · have hnone : (st.1.getD v none).isNone = true := (Bool.and_eq_true _ _).mp hcond |>.2
        have hv_not : v ∉ st.2 := by
          intro hmem
          have hsome := (h4 v hmem).2
          simp only [List.getD_eq_getElem?_getD] at hnone hsome
          cases hopt : st.1[v]? with
          | none => simp [hopt] at hnone hsome
          | some val => cases val <;> simp [hopt] at hnone hsome
        refine ⟨by rw [optSet_length], fun o ho w hw => ?_, List.nodup_cons.mpr ⟨hv_not, h3⟩, ?_⟩
        · rcases optSet_mem_cases ho with rfl | hot | hval
          · cases hw
          · exact h2 o hot w hw
          · rw [hw] at hval; cases hval; exact hu
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx2
          · refine ⟨hv, ?_⟩
            rw [getD_optSet _ _ _ _ hv]
            simp
          · have hxlt := (h4 x hx2).1
            have hxne : x ≠ v := fun heq => hv_not (heq ▸ hx2)
            refine ⟨hxlt, ?_⟩
            rw [getD_optSet_of_ne hxlt hxne]
            exact (h4 x hx2).2
      · exact ⟨h1, h2, h3, h4⟩
    exact bfsPairStep_inv cap f N u hu vs st1 hvs hstep1.1 hstep1.2.1 hstep1.2.2.1 hstep1.2.2.2

private lemma bfsExpandVertex_inv (cap f : List (List Bool)) (N : ℕ) :
    ∀ (L : List ℕ) (st : List (Option ℕ) × List ℕ),
      (∀ u ∈ L, u < N) →
      st.1.length ≤ N →
      (∀ o ∈ st.1, ∀ w, o = some w → w < N) →
      st.2.Nodup →
      (∀ v ∈ st.2, v < N ∧ (st.1.getD v none).isSome = true) →
      let res := L.foldl (bfsExpandVertex cap f N) st
      res.1.length ≤ N ∧
      (∀ o ∈ res.1, ∀ w, o = some w → w < N) ∧
      res.2.Nodup ∧
      (∀ v ∈ res.2, v < N ∧ (res.1.getD v none).isSome = true)
  | [], st, _, h1, h2, h3, h4 => ⟨h1, h2, h3, h4⟩
  | u :: us, st, hL, h1, h2, h3, h4 => by
    have hu : u < N := hL u List.mem_cons_self
    have hus : ∀ x ∈ us, x < N := fun x hx => hL x (List.mem_cons_of_mem u hx)
    have hstep1 := bfsPairStep_inv cap f N u hu (List.range N) st
      (fun v hv => List.mem_range.mp hv) h1 h2 h3 h4
    exact bfsExpandVertex_inv cap f N us (bfsExpandVertex cap f N st u) hus
      hstep1.1 hstep1.2.1 hstep1.2.2.1 hstep1.2.2.2

private lemma bfsLayers_iterate_inv (cap f : List (List Bool)) {N : ℕ} (hN : 0 < N) :
    ∀ k : ℕ,
      let st := (bfsLayer cap f N)^[k] (initBFS N)
      st.1.length ≤ N ∧
      (∀ o ∈ st.1, ∀ w, o = some w → w < N) ∧
      st.2.Nodup ∧
      (∀ v ∈ st.2, v < N)
  | 0 => by
    have h0 : initBFS N = (optSet N [] 0 (some 0), [0]) := rfl
    refine ⟨by simp [h0], fun o ho w hw => ?_, by simp [h0], fun v hv => ?_⟩
    · rcases optSet_mem_cases ho with rfl | hnil | hval
      · cases hw
      · simp at hnil
      · rw [hw] at hval; cases hval; exact hN
    · simp only [Function.iterate_zero_apply, h0, List.mem_singleton] at hv
      subst hv; exact hN
  | k + 1 => by
    have ih := bfsLayers_iterate_inv cap f hN k
    dsimp only at ih
    rw [Function.iterate_succ_apply']
    have hlay := bfsExpandVertex_inv cap f N ((bfsLayer cap f N)^[k] (initBFS N)).2
      (((bfsLayer cap f N)^[k] (initBFS N)).1, []) ih.2.2.2 ih.1 ih.2.1 List.nodup_nil
      (fun _ h => by simp at h)
    exact ⟨hlay.1, hlay.2.1, hlay.2.2.1, fun v hv => (hlay.2.2.2 v hv).1⟩

private lemma poly_bfsLayers :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × ℕ => bfsLayers p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encBits) (encList encBits)) encUnary)
      (encPair (encList (encOption encUnary)) (encList encUnary)) := by
  let encMats := encPair (encList encBits) (encList encBits)
  let encIn := encPair encMats encUnary
  let encSt := encPair (encList (encOption encUnary)) (encList encUnary)
  have hinit : ComputableInPolyTime (fun p : _ => initBFS p.2) encIn encSt :=
    ((poly_optSet.comp
      (((snd encMats encUnary).prod (const [])).prod ((const 0).prod (const (some 0))))).prod
      (const [0])).of_enc_eq fun _ => rfl
  have hcount : ComputableInPolyTime (fun p : _ => p.2 - 1) encIn encUnary :=
    unary_sub' (snd encMats encUnary) (const 1)
  let B := fun p : (List (List Bool) × List (List Bool)) × ℕ => 16 * ((encIn p).length + 1) ^ 2
  have hB : PolyBounded (fun p => (encIn p).length) B :=
    PolyBounded.of_forall_le 16 2 fun _ => le_rfl
  change ComputableInPolyTime
    (fun p : (List (List Bool) × List (List Bool)) × ℕ =>
      (bfsLayer p.1.1 p.1.2 p.2)^[p.2 - 1] (initBFS p.2))
    encIn encSt
  refine iterateWith (encIn := encIn) (encState := encSt) (encPar := encIn)
    (step := fun (par : (List (List Bool) × List (List Bool)) × ℕ) st =>
      bfsLayer par.1.1 par.1.2 par.2 st)
    id' hcount hinit poly_bfsLayer hB fun p i hi => ?_
  set m := (encIn p).length
  have hN : p.2 ≤ m := by
    have h0 : p.2 = (encUnary p.2).length := by simp [encUnary_apply]
    exact h0 ▸ length_le_encPair_right encMats encUnary p
  by_cases hN_pos : 0 < p.2
  · have hinv := bfsLayers_iterate_inv p.1.1 p.1.2 hN_pos i
    dsimp only at hinv
    set st := (bfsLayer p.1.1 p.1.2 p.2)^[i] (initBFS p.2)
    have henc1 := length_encList_optUnary_le st.1 hinv.1
      fun o ho w hw => le_of_lt (hinv.2.1 o ho w hw)
    have hst2_len : st.2.length ≤ p.2 := by
      calc st.2.length = st.2.toFinset.card := (List.toFinset_card_of_nodup hinv.2.2.1).symm
        _ ≤ (Finset.range p.2).card := Finset.card_le_card fun v hv =>
            Finset.mem_range.mpr (hinv.2.2.2 v (List.mem_toFinset.mp hv))
        _ = p.2 := Finset.card_range p.2
    have henc2 := length_encList_unary_le st.2 (le_trans hst2_len (le_max_right 1 p.2))
      fun v hv => le_of_lt (hinv.2.2.2 v hv)
    have hm1 : max 1 p.2 ≤ m + 1 := max_le_iff.mpr ⟨by omega, by omega⟩
    have hmul1 : p.2 * (2 * p.2 + 3) ≤ m * (2 * m + 3) := Nat.mul_le_mul hN (by omega)
    have hmul2 : max 1 p.2 * (2 * p.2 + 1) ≤ (m + 1) * (2 * m + 1) :=
      Nat.mul_le_mul hm1 (by omega)
    have hquad : 2 * (p.2 * (2 * p.2 + 3)) + 1 + max 1 p.2 * (2 * p.2 + 1) ≤
        16 * (m + 1) ^ 2 := by nlinarith [Nat.zero_le m]
    rw [length_encPair]; dsimp only [B]; linarith
  · have hN0 : p.2 = 0 := by omega
    have hi0 : i = 0 := by omega
    change (encPair (encList (encOption encUnary)) (encList encUnary)
      ((bfsLayer p.1.1 p.1.2 p.2)^[i] (initBFS p.2))).length ≤ B p
    have h0_init : initBFS 0 = ([], [0]) := rfl
    rw [hi0, hN0, Function.iterate_zero_apply, h0_init, length_encPair]
    dsimp only [B]
    have h1 := length_encList_optUnary_le ([] : List (Option ℕ)) (k := 0) (m := 0)
      (by simp) (by simp)
    have h2 := length_encList_unary_le ([0] : List ℕ) (k := 1) (m := 0) (by simp) (by simp)
    have h12 : 2 * (encList (encOption encUnary) []).length + 1 +
        (encList encUnary [0]).length ≤ 2 := by omega
    nlinarith [Nat.zero_le (encIn p).length]

private lemma reconstructStep_inv (parent : List (Option ℕ)) :
    ∀ (k : ℕ),
      let st := (reconstructStep parent)^[k] (some 1, [])
      st.2.length ≤ k ∧
      (∀ u ∈ st.2, u = 1 ∨ some u ∈ parent) ∧
      (st.1 = none ∨ st.1 = some 1 ∨ st.1 ∈ parent)
  | 0 => ⟨le_rfl, fun _ h => by simp at h, Or.inr (Or.inl rfl)⟩
  | k + 1 => by
    have ih := reconstructStep_inv parent k
    dsimp only at ih
    rw [Function.iterate_succ_apply']
    set st := (reconstructStep parent)^[k] (some 1, [])
    have hrec : reconstructStep parent st = match st.1 with
        | none => (none, st.2)
        | some cur => if cur == 0 then (none, 0 :: st.2)
            else (parent.getD cur none, cur :: st.2) := rfl
    rw [hrec]
    cases hst1 : st.1 with
    | none =>
      refine ⟨le_trans ih.1 (Nat.le_succ k), ih.2.1, Or.inl rfl⟩
    | some cur =>
      have hcur_mem : cur = 1 ∨ some cur ∈ parent := by
        rcases ih.2.2 with h | h | h
        · rw [h] at hst1; cases hst1
        · rw [h] at hst1; cases hst1; exact Or.inl rfl
        · rw [hst1] at h; exact Or.inr h
      by_cases h0 : (cur == 0) = true
      · have hcur0 : cur = 0 := by simpa using h0
        subst hcur0
        simp only [beq_self_eq_true, ↓reduceIte, List.length_cons, List.mem_cons]
        refine ⟨by omega, fun u hu => ?_, Or.inl trivial⟩
        rcases hu with rfl | hu2
        · exact hcur_mem
        · exact ih.2.1 u hu2
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.mem_cons]
        refine ⟨by omega, fun u hu => ?_, ?_⟩
        · rcases hu with rfl | hu2
          · exact hcur_mem
          · exact ih.2.1 u hu2
        · rw [List.getD_eq_getElem?_getD]
          cases hget : parent[cur]? with
          | none => exact Or.inl rfl
          | some p => exact Or.inr (Or.inr (List.mem_of_getElem? hget))

private lemma poly_reconstructStep :
    ComputableInPolyTime
      (fun p : List (Option ℕ) × (Option ℕ × List ℕ) => reconstructStep p.1 p.2)
      (encPair (encList (encOption encUnary)) (encPair (encOption encUnary) (encList encUnary)))
      (encPair (encOption encUnary) (encList encUnary)) := by
  let encTbl := encList (encOption encUnary)
  let encSt := encPair (encOption encUnary) (encList encUnary)
  let encIn := encPair encTbl encSt
  have hpar := fst encTbl encSt
  have hst := snd encTbl encSt
  have hopt := fst' hst
  have hacc := snd' hst
  have hcore : ComputableInPolyTime
      (fun p : List (Option ℕ) × (Option ℕ × List ℕ) =>
        p.2.1.elim ((none : Option ℕ), p.2.2) fun cur =>
          if decide (cur = 0) = true then (none, cur :: p.2.2)
          else (p.1.getD cur none, cur :: p.2.2))
      encIn encSt := by
    refine optionElimWithInput hopt ((const none).prod hacc) ?_
    have hpar2 := hpar.comp (fst encIn encUnary)
    have hacc2 := hacc.comp (fst encIn encUnary)
    have hcur := snd encIn encUnary
    refine ite (decide_eq' hcur (const 0))
      ((const none).prod ((cons encUnary).comp (hcur.prod hacc2)))
      ((listGetDWithInput hpar2 hcur none).prod ((cons encUnary).comp (hcur.prod hacc2)))
  exact hcore.of_enc_eq fun p => by
    congr 1
    rcases p with ⟨tbl, opt, acc⟩
    cases opt with
    | none => rfl
    | some cur =>
      dsimp only
      change reconstructStep tbl (some cur, acc) =
        if decide (cur = 0) = true then (none, cur :: acc) else (tbl.getD cur none, cur :: acc)
      have hrec : reconstructStep tbl (some cur, acc) =
          if cur == 0 then (none, 0 :: acc)
          else (tbl.getD cur none, cur :: acc) := rfl
      rw [hrec]
      by_cases h0 : cur = 0 <;> simp [h0]

private lemma poly_reconstructPath :
    ComputableInPolyTime
      (fun p : ℕ × List (Option ℕ) => reconstructPath p.1 p.2)
      (encPair encUnary (encList (encOption encUnary))) (encList encUnary) := by
  let encTbl := encList (encOption encUnary)
  let encIn := encPair encUnary encTbl
  let encSt := encPair (encOption encUnary) (encList encUnary)
  let B := fun p : ℕ × List (Option ℕ) => 16 * ((encIn p).length + 1) ^ 2
  have hB : PolyBounded (fun p => (encIn p).length) B :=
    PolyBounded.of_forall_le 16 2 fun _ => le_rfl
  change ComputableInPolyTime
    (fun p : ℕ × List (Option ℕ) => ((reconstructStep p.2)^[p.1] (some 1, [])).2)
    encIn (encList encUnary)
  refine snd' (iterateWith (encIn := encIn) (encState := encSt) (encPar := encTbl)
    (snd encUnary encTbl) (fst encUnary encTbl) (const (some 1, [])) poly_reconstructStep hB
    fun p i hi => ?_)
  set m := (encIn p).length
  have hN : p.1 ≤ m := by
    have h0 : p.1 = (encUnary p.1).length := by simp [encUnary_apply]
    exact h0 ▸ length_le_encPair_left encUnary encTbl p
  have hpar : (encList (encOption encUnary) p.2).length ≤ m :=
    length_le_encPair_right encUnary encTbl p
  have hinv := reconstructStep_inv p.2 i
  dsimp only at hinv
  set st := (reconstructStep p.2)^[i] (some 1, [])
  have henc1 : (encOption encUnary st.1).length ≤ m + 2 := by
    rcases hinv.2.2 with hnone | h1 | hmem
    · rw [hnone]; simp [encOption_none]
    · rw [h1]; simp [encOption_some, encUnary_apply]
    · have := (inferInstance : SizedListEncoding (encOption encUnary)
        (encList (encOption encUnary))).length_elem_le p.2 st.1 hmem
      omega
  have hel2 : ∀ u ∈ st.2, u ≤ m + 1 := fun u hu => by
    rcases hinv.2.1 u hu with rfl | hmem
    · omega
    · have := (inferInstance : SizedListEncoding (encOption encUnary)
        (encList (encOption encUnary))).length_elem_le p.2 (some u) hmem
      simp only [encOption_some, List.length_cons, encUnary_apply, List.length_replicate] at this
      omega
  have henc2 := length_encList_unary_le st.2 (le_trans hinv.1 hi) hel2
  have hmul : p.1 * (2 * m + 3) ≤ m * (2 * m + 3) := Nat.mul_le_mul hN (by omega)
  have hquad : 2 * (m + 2) + 1 + p.1 * (2 * (m + 1) + 1) ≤ 16 * (m + 1) ^ 2 := by
    nlinarith [Nat.zero_le m]
  rw [length_encPair]; dsimp only [B]; linarith

end BFSPoly

/-! ### 4. Polynomial-Time Augmentation, Ford--Fulkerson, and Extraction -/

section AugmentationAndExtractPoly

private def IsRectMat (N : ℕ) (M : List (List Bool)) : Prop :=
  M.length = N ∧ ∀ r ∈ M, r.length = N

private lemma matSet_isRectMat (N : ℕ) (M : List (List Bool)) (x y : ℕ) (val : Bool) :
    IsRectMat N (matSet N M x y val) := by
  have hm : matSet N M x y val = (List.range N).map fun i => (List.range N).map fun j =>
      if decide (i = x) && decide (j = y) then val else matGet M i j := rfl
  rw [hm]
  refine ⟨by simp, fun r hr => ?_⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr; simp

private lemma zeroMat_isRectMat (N : ℕ) : IsRectMat N (zeroMat N) := by
  have hz : zeroMat N = List.replicate N (List.replicate N false) := rfl
  rw [hz]; exact ⟨by simp, fun r hr => by rw [(List.mem_replicate.mp hr).2]; simp⟩

private lemma foldl_augEdge_isRectMat (N : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (f : List (List Bool)),
      IsRectMat N f → IsRectMat N (L.foldl (fun acc e => augEdge N acc e.1 e.2) f)
  | [], _, hf => hf
  | e :: es, f, hf => by
    refine foldl_augEdge_isRectMat N es (augEdge N f e.1 e.2) ?_
    have he : augEdge N f e.1 e.2 =
        if matGet f e.2 e.1 then matSet N f e.2 e.1 false else matSet N f e.1 e.2 true := rfl
    rw [he]; split_ifs <;> exact matSet_isRectMat N f _ _ _

private lemma ffStep_isRectMat (cap : List (List Bool)) (N : ℕ) {f : List (List Bool)}
    (hf : IsRectMat N f) : IsRectMat N (ffStep cap N f) := by
  have hf' : ffStep cap N f =
      if ((bfsLayers cap f N).1.getD 1 none).isSome then
        augmentAlong N f (reconstructPath N (bfsLayers cap f N).1)
      else f := rfl
  rw [hf']; split_ifs
  · exact foldl_augEdge_isRectMat N _ f hf
  · exact hf

private lemma ffStep_iterate_isRectMat (cap : List (List Bool)) (N : ℕ) :
    ∀ k : ℕ, IsRectMat N ((ffStep cap N)^[k] (zeroMat N))
  | 0 => zeroMat_isRectMat N
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact ffStep_isRectMat cap N (ffStep_iterate_isRectMat cap N k)

private lemma poly_augEdge :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × (ℕ × ℕ) => augEdge p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary (encList encBits)) (encPair encUnary encUnary))
      (encList encBits) := by
  let encLeft := encPair encUnary (encList encBits)
  let encRight := encPair encUnary encUnary
  let encIn := encPair encLeft encRight
  have hL : ComputableInPolyTime Prod.fst encIn encLeft := fst encLeft encRight
  have hR : ComputableInPolyTime Prod.snd encIn encRight := snd encLeft encRight
  have hN := fst' hL; have hf := snd' hL; have hx := fst' hR; have hy := snd' hR
  have hrev := poly_matGet' hf hy hx
  have hb1 := poly_matSet.comp ((hN.prod hf).prod ((hy.prod hx).prod (const false)))
  have hb2 := poly_matSet.comp ((hN.prod hf).prod ((hx.prod hy).prod (const true)))
  exact (ite hrev hb1 hb2).of_enc_eq fun _ => rfl

private lemma poly_augmentAlong :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List ℕ => augmentAlong p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encBits)) (encList encUnary))
      (encList encBits) := by
  let encLeft := encPair encUnary (encList encBits)
  let encRight := encList encUnary
  let encIn := encPair encLeft encRight
  have hL : ComputableInPolyTime (fun p : _ => p.1) encIn encLeft := fst encLeft encRight
  have hR : ComputableInPolyTime (fun p : _ => p.2) encIn encRight := snd encLeft encRight
  have hpar := fst' hL
  have hlist := (zip encUnary encUnary).comp (hR.prod ((listTail encUnary).comp hR))
  have hinit := snd' hL
  let B := fun p : (ℕ × List (List Bool)) × List ℕ => 4 * ((encIn p).length + 1) ^ 2
  have hB : PolyBounded (fun p => (encIn p).length) B :=
    PolyBounded.of_forall_le 4 2 fun _ => le_rfl
  change ComputableInPolyTime
    (fun p : (ℕ × List (List Bool)) × List ℕ =>
      (p.2.zip p.2.tail).foldl (fun acc e => augEdge p.1.1 acc e.1 e.2) p.1.2)
    encIn (encList encBits)
  refine foldlWith (encIn := encIn) (encA := encPair encUnary encUnary)
    (encB := encList encBits) (encL := encList (encPair encUnary encUnary)) (encP := encUnary)
    (step := fun N acc (e : ℕ × ℕ) => augEdge N acc e.1 e.2)
    hpar hlist hinit poly_augEdge hB fun p i _ => ?_
  set L := (p.2.zip p.2.tail).take i
  cases hL : L with
  | nil =>
    have hf : (encList encBits p.1.2).length ≤ (encIn p).length := le_trans
      (length_le_encPair_right encUnary (encList encBits) p.1)
      (length_le_encPair_left encLeft encRight p)
    simp only [List.foldl_nil]; dsimp only [B]
    set m := (encIn p).length; nlinarith [Nat.zero_le m]
  | cons e es =>
    have hrect : IsRectMat p.1.1
        ((e :: es).foldl (fun acc x => augEdge p.1.1 acc x.1 x.2) p.1.2) := by
      refine foldl_augEdge_isRectMat p.1.1 es _ ?_
      have he : augEdge p.1.1 p.1.2 e.1 e.2 =
          if matGet p.1.2 e.2 e.1 then matSet p.1.1 p.1.2 e.2 e.1 false
          else matSet p.1.1 p.1.2 e.1 e.2 true := rfl
      dsimp only; rw [he]; split_ifs <;> exact matSet_isRectMat p.1.1 p.1.2 _ _ _
    have henc := length_encList_bits_le _ (le_of_eq hrect.1) fun r hr => le_of_eq (hrect.2 r hr)
    have hN : p.1.1 ≤ (encIn p).length := by
      have h0 : p.1.1 = (encUnary p.1.1).length := by simp [encUnary_apply]
      exact h0 ▸ le_trans (length_le_encPair_left encUnary (encList encBits) p.1)
        (length_le_encPair_left encLeft encRight p)
    dsimp only [B]; set m := (encIn p).length
    have hmul : p.1.1 * (2 * p.1.1 + 1) ≤ m * (2 * m + 1) := Nat.mul_le_mul hN (by omega)
    nlinarith [Nat.zero_le m]

private lemma poly_ffStep :
    ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × List (List Bool) => ffStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encBits) encUnary) (encList encBits))
      (encList encBits) := by
  let encLeft := encPair (encList encBits) encUnary
  let encRight := encList encBits
  have hL : ComputableInPolyTime (fun p : _ => p.1) (encPair encLeft encRight) encLeft :=
    fst encLeft encRight
  have hf : ComputableInPolyTime (fun p : _ => p.2) (encPair encLeft encRight) encRight :=
    snd encLeft encRight
  have hcap := fst' hL
  have hN := snd' hL
  have hparent := fst' (poly_bfsLayers.comp ((hcap.prod hf).prod hN))
  have hcond := optionIsSome (listGetDWithInput hparent (const 1) none)
  have hpath := poly_reconstructPath.comp (hN.prod hparent)
  have haug := poly_augmentAlong.comp ((hN.prod hf).prod hpath)
  exact (ite hcond haug hf).of_enc_eq fun _ => rfl

private lemma poly_ffSplit_flow :
    ComputableInPolyTime
      (fun I : DDPInstance => (ffStep (splitCapMat I) (splitSize I.n))^[I.n + 1]
        (zeroMat (splitSize I.n)))
      encDDP (encList encBits) := by
  let encPar := encPair (encList encBits) encUnary
  have hpar := poly_splitCapMat.prod (poly_splitSize' poly_n)
  have hcount := unary_add' poly_n (const 1)
  have hinit := poly_zeroMat.comp (poly_splitSize' poly_n)
  let step : List (List Bool) × ℕ → List (List Bool) → List (List Bool) :=
    fun par f => ffStep par.1 par.2 f
  let B := fun I : DDPInstance => 36 * ((encDDP I).length + 1) ^ 2
  have hB : PolyBounded (fun I => (encDDP I).length) B :=
    PolyBounded.of_forall_le 36 2 fun _ => le_rfl
  change ComputableInPolyTime
    (fun I : DDPInstance => (step (splitCapMat I, splitSize I.n))^[I.n + 1]
      (zeroMat (splitSize I.n)))
    encDDP (encList encBits)
  refine iterateWith (encIn := encDDP) (encState := encList encBits) (encPar := encPar)
    hpar hcount hinit poly_ffStep hB fun I i _ => ?_
  have hrect := ffStep_iterate_isRectMat (splitCapMat I) (splitSize I.n) i
  have henc := length_encList_bits_le _ (le_of_eq hrect.1) fun r hr => le_of_eq (hrect.2 r hr)
  have hs := splitSize_le_encDDP I
  set m := (encDDP I).length
  have hmul : splitSize I.n * (2 * splitSize I.n + 1) ≤ (2 * m + 2) * (2 * (2 * m + 2) + 1) :=
    Nat.mul_le_mul hs (by omega)
  have hquad : (2 * m + 2) * (2 * (2 * m + 2) + 1) ≤ 36 * (m + 1) ^ 2 := by
    nlinarith [Nat.zero_le m]
  exact le_trans henc (le_trans hmul hquad)

private lemma poly_ffSplit :
    ComputableInPolyTime ffSplit encDDP (encPair (encList encBits) (encList encUnary)) := by
  have hparent := fst' (poly_bfsLayers.comp
    ((poly_splitCapMat.prod poly_ffSplit_flow).prod (poly_splitSize' poly_n)))
  have hsStar : ComputableInPolyTime
      (fun I : DDPInstance => (List.range (splitSize I.n)).filter fun x =>
        ((bfsLayers (splitCapMat I)
          ((ffStep (splitCapMat I) (splitSize I.n))^[I.n + 1] (zeroMat (splitSize I.n)))
          (splitSize I.n)).1.getD x none).isSome)
      encDDP (encList encUnary) := by
    refine filterWithInput (range.comp (poly_splitSize' poly_n)) ?_
    exact optionIsSome (listGetDWithInput (hparent.comp (fst encDDP encUnary))
      (snd encDDP encUnary) none)
  exact (poly_ffSplit_flow.prod hsStar).of_enc_eq fun _ => rfl

private def traceStepRev (n : ℕ) (f : List (List Bool))
    (st : Option ℕ × List ℕ) : Option ℕ × List ℕ :=
  match st.1 with
  | none => (none, st.2)
  | some v =>
    if matGet f (vOut n v) 1 then (none, v :: st.2)
    else
      match nextFlowVertex n (matGet f) v with
      | none => (none, v :: st.2)
      | some w => (some w, v :: st.2)

private lemma traceStepRev_iterate_eq (n : ℕ) (f : List (List Bool)) :
    ∀ (k v : ℕ) (acc : List ℕ),
      ((traceStepRev n f)^[k + 1] (some v, acc)).2 =
        (traceFlow n (matGet f) k v).reverse ++ acc
  | 0, v, acc => by
    rw [Nat.zero_add, Function.iterate_one]
    simp only [traceFlow_zero, List.reverse_singleton, List.singleton_append]
    dsimp only [traceStepRev]
    split_ifs
    · rfl
    · cases nextFlowVertex n (matGet f) v <;> rfl
  | k + 1, v, acc => by
    have hfreeze : ∀ m, ((traceStepRev n f)^[m] (none, v :: acc)).2 = v :: acc := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
    rw [Function.iterate_succ_apply]
    dsimp only [traceStepRev]
    have htf : traceFlow n (matGet f) (k + 1) v =
        if matGet f (vOut n v) 1 then [v]
        else match nextFlowVertex n (matGet f) v with
          | none => [v]
          | some w => v :: traceFlow n (matGet f) k w := rfl
    rw [htf]
    by_cases hsnk : matGet f (vOut n v) 1 = true
    · simp only [hsnk, ↓reduceIte]
      rw [hfreeze (k + 1)]; simp
    · simp only [hsnk, Bool.false_eq_true, ↓reduceIte]
      cases hnext : nextFlowVertex n (matGet f) v with
      | none => rw [hfreeze (k + 1)]; simp
      | some w =>
        rw [traceStepRev_iterate_eq n f k w (v :: acc)]
        simp [List.reverse_cons, List.append_assoc]

private lemma traceStepRev_inv (n : ℕ) (f : List (List Bool)) (v₀ : ℕ) :
    ∀ (k : ℕ),
      let st := (traceStepRev n f)^[k] (some v₀, [])
      st.2.length ≤ k ∧
      (∀ u ∈ st.2, u = v₀ ∨ u < n) ∧
      (st.1 = none ∨ ∃ u, st.1 = some u ∧ (u = v₀ ∨ u < n))
  | 0 => ⟨le_rfl, fun _ h => by simp at h, Or.inr ⟨v₀, rfl, Or.inl rfl⟩⟩
  | k + 1 => by
    have ih := traceStepRev_inv n f v₀ k
    dsimp only at ih
    rw [Function.iterate_succ_apply']
    set st := (traceStepRev n f)^[k] (some v₀, [])
    dsimp only [traceStepRev]
    cases hst1 : st.1 with
    | none => exact ⟨le_trans ih.1 (Nat.le_succ k), ih.2.1, Or.inl rfl⟩
    | some v =>
      have hv_bnd : v = v₀ ∨ v < n := by
        rcases ih.2.2 with h | ⟨u, hu, hb⟩
        · rw [h] at hst1; cases hst1
        · rw [hu] at hst1; cases hst1; exact hb
      by_cases hsnk : matGet f (vOut n v) 1 = true
      · simp only [hsnk, ↓reduceIte, List.length_cons, List.mem_cons]
        refine ⟨by omega, fun u hu => ?_, Or.inl trivial⟩
        rcases hu with rfl | hu2
        · exact hv_bnd
        · exact ih.2.1 u hu2
      · simp only [hsnk, Bool.false_eq_true, ↓reduceIte]
        cases hnext : nextFlowVertex n (matGet f) v with
        | none =>
          simp only [List.length_cons, List.mem_cons]
          refine ⟨by omega, fun u hu => ?_, Or.inl trivial⟩
          rcases hu with rfl | hu2 <;> [exact hv_bnd; exact ih.2.1 u hu2]
        | some w =>
          have hnext' : (List.range n).find? (fun w => matGet f (vOut n v) (vIn w)) = some w :=
            hnext
          have hw_lt : w < n := List.mem_range.mp (List.mem_of_find?_eq_some hnext')
          simp only [List.length_cons, List.mem_cons]
          refine ⟨by omega, fun u hu => ?_, Or.inr ⟨w, rfl, Or.inr hw_lt⟩⟩
          rcases hu with rfl | hu2 <;> [exact hv_bnd; exact ih.2.1 u hu2]

private lemma poly_nextFlowVertex :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × ℕ => nextFlowVertex p.1.1 (matGet p.1.2) p.2)
      (encPair (encPair encUnary (encList encBits)) encUnary)
      (encOption encUnary) := by
  let encNF := encPair encUnary (encList encBits)
  let encIn := encPair encNF encUnary
  change ComputableInPolyTime
    (fun p : (ℕ × List (List Bool)) × ℕ =>
      (List.range p.1.1).find? fun w => matGet p.1.2 (vOut p.1.1 p.2) (vIn w))
    encIn (encOption encUnary)
  refine findWithInput (range.comp (fst' (fst encNF encUnary))) ?_
  have hL := fst encIn encUnary
  exact poly_matGet' (snd' (fst' hL)) (poly_vOut' (fst' (fst' hL)) (snd' hL))
    (poly_vIn' (snd encIn encUnary))

private lemma poly_traceStepRev :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × (Option ℕ × List ℕ) => traceStepRev p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encBits))
        (encPair (encOption encUnary) (encList encUnary)))
      (encPair (encOption encUnary) (encList encUnary)) := by
  let encNF := encPair encUnary (encList encBits)
  let encSt := encPair (encOption encUnary) (encList encUnary)
  let encIn := encPair encNF encSt
  have hnf := fst encNF encSt
  have hst := snd encNF encSt
  have hcore : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × (Option ℕ × List ℕ) =>
        p.2.1.elim ((none : Option ℕ), p.2.2) fun v =>
          if matGet p.1.2 (vOut p.1.1 v) 1 then (none, v :: p.2.2)
          else (nextFlowVertex p.1.1 (matGet p.1.2) v).elim (none, v :: p.2.2)
            fun w => (some w, v :: p.2.2))
      encIn encSt := by
    refine optionElimWithInput (fst' hst) ((const none).prod (snd' hst)) ?_
    have hn := fst' (hnf.comp (fst encIn encUnary))
    have hf := snd' (hnf.comp (fst encIn encUnary))
    have hacc := (snd' hst).comp (fst encIn encUnary)
    have hv := snd encIn encUnary
    have hsnk := poly_matGet' hf (poly_vOut' hn hv) (const 1)
    have hnext := poly_nextFlowVertex.comp ((hn.prod hf).prod hv)
    have hpush := (cons encUnary).comp (hv.prod hacc)
    have helse := optionElimWithInput
      (body := fun (q : ((ℕ × List (List Bool)) × (Option ℕ × List ℕ)) × ℕ) (w : ℕ) =>
        (some w, q.2 :: q.1.2.2))
      hnext ((const none).prod hpush)
      ((optionSome encUnary |>.comp (snd (encPair encIn encUnary) encUnary)).prod
        (hpush.comp (fst (encPair encIn encUnary) encUnary)))
    exact ite hsnk ((const none).prod hpush) helse
  exact hcore.of_enc_eq fun p => by
    congr 1
    dsimp only [traceStepRev]
    cases p.2.1 with
    | none => rfl
    | some v =>
      simp only [Option.elim_some]
      split_ifs with h
      · rfl
      · cases nextFlowVertex p.1.1 (matGet p.1.2) v <;> rfl

private lemma poly_traceFlow :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × ℕ => traceFlow p.1.1 (matGet p.1.2) p.1.1 p.2)
      (encPair (encPair encUnary (encList encBits)) encUnary)
      (encList encUnary) := by
  let encNF := encPair encUnary (encList encBits)
  let encIn := encPair encNF encUnary
  let encSt := encPair (encOption encUnary) (encList encUnary)
  let B := fun p : (ℕ × List (List Bool)) × ℕ => 16 * ((encIn p).length + 1) ^ 2
  have hB : PolyBounded (fun p => (encIn p).length) B :=
    PolyBounded.of_forall_le 16 2 fun _ => le_rfl
  have hloop : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × ℕ =>
        ((traceStepRev p.1.1 p.1.2)^[p.1.1 + 1] (some p.2, [])).2)
      encIn (encList encUnary) := by
    refine snd' (iterateWith (encIn := encIn) (encState := encSt) (encPar := encNF)
      (step := fun (par : ℕ × List (List Bool)) st => traceStepRev par.1 par.2 st)
      (fst encNF encUnary) (unary_add' (fst' (fst encNF encUnary)) (const 1))
      ((optionSome encUnary |>.comp (snd encNF encUnary)).prod (const []))
      poly_traceStepRev hB fun p i hi => ?_)
    set m := (encIn p).length
    have hn : p.1.1 ≤ m := by
      have h0 : p.1.1 = (encUnary p.1.1).length := by simp [encUnary_apply]
      exact h0 ▸ le_trans (length_le_encPair_left encUnary (encList encBits) p.1)
        (length_le_encPair_left encNF encUnary p)
    have hv : p.2 ≤ m := by
      have h0 : p.2 = (encUnary p.2).length := by simp [encUnary_apply]
      exact h0 ▸ length_le_encPair_right encNF encUnary p
    have hinv := traceStepRev_inv p.1.1 p.1.2 p.2 i
    dsimp only at hinv
    set st := (traceStepRev p.1.1 p.1.2)^[i] (some p.2, [])
    have henc1 : (encOption encUnary st.1).length ≤ max p.1.1 p.2 + 2 := by
      rcases hinv.2.2 with hnone | ⟨u, hu, hb⟩
      · rw [hnone]; simp [encOption_none]
      · rw [hu]; simp only [encOption_some, List.length_cons, encUnary_apply,
          List.length_replicate]; omega
    have henc2 := length_encList_unary_le (m := max p.1.1 p.2) st.2 (le_trans hinv.1 hi)
      fun u hu => by rcases hinv.2.1 u hu with rfl | hu' <;> omega
    have hmax : max p.1.1 p.2 ≤ m := max_le_iff.mpr ⟨hn, hv⟩
    have hmul : (p.1.1 + 1) * (2 * max p.1.1 p.2 + 1) ≤ (m + 1) * (2 * m + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hquad : 2 * (max p.1.1 p.2 + 2) + 1 + (p.1.1 + 1) * (2 * max p.1.1 p.2 + 1) ≤
        16 * (m + 1) ^ 2 := by nlinarith [Nat.zero_le m]
    rw [length_encPair]; dsimp only [B]; linarith
  have hrev := (listReverse encUnary).comp hloop
  refine hrev.of_enc_eq fun p => ?_
  dsimp only [Function.comp_def]
  rw [traceStepRev_iterate_eq p.1.1 p.1.2]
  simp [List.append_nil, List.reverse_reverse]

private lemma poly_extractPaths_unary :
    ComputableInPolyTime
      (fun p : DDPInstance × List (List Bool) => extractPaths p.1 (matGet p.2))
      (encPair encDDP (encList encBits))
      (encList (encList encUnary)) := by
  let encIn := encPair encDDP (encList encBits)
  have hI := fst encDDP (encList encBits)
  have hf := snd encDDP (encList encBits)
  have hfilt : ComputableInPolyTime
      (fun p : DDPInstance × List (List Bool) =>
        (List.range p.1.n).filter fun a => matGet p.2 0 (vIn a))
      encIn (encList encUnary) := by
    refine filterWithInput (range.comp (poly_n.comp hI)) ?_
    exact poly_matGet' (hf.comp (fst encIn encUnary)) (const 0) (poly_vIn' (snd encIn encUnary))
  change ComputableInPolyTime
    (fun p : DDPInstance × List (List Bool) =>
      ((List.range p.1.n).filter fun a => matGet p.2 0 (vIn a)).map
        (traceFlow p.1.n (matGet p.2) p.1.n))
    encIn (encList (encList encUnary))
  refine mapWithInput hfilt ?_
  exact poly_traceFlow.comp
    (((poly_n.comp (hI.comp (fst encIn encUnary))).prod (hf.comp (fst encIn encUnary))).prod
      (snd encIn encUnary))

private lemma poly_sepOfCutList_unary :
    ComputableInPolyTime
      (fun p : DDPInstance × List ℕ => sepOfCutList p.1 p.2)
      (encPair encDDP (encList encUnary)) (encList encUnary) := by
  let encIn := encPair encDDP (encList encUnary)
  let encMid := encPair encIn encUnary
  change ComputableInPolyTime
    (fun p : DDPInstance × List ℕ =>
      (List.range p.1.n).filter fun v =>
        (p.1.inA v && !p.2.contains (vIn v)) ||
        (p.2.contains (vIn v) && !p.2.contains (vOut p.1.n v)) ||
        (p.2.contains (vOut p.1.n v) &&
          (p.1.inB v || (List.range p.1.n).any fun w => p.1.adj v w && !p.2.contains (vIn w))))
    encIn (encList encUnary)
  refine filterWithInput (range.comp (poly_n.comp (fst encDDP (encList encUnary)))) ?_
  have hI : ComputableInPolyTime (fun q : (DDPInstance × List ℕ) × ℕ => q.1.1) encMid encDDP :=
    fst' (fst encIn encUnary)
  have hS : ComputableInPolyTime (fun q : (DDPInstance × List ℕ) × ℕ => q.1.2)
      encMid (encList encUnary) :=
    snd' (fst encIn encUnary)
  have hv : ComputableInPolyTime (fun q : (DDPInstance × List ℕ) × ℕ => q.2) encMid encUnary :=
    snd encIn encUnary
  have hvIn := poly_vIn' hv
  have hvOut := poly_vOut' (poly_n.comp hI) hv
  have hS_vIn := contains hS hvIn
  have hS_vOut := contains hS hvOut
  have hc1 := bool_and.comp ((poly_inA' hI hv).prod (bool_not.comp hS_vIn))
  have hc2 := bool_and.comp (hS_vIn.prod (bool_not.comp hS_vOut))
  have hany : ComputableInPolyTime
      (fun q : (DDPInstance × List ℕ) × ℕ =>
        (List.range q.1.1.n).any fun w => q.1.1.adj q.2 w && !q.1.2.contains (vIn w))
      encMid encBool := by
    refine anyWithInput (range.comp (poly_n.comp hI)) ?_
    have hadj := poly_adj' (hI.comp (fst encMid encUnary)) (hv.comp (fst encMid encUnary))
      (snd encMid encUnary)
    have hnot := bool_not.comp (contains (hS.comp (fst encMid encUnary))
      (poly_vIn' (snd encMid encUnary)))
    exact bool_and.comp (hadj.prod hnot)
  have hc3 := bool_and.comp (hS_vOut.prod (bool_or.comp ((poly_inB' hI hv).prod hany)))
  exact bool_or.comp ((bool_or.comp (hc1.prod hc2)).prod hc3)

end AugmentationAndExtractPoly

/-! ### 5. Main Polynomial-Time Solver Certificates and Membership in `P` -/

section MainComplexity

private lemma poly_pathsToBinary :
    ComputableInPolyTime (List.map (List.map (id : ℕ → ℕ)))
      (encList (encList encUnary)) (encList (encList encNat)) := map (map unary_to_binary)

/-- `maxDisjointPaths` is computable in deterministic polynomial time on multi-tape Turing machines
with respect to `encDDP` and `encOption (encPair (encList (encList encNat)) (encList encNat))`. -/
theorem computableInPolyTime_maxDisjointPaths :
    ComputableInPolyTime maxDisjointPaths encDDP
      (encOption (encPair (encList (encList encNat)) (encList encNat))) := by
  have hP_unary := poly_extractPaths_unary.comp (id'.prod (fst' poly_ffSplit))
  have hY_unary := poly_sepOfCutList_unary.comp (id'.prod (snd' poly_ffSplit))
  have hP_bin : ComputableInPolyTime
      (fun I : DDPInstance => extractPaths I (matGet (ffSplit I).1))
      encDDP (encList (encList encNat)) :=
    (poly_pathsToBinary.comp hP_unary).of_enc_eq fun I => by simp
  have hY_bin : ComputableInPolyTime
      (fun I : DDPInstance => sepOfCutList I (ffSplit I).2)
      encDDP (encList encNat) :=
    ((map unary_to_binary).comp hY_unary).of_enc_eq fun I => by simp
  have hsome := (optionSome (encPair (encList (encList encNat)) (encList encNat))).comp
    (hP_bin.prod hY_bin)
  exact (ite poly_isWellFormedBool hsome (const none)).of_enc_eq fun _ => rfl

/-- `constructDisjointPaths` is computable in deterministic polynomial time on multi-tape Turing
machines with respect to `encDDP` and `encOption (encList (encList encNat))`. -/
theorem computableInPolyTime_constructDisjointPaths :
    ComputableInPolyTime constructDisjointPaths encDDP
      (encOption (encList (encList encNat))) := by
  have hle0 := intBin_le' poly_target (const 0)
  have hgt := intBin_lt' (intBin_natCast_unary.comp poly_n) poly_target
  have hk_unary := binary_min_unary' poly_n (intBin_toNat.comp poly_target)
  have hP_unary := poly_extractPaths_unary.comp (id'.prod (fst' poly_ffSplit))
  have hlen_le := unary_le' hk_unary ((length_list (encList encUnary)).comp hP_unary)
  have htake_unary := listTakeWithInput hP_unary hk_unary
  have htake_bin : ComputableInPolyTime
      (fun I : DDPInstance =>
        (extractPaths I (matGet (ffSplit I).1)).take (min I.n I.target.toNat))
      encDDP (encList (encList encNat)) :=
    (poly_pathsToBinary.comp htake_unary).of_enc_eq fun I => by simp
  have hinner := ite_decide hlen_le
    ((optionSome (encList (encList encNat))).comp htake_bin) (const none)
  exact (ite poly_isWellFormedBool
    (ite_decide hle0 (const (some [])) (ite_decide hgt (const none) hinner))
    (const none)).of_enc_eq fun _ => rfl

/-- `decideDisjointPaths` is computable in deterministic polynomial time on multi-tape Turing
machines with respect to `encDDP` and `encBool`. -/
theorem computableInPolyTime_decideDisjointPaths :
    ComputableInPolyTime decideDisjointPaths encDDP encBool :=
  optionIsSome computableInPolyTime_constructDisjointPaths

/-- **Membership in P**: the directed set-to-set vertex-disjoint paths language `ddpLanguage`
belongs to `Cslib.Complexity.P encDDP`. -/
theorem ddpLanguage_mem_P : ddpLanguage ∈ P encDDP :=
  ⟨decideDisjointPaths, computableInPolyTime_decideDisjointPaths,
    fun I => (decideDisjointPaths_eq_true_iff I).symm⟩

end MainComplexity

end PaperLib.Computability.DirectedDisjointPaths
