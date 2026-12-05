module

public import PaperLib.Optimization.IntegerProgramming.ExtremalKnapsack.BinaryInstanceDecoding
public import PaperLib.Optimization.IntegerProgramming.ExtremalKnapsack.DynamicProgramming

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Pseudo-Polynomial and Bounded-Weight Complexity of Exact Knapsack DP

Fixed-width bit-vector implementations (`Optimization.dpLayerBits`, `Optimization.exactCellBits`)
of the weight-indexed extremal knapsack dynamic program and proofs that `exactPackDP`,
`exactPackDPSol`, `exactCoverDP`, and `exactCoverDPSol` run in deterministic polynomial time
(`Computability.ComputableInPolyTime`) when the capacity/threshold bound is supplied in unary,
bounded polynomially in the encoding length, or bounded via polynomially bounded item weights.

## Main declarations

- **Bit-vector DP layers & exact cells**: `Optimization.dpLayerBits`,
  `Optimization.dpLayerBits_def`, `Optimization.exactCellBits`, `Optimization.exactCellBits_def`,
  `Optimization.dpLayerBits_spec`, `Optimization.betterOpt_assoc`,
  `Optimization.iterUnary_betterCellBits_eq`, `Optimization.exactCellBits_eq`,
  `Optimization.exactDP_of_cellBits`.
- **Unary-bound polynomial time**: `Optimization.computableInPolyTime_exactPackDP_unary`,
  `Optimization.computableInPolyTime_exactPackDPSol_unary`,
  `Optimization.computableInPolyTime_exactCoverDP_unary`,
  `Optimization.computableInPolyTime_exactCoverDPSol_unary`.
- **Polynomially bounded threshold/capacity**:
  `Optimization.computableInPolyTime_exactPackDP_of_bound_poly`,
  `Optimization.computableInPolyTime_exactPackDPSol_of_bound_poly`,
  `Optimization.computableInPolyTime_exactCoverDP_of_bound_poly`,
  `Optimization.computableInPolyTime_exactCoverDPSol_of_bound_poly`.
- **Polynomially bounded item weights**:
  `Optimization.computableInPolyTime_exactPackDP_of_weight_poly`,
  `Optimization.computableInPolyTime_exactPackDPSol_of_weight_poly`,
  `Optimization.computableInPolyTime_exactCoverDP_of_weight_poly`,
  `Optimization.computableInPolyTime_exactCoverDPSol_of_weight_poly`.
-/

public section

namespace Optimization

open Computability PaperLib.Computability.Complexity.MaxKCover

private abbrev PackInst := ExtremalKnapsackInstance

private abbrev encPack : PackInst → List Bool := encodeExtremalKnapsackTuple

private abbrev wbOf (x : PackInst) : ℕ := (encPack x).length + x.1 + 2

/-! ### Section 1: Bit-Vector Dynamic Programming Table Equivalence -/

section DPTableSimulation

/-- Fixed-width bit-vector implementation of `dpLayer` over `rem` suffix items and `s ≤ u`. -/
def dpLayerBits (isMin : Bool) (L : List Bool) (n u hi rem : ℕ) : List Bool :=
  let W_b := L.length + n + 2; let cellW := 1 + W_b + n
  iterTableDP (fun _ ↦ rem)
    (fun _ ↦ (List.range ((u + 1) * cellW)).map fun pos ↦
      decide (pos / cellW = 0 && pos % cellW = 0))
    (fun p ↦
      let m := p.1.2; let prev := p.2
      let k := uniqueWitnessUnary n fun i ↦ decide (rankBits L n 2 i = n - 1 - m)
      let wIdx := decodeTok L (2 + k); let vIdx := decodeTok L (2 + n + k)
      let wVal := binToUnaryBounded wIdx (u + 1)
      let kMask := (List.range n).map fun j ↦ decide (j = k)
      (List.range ((u + 1) * cellW)).map fun pos ↦
        let s := pos / cellW; let off := pos % cellW
        let skip := readSlice prev (s * cellW) cellW
        let take := if s ≤ hi && binLe wIdx (binOfUnary s) then
          combineCellBits W_b n vIdx kMask (readSlice prev ((s - wVal) * cellW) cellW)
        else List.replicate cellW false
        (betterCellBits isMin W_b skip take).getD off false) ()

/-- Definitional unfolding lemma for `Optimization.dpLayerBits`. -/
lemma dpLayerBits_def (isMin : Bool) (L : List Bool) (n u hi rem : ℕ) :
    dpLayerBits isMin L n u hi rem =
      let W_b := L.length + n + 2; let cellW := 1 + W_b + n
      iterTableDP (fun _ ↦ rem)
        (fun _ ↦ (List.range ((u + 1) * cellW)).map fun pos ↦
          decide (pos / cellW = 0 && pos % cellW = 0))
        (fun p ↦
          let m := p.1.2; let prev := p.2
          let k := uniqueWitnessUnary n fun i ↦ decide (rankBits L n 2 i = n - 1 - m)
          let wIdx := decodeTok L (2 + k); let vIdx := decodeTok L (2 + n + k)
          let wVal := binToUnaryBounded wIdx (u + 1)
          let kMask := (List.range n).map fun j ↦ decide (j = k)
          (List.range ((u + 1) * cellW)).map fun pos ↦
            let s := pos / cellW; let off := pos % cellW
            let skip := readSlice prev (s * cellW) cellW
            let take := if s ≤ hi && binLe wIdx (binOfUnary s) then
              combineCellBits W_b n vIdx kMask (readSlice prev ((s - wVal) * cellW) cellW)
            else List.replicate cellW false
            (betterCellBits isMin W_b skip take).getD off false) () := by
  unfold dpLayerBits; rfl

/-- Fixed-width bit-vector implementation of `exactPackCell` (`isMin = true`) and
`exactCoverCell` (`isMin = false`). -/
def exactCellBits (isMin : Bool) (L : List Bool) (n u : ℕ) : List Bool :=
  let W_b := L.length + n + 2; let cellW := 1 + W_b + n
  let allMask := List.replicate n true
  let allW := candSumBits L n 2 W_b allMask; let allV := candSumBits L n (2 + n) W_b allMask
  if isMin && binLe allW (binOfUnary u) then true :: padBitsRight W_b allV ++ allMask
  else if !isMin && decide (u = 0) then true :: List.replicate (W_b + n) false
  else
    iterTableDP (fun _ ↦ n) (fun _ ↦ List.replicate cellW false)
      (fun p ↦
        let k := p.1.2; let best := p.2
        let idx := uniqueWitnessUnary n fun i ↦ decide (rankBits L n 2 i = k)
        let wi := decodeTok L (2 + idx); let vi := decodeTok L (2 + n + idx)
        let preMask := (List.range n).map fun j ↦ decide (rankBits L n 2 j < k)
        let pW := candSumBits L n 2 W_b preMask; let pV := candSumBits L n (2 + n) W_b preMask
        let idxMask := (List.range n).map fun j ↦ decide (j = idx)
        let cand := if isMin then
          if binLe pW (binOfUnary u) then
            let pW_u := binToUnaryBounded pW (u + 1); let w_u := binToUnaryBounded wi (u + 1)
            let lo := if u + 1 ≤ pW_u + w_u then 0 else u + 1 - pW_u - w_u
            let hi := u - pW_u; let tbl := dpLayerBits true L n u hi (n - 1 - k)
            let bestS := iterUnary (fun q ↦
              betterCellBits true W_b q.2 (readSlice tbl ((lo + q.1.2) * cellW) cellW))
              (fun _ ↦ List.replicate cellW false) () (hi + 1 - lo)
            combineCellBits W_b n pV preMask bestS
          else List.replicate cellW false
        else
          if binLe (binOfUnary u) wi then true :: padBitsRight W_b vi ++ idxMask
          else
            let w_u := binToUnaryBounded wi (u + 1); let lo := u - w_u; let hi := u - 1
            let tbl := dpLayerBits false L n u hi (n - 1 - k)
            let bestS := iterUnary (fun q ↦
              betterCellBits false W_b q.2 (readSlice tbl ((lo + q.1.2) * cellW) cellW))
              (fun _ ↦ List.replicate cellW false) () (hi + 1 - lo)
            combineCellBits W_b n vi idxMask bestS
        betterCellBits isMin W_b best cand) ()

/-- Definitional unfolding lemma for `Optimization.exactCellBits`. -/
lemma exactCellBits_def (isMin : Bool) (L : List Bool) (n u : ℕ) :
    exactCellBits isMin L n u =
      let W_b := L.length + n + 2; let cellW := 1 + W_b + n
      let allMask := List.replicate n true
      let allW := candSumBits L n 2 W_b allMask; let allV := candSumBits L n (2 + n) W_b allMask
      if isMin && binLe allW (binOfUnary u) then true :: padBitsRight W_b allV ++ allMask
      else if !isMin && decide (u = 0) then true :: List.replicate (W_b + n) false
      else
        iterTableDP (fun _ ↦ n) (fun _ ↦ List.replicate cellW false)
          (fun p ↦
            let k := p.1.2; let best := p.2
            let idx := uniqueWitnessUnary n fun i ↦ decide (rankBits L n 2 i = k)
            let wi := decodeTok L (2 + idx); let vi := decodeTok L (2 + n + idx)
            let preMask := (List.range n).map fun j ↦ decide (rankBits L n 2 j < k)
            let pW := candSumBits L n 2 W_b preMask; let pV := candSumBits L n (2 + n) W_b preMask
            let idxMask := (List.range n).map fun j ↦ decide (j = idx)
            let cand := if isMin then
              if binLe pW (binOfUnary u) then
                let pW_u := binToUnaryBounded pW (u + 1); let w_u := binToUnaryBounded wi (u + 1)
                let lo := if u + 1 ≤ pW_u + w_u then 0 else u + 1 - pW_u - w_u
                let hi := u - pW_u; let tbl := dpLayerBits true L n u hi (n - 1 - k)
                let bestS := iterUnary (fun q ↦
                  betterCellBits true W_b q.2 (readSlice tbl ((lo + q.1.2) * cellW) cellW))
                  (fun _ ↦ List.replicate cellW false) () (hi + 1 - lo)
                combineCellBits W_b n pV preMask bestS
              else List.replicate cellW false
            else
              if binLe (binOfUnary u) wi then true :: padBitsRight W_b vi ++ idxMask
              else
                let w_u := binToUnaryBounded wi (u + 1); let lo := u - w_u; let hi := u - 1
                let tbl := dpLayerBits false L n u hi (n - 1 - k)
                let bestS := iterUnary (fun q ↦
                  betterCellBits false W_b q.2 (readSlice tbl ((lo + q.1.2) * cellW) cellW))
                  (fun _ ↦ List.replicate cellW false) () (hi + 1 - lo)
                combineCellBits W_b n vi idxMask bestS
            betterCellBits isMin W_b best cand) () := by
  unfold exactCellBits; rfl

/-- Slot `s` of `dpLayerBits isMin (encPack x) x.1 u hi rem` encodes slot `s` of `dpLayer`. -/
theorem dpLayerBits_spec (isMin : Bool) (x : ExtremalKnapsackInstance) (u hi : ℕ)
    (hhi : hi ≤ u) :
    ∀ rem ≤ x.1, ∀ s ≤ hi,
      let cellW := 1 + ((encodeExtremalKnapsackTuple x).length + x.1 + 2) + x.1
      readSlice (dpLayerBits isMin (encodeExtremalKnapsackTuple x) x.1 u hi rem)
          (s * cellW) cellW =
        encDPCell ((encodeExtremalKnapsackTuple x).length + x.1 + 2) x.1
          ((dpLayer isMin x.2.1 x.2.2.1 (itemAtRank x.2.1) hi rem).getD s none) := by
  intro rem; induction rem with
  | zero =>
    intro _ s _ cellW
    have hget_rhs : (dpLayer isMin x.2.1 x.2.2.1 (itemAtRank x.2.1) hi 0).getD s none =
        if s = 0 then some (0, ∅) else none := by
      cases s with
      | zero => simp [dpLayer_zero]
      | succ s' =>
        rw [dpLayer_zero, List.getD_cons_succ, List.getD_eq_getElem?_getD,
          List.getElem?_replicate]
        simp only [Nat.add_one_ne_zero, ↓reduceIte]
        by_cases h : s' < hi <;> simp [h]
    rw [hget_rhs]
    refine List.ext_getElem (by simp [encDPCell_length, cellW]) fun off hoff _ ↦ ?_
    have hoff' : off < cellW := by simpa using hoff
    have hpos_lt : s * cellW + off < (u + 1) * cellW := by
      have h1 : (s + 1) * cellW ≤ (u + 1) * cellW := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at h1; omega
    simp only [readSlice_def, List.getElem_map, List.getElem_range]
    rw [dpLayerBits_def, iterTableDP_def, iterUnary_zero, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact hpos_lt),
      List.getElem_map, List.getElem_range,
      Option.getD_some, Nat.add_comm (s * cellW) off,
      Nat.add_mul_div_right _ _ (by omega : 0 < cellW), Nat.div_eq_of_lt hoff', zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff']
    cases s with
    | zero =>
      cases off with
      | zero => simp [encDPCell_def]
      | succ off' =>
        simp only [↓reduceIte, encDPCell_def, encodeBinaryNat_zero,
          padBitsRight_def, List.take_nil, List.length_nil, Nat.sub_zero, List.nil_append]
        simp
    | succ s' => simp [encDPCell_def]
  | succ m ih =>
    intro hm s hs cellW; have hmn : m < x.1 := by omega
    have hord_inj : Function.Injective (itemAtRank x.2.1) := by
      rw [itemAtRank_eq_sort]; exact (Tuple.sort x.2.1).injective
    let kf : Fin x.1 := ⟨x.1 - 1 - m, by omega⟩; let idx := itemAtRank x.2.1 kf
    have huw := uniqueWitness_rankBits x kf
    have hdp_eq : (dpLayer isMin x.2.1 x.2.2.1 (itemAtRank x.2.1) hi (m + 1)).getD s none =
        betterOpt isMin ((dpLayer isMin x.2.1 x.2.2.1 (itemAtRank x.2.1) hi m).getD s none)
          (if x.2.1 idx ≤ s then
            match (dpLayer isMin x.2.1 x.2.2.1 (itemAtRank x.2.1) hi m).getD (s - x.2.1 idx) none
            with | none => none | some (val, S) => some (val + x.2.2.1 idx, insert idx S)
          else none) := by
      rw [dpLayer_succ, dite_eq_left hmn, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp; omega)]
      simp only [List.getElem_range, Option.map_some, Option.getD_some]
      dsimp only [idx, kf]; congr 2
      cases (dpLayer isMin x.2.1 x.2.2.1 (itemAtRank x.2.1) hi m).getD
        (s - x.2.1 (itemAtRank x.2.1 ⟨x.1 - 1 - m, by omega⟩)) none <;> rfl
    have hspec_s :=
      dpLayer_spec isMin x.2.1 x.2.2.1 (itemAtRank x.2.1) hord_inj hi m (by omega) s hs
    have ha_lt : ∀ p, (dpLayer isMin x.2.1 x.2.2.1 (itemAtRank x.2.1) hi m).getD s none = some p →
        p.1 < 2 ^ wbOf x := fun p hp ↦ by
      rw [hp] at hspec_s; rw [← hspec_s.2.2.1]; exact (subset_sum_lt_pow_Wb x p.2).2
    have hval_ins_lt : ∀ val (S : Finset (Fin x.1)),
        (dpLayer isMin x.2.1 x.2.2.1 (itemAtRank x.2.1) hi m).getD (s - x.2.1 idx) none =
          some (val, S) →
          val < 2 ^ wbOf x ∧ x.2.2.1 idx + val < 2 ^ wbOf x := fun val S hcell ↦ by
      have hsp := dpLayer_spec isMin x.2.1 x.2.2.1 (itemAtRank x.2.1) hord_inj hi m (by omega)
        (s - x.2.1 idx) (by omega)
      rw [hcell] at hsp
      refine ⟨by rw [← hsp.2.2.1]; exact (subset_sum_lt_pow_Wb x S).2, ?_⟩
      have hnot : idx ∉ S := fun hmem ↦ by
        obtain ⟨r, hr, hrk⟩ := Finset.mem_image.mp (hsp.1 hmem)
        have h12 := congrArg Fin.val (hord_inj hrk)
        rw [Finset.mem_filter] at hr; dsimp only [idx, kf] at h12; omega
      rw [← hsp.2.2.1, ← totalValue_insert x.2.2.1 hnot]
      exact (subset_sum_lt_pow_Wb x (insert idx S)).2
    have htake_eq : (if decide (s ≤ hi) &&
            binLe (decodeTok (encPack x) (2 + idx.1)) (binOfUnary s) then
          combineCellBits (wbOf x) x.1 (decodeTok (encPack x) (2 + x.1 + idx.1))
            ((List.range x.1).map fun j ↦ decide (j = idx.1))
            (readSlice (dpLayerBits isMin (encPack x) x.1 u hi m)
              ((s - binToUnaryBounded (decodeTok (encPack x) (2 + idx.1)) (u + 1)) * cellW) cellW)
        else List.replicate cellW false) =
        encDPCell (wbOf x) x.1 (if x.2.1 idx ≤ s then
          match (dpLayer isMin x.2.1 x.2.2.1 (itemAtRank x.2.1) hi m).getD
            (s - x.2.1 idx) none with
          | none => none | some (val, S) => some (val + x.2.2.1 idx, insert idx S)
        else none) := by
      rw [(decodeTok_encPack x).2.2.1 idx, (decodeTok_encPack x).2.2.2 idx, binLe_eq_decide,
        binVal_encodeBinaryNat, binVal_binOfUnary]
      by_cases hws : x.2.1 idx ≤ s
      · rw [ite_eq_left hws, show (decide (s ≤ hi) && decide (x.2.1 idx ≤ s)) = true by
          simp [hs, hws]]
        simp only [↓reduceIte]
        rw [binToUnaryBounded_eq _ _ (by rw [binVal_encodeBinaryNat]; omega),
          binVal_encodeBinaryNat, ih (by omega) (s - x.2.1 idx) (by omega)]
        generalize hc :
          (dpLayer isMin x.2.1 x.2.2.1 (itemAtRank x.2.1) hi m).getD (s - x.2.1 idx) none = c
          at hval_ins_lt ⊢
        cases c with
        | none =>
          rw [combineCellBits_encDPCell _ _ (x.2.2.1 idx) {idx} none
            (binVal_encodeBinaryNat _)
            (fun j ↦ by simp [List.getD_eq_getElem?_getD, Fin.ext_iff])
            (fun _ _ h ↦ by cases h)]
        | some p =>
          rcases p with ⟨val, S⟩
          rw [combineCellBits_encDPCell _ _ (x.2.2.1 idx) {idx} (some (val, S))
            (binVal_encodeBinaryNat _)
            (fun j ↦ by simp [List.getD_eq_getElem?_getD, Fin.ext_iff]) hval_ins_lt]
          simp [add_comm, Finset.singleton_union]
      · rw [ite_eq_right hws, show (decide (s ≤ hi) && decide (x.2.1 idx ≤ s)) = false by
          simp [hws]]
        simp [encDPCell_def, cellW]
    have hb_lt : ∀ p, (if x.2.1 idx ≤ s then
          match (dpLayer isMin x.2.1 x.2.2.1 (itemAtRank x.2.1) hi m).getD
            (s - x.2.1 idx) none with
          | none => none | some (val, S) => some (val + x.2.2.1 idx, insert idx S)
        else none) = some p → p.1 < 2 ^ wbOf x := fun p hp ↦ by
      split_ifs at hp with hws
      cases hcell :
        (dpLayer isMin x.2.1 x.2.2.1 (itemAtRank x.2.1) hi m).getD (s - x.2.1 idx) none
        <;> rw [hcell] at hp <;> cases hp
      have := (hval_ins_lt _ _ hcell).2; omega
    rw [hdp_eq, ← betterCellBits_encDPCell isMin (wbOf x) x.1 _ _ ha_lt hb_lt, ← htake_eq,
      ← ih (by omega) s hs]
    have hblen : (betterCellBits isMin (wbOf x)
        (readSlice (dpLayerBits isMin (encPack x) x.1 u hi m) (s * cellW) cellW)
        (if decide (s ≤ hi) && binLe (decodeTok (encPack x) (2 + idx.1)) (binOfUnary s) then
          combineCellBits (wbOf x) x.1 (decodeTok (encPack x) (2 + x.1 + idx.1))
            ((List.range x.1).map fun j ↦ decide (j = idx.1))
            (readSlice (dpLayerBits isMin (encPack x) x.1 u hi m)
              ((s - binToUnaryBounded (decodeTok (encPack x) (2 + idx.1)) (u + 1)) * cellW) cellW)
        else List.replicate cellW false)).length = cellW := by
      rw [htake_eq, ih (by omega) s hs,
        betterCellBits_encDPCell isMin (wbOf x) x.1 _ _ ha_lt hb_lt, encDPCell_length]
    refine List.ext_getElem (by rw [length_readSlice, hblen]) fun off hoff₁ hoff₂ ↦ ?_
    have hoff : off < cellW := by simpa using hoff₁
    have hpos_lt : s * cellW + off < (u + 1) * cellW := by
      have h1 : (s + 1) * cellW ≤ (u + 1) * cellW := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at h1; omega
    conv_lhs => simp only [readSlice_def, List.getElem_map, List.getElem_range]
    rw [dpLayerBits_def, iterTableDP_def, iterUnary_succ]; dsimp only
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact hpos_lt),
      List.getElem_map, List.getElem_range, Option.getD_some, Nat.add_comm (s * cellW) off,
      Nat.add_mul_div_right _ _ (by omega : 0 < cellW), Nat.div_eq_of_lt hoff, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff]
    have hprev_eq : iterUnary (fun p ↦
        let m' := p.1.2; let prev := p.2
        let k := uniqueWitnessUnary x.1
          fun i ↦ decide (rankBits (encPack x) x.1 2 i = x.1 - 1 - m')
        let wIdx := decodeTok (encPack x) (2 + k)
        let vIdx := decodeTok (encPack x) (2 + x.1 + k)
        let wVal := binToUnaryBounded wIdx (u + 1)
        let kMask := (List.range x.1).map fun j ↦ decide (j = k)
        (List.range ((u + 1) * (1 + ((encPack x).length + x.1 + 2) + x.1))).map fun pos ↦
          let s' := pos / (1 + ((encPack x).length + x.1 + 2) + x.1)
          let off' := pos % (1 + ((encPack x).length + x.1 + 2) + x.1)
          let skip := readSlice prev (s' * (1 + ((encPack x).length + x.1 + 2) + x.1))
            (1 + ((encPack x).length + x.1 + 2) + x.1)
          let take := if s' ≤ hi && binLe wIdx (binOfUnary s') then
            combineCellBits ((encPack x).length + x.1 + 2) x.1 vIdx kMask
              (readSlice prev ((s' - wVal) * (1 + ((encPack x).length + x.1 + 2) + x.1))
                (1 + ((encPack x).length + x.1 + 2) + x.1))
          else List.replicate (1 + ((encPack x).length + x.1 + 2) + x.1) false
          (betterCellBits isMin ((encPack x).length + x.1 + 2) skip take).getD off' false)
        (fun _ ↦ (List.range ((u + 1) * (1 + ((encPack x).length + x.1 + 2) + x.1))).map
          fun pos ↦ decide (pos / (1 + ((encPack x).length + x.1 + 2) + x.1) = 0 &&
            pos % (1 + ((encPack x).length + x.1 + 2) + x.1) = 0)) () m =
        dpLayerBits isMin (encPack x) x.1 u hi m := by
      rw [dpLayerBits_def, iterTableDP_def]
    rw [hprev_eq, huw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoff₂,
      Option.getD_some]

/-- Associativity of `Optimization.betterOpt`. -/
lemma betterOpt_assoc {n : ℕ} (isMin : Bool) (a b c : Option (ℕ × Finset (Fin n))) :
    betterOpt isMin (betterOpt isMin a b) c = betterOpt isMin a (betterOpt isMin b c) := by
  rcases a with _ | ⟨va, Sa⟩ <;> rcases b with _ | ⟨vb, Sb⟩ <;> rcases c with _ | ⟨vc, Sc⟩
  · simp [betterOpt_def]
  · simp [betterOpt_def]
  · simp [betterOpt_def]
  · simp [betterOpt_def]
  · simp [betterOpt_def]
  · simp [betterOpt_def]
  · cases isMin <;> simp only [betterOpt_def, Bool.false_eq_true, ↓reduceIte] <;>
      split_ifs <;> rfl
  · cases isMin <;> simp only [betterOpt_def, Bool.false_eq_true, ↓reduceIte]
    · by_cases h1 : vb ≤ va <;> by_cases h2 : vc ≤ vb <;>
        by_cases h3 : vc ≤ va <;> simp [h1, h2, h3] <;> omega
    · by_cases h1 : va ≤ vb <;> by_cases h2 : vb ≤ vc <;>
        by_cases h3 : va ≤ vc <;> simp [h1, h2, h3] <;> omega

/-- Folding `betterCellBits` over `m` encoded cells matches `encDPCell` of `pickBestOpt`. -/
theorem iterUnary_betterCellBits_eq {n : ℕ} (isMin : Bool) (W_b m : ℕ)
    (f : ℕ → Option (ℕ × Finset (Fin n))) (cand : ℕ → List Bool)
    (hf_lt : ∀ k < m, ∀ p, f k = some p → p.1 < 2 ^ W_b)
    (hcand : ∀ k < m, cand k = encDPCell W_b n (f k)) :
    iterUnary (fun p ↦ betterCellBits isMin W_b p.2 (cand p.1.2))
      (fun _ ↦ List.replicate (1 + W_b + n) false) () m =
      encDPCell W_b n (pickBestOpt isMin ((List.range m).map f)) := by
  have hfold : ∀ (xs : List (Option (ℕ × Finset (Fin n)))) (y : Option (ℕ × Finset (Fin n))),
      betterOpt isMin (pickBestOpt isMin xs) y = pickBestOpt isMin (xs ++ [y]) := fun xs y ↦ by
    induction xs with
    | nil => cases y <;> simp [pickBestOpt_nil, pickBestOpt_cons, betterOpt_def]
    | cons x xs ihx =>
      rw [List.cons_append]; simp only [pickBestOpt_cons]; rw [← ihx, betterOpt_assoc]
  have hinv : ∀ r ≤ m,
      iterUnary (fun p ↦ betterCellBits isMin W_b p.2 (cand p.1.2))
        (fun _ ↦ List.replicate (1 + W_b + n) false) () r =
      encDPCell W_b n (pickBestOpt isMin ((List.range r).map f)) := by
    intro r; induction r with
    | zero => intro _; rw [iterUnary_zero]; simp [pickBestOpt_nil, encDPCell_def]
    | succ r ih =>
      intro hr
      rw [iterUnary_succ]; dsimp only
      rw [ih (by omega), hcand r (by omega), List.range_succ, List.map_append,
        List.map_singleton, ← hfold]
      refine betterCellBits_encDPCell isMin W_b n _ _ (fun p hp ↦ ?_) (hf_lt r (by omega))
      obtain ⟨k, hk, hfk⟩ := List.mem_map.mp (pickBestOpt_some_mem isMin _ hp)
      exact hf_lt k (by have := List.mem_range.mp hk; omega) p hfk
  exact hinv m le_rfl

private lemma binToUnaryBounded_eq_min (bs : List Bool) (B : ℕ) :
    binToUnaryBounded bs B = min (binVal bs) B := by
  by_cases h : binVal bs ≤ B
  · rw [binToUnaryBounded_eq bs B h, min_eq_left h]
  · rw [binToUnaryBounded_def, List.filter_eq_self.mpr fun j hj ↦ by
      rw [binLe_eq_decide, binVal_binOfUnary]; simp only [decide_eq_true_eq]
      have := List.mem_range.mp hj; omega]
    simp [Nat.min_eq_right (le_of_not_ge h)]

/-- `exactCellBits` agrees with `encDPCell` of `exactPackCell` and `exactCoverCell`. -/
theorem exactCellBits_eq (x : ExtremalKnapsackInstance) (u : ℕ) :
    exactCellBits true (encodeExtremalKnapsackTuple x) x.1 u =
      encDPCell ((encodeExtremalKnapsackTuple x).length + x.1 + 2) x.1
        (exactPackCell x.1 x.2.1 x.2.2.1 u) ∧
    exactCellBits false (encodeExtremalKnapsackTuple x) x.1 u =
      encDPCell ((encodeExtremalKnapsackTuple x).length + x.1 + 2) x.1
        (exactCoverCell x.1 x.2.1 x.2.2.1 u) := by
  let W_b := wbOf x; let cellW := 1 + W_b + x.1
  have hord_inj : Function.Injective (itemAtRank x.2.1) := by
    rw [itemAtRank_eq_sort]; exact (Tuple.sort x.2.1).injective
  have hallW : binVal (candSumBits (encPack x) x.1 2 W_b (List.replicate x.1 true)) =
      totalWeight x.2.1 Finset.univ := by
    rw [(binVal_candSumBits x _).1, totalWeight_def]; congr 1; ext j; simp
  have hallV : binVal (candSumBits (encPack x) x.1 (2 + x.1) W_b (List.replicate x.1 true)) =
      totalValue x.2.2.1 Finset.univ := by
    rw [(binVal_candSumBits x _).2, totalValue_def]; congr 1; ext j; simp
  have hpre_get : ∀ (k : ℕ) (hk : k < x.1) (j : Fin x.1),
      ((List.range x.1).map fun m ↦ decide (rankBits (encPack x) x.1 2 m < k)).getD j.1 false =
        decide (j ∈ (prefixFin ⟨k, hk⟩).image (itemAtRank x.2.1)) := fun k hk j ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
      List.getElem_map, List.getElem_range, Option.getD_some, (rankBits_eq_stableRank x j).1,
      stableRank_eq_sort_symm, itemAtRank_eq_sort]
    simp only [Finset.mem_image, mem_prefixFin, Fin.lt_def, decide_eq_decide]
    exact ⟨fun h ↦ ⟨(Tuple.sort x.2.1).symm j, h, (Tuple.sort x.2.1).apply_symm_apply j⟩,
      fun ⟨r, hr, hrj⟩ ↦ by subst hrj; simpa using hr⟩
  have hpre_set : ∀ (k : ℕ) (hk : k < x.1),
      (Finset.univ.filter fun j : Fin x.1 ↦
        ((List.range x.1).map fun m ↦ decide (rankBits (encPack x) x.1 2 m < k)).getD j.1 false =
          true) = (prefixFin ⟨k, hk⟩).image (itemAtRank x.2.1) := fun k hk ↦ by
    ext j; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and, hpre_get k hk j,
      decide_eq_true_eq]
  have hinner_eq : ∀ (isMin : Bool) (k lo hi : ℕ), k < x.1 → hi ≤ u →
      iterUnary (fun p ↦
        betterCellBits isMin W_b p.2 (readSlice (dpLayerBits isMin (encPack x) x.1 u hi
          (x.1 - 1 - k)) ((lo + p.1.2) * cellW) cellW))
        (fun _ ↦ List.replicate cellW false) () (hi + 1 - lo) =
      encDPCell W_b x.1 (pickBestOpt isMin ((List.range (hi + 1 - lo)).map fun t ↦
        (dpLayer isMin x.2.1 x.2.2.1 (itemAtRank x.2.1) hi
          (x.1 - 1 - k)).getD (lo + t) none)) := by
    intro isMin k lo hi hk hhi
    exact iterUnary_betterCellBits_eq isMin W_b (hi + 1 - lo) _ _
      (fun t ht p hp ↦ by
        have hsp := dpLayer_spec isMin x.2.1 x.2.2.1 (itemAtRank x.2.1) hord_inj hi (x.1 - 1 - k)
          (by omega) (lo + t) (by omega)
        rw [hp] at hsp; rw [← hsp.2.2.1]; exact (subset_sum_lt_pow_Wb x p.2).2)
      (fun t ht ↦ dpLayerBits_spec isMin x u hi hhi (x.1 - 1 - k) (by omega) (lo + t) (by omega))
  have hfinMap : ∀ (f : Fin x.1 → Option (ℕ × Finset (Fin x.1))),
      (List.finRange x.1).map f =
        (List.range x.1).map fun k ↦ if hk : k < x.1 then f ⟨k, hk⟩ else none := fun f ↦
    List.ext_getElem (by simp) fun k hk _ ↦ by
      simp only [List.length_map, List.length_finRange] at hk
      simp [hk, List.getElem_finRange]
  constructor
  · dsimp only [exactCellBits]; rw [exactPackCell_def]
    rw [binLe_eq_decide, show ((encPack x).length + x.1 + 2) = W_b from rfl, hallW,
      binVal_binOfUnary]
    by_cases huniv : totalWeight x.2.1 Finset.univ ≤ u
    · rw [ite_eq_left huniv,
        ite_eq_left
          (by simp [huniv] : (true && decide (totalWeight x.2.1 Finset.univ ≤ u)) = true)]
      rw [encDPCell_def]
      have hlt_u := (subset_sum_lt_pow_Wb x Finset.univ).2
      rw [padBitsRight_eq_of_binVal_eq (by rw [hallV]; exact hlt_u)
        (by rw [binVal_encodeBinaryNat]; exact hlt_u) (by rw [hallV, binVal_encodeBinaryNat])]
      congr 1
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      simp only [List.length_replicate] at hj; simp [hj]
    · rw [ite_eq_right huniv,
        ite_eq_right
          (by simp [huniv] : (true && decide (totalWeight x.2.1 Finset.univ ≤ u)) ≠ true),
        ite_eq_right (by simp : (!true && decide (u = 0)) ≠ true),
        iterTableDP_def]
      simp only [↓reduceIte]
      rw [hfinMap]
      let fBitsT : ℕ → List Bool := fun k ↦
        let preM := (List.range x.1).map fun j ↦ decide (rankBits (encPack x) x.1 2 j < k)
        let pW := candSumBits (encPack x) x.1 2 W_b preM
        let pV := candSumBits (encPack x) x.1 (2 + x.1) W_b preM
        if binLe pW (binOfUnary u) then
          let idx := uniqueWitnessUnary x.1 fun i ↦ decide (rankBits (encPack x) x.1 2 i = k)
          let wi := decodeTok (encPack x) (2 + idx)
          let pW_u := binToUnaryBounded pW (u + 1); let w_u := binToUnaryBounded wi (u + 1)
          let lo := if u + 1 ≤ pW_u + w_u then 0 else u + 1 - pW_u - w_u
          let hi := u - pW_u
          let tbl := dpLayerBits true (encPack x) x.1 u hi (x.1 - 1 - k)
          let bestS := iterUnary (fun q ↦
            betterCellBits true W_b q.2 (readSlice tbl ((lo + q.1.2) * cellW) cellW))
            (fun _ ↦ List.replicate cellW false) () (hi + 1 - lo)
          combineCellBits W_b x.1 pV preM bestS
        else List.replicate cellW false
      refine iterUnary_betterCellBits_eq (n := x.1) true W_b x.1 _ fBitsT
        (fun k hk p hp ↦ ?_) (fun k hk ↦ ?_)
      · dsimp only at hp; rw [dite_eq_left hk] at hp
        by_cases hpW : ∑ r ∈ prefixFin ⟨k, hk⟩, x.2.1 (itemAtRank x.2.1 r) ≤ u
        · rw [ite_eq_left hpW] at hp
          cases hpk : pickBestOpt true _ with
          | none => rw [hpk] at hp; cases hp
          | some q =>
            rcases q with ⟨sV, S⟩; rw [hpk] at hp; cases hp
            obtain ⟨t, ht, htc⟩ := List.mem_map.mp (pickBestOpt_some_mem true _ hpk)
            rw [List.mem_range] at ht
            have hlt_hi : (if u + 1 ≤ ∑ r ∈ prefixFin ⟨k, hk⟩, x.2.1 (itemAtRank x.2.1 r) +
                x.2.1 (itemAtRank x.2.1 ⟨k, hk⟩) then 0 else u + 1 - ∑ r ∈ prefixFin ⟨k, hk⟩,
                x.2.1 (itemAtRank x.2.1 r) - x.2.1 (itemAtRank x.2.1 ⟨k, hk⟩)) + t ≤
                u - ∑ r ∈ prefixFin ⟨k, hk⟩, x.2.1 (itemAtRank x.2.1 r) := by
              split_ifs at ht ⊢ <;> omega
            have hsp := dpLayer_spec true x.2.1 x.2.2.1 (itemAtRank x.2.1) hord_inj (u - _)
              (x.1 - 1 - k) (by omega) (_ + t) hlt_hi
            rw [show (dpLayer true x.2.1 x.2.2.1 (itemAtRank x.2.1) (u - _) (x.1 - 1 - k)).getD
              (_ + t) none = some (sV, S) from htc, itemAtRank_eq_sort,
              suff_sort_eq (Tuple.sort x.2.1) ⟨k, hk⟩] at hsp
            have hdisj := disj_pref_of_sub_suff (Tuple.sort x.2.1) ⟨k, hk⟩ hsp.1
            dsimp only
            rw [← hsp.2.2.1, ← Finset.sum_image fun _ _ _ _ h ↦ hord_inj h, ← totalValue_def,
              itemAtRank_eq_sort, ← totalValue_union_disjoint x.2.2.1 hdisj]
            exact (subset_sum_lt_pow_Wb x _).2
        · rw [ite_eq_right hpW] at hp; cases hp
      · dsimp only [fBitsT]; rw [dite_eq_left hk]
        let idx := itemAtRank x.2.1 ⟨k, hk⟩
        have huw := uniqueWitness_rankBits x ⟨k, hk⟩
        have hpW_eq : binVal (candSumBits (encPack x) x.1 2 W_b
            ((List.range x.1).map fun j ↦ decide (rankBits (encPack x) x.1 2 j < k))) =
            ∑ r ∈ prefixFin ⟨k, hk⟩, x.2.1 (itemAtRank x.2.1 r) := by
          rw [(binVal_candSumBits x _).1, hpre_set k hk,
            Finset.sum_image fun _ _ _ _ h ↦ hord_inj h]
        have hpV_eq : binVal (candSumBits (encPack x) x.1 (2 + x.1) W_b
            ((List.range x.1).map fun j ↦ decide (rankBits (encPack x) x.1 2 j < k))) =
            ∑ r ∈ prefixFin ⟨k, hk⟩, x.2.2.1 (itemAtRank x.2.1 r) := by
          rw [(binVal_candSumBits x _).2, hpre_set k hk,
            Finset.sum_image fun _ _ _ _ h ↦ hord_inj h]
        simp only [huw, binLe_eq_decide, hpW_eq, binVal_binOfUnary]
        by_cases hpW : ∑ r ∈ prefixFin ⟨k, hk⟩, x.2.1 (itemAtRank x.2.1 r) ≤ u
        · rw [decide_eq_true hpW, ite_eq_left rfl, ite_eq_left hpW,
            binToUnaryBounded_eq _ _ (by rw [hpW_eq]; omega), hpW_eq,
            (decodeTok_encPack x).2.2.1 idx, binToUnaryBounded_eq_min, binVal_encodeBinaryNat]
          have hlo_eq : (if u + 1 ≤ ∑ r ∈ prefixFin ⟨k, hk⟩, x.2.1 (itemAtRank x.2.1 r) +
              min (x.2.1 idx) (u + 1) then 0 else u + 1 -
                ∑ r ∈ prefixFin ⟨k, hk⟩, x.2.1 (itemAtRank x.2.1 r) -
                min (x.2.1 idx) (u + 1)) =
              (if u + 1 ≤ ∑ r ∈ prefixFin ⟨k, hk⟩, x.2.1 (itemAtRank x.2.1 r) + x.2.1 idx
              then 0 else u + 1 - ∑ r ∈ prefixFin ⟨k, hk⟩, x.2.1 (itemAtRank x.2.1 r) -
                x.2.1 idx) := by
            by_cases hwi : x.2.1 idx ≤ u + 1
            · rw [min_eq_left hwi]
            · rw [min_eq_right (by omega)]; split_ifs <;> omega
          rw [hlo_eq]
          set lo := if u + 1 ≤ ∑ r ∈ prefixFin ⟨k, hk⟩, x.2.1 (itemAtRank x.2.1 r) + x.2.1 idx
            then 0 else u + 1 - ∑ r ∈ prefixFin ⟨k, hk⟩, x.2.1 (itemAtRank x.2.1 r) - x.2.1 idx
          set hi := u - ∑ r ∈ prefixFin ⟨k, hk⟩, x.2.1 (itemAtRank x.2.1 r)
          rw [hinner_eq true k lo hi hk (by omega)]
          cases hpk : pickBestOpt true ((List.range (hi + 1 - lo)).map fun t ↦
            (dpLayer true x.2.1 x.2.2.1 (itemAtRank x.2.1) hi (x.1 - 1 - k)).getD
              (lo + t) none) with
          | none =>
            rw [combineCellBits_encDPCell _ _ _ ((prefixFin ⟨k, hk⟩).image (itemAtRank x.2.1))
              none hpV_eq (hpre_get k hk) (fun _ _ h ↦ by cases h)]
          | some q =>
            rcases q with ⟨sV, S⟩
            have hsV : sV < 2 ^ W_b ∧
                ∑ r ∈ prefixFin ⟨k, hk⟩, x.2.2.1 (itemAtRank x.2.1 r) + sV < 2 ^ W_b := by
              obtain ⟨t, ht, htc⟩ := List.mem_map.mp (pickBestOpt_some_mem true _ hpk)
              rw [List.mem_range] at ht
              have hlt_hi : lo + t ≤ hi := by
                dsimp only [lo, hi] at ht ⊢; split_ifs at ht ⊢ <;> omega
              have hsp := dpLayer_spec true x.2.1 x.2.2.1 (itemAtRank x.2.1) hord_inj hi
                (x.1 - 1 - k) (by omega) (lo + t) hlt_hi
              rw [show (dpLayer true x.2.1 x.2.2.1 (itemAtRank x.2.1) hi (x.1 - 1 - k)).getD
                (lo + t) none = some (sV, S) from htc, itemAtRank_eq_sort,
                suff_sort_eq (Tuple.sort x.2.1) ⟨k, hk⟩] at hsp
              have hdisj := disj_pref_of_sub_suff (Tuple.sort x.2.1) ⟨k, hk⟩ hsp.1
              refine ⟨by rw [← hsp.2.2.1]; exact (subset_sum_lt_pow_Wb x S).2, ?_⟩
              rw [← hsp.2.2.1, ← Finset.sum_image fun _ _ _ _ h ↦ hord_inj h, ← totalValue_def,
                itemAtRank_eq_sort, ← totalValue_union_disjoint x.2.2.1 hdisj]
              exact (subset_sum_lt_pow_Wb x _).2
            have hlt : ∀ val T, some (sV, S) = some (val, T) →
                val < 2 ^ W_b ∧
                  ∑ r ∈ prefixFin ⟨k, hk⟩, x.2.2.1 (itemAtRank x.2.1 r) + val < 2 ^ W_b :=
              fun val T h ↦ by cases h; exact hsV
            rw [combineCellBits_encDPCell _ _ _ ((prefixFin ⟨k, hk⟩).image (itemAtRank x.2.1))
              (some (sV, S)) hpV_eq (hpre_get k hk) hlt]
        · rw [decide_eq_false hpW, ite_eq_right Bool.false_ne_true, ite_eq_right hpW]
          simp [encDPCell_def, cellW]
  · dsimp only [exactCellBits]; rw [exactCoverCell_def]
    rw [show ((encPack x).length + x.1 + 2) = W_b from rfl]
    by_cases hu0 : u = 0
    · subst hu0; simp only [Bool.false_and, Bool.false_eq_true, Bool.not_false, decide_true,
        Bool.true_and, ↓reduceIte, encDPCell_def, encodeBinaryNat_zero]
      congr 1
      have hpad0 : padBitsRight W_b [] = List.replicate W_b false := by simp [padBitsRight_def]
      have hempM : (List.range x.1).map
          (fun j ↦ if h : j < x.1 then decide (⟨j, h⟩ ∈ (∅ : Finset (Fin x.1))) else false) =
          List.replicate x.1 false := by
        refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
        simp only [List.length_map, List.length_range] at hj; simp
      rw [hpad0, hempM]; exact List.replicate_add W_b x.1 false
    · simp only [Bool.false_and, Bool.false_eq_true, Bool.not_false, decide_eq_false hu0,
        Bool.true_and, ↓reduceIte, ite_eq_right hu0, iterTableDP_def]
      rw [hfinMap]
      let fBitsF : ℕ → List Bool := fun k ↦
        let idx := uniqueWitnessUnary x.1 fun i ↦ decide (rankBits (encPack x) x.1 2 i = k)
        let wi := decodeTok (encPack x) (2 + idx)
        let vi := decodeTok (encPack x) (2 + x.1 + idx)
        let idxMask := (List.range x.1).map fun j ↦ decide (j = idx)
        if binLe (binOfUnary u) wi then true :: padBitsRight W_b vi ++ idxMask
        else
          let w_u := binToUnaryBounded wi (u + 1); let lo := u - w_u; let hi := u - 1
          let tbl := dpLayerBits false (encPack x) x.1 u hi (x.1 - 1 - k)
          let bestS := iterUnary (fun q ↦
            betterCellBits false W_b q.2 (readSlice tbl ((lo + q.1.2) * cellW) cellW))
            (fun _ ↦ List.replicate cellW false) () (hi + 1 - lo)
          combineCellBits W_b x.1 vi idxMask bestS
      refine iterUnary_betterCellBits_eq (n := x.1) false W_b x.1 _ fBitsF
        (fun k hk p hp ↦ ?_) (fun k hk ↦ ?_)
      · dsimp only at hp; rw [dite_eq_left hk] at hp
        by_cases huw : u ≤ x.2.1 (itemAtRank x.2.1 ⟨k, hk⟩)
        · rw [ite_eq_left huw] at hp; cases hp
          simpa using (subset_sum_lt_pow_Wb x {itemAtRank x.2.1 ⟨k, hk⟩}).2
        · rw [ite_eq_right huw] at hp
          cases hpk : pickBestOpt false _ with
          | none => rw [hpk] at hp; cases hp
          | some q =>
            rcases q with ⟨sV, S⟩; rw [hpk] at hp; cases hp
            obtain ⟨t, ht, htc⟩ := List.mem_map.mp (pickBestOpt_some_mem false _ hpk)
            rw [List.mem_range] at ht
            have hsp := dpLayer_spec false x.2.1 x.2.2.1 (itemAtRank x.2.1) hord_inj (u - 1)
              (x.1 - 1 - k) (by omega) (u - x.2.1 (itemAtRank x.2.1 ⟨k, hk⟩) + t) (by omega)
            rw [show (dpLayer false x.2.1 x.2.2.1 (itemAtRank x.2.1) (u - 1) (x.1 - 1 - k)).getD
              (u - x.2.1 (itemAtRank x.2.1 ⟨k, hk⟩) + t) none = some (sV, S) from htc,
              itemAtRank_eq_sort, suff_sort_eq (Tuple.sort x.2.1) ⟨k, hk⟩] at hsp
            have hnot := notMem_of_sub_suff (Tuple.sort x.2.1) ⟨k, hk⟩ hsp.1
            rw [← hsp.2.2.1, itemAtRank_eq_sort, ← totalValue_insert x.2.2.1 hnot]
            exact (subset_sum_lt_pow_Wb x _).2
      · dsimp only [fBitsF]; rw [dite_eq_left hk]; let idx := itemAtRank x.2.1 ⟨k, hk⟩
        have huw := uniqueWitness_rankBits x ⟨k, hk⟩
        rw [huw, (decodeTok_encPack x).2.2.1 idx, (decodeTok_encPack x).2.2.2 idx,
          binLe_eq_decide, binVal_binOfUnary, binVal_encodeBinaryNat]
        by_cases hle : u ≤ x.2.1 idx
        · rw [decide_eq_true hle, ite_eq_left rfl, ite_eq_left hle]
          simp only [encDPCell_def]; congr 1
          refine List.ext_getElem ?_ fun j hj _ ↦ ?_
          · simp
          · simp only [List.length_map, List.length_range] at hj; simp [hj, Fin.ext_iff]
        · rw [decide_eq_false hle, ite_eq_right Bool.false_ne_true, ite_eq_right hle,
            binToUnaryBounded_eq _ _ (by rw [binVal_encodeBinaryNat]; omega),
            binVal_encodeBinaryNat]
          set lo := u - x.2.1 idx; set hi := u - 1
          rw [hinner_eq false k lo hi hk (by omega)]
          cases hpk : pickBestOpt false ((List.range (hi + 1 - lo)).map fun t ↦
            (dpLayer false x.2.1 x.2.2.1 (itemAtRank x.2.1) hi (x.1 - 1 - k)).getD
              (lo + t) none) with
          | none =>
            rw [combineCellBits_encDPCell _ _ (x.2.2.1 idx) {idx} none
              (binVal_encodeBinaryNat _)
              (fun j ↦ by dsimp only [idx]; simp [List.getD_eq_getElem?_getD, Fin.ext_iff])
              (fun _ _ h ↦ by cases h)]
          | some q =>
            rcases q with ⟨sV, S⟩
            have hsV : sV < 2 ^ W_b ∧ x.2.2.1 idx + sV < 2 ^ W_b := by
              obtain ⟨t, ht, htc⟩ := List.mem_map.mp (pickBestOpt_some_mem false _ hpk)
              rw [List.mem_range] at ht
              have hsp := dpLayer_spec false x.2.1 x.2.2.1 (itemAtRank x.2.1) hord_inj hi
                (x.1 - 1 - k) (by omega) (lo + t) (by omega)
              rw [show (dpLayer false x.2.1 x.2.2.1 (itemAtRank x.2.1) hi (x.1 - 1 - k)).getD
                (lo + t) none = some (sV, S) from htc, itemAtRank_eq_sort,
                suff_sort_eq (Tuple.sort x.2.1) ⟨k, hk⟩] at hsp
              have hnot := notMem_of_sub_suff (Tuple.sort x.2.1) ⟨k, hk⟩ hsp.1
              refine ⟨by rw [← hsp.2.2.1]; exact (subset_sum_lt_pow_Wb x S).2, ?_⟩
              dsimp only [idx]
              rw [← hsp.2.2.1, itemAtRank_eq_sort, ← totalValue_insert x.2.2.1 hnot]
              exact (subset_sum_lt_pow_Wb x _).2
            have hlt : ∀ val T, some (sV, S) = some (val, T) →
                val < 2 ^ W_b ∧ x.2.2.1 idx + val < 2 ^ W_b := fun val T h ↦ by
              cases h; exact hsV
            rw [combineCellBits_encDPCell _ _ (x.2.2.1 idx) {idx} (some (sV, S))
              (binVal_encodeBinaryNat _)
              (fun j ↦ by dsimp only [idx]; simp [List.getD_eq_getElem?_getD, Fin.ext_iff]) hlt]
            dsimp only [idx]; simp [Finset.singleton_union]

/-- Extracts encoded DP objective and witness subset directly from `exactCellBits`. -/
theorem exactDP_of_cellBits (isMin : Bool) (x : ExtremalKnapsackInstance) (u : ℕ) :
    let W_b := (encodeExtremalKnapsackTuple x).length + x.1 + 2
    encodeBinaryNat (if isMin then exactPackDP x.1 x.2.1 x.2.2.1 u
      else exactCoverDP x.1 x.2.1 x.2.2.1 u) =
      trimFalseBits (readSlice (exactCellBits isMin (encodeExtremalKnapsackTuple x) x.1 u)
        1 W_b) ∧
    finsetToNat (if isMin then exactPackDPSol x.1 x.2.1 x.2.2.1 u
      else exactCoverDPSol x.1 x.2.1 x.2.2.1 u) =
      decodeBoolListToFinsetNat
        (readSlice (exactCellBits isMin (encodeExtremalKnapsackTuple x) x.1 u)
          (1 + W_b) x.1) := by
  intro W_b
  have hcell : exactCellBits isMin (encPack x) x.1 u = encDPCell W_b x.1
      (if isMin then exactPackCell x.1 x.2.1 x.2.2.1 u
       else exactCoverCell x.1 x.2.1 x.2.2.1 u) := by
    cases isMin
    · exact (exactCellBits_eq x u).2
    · exact (exactCellBits_eq x u).1
  have hval_lt : ∀ p, (if isMin then exactPackCell x.1 x.2.1 x.2.2.1 u
        else exactCoverCell x.1 x.2.1 x.2.2.1 u) = some p → p.1 < 2 ^ W_b := fun p hp ↦ by
    cases isMin <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp
    · rw [← (cover_cell_sound x.2.1 x.2.2.1 u hp).2]; exact (subset_sum_lt_pow_Wb x p.2).2
    · rw [← (pack_cell_sound x.2.1 x.2.2.1 u hp).2]; exact (subset_sum_lt_pow_Wb x p.2).2
  rw [hcell]
  cases hc : (if isMin then exactPackCell x.1 x.2.1 x.2.2.1 u
      else exactCoverCell x.1 x.2.1 x.2.2.1 u) with
  | none =>
    have hdp0 : (if isMin then exactPackDP x.1 x.2.1 x.2.2.1 u
        else exactCoverDP x.1 x.2.1 x.2.2.1 u) = 0 := by
      cases isMin <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc <;>
        simp [exactPackDP_def, exactCoverDP_def, hc]
    have hsol0 : (if isMin then exactPackDPSol x.1 x.2.1 x.2.2.1 u
        else exactCoverDPSol x.1 x.2.1 x.2.2.1 u) = ∅ := by
      cases isMin <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc <;>
        simp [exactPackDPSol_def, exactCoverDPSol_def, hc]
    rw [hdp0, hsol0, encodeBinaryNat_zero]
    have hf : ∀ s len i, (readSlice (encDPCell W_b x.1 none) s len).getD i false = false := by
      intro s len i; rw [readSlice_def, encDPCell_def]
      by_cases hi : i < len
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), List.getElem_map,
          List.getElem_range, Option.getD_some, List.getD_eq_getElem?_getD,
          List.getElem?_replicate]
        split_ifs <;> rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    refine ⟨?_, ?_⟩
    · have hemp : decodeBoolListToFinsetNat (readSlice (encDPCell W_b x.1 none) 1 W_b) = ∅ := by
        ext i; rw [mem_decodeBoolListToFinsetNat_iff, hf]; simp
      rw [trimFalseBits_def, hemp, encodeFinsetNat_empty]
    · ext i; rw [mem_decodeBoolListToFinsetNat_iff, hf]; simp [finsetToNat_def]
  | some p =>
    rcases p with ⟨val, S⟩
    have hdpv : (if isMin then exactPackDP x.1 x.2.1 x.2.2.1 u
        else exactCoverDP x.1 x.2.1 x.2.2.1 u) = val := by
      cases isMin <;> simp at hc <;> simp [exactPackDP_def, exactCoverDP_def, hc]
    have hsolS : (if isMin then exactPackDPSol x.1 x.2.1 x.2.2.1 u
        else exactCoverDPSol x.1 x.2.1 x.2.2.1 u) = S := by
      cases isMin <;> simp at hc <;> simp [exactPackDPSol_def, exactCoverDPSol_def, hc]
    rw [hdpv, hsolS, readSlice_encDPCell_val, readSlice_encDPCell_sol]
    refine ⟨?_, finsetToNat_eq_decode_of_mask S _ fun j ↦ by by_cases hj : j < x.1 <;> simp [hj]⟩
    have hvalW := hval_lt (val, S) hc
    have htwo : ∀ bs i, bs.getD i false = true → 2 ^ i ≤ binVal bs := fun bs ↦ by
      induction bs with
      | nil => intro _ h; simp at h
      | cons b bs ih =>
        intro i h; cases i with
        | zero => simp only [List.getD_cons_zero] at h; rw [binVal_cons, h]; simp
        | succ i =>
          simp only [List.getD_cons_succ] at h; rw [binVal_cons, pow_succ]; have := ih i h; omega
    have hdec : decodeBoolListToFinsetNat (padBitsRight W_b (encodeBinaryNat val)) =
        decodeBoolListToFinsetNat (encodeBinaryNat val) := by
      ext i; rw [mem_decodeBoolListToFinsetNat_iff, mem_decodeBoolListToFinsetNat_iff,
        getD_padBitsRight]
      by_cases hi : i < W_b
      · simp [hi]
      · simp only [hi, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hget; have hp := htwo _ i hget; rw [binVal_encodeBinaryNat] at hp
        have : 2 ^ W_b ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega); omega
    have hbv : ∀ bs₁ bs₂ : List Bool, (∀ i, bs₁.getD i false = bs₂.getD i false) →
        binVal bs₁ = binVal bs₂ := fun bs₁ ↦ by
      induction bs₁ with
      | nil =>
        intro bs₂ h; induction bs₂ with
        | nil => rfl
        | cons b bs₂ ih₂ =>
          have hb : b = false := by simpa using (h 0).symm
          rw [binVal_cons, hb, ← ih₂ fun i ↦ by simpa using h (i + 1), binVal_nil]; simp
      | cons b bs₁ ih =>
        intro bs₂ h; cases bs₂ with
        | nil =>
          have hb : b = false := by simpa using h 0
          rw [binVal_cons, hb, ih [] fun i ↦ by simpa using h (i + 1), binVal_nil]; simp
        | cons b₂ bs₂ =>
          have hb : b = b₂ := by simpa using h 0
          rw [binVal_cons, binVal_cons, hb, ih bs₂ fun i ↦ by simpa using h (i + 1)]
    rw [trimFalseBits_def, hdec, encodeFinsetNat_eq_encodeBinaryNat_dyadicCode]
    congr 1; rw [← binVal_encodeBinaryNat val, ← binVal_encodeBinaryNat (dyadicCode _)]
    refine hbv _ _ fun i ↦ ?_
    rw [← encodeFinsetNat_eq_encodeBinaryNat_dyadicCode, getD_encodeFinsetNat,
      binVal_encodeBinaryNat]
    cases h : (encodeBinaryNat val).getD i false
    · simp only [mem_decodeBoolListToFinsetNat_iff, h, Bool.false_eq_true, decide_false]
    · simp only [mem_decodeBoolListToFinsetNat_iff, h, decide_true]

end DPTableSimulation

/-! ### Section 2: Pseudo-Polynomial and Bounded-Weight Polynomial Time -/

section ComplexityTheorems

open PaperLib.Computability PaperLib.Computability.PolyCombinators
open Turing.MultiTapeTM (encBits encBool encUnary encPair)

private abbrev idB : List Bool → List Bool := id

private lemma iterUnary_const {α : Type}
    {step1 : (α × ℕ) × List Bool → List Bool} {init1 : α → List Bool}
    {step2 : (Unit × ℕ) × List Bool → List Bool} {init2 : Unit → List Bool}
    {a : α} (hinit : init1 a = init2 ())
    (hstep : ∀ k acc, step1 ((a, k), acc) = step2 (((), k), acc)) :
    ∀ k, iterUnary step1 init1 a k = iterUnary step2 init2 () k
  | 0 => by rw [iterUnary_zero, iterUnary_zero, hinit]
  | k + 1 => by rw [iterUnary_succ, iterUnary_succ, iterUnary_const hinit hstep k, hstep]

private lemma pencPack : ComputableInPolyTime encPack idB (fun x ↦ encPack x) :=
  (computableInPolyTime_id idB).reencode fun _ ↦ rfl

private lemma pwbOf : ComputableInPolyTime encPack unaryUnit wbOf :=
  padd (padd (plen pencPack) computableInPolyTime_n) (pconst 2)

private lemma pcellW :
    ComputableInPolyTime encPack unaryUnit (fun x ↦ 1 + wbOf x + x.fst) :=
  padd (padd (pconst 1) pwbOf) computableInPolyTime_n

private lemma pinitDP :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) idB
      (fun p : ℕ × ℕ ↦ (List.range ((p.fst + 1) * p.snd)).map fun pos ↦
        decide (pos / p.snd = 0 && pos % p.snd = 0)) := by
  have h : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range ((p.fst + 1) * p.snd)).map fun pos ↦
        (decide (pos / p.snd = 0) && decide (pos % p.snd = 0)))
      (encPair encUnary encUnary) encBits := by
    polytime
  exact (computableInPolyTime_of_cslib (eb := id) h).of_eq fun p ↦ by simp

private lemma psingleMask :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) idB
      (fun p : ℕ × ℕ ↦ (List.range p.fst).map fun j ↦ decide (j = p.snd)) :=
  computableInPolyTime_of_cslib (eb := id) (by polytime)

private lemma ploPack :
    ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit) unaryUnit
      (fun p : (ℕ × ℕ) × ℕ ↦
        if p.fst.fst + 1 ≤ p.fst.snd + p.snd then 0 else p.fst.fst + 1 - p.fst.snd - p.snd) :=
  computableInPolyTime_of_cslib (by polytime)

private lemma prepF_base :
    ComputableInPolyTime unaryUnit idB (fun w : ℕ ↦ List.replicate w false) :=
  computableInPolyTime_of_cslib (eb := id) (by polytime)

private lemma pconsT_base :
    ComputableInPolyTime idB idB (fun bs : List Bool ↦ true :: bs) :=
  computableInPolyTime_of_cslib (ea := id) (eb := id) (by polytime)

private lemma puniqueRank {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fx : α → PackInst} {fk : α → ℕ}
    (hx : ComputableInPolyTime ea encPack fx) (hk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea unaryUnit
      (fun a ↦ uniqueWitnessUnary (fx a).fst
        fun i ↦ decide (rankBits (encPack (fx a)) (fx a).fst 2 i = fk a)) :=
  let hn := hx.comp computableInPolyTime_n
  (psub hn (hn.count_lt ((padd psnd (pconst 1)).exists_lt
    (peq (((((pfst.comp pfst).comp hx).prodMk (pconst 2)).prodMk psnd).comp
      computableInPolyTime_rankBits_gen) ((pfst.comp pfst).comp hk))))).of_eq
    fun _ ↦ by simp [uniqueWitnessUnary_def]

private lemma pread {α αΓ : Type} {ea : α → List αΓ}
    {f : α → List Bool} {s l : α → ℕ} (hf : ComputableInPolyTime ea idB f)
    (hs : ComputableInPolyTime ea unaryUnit s) (hl : ComputableInPolyTime ea unaryUnit l) :
    ComputableInPolyTime ea idB (fun x ↦ readSlice (f x) (s x) (l x)) :=
  ((hf.prodMk hs).prodMk hl).comp computableInPolyTime_readSlice

private lemma computableInPolyTime_dpLayerBits (isMin : Bool) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList encPack unaryUnit) unaryUnit) unaryUnit) idB
      (fun q : ((PackInst × ℕ) × ℕ) × ℕ ↦
        dpLayerBits isMin (encPack q.1.1.1) q.1.1.1.1 q.1.1.2 q.1.2 q.2) := by
  let e0 := encodeProdList (encodeProdList (encodeProdList encPack unaryUnit) unaryUnit) unaryUnit
  let e2 := encodeProdList (encodeProdList e0 unaryUnit) idB
  let e3 := encodeProdList e2 unaryUnit
  have hx0 : ComputableInPolyTime e0 encPack (fun q ↦ q.fst.fst.fst) := (pfst.comp pfst).comp pfst
  have hu0 : ComputableInPolyTime e0 unaryUnit (fun q ↦ q.fst.fst.snd) := (pfst.comp pfst).comp psnd
  have hcw0 : ComputableInPolyTime e0 unaryUnit
      (fun q ↦ 1 + wbOf q.fst.fst.fst + q.fst.fst.fst.fst) :=
    hx0.comp pcellW
  have hmax0 : ComputableInPolyTime e0 unaryUnit _ := pmul (padd hu0 (pconst 1)) hcw0
  have hinit : ComputableInPolyTime e0 idB _ := (hu0.prodMk hcw0).comp pinitDP
  have hx2 : ComputableInPolyTime e2 encPack (fun r ↦ r.fst.fst.fst.fst.fst) :=
    (pfst.comp pfst).comp hx0
  have hL2 : ComputableInPolyTime e2 idB _ := hx2.comp pencPack
  have hn2 : ComputableInPolyTime e2 unaryUnit _ := hx2.comp computableInPolyTime_n
  have hcw2 : ComputableInPolyTime e2 unaryUnit _ := hx2.comp pcellW
  have hk2 := puniqueRank hx2 (psub (psub hn2 (pconst 1)) (pfst.comp psnd))
  have hwIdx2 := (hL2.prodMk (padd (pconst 2) hk2)).comp computableInPolyTime_decodeTok
  have hvIdx2 := (hL2.prodMk (padd (padd (pconst 2) hn2) hk2)).comp computableInPolyTime_decodeTok
  have hwVal2 := (hwIdx2.prodMk (padd ((pfst.comp pfst).comp hu0) (pconst 1))).comp
    computableInPolyTime_binToUnaryBounded
  have hs3 : ComputableInPolyTime e3 unaryUnit _ := pdiv psnd (pfst.comp hcw2)
  have hskip3 := pread (pfst.comp psnd) (pmul hs3 (pfst.comp hcw2)) (pfst.comp hcw2)
  have hpCell3 := pread (pfst.comp psnd) (pmul (psub hs3 (pfst.comp hwVal2)) (pfst.comp hcw2))
    (pfst.comp hcw2)
  have hcomb3 := ((((pfst.comp (hx2.comp pwbOf)).prodMk (pfst.comp hn2)).prodMk
    ((pfst.comp hvIdx2).prodMk (((pfst.comp hn2).prodMk (pfst.comp hk2)).comp psingleMask |>.prodMk
      hpCell3)))).comp computableInPolyTime_combineCellBits
  have htake3 := ComputableInPolyTime.ite
    ((ple hs3 ((pfst.comp (pfst.comp pfst)).comp (pfst.comp psnd))).and
      (((pfst.comp hwIdx2).prodMk (hs3.comp computableInPolyTime_binOfUnary)).comp
        computableInPolyTime_binLe))
    hcomb3 ((pfst.comp hcw2).comp prepF_base)
  have hstep := ((pfst.comp pfst).comp hmax0).build_bool_list
    (pget_d (((pfst.comp (hx2.comp pwbOf)).prodMk (hskip3.prodMk htake3)).comp
      (computableInPolyTime_betterCellBits isMin)) (pmod psnd (pfst.comp hcw2)))
  refine (psnd.fixedWidthTableDP hinit hstep hmax0 (fun _ _ _ ↦ by
    dsimp only [Function.comp_apply]; simp)).of_eq fun q ↦ ?_
  rw [dpLayerBits_def, iterTableDP_def, iterTableDP_def]
  exact iterUnary_const (by rfl) (fun _ _ ↦ by rfl) q.snd

private lemma computableInPolyTime_exactCellBits (isMin : Bool) :
    ComputableInPolyTime (encodeProdList encPack unaryUnit) idB
      (fun p : PackInst × ℕ ↦ exactCellBits isMin (encPack p.1) p.1.1 p.2) := by
  let e1 := encodeProdList encPack unaryUnit
  let e3 := encodeProdList (encodeProdList e1 unaryUnit) idB
  have hx1 : ComputableInPolyTime e1 encPack (fun p ↦ p.fst) := pfst
  have hu1 : ComputableInPolyTime e1 unaryUnit (fun p ↦ p.snd) := psnd
  have hn1 : ComputableInPolyTime e1 unaryUnit _ := hx1.comp computableInPolyTime_n
  have hWb1 : ComputableInPolyTime e1 unaryUnit _ := hx1.comp pwbOf
  have hcw1 : ComputableInPolyTime e1 unaryUnit _ := hx1.comp pcellW
  have hallM1 : ComputableInPolyTime e1 idB (fun p ↦ List.replicate p.fst.fst true) :=
    hn1.comp (computableInPolyTime_of_cslib (f := fun w : ℕ ↦ List.replicate w true)
      (eb := id) (by polytime))
  have hallW1 := ((hx1.prodMk (pconst 2)).prodMk hallM1).comp computableInPolyTime_candSumBits_gen
  have hallV1 := ((hx1.prodMk (padd (pconst 2) hn1)).prodMk hallM1).comp
    computableInPolyTime_candSumBits_gen
  have hx3 : ComputableInPolyTime e3 encPack (fun r ↦ r.fst.fst.fst) := (pfst.comp pfst).comp hx1
  have hu3 : ComputableInPolyTime e3 unaryUnit (fun r ↦ r.fst.fst.snd) := (pfst.comp pfst).comp hu1
  have hL3 : ComputableInPolyTime e3 idB _ := hx3.comp pencPack
  have hn3 : ComputableInPolyTime e3 unaryUnit _ := hx3.comp computableInPolyTime_n
  have hWb3 : ComputableInPolyTime e3 unaryUnit _ := hx3.comp pwbOf
  have hcw3 : ComputableInPolyTime e3 unaryUnit _ := hx3.comp pcellW
  have hk3 : ComputableInPolyTime e3 unaryUnit (fun r ↦ r.fst.snd) := pfst.comp psnd
  have hidx3 := puniqueRank hx3 hk3
  have hwi3 := (hL3.prodMk (padd (pconst 2) hidx3)).comp computableInPolyTime_decodeTok
  have hvi3 := (hL3.prodMk (padd (padd (pconst 2) hn3) hidx3)).comp computableInPolyTime_decodeTok
  have hpreM3 := hn3.build_bool_list
    (plt ((((pfst.comp hx3).prodMk (pconst 2)).prodMk psnd).comp computableInPolyTime_rankBits_gen)
      (pfst.comp hk3))
  have hpW3 := ((hx3.prodMk (pconst 2)).prodMk hpreM3).comp computableInPolyTime_candSumBits_gen
  have hpV3 := ((hx3.prodMk (padd (pconst 2) hn3)).prodMk hpreM3).comp
    computableInPolyTime_candSumBits_gen
  have hscan (im : Bool) {lo hi : ((PackInst × ℕ) × ℕ) × List Bool → ℕ}
      (hlo : ComputableInPolyTime e3 unaryUnit lo)
      (hhi : ComputableInPolyTime e3 unaryUnit hi) :
      ComputableInPolyTime e3 idB (fun r ↦
        let W_b := wbOf r.fst.fst.fst; let cellW := 1 + W_b + r.fst.fst.fst.fst
        iterUnary (fun q ↦
          betterCellBits im W_b q.snd (readSlice (dpLayerBits im (encPack r.fst.fst.fst)
            r.fst.fst.fst.fst r.fst.fst.snd (hi r) (r.fst.fst.fst.fst - 1 - r.fst.snd))
            ((lo r + q.fst.snd) * cellW) cellW))
          (fun _ ↦ List.replicate cellW false) () (hi r + 1 - lo r)) :=
    ((psub (padd hhi (pconst 1)) hlo).iterate_unary_bounded (hcw3.comp prepF_base)
      (((pfst.comp (pfst.comp hWb3)).prodMk (psnd.prodMk
        (pread ((pfst.comp pfst).comp ((((hx3.prodMk hu3).prodMk hhi).prodMk
          (psub (psub hn3 (pconst 1)) hk3)).comp (computableInPolyTime_dpLayerBits im)))
          (pmul (padd ((pfst.comp pfst).comp hlo) (pfst.comp psnd)) ((pfst.comp pfst).comp hcw3))
          ((pfst.comp pfst).comp hcw3)))).comp (computableInPolyTime_betterCellBits im))
      hcw3 (fun r j _ ↦ by
        induction j with
        | zero => simp [iterUnary_zero]
        | succ j ih =>
          rw [iterUnary_succ]; dsimp only [Function.comp_apply]
          exact length_betterCellBits_le im _ _ _ _ (ih (by omega)) (by simp))).of_eq fun r ↦ by
      refine iterUnary_const ?_ ?_ (hi r + 1 - lo r)
      · rfl
      · intro _ _; rfl
  let candFn (r : ((PackInst × ℕ) × ℕ) × List Bool) : List Bool :=
    let L := encPack r.fst.fst.fst; let n := r.fst.fst.fst.fst; let u := r.fst.fst.snd
    let W_b := wbOf r.fst.fst.fst; let cellW := 1 + W_b + n
    let idx := uniqueWitnessUnary n fun i ↦ decide (rankBits L n 2 i = r.fst.snd)
    let wi := decodeTok L (2 + idx); let vi := decodeTok L (2 + n + idx)
    let preMask := (List.range n).map fun j ↦ decide (rankBits L n 2 j < r.fst.snd)
    let pW := candSumBits L n 2 W_b preMask; let pV := candSumBits L n (2 + n) W_b preMask
    let idxMask := (List.range n).map fun j ↦ decide (j = idx)
    if isMin then
      if binLe pW (binOfUnary u) then
        let pW_u := binToUnaryBounded pW (u + 1); let w_u := binToUnaryBounded wi (u + 1)
        let lo := if u + 1 ≤ pW_u + w_u then 0 else u + 1 - pW_u - w_u; let hi := u - pW_u
        let tbl := dpLayerBits true L n u hi (n - 1 - r.fst.snd)
        let bestS := iterUnary (fun q ↦
          betterCellBits true W_b q.snd (readSlice tbl ((lo + q.fst.snd) * cellW) cellW))
          (fun _ ↦ List.replicate cellW false) () (hi + 1 - lo)
        combineCellBits W_b n pV preMask bestS
      else List.replicate cellW false
    else
      if binLe (binOfUnary u) wi then true :: padBitsRight W_b vi ++ idxMask
      else
        let lo := u - binToUnaryBounded wi (u + 1); let hi := u - 1
        let tbl := dpLayerBits false L n u hi (n - 1 - r.fst.snd)
        let bestS := iterUnary (fun q ↦
          betterCellBits false W_b q.snd (readSlice tbl ((lo + q.fst.snd) * cellW) cellW))
          (fun _ ↦ List.replicate cellW false) () (hi + 1 - lo)
        combineCellBits W_b n vi idxMask bestS
  have hcand_len : ∀ r, (candFn r).length ≤ 1 + wbOf r.fst.fst.fst + r.fst.fst.fst.fst := fun r ↦ by
    dsimp only [candFn]; cases isMin <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      split_ifs <;> first | exact length_combineCellBits_le _ _ _ _ _ | simp
  have hcand3 : ComputableInPolyTime e3 idB candFn := by
    let hpW_u := (hpW3.prodMk (padd hu3 (pconst 1))).comp computableInPolyTime_binToUnaryBounded
    let hw_u := (hwi3.prodMk (padd hu3 (pconst 1))).comp computableInPolyTime_binToUnaryBounded
    let hidxMask := (hn3.prodMk hidx3).comp psingleMask
    cases isMin
    · exact (ComputableInPolyTime.ite
        (((hu3.comp computableInPolyTime_binOfUnary).prodMk hwi3).comp computableInPolyTime_binLe)
        ((papp ((hWb3.prodMk hvi3).comp computableInPolyTime_padBitsRight) hidxMask).comp
          pconsT_base)
        (((hWb3.prodMk hn3).prodMk (hvi3.prodMk (hidxMask.prodMk
          (hscan false (psub hu3 hw_u) (psub hu3 (pconst 1)))))).comp
          computableInPolyTime_combineCellBits)).of_eq fun _ ↦ rfl
    · let hloT := ((hu3.prodMk hpW_u).prodMk hw_u).comp ploPack
      exact (ComputableInPolyTime.ite
        ((hpW3.prodMk (hu3.comp computableInPolyTime_binOfUnary)).comp computableInPolyTime_binLe)
        (((hWb3.prodMk hn3).prodMk (hpV3.prodMk (hpreM3.prodMk
          (hscan true hloT (psub hu3 hpW_u))))).comp computableInPolyTime_combineCellBits)
        (hcw3.comp prepF_base)).of_eq fun _ ↦ rfl
  have hstep_len : ∀ p : PackInst × ℕ, ∀ j,
      (iterUnary (fun r : ((PackInst × ℕ) × ℕ) × List Bool ↦
        betterCellBits isMin (wbOf r.fst.fst.fst) r.snd (candFn r))
        (fun a ↦ List.replicate (1 + wbOf a.fst + a.fst.fst) false) p j).length ≤
        1 + wbOf p.fst + p.fst.fst := fun p j ↦ by
    induction j with
    | zero => simp [iterUnary_zero]
    | succ j ih =>
      rw [iterUnary_succ]; exact length_betterCellBits_le isMin _ _ _ _ ih (hcand_len _)
  have hloop1 := hn1.fixedWidthTableDP (hcw1.comp prepF_base)
    ((hWb3.prodMk (psnd.prodMk hcand3)).comp (computableInPolyTime_betterCellBits isMin))
    hcw1 (fun p j _ ↦ length_betterCellBits_le isMin _ _ _ _ (hstep_len p j) (hcand_len _))
  refine (ComputableInPolyTime.ite
    ((pconst isMin).and
      ((hallW1.prodMk (hu1.comp computableInPolyTime_binOfUnary)).comp computableInPolyTime_binLe))
    ((papp ((hWb1.prodMk hallV1).comp computableInPolyTime_padBitsRight) hallM1).comp pconsT_base)
    (ComputableInPolyTime.ite ((pconst isMin).not.and (peq hu1 (pconst 0)))
      (((padd hWb1 hn1).comp prepF_base).comp pconsT_base) hloop1)).of_eq fun p ↦ ?_
  rw [exactCellBits_def]
  dsimp only [Function.comp_apply, idB, id]
  cases isMin <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.false_and,
      Bool.true_and, ↓reduceIte] <;>
    split_ifs
  all_goals first
    | rfl
    | (rw [iterTableDP_def, iterTableDP_def]; refine iterUnary_const ?_ ?_ p.fst.fst;
       · rfl
       · intro _ _; rfl)

private lemma computableInPolyTime_exactDP_unary_aux (isMin : Bool) :
    ComputableInPolyTime (encodeProdList encPack unaryUnit) encodeBinaryNat
      (fun p : PackInst × ℕ ↦
        if isMin then exactPackDP p.fst.fst p.fst.snd.fst p.fst.snd.snd.fst p.snd
        else exactCoverDP p.fst.fst p.fst.snd.fst p.fst.snd.snd.fst p.snd) :=
  computableInPolyTime_of_encode_eq
    ((pread (computableInPolyTime_exactCellBits isMin) (pconst 1) (pfst.comp pwbOf)).comp
      computableInPolyTime_trimFalseBits)
    fun p ↦ (exactDP_of_cellBits isMin p.fst p.snd).left

private lemma computableInPolyTime_exactDPSol_unary_aux (isMin : Bool) :
    ComputableInPolyTime (encodeProdList encPack unaryUnit) encodeFinsetNat
      (fun p : PackInst × ℕ ↦
        (if isMin then exactPackDPSol p.fst.fst p.fst.snd.fst p.fst.snd.snd.fst p.snd
         else exactCoverDPSol p.fst.fst p.fst.snd.fst p.fst.snd.snd.fst p.snd).map
          Fin.valEmbedding) :=
  PaperLib.Computability.Complexity.MaxKCover.ComputableInPolyTime.encodeFinsetNat_of_boolList
    (pread (computableInPolyTime_exactCellBits isMin) (padd (pconst 1) (pfst.comp pwbOf))
      (pfst.comp computableInPolyTime_n))
    fun p ↦ by
      rw [← finsetToNat_def]; exact (exactDP_of_cellBits isMin p.fst p.snd).right

/-- Exact weight-indexed DP objective value for minimum-cost maximal packing is computable in
polynomial time when capacity `c` is given in unary. -/
theorem computableInPolyTime_exactPackDP_unary :
    ComputableInPolyTime (encodeProdList encodeExtremalKnapsackTuple unaryUnit) encodeBinaryNat
      (fun p : ExtremalKnapsackInstance × ℕ ↦ exactPackDP p.1.1 p.1.2.1 p.1.2.2.1 p.2) :=
  computableInPolyTime_exactDP_unary_aux true

/-- Exact weight-indexed DP witness subset for minimum-cost maximal packing is computable in
polynomial time when capacity `c` is given in unary. -/
theorem computableInPolyTime_exactPackDPSol_unary :
    ComputableInPolyTime (encodeProdList encodeExtremalKnapsackTuple unaryUnit) encodeFinsetNat
      (fun p : ExtremalKnapsackInstance × ℕ ↦
        (exactPackDPSol p.1.1 p.1.2.1 p.1.2.2.1 p.2).map Fin.valEmbedding) :=
  computableInPolyTime_exactDPSol_unary_aux true

/-- Exact weight-indexed DP objective value for maximum-profit minimal cover is computable in
polynomial time when threshold `d` is given in unary. -/
theorem computableInPolyTime_exactCoverDP_unary :
    ComputableInPolyTime (encodeProdList encodeExtremalKnapsackTuple unaryUnit) encodeBinaryNat
      (fun p : ExtremalKnapsackInstance × ℕ ↦ exactCoverDP p.1.1 p.1.2.1 p.1.2.2.1 p.2) :=
  computableInPolyTime_exactDP_unary_aux false

/-- Exact weight-indexed DP witness subset for maximum-profit minimal cover is computable in
polynomial time when threshold `d` is given in unary. -/
theorem computableInPolyTime_exactCoverDPSol_unary :
    ComputableInPolyTime (encodeProdList encodeExtremalKnapsackTuple unaryUnit) encodeFinsetNat
      (fun p : ExtremalKnapsackInstance × ℕ ↦
        (exactCoverDPSol p.1.1 p.1.2.1 p.1.2.2.1 p.2).map Fin.valEmbedding) :=
  computableInPolyTime_exactDPSol_unary_aux false

private lemma computableInPolyTime_toUnaryPair_of_bound_poly (P : Polynomial ℕ) :
    ComputableInPolyTime (encodeExtremalKnapsackTuple ∘ Subtype.val)
      (encodeProdList encodeExtremalKnapsackTuple unaryUnit)
      (fun x : {x : ExtremalKnapsackInstance //
        x.2.2.2 ≤ P.eval (encodeExtremalKnapsackTuple x).length} ↦ (x.1, x.1.2.2.2)) := by
  let SubB := {x : ExtremalKnapsackInstance //
    x.2.2.2 ≤ P.eval (encodeExtremalKnapsackTuple x).length}
  let eB : SubB → List Bool := encodeExtremalKnapsackTuple ∘ Subtype.val
  have hx : ComputableInPolyTime eB encPack (fun x : SubB ↦ x.1) :=
    (computableInPolyTime_id idB).reencode fun _ ↦ rfl
  have hL : ComputableInPolyTime eB idB (fun x : SubB ↦ encPack x.1) :=
    (computableInPolyTime_id idB).reencode fun _ ↦ rfl
  have hB : ComputableInPolyTime eB unaryUnit (fun x : SubB ↦ P.eval (encPack x.1).length) :=
    computableInPolyTime_evalPoly_unary eB P
  have hu : ComputableInPolyTime eB unaryUnit
      (fun x : SubB ↦
        binToUnaryBounded (decodeTok (encPack x.1) 1) (P.eval (encPack x.1).length)) :=
    (((hL.prodMk (pconst 1)).comp computableInPolyTime_decodeTok).prodMk hB).comp
      computableInPolyTime_binToUnaryBounded
  exact (hx.prodMk hu).of_eq fun x ↦ Prod.ext rfl (by
    dsimp only
    rw [(decodeTok_encPack x.1).2.1,
      binToUnaryBounded_eq _ _ (by rw [binVal_encodeBinaryNat]; exact x.2),
      binVal_encodeBinaryNat])

/-- Exact DP objective value for minimum-cost maximal packing is computable in polynomial time on
binary-encoded instances with `c ≤ P.eval |enc(x)|`. -/
theorem computableInPolyTime_exactPackDP_of_bound_poly (P : Polynomial ℕ) :
    ComputableInPolyTime (encodeExtremalKnapsackTuple ∘ Subtype.val) encodeBinaryNat
      (fun x : {x : ExtremalKnapsackInstance //
          x.2.2.2 ≤ P.eval (encodeExtremalKnapsackTuple x).length} ↦
        exactPackDP x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2) :=
  (computableInPolyTime_toUnaryPair_of_bound_poly P).comp computableInPolyTime_exactPackDP_unary

/-- Exact DP witness subset for minimum-cost maximal packing is computable in polynomial time on
binary-encoded instances with `c ≤ P.eval |enc(x)|`. -/
theorem computableInPolyTime_exactPackDPSol_of_bound_poly (P : Polynomial ℕ) :
    ComputableInPolyTime (encodeExtremalKnapsackTuple ∘ Subtype.val) encodeFinsetNat
      (fun x : {x : ExtremalKnapsackInstance //
          x.2.2.2 ≤ P.eval (encodeExtremalKnapsackTuple x).length} ↦
        (exactPackDPSol x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2).map Fin.valEmbedding) :=
  (computableInPolyTime_toUnaryPair_of_bound_poly P).comp
    computableInPolyTime_exactPackDPSol_unary

/-- Exact DP objective value for maximum-profit minimal cover is computable in polynomial time on
binary-encoded instances with `d ≤ P.eval |enc(x)|`. -/
theorem computableInPolyTime_exactCoverDP_of_bound_poly (P : Polynomial ℕ) :
    ComputableInPolyTime (encodeExtremalKnapsackTuple ∘ Subtype.val) encodeBinaryNat
      (fun x : {x : ExtremalKnapsackInstance //
          x.2.2.2 ≤ P.eval (encodeExtremalKnapsackTuple x).length} ↦
        exactCoverDP x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2) :=
  (computableInPolyTime_toUnaryPair_of_bound_poly P).comp computableInPolyTime_exactCoverDP_unary

/-- Exact DP witness subset for maximum-profit minimal cover is computable in polynomial time on
binary-encoded instances with `d ≤ P.eval |enc(x)|`. -/
theorem computableInPolyTime_exactCoverDPSol_of_bound_poly (P : Polynomial ℕ) :
    ComputableInPolyTime (encodeExtremalKnapsackTuple ∘ Subtype.val) encodeFinsetNat
      (fun x : {x : ExtremalKnapsackInstance //
          x.2.2.2 ≤ P.eval (encodeExtremalKnapsackTuple x).length} ↦
        (exactCoverDPSol x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2).map Fin.valEmbedding) :=
  (computableInPolyTime_toUnaryPair_of_bound_poly P).comp
    computableInPolyTime_exactCoverDPSol_unary

private def liftWeightPoly (P : Polynomial ℕ)
    (x : {x : ExtremalKnapsackInstance //
      (∀ i, x.2.1 i ≤ P.eval x.1) ∧ x.2.2.2 ≤ x.1 * P.eval x.1}) :
    {y : ExtremalKnapsackInstance //
      y.2.2.2 ≤ (Polynomial.X * P).eval (encodeExtremalKnapsackTuple y).length} :=
  ⟨x.1, by
    rw [Polynomial.eval_mul, Polynomial.eval_X, encodeExtremalKnapsackTuple_def]
    have hlen : x.1.1 ≤ (encodeExtremalKnapsack x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2).length :=
      length_le_length_encodeExtremalKnapsack _ _ _ _
    exact x.2.2.trans (Nat.mul_le_mul hlen (P.monotone_eval_nat hlen))⟩

private lemma computableInPolyTime_liftWeightPoly (P : Polynomial ℕ) :
    ComputableInPolyTime (encodeExtremalKnapsackTuple ∘ Subtype.val)
      (encodeExtremalKnapsackTuple ∘ Subtype.val) (liftWeightPoly P) :=
  (computableInPolyTime_id idB).reencode fun _ ↦ rfl

/-- Exact DP objective value for minimum-cost maximal packing is computable in polynomial time on
binary-encoded instances with polynomially bounded weights `w i ≤ P.eval n` and
`c ≤ n * P.eval n`. -/
theorem computableInPolyTime_exactPackDP_of_weight_poly (P : Polynomial ℕ) :
    ComputableInPolyTime (encodeExtremalKnapsackTuple ∘ Subtype.val) encodeBinaryNat
      (fun x : {x : ExtremalKnapsackInstance //
          (∀ i, x.2.1 i ≤ P.eval x.1) ∧ x.2.2.2 ≤ x.1 * P.eval x.1} ↦
        exactPackDP x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2) :=
  (computableInPolyTime_liftWeightPoly P).comp
    (computableInPolyTime_exactPackDP_of_bound_poly (Polynomial.X * P))

/-- Exact DP witness subset for minimum-cost maximal packing is computable in polynomial time on
binary-encoded instances with polynomially bounded weights `w i ≤ P.eval n` and
`c ≤ n * P.eval n`. -/
theorem computableInPolyTime_exactPackDPSol_of_weight_poly (P : Polynomial ℕ) :
    ComputableInPolyTime (encodeExtremalKnapsackTuple ∘ Subtype.val) encodeFinsetNat
      (fun x : {x : ExtremalKnapsackInstance //
          (∀ i, x.2.1 i ≤ P.eval x.1) ∧ x.2.2.2 ≤ x.1 * P.eval x.1} ↦
        (exactPackDPSol x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2).map Fin.valEmbedding) :=
  (computableInPolyTime_liftWeightPoly P).comp
    (computableInPolyTime_exactPackDPSol_of_bound_poly (Polynomial.X * P))

/-- Exact DP objective value for maximum-profit minimal cover is computable in polynomial time on
binary-encoded instances with polynomially bounded weights `w i ≤ P.eval n` and
`d ≤ n * P.eval n`. -/
theorem computableInPolyTime_exactCoverDP_of_weight_poly (P : Polynomial ℕ) :
    ComputableInPolyTime (encodeExtremalKnapsackTuple ∘ Subtype.val) encodeBinaryNat
      (fun x : {x : ExtremalKnapsackInstance //
          (∀ i, x.2.1 i ≤ P.eval x.1) ∧ x.2.2.2 ≤ x.1 * P.eval x.1} ↦
        exactCoverDP x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2) :=
  (computableInPolyTime_liftWeightPoly P).comp
    (computableInPolyTime_exactCoverDP_of_bound_poly (Polynomial.X * P))

/-- Exact DP witness subset for maximum-profit minimal cover is computable in polynomial time on
binary-encoded instances with polynomially bounded weights `w i ≤ P.eval n` and
`d ≤ n * P.eval n`. -/
theorem computableInPolyTime_exactCoverDPSol_of_weight_poly (P : Polynomial ℕ) :
    ComputableInPolyTime (encodeExtremalKnapsackTuple ∘ Subtype.val) encodeFinsetNat
      (fun x : {x : ExtremalKnapsackInstance //
          (∀ i, x.2.1 i ≤ P.eval x.1) ∧ x.2.2.2 ≤ x.1 * P.eval x.1} ↦
        (exactCoverDPSol x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2).map Fin.valEmbedding) :=
  (computableInPolyTime_liftWeightPoly P).comp
    (computableInPolyTime_exactCoverDPSol_of_bound_poly (Polynomial.X * P))

end ComplexityTheorems

end Optimization
