module

public import PaperLib.Optimization.IntegerProgramming.BinaryKnapsack.WindowKnapsackEncoding

import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Computability for Two-Sided Window Knapsack

Proves deterministic polynomial-time computability on multi-stack Turing machines
(`Turing.FinTM2`) for the capped and rational lower-threshold two-sided window 0-1 knapsack
FPTAS list solvers (`windowKnapsackApproxList` and `windowKnapsackBetaRatApproxList`), by
bridging their binary-unary encodings via `PaperLib.Computability.HasCslibEncoding` to
multi-tape polynomial-time computability (`Turing.MultiTapeTM.ComputableInPolyTime`), together
with a concrete two-item benchmark example.

## Main results

- `PaperLib.Optimization.computableInPolyTime_windowKnapsackApproxCapped`: polynomial-time
  computability of `windowKnapsackApproxList` under binary weights, values, and window bounds
  and unary accuracy and bucket-cap parameters.
- `PaperLib.Optimization.computableInPolyTime_windowKnapsackBetaRatApprox`: polynomial-time
  computability of `windowKnapsackBetaRatApproxList` under binary weights, values, capacity, and
  rational lower-threshold ratio and unary accuracy and slack parameters.
- `PaperLib.Optimization.windowKnapsackApprox_finTwo_example`: concrete two-item example
  verifying feasibility, optimality, and solver outputs on feasible (`[9, 10]`) and infeasible
  (`[8, 8]`) windows.

## References

- E. L. Lawler, *Fast Approximation Algorithms for Knapsack Problems*, Mathematics of Operations
  Research 4(4) (1979), 339–356, DOI `10.1287/moor.4.4.339`.
- M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*,
  Springer (1993), DOI `10.1007/978-3-642-78240-4`.
- S. Martello, D. Pisinger, and P. Toth, *Dynamic Programming and Strong Bounds for the 0-1
  Knapsack Problem*, Management Science 45(3) (1999), 414–424,
  DOI `10.1287/mnsc.45.3.414`.
-/

public section

namespace PaperLib.Optimization

open _root_.Optimization
open _root_.Computability

section Complexity

open PaperLib.Computability
open Turing.MultiTapeTM (encBits encBool encUnary encNat encPair encList encOption)

private abbrev WinIn := ((List ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)

private abbrev WinBetaIn := ((List ℕ × List ℕ) × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)

private abbrev MaskEntry := Option (ℕ × List Bool)

private abbrev MaskCell := MaskEntry × MaskEntry

private abbrev encMaskEntry : MaskEntry ↪ List Bool := encOption (encPair encNat encBits)

private abbrev encMaskCell : MaskCell ↪ List Bool := encPair encMaskEntry encMaskEntry

private abbrev encWinIn : WinIn ↪ List Bool :=
  encPair (encPair (encPair (encList encNat) (encList encNat)) (encPair encNat encNat))
    (encPair encUnary encUnary)

private abbrev encWinBeta : WinBetaIn ↪ List Bool :=
  encPair
    (encPair (encPair (encList encNat) (encList encNat))
      (encPair encNat (encPair encNat encNat)))
    (encPair encUnary encUnary)

private local instance instHasCslibEncodingBinaryNat : HasCslibEncoding encodeBinaryNat encNat :=
  HasCslibEncoding.of_eq fun n ↦ by rw [encodeBinaryNat_def, Turing.MultiTapeTM.encNat_apply]

private local instance instHasCslibEncodingBinaryNatList :
    HasCslibEncoding encodeBinaryNatList (encList encNat) :=
  HasCslibEncoding.of_framedList fun ds ↦ by
    simp [encodeBinaryNatList_def, encodeBinaryNat_def, Turing.MultiTapeTM.encNat_apply]

private local instance instHasCslibEncodingOptBoolList :
    HasCslibEncoding encodeOptBoolList (encOption encBits) :=
  HasCslibEncoding.of_eq fun o ↦ by
    cases o <;> simp [encodeOptBoolList_none, encodeOptBoolList_some]

private local instance instHasCslibEncodingWindowKnapsack :
    HasCslibEncoding encodeWindowKnapsack encWinIn :=
  have h : HasCslibEncoding (encodeProdList
    (encodeProdList (encodeProdList encodeBinaryNatList encodeBinaryNatList)
      (encodeProdList encodeBinaryNat encodeBinaryNat))
    (encodeProdList unaryUnit unaryUnit)) encWinIn := inferInstance
  { to_cslib := computableInPolyTime_reencode_along h.to_cslib id
      (fun x ↦ encodeWindowKnapsack_def x) fun _ ↦ rfl
    of_cslib := computableInPolyTime_of_encode_eq h.of_cslib
      fun x ↦ encodeWindowKnapsack_def x }

private local instance instHasCslibEncodingWindowBetaRat :
    HasCslibEncoding encodeWindowBetaRat encWinBeta :=
  have h : HasCslibEncoding (encodeProdList
    (encodeProdList (encodeProdList encodeBinaryNatList encodeBinaryNatList)
      (encodeProdList encodeBinaryNat (encodeProdList encodeBinaryNat encodeBinaryNat)))
    (encodeProdList unaryUnit unaryUnit)) encWinBeta := inferInstance
  { to_cslib := computableInPolyTime_reencode_along h.to_cslib id
      (fun x ↦ encodeWindowBetaRat_def x) fun _ ↦ rfl
    of_cslib := computableInPolyTime_of_encode_eq h.of_cslib
      fun x ↦ encodeWindowBetaRat_def x }

@[local fun_prop]
private lemma decide_eq_unary_mt {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encUnary)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g enc encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ decide (f x = g x)) enc encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.decide_eq' hf hg

private def u2b (n : ℕ) : ℕ := n

@[local fun_prop]
private lemma u2b_mt {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ u2b (f x)) enc encNat :=
  Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp hf

private def bdiv (a b : ℕ) : ℕ := a / b

@[local fun_prop]
private lemma bdiv_mt {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encNat)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g enc encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ bdiv (f x) (g x)) enc encNat :=
  Turing.MultiTapeTM.ComputableInPolyTime.binary_div.comp (hf.prod hg)

private def bsub (a b : ℕ) : ℕ := a - b

@[local fun_prop]
private lemma bsub_mt {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encNat)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g enc encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ bsub (f x) (g x)) enc encNat :=
  Turing.MultiTapeTM.ComputableInPolyTime.binary_sub.comp (hf.prod hg)

private def bminU (u b : ℕ) : ℕ := min u b

@[local fun_prop]
private lemma bminU_mt {α : Type} {enc : α ↪ List Bool} {u b : α → ℕ}
    (hu : Turing.MultiTapeTM.ComputableInPolyTime u enc encUnary)
    (hb : Turing.MultiTapeTM.ComputableInPolyTime b enc encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ bminU (u x) (b x)) enc encUnary :=
  Turing.MultiTapeTM.ComputableInPolyTime.binary_min_unary' hu hb

private def ble (a b : ℕ) : Bool := decide (a ≤ b)

@[local fun_prop]
private lemma ble_mt {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encNat)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g enc encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ ble (f x) (g x)) enc encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.binary_le.comp (hf.prod hg)

private def blt (a b : ℕ) : Bool := decide (a < b)

@[local fun_prop]
private lemma blt_mt {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encNat)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g enc encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ blt (f x) (g x)) enc encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.binary_lt.comp (hf.prod hg)

private def ule (a b : ℕ) : Bool := decide (a ≤ b)

@[local fun_prop]
private lemma ule_mt {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encUnary)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g enc encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ ule (f x) (g x)) enc encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.unary_le' hf hg

private def ult (a b : ℕ) : Bool := decide (a < b)

@[local fun_prop]
private lemma ult_mt {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encUnary)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g enc encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ ult (f x) (g x)) enc encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.unary_lt' hf hg

private def ueq (a b : ℕ) : Bool := decide (a = b)

@[local fun_prop]
private lemma ueq_mt {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encUnary)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g enc encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ ueq (f x) (g x)) enc encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.decide_eq' hf hg

private def band (a b : Bool) : Bool := a && b

@[local fun_prop]
private lemma band_mt {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encBool)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g enc encBool) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ band (f x) (g x)) enc encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp (hf.prod hg)

private def bor (a b : Bool) : Bool := a || b

@[local fun_prop]
private lemma bor_mt {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encBool)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g enc encBool) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ bor (f x) (g x)) enc encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.bool_or.comp (hf.prod hg)

private def bnot (a : Bool) : Bool := !a

@[local fun_prop]
private lemma bnot_mt {α : Type} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encBool) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ bnot (f x)) enc encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.bool_not.comp hf

private def getNat (xs : List ℕ) (i : ℕ) : ℕ := xs.getD i 0

@[local fun_prop]
private lemma getNat_mt {α : Type} {enc : α ↪ List Bool} {xs : α → List ℕ} {i : α → ℕ}
    (hxs : Turing.MultiTapeTM.ComputableInPolyTime xs enc (encList encNat))
    (hi : Turing.MultiTapeTM.ComputableInPolyTime i enc encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ getNat (xs x) (i x)) enc encNat :=
  (Turing.MultiTapeTM.ComputableInPolyTime.listGetD (encA := encNat) 0).comp (hxs.prod hi)

private def getCell (tbl : List MaskCell) (i : ℕ) : MaskCell := tbl.getD i (none, none)

@[local fun_prop]
private lemma getCell_mt {α : Type} {enc : α ↪ List Bool} {tbl : α → List MaskCell} {i : α → ℕ}
    (htbl : Turing.MultiTapeTM.ComputableInPolyTime tbl enc (encList encMaskCell))
    (hi : Turing.MultiTapeTM.ComputableInPolyTime i enc encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ getCell (tbl x) (i x)) enc encMaskCell :=
  (Turing.MultiTapeTM.ComputableInPolyTime.listGetD (encA := encMaskCell) (none, none)).comp
    (htbl.prod hi)

private def maskSetTrue (m : List Bool) (i : ℕ) : List Bool :=
  (List.range m.length).map fun j ↦ decide (j = i) || m.getD j false

@[local fun_prop]
private lemma maskSetTrue_mt {α : Type} {enc : α ↪ List Bool}
    {m : α → List Bool} {i : α → ℕ}
    (hm : Turing.MultiTapeTM.ComputableInPolyTime m enc encBits)
    (hi : Turing.MultiTapeTM.ComputableInPolyTime i enc encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ maskSetTrue (m x) (i x)) enc encBits := by
  polytime [maskSetTrue]

private lemma length_maskSetTrue (m : List Bool) (i : ℕ) : (maskSetTrue m i).length = m.length := by
  simp [maskSetTrue]

private lemma maskSetTrue_finsetToMask {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    maskSetTrue (finsetToMask n S) i.val = finsetToMask n (insert i S) := by
  refine List.ext_getElem (by simp [maskSetTrue]) fun j hj _ ↦ ?_
  have hjn : j < n := by simpa [maskSetTrue] using hj
  simp only [maskSetTrue, finsetToMask_def, List.getElem_map, List.getElem_range,
    List.getElem_finRange]
  rw [← finsetToMask_def, getD_finsetToMask n S ⟨j, hjn⟩]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert, Fin.ext_iff]
  tauto

private def maskSum (vs : List ℕ) (m : List Bool) : ℕ :=
  ((List.range (min vs.length m.length)).map
    fun i ↦ if m.getD i false then vs.getD i 0 else 0).sum

@[local fun_prop]
private lemma maskSum_mt {α : Type} {enc : α ↪ List Bool}
    {vs : α → List ℕ} {m : α → List Bool}
    (hvs : Turing.MultiTapeTM.ComputableInPolyTime vs enc (encList encNat))
    (hm : Turing.MultiTapeTM.ComputableInPolyTime m enc encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ maskSum (vs x) (m x)) enc encNat := by
  unfold maskSum
  exact Turing.MultiTapeTM.ComputableInPolyTime.binary_sum.comp (by polytime)

private lemma maskSum_le_sum (vs : List ℕ) (m : List Bool) : maskSum vs m ≤ vs.sum := by
  induction vs generalizing m with
  | nil => simp [maskSum]
  | cons v vs ih =>
    cases m with
    | nil => simp [maskSum]
    | cons b bs =>
      have hrec : maskSum (v :: vs) (b :: bs) = (if b then v else 0) + maskSum vs bs := by
        simp only [maskSum, List.length_cons, Nat.succ_min_succ, List.range_succ_eq_map,
          List.map_cons, List.map_map, List.sum_cons, List.getD_cons_zero]
        rfl
      rw [hrec, List.sum_cons]; have := ih bs; split_ifs <;> omega

private lemma maskSum_finsetToMask {n : ℕ} (vs : List ℕ) (hlen : vs.length = n)
    (S : Finset (Fin n)) :
    maskSum vs (finsetToMask n S) = totalValue (fun i : Fin n ↦ vs[i.val]'(hlen ▸ i.isLt)) S := by
  subst hlen
  rw [maskSum, length_finsetToMask, min_self, totalValue_def]
  have hrange : ∀ (f : ℕ → ℕ) (m : ℕ), ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
    intro f m; induction m with
    | zero => simp
    | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  have hsum : ((List.range vs.length).map fun i ↦
      if (finsetToMask vs.length S).getD i false then vs.getD i 0 else 0).sum =
      ∑ i : Fin vs.length, if i ∈ S then vs[i] else 0 := by
    rw [hrange, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [getD_finsetToMask, List.getD_eq_getElem _ _ i.isLt]
    by_cases hi : i ∈ S <;> simp [hi]
  rw [hsum, ← Finset.sum_filter]; congr 1; ext i; simp

private lemma pickEntryOpt_eq_elim (isMin : Bool) (a b : MaskEntry) :
    pickEntryOpt isMin a b =
      a.elim b fun px ↦ b.elim (some px) fun py ↦
        if (if isMin then blt py.fst px.fst else blt px.fst py.fst) then some py else some px := by
  cases a <;> cases b <;> cases isMin <;> simp [pickEntryOpt_def, blt]

private lemma pickEntryOpt_mt_base (isMin : Bool) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun p : MaskEntry × MaskEntry ↦
      pickEntryOpt isMin p.fst p.snd) (encPair encMaskEntry encMaskEntry) encMaskEntry := by
  simp_rw [pickEntryOpt_eq_elim]
  cases isMin <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> polytime

@[local fun_prop]
private lemma pickEntryOpt_mt {α : Type} {enc : α ↪ List Bool} (isMin : Bool)
    {a b : α → MaskEntry}
    (ha : Turing.MultiTapeTM.ComputableInPolyTime a enc encMaskEntry)
    (hb : Turing.MultiTapeTM.ComputableInPolyTime b enc encMaskEntry) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ pickEntryOpt isMin (a x) (b x))
      enc encMaskEntry :=
  (pickEntryOpt_mt_base isMin).comp (ha.prod hb)

private def mapEntryMask (n : ℕ) (e : Option (ℕ × Finset (Fin n))) : MaskEntry :=
  e.map fun p ↦ (p.fst, finsetToMask n p.snd)

private def mapCellMask (n : ℕ) (c : BucketCell n) : MaskCell :=
  (mapEntryMask n c.fst, mapEntryMask n c.snd)

private lemma pickEntryOpt_mapEntryMask {n : ℕ} (isMin : Bool)
    (a b : Option (ℕ × Finset (Fin n))) :
    pickEntryOpt isMin (mapEntryMask n a) (mapEntryMask n b) =
      mapEntryMask n (pickEntryOpt isMin a b) := by
  cases a <;> cases b <;> cases isMin <;>
    simp only [mapEntryMask, pickEntryOpt_def, Option.map_none, Option.map_some] <;>
    split_ifs <;> rfl

private lemma foldl_pickEntry_foldBest {n : ℕ} (ks : List ℕ)
    (g : ℕ → MaskEntry) (f : ℕ → Option (ℕ × Finset (Fin n)))
    (hfg : ∀ k ∈ ks, g k = mapEntryMask n (f k)) :
    ks.foldl (fun a k ↦ pickEntryOpt false a (g k)) none =
      mapEntryMask n (foldBest ks f) := by
  rw [foldBest_def]
  change ks.foldl (fun a k ↦ pickEntryOpt false a (g k)) (mapEntryMask n none) = _
  generalize (none : Option (ℕ × Finset (Fin n))) = acc
  induction ks generalizing acc with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldl_cons, hfg k List.mem_cons_self, pickEntryOpt_mapEntryMask]
    rw [ih (fun j hj ↦ hfg j (List.mem_cons_of_mem _ hj)) _]
    cases f k with
    | none => rw [pickEntryOpt_none_right]
    | some _ => rfl

private lemma length_encMaskEntry_le {e : MaskEntry} {wB mB : ℕ}
    (h : ∀ p, e = some p → p.fst.size ≤ wB ∧ p.snd.length ≤ mB) :
    (encMaskEntry e).length ≤ 2 * wB + mB + 2 := by
  cases e with
  | none => simp
  | some p =>
    obtain ⟨hw, hm⟩ := h p rfl
    simp only [encMaskEntry, Turing.MultiTapeTM.encOption_some, List.length_cons,
      Turing.MultiTapeTM.length_encPair, Turing.MultiTapeTM.encNat_apply,
      Turing.MultiTapeTM.encBits_apply]
    rw [Nat.size_eq_bits_len]; omega

private lemma length_encMaskCell_le {cell : MaskCell} {wB mB : ℕ}
    (h1 : ∀ p, cell.fst = some p → p.fst.size ≤ wB ∧ p.snd.length ≤ mB)
    (h2 : ∀ p, cell.snd = some p → p.fst.size ≤ wB ∧ p.snd.length ≤ mB) :
    (encMaskCell cell).length ≤ 6 * wB + 3 * mB + 7 := by
  have he1 := length_encMaskEntry_le h1; have he2 := length_encMaskEntry_le h2
  simp only [encMaskCell, Turing.MultiTapeTM.length_encPair]; omega

private def winU (x : WinIn) : ℕ :=
  windowBucketStep x.fst.fst.fst.length x.fst.snd.fst x.fst.snd.snd

@[local fun_prop]
private lemma winU_mt {α : Type} {enc : α ↪ List Bool} {f : α → WinIn}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encWinIn) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ winU (f a)) enc encNat := by
  have h : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ let q := bsub (f a).fst.snd.snd (f a).fst.snd.fst
        let d := bdiv q (u2b ((f a).fst.fst.fst.length + 1))
        if ble 1 d then d else 1) enc encNat := by polytime
  exact h.of_enc_eq fun a ↦ congrArg encNat (by
    dsimp only [winU, bsub, bdiv, u2b, ble]; rw [windowBucketStep_def]
    set d := ((f a).fst.snd.snd - (f a).fst.snd.fst) / ((f a).fst.fst.fst.length + 1)
    by_cases h1 : 1 ≤ d
    · simp [h1]
    · simp [h1, show d ≤ 1 by omega])

private def winB (x : WinIn) : ℕ :=
  bminU (2 * (x.fst.fst.fst.length + 1) * (x.snd.snd + 1)) (bdiv x.fst.snd.snd (winU x))

@[local fun_prop]
private lemma winB_mt {α : Type} {enc : α ↪ List Bool} {f : α → WinIn}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encWinIn) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ winB (f a)) enc encUnary := by
  polytime [winB]

private def winQ (x : WinIn) (pass : ℕ) : ℕ :=
  passQMax x.fst.fst.fst.length x.snd.fst pass

@[local fun_prop]
private lemma winQ_mt {α : Type} {enc : α ↪ List Bool} {f : α → WinIn} {p : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encWinIn)
    (hp : Turing.MultiTapeTM.ComputableInPolyTime p enc encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ winQ (f a) (p a)) enc encUnary := by
  have h : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ if ult (p a) (f a).fst.fst.fst.length then
        (f a).fst.fst.fst.length * ((f a).snd.fst * (f a).fst.fst.fst.length) else 0)
      enc encUnary := by polytime
  exact h.of_enc_eq fun a ↦ congrArg encUnary (by
    dsimp only [winQ, ult]; rw [passQMax_def]; by_cases hlt : p a < (f a).fst.fst.fst.length <;>
      simp [hlt])

private def mapEntryAdd (wr r : ℕ) (e : MaskEntry) : MaskEntry :=
  e.map fun p ↦ (p.fst + wr, maskSetTrue p.snd r)

@[local fun_prop]
private lemma mapEntryAdd_mt {α : Type} {enc : α ↪ List Bool}
    {wr r : α → ℕ} {e : α → MaskEntry}
    (hwr : Turing.MultiTapeTM.ComputableInPolyTime wr enc encNat)
    (hr : Turing.MultiTapeTM.ComputableInPolyTime r enc encUnary)
    (he : Turing.MultiTapeTM.ComputableInPolyTime e enc encMaskEntry) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ mapEntryAdd (wr a) (r a) (e a))
      enc encMaskEntry := by
  unfold mapEntryAdd
  exact Turing.MultiTapeTM.ComputableInPolyTime.optionMapWithInput he (by polytime)

private def winDPInit (x : WinIn) (pass : ℕ) : List MaskCell :=
  let z : MaskEntry := some (0, List.replicate x.fst.fst.fst.length false)
  (z, z) :: List.replicate ((winB x + 1) * (winQ x pass + 1) - 1) (none, none)

private def winDPCellStep (x : WinIn) (pass : ℕ) (prev : List MaskCell) (r idx : ℕ) : MaskCell :=
  let ws := x.fst.fst.fst; let vs := x.fst.fst.snd
  let n := ws.length; let wr := getNat ws r; let vr := getNat vs r; let vp := getNat vs pass
  let B := winB x; let Q := winQ x pass
  let bj := bminU (B + 1) (bdiv wr (winU x))
  let qj := bminU (Q + 1) (if ult pass n then bdiv (vr * u2b (x.snd.fst * n)) vp else 0)
  let b := idx / (Q + 1); let q := idx % (Q + 1)
  let skip := getCell prev idx
  if band (ule bj b) (ule qj q) then
    let fr := getCell prev ((b - bj) * (Q + 1) + (q - qj))
    (pickEntryOpt true skip.fst (mapEntryAdd wr r fr.fst),
     pickEntryOpt false skip.snd (mapEntryAdd wr r fr.snd))
  else skip

private def winDPLayer (x : WinIn) (pass : ℕ) (prev : List MaskCell) (r : ℕ) : List MaskCell :=
  let ws := x.fst.fst.fst; let vs := x.fst.fst.snd; let c := x.fst.snd.snd
  let n := ws.length; let wr := getNat ws r; let vr := getNat vs r; let vp := getNat vs pass
  let elig := if ult pass n then
    band (band (bnot (ueq r pass)) (ble wr c)) (ble vr vp)
  else ble wr c
  if elig then
    (List.range ((winB x + 1) * (winQ x pass + 1))).map (winDPCellStep x pass prev r)
  else prev

private def winDPTbl (x : WinIn) (pass : ℕ) : List MaskCell :=
  (List.range x.fst.fst.fst.length).foldl (winDPLayer x pass) (winDPInit x pass)

private lemma winDPTbl_mt_and_inv :
    Turing.MultiTapeTM.ComputableInPolyTime (fun p : WinIn × ℕ ↦ winDPTbl p.fst p.snd)
      (encPair encWinIn encUnary) (encList encMaskCell) ∧
    ∀ p : WinIn × ℕ, ∀ cell ∈ winDPTbl p.fst p.snd,
      (∀ e, cell.fst = some e → e.snd.length = p.fst.fst.fst.fst.length) ∧
      (∀ e, cell.snd = some e → e.snd.length = p.fst.fst.fst.fst.length) := by
  have hcell : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (((WinIn × ℕ) × List MaskCell) × ℕ) × ℕ ↦
        winDPCellStep q.fst.fst.fst.fst q.fst.fst.fst.snd q.fst.fst.snd q.fst.snd q.snd)
      (encPair (encPair (encPair (encPair encWinIn encUnary) (encList encMaskCell)) encUnary)
        encUnary) encMaskCell := by
    polytime [winDPCellStep]
  have hmap : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ((WinIn × ℕ) × List MaskCell) × ℕ ↦
        (List.range ((winB q.fst.fst.fst + 1) * (winQ q.fst.fst.fst q.fst.fst.snd + 1))).map
          (winDPCellStep q.fst.fst.fst q.fst.fst.snd q.fst.snd q.snd))
      (encPair (encPair (encPair encWinIn encUnary) (encList encMaskCell)) encUnary)
      (encList encMaskCell) :=
    Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput
      (Turing.MultiTapeTM.ComputableInPolyTime.range.comp (by polytime)) hcell
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ((WinIn × ℕ) × List MaskCell) × ℕ ↦ winDPLayer q.fst.fst.fst q.fst.fst.snd
        q.fst.snd q.snd)
      (encPair (encPair (encPair encWinIn encUnary) (encList encMaskCell)) encUnary)
      (encList encMaskCell) := by
    unfold winDPLayer
    exact Turing.MultiTapeTM.ComputableInPolyTime.ite (by polytime) hmap (by polytime)
  let inv (p : WinIn × ℕ) (consumed : List ℕ) (tbl : List MaskCell) : Prop :=
    tbl.length = (winB p.fst + 1) * (winQ p.fst p.snd + 1) ∧
    ∀ cell ∈ tbl,
      (∀ e, cell.fst = some e →
        e.fst ≤ consumed.length * p.fst.fst.snd.snd ∧ e.snd.length = p.fst.fst.fst.fst.length) ∧
      (∀ e, cell.snd = some e →
        e.fst ≤ consumed.length * p.fst.fst.snd.snd ∧ e.snd.length = p.fst.fst.fst.fst.length)
  let sz (p : WinIn × ℕ) : ℕ :=
    ((winB p.fst + 1) * (winQ p.fst p.snd + 1)) *
      (2 * (6 * (p.fst.fst.fst.fst.length + p.fst.fst.snd.snd.size) +
        3 * p.fst.fst.fst.fst.length + 7) + 1)
  have hsz : Turing.MultiTapeTM.ComputableInPolyTime sz (encPair encWinIn encUnary) encUnary := by
    polytime [sz]
  have hspec := Turing.MultiTapeTM.ComputableInPolyTime.foldlWith_spec
    (par := id) (list := fun p : WinIn × ℕ ↦ List.range p.fst.fst.fst.fst.length)
    (init := fun p : WinIn × ℕ ↦ winDPInit p.fst p.snd)
    (step := fun p tbl r ↦ winDPLayer p.fst p.snd tbl r)
    .id' (by polytime) (by polytime [winDPInit]) hstep inv
    (fun p ↦ ⟨by
        have hpos : 1 ≤ (winB p.fst + 1) * (winQ p.fst p.snd + 1) :=
          Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        simp only [winDPInit, List.length_cons, List.length_replicate]; omega,
      fun cell hmem ↦ by
        simp only [winDPInit, List.mem_cons, List.mem_replicate] at hmem
        rcases hmem with rfl | ⟨_, rfl⟩
        · exact ⟨fun _ he ↦ by cases he; simp, fun _ he ↦ by cases he; simp⟩
        · exact ⟨fun _ he ↦ by simp at he, fun _ he ↦ by simp at he⟩⟩)
    (fun p consumed tbl r _ hinv ↦ by
      obtain ⟨hlen, hall⟩ := hinv
      dsimp only [id_eq, winDPLayer]
      by_cases hel : (if ult p.snd p.fst.fst.fst.fst.length then
          band (band (bnot (ueq r p.snd)) (ble (getNat p.fst.fst.fst.fst r) p.fst.fst.snd.snd))
            (ble (getNat p.fst.fst.fst.snd r) (getNat p.fst.fst.fst.snd p.snd))
        else ble (getNat p.fst.fst.fst.fst r) p.fst.fst.snd.snd) = true
      · have hwr : getNat p.fst.fst.fst.fst r ≤ p.fst.fst.snd.snd := by
          by_cases hp : p.snd < p.fst.fst.fst.fst.length
          · simp only [ult, band, bnot, ueq, ble, hp, decide_true, ↓reduceIte, Bool.and_eq_true,
              decide_eq_true_eq] at hel
            exact hel.left.right
          · simpa [ult, ble, hp] using hel
        have hget : ∀ k, (∀ e, (getCell tbl k).fst = some e →
              e.fst ≤ consumed.length * p.fst.fst.snd.snd ∧
              e.snd.length = p.fst.fst.fst.fst.length) ∧
            (∀ e, (getCell tbl k).snd = some e →
              e.fst ≤ consumed.length * p.fst.fst.snd.snd ∧
              e.snd.length = p.fst.fst.fst.fst.length) := fun k ↦ by
          dsimp only [getCell]
          by_cases hk : k < tbl.length
          · rw [List.getD_eq_getElem _ _ hk]; exact hall _ (List.getElem_mem hk)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
            exact ⟨fun _ he ↦ by simp at he, fun _ he ↦ by simp at he⟩
        have hpick : ∀ (isMin : Bool) (a b : MaskEntry),
            (∀ e, a = some e → e.fst ≤ consumed.length * p.fst.fst.snd.snd ∧
              e.snd.length = p.fst.fst.fst.fst.length) →
            (∀ e, b = some e → e.fst ≤ consumed.length * p.fst.fst.snd.snd ∧
              e.snd.length = p.fst.fst.fst.fst.length) →
            ∀ e, pickEntryOpt isMin a (mapEntryAdd (getNat p.fst.fst.fst.fst r) r b) = some e →
              e.fst ≤ (consumed ++ [r]).length * p.fst.fst.snd.snd ∧
              e.snd.length = p.fst.fst.fst.fst.length := fun isMin a b ha hb e he ↦ by
          have hmem : a = some e ∨ mapEntryAdd (getNat p.fst.fst.fst.fst r) r b = some e := by
            cases a <;> cases b <;> cases isMin <;>
              simp only [pickEntryOpt_def, mapEntryAdd, Option.map_none, Option.map_some,
                Bool.false_eq_true, ↓reduceIte] at he
            all_goals try exact Or.inr he
            all_goals try exact Or.inl he
            all_goals split_ifs at he <;> [exact Or.inr he; exact Or.inl he]
          rcases hmem with hae | hbe
          · obtain ⟨h1, h2⟩ := ha e hae
            refine ⟨h1.trans (Nat.mul_le_mul_right _ (by simp)), h2⟩
          · obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hbe
            obtain ⟨h1, h2⟩ := hb q hq
            cases hqe
            refine ⟨?_, by rw [length_maskSetTrue, h2]⟩
            simp only [List.length_append, List.length_singleton, Nat.add_mul, one_mul]; omega
        rw [hel]; simp only [↓reduceIte]
        refine ⟨by simp, fun cell hmem ↦ ?_⟩
        obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hmem
        dsimp only [winDPCellStep]
        by_cases hcond : band (ule (bminU (winB p.fst + 1)
              (bdiv (getNat p.fst.fst.fst.fst r) (winU p.fst)))
            (idx / (winQ p.fst p.snd + 1)))
          (ule (bminU (winQ p.fst p.snd + 1)
              (if ult p.snd p.fst.fst.fst.fst.length then
                bdiv (getNat p.fst.fst.fst.snd r *
                  u2b (p.fst.snd.fst * p.fst.fst.fst.fst.length)) (getNat p.fst.fst.fst.snd p.snd)
              else 0))
            (idx % (winQ p.fst p.snd + 1))) = true
        · rw [ite_eq_left hcond]
          exact ⟨hpick true _ _ (hget idx).left (hget _).left,
            hpick false _ _ (hget idx).right (hget _).right⟩
        · rw [ite_eq_right hcond]
          exact ⟨fun e he ↦ ⟨((hget idx).left e he).left.trans (Nat.mul_le_mul_right _ (by simp)),
              ((hget idx).left e he).right⟩,
            fun e he ↦ ⟨((hget idx).right e he).left.trans (Nat.mul_le_mul_right _ (by simp)),
              ((hget idx).right e he).right⟩⟩
      · rw [ite_eq_right hel]
        exact ⟨hlen, fun cell hc ↦
          ⟨fun e he ↦ ⟨((hall cell hc).left e he).left.trans (Nat.mul_le_mul_right _ (by simp)),
              ((hall cell hc).left e he).right⟩,
           fun e he ↦ ⟨((hall cell hc).right e he).left.trans (Nat.mul_le_mul_right _ (by simp)),
              ((hall cell hc).right e he).right⟩⟩⟩)
    hsz.polyBounded
    (fun p consumed tbl hpref hinv ↦ by
      obtain ⟨hlen, hall⟩ := hinv
      have hcl : consumed.length ≤ p.fst.fst.fst.fst.length := by
        simpa using hpref.length_le
      have hbd : ∀ cell ∈ tbl, (encMaskCell cell).length ≤
          6 * (p.fst.fst.fst.fst.length + p.fst.fst.snd.snd.size) +
            3 * p.fst.fst.fst.fst.length + 7 := fun cell hc ↦ by
        have hszE : ∀ n c x : ℕ, x ≤ n * c → x.size ≤ n + c.size := fun n c x hx ↦
          (Nat.size_le_size hx).trans ((Nat.size_mul_le n c).trans
            (Nat.add_le_add_right (Nat.size_le.mpr Nat.lt_two_pow_self) _))
        exact length_encMaskCell_le
          (fun e he ↦ ⟨hszE _ _ _ (((hall cell hc).left e he).left.trans
              (Nat.mul_le_mul_right _ hcl)), (((hall cell hc).left e he).right).le⟩)
          (fun e he ↦ ⟨hszE _ _ _ (((hall cell hc).right e he).left.trans
              (Nat.mul_le_mul_right _ hcl)), (((hall cell hc).right e he).right).le⟩)
      exact (Turing.MultiTapeTM.length_encList_le encMaskCell tbl hbd).trans (by
        rw [hlen]))
  exact ⟨hspec.left, fun p cell hc ↦
    ⟨fun e he ↦ ((hspec.right p).right cell hc).left e he |>.right,
     fun e he ↦ ((hspec.right p).right cell hc).right e he |>.right⟩⟩

@[local fun_prop]
private lemma winDPTbl_mt {α : Type} {enc : α ↪ List Bool} {f : α → WinIn} {p : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encWinIn)
    (hp : Turing.MultiTapeTM.ComputableInPolyTime p enc encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ winDPTbl (f a) (p a))
      enc (encList encMaskCell) :=
  winDPTbl_mt_and_inv.left.comp (hf.prod hp)

private def winPassCand (x : WinIn) (pass : ℕ) (tbl : List MaskCell) (k : ℕ) : MaskEntry :=
  let ws := x.fst.fst.fst; let vs := x.fst.fst.snd
  let L := x.fst.snd.fst; let c := x.fst.snd.snd; let n := ws.length
  let cell := getCell tbl (k / 2)
  let ent := if ueq (k % 2) 0 then cell.fst else cell.snd
  ent.elim none fun e ↦
    let candW := e.fst + if ult pass n then getNat ws pass else 0
    let candM := if ult pass n then maskSetTrue e.snd pass else e.snd
    if band (ble L candW) (ble candW c) then some (maskSum vs candM, candM) else none

@[local fun_prop]
private lemma winPassCand_mt {α : Type} {enc : α ↪ List Bool}
    {x : α → WinIn} {pass : α → ℕ} {tbl : α → List MaskCell} {k : α → ℕ}
    (hx : Turing.MultiTapeTM.ComputableInPolyTime x enc encWinIn)
    (hp : Turing.MultiTapeTM.ComputableInPolyTime pass enc encUnary)
    (ht : Turing.MultiTapeTM.ComputableInPolyTime tbl enc (encList encMaskCell))
    (hk : Turing.MultiTapeTM.ComputableInPolyTime k enc encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ winPassCand (x a) (pass a) (tbl a) (k a))
      enc encMaskEntry := by
  unfold winPassCand
  exact Turing.MultiTapeTM.ComputableInPolyTime.optionElimWithInput (by polytime) (by polytime)
    (by polytime)

private def winPassBest (x : WinIn) (pass : ℕ) : MaskEntry :=
  let tbl := winDPTbl x pass
  (List.range (2 * ((winB x + 1) * (winQ x pass + 1)))).foldl
    (fun acc k ↦ pickEntryOpt false acc (winPassCand x pass tbl k)) none

private lemma pickEntryOpt_mem_or (isMin : Bool) {a b : MaskEntry} {e : ℕ × List Bool}
    (h : pickEntryOpt isMin a b = some e) : a = some e ∨ b = some e := by
  cases a <;> cases b <;> cases isMin <;>
    simp only [pickEntryOpt_def, Bool.false_eq_true, ↓reduceIte] at h
  all_goals try exact Or.inr h
  all_goals try exact Or.inl h
  all_goals split_ifs at h <;> [exact Or.inr h; exact Or.inl h]

private lemma winPassBest_mt_and_inv :
    Turing.MultiTapeTM.ComputableInPolyTime (fun p : WinIn × ℕ ↦ winPassBest p.fst p.snd)
      (encPair encWinIn encUnary) encMaskEntry ∧
    ∀ p : WinIn × ℕ, ∀ e, winPassBest p.fst p.snd = some e →
      e.fst ≤ p.fst.fst.fst.snd.sum ∧ e.snd.length = p.fst.fst.fst.fst.length := by
  have hcand : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (((WinIn × ℕ) × List MaskCell) × MaskEntry) × ℕ ↦
        pickEntryOpt false q.fst.snd (winPassCand q.fst.fst.fst.fst q.fst.fst.fst.snd
          q.fst.fst.snd q.snd))
      (encPair (encPair (encPair (encPair encWinIn encUnary) (encList encMaskCell)) encMaskEntry)
        encUnary) encMaskEntry := by
    polytime
  let inv (p : WinIn × ℕ) (_ : List ℕ) (acc : MaskEntry) : Prop :=
    ∀ e, acc = some e → e.fst ≤ p.fst.fst.fst.snd.sum ∧ e.snd.length = p.fst.fst.fst.fst.length
  let sz (p : WinIn × ℕ) : ℕ :=
    2 * p.fst.fst.fst.snd.sum.size + p.fst.fst.fst.fst.length + 2
  have hsz : Turing.MultiTapeTM.ComputableInPolyTime sz (encPair encWinIn encUnary) encUnary := by
    polytime [sz]
  have hspec := Turing.MultiTapeTM.ComputableInPolyTime.foldlWith_spec
    (par := fun p : WinIn × ℕ ↦ (p, winDPTbl p.fst p.snd))
    (list := fun p : WinIn × ℕ ↦ List.range (2 * ((winB p.fst + 1) * (winQ p.fst p.snd + 1))))
    (init := fun _ : WinIn × ℕ ↦ (none : MaskEntry))
    (step := fun pt acc k ↦ pickEntryOpt false acc (winPassCand pt.fst.fst pt.fst.snd pt.snd k))
    (by polytime) (by polytime) (by polytime) hcand inv
    (fun _ _ h ↦ by cases h)
    (fun p _ acc k _ hinv e he ↦ by
      rcases pickEntryOpt_mem_or false he with ha | hc
      · exact hinv e ha
      · dsimp only [winPassCand, getCell] at hc
        set cell := (winDPTbl p.fst p.snd).getD (k / 2) (none, none)
        have hcellLen : ∀ ent, (if ueq (k % 2) 0 then cell.fst else cell.snd) = some ent →
            ent.snd.length = p.fst.fst.fst.fst.length := fun ent hent ↦ by
          by_cases hk : k / 2 < (winDPTbl p.fst p.snd).length
          · have hmem : cell ∈ winDPTbl p.fst p.snd := by
              dsimp only [cell]; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
            split_ifs at hent
            · exact (winDPTbl_mt_and_inv.right p cell hmem).left ent hent
            · exact (winDPTbl_mt_and_inv.right p cell hmem).right ent hent
          · have hdef : cell = (none, none) :=
              List.getD_eq_default _ _ (Nat.le_of_not_lt hk)
            rw [hdef] at hent; simp at hent
        cases hent : (if ueq (k % 2) 0 then cell.fst else cell.snd) with
        | none => rw [hent] at hc; simp at hc
        | some ent =>
          rw [hent] at hc; dsimp only [Option.elim_some] at hc
          set candW := ent.fst + if ult p.snd p.fst.fst.fst.fst.length then
            getNat p.fst.fst.fst.fst p.snd else 0
          set candM := if ult p.snd p.fst.fst.fst.fst.length then maskSetTrue ent.snd p.snd
            else ent.snd
          by_cases hfeas : band (ble p.fst.fst.snd.fst candW) (ble candW p.fst.fst.snd.snd) = true
          · rw [ite_eq_left hfeas] at hc; cases hc
            refine ⟨maskSum_le_sum _ _, ?_⟩
            have hlen := hcellLen ent hent
            dsimp only [candM]; split_ifs <;> simp [length_maskSetTrue, hlen]
          · rw [ite_eq_right hfeas] at hc; cases hc)
    hsz.polyBounded
    (fun p _ acc _ hinv ↦ length_encMaskEntry_le fun e he ↦
      ⟨Nat.size_le_size (hinv e he).left, (hinv e he).right.le⟩)
  exact hspec

private def winApproxStep (x : WinIn) (acc : MaskEntry) (pass : ℕ) : MaskEntry :=
  let ws := x.fst.fst.fst; let vs := x.fst.fst.snd; let c := x.fst.snd.snd; let n := ws.length
  let valid := bor (bnot (ult pass n))
    (band (ble (getNat ws pass) c) (blt 0 (getNat vs pass)))
  if valid then pickEntryOpt false acc (winPassBest x pass) else acc

private def winApproxLoopMask (x : WinIn) : MaskEntry :=
  (List.range (x.fst.fst.fst.length + 1)).foldl (winApproxStep x) none

private def winApproxMask (x : WinIn) : Option (List Bool) :=
  if band (band (ueq x.fst.fst.fst.length x.fst.fst.snd.length) (ule 1 x.snd.fst))
      (ble x.fst.snd.fst x.fst.snd.snd) then
    (winApproxLoopMask x).map Prod.snd
  else none

private lemma winApproxMask_mt :
    Turing.MultiTapeTM.ComputableInPolyTime winApproxMask encWinIn (encOption encBits) := by
  have harg : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (WinIn × MaskEntry) × ℕ ↦ (q.fst.fst, q.snd))
      (encPair (encPair encWinIn encMaskEntry) encUnary) (encPair encWinIn encUnary) := by
    polytime
  have hpb : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (WinIn × MaskEntry) × ℕ ↦ winPassBest q.fst.fst q.snd)
      (encPair (encPair encWinIn encMaskEntry) encUnary) encMaskEntry :=
    (winPassBest_mt_and_inv.left.comp harg).of_enc_eq fun _ ↦ rfl
  have hacc : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (WinIn × MaskEntry) × ℕ ↦ q.fst.snd)
      (encPair (encPair encWinIn encMaskEntry) encUnary) encMaskEntry := by polytime
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (WinIn × MaskEntry) × ℕ ↦ winApproxStep q.fst.fst q.fst.snd q.snd)
      (encPair (encPair encWinIn encMaskEntry) encUnary) encMaskEntry := by
    unfold winApproxStep
    exact Turing.MultiTapeTM.ComputableInPolyTime.ite (by polytime)
      ((pickEntryOpt_mt_base false).comp (hacc.prod hpb))
      (by polytime)
  let inv (x : WinIn) (_ : List ℕ) (acc : MaskEntry) : Prop :=
    ∀ e, acc = some e → e.fst ≤ x.fst.fst.snd.sum ∧ e.snd.length = x.fst.fst.fst.length
  let sz (x : WinIn) : ℕ := 2 * x.fst.fst.snd.sum.size + x.fst.fst.fst.length + 2
  have hsz : Turing.MultiTapeTM.ComputableInPolyTime sz encWinIn encUnary := by polytime [sz]
  have hloop0 := (Turing.MultiTapeTM.ComputableInPolyTime.foldlWith_spec
      (par := id) (list := fun x : WinIn ↦ List.range (x.fst.fst.fst.length + 1))
      (init := fun _ : WinIn ↦ (none : MaskEntry))
      (step := winApproxStep)
      .id' (by polytime) (by polytime) hstep inv
      (fun _ _ h ↦ by cases h)
      (fun x _ acc pass _ hinv e he ↦ by
        dsimp only [id_eq, winApproxStep] at he; split_ifs at he
        · rcases pickEntryOpt_mem_or false he with ha | hp
          · exact hinv e ha
          · exact winPassBest_mt_and_inv.right (x, pass) e hp
        · exact hinv e he)
      hsz.polyBounded
      (fun x _ acc _ hinv ↦ length_encMaskEntry_le fun e he ↦
        ⟨Nat.size_le_size (hinv e he).left, (hinv e he).right.le⟩)).left
  have hloop : Turing.MultiTapeTM.ComputableInPolyTime winApproxLoopMask encWinIn encMaskEntry :=
    hloop0.of_enc_eq fun x ↦ by dsimp only [winApproxLoopMask, id_eq]
  unfold winApproxMask
  exact Turing.MultiTapeTM.ComputableInPolyTime.ite (by polytime)
    (Turing.MultiTapeTM.ComputableInPolyTime.optionMapWithInput hloop (by polytime))
    (by polytime)

private lemma winApproxMask_eq_windowKnapsackApproxList (x : WinIn) :
    winApproxMask x =
      windowKnapsackApproxList x.fst.fst.fst x.fst.fst.snd x.fst.snd.fst x.fst.snd.snd
        x.snd.fst x.snd.snd := by
  rcases x with ⟨⟨⟨ws, vs⟩, L, c⟩, kInv, R⟩
  dsimp only [winApproxMask]; rw [windowKnapsackApproxList_def]
  by_cases hlen : ws.length = vs.length
  · rw [dite_eq_left hlen, windowKnapsackApproxCapped_def]
    by_cases hbad : kInv = 0 ∨ c < L
    · have hf : ¬ (band (band (ueq ws.length vs.length) (ule 1 kInv)) (ble L c) = true) := by
        simp only [band, ueq, ule, ble, Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [ite_eq_right hf, ite_eq_left hbad]; rfl
    · have ht : band (band (ueq ws.length vs.length) (ule 1 kInv)) (ble L c) = true := by
        simp only [band, ueq, ule, ble, hlen, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨trivial, by omega⟩, by omega⟩
      rw [ite_eq_left ht, ite_eq_right hbad]
      let x : WinIn := (((ws, vs), L, c), kInv, R)
      let n := ws.length
      let w : Fin n → ℕ := fun i ↦ ws[i]
      let v : Fin n → ℕ := fun i ↦ vs[i.val]'(hlen ▸ i.isLt)
      have hB : winB x = min (c / windowBucketStep n L c) (2 * (n + 1) * (R + 1)) := by
        dsimp only [winB, bminU, bdiv, winU, x, n]; exact min_comm _ _
      have hgetW : ∀ {r : ℕ} (hr : r < n), ws.getD r 0 = w ⟨r, hr⟩ := fun hr ↦
        List.getD_eq_getElem _ _ hr
      have hgetV : ∀ {r : ℕ} (hr : r < n), vs.getD r 0 = v ⟨r, hr⟩ := fun hr ↦
        List.getD_eq_getElem _ _ (hlen ▸ hr)
      have hdp : ∀ pass r, r ≤ n →
          ((List.range n).take r).foldl (winDPLayer x pass) (winDPInit x pass) =
            (windowDPTableAux w v c (windowBucketStep n L c) kInv (winB x) (passQMax n kInv pass)
              pass r).map (mapCellMask n) := by
        intro pass r; induction r with
        | zero =>
          intro _; rw [List.take_zero, List.foldl_nil, windowDPTableAux_zero]
          have hfin0 : finsetToMask n (∅ : Finset (Fin n)) = List.replicate n false :=
            List.ext_getElem (by simp) fun j hj _ ↦ by
              rw [length_finsetToMask] at hj; simp [finsetToMask_def]
          simp [winDPInit, winQ, mapCellMask, mapEntryMask, hfin0, x, n]
        | succ r ih =>
          intro hr; have hrn : r < n := hr
          rw [List.take_succ_eq_append_getElem (by simpa using hrn), List.foldl_append,
            List.foldl_cons, List.foldl_nil, List.getElem_range, ih (Nat.le_of_lt hrn),
            windowDPTableAux_succ_of_lt _ _ _ _ _ _ _ _ hrn, windowDPLayer_def]
          dsimp only [winDPLayer, x]
          have helig : (if ult pass ws.length then
                band (band (bnot (ueq r pass)) (ble (getNat ws r) c))
                  (ble (getNat vs r) (getNat vs pass))
              else ble (getNat ws r) c) =
              passEligible w v c pass ⟨r, hrn⟩ := by
            rw [passEligible_def]
            by_cases hp : pass < n
            · have hpt : ult pass ws.length = true := by simp [ult, hp, n]
              rw [ite_eq_left hpt, dite_eq_left hp]
              simp only [band, bnot, ueq, ble, getNat, hgetW hrn, hgetV hrn, hgetV hp]
              by_cases h1 : r = pass <;> by_cases h2 : w ⟨r, hrn⟩ ≤ c <;>
                by_cases h3 : v ⟨r, hrn⟩ ≤ v ⟨pass, hp⟩ <;> simp [h1, h2, h3]
            · have hpf : ¬ (ult pass ws.length = true) := by simp [ult, hp, n]
              rw [ite_eq_right hpf, dite_eq_right hp]
              simp only [ble, getNat, hgetW hrn]
          rw [helig]; cases hpe : passEligible w v c pass ⟨r, hrn⟩
          · simp
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_map]
            refine List.map_congr_left fun idx hidx ↦ ?_
            have hidxLt := List.mem_range.mp hidx
            set B := winB x; set Q := passQMax n kInv pass
            have hQ : winQ x pass = Q := rfl
            rw [hQ] at hidxLt
            have hbB : idx / (Q + 1) ≤ B :=
              Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (Nat.succ_pos Q)).mpr
                (by simpa [Nat.mul_comm] using hidxLt))
            have hqQ : idx % (Q + 1) ≤ Q := Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos Q))
            have hbj_raw : bdiv (getNat ws r) (winU x) =
                w ⟨r, hrn⟩ / windowBucketStep n L c := by
              dsimp only [bdiv, getNat, winU, x]; rw [hgetW hrn]
            have hqj_raw : (if ult pass ws.length then
                  bdiv (getNat vs r * u2b (kInv * ws.length)) (getNat vs pass) else 0) =
                passScaledV v kInv pass ⟨r, hrn⟩ := by
              rw [passScaledV_def]; by_cases hp : pass < n
              · have hpt : ult pass ws.length = true := by simp [ult, hp, n]
                rw [ite_eq_left hpt, dite_eq_left hp]
                dsimp only [bdiv, getNat, u2b]; rw [hgetV hrn, hgetV hp]
              · have hpf : ¬ (ult pass ws.length = true) := by simp [ult, hp, n]
                rw [ite_eq_right hpf, dite_eq_right hp]
            have hgetM : ∀ (tbl : List (BucketCell n)) (k : ℕ),
                getCell (tbl.map (mapCellMask n)) k =
                  mapCellMask n (tbl.getD k (none, none)) := fun tbl k ↦ by
              dsimp only [getCell]
              by_cases hk : k < tbl.length
              · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
                  List.getD_eq_getElem _ _ hk]
              · rw [List.getD_eq_default _ _ (by rw [List.length_map]; exact Nat.le_of_not_lt hk),
                  List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; rfl
            dsimp only [Function.comp_apply, winDPCellStep]
            by_cases hle : w ⟨r, hrn⟩ / windowBucketStep n L c ≤ idx / (Q + 1) ∧
                passScaledV v kInv pass ⟨r, hrn⟩ ≤ idx % (Q + 1)
            · have hmb : bminU (B + 1) (bdiv (getNat ws r) (winU x)) =
                  w ⟨r, hrn⟩ / windowBucketStep n L c := by
                rw [hbj_raw]; exact min_eq_right (by omega)
              have hmq : bminU (Q + 1) (if ult pass ws.length then
                    bdiv (getNat vs r * u2b (kInv * ws.length)) (getNat vs pass) else 0) =
                  passScaledV v kInv pass ⟨r, hrn⟩ := by
                rw [hqj_raw]; exact min_eq_right (by omega)
              have hct : band (ule (bminU (B + 1) (bdiv (getNat ws r) (winU x)))
                    (idx / (winQ x pass + 1)))
                  (ule (bminU (winQ x pass + 1) (if ult pass ws.length then
                      bdiv (getNat vs r * u2b (kInv * ws.length)) (getNat vs pass) else 0))
                    (idx % (winQ x pass + 1))) = true := by
                rw [hQ, hmb, hmq]; simp [band, ule, hle]
              rw [ite_eq_left hct, ite_eq_left hle, hQ, hmb, hmq, hgetM, hgetM]
              simp only [getNat, hgetW hrn, mapCellMask, mapEntryAdd, Prod.mk.injEq]
              have hmapAdd : ∀ e : Option (ℕ × Finset (Fin n)),
                  Option.map (fun p ↦ (p.fst + w ⟨r, hrn⟩, maskSetTrue p.snd r))
                      (mapEntryMask n e) =
                    mapEntryMask n (e.map fun p ↦ (p.fst + w ⟨r, hrn⟩, insert ⟨r, hrn⟩ p.snd)) := by
                rintro (_ | p)
                · rfl
                · exact congrArg some (Prod.ext rfl (maskSetTrue_finsetToMask p.snd ⟨r, hrn⟩))
              constructor <;> rw [← pickEntryOpt_mapEntryMask, hmapAdd]
            · have hcf : ¬ (band (ule (bminU (B + 1) (bdiv (getNat ws r) (winU x)))
                    (idx / (winQ x pass + 1)))
                  (ule (bminU (winQ x pass + 1) (if ult pass ws.length then
                      bdiv (getNat vs r * u2b (kInv * ws.length)) (getNat vs pass) else 0))
                    (idx % (winQ x pass + 1))) = true) := by
                simp only [band, ule, bminU, hQ, hbj_raw, hqj_raw, Bool.and_eq_true,
                  decide_eq_true_eq]; omega
              rw [ite_eq_right hcf, ite_eq_right hle, hgetM]
      have hpass : ∀ pass, winPassBest x pass =
          mapEntryMask n (windowPassBest w v L c kInv (winB x) pass) := fun pass ↦ by
        dsimp only [winPassBest]; rw [windowPassBest_def]
        have htbl : winDPTbl x pass =
            (windowDPTableAux w v c (windowBucketStep n L c) kInv (winB x) (passQMax n kInv pass)
              pass n).map (mapCellMask n) := by
          simpa [winDPTbl] using hdp pass n le_rfl
        rw [htbl]; dsimp only [winQ]
        set tbl := windowDPTableAux w v c (windowBucketStep n L c) kInv (winB x)
          (passQMax n kInv pass) pass n
        have hx1 : x.fst.fst.fst.length = n := rfl
        have hx2 : x.snd.fst = kInv := rfl
        rw [hx1, hx2]
        refine foldl_pickEntry_foldBest _ _ _ fun k _ ↦ ?_
        dsimp only [winPassCand, getCell, getNat]
        have hgetM : (tbl.map (mapCellMask n)).getD (k / 2) (none, none) =
            mapCellMask n (tbl.getD (k / 2) (none, none)) := by
          by_cases hk : k / 2 < tbl.length
          · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
              List.getD_eq_getElem _ _ hk]
          · rw [List.getD_eq_default _ _ (by rw [List.length_map]; exact Nat.le_of_not_lt hk),
              List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; rfl
        rw [hgetM]
        have hent : (if ueq (k % 2) 0 = true then
              (mapCellMask n (tbl.getD (k / 2) (none, none))).fst
            else (mapCellMask n (tbl.getD (k / 2) (none, none))).snd) =
            mapEntryMask n (getEntry (decide (k % 2 = 0))
              (tbl.getD (k / 2) (none, none))) := by
          rw [getEntry_def]
          by_cases hk2 : k % 2 = 0 <;> simp [ueq, hk2, mapCellMask]
        rw [hent]
        cases getEntry (decide (k % 2 = 0)) (tbl.getD (k / 2) (none, none)) with
        | none => rfl
        | some q =>
          simp only [mapEntryMask, Option.map_some, Option.elim_some]
          have hcw : q.fst + (if ult pass ws.length then ws.getD pass 0 else 0) =
              q.fst + if h : pass < n then w ⟨pass, h⟩ else 0 := by
            by_cases hp : pass < n <;> simp [ult, hp, n, w]
          have hcm : (if ult pass ws.length then
                maskSetTrue (finsetToMask n q.snd) pass
              else finsetToMask n q.snd) =
              finsetToMask n (if h : pass < n then insert ⟨pass, h⟩ q.snd else q.snd) := by
            by_cases hp : pass < n
            · simp [ult, hp, n, maskSetTrue_finsetToMask q.snd ⟨pass, hp⟩]
            · simp [ult, hp, n]
          rw [hcw, hcm]
          by_cases hfeas : L ≤ q.fst + (if h : pass < n then w ⟨pass, h⟩ else 0) ∧
              q.fst + (if h : pass < n then w ⟨pass, h⟩ else 0) ≤ c
          · have hbt : band (ble L (q.fst + if h : pass < n then w ⟨pass, h⟩ else 0))
                (ble (q.fst + if h : pass < n then w ⟨pass, h⟩ else 0) c) = true := by
              simp [band, ble, hfeas]
            rw [ite_eq_left hbt, ite_eq_left hfeas, maskSum_finsetToMask vs hlen.symm]; rfl
          · have hbf : ¬ (band (ble L (q.fst + if h : pass < n then w ⟨pass, h⟩ else 0))
                (ble (q.fst + if h : pass < n then w ⟨pass, h⟩ else 0) c) = true) := by
              simp only [band, ble, Bool.and_eq_true, decide_eq_true_eq]; exact hfeas
            rw [ite_eq_right hbf, ite_eq_right hfeas]; rfl
      have hloop : winApproxLoopMask x =
          mapEntryMask n (windowApproxLoop w v L c kInv (winB x)) := by
        dsimp only [winApproxLoopMask]; rw [windowApproxLoop_def]
        have hstepEq : winApproxStep x = fun a pass ↦ pickEntryOpt false a
            (if bor (bnot (ult pass ws.length))
                (band (ble (getNat ws pass) c) (blt 0 (getNat vs pass))) = true
              then winPassBest x pass else none) := by
          funext a pass; dsimp only [winApproxStep, x]
          split_ifs
          · rfl
          · exact (pickEntryOpt_none_right false a).symm
        have hx1 : x.fst.fst.fst.length = n := rfl
        rw [hstepEq, hx1]
        refine foldl_pickEntry_foldBest _ _ _ fun pass hp ↦ ?_
        have hpn : pass ≤ n := by have := List.mem_range.mp hp; omega
        by_cases hv : (if h : pass < n then w ⟨pass, h⟩ ≤ c ∧ 0 < v ⟨pass, h⟩ else pass = n)
        · have hvt : bor (bnot (ult pass ws.length))
              (band (ble (getNat ws pass) c) (blt 0 (getNat vs pass))) = true := by
            dsimp only [bor, bnot, ult, band, ble, blt, getNat]
            by_cases hlt : pass < n
            · rw [dite_eq_left hlt] at hv; rw [hgetW hlt, hgetV hlt]; simp [hlt, n, hv]
            · simp [hlt, n]
          rw [ite_eq_left hvt, ite_eq_left hv, hpass pass]
        · have hvf : ¬ (bor (bnot (ult pass ws.length))
              (band (ble (getNat ws pass) c) (blt 0 (getNat vs pass))) = true) := by
            dsimp only [bor, bnot, ult, band, ble, blt, getNat]
            by_cases hlt : pass < n
            · rw [dite_eq_left hlt] at hv; rw [hgetW hlt, hgetV hlt]
              simp only [hlt, n, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
                decide_eq_true_eq]
              exact hv
            · exfalso; apply hv; rw [dite_eq_right hlt]; omega
          rw [ite_eq_right hvf, ite_eq_right hv]; rfl
      rw [hloop, ← hB]
      cases windowApproxLoop w v L c kInv (winB x) <;> rfl
  · rw [dite_eq_right hlen]
    have hf : ¬ (band (band (ueq ws.length vs.length) (ule 1 kInv)) (ble L c) = true) := by
      simp [band, ueq, ule, ble, hlen]
    rw [ite_eq_right hf]

/-- Deterministically computable in polynomial time on `Turing.FinTM2` for
`windowKnapsackApproxList`. -/
theorem computableInPolyTime_windowKnapsackApproxCapped :
    ComputableInPolyTime encodeWindowKnapsack encodeOptBoolList
      (fun x ↦ windowKnapsackApproxList x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  (computableInPolyTime_of_cslib winApproxMask_mt).of_eq
    winApproxMask_eq_windowKnapsackApproxList

/-- Deterministically computable in polynomial time on `Turing.FinTM2` for
`windowKnapsackBetaRatApproxList`. -/
theorem computableInPolyTime_windowKnapsackBetaRatApprox :
    ComputableInPolyTime encodeWindowBetaRat encodeOptBoolList
      (fun x ↦ windowKnapsackBetaRatApproxList
        x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2) := by
  let toWin (x : WinBetaIn) : WinIn :=
    (((x.fst.fst.fst, x.fst.fst.snd),
      (bdiv (bsub (x.fst.snd.snd.fst * x.fst.snd.fst + x.fst.snd.snd.snd) 1) x.fst.snd.snd.snd,
       x.fst.snd.fst)),
     (x.snd.fst, 2 * x.snd.snd))
  let betaMask (x : WinBetaIn) : Option (List Bool) :=
    let num := x.fst.snd.snd.fst; let den := x.fst.snd.snd.snd; let rInv := x.snd.snd
    if band (band (blt 0 den) (blt num den)) (ble den (u2b rInv * bsub den num)) then
      winApproxMask (toWin x)
    else none
  have hto : Turing.MultiTapeTM.ComputableInPolyTime toWin encWinBeta encWinIn := by
    polytime [toWin]
  have hmt : Turing.MultiTapeTM.ComputableInPolyTime betaMask encWinBeta (encOption encBits) := by
    unfold betaMask
    exact Turing.MultiTapeTM.ComputableInPolyTime.ite (by polytime) (winApproxMask_mt.comp hto)
      (by polytime)
  refine (computableInPolyTime_of_cslib hmt).of_eq fun x ↦ ?_
  dsimp only [betaMask]
  rw [winApproxMask_eq_windowKnapsackApproxList, windowKnapsackBetaRatApproxList_def,
    windowKnapsackApproxList_def]
  have hceil : (toWin x).fst.snd.fst =
      ceilMulRat x.fst.snd.snd.fst x.fst.snd.snd.snd x.fst.snd.fst := by
    dsimp only [toWin, bdiv, bsub]; rw [ceilMulRat_def]
  by_cases hlen : x.fst.fst.fst.length = x.fst.fst.snd.length
  · rw [dite_eq_left hlen, dite_eq_left hlen, windowKnapsackBetaRatApprox_def]
    by_cases hg : 0 < x.fst.snd.snd.snd ∧ x.fst.snd.snd.fst < x.fst.snd.snd.snd ∧
        x.fst.snd.snd.snd ≤ x.snd.snd * (x.fst.snd.snd.snd - x.fst.snd.snd.fst)
    · have hgt : band (band (blt 0 x.fst.snd.snd.snd) (blt x.fst.snd.snd.fst x.fst.snd.snd.snd))
          (ble x.fst.snd.snd.snd (u2b x.snd.snd * bsub x.fst.snd.snd.snd x.fst.snd.snd.fst)) =
          true := by simp [band, blt, ble, u2b, bsub, hg]
      rw [ite_eq_left hgt, ite_eq_left hg, hceil]
    · have hgf : ¬ (band (band (blt 0 x.fst.snd.snd.snd) (blt x.fst.snd.snd.fst x.fst.snd.snd.snd))
          (ble x.fst.snd.snd.snd (u2b x.snd.snd * bsub x.fst.snd.snd.snd x.fst.snd.snd.fst)) =
          true) := by
        intro h; apply hg
        dsimp only [band, blt, ble] at h
        rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
          decide_eq_true_eq] at h
        exact ⟨h.left.left, h.left.right, h.right⟩
      rw [ite_eq_right hgf, ite_eq_right hg, Option.map_none]
  · rw [dite_eq_right hlen, dite_eq_right hlen]; simp

end Complexity

section ConcreteExample

/-- Concrete two-item window knapsack example verifying feasibility, optimality, and solver
outputs for `windowKnapsackApprox` and `windowKnapsackBetaRatApprox` on feasible (`[9, 10]`)
and infeasible (`[8, 8]`) windows. -/
theorem windowKnapsackApprox_finTwo_example :
    let w : Fin 2 → ℕ := fun i ↦ if i.val = 0 then 5 else 4
    let v : Fin 2 → ℕ := fun i ↦ if i.val = 0 then 10 else 9
    let T : Finset (Fin 2) := {0, 1}
    IsWindowKnapsackFeasible w 9 10 T ∧
      optWindowKnapsackNat w v 9 10 = 19 ∧
      windowKnapsackApprox w v 9 10 2 = some T ∧
      windowKnapsackBetaRatApprox w v 10 4 5 2 5 = some T ∧
      windowKnapsackApprox w v 8 8 2 = none := by
  intro w v T
  have hTfeas : IsWindowKnapsackFeasible w 9 10 T := by
    rw [isWindowKnapsackFeasible_iff]; decide
  have hTval : totalValue v T = 19 := by decide
  have hopt : optWindowKnapsackNat w v 9 10 = 19 := by
    refine le_antisymm ?_
      (hTval ▸ le_optWindowKnapsackNat_of_isWindowKnapsackFeasible _ _ 9 10 hTfeas)
    rw [optWindowKnapsackNat_def]; refine csSup_le ⟨19, T, hTfeas, hTval⟩ ?_
    rintro _ ⟨P, hP, rfl⟩; rw [isWindowKnapsackFeasible_iff] at hP; revert hP; revert P; decide
  have hA1 : windowKnapsackApprox w v 9 10 2 = some T := by
    have huniq : ∀ P : Finset (Fin 2), IsWindowKnapsackFeasible w 9 10 P → P = T := by
      intro P hP; rw [isWindowKnapsackFeasible_iff] at hP; revert hP; revert P; decide
    have hne : windowKnapsackApprox w v 9 10 2 ≠ none := by
      rw [ne_eq, windowKnapsackApprox_eq_none_iff _ _ _ _ _ (by decide)]
      push Not; exact ⟨T, hTfeas⟩
    obtain ⟨T', hT'⟩ := Option.ne_none_iff_exists'.mp hne
    rw [hT', huniq T' (windowKnapsackApprox_spec _ _ _ _ _ (by decide) hT').1]
  have hA2 : windowKnapsackBetaRatApprox w v 10 4 5 2 5 = some T := by
    rw [windowKnapsackBetaRatApprox_eq_windowKnapsackApprox _ _ _ _ _ _ _
      (by decide) (by decide) (by decide)]
    have hTfeas8 : IsWindowKnapsackFeasible w (ceilMulRat 4 5 10) 10 T := by
      rw [isWindowKnapsackFeasible_iff, ceilMulRat_def]; decide
    have huniq8 : ∀ P : Finset (Fin 2),
        IsWindowKnapsackFeasible w (ceilMulRat 4 5 10) 10 P → P = T := by
      intro P hP; rw [isWindowKnapsackFeasible_iff, ceilMulRat_def] at hP
      revert hP; revert P; decide
    have hne : windowKnapsackApprox w v (ceilMulRat 4 5 10) 10 2 ≠ none := by
      rw [ne_eq, windowKnapsackApprox_eq_none_iff _ _ _ _ _ (by decide)]
      push Not; exact ⟨T, hTfeas8⟩
    obtain ⟨T', hT'⟩ := Option.ne_none_iff_exists'.mp hne
    rw [hT', huniq8 T' (windowKnapsackApprox_spec _ _ _ _ _ (by decide) hT').1]
  refine ⟨hTfeas, hopt, hA1, hA2, ?_⟩
  rw [windowKnapsackApprox_eq_none_iff _ _ _ _ _ (by decide)]
  rintro ⟨P, hP⟩; rw [isWindowKnapsackFeasible_iff] at hP; revert hP; revert P; decide

end ConcreteExample

end PaperLib.Optimization
