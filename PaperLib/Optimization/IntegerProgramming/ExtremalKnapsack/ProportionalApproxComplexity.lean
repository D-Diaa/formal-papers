module

public import PaperLib.Computability.Complexity.BinaryArithmetic
public import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
public import PaperLib.Computability.Complexity.MaxKCover.Encoding
public import PaperLib.Optimization.IntegerProgramming.ExtremalKnapsack.BinaryInstanceDecoding
public import PaperLib.Optimization.IntegerProgramming.ExtremalKnapsack.ProportionalApprox
public import Mathlib.Data.Fin.VecNotation

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Binary Encodings and Polynomial-Time Complexity of Proportional Knapsack Approximations

Binary encodings (`Optimization.encodePropKnapsack`, `Optimization.encodeFinsetMask`), instance
decoding bridges, and deterministic polynomial-time (`Computability.ComputableInPolyTime`)
constructions for all five proportional extremal knapsack algorithms: `Optimization.greedyPack`,
`Optimization.greedyCover`, `Optimization.maxGreedy`, `Optimization.lbpFourThirdsApprox`, and
`Optimization.lbpFPTAS`.

## Main declarations

- **Binary encodings**: `Optimization.encodePropKnapsack`, `Optimization.encodePropKnapsack_def`,
  `Optimization.encodePropKnapsack_zero`, `Optimization.encodePropKnapsack_injective`,
  `Optimization.length_le_length_encodePropKnapsack`, `Optimization.encodeFinsetMask`,
  `Optimization.encodeFinsetMask_def`, `Optimization.encodeFinsetMask_zero`,
  `Optimization.length_encodeFinsetMask`, `Optimization.getD_encodeFinsetMask`,
  `Optimization.encodeFinsetMask_injective`.
- **Instance decoding & bit-level helpers**: `Optimization.decodeTok_encodePropKnapsack`,
  `Optimization.subset_sum_lt_pow_prop`, `Optimization.sortRank_true_eq_stableRank`,
  `Optimization.rankBits_eq_sortRank_prop`, `Optimization.uniqueWitness_sortRank`,
  `Optimization.computableInPolyTime_prop_n`, `Optimization.computableInPolyTime_prop_rankBits`,
  `Optimization.computableInPolyTime_prop_candSumBits`.
- **Polynomial-time computability (`encodeFinsetNat` & `encodeFinsetMask`)**:
  `Optimization.computableInPolyTime_greedyPack`,
  `Optimization.computableInPolyTime_greedyPack_mask`,
  `Optimization.computableInPolyTime_greedyCover`,
  `Optimization.computableInPolyTime_greedyCover_mask`,
  `Optimization.computableInPolyTime_maxGreedy`,
  `Optimization.computableInPolyTime_maxGreedy_mask`,
  `Optimization.computableInPolyTime_lbpFourThirdsApprox`,
  `Optimization.computableInPolyTime_lbpFourThirdsApprox_mask`,
  `Optimization.computableInPolyTime_lbpFPTAS`,
  `Optimization.computableInPolyTime_lbpFPTAS_mask`.
- **Non-vacuity benchmark**: `Optimization.proportionalApprox_witness`.
-/

public section

namespace Optimization

open Computability PaperLib.Computability.Complexity.MaxKCover

/-! ### Section 1: Binary Encodings for Proportional Instances and Bitmasks -/

section Encodings

/-- Prefix-free LSB-first binary encoding of a proportional extremal knapsack instance
`⟨n, (w, b)⟩ : Σ n : ℕ, (Fin n → ℕ) × ℕ`, encoding `[n, b, w 0, ..., w (n - 1)]`. -/
def encodePropKnapsack (x : Σ n : ℕ, (Fin n → ℕ) × ℕ) : List Bool :=
  encodeBinaryNatList ([x.1, x.2.2] ++ List.ofFn x.2.1)

/-- Definitional unfolding lemma for `Optimization.encodePropKnapsack`. -/
lemma encodePropKnapsack_def (x : Σ n : ℕ, (Fin n → ℕ) × ℕ) :
    encodePropKnapsack x = encodeBinaryNatList ([x.1, x.2.2] ++ List.ofFn x.2.1) := by
  unfold encodePropKnapsack; rfl

/-- On zero items, `encodePropKnapsack` encodes `[0, b]`. -/
@[simp, grind =] lemma encodePropKnapsack_zero (w : Fin 0 → ℕ) (b : ℕ) :
    encodePropKnapsack ⟨0, (w, b)⟩ = encodeBinaryNatList [0, b] := by
  simp [encodePropKnapsack_def]

/-- Injectivity of `Optimization.encodePropKnapsack`. -/
theorem encodePropKnapsack_injective : Function.Injective encodePropKnapsack := by
  rintro ⟨n, wx, bx⟩ ⟨m, wy, by_⟩ h; have hl := encodeBinaryNatList_injective h
  have hn : n = m := by simpa using congrArg (fun l ↦ l.getD 0 0) hl
  subst hn; have hb : bx = by_ := by simpa using congrArg (fun l ↦ l.getD 1 0) hl
  subst hb; have hw : wx = wy := by funext i; simpa using congrArg (fun l ↦ l.getD (i.1 + 2) 0) hl
  subst hw; rfl

/-- Length lower bound `x.1 + 2 ≤ (encodePropKnapsack x).length`. -/
theorem length_le_length_encodePropKnapsack (x : Σ n : ℕ, (Fin n → ℕ) × ℕ) :
    x.1 + 2 ≤ (encodePropKnapsack x).length := by
  have h := length_le_length_encodeBinaryNatList ([x.1, x.2.2] ++ List.ofFn x.2.1)
  rw [← encodePropKnapsack_def] at h
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn] at h; omega

/-- Bitmask encoding `(List.finRange x.1).map (fun i ↦ decide (i ∈ x.2))` of `x.2`. -/
def encodeFinsetMask (x : Σ n : ℕ, Finset (Fin n)) : List Bool :=
  (List.finRange x.1).map fun i ↦ decide (i ∈ x.2)

/-- Definitional unfolding lemma for `Optimization.encodeFinsetMask`. -/
lemma encodeFinsetMask_def (x : Σ n : ℕ, Finset (Fin n)) :
    encodeFinsetMask x = (List.finRange x.1).map fun i ↦ decide (i ∈ x.2) := by
  unfold encodeFinsetMask; rfl

/-- On zero items, `encodeFinsetMask` returns `[]`. -/
@[simp, grind =] lemma encodeFinsetMask_zero (S : Finset (Fin 0)) :
    encodeFinsetMask ⟨0, S⟩ = [] := by simp [encodeFinsetMask_def]

/-- Exact bit-length `x.1` of `encodeFinsetMask x`. -/
@[simp, grind =] lemma length_encodeFinsetMask (x : Σ n : ℕ, Finset (Fin n)) :
    (encodeFinsetMask x).length = x.1 := by simp [encodeFinsetMask_def]

/-- Indexed membership lookup on `encodeFinsetMask x`. -/
theorem getD_encodeFinsetMask (x : Σ n : ℕ, Finset (Fin n)) (i : Fin x.1) :
    (encodeFinsetMask x).getD i.1 false = decide (i ∈ x.2) := by
  rw [encodeFinsetMask_def, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp), List.getElem_map, List.getElem_finRange]; rfl

/-- Injectivity of `Optimization.encodeFinsetMask`. -/
theorem encodeFinsetMask_injective : Function.Injective encodeFinsetMask := by
  rintro ⟨n, S⟩ ⟨m, T⟩ h; have hn : n = m := by simpa using congrArg List.length h
  subst hn; have hST : S = T := by
    ext i; have hi := congrArg (fun l : List Bool ↦ l.getD i.1 false) h
    rw [getD_encodeFinsetMask, getD_encodeFinsetMask] at hi; exact decide_eq_decide.mp hi
  subst hST; rfl

end Encodings

section Complexity

open PaperLib.Computability PaperLib.Computability.PolyCombinators
open Turing.MultiTapeTM (encBits encBool encUnary encNat encPair encList encOption)

private abbrev idB : List Bool → List Bool := id

private abbrev PropInst := Σ n : ℕ, (Fin n → ℕ) × ℕ

private abbrev encProp : PropInst → List Bool := encodePropKnapsack

private abbrev encPropPair : (List ℕ × ℕ) ↪ List Bool := encPair (encList encNat) encNat

private abbrev encOptMask : Option (List Bool) ↪ List Bool := encOption encBits

private local instance instHasCslibEncodingBinaryNat : HasCslibEncoding encodeBinaryNat encNat :=
  HasCslibEncoding.of_eq fun n ↦ by rw [encodeBinaryNat_def, Turing.MultiTapeTM.encNat_apply]

private local instance instHasCslibEncodingBinaryNatList :
    HasCslibEncoding encodeBinaryNatList (encList encNat) :=
  HasCslibEncoding.of_framedList fun ds ↦ by
    simp [encodeBinaryNatList_def, encodeBinaryNat_def, Turing.MultiTapeTM.encNat_apply]

private def u2b (n : ℕ) : ℕ := n

@[local fun_prop] private lemma u2b_mt {α : Type} {e : α ↪ List Bool} {f : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f e encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ u2b (f x)) e encNat :=
  Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp hf

private def bdiv (a b : ℕ) : ℕ := a / b

@[local fun_prop] private lemma bdiv_mt {α : Type} {e : α ↪ List Bool} {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f e encNat)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g e encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ bdiv (f x) (g x)) e encNat :=
  Turing.MultiTapeTM.ComputableInPolyTime.binary_div.comp (hf.prod hg)

private def bsub (a b : ℕ) : ℕ := a - b

@[local fun_prop] private lemma bsub_mt {α : Type} {e : α ↪ List Bool} {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f e encNat)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g e encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ bsub (f x) (g x)) e encNat :=
  Turing.MultiTapeTM.ComputableInPolyTime.binary_sub.comp (hf.prod hg)

private def bminU (u b : ℕ) : ℕ := min u b

@[local fun_prop] private lemma bminU_mt {α : Type} {e : α ↪ List Bool} {u b : α → ℕ}
    (hu : Turing.MultiTapeTM.ComputableInPolyTime u e encUnary)
    (hb : Turing.MultiTapeTM.ComputableInPolyTime b e encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ bminU (u x) (b x)) e encUnary :=
  Turing.MultiTapeTM.ComputableInPolyTime.binary_min_unary' hu hb

private def ble (a b : ℕ) : Bool := decide (a ≤ b)

@[local fun_prop] private lemma ble_mt {α : Type} {e : α ↪ List Bool} {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f e encNat)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g e encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ ble (f x) (g x)) e encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.binary_le.comp (hf.prod hg)

private def blt (a b : ℕ) : Bool := decide (a < b)

@[local fun_prop] private lemma blt_mt {α : Type} {e : α ↪ List Bool} {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f e encNat)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g e encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ blt (f x) (g x)) e encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.binary_lt.comp (hf.prod hg)

private def beq (a b : ℕ) : Bool := decide (a = b)

@[local fun_prop] private lemma beq_mt {α : Type} {e : α ↪ List Bool} {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f e encNat)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g e encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ beq (f x) (g x)) e encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.decide_eq' hf hg

private def ule (a b : ℕ) : Bool := decide (a ≤ b)

@[local fun_prop] private lemma ule_mt {α : Type} {e : α ↪ List Bool} {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f e encUnary)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g e encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ ule (f x) (g x)) e encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.unary_le' hf hg

private def ult (a b : ℕ) : Bool := decide (a < b)

@[local fun_prop] private lemma ult_mt {α : Type} {e : α ↪ List Bool} {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f e encUnary)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g e encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ ult (f x) (g x)) e encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.unary_lt' hf hg

private def ueq (a b : ℕ) : Bool := decide (a = b)

@[local fun_prop] private lemma ueq_mt {α : Type} {e : α ↪ List Bool} {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f e encUnary)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g e encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ ueq (f x) (g x)) e encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.decide_eq' hf hg

private def band (a b : Bool) : Bool := a && b

@[local fun_prop] private lemma band_mt {α : Type} {e : α ↪ List Bool} {f g : α → Bool}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f e encBool)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g e encBool) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ band (f x) (g x)) e encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp (hf.prod hg)

private def bor (a b : Bool) : Bool := a || b

@[local fun_prop] private lemma bor_mt {α : Type} {e : α ↪ List Bool} {f g : α → Bool}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f e encBool)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g e encBool) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ bor (f x) (g x)) e encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.bool_or.comp (hf.prod hg)

private def getNat (xs : List ℕ) (i : ℕ) : ℕ := xs.getD i 0

@[local fun_prop] private lemma getNat_mt {α : Type} {e : α ↪ List Bool}
    {xs : α → List ℕ} {i : α → ℕ}
    (hxs : Turing.MultiTapeTM.ComputableInPolyTime xs e (encList encNat))
    (hi : Turing.MultiTapeTM.ComputableInPolyTime i e encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ getNat (xs x) (i x)) e encNat :=
  (Turing.MultiTapeTM.ComputableInPolyTime.listGetD (encA := encNat) 0).comp (hxs.prod hi)

private def getBit (bs : List Bool) (i : ℕ) : Bool := bs.getD i false

@[local fun_prop] private lemma getBit_mt {α : Type} {e : α ↪ List Bool}
    {bs : α → List Bool} {i : α → ℕ}
    (hbs : Turing.MultiTapeTM.ComputableInPolyTime bs e encBits)
    (hi : Turing.MultiTapeTM.ComputableInPolyTime i e encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ getBit (bs x) (i x)) e encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hbs hi false

private def getOptMask (tbl : List (Option (List Bool))) (i : ℕ) : Option (List Bool) :=
  tbl.getD i none

@[local fun_prop] private lemma getOptMask_mt {α : Type} {e : α ↪ List Bool}
    {tbl : α → List (Option (List Bool))} {i : α → ℕ}
    (htbl : Turing.MultiTapeTM.ComputableInPolyTime tbl e (encList encOptMask))
    (hi : Turing.MultiTapeTM.ComputableInPolyTime i e encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ getOptMask (tbl x) (i x)) e encOptMask :=
  (Turing.MultiTapeTM.ComputableInPolyTime.listGetD (encA := encOptMask) none).comp (htbl.prod hi)

private def kParam (kInv : ℕ) : ℕ := if ule 1 kInv then kInv else 1

@[local fun_prop] private lemma kParam_mt {α : Type} {e : α ↪ List Bool} {f : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f e encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ kParam (f x)) e encUnary := by
  polytime [kParam]

private def bmax1 (v : ℕ) : ℕ := if ble 1 v then v else 1

@[local fun_prop] private lemma bmax1_mt {α : Type} {e : α ↪ List Bool} {f : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f e encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ bmax1 (f x)) e encNat := by
  polytime [bmax1]

private lemma map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun i hi _ ↦ by simp

private lemma getNat_ofFn {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    getNat (List.ofFn w) i.val = w i := by
  rw [getNat, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]

private def propToPair (x : PropInst) : List ℕ × ℕ := (List.ofFn x.snd.fst, x.snd.snd)

private lemma propToPair_poly :
    ComputableInPolyTime encodePropKnapsack
      (encodeProdList encodeBinaryNatList encodeBinaryNat) propToPair := by
  have hraw : ComputableInPolyTime encodePropKnapsack encodeBinaryNatList
      (fun x ↦ [x.fst, x.snd.snd] ++ List.ofFn x.snd.fst) :=
    computableInPolyTime_reencode_along (computableInPolyTime_id encodeBinaryNatList)
      (fun x ↦ [x.fst, x.snd.snd] ++ List.ofFn x.snd.fst)
      (fun x ↦ encodePropKnapsack_def x) fun _ ↦ rfl
  have hdec : Turing.MultiTapeTM.ComputableInPolyTime
      (fun l : List ℕ ↦ (l.drop 2, getNat l 1)) (encList encNat) encPropPair := by
    polytime
  exact (hraw.comp (computableInPolyTime_of_cslib hdec)).of_eq fun x ↦ by
    simp [propToPair, getNat]

private lemma of_mask_finsetNat {ι αΓ : Type} {eIn : ι → List αΓ} {nOf : ι → ℕ}
    {solFn : ∀ x : ι, Finset (Fin (nOf x))} {mFn : ι → List Bool}
    (hm : ComputableInPolyTime eIn id mFn)
    (heq : ∀ x, mFn x = encodeFinsetMask ⟨nOf x, solFn x⟩) :
    ComputableInPolyTime eIn encodeFinsetNat (fun x ↦ (solFn x).map Fin.valEmbedding) :=
  PaperLib.Computability.Complexity.MaxKCover.ComputableInPolyTime.encodeFinsetNat_of_boolList
    hm fun x ↦ by
    rw [← finsetToNat_def]
    refine finsetToNat_eq_decode_of_mask (solFn x) (mFn x) fun i ↦ ?_
    rw [heq x]
    by_cases hi : i < nOf x
    · rw [dite_eq_left hi]; exact getD_encodeFinsetMask ⟨nOf x, solFn x⟩ ⟨i, hi⟩
    · rw [dite_eq_right hi,
        List.getD_eq_default _ _ (by rw [length_encodeFinsetMask]; exact Nat.le_of_not_lt hi)]

private lemma of_mask_pair_finsetNat {solFn : ∀ x : PropInst, Finset (Fin x.fst)}
    {f : List ℕ × ℕ → List Bool}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encPropPair encBits)
    (heq : ∀ x, f (propToPair x) = encodeFinsetMask ⟨x.fst, solFn x⟩) :
    ComputableInPolyTime encodePropKnapsack encodeFinsetNat
      (fun x ↦ (solFn x).map Fin.valEmbedding) :=
  of_mask_finsetNat (propToPair_poly.comp (computableInPolyTime_of_cslib (eb := id) hf)) heq

private lemma of_mask_pair_finsetMask {solFn : ∀ x : PropInst, Finset (Fin x.fst)}
    {f : List ℕ × ℕ → List Bool}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encPropPair encBits)
    (heq : ∀ x, f (propToPair x) = encodeFinsetMask ⟨x.fst, solFn x⟩) :
    ComputableInPolyTime encodePropKnapsack encodeFinsetMask
      (fun x ↦ ⟨x.fst, solFn x⟩) :=
  computableInPolyTime_of_encode_eq
    (propToPair_poly.comp (computableInPolyTime_of_cslib (eb := id) hf))
    fun x ↦ (heq x).symm

/-! ### Section 2: Proportional Instance Decoding and Bit-Level Bridges -/

/-- Decodes `n`, `bound`, and `w i` from `encodePropKnapsack x`. -/
theorem decodeTok_encodePropKnapsack (x : Σ n : ℕ, (Fin n → ℕ) × ℕ) :
    decodeTok (encodePropKnapsack x) 0 = encodeBinaryNat x.1 ∧
    decodeTok (encodePropKnapsack x) 1 = encodeBinaryNat x.2.2 ∧
    ∀ i : Fin x.1,
      decodeTok (encodePropKnapsack x) (2 + i.1) = encodeBinaryNat (x.2.1 i) := by
  let ds : List ℕ := [x.1, x.2.2] ++ List.ofFn x.2.1
  have henc : encodePropKnapsack x = encodeBinaryNatList ds := encodePropKnapsack_def x
  refine ⟨by simpa [ds, henc] using decodeTok_encodeBinaryNatList ds 0 (by simp [ds]),
    by simpa [ds, henc] using decodeTok_encodeBinaryNatList ds 1 (by simp [ds]), fun i ↦ ?_⟩
  have hi := decodeTok_encodeBinaryNatList ds (2 + i.1) (by simp [ds]; omega)
  rw [henc, hi]; congr 1; dsimp only [ds]; rw [List.getElem_append_right (by simp)]
  simp [show 2 + i.1 - 2 = i.1 by omega]

private lemma log_two_le_length_encodeBinaryNat (y : ℕ) :
    Nat.log 2 y ≤ (encodeBinaryNat y).length := by
  have hlt : y < 2 ^ (encodeBinaryNat y).length := by
    simpa [binVal_encodeBinaryNat] using binVal_lt_two_pow (encodeBinaryNat y)
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) hy).mpr
      (hlt.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))

private lemma length_encodeBinaryNat_le_of_mem {y : ℕ} {ds : List ℕ} (hy : y ∈ ds) :
    (encodeBinaryNat y).length ≤ (encodeBinaryNatList ds).length := by
  induction ds with
  | nil => simp at hy
  | cons d ds ih =>
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append]
    rcases List.mem_cons.mp hy with rfl | hm
    · have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
        intro bs; induction bs with | nil => rfl | cons _ _ ihb => simp [ihb]; omega
      rw [hfm]; omega
    · have := ih hm; omega

/-- Every subset weight sum of a proportional knapsack instance is strictly below
`2 ^ ((encodePropKnapsack x).length + x.1 + 2)`. -/
theorem subset_sum_lt_pow_prop (x : Σ n : ℕ, (Fin n → ℕ) × ℕ) (S : Finset (Fin x.1)) :
    totalWeight x.2.1 S < 2 ^ ((encodePropKnapsack x).length + x.1 + 2) := by
  have hlog : ∀ i : Fin x.1, Nat.log 2 (x.2.1 i) ≤ (encodePropKnapsack x).length := fun i ↦ by
    rw [encodePropKnapsack_def]
    exact (log_two_le_length_encodeBinaryNat (x.2.1 i)).trans
      (length_encodeBinaryNat_le_of_mem (by simp))
  have h1 : totalWeight x.2.1 S ≤ S.card * 2 ^ ((encodePropKnapsack x).length + 1) := by
    rw [totalWeight_def]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (by rw [Finset.sum_const, smul_eq_mul])
    exact le_of_lt ((Nat.lt_pow_succ_log_self (by decide) (x.2.1 i)).trans_le
      (Nat.pow_le_pow_right (by decide) (by have := hlog i; omega)))
  have h3 : S.card ≤ x.1 := by simpa using S.card_le_univ
  have h4 : x.1 < 2 ^ (x.1 + 1) :=
    Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide) (by omega))
  have h5 : x.1 * 2 ^ ((encodePropKnapsack x).length + 1) <
      2 ^ ((encodePropKnapsack x).length + x.1 + 2) := by
    have hmul := Nat.mul_lt_mul_of_pos_right h4
      (Nat.two_pow_pos ((encodePropKnapsack x).length + 1))
    have hexp : x.1 + 1 + ((encodePropKnapsack x).length + 1) =
        (encodePropKnapsack x).length + x.1 + 2 := by omega
    rwa [← pow_add, hexp] at hmul
  exact lt_of_le_of_lt (h1.trans (Nat.mul_le_mul_right _ h3)) h5

/-- Ascending `Optimization.sortRank true w i` coincides with `Optimization.stableRank w i`. -/
theorem sortRank_true_eq_stableRank {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    sortRank true w i = stableRank w i := by
  rw [sortRank_def, stableRank_def,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext j; simp [rankLt_def]

/-- `rankBits` on `encodePropKnapsack x` equals ascending `sortRank true x.2.1 i`. -/
theorem rankBits_eq_sortRank_prop (x : Σ n : ℕ, (Fin n → ℕ) × ℕ) (i : Fin x.1) :
    rankBits (encodePropKnapsack x) x.1 2 i.1 = sortRank true x.2.1 i :=
  (rankBits_eq_stableRank_of (encodePropKnapsack x) 2 x.2.1
    (decodeTok_encodePropKnapsack x).2.2 i).trans
    (sortRank_true_eq_stableRank x.2.1 i).symm

/-- `uniqueWitnessUnary` recovers `(sortInv true x.2.1 k).1` from `rankBits` on
`encodePropKnapsack x`. -/
theorem uniqueWitness_sortRank (x : Σ n : ℕ, (Fin n → ℕ) × ℕ) (k : Fin x.1) :
    uniqueWitnessUnary x.1
        (fun i ↦ decide (rankBits (encodePropKnapsack x) x.1 2 i = k.1)) =
      (sortInv true x.2.1 k).1 :=
  uniqueWitnessUnary_eq (sortInv true x.2.1 k).2 _ fun j hj ↦ by
    simp only [rankBits_eq_sortRank_prop x ⟨j, hj⟩, sortRank_eq_iff_eq_sortInv, Fin.ext_iff]

/-- Item count `x.1` is computable in deterministic polynomial time from
`encodePropKnapsack x`. -/
theorem computableInPolyTime_prop_n :
    ComputableInPolyTime encodePropKnapsack unaryUnit (fun x ↦ x.1) := by
  have hlen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦ p.fst.length) encPropPair Turing.MultiTapeTM.encUnary := by polytime
  exact (propToPair_poly.comp (computableInPolyTime_of_cslib hlen)).of_eq fun x ↦ by
    simp [propToPair]

/-- `rankBits` parameterized by `(x, i)` on `encodePropKnapsack x` is computable in
deterministic polynomial time. -/
theorem computableInPolyTime_prop_rankBits :
    ComputableInPolyTime (encodeProdList encodePropKnapsack unaryUnit) unaryUnit
      (fun p ↦ rankBits (encodePropKnapsack p.1) p.1.1 2 p.2) := by
  open PaperLib.Computability PaperLib.Computability.PolyCombinators in
  let e1 := encodeProdList encProp unaryUnit
  have hL : ComputableInPolyTime e1 idB (fun p ↦ encProp p.fst) :=
    pfst.comp ((computableInPolyTime_id idB).reencode fun _ ↦ rfl)
  have hn : ComputableInPolyTime e1 unaryUnit (fun p ↦ p.fst.fst) :=
    pfst.comp computableInPolyTime_prop_n
  exact ((hL.prodMk hn).prodMk ((pconst 2).prodMk psnd)).comp computableInPolyTime_rankBits

/-- `candSumBits` parameterized by `(x, mask)` with width `|encProp(x)| + x.1 + 2` is
computable in deterministic polynomial time. -/
theorem computableInPolyTime_prop_candSumBits :
    ComputableInPolyTime (encodeProdList encodePropKnapsack id) id
      (fun p ↦ candSumBits (encodePropKnapsack p.1) p.1.1 2
        ((encodePropKnapsack p.1).length + p.1.1 + 2) p.2) := by
  open PaperLib.Computability PaperLib.Computability.PolyCombinators in
  let e1 := encodeProdList encProp idB
  have hL : ComputableInPolyTime e1 idB (fun p ↦ encProp p.fst) :=
    pfst.comp ((computableInPolyTime_id idB).reencode fun _ ↦ rfl)
  have hn : ComputableInPolyTime e1 unaryUnit (fun p ↦ p.fst.fst) :=
    pfst.comp computableInPolyTime_prop_n
  have hWb : ComputableInPolyTime e1 unaryUnit (fun p ↦ (encProp p.fst).length + p.fst.fst + 2) :=
    padd (padd (plen hL) hn) (pconst 2)
  exact ((hL.prodMk hn).prodMk (((pconst 2).prodMk hWb).prodMk psnd)).comp
    computableInPolyTime_candSumBits

/-! ### Section 3: Mask Representation and Greedy / MaxGreedy Polynomial Time -/

private def maskSum (ws : List ℕ) (m : List Bool) : ℕ :=
  ((List.range (min ws.length m.length)).map fun i ↦ if getBit m i then getNat ws i else 0).sum

@[local fun_prop]
private lemma maskSum_mt {α : Type} {enc : α ↪ List Bool}
    {ws : α → List ℕ} {m : α → List Bool}
    (hws : Turing.MultiTapeTM.ComputableInPolyTime ws enc (encList encNat))
    (hm : Turing.MultiTapeTM.ComputableInPolyTime m enc encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ maskSum (ws x) (m x)) enc encNat := by
  unfold maskSum
  exact Turing.MultiTapeTM.ComputableInPolyTime.binary_sum.comp (by polytime)

private lemma maskSum_encodeFinsetMask {n : ℕ} (w : Fin n → ℕ) (S : Finset (Fin n)) :
    maskSum (List.ofFn w) (encodeFinsetMask ⟨n, S⟩) = totalWeight w S := by
  rw [maskSum, List.length_ofFn, length_encodeFinsetMask, min_self, totalWeight_def]
  have hrange : ∀ (f : ℕ → ℕ) (m : ℕ), ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
    intro f m; induction m with
    | zero => simp
    | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  rw [hrange, ← Fin.sum_univ_eq_sum_range]
  have hcong : ∑ i : Fin n,
        (if getBit (encodeFinsetMask ⟨n, S⟩) i.val = true then getNat (List.ofFn w) i.val else 0) =
      ∑ i : Fin n, if i ∈ S then w i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [getBit, getD_encodeFinsetMask, getNat_ofFn]; simp only [decide_eq_true_eq]
  rw [hcong, ← Finset.sum_filter]; congr 1; ext i; simp

private def maskSet (m : List Bool) (i : ℕ) (b : Bool) : List Bool :=
  (List.range m.length).map fun j ↦ if ueq j i then b else getBit m j

@[local fun_prop]
private lemma maskSet_mt {α : Type} {enc : α ↪ List Bool}
    {m : α → List Bool} {i : α → ℕ} {b : α → Bool}
    (hm : Turing.MultiTapeTM.ComputableInPolyTime m enc encBits)
    (hi : Turing.MultiTapeTM.ComputableInPolyTime i enc encUnary)
    (hb : Turing.MultiTapeTM.ComputableInPolyTime b enc encBool) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ maskSet (m x) (i x) (b x)) enc encBits := by
  polytime [maskSet]

private lemma length_maskSet (m : List Bool) (i : ℕ) (b : Bool) :
    (maskSet m i b).length = m.length := by simp [maskSet]

private lemma encodeFinsetMask_empty (n : ℕ) :
    encodeFinsetMask ⟨n, (∅ : Finset (Fin n))⟩ = List.replicate n false := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  rw [length_encodeFinsetMask] at hj; simp [encodeFinsetMask_def]

private lemma encodeFinsetMask_univ (n : ℕ) :
    encodeFinsetMask ⟨n, (Finset.univ : Finset (Fin n))⟩ = List.replicate n true := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  rw [length_encodeFinsetMask] at hj; simp [encodeFinsetMask_def]

private lemma maskSet_encodeFinsetMask_true {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    maskSet (encodeFinsetMask ⟨n, S⟩) i.val true = encodeFinsetMask ⟨n, insert i S⟩ := by
  refine List.ext_getElem (by simp [maskSet]) fun j hj _ ↦ ?_
  have hjn : j < n := by simpa [maskSet] using hj
  simp only [maskSet, List.getElem_map, List.getElem_range, ueq, getBit,
    getD_encodeFinsetMask ⟨n, S⟩ ⟨j, hjn⟩]
  conv_rhs => simp only [encodeFinsetMask_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  by_cases hji : j = i.val
  · simp [hji]
  · have hfne : (⟨j, hjn⟩ : Fin n) ≠ i := fun h ↦ hji (congrArg Fin.val h)
    simp [hji, hfne]

private lemma maskSet_encodeFinsetMask_false {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    maskSet (encodeFinsetMask ⟨n, S⟩) i.val false = encodeFinsetMask ⟨n, S.erase i⟩ := by
  refine List.ext_getElem (by simp [maskSet]) fun j hj _ ↦ ?_
  have hjn : j < n := by simpa [maskSet] using hj
  simp only [maskSet, List.getElem_map, List.getElem_range, ueq, getBit,
    getD_encodeFinsetMask ⟨n, S⟩ ⟨j, hjn⟩]
  conv_rhs => simp only [encodeFinsetMask_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  by_cases hji : j = i.val
  · simp [hji]
  · have hfne : (⟨j, hjn⟩ : Fin n) ≠ i := fun h ↦ hji (congrArg Fin.val h)
    simp [hji, hfne]

private def maskOr (a b : List Bool) : List Bool :=
  (List.range a.length).map fun j ↦ bor (getBit a j) (getBit b j)

@[local fun_prop]
private lemma maskOr_mt {α : Type} {enc : α ↪ List Bool} {a b : α → List Bool}
    (ha : Turing.MultiTapeTM.ComputableInPolyTime a enc encBits)
    (hb : Turing.MultiTapeTM.ComputableInPolyTime b enc encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ maskOr (a x) (b x)) enc encBits := by
  polytime [maskOr]

private lemma maskOr_encodeFinsetMask {n : ℕ} (S T : Finset (Fin n)) :
    maskOr (encodeFinsetMask ⟨n, S⟩) (encodeFinsetMask ⟨n, T⟩) =
      encodeFinsetMask ⟨n, S ∪ T⟩ := by
  refine List.ext_getElem (by simp [maskOr]) fun j hj _ ↦ ?_
  have hjn : j < n := by simpa [maskOr] using hj
  simp only [maskOr, List.getElem_map, List.getElem_range, bor, getBit,
    getD_encodeFinsetMask ⟨n, S⟩ ⟨j, hjn⟩, getD_encodeFinsetMask ⟨n, T⟩ ⟨j, hjn⟩]
  conv_rhs => simp only [encodeFinsetMask_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_union]

private def rankOf (ws : List ℕ) (i : ℕ) : ℕ :=
  let wi := getNat ws i
  (List.range ws.length).countP fun j ↦
    let wj := getNat ws j
    bor (blt wj wi) (band (beq wj wi) (ult j i))

@[local fun_prop]
private lemma rankOf_mt {α : Type} {enc : α ↪ List Bool} {ws : α → List ℕ} {i : α → ℕ}
    (hws : Turing.MultiTapeTM.ComputableInPolyTime ws enc (encList encNat))
    (hi : Turing.MultiTapeTM.ComputableInPolyTime i enc encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ rankOf (ws x) (i x)) enc encUnary := by
  unfold rankOf
  exact Turing.MultiTapeTM.ComputableInPolyTime.countPWithInput
    (Turing.MultiTapeTM.ComputableInPolyTime.range.comp (by polytime)) (by polytime)

private lemma rankOf_ofFn {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    rankOf (List.ofFn w) i.val = sortRank true w i := by
  rw [rankOf, sortRank_def, List.length_ofFn, List.countP_eq_length_filter]
  rw [← map_val_finRange n, List.filter_map, List.length_map]
  congr 1; refine List.filter_congr fun j _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [getNat_ofFn, getNat_ofFn, Bool.decide_eq_true, rankLt_def]
  simp only [bor, blt, band, beq, ult, ↓reduceIte, Fin.lt_def]
  apply Bool.eq_iff_iff.mpr; simp

private def invOf (ws : List ℕ) (k : ℕ) : ℕ :=
  ((List.range ws.length).filter fun i ↦ ueq (rankOf ws i) k).headD 0

@[local fun_prop]
private lemma invOf_mt {α : Type} {enc : α ↪ List Bool} {ws : α → List ℕ} {k : α → ℕ}
    (hws : Turing.MultiTapeTM.ComputableInPolyTime ws enc (encList encNat))
    (hk : Turing.MultiTapeTM.ComputableInPolyTime k enc encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ invOf (ws x) (k x)) enc encUnary := by
  unfold invOf
  exact Turing.MultiTapeTM.ComputableInPolyTime.listHeadDWithInput
    (Turing.MultiTapeTM.ComputableInPolyTime.filterWithInput
      (Turing.MultiTapeTM.ComputableInPolyTime.range.comp (by polytime)) (by polytime))
    (Turing.MultiTapeTM.ComputableInPolyTime.const 0)

private lemma invOf_ofFn {n : ℕ} (w : Fin n → ℕ) (k : Fin n) :
    invOf (List.ofFn w) k.val = (sortInv true w k).val := by
  rw [invOf, List.length_ofFn]
  set fl := (List.range n).filter fun i ↦ ueq (rankOf (List.ofFn w) i) k.val
  have hmem : (sortInv true w k).val ∈ fl := by
    simp only [fl, List.mem_filter, List.mem_range, ueq, decide_eq_true_eq]
    exact ⟨(sortInv true w k).isLt, by rw [rankOf_ofFn]; exact sortInv_spec true w k⟩
  cases hfl : fl with
  | nil => rw [hfl] at hmem; simp at hmem
  | cons a rest =>
    rw [List.headD_cons]
    have ha : a ∈ fl := by rw [hfl]; exact List.mem_cons_self
    simp only [fl, List.mem_filter, List.mem_range, ueq, decide_eq_true_eq] at ha
    have ha' := ha.right; rw [rankOf_ofFn w ⟨a, ha.left⟩] at ha'
    have hfin : (⟨a, ha.left⟩ : Fin n) = sortInv true w k :=
      (sortRank_eq_iff_eq_sortInv true w ⟨a, ha.left⟩ k).mp ha'
    exact congrArg Fin.val hfin

private def greedyPackStepM (p : List ℕ × ℕ) (acc : List Bool) (i : ℕ) : List Bool :=
  if ble (maskSum p.fst acc + getNat p.fst i) p.snd then maskSet acc i true else acc

private def greedyPackMask (p : List ℕ × ℕ) : List Bool :=
  (List.range p.fst.length).foldl (greedyPackStepM p) (List.replicate p.fst.length false)

private lemma greedyPackMask_mt_and_len :
    Turing.MultiTapeTM.ComputableInPolyTime greedyPackMask encPropPair encBits ∧
    ∀ p : List ℕ × ℕ, (greedyPackMask p).length = p.fst.length := by
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × List Bool) × ℕ ↦ greedyPackStepM q.fst.fst q.fst.snd q.snd)
      (encPair (encPair encPropPair encBits) encUnary) encBits := by
    polytime [greedyPackStepM]
  have hsz : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦ p.fst.length) encPropPair encUnary := by polytime
  have hspec := Turing.MultiTapeTM.ComputableInPolyTime.foldlWith_spec
    (par := id) (list := fun p : List ℕ × ℕ ↦ List.range p.fst.length)
    (init := fun p : List ℕ × ℕ ↦ List.replicate p.fst.length false)
    (step := greedyPackStepM)
    .id' (by polytime) (by polytime) hstep (fun p _ acc ↦ acc.length = p.fst.length)
    (fun _ ↦ by simp)
    (fun _ _ _ _ _ hinv ↦ by
      dsimp only [id_eq, greedyPackStepM]; split_ifs <;> simp [length_maskSet, hinv])
    hsz.polyBounded (fun _ _ _ _ hinv ↦ by simpa [Turing.MultiTapeTM.encBits_apply] using hinv.le)
  exact ⟨hspec.left.of_enc_eq fun p ↦ by dsimp only [greedyPackMask, id_eq],
    fun p ↦ by simpa [greedyPackMask] using hspec.right p⟩

private lemma greedyPackMask_eq (x : PropInst) :
    greedyPackMask (propToPair x) = encodeFinsetMask ⟨x.fst, greedyPack x.snd.fst x.snd.snd⟩ := by
  rcases x with ⟨n, w, c⟩
  dsimp only [greedyPackMask, propToPair]; rw [List.length_ofFn, greedyPack_def]
  rw [← encodeFinsetMask_empty n]
  have hinv : ∀ (L : List (Fin n)) (S : Finset (Fin n)),
      (L.map Fin.val).foldl (greedyPackStepM (List.ofFn w, c)) (encodeFinsetMask ⟨n, S⟩) =
        encodeFinsetMask ⟨n, L.foldl (fun acc i ↦
          if totalWeight w acc + w i ≤ c then insert i acc else acc) S⟩ := fun L ↦ by
    induction L with
    | nil => intro _; rfl
    | cons i L ih =>
      intro S; simp only [List.map_cons, List.foldl_cons, greedyPackStepM]
      rw [maskSum_encodeFinsetMask, getNat_ofFn]
      by_cases hle : totalWeight w S + w i ≤ c
      · rw [ite_eq_left (by simp [ble, hle]), ite_eq_left hle, maskSet_encodeFinsetMask_true, ih]
      · rw [ite_eq_right (by simp [ble, hle]), ite_eq_right hle, ih]
  rw [← map_val_finRange n]; exact hinv (List.finRange n) ∅

/-- `greedyPack` is computable in deterministic polynomial time into `encodeFinsetNat`. -/
theorem computableInPolyTime_greedyPack :
    ComputableInPolyTime encodePropKnapsack encodeFinsetNat
      (fun x : Σ n : ℕ, (Fin n → ℕ) × ℕ ↦ (greedyPack x.2.1 x.2.2).map Fin.valEmbedding) :=
  of_mask_pair_finsetNat greedyPackMask_mt_and_len.left greedyPackMask_eq

/-- `greedyPack` is computable in deterministic polynomial time into `encodeFinsetMask`. -/
theorem computableInPolyTime_greedyPack_mask :
    ComputableInPolyTime encodePropKnapsack encodeFinsetMask
      (fun x : Σ n : ℕ, (Fin n → ℕ) × ℕ ↦ ⟨x.1, greedyPack x.2.1 x.2.2⟩) :=
  of_mask_pair_finsetMask greedyPackMask_mt_and_len.left greedyPackMask_eq

private def greedyCoverStepM (p : List ℕ × ℕ) (acc : List Bool) (i : ℕ) : List Bool :=
  let cand := maskSet acc i false
  if ble p.snd (maskSum p.fst cand) then cand else acc

private def greedyCoverMask (p : List ℕ × ℕ) : List Bool :=
  (List.range p.fst.length).foldl (greedyCoverStepM p) (List.replicate p.fst.length true)

private lemma greedyCoverMask_mt :
    Turing.MultiTapeTM.ComputableInPolyTime greedyCoverMask encPropPair encBits := by
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × List Bool) × ℕ ↦ greedyCoverStepM q.fst.fst q.fst.snd q.snd)
      (encPair (encPair encPropPair encBits) encUnary) encBits := by
    polytime [greedyCoverStepM]
  have hsz : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦ p.fst.length) encPropPair encUnary := by polytime
  exact (Turing.MultiTapeTM.ComputableInPolyTime.foldlWith_spec
    (par := id) (list := fun p : List ℕ × ℕ ↦ List.range p.fst.length)
    (init := fun p : List ℕ × ℕ ↦ List.replicate p.fst.length true)
    (step := greedyCoverStepM)
    .id' (by polytime) (by polytime) hstep (fun p _ acc ↦ acc.length = p.fst.length)
    (fun _ ↦ by simp)
    (fun _ _ _ _ _ hinv ↦ by
      dsimp only [id_eq, greedyCoverStepM]; split_ifs <;> simp [length_maskSet, hinv])
    hsz.polyBounded
    (fun _ _ _ _ hinv ↦ by simpa [Turing.MultiTapeTM.encBits_apply] using hinv.le)).left.of_enc_eq
      fun p ↦ by dsimp only [greedyCoverMask, id_eq]

private lemma greedyCoverMask_eq (x : PropInst) :
    greedyCoverMask (propToPair x) =
      encodeFinsetMask ⟨x.fst, greedyCover x.snd.fst x.snd.snd⟩ := by
  rcases x with ⟨n, w, d⟩
  dsimp only [greedyCoverMask, propToPair]; rw [List.length_ofFn, greedyCover_def]
  rw [← encodeFinsetMask_univ n]
  have hinv : ∀ (L : List (Fin n)) (S : Finset (Fin n)),
      (L.map Fin.val).foldl (greedyCoverStepM (List.ofFn w, d)) (encodeFinsetMask ⟨n, S⟩) =
        encodeFinsetMask ⟨n, L.foldl (fun acc i ↦
          if d ≤ totalWeight w (acc.erase i) then acc.erase i else acc) S⟩ := fun L ↦ by
    induction L with
    | nil => intro _; rfl
    | cons i L ih =>
      intro S; simp only [List.map_cons, List.foldl_cons, greedyCoverStepM]
      rw [maskSet_encodeFinsetMask_false, maskSum_encodeFinsetMask]
      by_cases hle : d ≤ totalWeight w (S.erase i)
      · rw [ite_eq_left (by simp [ble, hle]), ite_eq_left hle, ih]
      · rw [ite_eq_right (by simp [ble, hle]), ite_eq_right hle, ih]
  rw [← map_val_finRange n]; exact hinv (List.finRange n) Finset.univ

/-- `greedyCover` is computable in deterministic polynomial time into `encodeFinsetNat`. -/
theorem computableInPolyTime_greedyCover :
    ComputableInPolyTime encodePropKnapsack encodeFinsetNat
      (fun x : Σ n : ℕ, (Fin n → ℕ) × ℕ ↦ (greedyCover x.2.1 x.2.2).map Fin.valEmbedding) :=
  of_mask_pair_finsetNat greedyCoverMask_mt greedyCoverMask_eq

/-- `greedyCover` is computable in deterministic polynomial time into `encodeFinsetMask`. -/
theorem computableInPolyTime_greedyCover_mask :
    ComputableInPolyTime encodePropKnapsack encodeFinsetMask
      (fun x : Σ n : ℕ, (Fin n → ℕ) × ℕ ↦ ⟨x.1, greedyCover x.2.1 x.2.2⟩) :=
  of_mask_pair_finsetMask greedyCoverMask_mt greedyCoverMask_eq

private def maxGreedyMask (p : List ℕ × ℕ) : List Bool :=
  (List.range p.fst.length).map fun i ↦
    let wi := getNat p.fst i
    let pred := (List.range p.fst.length).map fun j ↦
      let wj := getNat p.fst j
      bor (blt wi wj) (band (beq wi wj) (ult j i))
    blt (maskSum p.fst pred) p.snd

private lemma maxGreedyMask_mt :
    Turing.MultiTapeTM.ComputableInPolyTime maxGreedyMask encPropPair encBits := by
  polytime [maxGreedyMask]

private lemma maxGreedyMask_eq (x : PropInst) :
    maxGreedyMask (propToPair x) = encodeFinsetMask ⟨x.fst, maxGreedy x.snd.fst x.snd.snd⟩ := by
  rcases x with ⟨n, w, d⟩
  refine List.ext_getElem (by simp [maxGreedyMask, propToPair]) fun i hi _ ↦ ?_
  have hin : i < n := by simpa [maxGreedyMask, propToPair] using hi
  simp only [maxGreedyMask, propToPair, encodeFinsetMask_def, List.length_ofFn, List.getElem_map,
    List.getElem_range, List.getElem_finRange, Fin.cast_mk]
  set fi : Fin n := ⟨i, hin⟩
  have hpred : ((List.range n).map fun j ↦
      bor (blt (getNat (List.ofFn w) i) (getNat (List.ofFn w) j))
        (band (beq (getNat (List.ofFn w) i) (getNat (List.ofFn w) j)) (ult j i))) =
      encodeFinsetMask ⟨n, Finset.univ.filter fun j : Fin n ↦
        w fi < w j ∨ (w fi = w j ∧ j < fi)⟩ := by
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    have hjn : j < n := by simpa using hj
    simp only [encodeFinsetMask_def, List.getElem_map, List.getElem_range, List.getElem_finRange,
      Fin.cast_mk, bor, blt, band, beq, ult, getNat_ofFn w ⟨i, hin⟩, getNat_ofFn w ⟨j, hjn⟩]
    apply Bool.eq_iff_iff.mpr; simp [fi, Fin.lt_def]
  rw [hpred, maskSum_encodeFinsetMask]
  simp only [maxGreedy_def, blt, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `maxGreedy` is computable in deterministic polynomial time into `encodeFinsetNat`. -/
theorem computableInPolyTime_maxGreedy :
    ComputableInPolyTime encodePropKnapsack encodeFinsetNat
      (fun x : Σ n : ℕ, (Fin n → ℕ) × ℕ ↦ (maxGreedy x.2.1 x.2.2).map Fin.valEmbedding) :=
  of_mask_pair_finsetNat maxGreedyMask_mt maxGreedyMask_eq

/-- `maxGreedy` is computable in deterministic polynomial time into `encodeFinsetMask`. -/
theorem computableInPolyTime_maxGreedy_mask :
    ComputableInPolyTime encodePropKnapsack encodeFinsetMask
      (fun x : Σ n : ℕ, (Fin n → ℕ) × ℕ ↦ ⟨x.1, maxGreedy x.2.1 x.2.2⟩) :=
  of_mask_pair_finsetMask maxGreedyMask_mt maxGreedyMask_eq

/-! ### Section 4: `4/3`-Approximation Polynomial-Time Computability -/

private def betterPackMask (ws : List ℕ) (cap : ℕ) (best cand : List Bool) : List Bool :=
  let sCand := maskSum ws cand; let sBest := maskSum ws best
  let cond1 := ble sCand cap
  let cond2 := (List.range ws.length).all fun j ↦
    bor (getBit cand j) (blt cap (sCand + getNat ws j))
  let cond3 := blt sCand sBest
  if band (band cond1 cond2) cond3 then cand else best

@[local fun_prop]
private lemma betterPackMask_mt {α : Type} {enc : α ↪ List Bool}
    {ws : α → List ℕ} {cap : α → ℕ} {best cand : α → List Bool}
    (hws : Turing.MultiTapeTM.ComputableInPolyTime ws enc (encList encNat))
    (hcap : Turing.MultiTapeTM.ComputableInPolyTime cap enc encNat)
    (hbest : Turing.MultiTapeTM.ComputableInPolyTime best enc encBits)
    (hcand : Turing.MultiTapeTM.ComputableInPolyTime cand enc encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x ↦ betterPackMask (ws x) (cap x) (best x) (cand x)) enc encBits := by
  unfold betterPackMask
  have hcond2 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x ↦ (List.range (ws x).length).all fun j ↦
        bor (getBit (cand x) j) (blt (cap x) (maskSum (ws x) (cand x) + getNat (ws x) j)))
      enc encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.allWithInput
      (Turing.MultiTapeTM.ComputableInPolyTime.range.comp (by polytime)) (by polytime)
  exact Turing.MultiTapeTM.ComputableInPolyTime.ite (by polytime) hcand hbest

private lemma betterPackMask_eq {n : ℕ} (w : Fin n → ℕ) (c : ℕ) (best cand : Finset (Fin n)) :
    betterPackMask (List.ofFn w) c (encodeFinsetMask ⟨n, best⟩) (encodeFinsetMask ⟨n, cand⟩) =
      encodeFinsetMask ⟨n, betterPack w c best cand⟩ := by
  dsimp only [betterPackMask]; rw [betterPack_def, maskSum_encodeFinsetMask,
    maskSum_encodeFinsetMask, List.length_ofFn]
  have h2 : ((List.range n).all fun j ↦
      bor (getBit (encodeFinsetMask ⟨n, cand⟩) j)
        (blt c (totalWeight w cand + getNat (List.ofFn w) j))) = true ↔
      ∀ j ∉ cand, c < totalWeight w cand + w j := by
    rw [List.all_eq_true]; constructor
    · intro hall j hj
      have hjv := hall j.val (List.mem_range.mpr j.isLt)
      rw [bor, getBit, blt, getD_encodeFinsetMask, getNat_ofFn] at hjv
      simp only [hj, decide_false, Bool.false_or, decide_eq_true_eq] at hjv
      exact hjv
    · intro hall j hj
      have hjn : j < n := List.mem_range.mp hj
      rw [bor, getBit, blt, getD_encodeFinsetMask ⟨n, cand⟩ ⟨j, hjn⟩, getNat_ofFn w ⟨j, hjn⟩]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      by_cases hm : (⟨j, hjn⟩ : Fin n) ∈ cand
      · exact Or.inl hm
      · exact Or.inr (hall ⟨j, hjn⟩ hm)
  by_cases hc : totalWeight w cand ≤ c ∧ (∀ j ∉ cand, c < totalWeight w cand + w j) ∧
      totalWeight w cand < totalWeight w best
  · have hbt : band (band (ble (totalWeight w cand) c) ((List.range n).all fun j ↦
        bor (getBit (encodeFinsetMask ⟨n, cand⟩) j)
          (blt c (totalWeight w cand + getNat (List.ofFn w) j))))
        (blt (totalWeight w cand) (totalWeight w best)) = true := by
      simp only [band, ble, blt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hc.left, h2.mpr hc.right.left⟩, hc.right.right⟩
    rw [ite_eq_left hbt, ite_eq_left hc]
  · have hbf : ¬ (band (band (ble (totalWeight w cand) c) ((List.range n).all fun j ↦
        bor (getBit (encodeFinsetMask ⟨n, cand⟩) j)
          (blt c (totalWeight w cand + getNat (List.ofFn w) j))))
        (blt (totalWeight w cand) (totalWeight w best)) = true) := by
      intro h; apply hc
      simp only [band, ble, blt, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.left.left, h2.mp h.left.right, h.right⟩
    rw [ite_eq_right hbf, ite_eq_right hc]

private def fourThirdsCandMask (ws : List ℕ) (t : ℕ) : List Bool :=
  let n := ws.length; let B₁ := n + 1; let B₃ := B₁ * B₁ * B₁
  let k₀ := t / B₃; let rem := t % B₃
  (List.range n).map fun i ↦
    let r := rankOf ws i
    bor (ult r k₀) (band (ult k₀ r)
      (bor (bor (ueq r (rem / (B₁ * B₁))) (ueq r ((rem / B₁) % B₁))) (ueq r (rem % B₁))))

@[local fun_prop]
private lemma fourThirdsCandMask_mt {α : Type} {enc : α ↪ List Bool}
    {ws : α → List ℕ} {t : α → ℕ}
    (hws : Turing.MultiTapeTM.ComputableInPolyTime ws enc (encList encNat))
    (ht : Turing.MultiTapeTM.ComputableInPolyTime t enc encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ fourThirdsCandMask (ws x) (t x))
      enc encBits := by
  polytime [fourThirdsCandMask]

private lemma fourThirdsCandMask_eq {n : ℕ} (w : Fin n → ℕ) (t : ℕ) :
    fourThirdsCandMask (List.ofFn w) t = encodeFinsetMask ⟨n, fourThirdsCand w t⟩ := by
  refine List.ext_getElem (by simp [fourThirdsCandMask]) fun i hi _ ↦ ?_
  have hin : i < n := by simpa [fourThirdsCandMask] using hi
  simp only [fourThirdsCandMask, encodeFinsetMask_def, fourThirdsCand_def, List.length_ofFn,
    List.getElem_map, List.getElem_range, List.getElem_finRange, Fin.cast_mk,
    rankOf_ofFn w ⟨i, hin⟩, bor, band, ult, ueq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_filter,
    Finset.mem_univ, true_and, or_assoc]

private def lbpFourThirdsStepM (p : List ℕ × ℕ) (best : List Bool) (t : ℕ) : List Bool :=
  betterPackMask p.fst p.snd best (fourThirdsCandMask p.fst t)

private def lbpFourThirdsMask (p : List ℕ × ℕ) : List Bool :=
  let n := p.fst.length
  (List.range (n * ((n + 1) * (n + 1) * (n + 1)))).foldl
    (lbpFourThirdsStepM p) (greedyPackMask p)

private lemma lbpFourThirdsMask_mt :
    Turing.MultiTapeTM.ComputableInPolyTime lbpFourThirdsMask encPropPair encBits := by
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × List Bool) × ℕ ↦ lbpFourThirdsStepM q.fst.fst q.fst.snd q.snd)
      (encPair (encPair encPropPair encBits) encUnary) encBits := by
    polytime [lbpFourThirdsStepM]
  have hsz : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦ p.fst.length) encPropPair encUnary := by polytime
  exact (Turing.MultiTapeTM.ComputableInPolyTime.foldlWith_spec
    (par := id)
    (list := fun p : List ℕ × ℕ ↦
      let n := p.fst.length; List.range (n * ((n + 1) * (n + 1) * (n + 1))))
    (init := greedyPackMask) (step := lbpFourThirdsStepM)
    .id' (by polytime) greedyPackMask_mt_and_len.left hstep
    (fun p _ acc ↦ acc.length = p.fst.length)
    (fun p ↦ greedyPackMask_mt_and_len.right p)
    (fun _ _ _ _ _ hinv ↦ by
      dsimp only [id_eq, lbpFourThirdsStepM, betterPackMask]
      split_ifs <;> simp [fourThirdsCandMask, hinv])
    hsz.polyBounded
    (fun _ _ _ _ hinv ↦ by simpa [Turing.MultiTapeTM.encBits_apply] using hinv.le)).left.of_enc_eq
      fun p ↦ by dsimp only [lbpFourThirdsMask, id_eq]

private lemma lbpFourThirdsMask_eq (x : PropInst) :
    lbpFourThirdsMask (propToPair x) =
      encodeFinsetMask ⟨x.fst, lbpFourThirdsApprox x.snd.fst x.snd.snd⟩ := by
  rcases x with ⟨n, w, c⟩
  dsimp only [lbpFourThirdsMask, propToPair]
  rw [List.length_ofFn, lbpFourThirdsApprox_eq_foldl,
    show n * ((n + 1) * (n + 1) * (n + 1)) = n * (n + 1) ^ 3 by simp [pow_succ, mul_assoc],
    show (List.ofFn w, c) = propToPair ⟨n, w, c⟩ from rfl, greedyPackMask_eq ⟨n, w, c⟩]
  have hinv : ∀ (L : List ℕ) (S : Finset (Fin n)),
      L.foldl (lbpFourThirdsStepM (List.ofFn w, c)) (encodeFinsetMask ⟨n, S⟩) =
        encodeFinsetMask ⟨n, L.foldl (fun b t ↦ betterPack w c b (fourThirdsCand w t)) S⟩ := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons t L ih =>
      intro S; simp only [List.foldl_cons, lbpFourThirdsStepM]
      rw [fourThirdsCandMask_eq, betterPackMask_eq, ih]
  exact hinv _ _

/-- `lbpFourThirdsApprox` is computable in deterministic polynomial time into
`encodeFinsetNat`. -/
theorem computableInPolyTime_lbpFourThirdsApprox :
    ComputableInPolyTime encodePropKnapsack encodeFinsetNat
      (fun x : Σ n : ℕ, (Fin n → ℕ) × ℕ ↦
        (lbpFourThirdsApprox x.2.1 x.2.2).map Fin.valEmbedding) :=
  of_mask_pair_finsetNat lbpFourThirdsMask_mt lbpFourThirdsMask_eq

/-- `lbpFourThirdsApprox` is computable in deterministic polynomial time into
`encodeFinsetMask`. -/
theorem computableInPolyTime_lbpFourThirdsApprox_mask :
    ComputableInPolyTime encodePropKnapsack encodeFinsetMask
      (fun x : Σ n : ℕ, (Fin n → ℕ) × ℕ ↦ ⟨x.1, lbpFourThirdsApprox x.2.1 x.2.2⟩) :=
  of_mask_pair_finsetMask lbpFourThirdsMask_mt lbpFourThirdsMask_eq

/-! ### Section 5: FPTAS Polynomial-Time Computability and Witness -/

private def optBestMask (isMin : Bool) (ws : List ℕ)
    (a b : Option (List Bool)) : Option (List Bool) :=
  a.elim b fun mx ↦ b.elim (some mx) fun my ↦
    if (if isMin then ble (maskSum ws mx) (maskSum ws my)
        else ble (maskSum ws my) (maskSum ws mx)) then some mx else some my

private lemma optBestMask_mt_base (isMin : Bool) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × (Option (List Bool) × Option (List Bool)) ↦
        optBestMask isMin p.fst p.snd.fst p.snd.snd)
      (encPair (encList encNat) (encPair encOptMask encOptMask)) encOptMask := by
  unfold optBestMask
  cases isMin <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> polytime

@[local fun_prop]
private lemma optBestMask_mt {α : Type} {enc : α ↪ List Bool} (isMin : Bool)
    {ws : α → List ℕ} {a b : α → Option (List Bool)}
    (hws : Turing.MultiTapeTM.ComputableInPolyTime ws enc (encList encNat))
    (ha : Turing.MultiTapeTM.ComputableInPolyTime a enc encOptMask)
    (hb : Turing.MultiTapeTM.ComputableInPolyTime b enc encOptMask) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ optBestMask isMin (ws x) (a x) (b x))
      enc encOptMask :=
  (optBestMask_mt_base isMin).comp (hws.prod (ha.prod hb))

private lemma optBestMask_eq {n : ℕ} (isMin : Bool) (w : Fin n → ℕ)
    (a b : Option (Finset (Fin n))) :
    optBestMask isMin (List.ofFn w)
        (a.map fun S ↦ encodeFinsetMask ⟨n, S⟩) (b.map fun S ↦ encodeFinsetMask ⟨n, S⟩) =
      (optBest isMin w a b).map fun S ↦ encodeFinsetMask ⟨n, S⟩ := by
  cases a with
  | none => cases b <;> simp [optBestMask, optBest_def]
  | some sa =>
    cases b with
    | none => simp [optBestMask, optBest_def]
    | some sb =>
      simp only [optBestMask, optBest_def, Option.map_some, Option.elim_some,
        maskSum_encodeFinsetMask]
      cases isMin <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · by_cases h : totalWeight w sb ≤ totalWeight w sa
        · rw [ite_eq_left (by simp [ble, h]), ite_eq_left h]; rfl
        · rw [ite_eq_right (by simp [ble, h]), ite_eq_right h]; rfl
      · by_cases h : totalWeight w sa ≤ totalWeight w sb
        · rw [ite_eq_left (by simp [ble, h]), ite_eq_left h]; rfl
        · rw [ite_eq_right (by simp [ble, h]), ite_eq_right h]; rfl

private lemma optBestMask_mem_or (isMin : Bool) (ws : List ℕ)
    {a b : Option (List Bool)} {m : List Bool}
    (h : optBestMask isMin ws a b = some m) : a = some m ∨ b = some m := by
  cases a <;> cases b <;> simp only [optBestMask, Option.elim_none, Option.elim_some] at h
  · exact Or.inr h
  · exact Or.inr h
  · exact Or.inl h
  · cases isMin <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> first | exact Or.inl h | exact Or.inr h

private def mapMaskSetTrue (idx : ℕ) (o : Option (List Bool)) : Option (List Bool) :=
  o.map fun m ↦ maskSet m idx true

@[local fun_prop]
private lemma mapMaskSetTrue_mt {α : Type} {enc : α ↪ List Bool}
    {idx : α → ℕ} {o : α → Option (List Bool)}
    (hi : Turing.MultiTapeTM.ComputableInPolyTime idx enc encUnary)
    (ho : Turing.MultiTapeTM.ComputableInPolyTime o enc encOptMask) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ mapMaskSetTrue (idx x) (o x))
      enc encOptMask := by
  unfold mapMaskSetTrue
  exact Turing.MultiTapeTM.ComputableInPolyTime.optionMapWithInput ho (by polytime)

private abbrev DPPar := (List ℕ × ℕ) × ℕ

private abbrev encDPPar : DPPar ↪ List Bool := encPair (encPair (encList encNat) encNat) encUnary

private def fptasDPInitM (n hi : ℕ) : List (Option (List Bool)) :=
  some (List.replicate n false) :: List.replicate hi none

private def fptasDPCellStepM (isMin : Bool) (par : DPPar) (prev : List (Option (List Bool)))
    (m s : ℕ) : Option (List Bool) :=
  let ws := par.fst.fst; let scale := par.fst.snd; let hi := par.snd
  let idx := invOf ws (ws.length - 1 - m)
  let w'Idx := bdiv (getNat ws idx) scale
  let take := if ble w'Idx (u2b s) then
    mapMaskSetTrue idx (getOptMask prev (s - bminU (hi + 1) w'Idx))
  else none
  optBestMask isMin ws (getOptMask prev s) take

private def fptasDPLayerM (isMin : Bool) (par : DPPar)
    (prev : List (Option (List Bool))) (m : ℕ) : List (Option (List Bool)) :=
  if ult m par.fst.fst.length then
    (List.range (par.snd + 1)).map (fptasDPCellStepM isMin par prev m)
  else prev

private def fptasDPMask (isMin : Bool) (par : DPPar) (rem : ℕ) : List (Option (List Bool)) :=
  (List.range rem).foldl (fptasDPLayerM isMin par) (fptasDPInitM par.fst.fst.length par.snd)

private lemma fptasDPMask_mt_base (isMin : Bool) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : DPPar × ℕ ↦ fptasDPMask isMin q.fst q.snd)
      (encPair encDPPar encUnary) (encList encOptMask) := by
  have hcell : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (((DPPar × ℕ) × List (Option (List Bool))) × ℕ) × ℕ ↦
        fptasDPCellStepM isMin q.fst.fst.fst.fst q.fst.fst.snd q.fst.snd q.snd)
      (encPair (encPair (encPair (encPair encDPPar encUnary) (encList encOptMask)) encUnary)
        encUnary) encOptMask := by
    polytime [fptasDPCellStepM]
  have hmap : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ((DPPar × ℕ) × List (Option (List Bool))) × ℕ ↦
        (List.range (q.fst.fst.fst.snd + 1)).map
          (fptasDPCellStepM isMin q.fst.fst.fst q.fst.snd q.snd))
      (encPair (encPair (encPair encDPPar encUnary) (encList encOptMask)) encUnary)
      (encList encOptMask) :=
    Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput
      (Turing.MultiTapeTM.ComputableInPolyTime.range.comp (by polytime)) hcell
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ((DPPar × ℕ) × List (Option (List Bool))) × ℕ ↦
        fptasDPLayerM isMin q.fst.fst.fst q.fst.snd q.snd)
      (encPair (encPair (encPair encDPPar encUnary) (encList encOptMask)) encUnary)
      (encList encOptMask) := by
    unfold fptasDPLayerM
    exact Turing.MultiTapeTM.ComputableInPolyTime.ite (by polytime) hmap (by polytime)
  let inv (q : DPPar × ℕ) (_ : List ℕ) (tbl : List (Option (List Bool))) : Prop :=
    tbl.length = q.fst.snd + 1 ∧ ∀ c ∈ tbl, ∀ m, c = some m → m.length = q.fst.fst.fst.length
  let sz (q : DPPar × ℕ) : ℕ := (q.fst.snd + 1) * (2 * (q.fst.fst.fst.length + 1) + 1)
  have hsz : Turing.MultiTapeTM.ComputableInPolyTime sz (encPair encDPPar encUnary) encUnary := by
    polytime [sz]
  exact (Turing.MultiTapeTM.ComputableInPolyTime.foldlWith_spec
    (par := id) (list := fun q : DPPar × ℕ ↦ List.range q.snd)
    (init := fun q : DPPar × ℕ ↦ fptasDPInitM q.fst.fst.fst.length q.fst.snd)
    (step := fun q tbl m ↦ fptasDPLayerM isMin q.fst tbl m)
    .id' (by polytime) (by polytime [fptasDPInitM]) hstep inv
    (fun q ↦ ⟨by simp [fptasDPInitM], fun c hc m hm ↦ by
      simp only [fptasDPInitM, List.mem_cons, List.mem_replicate] at hc
      rcases hc with rfl | ⟨_, rfl⟩
      · cases hm; simp
      · cases hm⟩)
    (fun q _ tbl m _ hinv ↦ by
      obtain ⟨hlen, hall⟩ := hinv
      dsimp only [id_eq, fptasDPLayerM]
      by_cases hlt : ult m q.fst.fst.fst.length = true
      · rw [ite_eq_left hlt]
        refine ⟨by simp, fun c hc mask hcm ↦ ?_⟩
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hc
        dsimp only [fptasDPCellStepM] at hcm
        have hget : ∀ k u, getOptMask tbl k = some u → u.length = q.fst.fst.fst.length :=
          fun k u hu ↦ by
            dsimp only [getOptMask] at hu
            by_cases hk : k < tbl.length
            · rw [List.getD_eq_getElem _ _ hk] at hu
              exact hall _ (List.getElem_mem hk) u hu
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)] at hu; cases hu
        rcases optBestMask_mem_or isMin _ hcm with h1 | h2
        · exact hget s mask h1
        · split_ifs at h2
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h2
          rw [length_maskSet]; exact hget _ u hu
      · rw [ite_eq_right hlt]; exact ⟨hlen, hall⟩)
    hsz.polyBounded
    (fun _ _ tbl _ hinv ↦ by
      obtain ⟨hlen, hall⟩ := hinv
      refine (Turing.MultiTapeTM.length_encList_le encOptMask tbl fun c hc ↦ ?_).trans
        (by rw [hlen])
      cases c with
      | none => simp
      | some m =>
        simp [encOptMask, Turing.MultiTapeTM.encBits_apply, hall _ hc m rfl])).left.of_enc_eq
      fun q ↦ by dsimp only [fptasDPMask, id_eq]

@[local fun_prop]
private lemma fptasDPMask_mt {α : Type} {enc : α ↪ List Bool} (isMin : Bool)
    {par : α → DPPar} {rem : α → ℕ}
    (hpar : Turing.MultiTapeTM.ComputableInPolyTime par enc encDPPar)
    (hrem : Turing.MultiTapeTM.ComputableInPolyTime rem enc encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ fptasDPMask isMin (par x) (rem x))
      enc (encList encOptMask) :=
  ((fptasDPMask_mt_base isMin).comp (hpar.prod hrem)).of_enc_eq fun _ ↦ rfl

private lemma fptasDPMask_eq {n : ℕ} (isMin : Bool) (w : Fin n → ℕ) (scale hi rem : ℕ) :
    fptasDPMask isMin ((List.ofFn w, scale), hi) rem =
      (fptasDP isMin (fun i ↦ w i / scale) w (sortInv true w) hi rem).map
        (Option.map fun S ↦ encodeFinsetMask ⟨n, S⟩) := by
  induction rem with
  | zero =>
    simp [fptasDPMask, fptasDPInitM, encodeFinsetMask_empty]
  | succ m ih =>
    simp only [fptasDPMask, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change fptasDPLayerM isMin ((List.ofFn w, scale), hi)
      (fptasDPMask isMin ((List.ofFn w, scale), hi) m) m = _
    rw [ih, fptasDP_succ]
    dsimp only [fptasDPLayerM]; rw [List.length_ofFn]
    by_cases hm : m < n
    · have hmt : ult m n = true := by simp [ult, hm]
      rw [ite_eq_left hmt, dite_eq_left hm, List.map_map]
      refine List.map_congr_left fun s hs ↦ ?_
      have hshi : s ≤ hi := by have := List.mem_range.mp hs; omega
      dsimp only [Function.comp_apply, fptasDPCellStepM]
      set kf : Fin n := ⟨n - 1 - m, by omega⟩
      set idx := sortInv true w kf
      have hinv : invOf (List.ofFn w) (List.length (List.ofFn w) - 1 - m) = idx.val := by
        rw [List.length_ofFn]; exact invOf_ofFn w kf
      have hgetO : ∀ (tbl : List (Option (Finset (Fin n)))) (k : ℕ),
          getOptMask (tbl.map (Option.map fun S ↦ encodeFinsetMask ⟨n, S⟩)) k =
            (tbl.getD k none).map fun S ↦ encodeFinsetMask ⟨n, S⟩ := fun tbl k ↦ by
        dsimp only [getOptMask]
        by_cases hk : k < tbl.length
        · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
            List.getD_eq_getElem _ _ hk]
        · rw [List.getD_eq_default _ _ (by rw [List.length_map]; exact Nat.le_of_not_lt hk),
            List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; rfl
      have hw' : bdiv (getNat (List.ofFn w) idx.val) scale = w idx / scale := by
        rw [bdiv, getNat_ofFn]
      rw [hinv, hw', hgetO]
      have htake : (if ble (w idx / scale) (u2b s) = true then
          mapMaskSetTrue idx.val (getOptMask ((fptasDP isMin (fun i ↦ w i / scale) w
            (sortInv true w) hi m).map (Option.map fun S ↦ encodeFinsetMask ⟨n, S⟩))
            (s - bminU (hi + 1) (w idx / scale)))
        else none) =
          (if w idx / scale ≤ s then ((fptasDP isMin (fun i ↦ w i / scale) w
            (sortInv true w) hi m).getD (s - w idx / scale) none).map (insert idx) else none).map
            fun S ↦ encodeFinsetMask ⟨n, S⟩ := by
        by_cases hle : w idx / scale ≤ s
        · have hbt : ble (w idx / scale) (u2b s) = true := by simp [ble, u2b, hle]
          have hmin : bminU (hi + 1) (w idx / scale) = w idx / scale :=
            min_eq_right (by omega)
          rw [ite_eq_left hbt, ite_eq_left hle, hmin, hgetO]
          cases (fptasDP isMin (fun i ↦ w i / scale) w (sortInv true w) hi m).getD
              (s - w idx / scale) none with
          | none => rfl
          | some S =>
            simp only [mapMaskSetTrue, Option.map_some, Option.some.injEq]
            exact maskSet_encodeFinsetMask_true S idx
        · have hbf : ¬ (ble (w idx / scale) (u2b s) = true) := by simp [ble, u2b, hle]
          rw [ite_eq_right hbf, ite_eq_right hle]; rfl
      rw [htake, optBestMask_eq]
    · have hmf : ¬ (ult m n = true) := by simp [ult, hm]
      rw [ite_eq_right hmf, dite_eq_right hm]

private def fptasFoldStepM (ws : List ℕ) (cap : ℕ) (preMask : List Bool)
    (b : List Bool) (cell : Option (List Bool)) : List Bool :=
  cell.elim b fun sol ↦ betterPackMask ws cap b (maskOr preMask sol)

private def fptasFoldMask (ws : List ℕ) (cap : ℕ) (preMask init : List Bool)
    (tbl : List (Option (List Bool))) : List Bool :=
  tbl.foldl (fptasFoldStepM ws cap preMask) init

private abbrev FoldIn := ((List ℕ × ℕ) × (List Bool × List Bool)) × List (Option (List Bool))

private abbrev encFoldIn : FoldIn ↪ List Bool :=
  encPair (encPair encPropPair (encPair encBits encBits)) (encList encOptMask)

private lemma fptasFoldMask_mt_base :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : FoldIn ↦ fptasFoldMask q.fst.fst.fst q.fst.fst.snd q.fst.snd.fst q.fst.snd.snd q.snd)
      encFoldIn encBits := by
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun r : (FoldIn × List Bool) × Option (List Bool) ↦
        fptasFoldStepM r.fst.fst.fst.fst.fst r.fst.fst.fst.fst.snd r.fst.fst.fst.snd.fst
          r.fst.snd r.snd)
      (encPair (encPair encFoldIn encBits) encOptMask) encBits := by
    unfold fptasFoldStepM
    exact Turing.MultiTapeTM.ComputableInPolyTime.optionElimWithInput (by polytime) (by polytime)
      (by polytime)
  have hsz : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : FoldIn ↦ q.fst.snd.fst.length + q.fst.snd.snd.length) encFoldIn encUnary := by
    polytime
  exact (Turing.MultiTapeTM.ComputableInPolyTime.foldlWith_spec
    (par := id) (list := fun q : FoldIn ↦ q.snd)
    (init := fun q : FoldIn ↦ q.fst.snd.snd)
    (step := fun q b cell ↦ fptasFoldStepM q.fst.fst.fst q.fst.fst.snd q.fst.snd.fst b cell)
    .id' (by polytime) (by polytime) hstep
    (fun q _ acc ↦ acc.length ≤ q.fst.snd.fst.length + q.fst.snd.snd.length)
    (fun _ ↦ Nat.le_add_left _ _)
    (fun _ _ _ cell _ hinv ↦ by
      dsimp only [id_eq, fptasFoldStepM]
      cases cell with
      | none => exact hinv
      | some sol =>
        dsimp only [Option.elim_some, betterPackMask]
        split_ifs <;> [simp [maskOr]; exact hinv])
    hsz.polyBounded
    (fun _ _ _ _ hinv ↦ by simpa [Turing.MultiTapeTM.encBits_apply] using hinv)).left.of_enc_eq
      fun q ↦ by dsimp only [fptasFoldMask, id_eq]

@[local fun_prop]
private lemma fptasFoldMask_mt {α : Type} {enc : α ↪ List Bool}
    {ws : α → List ℕ} {cap : α → ℕ} {preMask init : α → List Bool}
    {tbl : α → List (Option (List Bool))}
    (hws : Turing.MultiTapeTM.ComputableInPolyTime ws enc (encList encNat))
    (hcap : Turing.MultiTapeTM.ComputableInPolyTime cap enc encNat)
    (hpre : Turing.MultiTapeTM.ComputableInPolyTime preMask enc encBits)
    (hinit : Turing.MultiTapeTM.ComputableInPolyTime init enc encBits)
    (htbl : Turing.MultiTapeTM.ComputableInPolyTime tbl enc (encList encOptMask)) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x ↦ fptasFoldMask (ws x) (cap x) (preMask x) (init x) (tbl x)) enc encBits :=
  (fptasFoldMask_mt_base.comp (((hws.prod hcap).prod (hpre.prod hinit)).prod htbl)).of_enc_eq
    fun _ ↦ rfl

private lemma length_fptasFoldMask (ws : List ℕ) (cap : ℕ) (preMask init : List Bool)
    (tbl : List (Option (List Bool)))
    (hpre : preMask.length = ws.length) (hinit : init.length = ws.length) :
    (fptasFoldMask ws cap preMask init tbl).length = ws.length := by
  dsimp only [fptasFoldMask]
  induction tbl generalizing init with
  | nil => exact hinit
  | cons c tl ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_
    cases c with
    | none => exact hinit
    | some sol =>
      dsimp only [fptasFoldStepM, Option.elim_some, betterPackMask]
      split_ifs <;> [simp [maskOr, hpre]; exact hinit]

private lemma fptasFoldMask_eq {n : ℕ} (w : Fin n → ℕ) (c : ℕ)
    (pref init : Finset (Fin n)) (tbl : List (Option (Finset (Fin n)))) :
    fptasFoldMask (List.ofFn w) c (encodeFinsetMask ⟨n, pref⟩) (encodeFinsetMask ⟨n, init⟩)
        (tbl.map (Option.map fun S ↦ encodeFinsetMask ⟨n, S⟩)) =
      encodeFinsetMask ⟨n, tbl.foldl (fun b cell ↦ match cell with
        | none => b | some S => betterPack w c b (pref ∪ S)) init⟩ := by
  dsimp only [fptasFoldMask]
  induction tbl generalizing init with
  | nil => rfl
  | cons cell tl ih =>
    simp only [List.map_cons, List.foldl_cons]
    cases cell with
    | none => exact ih init
    | some S =>
      dsimp only [Option.map_some, fptasFoldStepM, Option.elim_some]
      rw [maskOr_encodeFinsetMask, betterPackMask_eq]
      exact ih (betterPack w c init (pref ∪ S))

private def fptasOuterStepM (p : (List ℕ × ℕ) × ℕ) (best : List Bool) (k₀ : ℕ) : List Bool :=
  let ws := p.fst.fst; let cap := p.fst.snd; let K := kParam p.snd
  let Wmax := 8 * (K + 1) * K * K
  let preMask := (List.range ws.length).map fun j ↦ ult (rankOf ws j) k₀
  let wk0 := getNat ws (invOf ws k₀)
  if band (ble (maskSum ws preMask) cap) (blt cap (u2b (K + 1) * wk0)) then
    let scale := bmax1 (bdiv (bsub wk0 1) (u2b (4 * K * K)))
    let rem := ws.length - 1 - k₀
    let b1 := fptasFoldMask ws cap preMask best (fptasDPMask true ((ws, scale), Wmax) rem)
    fptasFoldMask ws cap preMask b1 (fptasDPMask false ((ws, scale), Wmax) rem)
  else best

private def lbpFPTASMask (p : (List ℕ × ℕ) × ℕ) : List Bool :=
  (List.range p.fst.fst.length).foldl (fptasOuterStepM p) (greedyPackMask p.fst)

private lemma lbpFPTASMask_mt :
    Turing.MultiTapeTM.ComputableInPolyTime lbpFPTASMask
      (encPair encPropPair encUnary) encBits := by
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (((List ℕ × ℕ) × ℕ) × List Bool) × ℕ ↦ fptasOuterStepM q.fst.fst q.fst.snd q.snd)
      (encPair (encPair (encPair encPropPair encUnary) encBits) encUnary) encBits := by
    polytime [fptasOuterStepM]
  have hsz : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ ↦ p.fst.fst.length)
      (encPair encPropPair encUnary) encUnary := by polytime
  have hinit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ ↦ greedyPackMask p.fst)
      (encPair encPropPair encUnary) encBits :=
    (greedyPackMask_mt_and_len.left.comp (by polytime)).of_enc_eq fun _ ↦ rfl
  exact (Turing.MultiTapeTM.ComputableInPolyTime.foldlWith_spec
    (par := id) (list := fun p : (List ℕ × ℕ) × ℕ ↦ List.range p.fst.fst.length)
    (init := fun p : (List ℕ × ℕ) × ℕ ↦ greedyPackMask p.fst) (step := fptasOuterStepM)
    .id' (by polytime) hinit hstep (fun p _ acc ↦ acc.length = p.fst.fst.length)
    (fun p ↦ greedyPackMask_mt_and_len.right p.fst)
    (fun p _ acc k₀ _ hinv ↦ by
      dsimp only [id_eq, fptasOuterStepM]
      set pre := (List.range p.fst.fst.length).map fun j ↦ ult (rankOf p.fst.fst j) k₀
      by_cases hc : band (ble (maskSum p.fst.fst pre) p.fst.snd)
          (blt p.fst.snd (u2b (kParam p.snd + 1) * getNat p.fst.fst (invOf p.fst.fst k₀))) = true
      · rw [ite_eq_left hc]
        have hpreLen : pre.length = p.fst.fst.length := by simp [pre]
        exact length_fptasFoldMask _ _ _ _ _ hpreLen
          (length_fptasFoldMask _ _ _ _ _ hpreLen hinv)
      · rw [ite_eq_right hc]; exact hinv)
    hsz.polyBounded
    (fun _ _ _ _ hinv ↦ by simpa [Turing.MultiTapeTM.encBits_apply] using hinv.le)).left.of_enc_eq
      fun p ↦ by dsimp only [lbpFPTASMask, id_eq]

private lemma lbpFPTASMask_eq (x : PropInst) (kInv : ℕ) :
    lbpFPTASMask (propToPair x, kInv) =
      encodeFinsetMask ⟨x.fst, lbpFPTAS x.snd.fst x.snd.snd kInv⟩ := by
  rcases x with ⟨n, w, c⟩
  dsimp only [lbpFPTASMask, propToPair]
  rw [List.length_ofFn, lbpFPTAS_eq_foldl,
    show (List.ofFn w, c) = propToPair ⟨n, w, c⟩ from rfl, greedyPackMask_eq ⟨n, w, c⟩]
  have hinv : ∀ (L : List (Fin n)) (S : Finset (Fin n)),
      (L.map Fin.val).foldl (fptasOuterStepM ((List.ofFn w, c), kInv)) (encodeFinsetMask ⟨n, S⟩) =
        encodeFinsetMask ⟨n, L.foldl (fptasOuterStep w c kInv) S⟩ := fun L ↦ by
    induction L with
    | nil => intro _; rfl
    | cons kf L ih =>
      intro S; simp only [List.map_cons, List.foldl_cons, fptasOuterStepM]
      rw [fptasOuterStep_def]
      have hK : kParam kInv = max 1 kInv := by
        dsimp only [kParam]
        by_cases h1 : 1 ≤ kInv
        · rw [ite_eq_left (by simp [ule, h1]), max_eq_right h1]
        · rw [ite_eq_right (by simp [ule, h1]), max_eq_left (by omega)]
      set K := max 1 kInv
      have hpre : ((List.range (List.ofFn w).length).map fun j ↦
            ult (rankOf (List.ofFn w) j) kf.val) =
          encodeFinsetMask ⟨n, (prefixFin kf).image (sortInv true w)⟩ := by
        refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
        have hjn : j < n := by simpa using hj
        simp only [encodeFinsetMask_def, List.length_ofFn, List.getElem_map, List.getElem_range,
          List.getElem_finRange, Fin.cast_mk, ult, rankOf_ofFn w ⟨j, hjn⟩]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Finset.mem_image, mem_prefixFin, Fin.lt_def]
        refine ⟨fun h ↦ ⟨⟨sortRank true w ⟨j, hjn⟩, sortRank_lt true w ⟨j, hjn⟩⟩, h,
            ((sortRank_eq_iff_eq_sortInv true w ⟨j, hjn⟩ _).mp rfl).symm⟩,
          fun ⟨r, hr, hrj⟩ ↦ by rw [← hrj, sortInv_spec]; exact hr⟩
      have hwk0 : getNat (List.ofFn w) (invOf (List.ofFn w) kf.val) = w (sortInv true w kf) := by
        rw [invOf_ofFn, getNat_ofFn]
      rw [hK, hpre, hwk0, maskSum_encodeFinsetMask]
      by_cases hcond : totalWeight w ((prefixFin kf).image (sortInv true w)) ≤ c ∧
          c < (K + 1) * w (sortInv true w kf)
      · have hbt : band (ble (totalWeight w ((prefixFin kf).image (sortInv true w))) c)
            (blt c (u2b (K + 1) * w (sortInv true w kf))) = true := by
          simp [band, ble, blt, u2b, hcond]
        rw [ite_eq_left hbt, ite_eq_left hcond]
        have hq : bdiv (bsub (w (sortInv true w kf)) 1) (u2b (4 * K * K)) =
            (w (sortInv true w kf) - 1) / (4 * K * K) := rfl
        have hsc : bmax1 ((w (sortInv true w kf) - 1) / (4 * K * K)) =
            max 1 ((w (sortInv true w kf) - 1) / (4 * K * K)) := by
          dsimp only [bmax1]; set qv := (w (sortInv true w kf) - 1) / (4 * K * K)
          by_cases h1 : 1 ≤ qv
          · rw [ite_eq_left (by simp [ble, h1]), max_eq_right h1]
          · rw [ite_eq_right (by simp [ble, h1]), max_eq_left (by omega)]
        rw [hq, hsc, List.length_ofFn, fptasDPMask_eq, fptasDPMask_eq,
          fptasFoldMask_eq, fptasFoldMask_eq]
        exact ih _
      · have hbf : ¬ (band (ble (totalWeight w ((prefixFin kf).image (sortInv true w))) c)
            (blt c (u2b (K + 1) * w (sortInv true w kf))) = true) := by
          intro h; apply hcond
          dsimp only [band, ble, blt] at h
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
          exact h
        rw [ite_eq_right hbf, ite_eq_right hcond]; exact ih S
  rw [← map_val_finRange n]; exact hinv (List.finRange n) (greedyPack w c)

private lemma lbpFPTAS_to_mask :
    ComputableInPolyTime (encodeProdList encodePropKnapsack unaryUnit) id
      (fun p : PropInst × ℕ ↦ lbpFPTASMask (propToPair p.fst, p.snd)) :=
  ((pfst.comp propToPair_poly).prodMk psnd).comp
    (computableInPolyTime_of_cslib (eb := id) lbpFPTASMask_mt)

/-- `lbpFPTAS` is computable in deterministic polynomial time into `encodeFinsetNat` when
the inverse accuracy `kInv` is supplied in unary. -/
theorem computableInPolyTime_lbpFPTAS :
    ComputableInPolyTime (encodeProdList encodePropKnapsack unaryUnit) encodeFinsetNat
      (fun p : (Σ n : ℕ, (Fin n → ℕ) × ℕ) × ℕ ↦
        (lbpFPTAS p.1.2.1 p.1.2.2 p.2).map Fin.valEmbedding) :=
  of_mask_finsetNat lbpFPTAS_to_mask fun p ↦ lbpFPTASMask_eq p.fst p.snd

/-- `lbpFPTAS` is computable in deterministic polynomial time into `encodeFinsetMask` when
the inverse accuracy `kInv` is supplied in unary. -/
theorem computableInPolyTime_lbpFPTAS_mask :
    ComputableInPolyTime (encodeProdList encodePropKnapsack unaryUnit) encodeFinsetMask
      (fun p : (Σ n : ℕ, (Fin n → ℕ) × ℕ) × ℕ ↦ ⟨p.1.1, lbpFPTAS p.1.2.1 p.1.2.2 p.2⟩) :=
  computableInPolyTime_of_encode_eq lbpFPTAS_to_mask fun p ↦ (lbpFPTASMask_eq p.fst p.snd).symm

/-- Concrete multi-item non-vacuity benchmark witnessing `greedyPack`, `greedyCover`,
`maxGreedy`, `lbpFourThirdsApprox`, and `lbpFPTAS` simultaneously. -/
theorem proportionalApprox_witness :
    let w : Fin 3 → ℕ := ![2, 3, 4]
    let wCov : Fin 3 → ℕ := ![5, 4, 4]
    greedyPack w 5 = {0, 1} ∧
    IsMaximalPacking w 5 (greedyPack w 5) ∧
    greedyCover wCov 5 = {1, 2} ∧
    IsMinimalCover wCov 5 (greedyCover wCov 5) ∧
    maxGreedy wCov 5 = {0} ∧
    IsCoverApprox wCov (fun i ↦ (wCov i : ℝ)) 5 2 (maxGreedy wCov 5) ∧
    IsMaximalPacking w 5 (lbpFourThirdsApprox w 5) ∧
    IsPackApprox w (fun i ↦ (w i : ℝ)) 5 (4 / 3 : ℝ) (lbpFourThirdsApprox w 5) ∧
    IsMaximalPacking w 5 (lbpFPTAS w 5 1) ∧
    IsPackApprox w (fun i ↦ (w i : ℝ)) 5 2 (lbpFPTAS w 5 1) := by
  intro w wCov
  have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> decide
  have hwCov_sum : 5 ≤ totalWeight wCov Finset.univ := by
    simp [totalWeight_def, Fin.sum_univ_three, wCov]
  have hgp : greedyPack w 5 = {0, 1} := by
    rw [greedyPack_def, show List.finRange 3 = [0, 1, 2] by decide]
    simp only [List.foldl_cons, List.foldl_nil, totalWeight_empty, zero_add, Fin.isValue,
      insert_empty_eq]
    decide
  have hgc : greedyCover wCov 5 = {1, 2} := by
    rw [greedyCover_def, show List.finRange 3 = [0, 1, 2] by decide,
      show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
    simp only [List.foldl_cons, List.foldl_nil, Fin.isValue]
    decide
  have hmg : maxGreedy wCov 5 = {0} := by
    rw [maxGreedy_def]; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h0 : totalWeight wCov (Finset.univ.filter fun j : Fin 3 ↦
        wCov 0 < wCov j ∨ wCov 0 = wCov j ∧ j < 0) < 5 := by
      rw [show (Finset.univ.filter fun j : Fin 3 ↦
        wCov 0 < wCov j ∨ wCov 0 = wCov j ∧ j < 0) = ∅ by decide, totalWeight_empty]; decide
    have h1 : ¬ totalWeight wCov (Finset.univ.filter fun j : Fin 3 ↦
        wCov 1 < wCov j ∨ wCov 1 = wCov j ∧ j < 1) < 5 := by
      rw [show (Finset.univ.filter fun j : Fin 3 ↦
        wCov 1 < wCov j ∨ wCov 1 = wCov j ∧ j < 1) = {0} by decide, totalWeight_singleton]
      simp [wCov]
    have h2 : ¬ totalWeight wCov (Finset.univ.filter fun j : Fin 3 ↦
        wCov 2 < wCov j ∨ wCov 2 = wCov j ∧ j < 2) < 5 := by
      rw [show (Finset.univ.filter fun j : Fin 3 ↦
        wCov 2 < wCov j ∨ wCov 2 = wCov j ∧ j < 2) = {0, 1} by decide,
        totalWeight_insert wCov (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
        totalWeight_singleton]; simp [wCov]
    rcases i with ⟨_ | _ | _ | k, hk⟩
    · exact ⟨fun _ ↦ by simp, fun _ ↦ h0⟩
    · exact ⟨fun h ↦ absurd h h1, fun h ↦ by simp at h⟩
    · exact ⟨fun h ↦ absurd h h2, fun h ↦ by simp at h⟩
    · omega
  refine ⟨hgp, isMaximalPacking_greedyPack w 5, hgc, isMinimalCover_greedyCover wCov 5 hwCov_sum,
    hmg, isCoverApprox_two_maxGreedy wCov hwCov_sum, isMaximalPacking_lbpFourThirdsApprox w 5,
    isPackApprox_lbpFourThirdsApprox w hw 5, isMaximalPacking_lbpFPTAS w 5 1, ?_⟩
  have h := isPackApprox_lbpFPTAS w hw 5 (kInv := 1) le_rfl; norm_num at h; exact h

end Complexity

end Optimization
