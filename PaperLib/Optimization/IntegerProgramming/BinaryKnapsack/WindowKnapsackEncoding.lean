module

public import PaperLib.Computability.Complexity.BinaryArithmetic
public import PaperLib.Optimization.IntegerProgramming.BinaryKnapsack.WindowKnapsack

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Ring

/-!
# Binary-Unary Encodings and Token Primitives for Window Knapsack

Formalizes the binary-unary problem encodings, subset-mask conversions, prefix-free list token
decoding primitives, and fixed-width dynamic-programming cell encodings used in the
polynomial-time computability proofs for Xu's window knapsack FPTAS.

## Main definitions

- **Subset masks and instance encodings**: `PaperLib.Optimization.finsetToMask`,
  `PaperLib.Optimization.encodeOptBoolList`, `PaperLib.Optimization.windowKnapsackApproxList`,
  `PaperLib.Optimization.windowKnapsackBetaRatApproxList`,
  `PaperLib.Optimization.encodeWindowKnapsack`, `PaperLib.Optimization.encodeWindowBetaRat`.
- **Binary token decoding and DP cell operations**: `PaperLib.Optimization.tokIdx`,
  `PaperLib.Optimization.encCount`, `PaperLib.Optimization.encItemBits`,
  `PaperLib.Optimization.binToBoundedNat`, `PaperLib.Optimization.encodeEntryBits`,
  `PaperLib.Optimization.encodeCellBits`, `PaperLib.Optimization.updateEntryBits`.

## Main results

- `PaperLib.Optimization.finsetToMask_injective`,
  `PaperLib.Optimization.encodeOptBoolList_injective`,
  `PaperLib.Optimization.encodeWindowKnapsack_injective`,
  `PaperLib.Optimization.encodeWindowBetaRat_injective`.
- `PaperLib.Optimization.computableInPolyTime_tokIdx`,
  `PaperLib.Optimization.computableInPolyTime_encCount`,
  `PaperLib.Optimization.computableInPolyTime_encItemBits`,
  `PaperLib.Optimization.computableInPolyTime_binToBoundedNat`,
  `PaperLib.Optimization.updateEntryBits_eq`.

## References

- M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*,
  Springer (1993), DOI `10.1007/978-3-642-78240-4`.
- E. L. Lawler, *Fast Approximation Algorithms for Knapsack Problems*, Mathematics of Operations
  Research 4(4) (1979), 339–356, DOI `10.1287/moor.4.4.339`.
-/

public section

namespace PaperLib.Optimization

open _root_.Optimization
open Computability

section Encodings

private abbrev idB : List Bool → List Bool := id

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pbinLe {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ binLe (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binLe

private lemma encodeProdList_injective {α β αΓ βΓ : Type} {ea : α → List αΓ}
    {eb : β → List βΓ} (hea : Function.Injective ea) (heb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  intro x y h
  have h1 : ea x.1 = ea y.1 := by
    have hl := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeProdList_def, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hl
  have h2 : eb x.2 = eb y.2 := by
    have hr := congrArg (List.filterMap Sum.getRight?) h
    simpa [encodeProdList_def, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hr
  exact Prod.ext (hea h1) (heb h2)

private lemma unaryUnit_injective : Function.Injective unaryUnit := fun _ _ h ↦ by
  simpa [length_unaryUnit] using congrArg List.length h

/-- Length-`n` Boolean indicator mask of a finite subset `S : Finset (Fin n)`. -/
def finsetToMask (n : ℕ) (S : Finset (Fin n)) : List Bool :=
  (List.finRange n).map fun i ↦ decide (i ∈ S)

/-- Definitional unfolding lemma for `PaperLib.Optimization.finsetToMask`. -/
lemma finsetToMask_def (n : ℕ) (S : Finset (Fin n)) :
    finsetToMask n S = (List.finRange n).map fun i ↦ decide (i ∈ S) := by rfl

/-- Exact length `n` of `finsetToMask n S`. -/
@[simp, grind =] lemma length_finsetToMask (n : ℕ) (S : Finset (Fin n)) :
    (finsetToMask n S).length = n := by simp [finsetToMask_def]

/-- Indexed bit lookup on `finsetToMask n S`. -/
lemma getD_finsetToMask (n : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    (finsetToMask n S).getD i.1 false = decide (i ∈ S) := by
  rw [finsetToMask_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]; simp

/-- Injectivity of `finsetToMask n`. -/
theorem finsetToMask_injective (n : ℕ) : Function.Injective (finsetToMask n) := by
  intro S₁ S₂ h; ext i
  have hi := congrArg (fun l : List Bool ↦ l.getD i.1 false) h
  rw [getD_finsetToMask, getD_finsetToMask, decide_eq_decide] at hi; exact hi

/-- Prefix-free Boolean list encoding of `Option (List Bool)`: `[]` / `true :: xs`. -/
def encodeOptBoolList : Option (List Bool) → List Bool | none => [] | some xs => true :: xs

/-- Definitional unfolding lemma for `PaperLib.Optimization.encodeOptBoolList`. -/
lemma encodeOptBoolList_def (o : Option (List Bool)) :
    encodeOptBoolList o = match o with | none => [] | some xs => true :: xs := by
  cases o <;> rfl

/-- Evaluation of `encodeOptBoolList` on `none`. -/
lemma encodeOptBoolList_none : encodeOptBoolList none = [] := by rfl

/-- Evaluation of `encodeOptBoolList` on `some xs`. -/
lemma encodeOptBoolList_some (xs : List Bool) : encodeOptBoolList (some xs) = true :: xs := by rfl

/-- Injectivity of `PaperLib.Optimization.encodeOptBoolList`. -/
theorem encodeOptBoolList_injective : Function.Injective encodeOptBoolList := by
  intro o₁ o₂ h
  cases o₁ <;> cases o₂ <;> simp only [encodeOptBoolList] at h <;> cases h <;> rfl

/-- List-input wrapper for `windowKnapsackApproxCapped`. -/
def windowKnapsackApproxList (ws vs : List ℕ) (L c kInv R : ℕ) : Option (List Bool) :=
  if h : ws.length = vs.length then
    (windowKnapsackApproxCapped (fun i : Fin ws.length ↦ ws[i])
      (fun i : Fin ws.length ↦ vs[i.1]'(h ▸ i.2)) L c kInv R).map (finsetToMask ws.length)
  else none

/-- Definitional unfolding lemma for `PaperLib.Optimization.windowKnapsackApproxList`. -/
lemma windowKnapsackApproxList_def (ws vs : List ℕ) (L c kInv R : ℕ) :
    windowKnapsackApproxList ws vs L c kInv R =
      if h : ws.length = vs.length then
        (windowKnapsackApproxCapped (fun i : Fin ws.length ↦ ws[i])
          (fun i : Fin ws.length ↦ vs[i.1]'(h ▸ i.2)) L c kInv R).map
          (finsetToMask ws.length)
      else none := by rfl

/-- List-input wrapper for `windowKnapsackBetaRatApprox`. -/
def windowKnapsackBetaRatApproxList (ws vs : List ℕ) (c num den kInv rInv : ℕ) :
    Option (List Bool) :=
  if h : ws.length = vs.length then
    (windowKnapsackBetaRatApprox (fun i : Fin ws.length ↦ ws[i])
      (fun i : Fin ws.length ↦ vs[i.1]'(h ▸ i.2)) c num den kInv rInv).map
      (finsetToMask ws.length)
  else none

/-- Definitional unfolding lemma for `PaperLib.Optimization.windowKnapsackBetaRatApproxList`. -/
lemma windowKnapsackBetaRatApproxList_def (ws vs : List ℕ) (c num den kInv rInv : ℕ) :
    windowKnapsackBetaRatApproxList ws vs c num den kInv rInv =
      if h : ws.length = vs.length then
        (windowKnapsackBetaRatApprox (fun i : Fin ws.length ↦ ws[i])
          (fun i : Fin ws.length ↦ vs[i.1]'(h ▸ i.2)) c num den kInv rInv).map
          (finsetToMask ws.length)
      else none := by rfl

/-- Canonical binary-unary input encoding for `windowKnapsackApproxList`. -/
def encodeWindowKnapsack (x : ((List ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) :
    List (((Bool ⊕ Bool) ⊕ (Bool ⊕ Bool)) ⊕ (Unit ⊕ Unit)) :=
  encodeProdList
    (encodeProdList (encodeProdList encodeBinaryNatList encodeBinaryNatList)
      (encodeProdList encodeBinaryNat encodeBinaryNat))
    (encodeProdList unaryUnit unaryUnit) x

/-- Definitional unfolding lemma for `PaperLib.Optimization.encodeWindowKnapsack`. -/
lemma encodeWindowKnapsack_def (x : ((List ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) :
    encodeWindowKnapsack x = encodeProdList
      (encodeProdList (encodeProdList encodeBinaryNatList encodeBinaryNatList)
        (encodeProdList encodeBinaryNat encodeBinaryNat))
      (encodeProdList unaryUnit unaryUnit) x := by rfl

/-- Injectivity of `PaperLib.Optimization.encodeWindowKnapsack`. -/
theorem encodeWindowKnapsack_injective : Function.Injective encodeWindowKnapsack :=
  encodeProdList_injective
    (encodeProdList_injective
      (encodeProdList_injective encodeBinaryNatList_injective encodeBinaryNatList_injective)
      (encodeProdList_injective encodeBinaryNat_injective encodeBinaryNat_injective))
    (encodeProdList_injective unaryUnit_injective unaryUnit_injective)

/-- Canonical binary-unary input encoding for `windowKnapsackBetaRatApproxList`. -/
def encodeWindowBetaRat (x : ((List ℕ × List ℕ) × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)) :
    List (((Bool ⊕ Bool) ⊕ (Bool ⊕ (Bool ⊕ Bool))) ⊕ (Unit ⊕ Unit)) :=
  encodeProdList
    (encodeProdList (encodeProdList encodeBinaryNatList encodeBinaryNatList)
      (encodeProdList encodeBinaryNat (encodeProdList encodeBinaryNat encodeBinaryNat)))
    (encodeProdList unaryUnit unaryUnit) x

/-- Definitional unfolding lemma for `PaperLib.Optimization.encodeWindowBetaRat`. -/
lemma encodeWindowBetaRat_def (x : ((List ℕ × List ℕ) × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)) :
    encodeWindowBetaRat x = encodeProdList
      (encodeProdList (encodeProdList encodeBinaryNatList encodeBinaryNatList)
        (encodeProdList encodeBinaryNat (encodeProdList encodeBinaryNat encodeBinaryNat)))
      (encodeProdList unaryUnit unaryUnit) x := by rfl

/-- Injectivity of `PaperLib.Optimization.encodeWindowBetaRat`. -/
theorem encodeWindowBetaRat_injective : Function.Injective encodeWindowBetaRat :=
  encodeProdList_injective
    (encodeProdList_injective
      (encodeProdList_injective encodeBinaryNatList_injective encodeBinaryNatList_injective)
      (encodeProdList_injective encodeBinaryNat_injective
        (encodeProdList_injective encodeBinaryNat_injective encodeBinaryNat_injective)))
    (encodeProdList_injective unaryUnit_injective unaryUnit_injective)

end Encodings

section TokenAndCellPrimitives

/-- Two bit-strings with equal `binVal` produce identical width-`W` right-padded bit-strings. -/
theorem padBitsRight_eq_of_binVal {W : ℕ} {xs ys : List Bool} (h : binVal xs = binVal ys) :
    padBitsRight W xs = padBitsRight W ys := by
  have hbit : ∀ (zs : List Bool) (j : ℕ), zs.getD j false = (binVal zs).testBit j := fun zs ↦ by
    induction zs with
    | nil => intro j; simp
    | cons b zs ih =>
      intro j; rw [binVal_cons]; cases j with
      | zero => cases b <;> simp
      | succ j' =>
        rw [List.getD_cons_succ, ih j', Nat.testBit_succ]; congr 1
        cases b <;> simp; omega
  have hgp : ∀ (zs : List Bool) (i : ℕ) (hi : i < (padBitsRight W zs).length),
      (padBitsRight W zs)[i]'hi = zs.getD i false := fun zs i hi ↦ by
    rw [length_padBitsRight] at hi; simp only [padBitsRight_def, List.getD_eq_getElem?_getD]
    by_cases hix : i < zs.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take,
        List.getElem?_eq_getElem hix, Option.getD_some]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate,
        List.getElem?_eq_none (by omega), Option.getD_none]
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [hgp, hgp, hbit, hbit, h]

/-- Right-padding `binAdd (padBitsRight W (encodeBinaryNat m)) bs` agrees with
`padBitsRight W (encodeBinaryNat (m + binVal bs))` whenever `m + binVal bs < 2 ^ W`. -/
theorem padBitsRight_binAdd_encode {W m : ℕ} {bs : List Bool} (hm : m + binVal bs < 2 ^ W) :
    padBitsRight W (binAdd (padBitsRight W (encodeBinaryNat m)) bs) =
      padBitsRight W (encodeBinaryNat (m + binVal bs)) :=
  padBitsRight_eq_of_binVal (by
    rw [binVal_binAdd, binVal_padBitsRight (by rw [binVal_encodeBinaryNat]; omega),
      binVal_encodeBinaryNat, binVal_encodeBinaryNat])

/-- Reading the left and right slices of a concatenated bit-string pair `L₁ ++ L₂`. -/
theorem readSlice_pair (L₁ L₂ : List Bool) :
    readSlice (L₁ ++ L₂) 0 L₁.length = L₁ ∧ readSlice (L₁ ++ L₂) L₁.length L₂.length = L₂ := by
  refine ⟨List.ext_getElem (by simp) fun i hi _ ↦ ?_, List.ext_getElem (by simp) fun i hi _ ↦ ?_⟩
  · rw [length_readSlice] at hi
    simp [readSlice_def, List.getD_eq_getElem?_getD, List.getElem?_append_left hi, hi]
  · rw [length_readSlice] at hi
    simp [readSlice_def, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega : L₁.length ≤ L₁.length + i),
      List.getElem?_eq_getElem hi]

/-- Shifting a slice start index by `1` over a cons bit equals reading from the tail. -/
theorem readSlice_cons_shift (b : Bool) (xs : List Bool) (s l : ℕ) :
    readSlice (b :: xs) (s + 1) l = readSlice xs s l := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [length_readSlice] at hi
  simp only [readSlice_def, List.getElem_map, List.getElem_range,
    show s + 1 + i = (s + i) + 1 by omega, List.getD_cons_succ]

private lemma encBitPairs_getD (bs r : List Bool) (q : ℕ) :
    (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
    (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
  induction bs generalizing q with
  | nil => exact ⟨fun h ↦ by simp at h, by simp⟩
  | cons b bs ihb =>
    refine ⟨fun hq ↦ ?_, ?_⟩
    · cases q with
      | zero => simp
      | succ q' =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append]
        have h1 : 2 * (q' + 1) = 2 * q' + 2 := by omega
        have h2 : 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 := by omega
        rw [h2, h1, List.getD_cons_succ, List.getD_cons_succ]
        exact (ihb q').1 (by simp at hq; omega)
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]
      rw [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega,
        List.getD_cons_succ, List.getD_cons_succ]
      exact (ihb q).2

private lemma encodeBinaryNatList_getD_cons (d : ℕ) (l : List ℕ) (q : ℕ) :
    (encodeBinaryNatList (d :: l)).length / 2 =
      (encodeBinaryNat d).length + 1 + (encodeBinaryNatList l).length / 2 ∧
    (q < (encodeBinaryNat d).length →
      (encodeBinaryNatList (d :: l)).getD (2 * q) false = true ∧
      (encodeBinaryNatList (d :: l)).getD (2 * q + 1) false = (encodeBinaryNat d).getD q false) ∧
    (encodeBinaryNatList (d :: l)).getD (2 * (encodeBinaryNat d).length) false = false ∧
    (encodeBinaryNatList (d :: l)).getD (2 * ((encodeBinaryNat d).length + 1 + q)) false =
      (encodeBinaryNatList l).getD (2 * q) false ∧
    (encodeBinaryNatList (d :: l)).getD (2 * ((encodeBinaryNat d).length + 1 + q) + 1) false =
      (encodeBinaryNatList l).getD (2 * q + 1) false := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length :=
    fun bs ↦ by induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have hev : ∀ ds, (encodeBinaryNatList ds).length % 2 = 0 := fun ds ↦ by
    induction ds with
    | nil => rw [encodeBinaryNatList_nil]; rfl
    | cons _ _ ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  rw [encodeBinaryNatList_cons, List.append_assoc]
  set bs := encodeBinaryNat d; set tail := [false, false] ++ encodeBinaryNatList l
  refine ⟨by rw [List.length_append, List.length_append, hfm]; have := hev l; simp; omega,
    (encBitPairs_getD bs tail q).1, ?_, ?_, ?_⟩
  · have h0 := (encBitPairs_getD bs tail 0).2; rw [Nat.add_zero] at h0; rw [h0]; rfl
  · have h1 := (encBitPairs_getD bs tail (2 + 2 * q)).2
    rw [show 2 * (bs.length + 1 + q) = 2 * bs.length + (2 + 2 * q) by omega, h1]
    simp [tail, show 2 + 2 * q = (2 * q + 1) + 1 by omega]
  · have h2 := (encBitPairs_getD bs tail (3 + 2 * q)).2
    rw [show 2 * (bs.length + 1 + q) + 1 = 2 * bs.length + (3 + 2 * q) by omega, h2]
    simp [tail, show 3 + 2 * q = (2 * q + 2) + 1 by omega,
      show 2 * q + 2 = (2 * q + 1) + 1 by omega]

/-- Number of separator pairs `(false, *)` preceding pair index `p` in `L`. -/
def tokIdx (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length

/-- Definitional unfolding lemma for `PaperLib.Optimization.tokIdx`. -/
lemma tokIdx_def (L : List Bool) (p : ℕ) :
    tokIdx L p = ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length := by rfl

/-- Number of tokens encoded in a bit-pair list `L`. -/
def encCount (L : List Bool) : ℕ := tokIdx L (L.length / 2)

/-- Definitional unfolding lemma for `PaperLib.Optimization.encCount`. -/
lemma encCount_def (L : List Bool) : encCount L = tokIdx L (L.length / 2) := by rfl

/-- Raw LSB-first bit-string of the `k`-th item in a bit-pair list `L`. -/
def encItemBits (L : List Bool) (k : ℕ) : List Bool :=
  (List.range (L.length / 2)).flatMap fun p ↦
    if L.getD (2 * p) false && decide (tokIdx L p = k) then [L.getD (2 * p + 1) false] else []

/-- Definitional unfolding lemma for `PaperLib.Optimization.encItemBits`. -/
lemma encItemBits_def (L : List Bool) (k : ℕ) :
    encItemBits L k = (List.range (L.length / 2)).flatMap fun p ↦
      if L.getD (2 * p) false && decide (tokIdx L p = k) then [L.getD (2 * p + 1) false]
      else [] := by rfl

private lemma list_range_add_aux (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma tokIdx_cons (d : ℕ) (ds : List ℕ) :
    (∀ p ≤ (encodeBinaryNat d).length, tokIdx (encodeBinaryNatList (d :: ds)) p = 0) ∧
    (∀ q, tokIdx (encodeBinaryNatList (d :: ds)) ((encodeBinaryNat d).length + 1 + q) =
      1 + tokIdx (encodeBinaryNatList ds) q) := by
  let m := (encodeBinaryNat d).length; let L := encodeBinaryNatList (d :: ds)
  have hc := encodeBinaryNatList_getD_cons d ds
  have hz : ∀ p ≤ m, ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length = 0 :=
    fun p hp ↦ List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun q hq ↦ by
      rw [((hc q).2.1 (by have := List.mem_range.mp hq; omega)).1]; simp)
  refine ⟨hz, fun q ↦ ?_⟩
  rw [tokIdx, list_range_add_aux (m + 1), List.range_succ, List.filter_append,
    List.filter_append, List.length_append, List.length_append, hz m le_rfl, Nat.zero_add,
    List.filter_singleton, (hc 0).2.2.1, List.filter_map, List.length_map, tokIdx]
  simp only [Bool.not_false]; congr 2
  exact List.filter_congr fun r _ ↦ by dsimp only [Function.comp_def]; rw [(hc r).2.2.2.1]

/-- `encCount` recovers the exact list length from `encodeBinaryNatList ds`. -/
theorem encCount_encodeBinaryNatList (ds : List ℕ) :
    encCount (encodeBinaryNatList ds) = ds.length := by
  induction ds with
  | nil => simp [encCount, tokIdx]
  | cons d ds ih =>
    rw [encCount, (encodeBinaryNatList_getD_cons d ds 0).1, (tokIdx_cons d ds).2,
      ← encCount, ih, List.length_cons, Nat.add_comm]

/-- `encItemBits` decodes to the `k`-th entry `ds.getD k 0` under `binVal`. -/
theorem encItemBits_encodeBinaryNatList (ds : List ℕ) (k : ℕ) :
    binVal (encItemBits (encodeBinaryNatList ds) k) = ds.getD k 0 := by
  have hread : ∀ ds k,
      encItemBits (encodeBinaryNatList ds) k = encodeBinaryNat (ds.getD k 0) := by
    intro ds; induction ds with
    | nil => intro _; simp [encItemBits, encodeBinaryNat_zero]
    | cons d ds ih =>
      intro k; let m := (encodeBinaryNat d).length; let L := encodeBinaryNatList (d :: ds)
      have hc := encodeBinaryNatList_getD_cons d ds; have hti := tokIdx_cons d ds
      rw [encItemBits, (hc 0).1, list_range_add_aux (m + 1), List.range_succ, List.flatMap_append,
        List.flatMap_append, List.flatMap_map, List.flatMap_singleton, (hc 0).2.2.1]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      have hpre : (List.range m).flatMap (fun p ↦ if L.getD (2 * p) false &&
          decide (tokIdx L p = k) then [L.getD (2 * p + 1) false] else []) =
          if k = 0 then encodeBinaryNat d else [] := by
        by_cases hk0 : k = 0
        · subst hk0; rw [ite_eq_left rfl]
          have hcongr : (List.range m).flatMap (fun p ↦ if L.getD (2 * p) false &&
              decide (tokIdx L p = 0) then [L.getD (2 * p + 1) false] else []) =
              (List.range m).map fun p ↦ (encodeBinaryNat d).getD p false := by
            rw [← List.flatMap_singleton' (List.map (fun p ↦ (encodeBinaryNat d).getD p false)
              (List.range m)), List.flatMap_map]
            refine List.flatMap_congr fun p hp ↦ ?_
            have hp' : p < m := List.mem_range.mp hp
            rw [((hc p).2.1 hp').1, ((hc p).2.1 hp').2, hti.1 p hp'.le]; rfl
          rw [hcongr]
          exact List.ext_getElem (by simp [m]) fun i hi _ ↦ by
            simp only [List.length_map, List.length_range] at hi
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [m] using hi)]
        · rw [ite_eq_right hk0, List.flatMap_eq_nil_iff]
          intro p hp; rw [hti.1 p (by have := List.mem_range.mp hp; omega),
            decide_eq_false (Ne.symm hk0), Bool.and_false]; rfl
      have hpost : (List.range ((encodeBinaryNatList ds).length / 2)).flatMap (fun x ↦
          if L.getD (2 * (m + 1 + x)) false && decide (tokIdx L (m + 1 + x) = k) then
            [L.getD (2 * (m + 1 + x) + 1) false] else []) =
          if k = 0 then [] else encItemBits (encodeBinaryNatList ds) (k - 1) := by
        by_cases hk0 : k = 0
        · subst hk0; rw [ite_eq_left rfl, List.flatMap_eq_nil_iff]; intro q _; rw [hti.2 q]; simp
        · rw [ite_eq_right hk0, encItemBits]; refine List.flatMap_congr fun q _ ↦ ?_
          rw [(hc q).2.2.2.1, (hc q).2.2.2.2, hti.2 q,
            show decide (1 + tokIdx (encodeBinaryNatList ds) q = k) =
              decide (tokIdx (encodeBinaryNatList ds) q = k - 1) by
                simp only [decide_eq_decide]; omega]
      rw [hpre, hpost]; cases k with | zero => simp | succ k' => simp [ih k']
  rw [hread, binVal_encodeBinaryNat]

/-- Length of `encItemBits L k` is at most `L.length`. -/
theorem length_encItemBits_le (L : List Bool) (k : ℕ) :
    (encItemBits L k).length ≤ L.length := by
  have hsub : (encItemBits L k).length ≤ ((List.range (L.length / 2)).map fun _ ↦ 1).sum := by
    rw [encItemBits, List.length_flatMap]
    exact List.sum_le_sum fun _ _ ↦ by split_ifs <;> simp
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, List.length_range] at hsub
  omega

/-- Each element's binary encoding length is bounded by the encoded list length. -/
theorem encodeBinaryNat_length_le_encList {ds : List ℕ} {x : ℕ} (hx : x ∈ ds) :
    (encodeBinaryNat x).length ≤ (encodeBinaryNatList ds).length := by
  induction ds with
  | nil => cases hx
  | cons a as ih =>
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append]
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hfm : ∀ bs : List Bool, bs.length ≤ (bs.flatMap fun b ↦ [true, b]).length :=
        fun bs ↦ by induction bs with | nil => simp | cons _ _ ihb => simp; omega
      have := hfm (encodeBinaryNat x); omega
    · have := ih hx'; omega

/-- Polynomial-time computability of `tokIdx`. -/
theorem computableInPolyTime_tokIdx :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ tokIdx p.1 p.2) :=
  psnd.count_lt (pgetD (pfst.comp pfst) (pmul (pconst 2) psnd)).not

/-- Polynomial-time computability of `encCount`. -/
theorem computableInPolyTime_encCount :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit encCount :=
  ((computableInPolyTime_id idB).prodMk
    (pdiv (computableInPolyTime_length idB) (pconst 2))).comp computableInPolyTime_tokIdx

/-- Polynomial-time computability of `encItemBits`. -/
theorem computableInPolyTime_encItemBits :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ encItemBits p.1 p.2) := by
  let enc := encodeProdList idB unaryUnit
  have hB : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.length / 2) :=
    pdiv (pfst.comp (computableInPolyTime_length idB)) (pconst 2)
  have hL : ComputableInPolyTime (encodeProdList enc unaryUnit) idB (fun q ↦ q.1.1) :=
    pfst.comp pfst
  have hcond := (pgetD hL (pmul (pconst 2) psnd)).and
    (peq ((hL.prodMk psnd).comp computableInPolyTime_tokIdx) (pfst.comp psnd))
  have hbit := (pgetD hL (padd (pmul (pconst 2) psnd) (pconst 1))).comp
    computableInPolyTime_list_encodeBool_to_list
  exact (hB.build_flatMap_bool (ComputableInPolyTime.ite hcond hbit (pconst []))).of_eq
    fun _ ↦ rfl

/-- Bounded unary conversion of a binary list `bs` via counting `m < bound` with `m + 1 ≤ bs`. -/
def binToBoundedNat (bound : ℕ) (bs : List Bool) : ℕ :=
  ((List.range bound).filter fun m ↦ binLe (binOfUnary (m + 1)) bs).length

/-- Definitional unfolding lemma for `PaperLib.Optimization.binToBoundedNat`. -/
lemma binToBoundedNat_def (bound : ℕ) (bs : List Bool) :
    binToBoundedNat bound bs =
      ((List.range bound).filter fun m ↦ binLe (binOfUnary (m + 1)) bs).length := by rfl

/-- `binToBoundedNat bound bs = binVal bs` whenever `binVal bs ≤ bound`. -/
theorem binToBoundedNat_eq {bound : ℕ} {bs : List Bool} (h : binVal bs ≤ bound) :
    binToBoundedNat bound bs = binVal bs := by
  dsimp only [binToBoundedNat]; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  have h1 : (List.range (binVal bs)).filter (fun m ↦ binLe (binOfUnary (m + 1)) bs) =
      List.range (binVal bs) := List.filter_eq_self.mpr fun m hm ↦ by
    rw [binLe_eq_decide, binVal_binOfUnary, decide_eq_true_eq]; exact List.mem_range.mp hm
  have h2 : ((List.range d).map (binVal bs + ·)).filter (fun m ↦ binLe (binOfUnary (m + 1)) bs) =
      [] := List.filter_eq_nil_iff.mpr fun m hm ↦ by
    rcases List.mem_map.mp hm with ⟨k, _, rfl⟩
    rw [binLe_eq_decide, binVal_binOfUnary]; simp; omega
  rw [hd, List.range_add, List.filter_append, h1, h2, List.append_nil, List.length_range]

/-- Polynomial-time computability of `binToBoundedNat`. -/
theorem computableInPolyTime_binToBoundedNat :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit
      (fun p ↦ binToBoundedNat p.1 p.2) :=
  pfst.count_lt
    (pbinLe ((padd psnd (pconst 1)).comp computableInPolyTime_binOfUnary) (pfst.comp psnd))

/-- Fixed-width `(1 + W + n)` bit-string encoding of a DP table entry. -/
def encodeEntryBits (W n : ℕ) : Option (ℕ × Finset (Fin n)) → List Bool
  | none => false :: List.replicate (W + n) false
  | some (wt, S) => true :: (padBitsRight W (encodeBinaryNat wt) ++ finsetToMask n S)

/-- Definitional unfolding lemma for `PaperLib.Optimization.encodeEntryBits`. -/
lemma encodeEntryBits_def (W n : ℕ) (e : Option (ℕ × Finset (Fin n))) :
    encodeEntryBits W n e = match e with
      | none => false :: List.replicate (W + n) false
      | some (wt, S) => true :: (padBitsRight W (encodeBinaryNat wt) ++ finsetToMask n S) := by
  cases e <;> rfl

/-- Evaluation of `encodeEntryBits` on `none`. -/
lemma encodeEntryBits_none (W n : ℕ) :
    encodeEntryBits W n none = false :: List.replicate (W + n) false := by rfl

/-- Evaluation of `encodeEntryBits` on `some (wt, S)`. -/
lemma encodeEntryBits_some (W n wt : ℕ) (S : Finset (Fin n)) :
    encodeEntryBits W n (some (wt, S)) =
      true :: (padBitsRight W (encodeBinaryNat wt) ++ finsetToMask n S) := by rfl

/-- Fixed bit-width `1 + W + n` of `encodeEntryBits W n e`. -/
theorem length_encodeEntryBits (W n : ℕ) (e : Option (ℕ × Finset (Fin n))) :
    (encodeEntryBits W n e).length = 1 + W + n := by
  cases e with
  | none => simp [encodeEntryBits]; omega
  | some p => rcases p with ⟨_, _⟩; simp [encodeEntryBits]; omega

/-- Fixed-width `2 * (1 + W + n)` bit-string encoding of a DP bucket cell `(min, max)`. -/
def encodeCellBits (W n : ℕ) (c : BucketCell n) : List Bool :=
  encodeEntryBits W n c.1 ++ encodeEntryBits W n c.2

/-- Definitional unfolding lemma for `PaperLib.Optimization.encodeCellBits`. -/
lemma encodeCellBits_def (W n : ℕ) (c : BucketCell n) :
    encodeCellBits W n c = encodeEntryBits W n c.1 ++ encodeEntryBits W n c.2 := by rfl

/-- Fixed bit-width `2 * (1 + W + n)` of `encodeCellBits W n c`. -/
theorem length_encodeCellBits (W n : ℕ) (c : BucketCell n) :
    (encodeCellBits W n c).length = 2 * (1 + W + n) := by
  simp [encodeCellBits, length_encodeEntryBits]; omega

/-- Bit-level `min`/`max` DP entry update corresponding to `pickEntryOpt`. -/
def updateEntryBits (isMin : Bool) (W n : ℕ) (skipE frE wj : List Bool) (r : ℕ) :
    List Bool :=
  let skV := skipE.getD 0 false; let skWt := readSlice skipE 1 W
  let frV := frE.getD 0 false; let frWt := readSlice frE 1 W; let frM := readSlice frE (1 + W) n
  let candWt := padBitsRight W (binAdd frWt wj); let candM := frM.set r true
  if !frV then skipE
  else if !skV then true :: (candWt ++ candM)
  else if (if isMin then !binLe skWt candWt else !binLe candWt skWt) then
    true :: (candWt ++ candM)
  else skipE

/-- Definitional unfolding lemma for `PaperLib.Optimization.updateEntryBits`. -/
lemma updateEntryBits_def (isMin : Bool) (W n : ℕ) (skipE frE wj : List Bool) (r : ℕ) :
    updateEntryBits isMin W n skipE frE wj r =
      (let skV := skipE.getD 0 false; let skWt := readSlice skipE 1 W
      let frV := frE.getD 0 false; let frWt := readSlice frE 1 W
      let frM := readSlice frE (1 + W) n
      let candWt := padBitsRight W (binAdd frWt wj); let candM := frM.set r true
      if !frV then skipE
      else if !skV then true :: (candWt ++ candM)
      else if (if isMin then !binLe skWt candWt else !binLe candWt skWt) then
        true :: (candWt ++ candM)
      else skipE) := by rfl

/-- Bit-level entry update matches `pickEntryOpt` on `encodeEntryBits`. -/
theorem updateEntryBits_eq {isMin : Bool} {W n : ℕ} {skipE frE : Option (ℕ × Finset (Fin n))}
    {wj : List Bool} {r : ℕ} (hr : r < n) (hsk : ∀ p, skipE = some p → p.1 < 2 ^ W)
    (hfr : ∀ p, frE = some p → p.1 + binVal wj < 2 ^ W) :
    updateEntryBits isMin W n (encodeEntryBits W n skipE) (encodeEntryBits W n frE) wj r =
      encodeEntryBits W n
        (pickEntryOpt isMin skipE (frE.map fun p ↦ (p.1 + binVal wj, insert ⟨r, hr⟩ p.2))) := by
  have hmask : ∀ S : Finset (Fin n),
      (finsetToMask n S).set r true = finsetToMask n (insert ⟨r, hr⟩ S) := fun S ↦ by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_set, length_finsetToMask] at hi; rw [List.getElem_set]
    by_cases hri : r = i
    · subst hri; simp [finsetToMask_def]
    · simp [finsetToMask_def, hri, Fin.ext_iff, eq_comm]
  have hread : ∀ wt S,
      readSlice (true :: (padBitsRight W (encodeBinaryNat wt) ++ finsetToMask n S)) 1 W =
        padBitsRight W (encodeBinaryNat wt) ∧
      readSlice (true :: (padBitsRight W (encodeBinaryNat wt) ++ finsetToMask n S)) (1 + W) n =
        finsetToMask n S := fun wt S ↦ by
    have hpair := readSlice_pair (padBitsRight W (encodeBinaryNat wt)) (finsetToMask n S)
    rw [length_padBitsRight, length_finsetToMask] at hpair
    rw [readSlice_cons_shift, show 1 + W = W + 1 by omega, readSlice_cons_shift]; exact hpair
  rcases frE with _ | ⟨fwt, fS⟩
  · cases skipE <;> simp [updateEntryBits, encodeEntryBits, pickEntryOpt_none_right]
  · have hpad := padBitsRight_binAdd_encode (W := W) (m := fwt) (bs := wj) (hfr (fwt, fS) rfl)
    rcases skipE with _ | ⟨swt, sS⟩
    · simp [updateEntryBits, encodeEntryBits, pickEntryOpt_none_left, hread, hpad, hmask]
    · have hvSk : binVal (padBitsRight W (encodeBinaryNat swt)) = swt := by
        rw [binVal_padBitsRight (by rw [binVal_encodeBinaryNat]; exact hsk (swt, sS) rfl),
          binVal_encodeBinaryNat]
      have hvCand : binVal (padBitsRight W (encodeBinaryNat (fwt + binVal wj))) =
          fwt + binVal wj := by
        rw [binVal_padBitsRight (by rw [binVal_encodeBinaryNat]; exact hfr (fwt, fS) rfl),
          binVal_encodeBinaryNat]
      dsimp only [updateEntryBits, encodeEntryBits, Option.map]
      rw [pickEntryOpt_some_some, (hread swt sS).1, (hread fwt fS).1, (hread fwt fS).2,
        hpad, hmask, binLe_eq_decide, binLe_eq_decide, hvSk, hvCand]
      cases isMin
      · by_cases hlt : swt < fwt + binVal wj
        · simp [hlt, show ¬ fwt + binVal wj ≤ swt by omega]
        · simp [hlt, show fwt + binVal wj ≤ swt by omega]
      · by_cases hlt : fwt + binVal wj < swt
        · simp [hlt, show ¬ swt ≤ fwt + binVal wj by omega]
        · simp [hlt, show swt ≤ fwt + binVal wj by omega]

private lemma range_succ_eq (m : ℕ) : List.range (m + 1) = 0 :: (List.range m).map Nat.succ := by
  induction m with
  | zero => rfl
  | succ k ihk =>
    conv_lhs => rw [List.range_succ, ihk]
    rw [List.range_succ, List.map_append]; rfl

/-- Reassembling fixed-width `cW` slices over `List.range xs.length` recovers `xs.flatMap f`. -/
theorem readSlice_flatMap_eq_self {α : Type*} (xs : List α) (f : α → List Bool) (cW : ℕ)
    (hf : ∀ x ∈ xs, (f x).length = cW) :
    (List.range xs.length).flatMap (fun idx ↦ readSlice (xs.flatMap f) (idx * cW) cW) =
      xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, range_succ_eq, List.flatMap_cons, List.flatMap_map, zero_mul]
    have hx : (f x).length = cW := hf x (List.mem_cons_self ..)
    have h0 : readSlice (f x ++ xs.flatMap f) 0 cW = f x := by
      simpa [hx] using (readSlice_pair (f x) (xs.flatMap f)).1
    have hsh : ∀ k, readSlice (f x ++ xs.flatMap f) ((k + 1) * cW) cW =
        readSlice (xs.flatMap f) (k * cW) cW := fun k ↦ by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      rw [length_readSlice] at hi
      simp only [readSlice_def, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
      have h1 : (k + 1) * cW = k * cW + cW := by ring
      rw [List.getElem?_append_right (by omega), hx]; congr 2; omega
    rw [h0]; congr 1; simp only [hsh]; exact ih fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)

/-- Reading the `idx`-th fixed-width `cW` slice from `xs.flatMap f` returns
`f (xs.getD idx d)`. -/
theorem readSlice_flatMap_getD {α : Type*} (xs : List α) (f : α → List Bool) (cW : ℕ)
    (hf : ∀ x ∈ xs, (f x).length = cW) {idx : ℕ} (hidx : idx < xs.length) (d : α) :
    readSlice (xs.flatMap f) (idx * cW) cW = f (xs.getD idx d) := by
  induction xs generalizing idx with
  | nil => simp at hidx
  | cons x xs ih =>
    cases idx with
    | zero => simpa [hf x (List.mem_cons_self ..)] using (readSlice_pair (f x) (xs.flatMap f)).1
    | succ idx' =>
      have hx : (f x).length = cW := hf x (List.mem_cons_self ..)
      have hsh : readSlice ((x :: xs).flatMap f) ((idx' + 1) * cW) cW =
          readSlice (xs.flatMap f) (idx' * cW) cW := by
        refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
        rw [length_readSlice] at hi
        simp only [List.flatMap_cons, readSlice_def, List.getElem_map, List.getElem_range,
          List.getD_eq_getElem?_getD]
        have h1 : (idx' + 1) * cW = idx' * cW + cW := by ring
        rw [List.getElem?_append_right (by omega), hx]; congr 2; omega
      rw [hsh]; exact ih (fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)) (by simp at hidx; omega)

end TokenAndCellPrimitives

end PaperLib.Optimization
