/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Braid.VirtualBraid.Presentation
public import TauCeti.KnotTheory.Markov.Basic

/-!
# Virtual Braid Words and Virtual Markov Equivalence

This module develops signed formal words in the classical and virtual crossing generators of
`VirtualBraidGroup n` and the virtual Markov equivalence relations governing virtual link
closures.

A `VirtualLetter n` is one of `sigmaPos i`, `sigmaNeg i`, or `rho i` (`i : Fin (n - 1)`),
representing $\sigma_i$, $\sigma_i^{-1}$, or $\rho_i$ in `VirtualBraidGroup n`. Lists of virtual
letters form `VirtualBraidWord n`, evaluated bottom-to-top via `toVirtualBraid` compatibly with
word concatenation, formal inversion `invWord`, classical word embedding `ofBraidWord`, strand
inclusion `strandIncl`, and classical/virtual right stabilizations `stabilize` and `virtStabilize`.

On the total space `MarkovVirtualBraid` of virtual braids across positive strand counts,
`IsVirtualMarkovMove` generates the conjugation-and-stabilization fragment `VirtualMarkovEquiv`
(conjugation, positive/negative classical right stabilization, and virtual right stabilization
`b ↦ strandIncl b * ρ_n`). Adjoining the right virtual exchange moves of Kamada (2007) and
Kauffman–Lambropoulou (2006) yields `IsFullVirtualMarkovMove` and the full virtual Markov
equivalence `FullVirtualMarkovEquiv`. We prove that `FullVirtualMarkovEquiv` (and hence
`VirtualMarkovEquiv`) preserves the closure component count `MarkovVirtualBraid.componentCount`
(defined via `TauCeti.orbitCount (VirtualBraidGroup.permHom (β.predStrands + 1) β.braid)`),
respects the canonical map from `TauCeti.MarkovBraid`, and separates distinct trivial braid
closures and single crossings.

## Main declarations

- `PaperLib.VirtualBraid.VirtualLetter`, `PaperLib.VirtualBraid.VirtualLetter.toBraid`,
  `PaperLib.VirtualBraid.VirtualLetter.inv`, `PaperLib.VirtualBraid.VirtualLetter.isClassical`,
  `PaperLib.VirtualBraid.VirtualLetter.isVirtual`,
  `PaperLib.VirtualBraid.VirtualLetter.isPositive`, `PaperLib.VirtualBraid.VirtualLetter.index`,
  `PaperLib.VirtualBraid.VirtualLetter.sign`, `PaperLib.VirtualBraid.VirtualLetter.mapIndex`:
  signed classical and virtual crossing letters and their formal algebra.
- `PaperLib.VirtualBraid.VirtualBraidWord`,
  `PaperLib.VirtualBraid.VirtualBraidWord.toVirtualBraid`,
  `PaperLib.VirtualBraid.VirtualBraidWord.invWord`,
  `PaperLib.VirtualBraid.VirtualBraidWord.toVirtualBraid_surjective`,
  `PaperLib.VirtualBraid.VirtualBraidWord.ofBraidWord`,
  `PaperLib.VirtualBraid.VirtualBraidWord.writhe`,
  `PaperLib.VirtualBraid.VirtualBraidWord.strandIncl`,
  `PaperLib.VirtualBraid.VirtualBraidWord.stabilize`,
  `PaperLib.VirtualBraid.VirtualBraidWord.virtStabilize`: formal virtual braid words, evaluation
  homomorphisms, classical embedding, and stabilization operations.
- `PaperLib.VirtualBraid.MarkovVirtualBraid`, `PaperLib.VirtualBraid.IsVirtualMarkovMove`,
  `PaperLib.VirtualBraid.VirtualMarkovEquiv`, `PaperLib.VirtualBraid.IsFullVirtualMarkovMove`,
  `PaperLib.VirtualBraid.FullVirtualMarkovEquiv`,
  `PaperLib.VirtualBraid.MarkovVirtualBraid.componentCount`,
  `PaperLib.VirtualBraid.FullVirtualMarkovEquiv.componentCount_eq`,
  `PaperLib.VirtualBraid.VirtualMarkovEquiv.componentCount_eq`: total space of virtual braids,
  conjugation-and-stabilization and full virtual Markov moves (including right virtual exchange),
  their equivalence closures, and closure component-count invariance.
- `PaperLib.VirtualBraid.MarkovVirtualBraid.ofMarkovBraid`,
  `PaperLib.VirtualBraid.IsVirtualMarkovMove.ofClassical`,
  `PaperLib.VirtualBraid.VirtualMarkovEquiv.ofClassical`,
  `PaperLib.VirtualBraid.IsFullVirtualMarkovMove.ofClassical`,
  `PaperLib.VirtualBraid.FullVirtualMarkovEquiv.ofClassical`: canonical bridge from classical
  Markov equivalence to conjugation-and-stabilization and full virtual Markov equivalence.

## References

- Seiichi Kamada, *Braid presentation of virtual knots and welded knots*, Osaka Journal of
  Mathematics (2007), DOI: 10.18910/12310.
- Louis H. Kauffman and Sofia Lambropoulou, *Virtual braids and the L-move*, Journal of Knot
  Theory and Its Ramifications (2006), DOI: 10.1142/s0218216506004750.
- Louis H. Kauffman, *Virtual Knot Theory*, European Journal of Combinatorics (1999),
  DOI: 10.1006/eujc.1999.0314.
- Christian Kassel and Vladimir Turaev, *Braid Groups*, Graduate Texts in Mathematics, Springer,
  New York (2008), DOI: 10.1007/978-0-387-68548-9.
- Joan S. Birman, *Braids, Links, and Mapping Class Groups*, Annals of Mathematics Studies,
  Princeton University Press (1975), DOI: 10.1515/9781400881420.
-/

public section

namespace PaperLib.VirtualBraid

/-- An elementary letter in a virtual braid word on `n` strands: a positive classical crossing
`σ_i`, a negative classical crossing `σ_i⁻¹`, or a virtual crossing `ρ_i`. -/
inductive VirtualLetter (n : ℕ) : Type
  /-- Positive classical crossing `σ_i`. -/
  | sigmaPos (i : Fin (n - 1)) : VirtualLetter n
  /-- Negative classical crossing `σ_i⁻¹`. -/
  | sigmaNeg (i : Fin (n - 1)) : VirtualLetter n
  /-- Virtual crossing `ρ_i`. -/
  | rho (i : Fin (n - 1)) : VirtualLetter n
  deriving DecidableEq, Repr

namespace VirtualLetter

variable {n : ℕ}

/-- Evaluate a `VirtualLetter n` in `VirtualBraidGroup n`. -/
def toBraid : VirtualLetter n → VirtualBraidGroup n
  | sigmaPos i => VirtualBraidGroup.sigma i
  | sigmaNeg i => (VirtualBraidGroup.sigma i)⁻¹
  | rho i => VirtualBraidGroup.rho i

/-- Evaluation of `sigmaPos i` in `VirtualBraidGroup n`. -/
@[simp]
theorem toBraid_sigmaPos (i : Fin (n - 1)) :
    (sigmaPos i).toBraid = VirtualBraidGroup.sigma i :=
  (rfl)

/-- Evaluation of `sigmaNeg i` in `VirtualBraidGroup n`. -/
@[simp]
theorem toBraid_sigmaNeg (i : Fin (n - 1)) :
    (sigmaNeg i).toBraid = (VirtualBraidGroup.sigma i)⁻¹ :=
  (rfl)

/-- Evaluation of `rho i` in `VirtualBraidGroup n`. -/
@[simp]
theorem toBraid_rho (i : Fin (n - 1)) : (rho i).toBraid = VirtualBraidGroup.rho i :=
  (rfl)

/-- Formal inverse of a virtual braid letter: `sigmaPos` and `sigmaNeg` swap while `rho` is
self-inverse. -/
def inv : VirtualLetter n → VirtualLetter n
  | sigmaPos i => sigmaNeg i
  | sigmaNeg i => sigmaPos i
  | rho i => rho i

/-- Formal inverse of `sigmaPos i`. -/
@[simp]
theorem inv_sigmaPos (i : Fin (n - 1)) : (sigmaPos i).inv = sigmaNeg i := (rfl)

/-- Formal inverse of `sigmaNeg i`. -/
@[simp]
theorem inv_sigmaNeg (i : Fin (n - 1)) : (sigmaNeg i).inv = sigmaPos i := (rfl)

/-- Formal inverse of `rho i`. -/
@[simp]
theorem inv_rho (i : Fin (n - 1)) : (rho i).inv = rho i := (rfl)

/-- Formal letter inversion is an involution. -/
@[simp]
theorem inv_inv (x : VirtualLetter n) : x.inv.inv = x := by
  cases x <;> rfl

/-- `VirtualLetter.inv` is involutive. -/
theorem inv_involutive : Function.Involutive (inv (n := n)) :=
  inv_inv

/-- Evaluation of `x.inv` equals `(x.toBraid)⁻¹` in `VirtualBraidGroup n`. -/
@[simp]
theorem toBraid_inv (x : VirtualLetter n) : x.inv.toBraid = (x.toBraid)⁻¹ := by
  cases x with
  | sigmaPos i => rfl
  | sigmaNeg i => simp
  | rho i => simp

/-- Predicate returning `true` for classical crossing letters (`sigmaPos`, `sigmaNeg`). -/
def isClassical : VirtualLetter n → Bool
  | sigmaPos _ => true
  | sigmaNeg _ => true
  | rho _ => false

/-- `sigmaPos i` is classical. -/
@[simp]
theorem isClassical_sigmaPos (i : Fin (n - 1)) : (sigmaPos i).isClassical = true := (rfl)

/-- `sigmaNeg i` is classical. -/
@[simp]
theorem isClassical_sigmaNeg (i : Fin (n - 1)) : (sigmaNeg i).isClassical = true := (rfl)

/-- `rho i` is not classical. -/
@[simp]
theorem isClassical_rho (i : Fin (n - 1)) : (rho i).isClassical = false := (rfl)

/-- Formal inversion preserves `isClassical`. -/
@[simp]
theorem isClassical_inv (x : VirtualLetter n) : x.inv.isClassical = x.isClassical := by
  cases x <;> rfl

/-- Predicate returning `true` for virtual crossing letters (`rho`). -/
def isVirtual : VirtualLetter n → Bool
  | sigmaPos _ => false
  | sigmaNeg _ => false
  | rho _ => true

/-- `sigmaPos i` is not virtual. -/
@[simp]
theorem isVirtual_sigmaPos (i : Fin (n - 1)) : (sigmaPos i).isVirtual = false := (rfl)

/-- `sigmaNeg i` is not virtual. -/
@[simp]
theorem isVirtual_sigmaNeg (i : Fin (n - 1)) : (sigmaNeg i).isVirtual = false := (rfl)

/-- `rho i` is virtual. -/
@[simp]
theorem isVirtual_rho (i : Fin (n - 1)) : (rho i).isVirtual = true := (rfl)

/-- Formal inversion preserves `isVirtual`. -/
@[simp]
theorem isVirtual_inv (x : VirtualLetter n) : x.inv.isVirtual = x.isVirtual := by
  cases x <;> rfl

/-- Every letter is either classical or virtual, exclusively. -/
theorem isVirtual_eq_not_isClassical (x : VirtualLetter n) :
    x.isVirtual = !x.isClassical := by
  cases x <;> rfl

/-- Predicate returning `true` for positive classical crossing letters (`sigmaPos`). -/
def isPositive : VirtualLetter n → Bool
  | sigmaPos _ => true
  | sigmaNeg _ => false
  | rho _ => false

/-- `sigmaPos i` is positive. -/
@[simp]
theorem isPositive_sigmaPos (i : Fin (n - 1)) : (sigmaPos i).isPositive = true := (rfl)

/-- `sigmaNeg i` is not positive. -/
@[simp]
theorem isPositive_sigmaNeg (i : Fin (n - 1)) : (sigmaNeg i).isPositive = false := (rfl)

/-- `rho i` is not positive. -/
@[simp]
theorem isPositive_rho (i : Fin (n - 1)) : (rho i).isPositive = false := (rfl)

/-- The strand-gap index `i : Fin (n - 1)` of a virtual braid letter. -/
def index : VirtualLetter n → Fin (n - 1)
  | sigmaPos i => i
  | sigmaNeg i => i
  | rho i => i

/-- Index of `sigmaPos i`. -/
@[simp]
theorem index_sigmaPos (i : Fin (n - 1)) : (sigmaPos i).index = i := (rfl)

/-- Index of `sigmaNeg i`. -/
@[simp]
theorem index_sigmaNeg (i : Fin (n - 1)) : (sigmaNeg i).index = i := (rfl)

/-- Index of `rho i`. -/
@[simp]
theorem index_rho (i : Fin (n - 1)) : (rho i).index = i := (rfl)

/-- Formal inversion preserves the crossing index. -/
@[simp]
theorem index_inv (x : VirtualLetter n) : x.inv.index = x.index := by
  cases x <;> rfl

/-- Classical writhe contribution of a virtual letter (`1` for `sigmaPos`, `-1` for `sigmaNeg`,
`0` for `rho`). -/
def sign : VirtualLetter n → ℤ
  | sigmaPos _ => 1
  | sigmaNeg _ => -1
  | rho _ => 0

/-- Classical writhe contribution of `sigmaPos i`. -/
@[simp]
theorem sign_sigmaPos (i : Fin (n - 1)) : (sigmaPos i).sign = 1 := (rfl)

/-- Classical writhe contribution of `sigmaNeg i`. -/
@[simp]
theorem sign_sigmaNeg (i : Fin (n - 1)) : (sigmaNeg i).sign = -1 := (rfl)

/-- Classical writhe contribution of `rho i`. -/
@[simp]
theorem sign_rho (i : Fin (n - 1)) : (rho i).sign = 0 := (rfl)

/-- Formal inversion negates the classical writhe contribution of a letter. -/
@[simp]
theorem sign_inv (x : VirtualLetter n) : x.inv.sign = -x.sign := by
  cases x <;> simp

/-- Transport a virtual braid letter along an index map `Fin (m - 1) → Fin (n - 1)`. -/
def mapIndex {m n : ℕ} (f : Fin (m - 1) → Fin (n - 1)) : VirtualLetter m → VirtualLetter n
  | sigmaPos i => sigmaPos (f i)
  | sigmaNeg i => sigmaNeg (f i)
  | rho i => rho (f i)

/-- Mapping a `sigmaPos` letter along `f`. -/
@[simp]
theorem mapIndex_sigmaPos {m n : ℕ} (f : Fin (m - 1) → Fin (n - 1)) (i : Fin (m - 1)) :
    (sigmaPos i).mapIndex f = sigmaPos (f i) :=
  (rfl)

/-- Mapping a `sigmaNeg` letter along `f`. -/
@[simp]
theorem mapIndex_sigmaNeg {m n : ℕ} (f : Fin (m - 1) → Fin (n - 1)) (i : Fin (m - 1)) :
    (sigmaNeg i).mapIndex f = sigmaNeg (f i) :=
  (rfl)

/-- Mapping a `rho` letter along `f`. -/
@[simp]
theorem mapIndex_rho {m n : ℕ} (f : Fin (m - 1) → Fin (n - 1)) (i : Fin (m - 1)) :
    (rho i).mapIndex f = rho (f i) :=
  (rfl)

/-- Mapping a letter commutes with formal inversion. -/
@[simp]
theorem mapIndex_inv {m n : ℕ} (f : Fin (m - 1) → Fin (n - 1)) (x : VirtualLetter m) :
    x.inv.mapIndex f = (x.mapIndex f).inv := by
  cases x <;> rfl

/-- Mapping a letter preserves `sign`. -/
@[simp]
theorem sign_mapIndex {m n : ℕ} (f : Fin (m - 1) → Fin (n - 1)) (x : VirtualLetter m) :
    (x.mapIndex f).sign = x.sign := by
  cases x <;> rfl

end VirtualLetter

/-- A formal virtual braid word on `n` strands, read bottom-to-top just like `TauCeti.BraidWord`. -/
abbrev VirtualBraidWord (n : ℕ) : Type := List (VirtualLetter n)

namespace VirtualBraidWord

variable {n : ℕ}

/-- Evaluate a `VirtualBraidWord n` in `VirtualBraidGroup n` via bottom-to-top product. -/
def toVirtualBraid (w : VirtualBraidWord n) : VirtualBraidGroup n :=
  (w.map VirtualLetter.toBraid).prod

/-- Defining equation for `VirtualBraidWord.toVirtualBraid`. -/
theorem toVirtualBraid_def (w : VirtualBraidWord n) :
    w.toVirtualBraid = (w.map VirtualLetter.toBraid).prod :=
  (rfl)

/-- The empty virtual braid word evaluates to `1`. -/
@[simp]
theorem toVirtualBraid_nil : toVirtualBraid ([] : VirtualBraidWord n) = 1 := (rfl)

/-- Evaluating a cons word multiplies the head crossing on the left. -/
@[simp]
theorem toVirtualBraid_cons (x : VirtualLetter n) (w : VirtualBraidWord n) :
    toVirtualBraid (x :: w) = x.toBraid * w.toVirtualBraid := by
  rw [toVirtualBraid_def, List.map_cons, List.prod_cons, ← toVirtualBraid_def]

/-- Word concatenation corresponds to multiplication in `VirtualBraidGroup n`. -/
@[simp]
theorem toVirtualBraid_append (w w' : VirtualBraidWord n) :
    toVirtualBraid (w ++ w') = w.toVirtualBraid * w'.toVirtualBraid := by
  rw [toVirtualBraid_def, List.map_append, List.prod_append, ← toVirtualBraid_def,
    ← toVirtualBraid_def]

/-- Formal inverse of a virtual braid word, reversing the word and inverting every letter. -/
def invWord (w : VirtualBraidWord n) : VirtualBraidWord n :=
  w.reverse.map VirtualLetter.inv

/-- Defining equation for `VirtualBraidWord.invWord`. -/
theorem invWord_def (w : VirtualBraidWord n) : w.invWord = w.reverse.map VirtualLetter.inv := (rfl)

/-- Formal word inversion preserves length. -/
@[simp]
theorem length_invWord (w : VirtualBraidWord n) : w.invWord.length = w.length := by
  rw [invWord_def, List.length_map, List.length_reverse]

/-- Formal word inversion of the empty word is empty. -/
@[simp]
theorem invWord_nil : invWord ([] : VirtualBraidWord n) = [] := (rfl)

/-- Formal word inversion reverses concatenation. -/
@[simp]
theorem invWord_append (w w' : VirtualBraidWord n) :
    invWord (w ++ w') = w'.invWord ++ w.invWord := by
  rw [invWord_def, List.reverse_append, List.map_append, ← invWord_def, ← invWord_def]

/-- Formal word inversion is an involution. -/
@[simp]
theorem invWord_invWord (w : VirtualBraidWord n) : w.invWord.invWord = w := by
  rw [invWord_def, invWord_def, List.map_reverse, List.map_map]
  simp [Function.comp_def]

/-- Evaluating `w.invWord` yields the group inverse `(w.toVirtualBraid)⁻¹`. -/
@[simp]
theorem toVirtualBraid_invWord (w : VirtualBraidWord n) :
    w.invWord.toVirtualBraid = (w.toVirtualBraid)⁻¹ := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [invWord_def, List.reverse_cons, List.map_append, List.map_singleton, ← invWord_def,
      toVirtualBraid_append, toVirtualBraid_cons, ih, toVirtualBraid_cons, toVirtualBraid_nil,
      mul_one, VirtualLetter.toBraid_inv, mul_inv_rev]

/-- Every element of `VirtualBraidGroup n` is represented by a formal virtual braid word. -/
theorem toVirtualBraid_surjective : Function.Surjective (toVirtualBraid (n := n)) := by
  intro b
  induction b using VirtualBraidGroup.sigma_rho_induction_on with
  | sigma i => exact ⟨[VirtualLetter.sigmaPos i], by simp⟩
  | rho i => exact ⟨[VirtualLetter.rho i], by simp⟩
  | one => exact ⟨[], by simp⟩
  | mul b b' hb hb' =>
    obtain ⟨w, hw⟩ := hb
    obtain ⟨w', hw'⟩ := hb'
    exact ⟨w ++ w', by simp [hw, hw']⟩
  | inv b hb =>
    obtain ⟨w, hw⟩ := hb
    exact ⟨w.invWord, by simp [hw]⟩

/-- Embed a classical `TauCeti.BraidWord n` into `VirtualBraidWord n`. -/
def ofBraidWord (w : TauCeti.BraidWord n) : VirtualBraidWord n :=
  w.map fun x ↦ if x.2 = 1 then VirtualLetter.sigmaPos x.1 else VirtualLetter.sigmaNeg x.1

/-- Defining equation for `VirtualBraidWord.ofBraidWord`. -/
theorem ofBraidWord_def (w : TauCeti.BraidWord n) :
    ofBraidWord w =
      w.map fun x ↦ if x.2 = 1 then VirtualLetter.sigmaPos x.1 else VirtualLetter.sigmaNeg x.1 :=
  (rfl)

/-- Embedding the empty classical braid word produces the empty virtual braid word. -/
@[simp]
theorem ofBraidWord_nil : ofBraidWord ([] : TauCeti.BraidWord n) = [] := (rfl)

/-- Embedding a cons classical braid word. -/
@[simp]
theorem ofBraidWord_cons (x : Fin (n - 1) × ℤˣ) (w : TauCeti.BraidWord n) :
    ofBraidWord (x :: w) =
      (if x.2 = 1 then VirtualLetter.sigmaPos x.1 else VirtualLetter.sigmaNeg x.1) ::
        ofBraidWord w :=
  (rfl)

/-- Embedding classical braid words preserves concatenation. -/
@[simp]
theorem ofBraidWord_append (w w' : TauCeti.BraidWord n) :
    ofBraidWord (w ++ w') = ofBraidWord w ++ ofBraidWord w' := by
  rw [ofBraidWord_def, List.map_append, ← ofBraidWord_def, ← ofBraidWord_def]

/-- Embedding a classical braid word preserves word length. -/
@[simp]
theorem length_ofBraidWord (w : TauCeti.BraidWord n) : (ofBraidWord w).length = w.length := by
  rw [ofBraidWord_def, List.length_map]

/-- Evaluating an embedded classical braid word coincides with `braidToVirtual w.toBraid`. -/
@[simp]
theorem toVirtualBraid_ofBraidWord (w : TauCeti.BraidWord n) :
    (ofBraidWord w).toVirtualBraid = VirtualBraidGroup.braidToVirtual w.toBraid := by
  induction w with
  | nil => simp [TauCeti.BraidWord.toBraid_nil]
  | cons x w ih =>
    rcases x with ⟨i, ε⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp [TauCeti.BraidWord.toBraid_cons, ih]
    · simp [TauCeti.BraidWord.toBraid_cons, ih]

/-- Classical writhe of a virtual braid word, summing `+1` for `sigmaPos`, `-1` for `sigmaNeg`,
and `0` for `rho`. -/
def writhe (w : VirtualBraidWord n) : ℤ :=
  (w.map VirtualLetter.sign).sum

/-- Defining equation for `VirtualBraidWord.writhe`. -/
theorem writhe_def (w : VirtualBraidWord n) : w.writhe = (w.map VirtualLetter.sign).sum := (rfl)

/-- The empty word has classical writhe `0`. -/
@[simp]
theorem writhe_nil : writhe ([] : VirtualBraidWord n) = 0 := (rfl)

/-- Classical writhe of a cons word. -/
@[simp]
theorem writhe_cons (x : VirtualLetter n) (w : VirtualBraidWord n) :
    writhe (x :: w) = x.sign + w.writhe := by
  rw [writhe_def, List.map_cons, List.sum_cons, ← writhe_def]

/-- Classical writhe is additive under concatenation. -/
@[simp]
theorem writhe_append (w w' : VirtualBraidWord n) :
    writhe (w ++ w') = w.writhe + w'.writhe := by
  rw [writhe_def, List.map_append, List.sum_append, ← writhe_def, ← writhe_def]

/-- Formal word inversion negates classical writhe. -/
@[simp]
theorem writhe_invWord (w : VirtualBraidWord n) : w.invWord.writhe = -w.writhe := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [invWord_def, List.reverse_cons, List.map_append, List.map_singleton, ← invWord_def,
      writhe_append, writhe_cons, writhe_nil, add_zero, VirtualLetter.sign_inv, ih, writhe_cons]
    omega

/-- The classical exponent sum of `w.toVirtualBraid` equals `w.writhe`. -/
@[simp]
theorem exponentSum_toVirtualBraid (w : VirtualBraidWord n) :
    VirtualBraidGroup.exponentSum n w.toVirtualBraid = Multiplicative.ofAdd w.writhe := by
  induction w with
  | nil => simp
  | cons x w ih =>
    cases x with
    | sigmaPos i =>
      simp only [toVirtualBraid_cons, VirtualLetter.toBraid_sigmaPos, map_mul,
        VirtualBraidGroup.exponentSum_sigma, ih, writhe_cons, VirtualLetter.sign_sigmaPos,
        ← ofAdd_add]
    | sigmaNeg i =>
      simp only [toVirtualBraid_cons, VirtualLetter.toBraid_sigmaNeg, map_mul, map_inv,
        VirtualBraidGroup.exponentSum_sigma, ih, writhe_cons, VirtualLetter.sign_sigmaNeg,
        ← ofAdd_neg, ← ofAdd_add]
    | rho i =>
      simp only [toVirtualBraid_cons, VirtualLetter.toBraid_rho, map_mul,
        VirtualBraidGroup.exponentSum_rho, one_mul, ih, writhe_cons, VirtualLetter.sign_rho,
        zero_add]

/-- Add an uncrossed strand at the top of a virtual braid word on `n + 1` strands. -/
def strandIncl (w : VirtualBraidWord (n + 1)) : VirtualBraidWord (n + 2) :=
  w.map (VirtualLetter.mapIndex Fin.castSucc)

/-- Defining equation for `VirtualBraidWord.strandIncl`. -/
theorem strandIncl_def (w : VirtualBraidWord (n + 1)) :
    w.strandIncl = w.map (VirtualLetter.mapIndex Fin.castSucc) :=
  (rfl)

/-- Strand inclusion preserves word length. -/
@[simp]
theorem length_strandIncl (w : VirtualBraidWord (n + 1)) :
    List.length (α := VirtualLetter (n + 2)) w.strandIncl = w.length := by
  rw [strandIncl_def, List.length_map]

/-- Strand inclusion of the empty word is empty. -/
@[simp]
theorem strandIncl_nil : strandIncl ([] : VirtualBraidWord (n + 1)) = [] := (rfl)

/-- Strand inclusion on a cons word. -/
@[simp]
theorem strandIncl_cons (x : VirtualLetter (n + 1)) (w : VirtualBraidWord (n + 1)) :
    strandIncl (x :: w) = x.mapIndex Fin.castSucc :: w.strandIncl :=
  (rfl)

/-- Strand inclusion preserves concatenation. -/
@[simp]
theorem strandIncl_append (w w' : VirtualBraidWord (n + 1)) :
    strandIncl (w ++ w') = w.strandIncl ++ w'.strandIncl := by
  rw [strandIncl_def, List.map_append, ← strandIncl_def, ← strandIncl_def]

/-- Evaluating `w.strandIncl` coincides with `VirtualBraidGroup.strandIncl w.toVirtualBraid`. -/
@[simp]
theorem toVirtualBraid_strandIncl (w : VirtualBraidWord (n + 1)) :
    w.strandIncl.toVirtualBraid = VirtualBraidGroup.strandIncl w.toVirtualBraid := by
  induction w with
  | nil => simp
  | cons x w ih =>
    cases x with
    | sigmaPos i => simp [ih]
    | sigmaNeg i => simp [ih]
    | rho i => simp [ih]

/-- Classical right stabilization of a virtual braid word by `σ_n^ε` (`ε : ℤˣ`). -/
def stabilize (w : VirtualBraidWord (n + 1)) (ε : ℤˣ) : VirtualBraidWord (n + 2) :=
  w.strandIncl ++
    [if ε = 1 then VirtualLetter.sigmaPos (Fin.last n) else VirtualLetter.sigmaNeg (Fin.last n)]

/-- Defining equation for `VirtualBraidWord.stabilize`. -/
theorem stabilize_def (w : VirtualBraidWord (n + 1)) (ε : ℤˣ) :
    w.stabilize ε =
      w.strandIncl ++
        [if ε = 1 then VirtualLetter.sigmaPos (Fin.last n)
         else VirtualLetter.sigmaNeg (Fin.last n)] :=
  (rfl)

/-- Classical right stabilization increases word length by `1`. -/
@[simp]
theorem length_stabilize (w : VirtualBraidWord (n + 1)) (ε : ℤˣ) :
    List.length (α := VirtualLetter (n + 2)) (w.stabilize ε) = w.length + 1 := by
  rw [stabilize_def, List.length_append, length_strandIncl, List.length_singleton]

/-- Evaluating `w.stabilize ε` yields `strandIncl w.toVirtualBraid * σ_n^ε`. -/
@[simp]
theorem toVirtualBraid_stabilize (w : VirtualBraidWord (n + 1)) (ε : ℤˣ) :
    (w.stabilize ε).toVirtualBraid =
      VirtualBraidGroup.strandIncl w.toVirtualBraid *
        VirtualBraidGroup.sigma (Fin.last n) ^ (ε : ℤ) := by
  rw [stabilize_def, toVirtualBraid_append, toVirtualBraid_strandIncl]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- Virtual right stabilization of a virtual braid word by `ρ_n`. -/
def virtStabilize (w : VirtualBraidWord (n + 1)) : VirtualBraidWord (n + 2) :=
  w.strandIncl ++ [VirtualLetter.rho (Fin.last n)]

/-- Defining equation for `VirtualBraidWord.virtStabilize`. -/
theorem virtStabilize_def (w : VirtualBraidWord (n + 1)) :
    w.virtStabilize = w.strandIncl ++ [VirtualLetter.rho (Fin.last n)] :=
  (rfl)

/-- Virtual right stabilization increases word length by `1`. -/
@[simp]
theorem length_virtStabilize (w : VirtualBraidWord (n + 1)) :
    List.length (α := VirtualLetter (n + 2)) w.virtStabilize = w.length + 1 := by
  rw [virtStabilize_def, List.length_append, length_strandIncl, List.length_singleton]

/-- Evaluating `w.virtStabilize` yields `strandIncl w.toVirtualBraid * ρ_n`. -/
@[simp]
theorem toVirtualBraid_virtStabilize (w : VirtualBraidWord (n + 1)) :
    w.virtStabilize.toVirtualBraid =
      VirtualBraidGroup.strandIncl w.toVirtualBraid * VirtualBraidGroup.rho (Fin.last n) := by
  rw [virtStabilize_def, toVirtualBraid_append, toVirtualBraid_strandIncl]
  simp

end VirtualBraidWord

/-- A virtual braid with positive strand count `predStrands + 1`, serving as the total space for
virtual Markov equivalence across varying strand counts. -/
structure MarkovVirtualBraid where
  /-- One less than the number of strands (`≥ 1`). -/
  predStrands : ℕ
  /-- The underlying element of `VirtualBraidGroup (predStrands + 1)`. -/
  braid : VirtualBraidGroup (predStrands + 1)

/-- Elementary conjugation and right-stabilization virtual Markov moves between virtual braids of
arbitrary positive strand counts: conjugation, positive classical right stabilization, negative
classical right stabilization, and virtual right stabilization. For the full virtual Markov
relation including right virtual exchange moves (Kamada 2007; Kauffman–Lambropoulou 2006), see
`IsFullVirtualMarkovMove`. -/
inductive IsVirtualMarkovMove : MarkovVirtualBraid → MarkovVirtualBraid → Prop
  /-- Virtual Markov move I: conjugation in `VirtualBraidGroup (n + 1)`. -/
  | conj {n : ℕ} (b c : VirtualBraidGroup (n + 1)) :
      IsVirtualMarkovMove ⟨n, c * b * c⁻¹⟩ ⟨n, b⟩
  /-- Virtual Markov move II, positive classical right stabilization. -/
  | stabilize {n : ℕ} (b : VirtualBraidGroup (n + 1)) :
      IsVirtualMarkovMove
        ⟨n + 1, VirtualBraidGroup.strandIncl b * VirtualBraidGroup.sigma (Fin.last n)⟩ ⟨n, b⟩
  /-- Virtual Markov move II, negative classical right stabilization. -/
  | stabilizeInv {n : ℕ} (b : VirtualBraidGroup (n + 1)) :
      IsVirtualMarkovMove
        ⟨n + 1, VirtualBraidGroup.strandIncl b * (VirtualBraidGroup.sigma (Fin.last n))⁻¹⟩ ⟨n, b⟩
  /-- Virtual Markov move III, virtual right stabilization. -/
  | virtStabilize {n : ℕ} (b : VirtualBraidGroup (n + 1)) :
      IsVirtualMarkovMove
        ⟨n + 1, VirtualBraidGroup.strandIncl b * VirtualBraidGroup.rho (Fin.last n)⟩ ⟨n, b⟩

/-- Conjugation-and-stabilization virtual Markov equivalence on `MarkovVirtualBraid`: the
equivalence relation generated by conjugation, classical right stabilization, and virtual right
stabilization moves (`IsVirtualMarkovMove`). For full virtual Markov equivalence additionally
incorporating right virtual exchange moves, see `FullVirtualMarkovEquiv`. -/
def VirtualMarkovEquiv : MarkovVirtualBraid → MarkovVirtualBraid → Prop :=
  Relation.EqvGen IsVirtualMarkovMove

/-- Defining equation for `VirtualMarkovEquiv`. -/
theorem VirtualMarkovEquiv_def (β γ : MarkovVirtualBraid) :
    VirtualMarkovEquiv β γ ↔ Relation.EqvGen IsVirtualMarkovMove β γ :=
  Iff.rfl

/-- Every elementary virtual Markov move induces virtual Markov equivalence. -/
theorem IsVirtualMarkovMove.virtualMarkovEquiv {β γ : MarkovVirtualBraid}
    (h : IsVirtualMarkovMove β γ) : VirtualMarkovEquiv β γ :=
  Relation.EqvGen.rel _ _ h

namespace VirtualMarkovEquiv

/-- Virtual Markov equivalence is an equivalence relation. -/
theorem equivalence : Equivalence VirtualMarkovEquiv :=
  Relation.EqvGen.is_equivalence _

/-- Virtual Markov equivalence is reflexive. -/
@[refl]
theorem refl (β : MarkovVirtualBraid) : VirtualMarkovEquiv β β :=
  Relation.EqvGen.refl β

/-- Virtual Markov equivalence is symmetric. -/
@[symm]
theorem symm {β γ : MarkovVirtualBraid} (h : VirtualMarkovEquiv β γ) :
    VirtualMarkovEquiv γ β :=
  Relation.EqvGen.symm _ _ h

/-- Virtual Markov equivalence is transitive. -/
@[trans]
theorem trans {β γ δ : MarkovVirtualBraid} (h1 : VirtualMarkovEquiv β γ)
    (h2 : VirtualMarkovEquiv γ δ) : VirtualMarkovEquiv β δ :=
  Relation.EqvGen.trans _ _ _ h1 h2

/-- Induction principle for `VirtualMarkovEquiv`. -/
@[elab_as_elim]
theorem induction {motive : ∀ β γ, VirtualMarkovEquiv β γ → Prop}
    (step : ∀ β γ (h : IsVirtualMarkovMove β γ), motive β γ h.virtualMarkovEquiv)
    (refl : ∀ β, motive β β (refl β))
    (symm : ∀ β γ (h : VirtualMarkovEquiv β γ), motive β γ h → motive γ β h.symm)
    (trans : ∀ β γ δ (h1 : VirtualMarkovEquiv β γ) (h2 : VirtualMarkovEquiv γ δ),
      motive β γ h1 → motive γ δ h2 → motive β δ (h1.trans h2))
    {β γ : MarkovVirtualBraid} (h : VirtualMarkovEquiv β γ) : motive β γ h :=
  Relation.EqvGen.rec
    (fun β γ h ↦ step β γ h)
    refl
    (fun _ _ h ↦ symm _ _ h)
    (fun _ _ _ h1 h2 ↦ trans _ _ _ h1 h2)
    h

/-- Conjugation preserves virtual Markov equivalence. -/
theorem conj {n : ℕ} (b c : VirtualBraidGroup (n + 1)) :
    VirtualMarkovEquiv ⟨n, c * b * c⁻¹⟩ ⟨n, b⟩ :=
  (IsVirtualMarkovMove.conj b c).virtualMarkovEquiv

/-- Positive classical right stabilization preserves virtual Markov equivalence. -/
theorem stabilize {n : ℕ} (b : VirtualBraidGroup (n + 1)) :
    VirtualMarkovEquiv
      ⟨n + 1, VirtualBraidGroup.strandIncl b * VirtualBraidGroup.sigma (Fin.last n)⟩ ⟨n, b⟩ :=
  (IsVirtualMarkovMove.stabilize b).virtualMarkovEquiv

/-- Negative classical right stabilization preserves virtual Markov equivalence. -/
theorem stabilizeInv {n : ℕ} (b : VirtualBraidGroup (n + 1)) :
    VirtualMarkovEquiv
      ⟨n + 1, VirtualBraidGroup.strandIncl b * (VirtualBraidGroup.sigma (Fin.last n))⁻¹⟩
      ⟨n, b⟩ :=
  (IsVirtualMarkovMove.stabilizeInv b).virtualMarkovEquiv

/-- Virtual right stabilization preserves virtual Markov equivalence. -/
theorem virtStabilize {n : ℕ} (b : VirtualBraidGroup (n + 1)) :
    VirtualMarkovEquiv
      ⟨n + 1, VirtualBraidGroup.strandIncl b * VirtualBraidGroup.rho (Fin.last n)⟩ ⟨n, b⟩ :=
  (IsVirtualMarkovMove.virtStabilize b).virtualMarkovEquiv

end VirtualMarkovEquiv

/-- Elementary full virtual Markov moves between virtual braids of arbitrary positive strand
counts, following Kamada (2007) and Kauffman–Lambropoulou (2006): conjugation, positive and
negative classical right stabilization, virtual right stabilization, and the right virtual
exchange moves. -/
inductive IsFullVirtualMarkovMove : MarkovVirtualBraid → MarkovVirtualBraid → Prop
  /-- Virtual Markov move I: conjugation in `VirtualBraidGroup (n + 1)`. -/
  | conj {n : ℕ} (b c : VirtualBraidGroup (n + 1)) :
      IsFullVirtualMarkovMove ⟨n, c * b * c⁻¹⟩ ⟨n, b⟩
  /-- Virtual Markov move II, positive classical right stabilization. -/
  | stabilize {n : ℕ} (b : VirtualBraidGroup (n + 1)) :
      IsFullVirtualMarkovMove
        ⟨n + 1, VirtualBraidGroup.strandIncl b * VirtualBraidGroup.sigma (Fin.last n)⟩ ⟨n, b⟩
  /-- Virtual Markov move II, negative classical right stabilization. -/
  | stabilizeInv {n : ℕ} (b : VirtualBraidGroup (n + 1)) :
      IsFullVirtualMarkovMove
        ⟨n + 1, VirtualBraidGroup.strandIncl b * (VirtualBraidGroup.sigma (Fin.last n))⁻¹⟩
        ⟨n, b⟩
  /-- Virtual Markov move III, virtual right stabilization. -/
  | virtStabilize {n : ℕ} (b : VirtualBraidGroup (n + 1)) :
      IsFullVirtualMarkovMove
        ⟨n + 1, VirtualBraidGroup.strandIncl b * VirtualBraidGroup.rho (Fin.last n)⟩ ⟨n, b⟩
  /-- Right virtual exchange move (negative-then-positive):
  `strandIncl b₁ * σ_n⁻¹ * strandIncl b₂ * σ_n ↔ strandIncl b₁ * ρ_n * strandIncl b₂ * ρ_n`. -/
  | rightVirtualExchange {n : ℕ} (b₁ b₂ : VirtualBraidGroup (n + 1)) :
      IsFullVirtualMarkovMove
        ⟨n + 1,
          VirtualBraidGroup.strandIncl b₁ * (VirtualBraidGroup.sigma (Fin.last n))⁻¹ *
            VirtualBraidGroup.strandIncl b₂ * VirtualBraidGroup.sigma (Fin.last n)⟩
        ⟨n + 1,
          VirtualBraidGroup.strandIncl b₁ * VirtualBraidGroup.rho (Fin.last n) *
            VirtualBraidGroup.strandIncl b₂ * VirtualBraidGroup.rho (Fin.last n)⟩
  /-- Right virtual exchange move (positive-then-negative):
  `strandIncl b₁ * σ_n * strandIncl b₂ * σ_n⁻¹ ↔ strandIncl b₁ * ρ_n * strandIncl b₂ * ρ_n`. -/
  | rightVirtualExchangeInv {n : ℕ} (b₁ b₂ : VirtualBraidGroup (n + 1)) :
      IsFullVirtualMarkovMove
        ⟨n + 1,
          VirtualBraidGroup.strandIncl b₁ * VirtualBraidGroup.sigma (Fin.last n) *
            VirtualBraidGroup.strandIncl b₂ * (VirtualBraidGroup.sigma (Fin.last n))⁻¹⟩
        ⟨n + 1,
          VirtualBraidGroup.strandIncl b₁ * VirtualBraidGroup.rho (Fin.last n) *
            VirtualBraidGroup.strandIncl b₂ * VirtualBraidGroup.rho (Fin.last n)⟩

/-- Every conjugation or right-stabilization move is a full virtual Markov move. -/
theorem IsVirtualMarkovMove.toFull {β γ : MarkovVirtualBraid}
    (h : IsVirtualMarkovMove β γ) : IsFullVirtualMarkovMove β γ := by
  cases h with
  | conj b c => exact IsFullVirtualMarkovMove.conj b c
  | stabilize b => exact IsFullVirtualMarkovMove.stabilize b
  | stabilizeInv b => exact IsFullVirtualMarkovMove.stabilizeInv b
  | virtStabilize b => exact IsFullVirtualMarkovMove.virtStabilize b

/-- Full virtual Markov equivalence on `MarkovVirtualBraid`: the equivalence relation generated by
conjugation, classical and virtual right stabilization, and right virtual exchange moves
(`IsFullVirtualMarkovMove`). -/
def FullVirtualMarkovEquiv : MarkovVirtualBraid → MarkovVirtualBraid → Prop :=
  Relation.EqvGen IsFullVirtualMarkovMove

/-- Defining equation for `FullVirtualMarkovEquiv`. -/
theorem FullVirtualMarkovEquiv_def (β γ : MarkovVirtualBraid) :
    FullVirtualMarkovEquiv β γ ↔ Relation.EqvGen IsFullVirtualMarkovMove β γ :=
  Iff.rfl

/-- Every elementary full virtual Markov move induces full virtual Markov equivalence. -/
theorem IsFullVirtualMarkovMove.fullVirtualMarkovEquiv {β γ : MarkovVirtualBraid}
    (h : IsFullVirtualMarkovMove β γ) : FullVirtualMarkovEquiv β γ :=
  Relation.EqvGen.rel _ _ h

namespace FullVirtualMarkovEquiv

/-- Full virtual Markov equivalence is an equivalence relation. -/
theorem equivalence : Equivalence FullVirtualMarkovEquiv :=
  Relation.EqvGen.is_equivalence _

/-- Full virtual Markov equivalence is reflexive. -/
@[refl]
theorem refl (β : MarkovVirtualBraid) : FullVirtualMarkovEquiv β β :=
  Relation.EqvGen.refl β

/-- Full virtual Markov equivalence is symmetric. -/
@[symm]
theorem symm {β γ : MarkovVirtualBraid} (h : FullVirtualMarkovEquiv β γ) :
    FullVirtualMarkovEquiv γ β :=
  Relation.EqvGen.symm _ _ h

/-- Full virtual Markov equivalence is transitive. -/
@[trans]
theorem trans {β γ δ : MarkovVirtualBraid} (h1 : FullVirtualMarkovEquiv β γ)
    (h2 : FullVirtualMarkovEquiv γ δ) : FullVirtualMarkovEquiv β δ :=
  Relation.EqvGen.trans _ _ _ h1 h2

/-- Induction principle for `FullVirtualMarkovEquiv`. -/
@[elab_as_elim]
theorem induction {motive : ∀ β γ, FullVirtualMarkovEquiv β γ → Prop}
    (step : ∀ β γ (h : IsFullVirtualMarkovMove β γ), motive β γ h.fullVirtualMarkovEquiv)
    (refl : ∀ β, motive β β (refl β))
    (symm : ∀ β γ (h : FullVirtualMarkovEquiv β γ), motive β γ h → motive γ β h.symm)
    (trans : ∀ β γ δ (h1 : FullVirtualMarkovEquiv β γ) (h2 : FullVirtualMarkovEquiv γ δ),
      motive β γ h1 → motive γ δ h2 → motive β δ (h1.trans h2))
    {β γ : MarkovVirtualBraid} (h : FullVirtualMarkovEquiv β γ) : motive β γ h :=
  Relation.EqvGen.rec
    (fun β γ h ↦ step β γ h)
    refl
    (fun _ _ h ↦ symm _ _ h)
    (fun _ _ _ h1 h2 ↦ trans _ _ _ h1 h2)
    h

/-- Conjugation preserves full virtual Markov equivalence. -/
theorem conj {n : ℕ} (b c : VirtualBraidGroup (n + 1)) :
    FullVirtualMarkovEquiv ⟨n, c * b * c⁻¹⟩ ⟨n, b⟩ :=
  (IsFullVirtualMarkovMove.conj b c).fullVirtualMarkovEquiv

/-- Positive classical right stabilization preserves full virtual Markov equivalence. -/
theorem stabilize {n : ℕ} (b : VirtualBraidGroup (n + 1)) :
    FullVirtualMarkovEquiv
      ⟨n + 1, VirtualBraidGroup.strandIncl b * VirtualBraidGroup.sigma (Fin.last n)⟩ ⟨n, b⟩ :=
  (IsFullVirtualMarkovMove.stabilize b).fullVirtualMarkovEquiv

/-- Negative classical right stabilization preserves full virtual Markov equivalence. -/
theorem stabilizeInv {n : ℕ} (b : VirtualBraidGroup (n + 1)) :
    FullVirtualMarkovEquiv
      ⟨n + 1, VirtualBraidGroup.strandIncl b * (VirtualBraidGroup.sigma (Fin.last n))⁻¹⟩
      ⟨n, b⟩ :=
  (IsFullVirtualMarkovMove.stabilizeInv b).fullVirtualMarkovEquiv

/-- Virtual right stabilization preserves full virtual Markov equivalence. -/
theorem virtStabilize {n : ℕ} (b : VirtualBraidGroup (n + 1)) :
    FullVirtualMarkovEquiv
      ⟨n + 1, VirtualBraidGroup.strandIncl b * VirtualBraidGroup.rho (Fin.last n)⟩ ⟨n, b⟩ :=
  (IsFullVirtualMarkovMove.virtStabilize b).fullVirtualMarkovEquiv

/-- Right virtual exchange (negative-then-positive) preserves full virtual Markov equivalence. -/
theorem rightVirtualExchange {n : ℕ} (b₁ b₂ : VirtualBraidGroup (n + 1)) :
    FullVirtualMarkovEquiv
      ⟨n + 1,
        VirtualBraidGroup.strandIncl b₁ * (VirtualBraidGroup.sigma (Fin.last n))⁻¹ *
          VirtualBraidGroup.strandIncl b₂ * VirtualBraidGroup.sigma (Fin.last n)⟩
      ⟨n + 1,
        VirtualBraidGroup.strandIncl b₁ * VirtualBraidGroup.rho (Fin.last n) *
          VirtualBraidGroup.strandIncl b₂ * VirtualBraidGroup.rho (Fin.last n)⟩ :=
  (IsFullVirtualMarkovMove.rightVirtualExchange b₁ b₂).fullVirtualMarkovEquiv

/-- Right virtual exchange (positive-then-negative) preserves full virtual Markov equivalence. -/
theorem rightVirtualExchangeInv {n : ℕ} (b₁ b₂ : VirtualBraidGroup (n + 1)) :
    FullVirtualMarkovEquiv
      ⟨n + 1,
        VirtualBraidGroup.strandIncl b₁ * VirtualBraidGroup.sigma (Fin.last n) *
          VirtualBraidGroup.strandIncl b₂ * (VirtualBraidGroup.sigma (Fin.last n))⁻¹⟩
      ⟨n + 1,
        VirtualBraidGroup.strandIncl b₁ * VirtualBraidGroup.rho (Fin.last n) *
          VirtualBraidGroup.strandIncl b₂ * VirtualBraidGroup.rho (Fin.last n)⟩ :=
  (IsFullVirtualMarkovMove.rightVirtualExchangeInv b₁ b₂).fullVirtualMarkovEquiv

/-- Conjugation-and-stabilization virtual Markov equivalence implies full virtual Markov
equivalence. -/
theorem ofVirtualMarkovEquiv {β γ : MarkovVirtualBraid} (h : VirtualMarkovEquiv β γ) :
    FullVirtualMarkovEquiv β γ :=
  h.induction (fun _ _ hm ↦ hm.toFull.fullVirtualMarkovEquiv) (fun _ ↦ refl _)
    (fun _ _ _ ih ↦ ih.symm) (fun _ _ _ _ _ ih1 ih2 ↦ ih1.trans ih2)

end FullVirtualMarkovEquiv

namespace MarkovVirtualBraid

/-- Number of link components of the closure of a virtual braid, defined as the number of cycle
orbits of its underlying strand permutation `VirtualBraidGroup.permHom`. -/
noncomputable def componentCount (β : MarkovVirtualBraid) : ℕ :=
  TauCeti.orbitCount (VirtualBraidGroup.permHom (β.predStrands + 1) β.braid)

/-- Defining equation for `MarkovVirtualBraid.componentCount`. -/
theorem componentCount_def (β : MarkovVirtualBraid) :
    β.componentCount =
      TauCeti.orbitCount (VirtualBraidGroup.permHom (β.predStrands + 1) β.braid) :=
  (rfl)

/-- The closure of the trivial `(n + 1)`-strand virtual braid has `n + 1` components. -/
@[simp]
theorem componentCount_one (n : ℕ) : componentCount ⟨n, 1⟩ = n + 1 := by
  rw [componentCount_def, map_one, TauCeti.orbitCount_one, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Conjugation does not change the closure component count. -/
@[simp]
theorem componentCount_conj {n : ℕ} (b c : VirtualBraidGroup (n + 1)) :
    componentCount ⟨n, c * b * c⁻¹⟩ = componentCount ⟨n, b⟩ := by
  rw [componentCount_def, componentCount_def, map_mul, map_mul, map_inv]
  exact TauCeti.orbitCount_conj _ _

private lemma orbitCount_permHom_strandIncl_mul_swap {n : ℕ} (b : VirtualBraidGroup (n + 1)) :
    TauCeti.orbitCount (VirtualBraidGroup.permHom (n + 2) (VirtualBraidGroup.strandIncl b) *
      Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1))) =
      TauCeti.orbitCount (VirtualBraidGroup.permHom (n + 1) b) := by
  have h1 : TauCeti.orbitCount
        (VirtualBraidGroup.permHom (n + 2) (VirtualBraidGroup.strandIncl b) *
          Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1))) + 1 =
      TauCeti.orbitCount (VirtualBraidGroup.permHom (n + 2) (VirtualBraidGroup.strandIncl b)) :=
    TauCeti.orbitCount_mul_swap_add_one (VirtualBraidGroup.permHom_strandIncl_last b)
      (Fin.castSucc_ne_last (Fin.last n))
  have h2 : TauCeti.orbitCount (VirtualBraidGroup.permHom (n + 1) b) + 1 =
      TauCeti.orbitCount (VirtualBraidGroup.permHom (n + 2) (VirtualBraidGroup.strandIncl b)) :=
    TauCeti.orbitCount_add_one_eq_of_semiconj (Fin.castSucc_injective (n + 1))
      Fin.castSucc_ne_last
      (fun y hy ↦ ⟨y.castPred hy, Fin.castSucc_castPred y hy⟩)
      (fun x ↦ (VirtualBraidGroup.permHom_strandIncl_castSucc b x).symm)
  omega

/-- Positive classical right stabilization does not change the closure component count. -/
@[simp]
theorem componentCount_stabilize {n : ℕ} (b : VirtualBraidGroup (n + 1)) :
    componentCount
        ⟨n + 1, VirtualBraidGroup.strandIncl b * VirtualBraidGroup.sigma (Fin.last n)⟩ =
      componentCount ⟨n, b⟩ := by
  rw [componentCount_def, componentCount_def, map_mul, VirtualBraidGroup.permHom_sigma_last]
  exact orbitCount_permHom_strandIncl_mul_swap b

/-- Negative classical right stabilization does not change the closure component count. -/
@[simp]
theorem componentCount_stabilizeInv {n : ℕ} (b : VirtualBraidGroup (n + 1)) :
    componentCount
        ⟨n + 1, VirtualBraidGroup.strandIncl b * (VirtualBraidGroup.sigma (Fin.last n))⁻¹⟩ =
      componentCount ⟨n, b⟩ := by
  rw [componentCount_def, componentCount_def, map_mul, map_inv,
    VirtualBraidGroup.permHom_sigma_last, Equiv.swap_inv]
  exact orbitCount_permHom_strandIncl_mul_swap b

/-- Virtual right stabilization does not change the closure component count. -/
@[simp]
theorem componentCount_virtStabilize {n : ℕ} (b : VirtualBraidGroup (n + 1)) :
    componentCount
        ⟨n + 1, VirtualBraidGroup.strandIncl b * VirtualBraidGroup.rho (Fin.last n)⟩ =
      componentCount ⟨n, b⟩ := by
  rw [componentCount_def, componentCount_def, map_mul, VirtualBraidGroup.permHom_rho_last]
  exact orbitCount_permHom_strandIncl_mul_swap b

/-- The negative-then-positive right virtual exchange move does not change the closure component
count. -/
theorem componentCount_rightVirtualExchange {n : ℕ} (b₁ b₂ : VirtualBraidGroup (n + 1)) :
    componentCount
        ⟨n + 1,
          VirtualBraidGroup.strandIncl b₁ * (VirtualBraidGroup.sigma (Fin.last n))⁻¹ *
            VirtualBraidGroup.strandIncl b₂ * VirtualBraidGroup.sigma (Fin.last n)⟩ =
      componentCount
        ⟨n + 1,
          VirtualBraidGroup.strandIncl b₁ * VirtualBraidGroup.rho (Fin.last n) *
            VirtualBraidGroup.strandIncl b₂ * VirtualBraidGroup.rho (Fin.last n)⟩ := by
  simp only [componentCount_def, map_mul, map_inv, VirtualBraidGroup.permHom_sigma_last,
    VirtualBraidGroup.permHom_rho_last, Equiv.swap_inv]

/-- The positive-then-negative right virtual exchange move does not change the closure component
count. -/
theorem componentCount_rightVirtualExchangeInv {n : ℕ} (b₁ b₂ : VirtualBraidGroup (n + 1)) :
    componentCount
        ⟨n + 1,
          VirtualBraidGroup.strandIncl b₁ * VirtualBraidGroup.sigma (Fin.last n) *
            VirtualBraidGroup.strandIncl b₂ * (VirtualBraidGroup.sigma (Fin.last n))⁻¹⟩ =
      componentCount
        ⟨n + 1,
          VirtualBraidGroup.strandIncl b₁ * VirtualBraidGroup.rho (Fin.last n) *
            VirtualBraidGroup.strandIncl b₂ * VirtualBraidGroup.rho (Fin.last n)⟩ := by
  simp only [componentCount_def, map_mul, map_inv, VirtualBraidGroup.permHom_sigma_last,
    VirtualBraidGroup.permHom_rho_last, Equiv.swap_inv]

/-- Canonical embedding of a classical `TauCeti.MarkovBraid` into `MarkovVirtualBraid`. -/
@[expose]
def ofMarkovBraid (β : TauCeti.MarkovBraid) : MarkovVirtualBraid :=
  ⟨β.predStrands, VirtualBraidGroup.braidToVirtual β.braid⟩

/-- Defining equation for `MarkovVirtualBraid.ofMarkovBraid`. -/
theorem ofMarkovBraid_def (β : TauCeti.MarkovBraid) :
    ofMarkovBraid β = ⟨β.predStrands, VirtualBraidGroup.braidToVirtual β.braid⟩ :=
  (rfl)

/-- The `predStrands` field of `ofMarkovBraid β`. -/
@[simp]
theorem predStrands_ofMarkovBraid (β : TauCeti.MarkovBraid) :
    (ofMarkovBraid β).predStrands = β.predStrands :=
  (rfl)

/-- The `braid` field of `ofMarkovBraid β`. -/
@[simp]
theorem braid_ofMarkovBraid (β : TauCeti.MarkovBraid) :
    (ofMarkovBraid β).braid = VirtualBraidGroup.braidToVirtual β.braid :=
  (rfl)

end MarkovVirtualBraid

/-- Every elementary full virtual Markov move preserves the closure component count. -/
theorem IsFullVirtualMarkovMove.componentCount_eq {β γ : MarkovVirtualBraid}
    (h : IsFullVirtualMarkovMove β γ) : β.componentCount = γ.componentCount := by
  cases h with
  | conj b c => exact MarkovVirtualBraid.componentCount_conj b c
  | stabilize b => exact MarkovVirtualBraid.componentCount_stabilize b
  | stabilizeInv b => exact MarkovVirtualBraid.componentCount_stabilizeInv b
  | virtStabilize b => exact MarkovVirtualBraid.componentCount_virtStabilize b
  | rightVirtualExchange b₁ b₂ =>
    exact MarkovVirtualBraid.componentCount_rightVirtualExchange b₁ b₂
  | rightVirtualExchangeInv b₁ b₂ =>
    exact MarkovVirtualBraid.componentCount_rightVirtualExchangeInv b₁ b₂

/-- Full virtual Markov equivalence preserves the closure component count. -/
theorem FullVirtualMarkovEquiv.componentCount_eq {β γ : MarkovVirtualBraid}
    (h : FullVirtualMarkovEquiv β γ) : β.componentCount = γ.componentCount :=
  h.induction (fun _ _ hmove ↦ hmove.componentCount_eq) (fun _ ↦ rfl) (fun _ _ _ ih ↦ ih.symm)
    (fun _ _ _ _ _ ih1 ih2 ↦ ih1.trans ih2)

/-- Every elementary conjugation or right-stabilization virtual Markov move preserves the closure
component count. -/
theorem IsVirtualMarkovMove.componentCount_eq {β γ : MarkovVirtualBraid}
    (h : IsVirtualMarkovMove β γ) : β.componentCount = γ.componentCount :=
  h.toFull.componentCount_eq

/-- Conjugation-and-stabilization virtual Markov equivalence preserves the closure component
count. -/
theorem VirtualMarkovEquiv.componentCount_eq {β γ : MarkovVirtualBraid}
    (h : VirtualMarkovEquiv β γ) : β.componentCount = γ.componentCount :=
  (FullVirtualMarkovEquiv.ofVirtualMarkovEquiv h).componentCount_eq

/-- Every classical Markov move maps to an elementary virtual Markov move. -/
theorem IsVirtualMarkovMove.ofClassical {β γ : TauCeti.MarkovBraid}
    (h : TauCeti.IsMarkovMove β γ) :
    IsVirtualMarkovMove (MarkovVirtualBraid.ofMarkovBraid β)
      (MarkovVirtualBraid.ofMarkovBraid γ) := by
  cases h with
  | conj b c =>
    simpa only [MarkovVirtualBraid.ofMarkovBraid_def, map_mul, map_inv] using
      IsVirtualMarkovMove.conj (VirtualBraidGroup.braidToVirtual b)
        (VirtualBraidGroup.braidToVirtual c)
  | stabilize b =>
    simpa only [MarkovVirtualBraid.ofMarkovBraid_def, map_mul,
      VirtualBraidGroup.strandIncl_braidToVirtual, VirtualBraidGroup.braidToVirtual_sigma] using
      IsVirtualMarkovMove.stabilize (VirtualBraidGroup.braidToVirtual b)
  | stabilizeInv b =>
    simpa only [MarkovVirtualBraid.ofMarkovBraid_def, map_mul, map_inv,
      VirtualBraidGroup.strandIncl_braidToVirtual, VirtualBraidGroup.braidToVirtual_sigma] using
      IsVirtualMarkovMove.stabilizeInv (VirtualBraidGroup.braidToVirtual b)

/-- Classical Markov equivalence implies virtual Markov equivalence under `ofMarkovBraid`. -/
theorem VirtualMarkovEquiv.ofClassical {β γ : TauCeti.MarkovBraid}
    (h : TauCeti.MarkovEquiv β γ) :
    VirtualMarkovEquiv (MarkovVirtualBraid.ofMarkovBraid β)
      (MarkovVirtualBraid.ofMarkovBraid γ) :=
  h.induction (fun hm ↦ (IsVirtualMarkovMove.ofClassical hm).virtualMarkovEquiv)
    (fun _ ↦ VirtualMarkovEquiv.refl _) (fun _ ih ↦ ih.symm) (fun _ _ ih1 ih2 ↦ ih1.trans ih2)

/-- Every classical Markov move maps to an elementary full virtual Markov move. -/
theorem IsFullVirtualMarkovMove.ofClassical {β γ : TauCeti.MarkovBraid}
    (h : TauCeti.IsMarkovMove β γ) :
    IsFullVirtualMarkovMove (MarkovVirtualBraid.ofMarkovBraid β)
      (MarkovVirtualBraid.ofMarkovBraid γ) :=
  (IsVirtualMarkovMove.ofClassical h).toFull

/-- Classical Markov equivalence implies full virtual Markov equivalence under `ofMarkovBraid`. -/
theorem FullVirtualMarkovEquiv.ofClassical {β γ : TauCeti.MarkovBraid}
    (h : TauCeti.MarkovEquiv β γ) :
    FullVirtualMarkovEquiv (MarkovVirtualBraid.ofMarkovBraid β)
      (MarkovVirtualBraid.ofMarkovBraid γ) :=
  FullVirtualMarkovEquiv.ofVirtualMarkovEquiv (VirtualMarkovEquiv.ofClassical h)

section Witnesses

/-- A single classical crossing `σ_0` on `2` strands is virtually Markov equivalent to the
`1`-strand trivial braid. -/
theorem virtualMarkovEquiv_sigma_last_one_one :
    VirtualMarkovEquiv ⟨1, VirtualBraidGroup.sigma (Fin.last 0)⟩ ⟨0, 1⟩ := by
  simpa using VirtualMarkovEquiv.stabilize (1 : VirtualBraidGroup 1)

/-- A single virtual crossing `ρ_0` on `2` strands is virtually Markov equivalent to the
`1`-strand trivial braid. -/
theorem virtualMarkovEquiv_rho_last_one_one :
    VirtualMarkovEquiv ⟨1, VirtualBraidGroup.rho (Fin.last 0)⟩ ⟨0, 1⟩ := by
  simpa using VirtualMarkovEquiv.virtStabilize (1 : VirtualBraidGroup 1)

/-- Trivial virtual braids on distinct strand counts are not fully virtually Markov equivalent. -/
theorem not_fullVirtualMarkovEquiv_one_of_ne {m n : ℕ} (h : m ≠ n) :
    ¬ FullVirtualMarkovEquiv ⟨m, 1⟩ ⟨n, 1⟩ := by
  intro heq
  have hc := heq.componentCount_eq
  rw [MarkovVirtualBraid.componentCount_one, MarkovVirtualBraid.componentCount_one] at hc
  omega

/-- Trivial virtual braids on distinct strand counts are not virtually Markov equivalent. -/
theorem not_virtualMarkovEquiv_one_of_ne {m n : ℕ} (h : m ≠ n) :
    ¬ VirtualMarkovEquiv ⟨m, 1⟩ ⟨n, 1⟩ :=
  fun heq ↦ not_fullVirtualMarkovEquiv_one_of_ne h
    (FullVirtualMarkovEquiv.ofVirtualMarkovEquiv heq)

/-- The single classical crossing `σ_0` on `2` strands is not fully virtually Markov equivalent
to the `2`-strand trivial braid. -/
theorem not_fullVirtualMarkovEquiv_sigma_last_one_two :
    ¬ FullVirtualMarkovEquiv ⟨1, VirtualBraidGroup.sigma (Fin.last 0)⟩ ⟨1, 1⟩ := by
  intro heq
  have hc := heq.componentCount_eq
  have h1 : (⟨1, VirtualBraidGroup.sigma (Fin.last 0)⟩ : MarkovVirtualBraid).componentCount =
      1 := by
    simpa [MarkovVirtualBraid.componentCount_one] using
      MarkovVirtualBraid.componentCount_stabilize (1 : VirtualBraidGroup 1)
  rw [h1, MarkovVirtualBraid.componentCount_one] at hc
  omega

/-- The single classical crossing `σ_0` on `2` strands is not virtually Markov equivalent to the
`2`-strand trivial braid. -/
theorem not_virtualMarkovEquiv_sigma_last_one_two :
    ¬ VirtualMarkovEquiv ⟨1, VirtualBraidGroup.sigma (Fin.last 0)⟩ ⟨1, 1⟩ :=
  fun heq ↦ not_fullVirtualMarkovEquiv_sigma_last_one_two
    (FullVirtualMarkovEquiv.ofVirtualMarkovEquiv heq)

/-- The single virtual crossing `ρ_0` on `2` strands is not fully virtually Markov equivalent to
the `2`-strand trivial braid. -/
theorem not_fullVirtualMarkovEquiv_rho_last_one_two :
    ¬ FullVirtualMarkovEquiv ⟨1, VirtualBraidGroup.rho (Fin.last 0)⟩ ⟨1, 1⟩ := by
  intro heq
  have hc := heq.componentCount_eq
  have h1 :
      (⟨1, VirtualBraidGroup.rho (Fin.last 0)⟩ : MarkovVirtualBraid).componentCount = 1 := by
    simpa [MarkovVirtualBraid.componentCount_one] using
      MarkovVirtualBraid.componentCount_virtStabilize (1 : VirtualBraidGroup 1)
  rw [h1, MarkovVirtualBraid.componentCount_one] at hc
  omega

/-- The single virtual crossing `ρ_0` on `2` strands is not virtually Markov equivalent to the
`2`-strand trivial braid. -/
theorem not_virtualMarkovEquiv_rho_last_one_two :
    ¬ VirtualMarkovEquiv ⟨1, VirtualBraidGroup.rho (Fin.last 0)⟩ ⟨1, 1⟩ :=
  fun heq ↦ not_fullVirtualMarkovEquiv_rho_last_one_two
    (FullVirtualMarkovEquiv.ofVirtualMarkovEquiv heq)

end Witnesses

end PaperLib.VirtualBraid
