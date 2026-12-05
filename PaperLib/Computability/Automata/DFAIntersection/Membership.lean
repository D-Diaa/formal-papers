module

public import CslibFrontier.Algorithms.Reachability.Savitch
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import PaperLib.Computability.Automata.DFAIntersection.Basic

import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Relation.RelatesWithinSteps
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# $\mathrm{PSPACE}$ Membership of DFA Intersection Non-Emptiness

Proves that `dfaIntersection` belongs to `Cslib.Complexity.PSPACE encDFAIntersection` by reducing
non-emptiness on well-formed instances to bounded-length reachability in the fixed-width binary
product graph and applying Savitch's midpoint reachability algorithm
(`Cslib.Reachability.exists_polyBounded_space_savitch`).

## Main definitions

* `PaperLib.blockWidth`, `PaperLib.totalWidth`: per-automaton state bit-width and product vertex
  bit-width.
* `PaperLib.encodeTuple`, `PaperLib.initVertex`, `PaperLib.acceptVertex`: fixed-width
  little-endian encoding of product states.
* `PaperLib.productEdge`: polynomial-time directed edge predicate on `{0, 1}^{totalWidth I}`.

## Main results

* `PaperLib.mem_dfaIntersection_iff_savitch`: exact equivalence between `dfaIntersection` and
  Savitch reachability on well-formed instances.
* `PaperLib.mem_PSPACE_dfaIntersection`: `dfaIntersection ∈ PSPACE encDFAIntersection`.

## References

* D. Kozen, *Lower bounds for natural proof systems*, 18th Annual Symposium on Foundations of
  Computer Science (FOCS), 1977, pp. 254–266.
* W. J. Savitch, *Relationships between nondeterministic and deterministic tape complexities*,
  J. Comput. System Sci. **4** (1970), 177–192.
-/

public section

namespace PaperLib

open Cslib Cslib.Complexity Cslib.BitString
open Turing Turing.MultiTapeTM ComputableInPolyTime

/-! ### Fixed-width product vertex encoding and Savitch graph -/

/-- Per-automaton state bit-width `max 1 (max_j D_j.numStates.size)`. -/
@[expose] def blockWidth (I : DFAIntersectionInstance) : ℕ :=
  I.dfas.foldl (fun acc D => max acc D.numStates.size) 1

/-- Total bit-width `k * b(I)` of an encoded product state tuple. -/
@[expose] def totalWidth (I : DFAIntersectionInstance) : ℕ :=
  I.dfas.length * blockWidth I

/-- Encode a list of state indices as concatenated `b`-bit little-endian blocks. -/
@[expose] def encodeTuple (b : ℕ) (qs : List ℕ) : List Bool :=
  qs.flatMap (lowBits b)

/-- Encoded initial product state `(D_0.init, ..., D_{k-1}.init)`. -/
@[expose] def initVertex (I : DFAIntersectionInstance) : List Bool :=
  encodeTuple (blockWidth I) (I.dfas.map SingleAcceptDFA.init)

/-- Encoded accepting product state `(D_0.accept, ..., D_{k-1}.accept)`. -/
@[expose] def acceptVertex (I : DFAIntersectionInstance) : List Bool :=
  encodeTuple (blockWidth I) (I.dfas.map SingleAcceptDFA.accept)

/-- Polynomial-time directed product-transition relation on `{0, 1}^{totalWidth I}`. -/
@[expose] def productEdge (I : DFAIntersectionInstance) (u v : List Bool) : Bool :=
  let k := I.dfas.length
  let b := blockWidth I
  let W := totalWidth I
  let N := (encDFAIntersection I).length
  let rowsU := listRows k b u
  let rowsV := listRows k b v
  (u.length == W) && (v.length == W) &&
    (List.range (min I.alphabetSize N)).any fun c =>
      (I.dfas.zip (rowsU.zip rowsV)).all fun entry =>
        let D := entry.1
        let ru := entry.2.1
        let rv := entry.2.2
        let q := boundedBinaryValue (N + 1) ru.reverse
        let q' := boundedBinaryValue (N + 1) rv.reverse
        decide (q < D.numStates) && decide (q' < D.numStates) && (D.stepNat q c == q')

/-! ### Bit-width and encoding properties -/

theorem one_le_blockWidth (I : DFAIntersectionInstance) : 1 ≤ blockWidth I := by
  unfold blockWidth
  have hgen : ∀ (l : List SingleAcceptDFA) (acc : ℕ),
      1 ≤ acc → 1 ≤ l.foldl (fun acc D => max acc D.numStates.size) acc := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons D l ih =>
      intro acc h
      exact ih _ (le_trans h (le_max_left _ _))
  exact hgen I.dfas 1 le_rfl

theorem size_le_blockWidth_of_mem {I : DFAIntersectionInstance} {D : SingleAcceptDFA}
    (hD : D ∈ I.dfas) : D.numStates.size ≤ blockWidth I := by
  unfold blockWidth
  have hgen : ∀ (l : List SingleAcceptDFA) (acc : ℕ),
      D ∈ l → D.numStates.size ≤ l.foldl (fun acc D => max acc D.numStates.size) acc := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons E l ih =>
      intro acc h
      have hacc : ∀ (l' : List SingleAcceptDFA) (a : ℕ),
          a ≤ l'.foldl (fun x y => max x y.numStates.size) a := by
        intro l'
        induction l' with
        | nil => intro a; exact le_rfl
        | cons F l' ih' => intro a; exact le_trans (le_max_left _ _) (ih' _)
      rcases List.mem_cons.mp h with rfl | hmem
      · exact le_trans (le_max_right acc D.numStates.size) (hacc l _)
      · exact ih _ hmem
  exact hgen I.dfas 1 hD

theorem lt_two_pow_blockWidth_of_mem {I : DFAIntersectionInstance} {D : SingleAcceptDFA}
    (hD : D ∈ I.dfas) : D.numStates < 2 ^ blockWidth I :=
  lt_of_lt_of_le (Nat.lt_size_self D.numStates)
    (Nat.pow_le_pow_right (by omega) (size_le_blockWidth_of_mem hD))

theorem length_encodeTuple (b : ℕ) (qs : List ℕ) :
    (encodeTuple b qs).length = qs.length * b := by
  induction qs with
  | nil => simp [encodeTuple]
  | cons q qs ih =>
    simp only [encodeTuple, List.flatMap_cons, List.length_append, length_lowBits,
      List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
    omega

@[simp]
theorem length_initVertex (I : DFAIntersectionInstance) :
    (initVertex I).length = totalWidth I := by
  simp [initVertex, totalWidth, length_encodeTuple]

@[simp]
theorem length_acceptVertex (I : DFAIntersectionInstance) :
    (acceptVertex I).length = totalWidth I := by
  simp [acceptVertex, totalWidth, length_encodeTuple]

private lemma binaryValue_reverse_lowBits {K n : ℕ} (hn : n < 2 ^ K) :
    binaryValue (lowBits K n).reverse = n := by
  have hsz : n.size ≤ K := Nat.size_le.mpr hn
  have hfold : ∀ w : List Bool, binaryValue w.reverse = w.foldr Nat.bit 0 := by
    intro w
    simp only [binaryValue, List.foldl_reverse, ← Nat.bit_val]
  rw [hfold]
  exact Nat.foldr_bit_testBit hsz

private lemma lowBits_eq_of_binaryValue_reverse_eq {K n : ℕ} {r : List Bool}
    (hr : r.length = K) (hn : n < 2 ^ K) (hv : binaryValue r.reverse = n) :
    r = lowBits K n := by
  have h1 : r.reverse.length = (lowBits K n).reverse.length := by
    simp [hr, length_lowBits]
  have h2 : binaryValue r.reverse = binaryValue (lowBits K n).reverse := by
    rw [hv, binaryValue_reverse_lowBits hn]
  have hrev := binaryValue_injective_of_length_eq h1 h2
  simpa using congrArg List.reverse hrev

private lemma listRows_encodeTuple (b : ℕ) (qs : List ℕ) :
    listRows qs.length b (encodeTuple b qs) = qs.map (lowBits b) := by
  have hlen : ∀ w ∈ qs.map (lowBits b), w.length = b := by
    intro w hw
    simp only [List.mem_map] at hw
    rcases hw with ⟨q, _, rfl⟩
    exact length_lowBits b q
  have hflat : (qs.map (lowBits b)).flatten = encodeTuple b qs := by
    simp [encodeTuple, List.flatMap_def]
  simpa only [List.length_map, hflat] using listRows_flatten (qs.map (lowBits b)) hlen

private lemma flatten_listRows_eq {k b : ℕ} {u : List Bool} (hu : u.length = k * b) :
    (listRows k b u).flatten = u := by
  have hlen : (listRows k b u).flatten.length = u.length := by
    have hmem : ∀ r ∈ listRows k b u, r.length = b := fun _ hr => length_of_mem_listRows hr
    rw [List.length_flatten, List.map_congr_left (fun r hr => hmem r hr),
      List.map_const', List.sum_replicate, length_listRows, smul_eq_mul, hu]
  refine List.ext_getElem hlen fun idx h1 h2 => ?_
  by_cases hb : b = 0
  · subst hb; omega
  have hbpos : 0 < b := Nat.pos_of_ne_zero hb
  have hidx_lt : idx < b * k := by
    rw [hu, Nat.mul_comm] at h2
    exact h2
  set row := idx / b
  set col := idx % b
  have hrow : row < k := Nat.div_lt_of_lt_mul hidx_lt
  have hcol : col < b := Nat.mod_lt idx hbpos
  have heq_idx : row * b + col = idx := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hmem : ∀ r ∈ listRows k b u, r.length = b := fun _ hr => length_of_mem_listRows hr
  have hrow_eq := listRow_flatten hmem (i := row) (by simpa [length_listRows] using hrow)
  have hgetD_left : ((listRows k b u).flatten).getD idx false =
      (listRow b row (listRows k b u).flatten).getD col false := by
    rw [getD_listRow hcol, heq_idx]
  have hgetD_row : ((listRows k b u).getD row []).getD col false = u.getD idx false := by
    have hrow_idx : (listRows k b u).getD row [] = listRow b row u := by
      simp [listRows, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hrow]
    rw [hrow_idx, getD_listRow hcol, heq_idx]
  rw [hrow_eq] at hgetD_left
  have hleft : (listRows k b u).flatten[idx] = ((listRows k b u).flatten).getD idx false := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  have hright : u[idx] = u.getD idx false := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rw [hleft, hgetD_left, hgetD_row, ← hright]

/-! ### Polynomial-time certificates for Savitch graph primitives -/

private lemma size_le_encNat (n : ℕ) : n.size ≤ (encNat n).length := by
  rw [encNat_apply, Nat.size_eq_bits_len]

@[fun_prop]
theorem computableInPolyTime_blockWidth :
    ComputableInPolyTime blockWidth encDFAIntersection encUnary := by
  have hdfas : ComputableInPolyTime (fun I : DFAIntersectionInstance => I.dfas)
      encDFAIntersection (encList encSingleAcceptDFA) :=
    (encDFAIntersection_dfas_polyTime id').of_enc_eq fun _ => rfl
  have hstep : ComputableInPolyTime
      (fun p : ℕ × SingleAcceptDFA => max p.1 p.2.numStates.size)
      (encPair encUnary encSingleAcceptDFA) encUnary :=
    unary_max.comp ((fst _ _).prod
      (binary_size.comp (encSingleAcceptDFA_numStates_polyTime (snd _ _))))
  have hB : PolyBounded (fun I => (encDFAIntersection I).length)
      (fun I => (encDFAIntersection I).length + 2) :=
    (unary_add' (encoding_length encDFAIntersection) (const 2)).polyBounded
  have hstates : ∀ (I : DFAIntersectionInstance) (i : ℕ), i ≤ I.dfas.length →
      (encUnary ((I.dfas.take i).foldl (fun acc D => max acc D.numStates.size) 1)).length ≤
        (encDFAIntersection I).length + 2 := by
    intro I i _
    have hle : ∀ (l : List SingleAcceptDFA),
        (∀ D ∈ l, D ∈ I.dfas) →
        l.foldl (fun acc D => max acc D.numStates.size) 1 ≤ (encDFAIntersection I).length + 1 := by
      intro l hl
      have hgen : ∀ (acc : ℕ), acc ≤ (encDFAIntersection I).length + 1 →
          l.foldl (fun acc D => max acc D.numStates.size) acc ≤
            (encDFAIntersection I).length + 1 := by
        induction l with
        | nil => intro acc ha; exact ha
        | cons D l ih =>
          intro acc ha
          refine ih (fun E hE => hl E (List.mem_cons_of_mem D hE)) _ ?_
          have hD : D ∈ I.dfas := hl D List.mem_cons_self
          have hsz : D.numStates.size ≤ (encDFAIntersection I).length := by
            refine (size_le_encNat D.numStates).trans ?_
            refine le_trans ?_ (length_encSingleAcceptDFA_le I hD)
            rw [encSingleAcceptDFA_apply]
            dsimp only [encSingleAcceptDFAFields]
            exact length_le_encPair_left encNat _ (D.numStates, D.init, D.accept, D.table)
          exact max_le ha (le_trans hsz (Nat.le_succ _))
      exact hgen 1 (by omega)
    have hval := hle (I.dfas.take i) (fun D hD => List.mem_of_mem_take hD)
    simp only [encUnary_apply, List.length_replicate]
    omega
  exact (foldl' hdfas (const 1) hstep hB hstates).of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_totalWidth :
    ComputableInPolyTime totalWidth encDFAIntersection encUnary := by
  have hdfas : ComputableInPolyTime (fun I : DFAIntersectionInstance => I.dfas)
      encDFAIntersection (encList encSingleAcceptDFA) :=
    (encDFAIntersection_dfas_polyTime id').of_enc_eq fun _ => rfl
  exact (unary_mul' (length_list encSingleAcceptDFA |>.comp hdfas)
    computableInPolyTime_blockWidth).of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_initVertex :
    ComputableInPolyTime initVertex encDFAIntersection encBits := by
  have hdfas : ComputableInPolyTime (fun I : DFAIntersectionInstance => I.dfas)
      encDFAIntersection (encList encSingleAcceptDFA) :=
    (encDFAIntersection_dfas_polyTime id').of_enc_eq fun _ => rfl
  have hbody : ComputableInPolyTime
      (fun p : DFAIntersectionInstance × SingleAcceptDFA =>
        lowBits (blockWidth p.1) p.2.init)
      (encPair encDFAIntersection encSingleAcceptDFA) encBits :=
    bitsLow (computableInPolyTime_blockWidth.comp (fst _ _))
      (encSingleAcceptDFA_init_polyTime (snd _ _))
  exact (flatMapToBitsWithInput (f := fun I D => lowBits (blockWidth I) D.init)
    hdfas hbody).of_enc_eq fun I => by
      simp only [initVertex, encodeTuple, List.flatMap_map]

@[fun_prop]
theorem computableInPolyTime_acceptVertex :
    ComputableInPolyTime acceptVertex encDFAIntersection encBits := by
  have hdfas : ComputableInPolyTime (fun I : DFAIntersectionInstance => I.dfas)
      encDFAIntersection (encList encSingleAcceptDFA) :=
    (encDFAIntersection_dfas_polyTime id').of_enc_eq fun _ => rfl
  have hbody : ComputableInPolyTime
      (fun p : DFAIntersectionInstance × SingleAcceptDFA =>
        lowBits (blockWidth p.1) p.2.accept)
      (encPair encDFAIntersection encSingleAcceptDFA) encBits :=
    bitsLow (computableInPolyTime_blockWidth.comp (fst _ _))
      (encSingleAcceptDFA_accept_polyTime (snd _ _))
  exact (flatMapToBitsWithInput (f := fun I D => lowBits (blockWidth I) D.accept)
    hdfas hbody).of_enc_eq fun I => by
      simp only [acceptVertex, encodeTuple, List.flatMap_map]

private lemma computableInPolyTime_listReverse_bits :
    ComputableInPolyTime List.reverse encBits encBits :=
  listToBits.comp ((listReverse encBool).comp bitsToList)

private lemma computableInPolyTime_productEdge :
    ComputableInPolyTime (fun q : DFAIntersectionInstance × List Bool × List Bool =>
      productEdge q.1 q.2.1 q.2.2) (Reachability.encEdgeArgs encDFAIntersection) encBool := by
  let γ := DFAIntersectionInstance × List Bool × List Bool
  let encγ : γ ↪ List Bool := Reachability.encEdgeArgs encDFAIntersection
  have hI : ComputableInPolyTime (fun q : γ => q.1) encγ encDFAIntersection := fst _ _
  have hu : ComputableInPolyTime (fun q : γ => q.2.1) encγ encBits := fst _ _ |>.comp (snd _ _)
  have hv : ComputableInPolyTime (fun q : γ => q.2.2) encγ encBits := snd _ _ |>.comp (snd _ _)
  have hW : ComputableInPolyTime (fun q : γ => totalWidth q.1) encγ encUnary :=
    computableInPolyTime_totalWidth.comp hI
  have hb : ComputableInPolyTime (fun q : γ => blockWidth q.1) encγ encUnary :=
    computableInPolyTime_blockWidth.comp hI
  have hdfas : ComputableInPolyTime (fun q : γ => q.1.dfas)
      encγ (encList encSingleAcceptDFA) :=
    (encDFAIntersection_dfas_polyTime hI).of_enc_eq fun _ => rfl
  have hk : ComputableInPolyTime (fun q : γ => q.1.dfas.length) encγ encUnary :=
    length_list encSingleAcceptDFA |>.comp hdfas
  have hN : ComputableInPolyTime (fun q : γ => (encDFAIntersection q.1).length) encγ encUnary :=
    (encoding_length encDFAIntersection).comp hI
  have hlenU : ComputableInPolyTime (fun q : γ => q.2.1.length == totalWidth q.1) encγ encBool :=
    unary_beq' (length_bits.comp hu) hW
  have hlenV : ComputableInPolyTime (fun q : γ => q.2.2.length == totalWidth q.1) encγ encBool :=
    unary_beq' (length_bits.comp hv) hW
  have hrowsU : ComputableInPolyTime (fun q : γ => listRows q.1.dfas.length (blockWidth q.1) q.2.1)
      encγ (encList encBits) :=
    bitsRowsWithInput hk hb hu
  have hrowsV : ComputableInPolyTime (fun q : γ => listRows q.1.dfas.length (blockWidth q.1) q.2.2)
      encγ (encList encBits) :=
    bitsRowsWithInput hk hb hv
  have htriples : ComputableInPolyTime
      (fun q : γ => q.1.dfas.zip
        ((listRows q.1.dfas.length (blockWidth q.1) q.2.1).zip
         (listRows q.1.dfas.length (blockWidth q.1) q.2.2)))
      encγ (encList (encPair encSingleAcceptDFA (encPair encBits encBits))) :=
    (zip encSingleAcceptDFA (encPair encBits encBits)).comp
      (hdfas.prod ((zip encBits encBits).comp (hrowsU.prod hrowsV)))
  have hmin : ComputableInPolyTime
      (fun q : γ => min q.1.alphabetSize (encDFAIntersection q.1).length)
      encγ encUnary :=
    (binary_min_unary' hN (encDFAIntersection_alphabetSize_polyTime hI)).of_enc_eq
      fun q => by simp [min_comm]
  have hcands : ComputableInPolyTime
      (fun q : γ => List.range (min q.1.alphabetSize (encDFAIntersection q.1).length))
      encγ (encList encUnary) :=
    range.comp hmin
  let entryEnc := encPair encSingleAcceptDFA (encPair encBits encBits)
  let checkFn : γ × ℕ → (SingleAcceptDFA × List Bool × List Bool) → Bool := fun s entry =>
    let N := (encDFAIntersection s.1.1).length
    let q := boundedBinaryValue (N + 1) entry.2.1.reverse
    let q' := boundedBinaryValue (N + 1) entry.2.2.reverse
    decide (q < entry.1.numStates) && decide (q' < entry.1.numStates) &&
      (entry.1.stepNat q s.2 == q')
  have hcheck : ComputableInPolyTime
      (fun p : (γ × ℕ) × (SingleAcceptDFA × List Bool × List Bool) => checkFn p.1 p.2)
      (encPair (encPair encγ encUnary) entryEnc) encBool := by
    have hctx : ComputableInPolyTime (fun p : (γ × ℕ) × _ => p.1)
        (encPair (encPair encγ encUnary) entryEnc) (encPair encγ encUnary) := fst _ _
    have hent : ComputableInPolyTime (fun p : (γ × ℕ) × _ => p.2)
        (encPair (encPair encγ encUnary) entryEnc) entryEnc := snd _ _
    have hN1 : ComputableInPolyTime
        (fun p : (γ × ℕ) × _ => (encDFAIntersection p.1.1.1).length + 1)
        (encPair (encPair encγ encUnary) entryEnc) encUnary :=
      unary_add' (hN.comp (fst encγ encUnary |>.comp hctx)) (const 1)
    have hc : ComputableInPolyTime (fun p : (γ × ℕ) × _ => p.1.2)
        (encPair (encPair encγ encUnary) entryEnc) encUnary :=
      snd encγ encUnary |>.comp hctx
    have hD : ComputableInPolyTime (fun p : (γ × ℕ) × _ => p.2.1)
        (encPair (encPair encγ encUnary) entryEnc) encSingleAcceptDFA :=
      fst encSingleAcceptDFA (encPair encBits encBits) |>.comp hent
    have hru : ComputableInPolyTime (fun p : (γ × ℕ) × _ => p.2.2.1)
        (encPair (encPair encγ encUnary) entryEnc) encBits :=
      fst encBits encBits |>.comp (snd encSingleAcceptDFA (encPair encBits encBits) |>.comp hent)
    have hrv : ComputableInPolyTime (fun p : (γ × ℕ) × _ => p.2.2.2)
        (encPair (encPair encγ encUnary) entryEnc) encBits :=
      snd encBits encBits |>.comp (snd encSingleAcceptDFA (encPair encBits encBits) |>.comp hent)
    have hq : ComputableInPolyTime
        (fun p : (γ × ℕ) × _ =>
          boundedBinaryValue ((encDFAIntersection p.1.1.1).length + 1) p.2.2.1.reverse)
        (encPair (encPair encγ encUnary) entryEnc) encUnary :=
      bitsBoundedBinaryValueWithInput hN1 (computableInPolyTime_listReverse_bits.comp hru)
    have hq' : ComputableInPolyTime
        (fun p : (γ × ℕ) × _ =>
          boundedBinaryValue ((encDFAIntersection p.1.1.1).length + 1) p.2.2.2.reverse)
        (encPair (encPair encγ encUnary) entryEnc) encUnary :=
      bitsBoundedBinaryValueWithInput hN1 (computableInPolyTime_listReverse_bits.comp hrv)
    have hnum : ComputableInPolyTime (fun p : (γ × ℕ) × _ => p.2.1.numStates)
        (encPair (encPair encγ encUnary) entryEnc) encNat :=
      encSingleAcceptDFA_numStates_polyTime hD
    have htab : ComputableInPolyTime (fun p : (γ × ℕ) × _ => p.2.1.table)
        (encPair (encPair encγ encUnary) entryEnc) (encList (encList encNat)) :=
      (encSingleAcceptDFA_table_polyTime hD).of_enc_eq fun _ => rfl
    have hlt1 := binary_lt' (unary_to_binary.comp hq) hnum
    have hlt2 := binary_lt' (unary_to_binary.comp hq') hnum
    have hrow : ComputableInPolyTime (fun p : (γ × ℕ) × _ => p.2.1.table.getD
        (boundedBinaryValue ((encDFAIntersection p.1.1.1).length + 1) p.2.2.1.reverse) [])
        (encPair (encPair encγ encUnary) entryEnc) (encList encNat) :=
      listGetDWithInput htab hq []
    have hstep : ComputableInPolyTime (fun p : (γ × ℕ) × _ =>
        p.2.1.stepNat
          (boundedBinaryValue ((encDFAIntersection p.1.1.1).length + 1) p.2.2.1.reverse) p.1.2)
        (encPair (encPair encγ encUnary) entryEnc) encNat :=
      (listGetDWithInput hrow hc 0).of_enc_eq fun _ => rfl
    have heq : ComputableInPolyTime (fun p : (γ × ℕ) × _ =>
        p.2.1.stepNat
          (boundedBinaryValue ((encDFAIntersection p.1.1.1).length + 1) p.2.2.1.reverse) p.1.2 ==
          boundedBinaryValue ((encDFAIntersection p.1.1.1).length + 1) p.2.2.2.reverse)
        (encPair (encPair encγ encUnary) entryEnc) encBool :=
      hstep.beq (unary_to_binary.comp hq')
    exact (bool_and.comp ((bool_and.comp (hlt1.prod hlt2)).prod heq)).of_enc_eq fun _ => rfl
  let candsTest : γ → ℕ → Bool := fun q c =>
    (q.1.dfas.zip
      ((listRows q.1.dfas.length (blockWidth q.1) q.2.1).zip
       (listRows q.1.dfas.length (blockWidth q.1) q.2.2))).all (checkFn (q, c))
  have hall : ComputableInPolyTime (fun p : γ × ℕ => candsTest p.1 p.2)
      (encPair encγ encUnary) encBool :=
    allWithInput (htriples.comp (fst encγ encUnary)) hcheck
  have hany := anyWithInput hcands hall
  exact (bool_and.comp ((bool_and.comp (hlenU.prod hlenV)).prod hany)).of_enc_eq fun q => by
    simp only [productEdge, candsTest, checkFn, Function.comp_apply]

/-! ### Correctness of Savitch reachability characterization -/

private lemma productEdge_encodeTuple_iff {I : DFAIntersectionInstance} (hI : I.WellFormed)
    {qs qs' : List ℕ}
    (hqs : List.Forall₂ (fun D q => q < D.numStates) I.dfas qs)
    (hqs' : List.Forall₂ (fun D q' => q' < D.numStates) I.dfas qs') :
    productEdge I (encodeTuple (blockWidth I) qs) (encodeTuple (blockWidth I) qs') = true ↔
      ∃ c < I.alphabetSize,
        List.Forall₂ (fun D (p : ℕ × ℕ) => D.stepNat p.1 c = p.2) I.dfas (qs.zip qs') := by
  set b := blockWidth I
  set N := (encDFAIntersection I).length
  have ha_le : I.alphabetSize ≤ N := alphabetSize_le_enc_of_wellFormed hI
  have hlen1 : qs.length = I.dfas.length := hqs.length_eq.symm
  have hlen2 : qs'.length = I.dfas.length := hqs'.length_eq.symm
  have hlenU : (encodeTuple b qs).length = totalWidth I := by
    rw [length_encodeTuple, hlen1, totalWidth]
  have hlenV : (encodeTuple b qs').length = totalWidth I := by
    rw [length_encodeTuple, hlen2, totalWidth]
  have hrowsU : listRows I.dfas.length b (encodeTuple b qs) = qs.map (lowBits b) := by
    simpa only [hlen1] using listRows_encodeTuple b qs
  have hrowsV : listRows I.dfas.length b (encodeTuple b qs') = qs'.map (lowBits b) := by
    simpa only [hlen2] using listRows_encodeTuple b qs'
  dsimp only [productEdge]
  have hmin : min I.alphabetSize (encDFAIntersection I).length = I.alphabetSize :=
    min_eq_left ha_le
  rw [hlenU, hlenV, hrowsU, hrowsV, hmin]
  simp only [beq_self_eq_true, Bool.true_and, List.any_eq_true, List.mem_range, List.all_eq_true]
  constructor
  · rintro ⟨c, hc, hall⟩
    refine ⟨c, hc, ?_⟩
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hlen1, hlen2], fun j hj1 hj2 => ?_⟩
    have hj_dfas : j < I.dfas.length := hj1
    have hj_qs : j < qs.length := hlen1.symm ▸ hj_dfas
    have hj_qs' : j < qs'.length := hlen2.symm ▸ hj_dfas
    have hmem : (I.dfas[j], (lowBits b qs[j], lowBits b qs'[j])) ∈
        I.dfas.zip ((qs.map (lowBits b)).zip (qs'.map (lowBits b))) := by
      rw [List.mem_iff_getElem]
      refine ⟨j, by simp [hlen1, hlen2, hj_dfas], ?_⟩
      simp [List.getElem_zip]
    have hent := hall _ hmem
    have hD : I.dfas[j] ∈ I.dfas := List.getElem_mem hj_dfas
    have hq_lt : qs[j] < I.dfas[j].numStates := List.forall₂_iff_get.mp hqs |>.2 j hj_dfas hj_qs
    have hq'_lt : qs'[j] < I.dfas[j].numStates := List.forall₂_iff_get.mp hqs' |>.2 j hj_dfas hj_qs'
    have hD_le : I.dfas[j].numStates ≤ N := numStates_le_enc_of_wellFormed hI hD
    have hbv1 : boundedBinaryValue ((encDFAIntersection I).length + 1) (lowBits b qs[j]).reverse =
        qs[j] := by
      rw [boundedBinaryValue_eq,
        binaryValue_reverse_lowBits (lt_trans hq_lt (lt_two_pow_blockWidth_of_mem hD))]
      exact min_eq_right (Nat.le_succ_of_le (hq_lt.le.trans hD_le))
    have hbv2 : boundedBinaryValue ((encDFAIntersection I).length + 1) (lowBits b qs'[j]).reverse =
        qs'[j] := by
      rw [boundedBinaryValue_eq,
        binaryValue_reverse_lowBits (lt_trans hq'_lt (lt_two_pow_blockWidth_of_mem hD))]
      exact min_eq_right (Nat.le_succ_of_le (hq'_lt.le.trans hD_le))
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hent
    rw [hbv1, hbv2] at hent
    simpa [List.getElem_zip] using hent.2
  · rintro ⟨c, hc, hrel⟩
    refine ⟨c, hc, fun entry hentry => ?_⟩
    rw [List.mem_iff_getElem] at hentry
    rcases hentry with ⟨j, hj, rfl⟩
    have hj_dfas : j < I.dfas.length := by
      simp only [List.length_zip, lt_inf_iff] at hj
      exact hj.1
    have hj_qs : j < qs.length := hlen1.symm ▸ hj_dfas
    have hj_qs' : j < qs'.length := hlen2.symm ▸ hj_dfas
    have hD : I.dfas[j] ∈ I.dfas := List.getElem_mem hj_dfas
    have hq_lt : qs[j] < I.dfas[j].numStates := List.forall₂_iff_get.mp hqs |>.2 j hj_dfas hj_qs
    have hq'_lt : qs'[j] < I.dfas[j].numStates := List.forall₂_iff_get.mp hqs' |>.2 j hj_dfas hj_qs'
    have hD_le : I.dfas[j].numStates ≤ N := numStates_le_enc_of_wellFormed hI hD
    have hstep := List.forall₂_iff_get.mp hrel |>.2 j hj_dfas (by simp [hj_qs, hj_qs'])
    simp only [List.get_eq_getElem, List.getElem_zip, List.getElem_map] at hstep ⊢
    have hbv1 : boundedBinaryValue ((encDFAIntersection I).length + 1) (lowBits b qs[j]).reverse =
        qs[j] := by
      rw [boundedBinaryValue_eq,
        binaryValue_reverse_lowBits (lt_trans hq_lt (lt_two_pow_blockWidth_of_mem hD))]
      exact min_eq_right (Nat.le_succ_of_le (hq_lt.le.trans hD_le))
    have hbv2 : boundedBinaryValue ((encDFAIntersection I).length + 1) (lowBits b qs'[j]).reverse =
        qs'[j] := by
      rw [boundedBinaryValue_eq,
        binaryValue_reverse_lowBits (lt_trans hq'_lt (lt_two_pow_blockWidth_of_mem hD))]
      exact min_eq_right (Nat.le_succ_of_le (hq'_lt.le.trans hD_le))
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    rw [hbv1, hbv2]
    exact ⟨⟨hq_lt, hq'_lt⟩, hstep⟩

private lemma exists_tuple_of_productEdge {I : DFAIntersectionInstance} (hI : I.WellFormed)
    {u v : List Bool} (hedge : productEdge I u v = true) :
    ∃ qs qs' : List ℕ,
      List.Forall₂ (fun D q => q < D.numStates) I.dfas qs ∧
      List.Forall₂ (fun D q' => q' < D.numStates) I.dfas qs' ∧
      u = encodeTuple (blockWidth I) qs ∧
      v = encodeTuple (blockWidth I) qs' ∧
      ∃ c < I.alphabetSize,
        List.Forall₂ (fun D (p : ℕ × ℕ) => D.stepNat p.1 c = p.2) I.dfas (qs.zip qs') := by
  set k := I.dfas.length
  set b := blockWidth I
  let N := (encDFAIntersection I).length
  dsimp only [productEdge] at hedge
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range,
    List.all_eq_true] at hedge
  rcases hedge with ⟨⟨hu, hv⟩, c, hc, hall⟩
  have hc' : c < I.alphabetSize := lt_of_lt_of_le hc (min_le_left _ _)
  set rowsU := listRows k b u
  set rowsV := listRows k b v
  let qs := rowsU.map (fun r => boundedBinaryValue (N + 1) r.reverse)
  let qs' := rowsV.map (fun r => boundedBinaryValue (N + 1) r.reverse)
  have hlen_rowsU : rowsU.length = k := length_listRows k b u
  have hlen_rowsV : rowsV.length = k := length_listRows k b v
  have hqs : List.Forall₂ (fun D q => q < D.numStates) I.dfas qs := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [qs, hlen_rowsU, k], fun j hj1 hj2 => ?_⟩
    have hmem : (I.dfas[j], (rowsU[j], rowsV[j])) ∈ I.dfas.zip (rowsU.zip rowsV) := by
      rw [List.mem_iff_getElem]
      refine ⟨j, by simp [hlen_rowsU, hlen_rowsV, hj1, k], ?_⟩
      simp [List.getElem_zip]
    have hent := hall _ hmem
    simp only [decide_eq_true_eq] at hent
    simpa [qs, N] using hent.1.1
  have hqs' : List.Forall₂ (fun D q' => q' < D.numStates) I.dfas qs' := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [qs', hlen_rowsV, k], fun j hj1 hj2 => ?_⟩
    have hmem : (I.dfas[j], (rowsU[j], rowsV[j])) ∈ I.dfas.zip (rowsU.zip rowsV) := by
      rw [List.mem_iff_getElem]
      refine ⟨j, by simp [hlen_rowsU, hlen_rowsV, hj1, k], ?_⟩
      simp [List.getElem_zip]
    have hent := hall _ hmem
    simp only [decide_eq_true_eq] at hent
    simpa [qs', N] using hent.1.2
  have hu_enc : u = encodeTuple b qs := by
    have hflat_u : rowsU.flatten = u := flatten_listRows_eq hu
    have hmap_u : rowsU = qs.map (lowBits b) := by
      refine List.ext_getElem (by simp [qs, hlen_rowsU]) fun j hj1 hj2 => ?_
      have hj_k : j < k := hlen_rowsU ▸ hj1
      have hqj : j < qs.length := by simp [qs, hlen_rowsU, hj_k]
      have hD : I.dfas[j] ∈ I.dfas := List.getElem_mem hj_k
      have hq_lt : qs[j] < I.dfas[j].numStates := List.forall₂_iff_get.mp hqs |>.2 j hj_k hqj
      have hD_le : I.dfas[j].numStates ≤ N := numStates_le_enc_of_wellFormed hI hD
      have hqsj : qs[j] = boundedBinaryValue (N + 1) rowsU[j].reverse := by simp [qs]
      have hbv_eq : binaryValue rowsU[j].reverse = qs[j] := by
        have hmin : min (N + 1) (binaryValue rowsU[j].reverse) = qs[j] :=
          (boundedBinaryValue_eq (N + 1) rowsU[j].reverse).symm.trans hqsj.symm
        have hlt_bv : binaryValue rowsU[j].reverse < N + 1 := by
          by_contra hge
          have hle : N + 1 ≤ binaryValue rowsU[j].reverse := Nat.not_lt.mp hge
          rw [min_eq_left hle] at hmin
          have : qs[j] ≤ N := Nat.le_of_lt_succ (lt_of_lt_of_le hq_lt (Nat.le_succ_of_le hD_le))
          omega
        rw [← hmin, min_eq_right hlt_bv.le]
      have hrlen : rowsU[j].length = b := length_of_mem_listRows (List.getElem_mem hj1)
      simpa [qs] using lowBits_eq_of_binaryValue_reverse_eq hrlen
        (lt_trans hq_lt (lt_two_pow_blockWidth_of_mem hD)) hbv_eq
    calc u = rowsU.flatten := hflat_u.symm
      _ = (qs.map (lowBits b)).flatten := congrArg List.flatten hmap_u
      _ = encodeTuple b qs := by simp [encodeTuple, List.flatMap_def]
  have hv_enc : v = encodeTuple b qs' := by
    have hflat_v : rowsV.flatten = v := flatten_listRows_eq hv
    have hmap_v : rowsV = qs'.map (lowBits b) := by
      refine List.ext_getElem (by simp [qs', hlen_rowsV]) fun j hj1 hj2 => ?_
      have hj_k : j < k := hlen_rowsV ▸ hj1
      have hqj' : j < qs'.length := by simp [qs', hlen_rowsV, hj_k]
      have hD : I.dfas[j] ∈ I.dfas := List.getElem_mem hj_k
      have hq_lt : qs'[j] < I.dfas[j].numStates := List.forall₂_iff_get.mp hqs' |>.2 j hj_k hqj'
      have hD_le : I.dfas[j].numStates ≤ N := numStates_le_enc_of_wellFormed hI hD
      have hqsj' : qs'[j] = boundedBinaryValue (N + 1) rowsV[j].reverse := by simp [qs']
      have hbv_eq : binaryValue rowsV[j].reverse = qs'[j] := by
        have hmin : min (N + 1) (binaryValue rowsV[j].reverse) = qs'[j] :=
          (boundedBinaryValue_eq (N + 1) rowsV[j].reverse).symm.trans hqsj'.symm
        have hlt_bv : binaryValue rowsV[j].reverse < N + 1 := by
          by_contra hge
          have hle : N + 1 ≤ binaryValue rowsV[j].reverse := Nat.not_lt.mp hge
          rw [min_eq_left hle] at hmin
          have : qs'[j] ≤ N := Nat.le_of_lt_succ (lt_of_lt_of_le hq_lt (Nat.le_succ_of_le hD_le))
          omega
        rw [← hmin, min_eq_right hlt_bv.le]
      have hrlen : rowsV[j].length = b := length_of_mem_listRows (List.getElem_mem hj1)
      simpa [qs'] using lowBits_eq_of_binaryValue_reverse_eq hrlen
        (lt_trans hq_lt (lt_two_pow_blockWidth_of_mem hD)) hbv_eq
    calc v = rowsV.flatten := hflat_v.symm
      _ = (qs'.map (lowBits b)).flatten := congrArg List.flatten hmap_v
      _ = encodeTuple b qs' := by simp [encodeTuple, List.flatMap_def]
  refine ⟨qs, qs', hqs, hqs', hu_enc, hv_enc, c, hc', ?_⟩
  rw [List.forall₂_iff_get]
  refine ⟨by simp [qs, qs', hlen_rowsU, hlen_rowsV, k], fun j hj1 hj2 => ?_⟩
  have hj_k : j < k := hj1
  have hmem : (I.dfas[j], (rowsU[j], rowsV[j])) ∈ I.dfas.zip (rowsU.zip rowsV) := by
    rw [List.mem_iff_getElem]
    refine ⟨j, by simp [hlen_rowsU, hlen_rowsV, hj_k, k], ?_⟩
    simp [List.getElem_zip]
  have hent := hall _ hmem
  simp only [decide_eq_true_eq] at hent
  simpa [qs, qs', N, List.getElem_zip] using hent.2

private lemma encodeTuple_inj {I : DFAIntersectionInstance} {qs₁ qs₂ : List ℕ}
    (hqs₁ : List.Forall₂ (fun D q => q < D.numStates) I.dfas qs₁)
    (hqs₂ : List.Forall₂ (fun D q => q < D.numStates) I.dfas qs₂)
    (heq : encodeTuple (blockWidth I) qs₁ = encodeTuple (blockWidth I) qs₂) :
    qs₁ = qs₂ := by
  have hlen : qs₁.length = qs₂.length := hqs₁.length_eq.symm.trans hqs₂.length_eq
  have hrows : listRows qs₁.length (blockWidth I) (encodeTuple (blockWidth I) qs₁) =
      listRows qs₂.length (blockWidth I) (encodeTuple (blockWidth I) qs₂) := by
    rw [hlen, heq]
  rw [listRows_encodeTuple, listRows_encodeTuple] at hrows
  refine List.ext_getElem hlen fun j hj1 hj2 => ?_
  have hj_dfas : j < I.dfas.length := hqs₁.length_eq ▸ hj1
  have hD : I.dfas[j] ∈ I.dfas := List.getElem_mem hj_dfas
  have h1 : qs₁[j] < I.dfas[j].numStates := List.forall₂_iff_get.mp hqs₁ |>.2 j hj_dfas hj1
  have h2 : qs₂[j] < I.dfas[j].numStates := List.forall₂_iff_get.mp hqs₂ |>.2 j hj_dfas hj2
  have hrow_eq : lowBits (blockWidth I) qs₁[j] = lowBits (blockWidth I) qs₂[j] := by
    have := congrArg (fun l => l[j]?) hrows
    simpa [List.getElem?_map, List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] using this
  have hbv := congrArg (fun r => binaryValue r.reverse) hrow_eq
  rw [binaryValue_reverse_lowBits (lt_trans h1 (lt_two_pow_blockWidth_of_mem hD)),
    binaryValue_reverse_lowBits (lt_trans h2 (lt_two_pow_blockWidth_of_mem hD))] at hbv
  exact hbv

private def productRel (I : DFAIntersectionInstance) : List Bool → List Bool → Prop :=
  fun a b => a.length = totalWidth I ∧ b.length = totalWidth I ∧ productEdge I a b = true

private lemma exists_word_iff_relatesInSteps {I : DFAIntersectionInstance} (hI : I.WellFormed)
    (t : ℕ) (qs : List ℕ) (hqs : List.Forall₂ (fun D q => q < D.numStates) I.dfas qs) :
    (∃ w : List (Fin I.alphabetSize), w.length = t ∧
      List.Forall₂ (fun D q => D.runNat q (w.map Fin.val) = D.accept) I.dfas qs) ↔
    Relation.RelatesInSteps (productRel I) (encodeTuple (blockWidth I) qs) (acceptVertex I) t := by
  have hI' : I.dfas ≠ [] ∧ ∀ D ∈ I.dfas, D.WellFormed I.alphabetSize := hI
  induction t generalizing qs with
  | zero =>
    constructor
    · rintro ⟨w, hwlen, hacc⟩
      have hwnil : w = [] := List.length_eq_zero_iff.mp hwlen
      subst hwnil
      have hqs_acc : qs = I.dfas.map SingleAcceptDFA.accept := by
        refine List.ext_getElem (by simp [hqs.length_eq]) fun j hj1 hj2 => ?_
        have hj_dfas : j < I.dfas.length := hqs.length_eq ▸ hj1
        have h := List.forall₂_iff_get.mp hacc |>.2 j hj_dfas hj1
        simpa using h
      rw [hqs_acc]
      exact Relation.RelatesInSteps.refl _
    · intro hrel
      have h := Relation.RelatesInSteps.zero_iff.mp hrel
      have hacc_valid : List.Forall₂ (fun D q => q < D.numStates) I.dfas
          (I.dfas.map SingleAcceptDFA.accept) :=
        List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun D hD => (hI'.2 D hD).accept_lt)
      have hqs_eq := encodeTuple_inj hqs hacc_valid h
      refine ⟨[], rfl, ?_⟩
      rw [hqs_eq]
      simp [List.forall₂_map_right_iff, List.forall₂_same]
  | succ t ih =>
    constructor
    · rintro ⟨w, hwlen, hacc⟩
      cases w with
      | nil => simp at hwlen
      | cons c w =>
        have hwlen' : w.length = t := by simpa using hwlen
        let qs' := (I.dfas.zip qs).map fun (D, q) => D.stepNat q c.val
        have hqs' : List.Forall₂ (fun D q' => q' < D.numStates) I.dfas qs' := by
          rw [List.forall₂_iff_get]
          refine ⟨by simp [qs', hqs.length_eq], fun j hj1 hj2 => ?_⟩
          have hj_qs : j < qs.length := hqs.length_eq ▸ hj1
          have hq : qs[j] < I.dfas[j].numStates :=
            List.forall₂_iff_get.mp hqs |>.2 j hj1 hj_qs
          simpa [qs', List.getElem_zip] using
            SingleAcceptDFA.stepNat_lt_of_wellFormed (hI'.2 _ (List.getElem_mem hj1)) hq c.isLt
        have hstep_rel : List.Forall₂ (fun D (p : ℕ × ℕ) => D.stepNat p.1 c.val = p.2)
            I.dfas (qs.zip qs') := by
          rw [List.forall₂_iff_get]
          refine ⟨by simp [qs', hqs.length_eq], fun j hj1 hj2 => ?_⟩
          have hj_qs : j < qs.length := hqs.length_eq ▸ hj1
          simp [qs', List.getElem_zip]
        have hedge : productEdge I (encodeTuple (blockWidth I) qs)
            (encodeTuple (blockWidth I) qs') = true :=
          (productEdge_encodeTuple_iff hI hqs hqs').mpr ⟨c.val, c.isLt, hstep_rel⟩
        have hlen1 : (encodeTuple (blockWidth I) qs).length = totalWidth I := by
          rw [length_encodeTuple, ← hqs.length_eq, totalWidth]
        have hlen2 : (encodeTuple (blockWidth I) qs').length = totalWidth I := by
          rw [length_encodeTuple, ← hqs'.length_eq, totalWidth]
        have hacc' : List.Forall₂ (fun D q' => D.runNat q' (w.map Fin.val) = D.accept)
            I.dfas qs' := by
          rw [List.forall₂_iff_get]
          refine ⟨by simp [qs', hqs.length_eq], fun j hj1 hj2 => ?_⟩
          have hj_qs : j < qs.length := hqs.length_eq ▸ hj1
          have h := List.forall₂_iff_get.mp hacc |>.2 j hj1 hj_qs
          simpa [qs', List.getElem_zip, SingleAcceptDFA.runNat_cons] using h
        have htail := (ih qs' hqs').mp ⟨w, hwlen', hacc'⟩
        exact Relation.RelatesInSteps.head _ _ _ _ ⟨hlen1, hlen2, hedge⟩ htail
    · intro hrel
      rcases Relation.RelatesInSteps.succ'_iff.mp hrel with ⟨v, hv1, hv2⟩
      rcases exists_tuple_of_productEdge hI hv1.2.2 with
        ⟨qs0, qs', hqs0, hqs', hu_eq, hv_eq, c, hc, hstep_rel⟩
      have hqs_eq : qs = qs0 := encodeTuple_inj hqs hqs0 hu_eq
      subst hqs_eq
      rw [hv_eq] at hv2
      rcases (ih qs' hqs').mpr hv2 with ⟨w, hwlen, hacc'⟩
      refine ⟨⟨c, hc⟩ :: w, by simp [hwlen], ?_⟩
      rw [List.forall₂_iff_get]
      refine ⟨by simp [hqs.length_eq], fun j hj1 hj2 => ?_⟩
      have hj_qs' : j < qs'.length := hqs'.length_eq ▸ hj1
      have hstep := List.forall₂_iff_get.mp hstep_rel |>.2 j hj1 (by simp [hj2, hj_qs'])
      have hacc_j := List.forall₂_iff_get.mp hacc' |>.2 j hj1 hj_qs'
      simp only [List.get_eq_getElem, List.getElem_zip] at hstep
      simpa [SingleAcceptDFA.runNat_cons, hstep] using hacc_j

/-- On well-formed instances, `dfaIntersection` is equivalent to Savitch's reachability algorithm
on the product graph. -/
theorem mem_dfaIntersection_iff_savitch (I : DFAIntersectionInstance) :
    I ∈ dfaIntersection ↔
      I.WellFormed ∧
        Reachability.savitch (productEdge I) (totalWidth I) (totalWidth I)
          (initVertex I) (acceptVertex I) = true := by
  have hsav := Reachability.savitch_iff (edge := productEdge I) (w := totalWidth I)
    (d := totalWidth I) (length_initVertex I) (length_acceptVertex I)
  change Reachability.savitch (productEdge I) (totalWidth I) (totalWidth I)
    (initVertex I) (acceptVertex I) = true ↔
    Relation.RelatesWithinSteps (productRel I) (initVertex I) (acceptVertex I)
      (2 ^ totalWidth I) at hsav
  rw [hsav]
  constructor
  · intro hmem
    have hwf : I.WellFormed := (mem_dfaIntersection_iff.mp hmem).1
    have hwf' : I.dfas ≠ [] ∧ ∀ D ∈ I.dfas, D.WellFormed I.alphabetSize := hwf
    rcases mem_dfaIntersection_iff.mp hmem with ⟨_, w, hw⟩
    have hinit_valid : List.Forall₂ (fun D q => q < D.numStates) I.dfas
        (I.dfas.map SingleAcceptDFA.init) :=
      List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun D hD => (hwf'.2 D hD).init_lt)
    have hacc_w : List.Forall₂ (fun D q => D.runNat q (w.map Fin.val) = D.accept)
        I.dfas (I.dfas.map SingleAcceptDFA.init) :=
      List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun D hD => hw D hD)
    have hrel_t : Relation.RelatesInSteps (productRel I) (initVertex I) (acceptVertex I) w.length :=
      (exists_word_iff_relatesInSteps hwf w.length _ hinit_valid).mp ⟨w, rfl, hacc_w⟩
    have hrt : Relation.ReflTransGen (productRel I) (initVertex I) (acceptVertex I) :=
      hrel_t.reflTransGen
    let rsub : {x : List Bool // x.length = totalWidth I} →
        {x : List Bool // x.length = totalWidth I} → Prop :=
      fun a b => productRel I a.1 b.1
    have hrt_sub : Relation.ReflTransGen rsub
        ⟨initVertex I, length_initVertex I⟩ ⟨acceptVertex I, length_acceptVertex I⟩ := by
      have hmap : ∀ {a b : List Bool}, Relation.ReflTransGen (productRel I) a b →
          ∀ (ha : a.length = totalWidth I) (hb : b.length = totalWidth I),
          Relation.ReflTransGen rsub ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b hab
        induction hab with
        | refl => intro ha hb; exact Relation.ReflTransGen.refl
        | tail _ hbc ih =>
          intro ha hb
          exact Relation.ReflTransGen.tail (ih ha hbc.1) hbc
      exact hmap hrt (length_initVertex I) (length_acceptVertex I)
    have hequiv : {x : List Bool // x.length = totalWidth I} ≃ BitString (totalWidth I) :=
      ⟨fun x => ofList (totalWidth I) x.1, fun b => ⟨List.ofFn b, List.length_ofFn⟩,
        fun x => Subtype.ext (ofFn_ofList x.2), fun b => ofList_ofFn b⟩
    have : Finite {x : List Bool // x.length = totalWidth I} := Finite.of_equiv _ hequiv.symm
    have hcard : Nat.card {x : List Bool // x.length = totalWidth I} ≤ 2 ^ totalWidth I + 1 := by
      rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      exact Nat.le_succ _
    have hwithin := (Relation.reflTransGen_iff_relatesWithinSteps hcard).mp hrt_sub
    exact ⟨hwf, hwithin.map Subtype.val fun _ _ h => h⟩
  · rintro ⟨hwf, hwithin⟩
    have hwf' : I.dfas ≠ [] ∧ ∀ D ∈ I.dfas, D.WellFormed I.alphabetSize := hwf
    have hrt : Relation.ReflTransGen (productRel I) (initVertex I) (acceptVertex I) :=
      hwithin.reflTransGen
    rcases hrt.relatesInSteps with ⟨t, hrel⟩
    have hinit_valid : List.Forall₂ (fun D q => q < D.numStates) I.dfas
        (I.dfas.map SingleAcceptDFA.init) :=
      List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun D hD => (hwf'.2 D hD).init_lt)
    rcases (exists_word_iff_relatesInSteps hwf t _ hinit_valid).mpr hrel with ⟨w, _, hacc_w⟩
    refine mem_dfaIntersection_iff.mpr ⟨hwf, w, fun D hD => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hD
    have h := List.forall₂_iff_get.mp hacc_w |>.2 j hj (by simp [hj])
    simpa using h

/-- **Theorem (`PSPACE` Membership)**: `dfaIntersection` belongs to
`Cslib.Complexity.PSPACE encDFAIntersection`. -/
theorem mem_PSPACE_dfaIntersection : dfaIntersection ∈ PSPACE encDFAIntersection := by
  have hin : ComputableInPolyTime
      (fun I : DFAIntersectionInstance =>
        (I, totalWidth I, totalWidth I, initVertex I, acceptVertex I))
      encDFAIntersection (Reachability.encArgs encDFAIntersection) :=
    id'.prod (computableInPolyTime_totalWidth.prod
      (computableInPolyTime_totalWidth.prod
        (computableInPolyTime_initVertex.prod computableInPolyTime_acceptVertex)))
  obtain ⟨t, s, hs, hcomp⟩ := Reachability.exists_polyBounded_space_savitch
    computableInPolyTime_productEdge hin length_initVertex length_acceptVertex
  have hsav_pspace :
      {I : DFAIntersectionInstance |
        Reachability.savitch (productEdge I) (totalWidth I) (totalWidth I)
          (initVertex I) (acceptVertex I) = true} ∈ PSPACE encDFAIntersection :=
    mem_PSPACE_of_computableInTimeAndSpace hs hcomp fun _ => Iff.rfl
  have hwf_pspace : {I : DFAIntersectionInstance | I.WellFormed} ∈ PSPACE encDFAIntersection :=
    P_subset_PSPACE wellFormedSet_mem_P
  have hinter := inter_mem_PSPACE hwf_pspace hsav_pspace
  have heq :
      ({I : DFAIntersectionInstance | I.WellFormed} ∩
        {I : DFAIntersectionInstance |
          Reachability.savitch (productEdge I) (totalWidth I) (totalWidth I)
            (initVertex I) (acceptVertex I) = true}) = dfaIntersection := by
    ext I
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_dfaIntersection_iff_savitch]
  rwa [heq] at hinter

end PaperLib
