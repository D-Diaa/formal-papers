module

public import PaperLib.Computability.Complexity.BinaryArith.Basic
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List

import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

/-!
# Polynomial-Time Certificate Verifier for Integer Polynomial Irreducibility

Defines the witness representation `IrredCert`, its framed binary encoding `encIrredCert` with a
polynomial-time decoder `decIrredCert`, and the deterministic polynomial-time boolean verifier
`checkIrredCert` checking primitivity, primality of a small modulus `p`, Hensel lifting modulo
`p^k`, witness-assisted repeated-squaring Rabin irreducibility modulo `p`, and a pure-integer
orthogonal lattice lower-bound certificate.

## Main definitions

- `PaperLib.Computability.IntPolyIrred.IrredCert`: structured NP witness type.
- `PaperLib.Computability.IntPolyIrred.encIrredCert`, `decIrredCert`: binary encoding and decoder.
- `PaperLib.Computability.IntPolyIrred.checkIrredCert`: deterministic boolean certificate verifier.

## Main results

- `PaperLib.Computability.IntPolyIrred.computableInPolyTime_checkIrredCert`: `checkIrredCert` is
  computable in deterministic polynomial time on multi-tape Turing machines.
- `PaperLib.Computability.IntPolyIrred.inNP_of_checkIrredCert`: reduces `_root_.Computability.InNP`
  under `encodeBinaryIntList` directly to soundness and polynomial-size completeness of
  `checkIrredCert`, together with encoding length helpers `length_encList_le` and
  `length_encPair_eq`.

## References

- D. G. Cantor, *Irreducible polynomials with integral coefficients have succinct certificates*,
  Journal of Algorithms 2 (1981), no. 4, 385–392, `doi:10.1016/0196-6774(81)90036-5`.
- A. K. Lenstra, H. W. Lenstra, Jr., and L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), no. 4, 515–534, `doi:10.1007/BF01457454`.
-/

public section

namespace PaperLib.Computability.IntPolyIrred

open Turing.MultiTapeTM

/-! ### Witness Representation and Encoding -/

/-- Witness for one `p`-th powering step `y ≡ x ^ p (mod h, p)` via repeated squaring along the
little-endian binary expansion of `p`: `(sqs, accs)` with `sqs[j] = (s_j, u_j)` and
`accs[j] = (c_j, v_j)`. -/
abbrev PowStep := List (List ℤ × List ℤ) × List (List ℤ × List ℤ)

/-- Witness for one Rabin irreducibility step `1 ≤ m < l`: powering witness for
`g_m ≡ g_{m-1} ^ p (mod h, p)` and Bézout pair `(a_m, b_m)` for
`a_m * h + b_m * (g_m - X) ≡ 1 (mod p)`. -/
abbrev RabinStep := PowStep × (List ℤ × List ℤ)

/-- Prime modulus `p`, Hensel exponent `k` (both unary-encoded), and Hensel lift witness
`(h_k, q_k, r_k, s, t, w)`. -/
abbrev HenselPart := (ℕ × ℕ) × (List ℤ × List ℤ × List ℤ × List ℤ × List ℤ × List ℤ)

/-- Pure-integer orthogonal lattice lower-bound certificate `(B, V, Q)`. -/
abbrev LatticePart := List (List ℤ) × List (List ℤ) × List (List ℤ)

/-- Complete NP irreducibility certificate `(u, hensel, rabin, lattice)`. -/
abbrev IrredCert := List ℤ × HenselPart × List RabinStep × LatticePart

/-- Framing-based binary encoding of integer coefficient lists matching `encList encIntBin`. -/
@[expose] def encPoly : List ℤ ↪ List Bool := encList encIntBin

/-- Binary encoding of `PowStep`. -/
@[expose] def encPowStep : PowStep ↪ List Bool :=
  encPair (encList (encPair encPoly encPoly)) (encList (encPair encPoly encPoly))

/-- Binary encoding of `RabinStep`. -/
@[expose] def encRabinStep : RabinStep ↪ List Bool :=
  encPair encPowStep (encPair encPoly encPoly)

/-- Binary encoding of `HenselPart`, with `p` and `k` encoded in unary. -/
@[expose] def encHenselPart : HenselPart ↪ List Bool :=
  encPair (encPair encUnary encUnary)
    (encPair encPoly (encPair encPoly (encPair encPoly
      (encPair encPoly (encPair encPoly encPoly)))))

/-- Binary encoding of `LatticePart`. -/
@[expose] def encLatticePart : LatticePart ↪ List Bool :=
  encPair (encList encPoly) (encPair (encList encPoly) (encList encPoly))

/-- Binary encoding of `IrredCert`. -/
@[expose] def encIrredCert : IrredCert ↪ List Bool :=
  encPair encPoly (encPair encHenselPart (encPair (encList encRabinStep) encLatticePart))

/-- Polynomial-time total decoder for `encIrredCert`. -/
def decIrredCert : Decoder encIrredCert :=
  let dPoly : Decoder encPoly := Decoder.list Decoder.intBin
  let dPolyPair : Decoder (encPair encPoly encPoly) := Decoder.pair dPoly dPoly
  let dPow : Decoder encPowStep := Decoder.pair (Decoder.list dPolyPair) (Decoder.list dPolyPair)
  let dRabin : Decoder encRabinStep := Decoder.pair dPow dPolyPair
  let dHensel : Decoder encHenselPart :=
    Decoder.pair (Decoder.pair Decoder.unary Decoder.unary)
      (Decoder.pair dPoly (Decoder.pair dPoly (Decoder.pair dPoly
        (Decoder.pair dPoly (Decoder.pair dPoly dPoly)))))
  let dMat : Decoder (encList encPoly) := Decoder.list dPoly
  let dLat : Decoder encLatticePart := Decoder.pair dMat (Decoder.pair dMat dMat)
  Decoder.pair dPoly (Decoder.pair dHensel (Decoder.pair (Decoder.list dRabin) dLat))

/-! ### Elementary Pure-Integer Polynomial and Vector Operations -/

/-- Coefficient-wise sum of two integer polynomial coefficient lists. -/
@[expose] def polyAdd (a b : List ℤ) : List ℤ :=
  (List.range (max a.length b.length)).map fun i ↦ a.getD i 0 + b.getD i 0

/-- Coefficient-wise difference of two integer polynomial coefficient lists. -/
@[expose] def polySub (a b : List ℤ) : List ℤ :=
  (List.range (max a.length b.length)).map fun i ↦ a.getD i 0 - b.getD i 0

/-- Scalar multiplication of an integer polynomial coefficient list. -/
@[expose] def polyScale (c : ℤ) (a : List ℤ) : List ℤ :=
  a.map fun x ↦ c * x

/-- Convolution product of two integer polynomial coefficient lists. -/
@[expose] def polyMul (a b : List ℤ) : List ℤ :=
  (List.range (a.length + b.length)).map fun k ↦
    ((List.range (k + 1)).map fun i ↦ a.getD i 0 * b.getD (k - i) 0).sum

/-- Exact polynomial equality up to trailing zeros. -/
@[expose] def polyEq (a b : List ℤ) : Bool :=
  (List.range (max a.length b.length)).all fun i ↦ decide (a.getD i 0 = b.getD i 0)

/-- Congruence of two integer polynomials modulo `p` (for `p > 0`). -/
@[expose] def polyEqModP (a b : List ℤ) (p : ℕ) : Bool :=
  (List.range (max a.length b.length)).all fun i ↦
    decide (((a.getD i 0 - b.getD i 0) % (p : ℤ)).toNat = 0)

/-- Integer dot product over the length of the first list. -/
@[expose] def dotProd (a b : List ℤ) : ℤ :=
  ((List.range a.length).map fun i ↦ a.getD i 0 * b.getD i 0).sum

/-- Height bound `H = ∑ |c_i| + 1` as an integer. -/
@[expose] def heightBound (cs : List ℤ) : ℤ :=
  (cs.map fun z ↦ (z.natAbs : ℤ)).sum + 1

/-- Entry `(i, j)` of the standard Hensel lattice basis `B_0` of dimension `d`: rows `i < l`
are `p^k e_i` and rows `l ≤ i < d` are `X^(i - l) h_k`. -/
@[expose] def b0Entry (l : ℕ) (pk : ℤ) (hk : List ℤ) (i j : ℕ) : ℤ :=
  if i < l then (if i = j then pk else 0)
  else if i - l ≤ j then hk.getD (j - (i - l)) 0 else 0

/-- Trial-division primality check for unary-encoded `p`. -/
@[expose] def checkPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all fun q ↦ decide (q < 2) || decide (p % q ≠ 0)

/-- Verify a repeated-squaring witness for `accs[p.bits.length].1 ≡ prev ^ p (mod hk, p)`. -/
@[expose] def checkPowStep (p : ℕ) (hk prev : List ℤ) (ps : PowStep) : Bool :=
  let bits := p.bits
  let b := bits.length
  let sqs := ps.1
  let accs := ps.2
  decide (sqs.length = b) &&
  decide (accs.length = b + 1) &&
  polyEqModP (sqs.getD 0 ([], [])).1 prev p &&
  polyEqModP (accs.getD 0 ([], [])).1 [1] p &&
  (List.range b).all fun j ↦
    let sj := (sqs.getD j ([], [])).1
    let uj := (sqs.getD j ([], [])).2
    let sNext := (sqs.getD (j + 1) ([], [])).1
    let cj := (accs.getD j ([], [])).1
    let vj := (accs.getD j ([], [])).2
    let cNext := (accs.getD (j + 1) ([], [])).1
    (if j + 1 < b then polyEqModP (polyMul sj sj) (polyAdd sNext (polyMul uj hk)) p else true) &&
    polyEqModP (if bits.getD j false then polyMul cj sj else cj)
      (polyAdd cNext (polyMul vj hk)) p

/-- Verify the Rabin irreducibility witnesses for `h_k mod p` of degree `l = hk.length - 1`. -/
@[expose] def checkRabin (p : ℕ) (hk : List ℤ) (rabin : List RabinStep) : Bool :=
  let l := hk.length - 1
  let b := p.bits.length
  decide (rabin.length = l - 1) &&
  (List.range (l - 1)).all fun m ↦
    let prev :=
      if m = 0 then [0, 1]
      else ((rabin.getD (m - 1) (([], []), ([], []))).1.2.getD b ([], [])).1
    let step := rabin.getD m (([], []), ([], []))
    let gm := (step.1.2.getD b ([], [])).1
    checkPowStep p hk prev step.1 &&
    polyEqModP (polyAdd (polyMul step.2.1 hk) (polyMul step.2.2 (polySub gm [0, 1]))) [1] p

/-- Verify the pure-integer orthogonal lattice lower-bound certificate `(B, V, Q)`. -/
@[expose] def checkLattice (d l : ℕ) (pk Msq : ℤ) (hk : List ℤ) (lat : LatticePart) : Bool :=
  let B := lat.1
  let V := lat.2.1
  let Q := lat.2.2
  decide (B.length = d) &&
  decide (V.length = d) &&
  decide (Q.length = d) &&
  B.all (fun row ↦ decide (row.length = d)) &&
  V.all (fun row ↦ decide (row.length = d)) &&
  Q.all (fun row ↦ decide (row.length = d)) &&
  (List.range d).all (fun i ↦
    (List.range d).all fun j ↦
      decide (dotProd (V.getD i []) (B.map fun row ↦ row.getD j 0) = b0Entry l pk hk i j)) &&
  (List.range d).all (fun i ↦
    (List.range i).all fun j ↦
      decide (dotProd (B.getD j []) (Q.getD i []) = 0)) &&
  (List.range d).all fun i ↦
    let dq := dotProd (Q.getD i []) (Q.getD i [])
    let dbq := dotProd (B.getD i []) (Q.getD i [])
    decide (Msq * dq < dbq * dbq)

/-- Complete deterministic boolean verifier for integer polynomial irreducibility certificates. -/
@[expose] def checkIrredCert (x : List ℤ × IrredCert) : Bool :=
  let cs := x.1
  let u := x.2.1
  let p := x.2.2.1.1.1
  let k := x.2.2.1.1.2
  let hk := x.2.2.1.2.1
  let qk := x.2.2.1.2.2.1
  let rk := x.2.2.1.2.2.2.1
  let s := x.2.2.1.2.2.2.2.1
  let t := x.2.2.1.2.2.2.2.2.1
  let w := x.2.2.1.2.2.2.2.2.2
  let rabin := x.2.2.2.1
  let lat := x.2.2.2.2
  let d := cs.length - 1
  let l := hk.length - 1
  let pk := (p : ℤ) ^ k
  let H := heightBound cs
  let Msq := (H + 1) ^ (2 * d)
  decide (2 ≤ cs.length) &&
  decide (cs.getD d 0 ≠ 0) &&
  decide (u.length = cs.length) &&
  decide (dotProd u cs = 1) &&
  checkPrime p &&
  decide (((cs.getD d 0) % (p : ℤ)).toNat ≠ 0) &&
  decide (1 ≤ k) &&
  decide (2 ≤ hk.length) &&
  decide (hk.length ≤ cs.length) &&
  decide (hk.getD l 0 = 1) &&
  polyEq cs (polyAdd (polyMul hk qk) (polyScale pk rk)) &&
  polyEq [1] (polySub (polyAdd (polyMul s hk) (polyMul t qk)) (polyScale (p : ℤ) w)) &&
  checkRabin p hk rabin &&
  (if hk.length < cs.length then checkLattice d l pk Msq hk lat else true)

/-! ### Polynomial-Time Complexity of `checkIrredCert` -/

section PolyTime

open Turing.MultiTapeTM.ComputableInPolyTime

private theorem cpt_unary_max {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x ↦ max (f x) (g x)) encIn encUnary :=
  (ite' (unary_le' hf hg) hg hf).of_enc_eq fun x ↦ congrArg encUnary <| by
    by_cases h : f x ≤ g x <;> simp [h, Nat.le_of_not_ge]

private theorem cpt_polyAdd {α : Type} {encIn : α ↪ List Bool} {a b : α → List ℤ}
    (ha : ComputableInPolyTime a encIn encPoly) (hb : ComputableInPolyTime b encIn encPoly) :
    ComputableInPolyTime (fun x ↦ polyAdd (a x) (b x)) encIn encPoly := by
  have hmax : ComputableInPolyTime (fun x ↦ max (a x).length (b x).length) encIn encUnary :=
    cpt_unary_max ((length_list encIntBin).comp ha) ((length_list encIntBin).comp hb)
  exact mapWithInput (unary_range' hmax)
    (intBin_add'
      (listGetDWithInput (ha.comp (fst _ _)) (snd _ _) 0)
      (listGetDWithInput (hb.comp (fst _ _)) (snd _ _) 0))

private theorem cpt_polySub {α : Type} {encIn : α ↪ List Bool} {a b : α → List ℤ}
    (ha : ComputableInPolyTime a encIn encPoly) (hb : ComputableInPolyTime b encIn encPoly) :
    ComputableInPolyTime (fun x ↦ polySub (a x) (b x)) encIn encPoly := by
  have hmax : ComputableInPolyTime (fun x ↦ max (a x).length (b x).length) encIn encUnary :=
    cpt_unary_max ((length_list encIntBin).comp ha) ((length_list encIntBin).comp hb)
  exact mapWithInput (unary_range' hmax)
    (intBin_sub'
      (listGetDWithInput (ha.comp (fst _ _)) (snd _ _) 0)
      (listGetDWithInput (hb.comp (fst _ _)) (snd _ _) 0))

private theorem cpt_polyScale {α : Type} {encIn : α ↪ List Bool} {c : α → ℤ} {a : α → List ℤ}
    (hc : ComputableInPolyTime c encIn encIntBin) (ha : ComputableInPolyTime a encIn encPoly) :
    ComputableInPolyTime (fun x ↦ polyScale (c x) (a x)) encIn encPoly :=
  mapWithInput ha (intBin_mul' (hc.comp (fst _ _)) (snd _ _))

private theorem cpt_polyMul {α : Type} {encIn : α ↪ List Bool} {a b : α → List ℤ}
    (ha : ComputableInPolyTime a encIn encPoly) (hb : ComputableInPolyTime b encIn encPoly) :
    ComputableInPolyTime (fun x ↦ polyMul (a x) (b x)) encIn encPoly := by
  have hlen : ComputableInPolyTime (fun x ↦ (a x).length + (b x).length) encIn encUnary :=
    unary_add' ((length_list encIntBin).comp ha) ((length_list encIntBin).comp hb)
  have hterm : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ ↦ (a q.1.1).getD q.2 0 * (b q.1.1).getD (q.1.2 - q.2) 0)
      (encPair (encPair encIn encUnary) encUnary) encIntBin :=
    intBin_mul'
      (listGetDWithInput (ha.comp ((fst _ _).comp (fst _ _))) (snd _ _) 0)
      (listGetDWithInput (hb.comp ((fst _ _).comp (fst _ _)))
        (unary_sub' ((snd _ _).comp (fst _ _)) (snd _ _)) 0)
  have hcoeff : ComputableInPolyTime
      (fun p : α × ℕ ↦ ((List.range (p.2 + 1)).map fun i ↦
        (a p.1).getD i 0 * (b p.1).getD (p.2 - i) 0).sum)
      (encPair encIn encUnary) encIntBin :=
    intBin_sum.comp (mapWithInput (unary_range' (unary_add' (snd _ _) (const 1))) hterm)
  exact mapWithInput (unary_range' hlen) hcoeff

private theorem cpt_polyEq {α : Type} {encIn : α ↪ List Bool} {a b : α → List ℤ}
    (ha : ComputableInPolyTime a encIn encPoly) (hb : ComputableInPolyTime b encIn encPoly) :
    ComputableInPolyTime (fun x ↦ polyEq (a x) (b x)) encIn encBool := by
  have hmax : ComputableInPolyTime (fun x ↦ max (a x).length (b x).length) encIn encUnary :=
    cpt_unary_max ((length_list encIntBin).comp ha) ((length_list encIntBin).comp hb)
  exact allWith
    (decide_eq'
      (listGetDWithInput (ha.comp (fst _ _)) (snd _ _) 0)
      (listGetDWithInput (hb.comp (fst _ _)) (snd _ _) 0))
    id' (unary_range' hmax)

private theorem cpt_polyEqModP {α : Type} {encIn : α ↪ List Bool}
    {a b : α → List ℤ} {p : α → ℕ}
    (ha : ComputableInPolyTime a encIn encPoly) (hb : ComputableInPolyTime b encIn encPoly)
    (hp : ComputableInPolyTime p encIn encUnary) :
    ComputableInPolyTime (fun x ↦ polyEqModP (a x) (b x) (p x)) encIn encBool := by
  have hmax : ComputableInPolyTime (fun x ↦ max (a x).length (b x).length) encIn encUnary :=
    cpt_unary_max ((length_list encIntBin).comp ha) ((length_list encIntBin).comp hb)
  have hdiff : ComputableInPolyTime
      (fun q : α × ℕ ↦ (a q.1).getD q.2 0 - (b q.1).getD q.2 0)
      (encPair encIn encUnary) encIntBin :=
    intBin_sub'
      (listGetDWithInput (ha.comp (fst _ _)) (snd _ _) 0)
      (listGetDWithInput (hb.comp (fst _ _)) (snd _ _) 0)
  have hrem : ComputableInPolyTime
      (fun q : α × ℕ ↦ (((a q.1).getD q.2 0 - (b q.1).getD q.2 0) % (p q.1 : ℤ)).toNat)
      (encPair encIn encUnary) encNat :=
    intBin_emodNat' hdiff (unary_to_binary.comp (hp.comp (fst _ _)))
  exact allWith (decide_eq' hrem (const 0)) id' (unary_range' hmax)

private theorem cpt_dotProd {α : Type} {encIn : α ↪ List Bool} {a b : α → List ℤ}
    (ha : ComputableInPolyTime a encIn encPoly) (hb : ComputableInPolyTime b encIn encPoly) :
    ComputableInPolyTime (fun x ↦ dotProd (a x) (b x)) encIn encIntBin :=
  intBin_sum.comp <|
    mapWithInput (unary_range' ((length_list encIntBin).comp ha))
      (intBin_mul'
        (listGetDWithInput (ha.comp (fst _ _)) (snd _ _) 0)
        (listGetDWithInput (hb.comp (fst _ _)) (snd _ _) 0))

private theorem cpt_heightBound {α : Type} {encIn : α ↪ List Bool} {cs : α → List ℤ}
    (hcs : ComputableInPolyTime cs encIn encPoly) :
    ComputableInPolyTime (fun x ↦ heightBound (cs x)) encIn encIntBin :=
  intBin_add'
    (intBin_sum.comp (mapWithInput hcs (intBin_natCast.comp (intBin_natAbs.comp (snd _ _)))))
    (const 1)

private theorem cpt_b0Entry {α : Type} {encIn : α ↪ List Bool}
    {l : α → ℕ} {pk : α → ℤ} {hk : α → List ℤ} {i j : α → ℕ}
    (hl : ComputableInPolyTime l encIn encUnary)
    (hpk : ComputableInPolyTime pk encIn encIntBin)
    (hhk : ComputableInPolyTime hk encIn encPoly)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x ↦ b0Entry (l x) (pk x) (hk x) (i x) (j x)) encIn encIntBin := by
  have h1 := ite' (unary_lt' hi hl)
    (ite' (decide_eq' hi hj) hpk (const 0))
    (ite' (unary_le' (unary_sub' hi hl) hj)
      (listGetDWithInput hhk (unary_sub' hj (unary_sub' hi hl)) 0)
      (const 0))
  exact h1.of_enc_eq fun x ↦ congrArg encIntBin <| by
    simp only [b0Entry, decide_eq_true_eq]

private theorem cpt_checkPrime {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary) :
    ComputableInPolyTime (fun x ↦ checkPrime (p x)) encIn encBool := by
  have hge2 : ComputableInPolyTime (fun x ↦ decide (2 ≤ p x)) encIn encBool :=
    unary_le' (const 2) hp
  have htest : ComputableInPolyTime
      (fun q : α × ℕ ↦ decide (q.2 < 2) || !decide (p q.1 % q.2 = 0))
      (encPair encIn encUnary) encBool :=
    bool_or'
      (unary_lt' (snd _ _) (const 2))
      (bool_not.comp (decide_eq' (unary_mod' (hp.comp (fst _ _)) (snd _ _)) (const 0)))
  have htest' : ComputableInPolyTime
      (fun q : α × ℕ ↦ decide (q.2 < 2) || decide (p q.1 % q.2 ≠ 0))
      (encPair encIn encUnary) encBool :=
    htest.of_enc_eq fun q ↦ congrArg encBool <| by simp
  exact bool_and' hge2 (allWith htest' id' (unary_range' hp))

private theorem cpt_checkPowStep {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {hk prev : α → List ℤ} {ps : α → PowStep}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hhk : ComputableInPolyTime hk encIn encPoly)
    (hprev : ComputableInPolyTime prev encIn encPoly)
    (hps : ComputableInPolyTime ps encIn encPowStep) :
    ComputableInPolyTime (fun x ↦ checkPowStep (p x) (hk x) (prev x) (ps x)) encIn encBool := by
  have hbits : ComputableInPolyTime (fun x ↦ (p x).bits) encIn encBits :=
    natBits.comp (unary_to_binary.comp hp)
  have hb : ComputableInPolyTime (fun x ↦ (p x).bits.length) encIn encUnary :=
    length_bits.comp hbits
  have hsqs : ComputableInPolyTime (fun x ↦ (ps x).1) encIn (encList (encPair encPoly encPoly)) :=
    (fst _ _).comp hps
  have haccs : ComputableInPolyTime (fun x ↦ (ps x).2) encIn (encList (encPair encPoly encPoly)) :=
    (snd _ _).comp hps
  have hc1 := decide_eq' ((length_list _).comp hsqs) hb
  have hc2 := decide_eq' ((length_list _).comp haccs) (unary_add' hb (const 1))
  have hc3 := cpt_polyEqModP
    ((fst _ _).comp (listGetDWithInput hsqs (const 0) ([], []))) hprev hp
  have hc4 := cpt_polyEqModP
    ((fst _ _).comp (listGetDWithInput haccs (const 0) ([], []))) (const [1]) hp
  have hstep : ComputableInPolyTime
      (fun q : α × ℕ ↦
        let sj := ((ps q.1).1.getD q.2 ([], [])).1
        let uj := ((ps q.1).1.getD q.2 ([], [])).2
        let sNext := ((ps q.1).1.getD (q.2 + 1) ([], [])).1
        let cj := ((ps q.1).2.getD q.2 ([], [])).1
        let vj := ((ps q.1).2.getD q.2 ([], [])).2
        let cNext := ((ps q.1).2.getD (q.2 + 1) ([], [])).1
        (if q.2 + 1 < (p q.1).bits.length then
            polyEqModP (polyMul sj sj) (polyAdd sNext (polyMul uj (hk q.1))) (p q.1)
          else true) &&
        polyEqModP (if (p q.1).bits.getD q.2 false then polyMul cj sj else cj)
          (polyAdd cNext (polyMul vj (hk q.1))) (p q.1))
      (encPair encIn encUnary) encBool := by
    have hq1 := fst encIn encUnary
    have hq2 := snd encIn encUnary
    have hpq := hp.comp hq1
    have hhkq := hhk.comp hq1
    have hbitsq := hbits.comp hq1
    have hbq := hb.comp hq1
    have hsq := listGetDWithInput (hsqs.comp hq1) hq2 ([], [])
    have hsNext := (fst _ _).comp (listGetDWithInput (hsqs.comp hq1)
      (unary_add' hq2 (const 1)) ([], []))
    have hacc := listGetDWithInput (haccs.comp hq1) hq2 ([], [])
    have hcNext := (fst _ _).comp (listGetDWithInput (haccs.comp hq1)
      (unary_add' hq2 (const 1)) ([], []))
    have hsj := (fst _ _).comp hsq
    have huj := (snd _ _).comp hsq
    have hcj := (fst _ _).comp hacc
    have hvj := (snd _ _).comp hacc
    have hpart1 := ite' (unary_lt' (unary_add' hq2 (const 1)) hbq)
      (cpt_polyEqModP (cpt_polyMul hsj hsj) (cpt_polyAdd hsNext (cpt_polyMul huj hhkq)) hpq)
      (const true)
    have hbitj := bitsGetDWithInput hbitsq hq2 false
    have hrhs := ite' hbitj (cpt_polyMul hcj hsj) hcj
    have hpart2 := cpt_polyEqModP hrhs (cpt_polyAdd hcNext (cpt_polyMul hvj hhkq)) hpq
    exact (bool_and' hpart1 hpart2).of_enc_eq fun q ↦ congrArg encBool <| by
      simp only [Function.comp_apply, decide_eq_true_eq]
  have hc5 := allWith hstep id' (unary_range' hb)
  exact bool_and' (bool_and' (bool_and' (bool_and' hc1 hc2) hc3) hc4) hc5

private theorem cpt_checkRabin {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {hk : α → List ℤ} {rabin : α → List RabinStep}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hhk : ComputableInPolyTime hk encIn encPoly)
    (hrabin : ComputableInPolyTime rabin encIn (encList encRabinStep)) :
    ComputableInPolyTime (fun x ↦ checkRabin (p x) (hk x) (rabin x)) encIn encBool := by
  have hl : ComputableInPolyTime (fun x ↦ (hk x).length - 1) encIn encUnary :=
    unary_sub' ((length_list encIntBin).comp hhk) (const 1)
  have hl1 : ComputableInPolyTime (fun x ↦ (hk x).length - 1 - 1) encIn encUnary :=
    unary_sub' hl (const 1)
  have hb : ComputableInPolyTime (fun x ↦ (p x).bits.length) encIn encUnary :=
    length_bits.comp (natBits.comp (unary_to_binary.comp hp))
  have hc1 := decide_eq' ((length_list _).comp hrabin) hl1
  have hstep : ComputableInPolyTime
      (fun q : α × ℕ ↦
        let prev :=
          if q.2 = 0 then [0, 1]
          else (((rabin q.1).getD (q.2 - 1) (([], []), ([], []))).1.2.getD
            (p q.1).bits.length ([], [])).1
        let step := (rabin q.1).getD q.2 (([], []), ([], []))
        let gm := (step.1.2.getD (p q.1).bits.length ([], [])).1
        checkPowStep (p q.1) (hk q.1) prev step.1 &&
        polyEqModP (polyAdd (polyMul step.2.1 (hk q.1))
          (polyMul step.2.2 (polySub gm [0, 1]))) [1] (p q.1))
      (encPair encIn encUnary) encBool := by
    have hq1 := fst encIn encUnary
    have hq2 := snd encIn encUnary
    have hpq := hp.comp hq1
    have hhkq := hhk.comp hq1
    have hbq := hb.comp hq1
    have hprevStep := listGetDWithInput (hrabin.comp hq1)
      (unary_sub' hq2 (const 1)) (([], []), ([], []))
    have hprevAcc := listGetDWithInput ((snd _ _).comp ((fst _ _).comp hprevStep)) hbq ([], [])
    have hprev : ComputableInPolyTime
        (fun q : α × ℕ ↦
          if q.2 = 0 then [0, 1]
          else (((rabin q.1).getD (q.2 - 1) (([], []), ([], []))).1.2.getD
            (p q.1).bits.length ([], [])).1)
        (encPair encIn encUnary) encPoly :=
      (ite' (decide_eq' hq2 (const 0)) (const [0, 1]) ((fst _ _).comp hprevAcc)).of_enc_eq
        fun q ↦ congrArg encPoly <| by simp only [Function.comp_apply, decide_eq_true_eq]
    have hcur := listGetDWithInput (hrabin.comp hq1) hq2 (([], []), ([], []))
    have hcurPow := (fst _ _).comp hcur
    have hcurBez := (snd _ _).comp hcur
    have ham := (fst _ _).comp hcurBez
    have hbm := (snd _ _).comp hcurBez
    have hgm := (fst _ _).comp (listGetDWithInput ((snd _ _).comp hcurPow) hbq ([], []))
    have hpow := cpt_checkPowStep hpq hhkq hprev hcurPow
    have hbez := cpt_polyEqModP
      (cpt_polyAdd (cpt_polyMul ham hhkq) (cpt_polyMul hbm (cpt_polySub hgm (const [0, 1]))))
      (const [1]) hpq
    exact bool_and' hpow hbez
  exact bool_and' hc1 (allWith hstep id' (unary_range' hl1))

private theorem cpt_checkLattice {α : Type} {encIn : α ↪ List Bool}
    {d l : α → ℕ} {pk Msq : α → ℤ} {hk : α → List ℤ} {lat : α → LatticePart}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hl : ComputableInPolyTime l encIn encUnary)
    (hpk : ComputableInPolyTime pk encIn encIntBin)
    (hMsq : ComputableInPolyTime Msq encIn encIntBin)
    (hhk : ComputableInPolyTime hk encIn encPoly)
    (hlat : ComputableInPolyTime lat encIn encLatticePart) :
    ComputableInPolyTime (fun x ↦ checkLattice (d x) (l x) (pk x) (Msq x) (hk x) (lat x))
      encIn encBool := by
  have hB := (fst _ _).comp hlat
  have hV := (fst _ _).comp ((snd _ _).comp hlat)
  have hQ := (snd _ _).comp ((snd _ _).comp hlat)
  have hcB := decide_eq' ((length_list _).comp hB) hd
  have hcV := decide_eq' ((length_list _).comp hV) hd
  have hcQ := decide_eq' ((length_list _).comp hQ) hd
  have hrowLen : ∀ {M : α → List (List ℤ)},
      ComputableInPolyTime M encIn (encList encPoly) →
      ComputableInPolyTime (fun x ↦ (M x).all fun row ↦ decide (row.length = d x))
        encIn encBool := fun hM ↦
    allWith (decide_eq' ((length_list encIntBin).comp (snd _ _)) (hd.comp (fst _ _))) id' hM
  have hcBr := hrowLen hB
  have hcVr := hrowLen hV
  have hcQr := hrowLen hQ
  have hmulCell : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ ↦
        decide (dotProd ((lat q.1.1).2.1.getD q.1.2 [])
          ((lat q.1.1).1.map fun row ↦ row.getD q.2 0) =
          b0Entry (l q.1.1) (pk q.1.1) (hk q.1.1) q.1.2 q.2))
      (encPair (encPair encIn encUnary) encUnary) encBool := by
    have hx := (fst _ _).comp (fst (encPair encIn encUnary) encUnary)
    have hi := (snd _ _).comp (fst (encPair encIn encUnary) encUnary)
    have hj := snd (encPair encIn encUnary) encUnary
    have hVi := listGetDWithInput (hV.comp hx) hi []
    have hBcol : ComputableInPolyTime
        (fun q : (α × ℕ) × ℕ ↦ (lat q.1.1).1.map fun row ↦ row.getD q.2 0)
        (encPair (encPair encIn encUnary) encUnary) encPoly :=
      mapWithInput (hB.comp hx)
        (listGetDWithInput (snd _ _) (hj.comp (fst _ _)) 0)
    exact decide_eq' (cpt_dotProd hVi hBcol)
      (cpt_b0Entry (hl.comp hx) (hpk.comp hx) (hhk.comp hx) hi hj)
  have hcMul := allWith
    (allWith hmulCell id' (unary_range' (hd.comp (fst _ _))))
    id' (unary_range' hd)
  have horthCell : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ ↦
        decide (dotProd ((lat q.1.1).1.getD q.2 []) ((lat q.1.1).2.2.getD q.1.2 []) = 0))
      (encPair (encPair encIn encUnary) encUnary) encBool := by
    have hx := (fst _ _).comp (fst (encPair encIn encUnary) encUnary)
    have hi := (snd _ _).comp (fst (encPair encIn encUnary) encUnary)
    have hj := snd (encPair encIn encUnary) encUnary
    exact decide_eq'
      (cpt_dotProd (listGetDWithInput (hB.comp hx) hj []) (listGetDWithInput (hQ.comp hx) hi []))
      (const 0)
  have hcOrth := allWith
    (allWith horthCell id' (unary_range' (snd _ _)))
    id' (unary_range' hd)
  have hnormCell : ComputableInPolyTime
      (fun q : α × ℕ ↦
        let dq := dotProd ((lat q.1).2.2.getD q.2 []) ((lat q.1).2.2.getD q.2 [])
        let dbq := dotProd ((lat q.1).1.getD q.2 []) ((lat q.1).2.2.getD q.2 [])
        decide (Msq q.1 * dq < dbq * dbq))
      (encPair encIn encUnary) encBool := by
    have hx := fst encIn encUnary
    have hi := snd encIn encUnary
    have hQi := listGetDWithInput (hQ.comp hx) hi []
    have hBi := listGetDWithInput (hB.comp hx) hi []
    have hdq := cpt_dotProd hQi hQi
    have hdbq := cpt_dotProd hBi hQi
    exact intBin_lt' (intBin_mul' (hMsq.comp hx) hdq) (intBin_mul' hdbq hdbq)
  have hcNorm := allWith hnormCell id' (unary_range' hd)
  exact bool_and'
    (bool_and'
      (bool_and'
        (bool_and'
          (bool_and'
            (bool_and'
              (bool_and' (bool_and' hcB hcV) hcQ) hcBr) hcVr) hcQr) hcMul) hcOrth) hcNorm

/-- `checkIrredCert` is computable in deterministic polynomial time on multi-tape Turing
machines. -/
theorem computableInPolyTime_checkIrredCert :
    ComputableInPolyTime checkIrredCert (encPair encPoly encIrredCert) encBool := by
  have hcs := fst encPoly encIrredCert
  have hcert := snd encPoly encIrredCert
  have hu := (fst _ _).comp hcert
  have hrest1 := (snd _ _).comp hcert
  have hhen := (fst _ _).comp hrest1
  have hrest2 := (snd _ _).comp hrest1
  have hrabin := (fst _ _).comp hrest2
  have hlat := (snd _ _).comp hrest2
  have hpkPair := (fst _ _).comp hhen
  have hp := (fst _ _).comp hpkPair
  have hkExp := (snd _ _).comp hpkPair
  have hpolys := (snd _ _).comp hhen
  have hhk := (fst _ _).comp hpolys
  have hpolys1 := (snd _ _).comp hpolys
  have hqk := (fst _ _).comp hpolys1
  have hpolys2 := (snd _ _).comp hpolys1
  have hrk := (fst _ _).comp hpolys2
  have hpolys3 := (snd _ _).comp hpolys2
  have hs := (fst _ _).comp hpolys3
  have hpolys4 := (snd _ _).comp hpolys3
  have ht := (fst _ _).comp hpolys4
  have hw := (snd _ _).comp hpolys4
  have hcsLen := (length_list encIntBin).comp hcs
  have hhkLen := (length_list encIntBin).comp hhk
  have hd := unary_sub' hcsLen (const 1)
  have hl := unary_sub' hhkLen (const 1)
  have hpInt := intBin_natCast_unary.comp hp
  have hpk := intBin_pow' hpInt hkExp
  have hH := cpt_heightBound hcs
  have hMsq := intBin_pow' (intBin_add' hH (const 1)) (unary_mul' (const 2) hd)
  have hlast := listGetDWithInput hcs hd 0
  have hc1 := unary_le' (const 2) hcsLen
  have hc2 : ComputableInPolyTime (fun x : List ℤ × IrredCert ↦
      decide (x.1.getD (x.1.length - 1) 0 ≠ 0)) (encPair encPoly encIrredCert) encBool :=
    (bool_not.comp (decide_eq' hlast (const 0))).of_enc_eq fun x ↦ congrArg encBool <| by simp
  have hc3 := decide_eq' ((length_list encIntBin).comp hu) hcsLen
  have hc4 := decide_eq' (cpt_dotProd hu hcs) (const 1)
  have hc5 := cpt_checkPrime hp
  have hc6 : ComputableInPolyTime (fun x : List ℤ × IrredCert ↦
      decide (((x.1.getD (x.1.length - 1) 0) % (x.2.2.1.1.1 : ℤ)).toNat ≠ 0))
      (encPair encPoly encIrredCert) encBool :=
    (bool_not.comp (decide_eq'
      (intBin_emodNat' hlast (unary_to_binary.comp hp)) (const 0))).of_enc_eq
      fun x ↦ congrArg encBool <| Bool.eq_iff_iff.mpr <| by
        simp only [Function.comp_apply, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not, ne_eq]
  have hc7 := unary_le' (const 1) hkExp
  have hc8 := unary_le' (const 2) hhkLen
  have hc9 := unary_le' hhkLen hcsLen
  have hc10 := decide_eq' (listGetDWithInput hhk hl 0) (const 1)
  have hc11 := cpt_polyEq hcs (cpt_polyAdd (cpt_polyMul hhk hqk) (cpt_polyScale hpk hrk))
  have hc12 := cpt_polyEq (const [1])
    (cpt_polySub (cpt_polyAdd (cpt_polyMul hs hhk) (cpt_polyMul ht hqk))
      (cpt_polyScale hpInt hw))
  have hc13 := cpt_checkRabin hp hhk hrabin
  have hc14 : ComputableInPolyTime (fun x : List ℤ × IrredCert ↦
      if x.2.2.1.2.1.length < x.1.length then
        checkLattice (x.1.length - 1) (x.2.2.1.2.1.length - 1)
          ((x.2.2.1.1.1 : ℤ) ^ x.2.2.1.1.2)
          ((heightBound x.1 + 1) ^ (2 * (x.1.length - 1)))
          x.2.2.1.2.1 x.2.2.2.2
      else true) (encPair encPoly encIrredCert) encBool :=
    (ite' (unary_lt' hhkLen hcsLen)
      (cpt_checkLattice hd hl hpk hMsq hhk hlat) (const true)).of_enc_eq
      fun x ↦ congrArg encBool <| by simp only [Function.comp_apply, decide_eq_true_eq]
  exact bool_and'
    (bool_and'
      (bool_and'
        (bool_and'
          (bool_and'
            (bool_and'
              (bool_and'
                (bool_and'
                  (bool_and'
                    (bool_and'
                      (bool_and'
                        (bool_and' (bool_and' hc1 hc2) hc3) hc4) hc5) hc6) hc7) hc8) hc9) hc10)
            hc11) hc12) hc13) hc14

end PolyTime

/-! ### Bridge to `_root_.Computability.InNP encodeBinaryIntList` -/

private theorem encodeBinaryNat_eq_bits (n : ℕ) :
    _root_.Computability.encodeBinaryNat n = n.bits :=
  _root_.Computability.encodeBinaryNat_def n

private theorem encodeBinaryInt_eq_encIntBin (z : ℤ) :
    _root_.Computability.encodeBinaryInt z = encIntBin z := by
  rw [_root_.Computability.encodeBinaryInt_def, encIntBin_apply, encodeBinaryNat_eq_bits]

private theorem hasCslibEncoding_encodeBinaryIntList :
    PaperLib.Computability.HasCslibEncoding _root_.Computability.encodeBinaryIntList encPoly :=
  PaperLib.Computability.HasCslibEncoding.of_framedList fun xs ↦ by
    rw [_root_.Computability.encodeBinaryIntList_def,
      _root_.Computability.encodeFramedBoolLists_def, List.flatMap_map]
    refine List.flatMap_congr fun z _ ↦ ?_
    rw [encodeBinaryInt_eq_encIntBin]

/-- If `checkIrredCert` is sound and complete with polynomially bounded witnesses, then `L` belongs
to `_root_.Computability.InNP _root_.Computability.encodeBinaryIntList`. -/
theorem inNP_of_checkIrredCert {L : Set (List ℤ)} {q : Polynomial ℕ}
    (hsound : ∀ cs cert, checkIrredCert (cs, cert) = true → cs ∈ L)
    (hcomplete : ∀ cs ∈ L, ∃ cert : IrredCert,
      checkIrredCert (cs, cert) = true ∧
      (encIrredCert cert).length ≤ q.eval (_root_.Computability.encodeBinaryIntList cs).length) :
    _root_.Computability.InNP _root_.Computability.encodeBinaryIntList L := by
  let _ : PaperLib.Computability.HasCslibEncoding
      _root_.Computability.encodeBinaryIntList encPoly := hasCslibEncoding_encodeBinaryIntList
  let V : List ℤ × List Bool → Bool := Cslib.Complexity.witnessVerifier decIrredCert checkIrredCert
  have hV_tm : Turing.MultiTapeTM.ComputableInPolyTime V (encPair encPoly encBits) encBool :=
    Cslib.Complexity.computableInPolyTime_witnessVerifier decIrredCert
      computableInPolyTime_checkIrredCert
  have hV : _root_.Computability.ComputableInPolyTime
      (_root_.Computability.encodeProdList _root_.Computability.encodeBinaryIntList id)
      _root_.Computability.encodeBool V :=
    PaperLib.Computability.computableInPolyTime_of_cslib hV_tm
  rw [_root_.Computability.inNP_def]
  refine ⟨2 * q + 1, V, hV, fun cs ↦ ⟨?_, ?_⟩⟩
  · intro hcs
    rcases hcomplete cs hcs with ⟨cert, hcheck, hlen⟩
    refine ⟨frame (encIrredCert cert), ?_, ?_⟩
    · simp only [length_frame, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_one]
      omega
    · have h := Cslib.Complexity.witnessVerifier_frame_append decIrredCert checkIrredCert
        cs cert []
      simpa [V] using h.trans hcheck
  · rintro ⟨w, _, hw⟩
    obtain ⟨cert, _, _, hcheck⟩ := Cslib.Complexity.witnessVerifier_eq_true_iff.mp hw
    exact hsound cs cert hcheck

/-! ### Encoding Length Bounds for Completeness -/

/-- Upper bound on the encoded length of a list whose elements have encoded length at most `M`. -/
theorem length_encList_le {α : Type} (enc : α ↪ List Bool) (l : List α) (M : ℕ)
    (h : ∀ a ∈ l, (enc a).length ≤ M) :
    (encList enc l).length ≤ l.length * (2 * M + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    omega

/-- Upper bound on the encoded length of a framed pair. -/
theorem length_encPair_eq {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (a : α) (b : β) :
    (encPair encA encB (a, b)).length = 2 * (encA a).length + 1 + (encB b).length := by
  simp [encPair_apply, length_frame]

/-- Input length lower bound: `cs.length` and the sum of coefficient bit-sizes are bounded by
`(_root_.Computability.encodeBinaryIntList cs).length`. -/
theorem length_and_bits_le_encodeBinaryIntList (cs : List ℤ) :
    cs.length + (cs.map fun z ↦ z.natAbs.size + 1).sum ≤
      (_root_.Computability.encodeBinaryIntList cs).length := by
  rw [_root_.Computability.encodeBinaryIntList_def,
    _root_.Computability.length_encodeFramedBoolLists]
  induction cs with
  | nil => simp
  | cons z t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have hz : (_root_.Computability.encodeBinaryInt z).length = z.natAbs.size + 1 := by
      rw [encodeBinaryInt_eq_encIntBin, length_encIntBin]
    omega

/-! ### Public API Lemmas for Verifier and Encoding Definitions -/

@[simp] theorem polyAdd_length (a b : List ℤ) :
    (polyAdd a b).length = max a.length b.length := by
  simp [polyAdd]

@[simp] theorem polySub_length (a b : List ℤ) :
    (polySub a b).length = max a.length b.length := by
  simp [polySub]

@[simp] theorem polyScale_length (c : ℤ) (a : List ℤ) :
    (polyScale c a).length = a.length := by
  simp [polyScale]

@[simp] theorem polyMul_length (a b : List ℤ) :
    (polyMul a b).length = a.length + b.length := by
  simp [polyMul]

@[simp] theorem b0Entry_of_lt {l : ℕ} {pk : ℤ} {hk : List ℤ} {i j : ℕ} (hi : i < l) :
    b0Entry l pk hk i j = if i = j then pk else 0 := by
  simp [b0Entry, hi]

@[simp] theorem b0Entry_of_ge {l : ℕ} {pk : ℤ} {hk : List ℤ} {i j : ℕ} (hi : l ≤ i) :
    b0Entry l pk hk i j = if i - l ≤ j then hk.getD (j - (i - l)) 0 else 0 := by
  simp [b0Entry, Nat.not_lt.mpr hi]

theorem encPowStep_def :
    encPowStep =
      encPair (encList (encPair encPoly encPoly)) (encList (encPair encPoly encPoly)) := rfl

theorem encRabinStep_def :
    encRabinStep = encPair encPowStep (encPair encPoly encPoly) := rfl

theorem encHenselPart_def :
    encHenselPart =
      encPair (encPair encUnary encUnary)
        (encPair encPoly (encPair encPoly (encPair encPoly
          (encPair encPoly (encPair encPoly encPoly))))) := rfl

theorem encLatticePart_def :
    encLatticePart =
      encPair (encList encPoly) (encPair (encList encPoly) (encList encPoly)) := rfl

theorem encIrredCert_def :
    encIrredCert =
      encPair encPoly (encPair encHenselPart (encPair (encList encRabinStep) encLatticePart)) := rfl

theorem polyAdd_def (a b : List ℤ) :
    polyAdd a b =
      (List.range (max a.length b.length)).map fun i ↦ a.getD i 0 + b.getD i 0 := rfl

theorem polySub_def (a b : List ℤ) :
    polySub a b =
      (List.range (max a.length b.length)).map fun i ↦ a.getD i 0 - b.getD i 0 := rfl

theorem polyScale_def (c : ℤ) (a : List ℤ) :
    polyScale c a = a.map fun x ↦ c * x := rfl

theorem polyMul_def (a b : List ℤ) :
    polyMul a b =
      (List.range (a.length + b.length)).map fun k ↦
        ((List.range (k + 1)).map fun i ↦ a.getD i 0 * b.getD (k - i) 0).sum := rfl

theorem polyEq_def (a b : List ℤ) :
    polyEq a b =
      (List.range (max a.length b.length)).all fun i ↦ decide (a.getD i 0 = b.getD i 0) := rfl

theorem polyEqModP_def (a b : List ℤ) (p : ℕ) :
    polyEqModP a b p =
      (List.range (max a.length b.length)).all fun i ↦
        decide (((a.getD i 0 - b.getD i 0) % (p : ℤ)).toNat = 0) := rfl

theorem dotProd_def (a b : List ℤ) :
    dotProd a b = ((List.range a.length).map fun i ↦ a.getD i 0 * b.getD i 0).sum := rfl

theorem heightBound_def (cs : List ℤ) :
    heightBound cs = (cs.map fun z ↦ (z.natAbs : ℤ)).sum + 1 := rfl

theorem b0Entry_def (l : ℕ) (pk : ℤ) (hk : List ℤ) (i j : ℕ) :
    b0Entry l pk hk i j =
      if i < l then (if i = j then pk else 0)
      else if i - l ≤ j then hk.getD (j - (i - l)) 0 else 0 := rfl

theorem checkPrime_def (p : ℕ) :
    checkPrime p =
      (decide (2 ≤ p) && (List.range p).all fun q ↦ decide (q < 2) || decide (p % q ≠ 0)) := rfl

theorem checkPowStep_def (p : ℕ) (hk prev : List ℤ) (ps : PowStep) :
    checkPowStep p hk prev ps =
      (let bits := p.bits
      let b := bits.length
      let sqs := ps.1
      let accs := ps.2
      decide (sqs.length = b) &&
      decide (accs.length = b + 1) &&
      polyEqModP (sqs.getD 0 ([], [])).1 prev p &&
      polyEqModP (accs.getD 0 ([], [])).1 [1] p &&
      (List.range b).all fun j ↦
        let sj := (sqs.getD j ([], [])).1
        let uj := (sqs.getD j ([], [])).2
        let sNext := (sqs.getD (j + 1) ([], [])).1
        let cj := (accs.getD j ([], [])).1
        let vj := (accs.getD j ([], [])).2
        let cNext := (accs.getD (j + 1) ([], [])).1
        (if j + 1 < b then polyEqModP (polyMul sj sj) (polyAdd sNext (polyMul uj hk)) p
          else true) &&
        polyEqModP (if bits.getD j false then polyMul cj sj else cj)
          (polyAdd cNext (polyMul vj hk)) p) := rfl

theorem checkRabin_def (p : ℕ) (hk : List ℤ) (rabin : List RabinStep) :
    checkRabin p hk rabin =
      (let l := hk.length - 1
      let b := p.bits.length
      decide (rabin.length = l - 1) &&
      (List.range (l - 1)).all fun m ↦
        let prev :=
          if m = 0 then [0, 1]
          else ((rabin.getD (m - 1) (([], []), ([], []))).1.2.getD b ([], [])).1
        let step := rabin.getD m (([], []), ([], []))
        let gm := (step.1.2.getD b ([], [])).1
        checkPowStep p hk prev step.1 &&
        polyEqModP (polyAdd (polyMul step.2.1 hk) (polyMul step.2.2 (polySub gm [0, 1])))
          [1] p) := rfl

theorem checkLattice_def (d l : ℕ) (pk Msq : ℤ) (hk : List ℤ) (lat : LatticePart) :
    checkLattice d l pk Msq hk lat =
      (let B := lat.1
      let V := lat.2.1
      let Q := lat.2.2
      decide (B.length = d) &&
      decide (V.length = d) &&
      decide (Q.length = d) &&
      B.all (fun row ↦ decide (row.length = d)) &&
      V.all (fun row ↦ decide (row.length = d)) &&
      Q.all (fun row ↦ decide (row.length = d)) &&
      (List.range d).all (fun i ↦
        (List.range d).all fun j ↦
          decide (dotProd (V.getD i []) (B.map fun row ↦ row.getD j 0) =
            b0Entry l pk hk i j)) &&
      (List.range d).all (fun i ↦
        (List.range i).all fun j ↦
          decide (dotProd (B.getD j []) (Q.getD i []) = 0)) &&
      (List.range d).all fun i ↦
        let dq := dotProd (Q.getD i []) (Q.getD i [])
        let dbq := dotProd (B.getD i []) (Q.getD i [])
        decide (Msq * dq < dbq * dbq)) := rfl

theorem checkIrredCert_def (x : List ℤ × IrredCert) :
    checkIrredCert x =
      (let cs := x.1
      let u := x.2.1
      let p := x.2.2.1.1.1
      let k := x.2.2.1.1.2
      let hk := x.2.2.1.2.1
      let qk := x.2.2.1.2.2.1
      let rk := x.2.2.1.2.2.2.1
      let s := x.2.2.1.2.2.2.2.1
      let t := x.2.2.1.2.2.2.2.2.1
      let w := x.2.2.1.2.2.2.2.2.2
      let rabin := x.2.2.2.1
      let lat := x.2.2.2.2
      let d := cs.length - 1
      let l := hk.length - 1
      let pk := (p : ℤ) ^ k
      let H := heightBound cs
      let Msq := (H + 1) ^ (2 * d)
      decide (2 ≤ cs.length) &&
      decide (cs.getD d 0 ≠ 0) &&
      decide (u.length = cs.length) &&
      decide (dotProd u cs = 1) &&
      checkPrime p &&
      decide (((cs.getD d 0) % (p : ℤ)).toNat ≠ 0) &&
      decide (1 ≤ k) &&
      decide (2 ≤ hk.length) &&
      decide (hk.length ≤ cs.length) &&
      decide (hk.getD l 0 = 1) &&
      polyEq cs (polyAdd (polyMul hk qk) (polyScale pk rk)) &&
      polyEq [1] (polySub (polyAdd (polyMul s hk) (polyMul t qk)) (polyScale (p : ℤ) w)) &&
      checkRabin p hk rabin &&
      (if hk.length < cs.length then checkLattice d l pk Msq hk lat else true)) := rfl

end PaperLib.Computability.IntPolyIrred
