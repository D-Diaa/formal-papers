module

public import PaperLib.Optimization.GameTheory.BimatrixPPAD.CircuitToPolymatrix
public import PaperLib.Computability.Complexity.PPAD
public import PaperLib.Optimization.GameTheory.ClearedBimatrix

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.RatPoly.Encoding
import PaperLib.Computability.Complexity.RatPoly.IntArith
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Complexity of the Bimatrix Nash PPAD-Hardness Reduction

This module proves that both maps in the `EndOfTheLine ≤_p BimatrixNash` reduction constructed in
`PaperLib.Optimization.GameTheory.BimatrixPPAD.CircuitToPolymatrix` are computable in deterministic
polynomial time:

1. `computableInPolyTime_spernerBimatrixGame`: the forward map `I ↦ spernerBimatrixGame I` from
   `encodeEndOfTheLine` to `encodeRatBimatrixGame`.
2. `computableInPolyTime_recoverEOLSolution`: the backward witness recovery map
   `(I, w) ↦ recoverEOLSolution I w` from `encodeProdList encodeEndOfTheLine
   (encodeProdList encodeRatVec encodeRatVec)` to `List Bool`.

Combined with `isEndOfTheLineSolution_recoverEOLSolution`, this yields a complete formal proof
under standard Lean axioms of the Daskalakis–Goldberg–Papadimitriou / Chen–Deng–Teng theorem
(`dgp_cdt_bimatrixNash_isPPADHard_proved`): two-player rational bimatrix Nash equilibrium is
PPAD-hard.

## Main declarations

- `PaperLib.Optimization.GameTheory.BimatrixPPAD.computableInPolyTime_spernerBimatrixGame`:
  polynomial-time computability of the forward reduction.
- `PaperLib.Optimization.GameTheory.BimatrixPPAD.computableInPolyTime_recoverEOLSolution`:
  polynomial-time computability of witness recovery.
- `PaperLib.Optimization.GameTheory.BimatrixPPAD.dgp_cdt_bimatrixNash_isPPADHard_proved`:
  unconditional formal proof of `IsPPADHard` for two-player rational bimatrix Nash equilibrium.

## References

- C. Daskalakis, P. W. Goldberg, and C. H. Papadimitriou, *The complexity of computing a Nash
  equilibrium*, SIAM Journal on Computing 39(1), 2009, 195–259, doi:10.1137/070699652.
- X. Chen, X. Deng, and S.-H. Teng, *Settling the complexity of computing two-player Nash
  equilibria*, Journal of the ACM 56(3), 2009, Article 14, doi:10.1145/1516512.1516516.
-/

public section

namespace PaperLib.Optimization.GameTheory.BimatrixPPAD

open _root_.Computability
open _root_.GameTheory

/-! ### Polynomial-Time Combinators -/

private lemma pid {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} :
    ComputableInPolyTime ea ea id := computableInPolyTime_id ea

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma pIteP {α β αΓ βΓ : Type} [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : ComputableInPolyTime ea encodeBool (fun x ↦ decide (p x)))
    (hf : ComputableInPolyTime ea eb f) (hg : ComputableInPolyTime ea eb g) :
    ComputableInPolyTime ea eb (fun x ↦ if p x then f x else g x) :=
  (ComputableInPolyTime.ite hp hf hg).of_eq fun x ↦ by by_cases h : p x <;> simp [h]

private lemma bAndP {α αΓ : Type} {ea : α → List αΓ}
    {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : ComputableInPolyTime ea encodeBool (fun x ↦ decide (p x)))
    (hq : ComputableInPolyTime ea encodeBool (fun x ↦ decide (q x))) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (p x ∧ q x)) :=
  (hp.and hq).of_eq fun x ↦ by by_cases h1 : p x <;> by_cases h2 : q x <;> simp [h1, h2]

private lemma bOrP {α αΓ : Type} {ea : α → List αΓ}
    {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : ComputableInPolyTime ea encodeBool (fun x ↦ decide (p x)))
    (hq : ComputableInPolyTime ea encodeBool (fun x ↦ decide (q x))) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (p x ∨ q x)) :=
  (hp.or hq).of_eq fun x ↦ by by_cases h1 : p x <;> by_cases h2 : q x <;> simp [h1, h2]

private lemma bNotP {α αΓ : Type} {ea : α → List αΓ} {p : α → Prop} [DecidablePred p]
    (hp : ComputableInPolyTime ea encodeBool (fun x ↦ decide (p x))) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (¬ p x)) :=
  hp.not.of_eq fun x ↦ by by_cases h1 : p x <;> simp [h1]

private lemma uConst {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (c : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun _ ↦ c) := pconst c

private lemma uAdd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma uSub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma uMul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma uDiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma uMod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma uEq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma uLt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma uLe {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma uConstListGetD (L : List ℕ) :
    ComputableInPolyTime unaryUnit unaryUnit (fun k ↦ L.getD k 0) := by
  induction L with
  | nil => exact (uConst 0).of_eq fun _ ↦ by simp
  | cons a as ih =>
    have hstep := pIteP (uEq (pid (ea := unaryUnit)) (uConst 0)) (uConst a)
      ((uSub (pid (ea := unaryUnit)) (uConst 1)).comp ih)
    exact hstep.of_eq fun k ↦ by cases k <;> simp

private structure PolyTriple {α αΓ : Type} (ea : α → List αΓ)
    (f : α → ℕ × ℕ × ℕ) : Prop where
  c1 : ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).1)
  c2 : ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).2.1)
  c3 : ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).2.2)

private lemma PolyTriple.mk3 {α αΓ : Type} {ea : α → List αΓ} {f1 f2 f3 : α → ℕ}
    (h1 : ComputableInPolyTime ea unaryUnit f1) (h2 : ComputableInPolyTime ea unaryUnit f2)
    (h3 : ComputableInPolyTime ea unaryUnit f3) :
    PolyTriple ea (fun x ↦ (f1 x, f2 x, f3 x)) := ⟨h1, h2, h3⟩

private lemma PolyTriple.iteP {α αΓ : Type} {ea : α → List αΓ}
    {p : α → Prop} [DecidablePred p] {f g : α → ℕ × ℕ × ℕ}
    (hp : ComputableInPolyTime ea encodeBool (fun x ↦ decide (p x)))
    (hf : PolyTriple ea f) (hg : PolyTriple ea g) :
    PolyTriple ea (fun x ↦ if p x then f x else g x) :=
  ⟨(pIteP hp hf.c1 hg.c1).of_eq fun x ↦ by split_ifs <;> rfl,
   (pIteP hp hf.c2 hg.c2).of_eq fun x ↦ by split_ifs <;> rfl,
   (pIteP hp hf.c3 hg.c3).of_eq fun x ↦ by split_ifs <;> rfl⟩

private lemma PolyTriple.of_eq {α αΓ : Type} {ea : α → List αΓ}
    {f g : α → ℕ × ℕ × ℕ} (hf : PolyTriple ea f)
    (h : ∀ x, f x = g x) : PolyTriple ea g :=
  ⟨hf.c1.of_eq fun x ↦ congrArg Prod.fst (h x),
   hf.c2.of_eq fun x ↦ congrArg (fun t ↦ t.2.1) (h x),
   hf.c3.of_eq fun x ↦ congrArg (fun t ↦ t.2.2) (h x)⟩

private lemma zConst {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (c : ℤ) :
    ComputableInPolyTime ea encodeBinaryRat (fun _ ↦ (c : ℚ)) :=
  computableInPolyTime_intCast_const ea c

private lemma zNeg {α αΓ : Type} {ea : α → List αΓ} {f : α → ℤ}
    (hf : ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (f x : ℚ))) :
    ComputableInPolyTime ea encodeBinaryRat (fun x ↦ ((-f x : ℤ) : ℚ)) :=
  computableInPolyTime_intCast_neg hf

private lemma zAdd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (f x : ℚ)))
    (hg : ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (g x : ℚ))) :
    ComputableInPolyTime ea encodeBinaryRat (fun x ↦ ((f x + g x : ℤ) : ℚ)) :=
  computableInPolyTime_intCast_add hf hg

private lemma zSub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (f x : ℚ)))
    (hg : ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (g x : ℚ))) :
    ComputableInPolyTime ea encodeBinaryRat (fun x ↦ ((f x - g x : ℤ) : ℚ)) :=
  computableInPolyTime_intCast_sub hf hg

private lemma zMul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (f x : ℚ)))
    (hg : ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (g x : ℚ))) :
    ComputableInPolyTime ea encodeBinaryRat (fun x ↦ ((f x * g x : ℤ) : ℚ)) :=
  computableInPolyTime_intCast_mul hf hg

private lemma zOfUnary {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea encodeBinaryRat (fun x ↦ ((f x : ℤ) : ℚ)) :=
  (computableInPolyTime_intCast_of_natBits
    (hf.comp computableInPolyTime_encodeBinaryNat)).of_eq fun _ ↦ by simp

private lemma zPowTwo {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {e : α → ℕ}
    (he : ComputableInPolyTime ea unaryUnit e) :
    ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (((2 : ℤ) ^ e x : ℤ) : ℚ)) :=
  (computableInPolyTime_intCast_of_natBits
    ((he.prodMk (uConst 1)).comp computableInPolyTime_encodeBinaryPowTwoMul)).of_eq
    fun x ↦ by simp

private lemma zIteP {α αΓ : Type} {ea : α → List αΓ}
    {p : α → Prop} [DecidablePred p] {f g : α → ℤ}
    (hp : ComputableInPolyTime ea encodeBool (fun x ↦ decide (p x)))
    (hf : ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (f x : ℚ)))
    (hg : ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (g x : ℚ))) :
    ComputableInPolyTime ea encodeBinaryRat (fun x ↦ ((if p x then f x else g x : ℤ) : ℚ)) :=
  (pIteP hp hf hg).of_eq fun x ↦ by split_ifs <;> rfl

/-! ### Unary Token Extraction from `EndOfTheLineInstance` -/

private def gateToks {n k : ℕ} (g : BooleanCircuit.Gate (Fin n) k) : List ℕ :=
  let c := encodeGateCode g
  [c.1, c.2.1, c.2.2]

private def circToks {n m : ℕ} (C : MultiCircuit n m) : List ℕ :=
  ((List.finRange C.size).flatMap fun k ↦ gateToks (C.gates k)) ++
    ((List.finRange m).map fun i ↦ encodeWireNat (C.outputs i))

private def eolToks (I : EndOfTheLineInstance) : List ℕ :=
  [I.dimMinusOne, I.succCircuit.size, I.predCircuit.size] ++
    circToks I.succCircuit ++ circToks I.predCircuit

private lemma circToks_flatMap {n m : ℕ} (C : MultiCircuit n m) :
    (circToks C).flatMap encodeUnaryNat = encodeMultiCircuitBody C := by
  rw [circToks, encodeMultiCircuitBody_def, List.flatMap_append, List.flatMap_assoc,
    List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun k _ ↦ ?_
  cases C.gates k <;> simp [gateToks, encodeGateCode_compl, encodeGateCode_inf,
    encodeGateCode_sup, List.append_assoc]

private lemma eolToks_flatMap (I : EndOfTheLineInstance) :
    (eolToks I).flatMap encodeUnaryNat = encodeEndOfTheLine I := by
  rw [eolToks, encodeEndOfTheLine_def, List.flatMap_append, List.flatMap_append,
    circToks_flatMap, circToks_flatMap]
  simp [List.append_assoc]

private lemma length_circToks_gates {n m : ℕ} (C : MultiCircuit n m) :
    ((List.finRange C.size).flatMap fun k ↦ gateToks (C.gates k)).length = 3 * C.size := by
  rw [List.length_flatMap]; simp [gateToks, List.map_const', Nat.mul_comm]

private lemma length_circToks {n m : ℕ} (C : MultiCircuit n m) :
    (circToks C).length = 3 * C.size + m := by
  rw [circToks, List.length_append, length_circToks_gates]; simp

private lemma circToks_getD_gate {n m : ℕ} (C : MultiCircuit n m) {r : ℕ} (hr : r < C.size) :
    let g := encodeGateCode (C.gates ⟨r, hr⟩)
    (circToks C).getD (3 * r) 0 = g.1 ∧
    (circToks C).getD (3 * r + 1) 0 = g.2.1 ∧
    (circToks C).getD (3 * r + 2) 0 = g.2.2 := by
  have hsplit : List.finRange C.size =
      (List.finRange C.size).take r ++ ⟨r, hr⟩ :: (List.finRange C.size).drop (r + 1) := by
    conv_lhs => rw [← List.take_append_drop r (List.finRange C.size)]
    congr 1; rw [List.drop_eq_getElem_cons (by simp [hr])]; simp
  have hpre : (((List.finRange C.size).take r).flatMap fun k ↦ gateToks (C.gates k)).length =
      3 * r := by
    rw [List.length_flatMap]; simp [gateToks, List.map_const', Nat.min_eq_left hr.le, Nat.mul_comm]
  have hget : ∀ c < 3, (circToks C).getD (3 * r + c) 0 =
      (gateToks (C.gates ⟨r, hr⟩)).getD c 0 := fun c hc ↦ by
    rw [circToks, List.getD_eq_getElem?_getD, List.getElem?_append_left
      (by rw [length_circToks_gates]; omega)]
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append, List.flatMap_cons, List.getElem?_append_right (by omega),
      hpre, show 3 * r + c - 3 * r = c by omega,
      List.getElem?_append_left (by simp [gateToks]; omega), ← List.getD_eq_getElem?_getD]
  exact ⟨hget 0 (by decide), hget 1 (by decide), hget 2 (by decide)⟩

private lemma circToks_getD_out {n m : ℕ} (C : MultiCircuit n m) {i : ℕ} (hi : i < m) :
    (circToks C).getD (3 * C.size + i) 0 = encodeWireNat (C.outputs ⟨i, hi⟩) := by
  rw [circToks, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [length_circToks_gates]; omega),
    length_circToks_gates, show 3 * C.size + i - 3 * C.size = i by omega,
    List.getElem?_map, List.getElem?_eq_getElem (by simp [hi]), List.getElem_finRange]; rfl

private lemma computableInPolyTime_eolToks_getD {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → EndOfTheLineInstance} {fr : α → ℕ}
    (hI : ComputableInPolyTime ea encodeEndOfTheLine fI)
    (hr : ComputableInPolyTime ea unaryUnit fr) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (eolToks (fI x)).getD (fr x) 0) := by
  have hbits : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeEndOfTheLine (fI x)) :=
    hI.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  exact ((hbits.prodMk hr).comp computableInPolyTime_nthUnaryToken).of_eq fun x ↦ by
    dsimp only [Function.comp_apply]
    rw [← eolToks_flatMap, nthUnaryToken_flatMap_encodeUnaryNat]

private lemma computableInPolyTime_eolDim {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → EndOfTheLineInstance} (hI : ComputableInPolyTime ea encodeEndOfTheLine fI) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (fI x).dim) :=
  (uAdd (computableInPolyTime_eolToks_getD hI (uConst 0)) (uConst 1)).of_eq fun x ↦ by
    rw [EndOfTheLineInstance.dim_def]; rfl

private lemma computableInPolyTime_eolSuccSize {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {fI : α → EndOfTheLineInstance}
    (hI : ComputableInPolyTime ea encodeEndOfTheLine fI) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (fI x).succCircuit.size) :=
  (computableInPolyTime_eolToks_getD hI (uConst 1)).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_eolPredSize {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {fI : α → EndOfTheLineInstance}
    (hI : ComputableInPolyTime ea encodeEndOfTheLine fI) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (fI x).predCircuit.size) :=
  (computableInPolyTime_eolToks_getD hI (uConst 2)).of_eq fun _ ↦ rfl

private lemma eolToks_getD_succ (I : EndOfTheLineInstance) (t : ℕ)
    (ht : t < 3 * I.succCircuit.size + I.dim) :
    (eolToks I).getD (3 + t) 0 = (circToks I.succCircuit).getD t 0 := by
  rw [eolToks, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp), show [I.dimMinusOne, I.succCircuit.size,
      I.predCircuit.size].length = 3 by rfl, show 3 + t - 3 = t by omega,
    List.getElem?_append_left (by rw [length_circToks]; exact ht), ← List.getD_eq_getElem?_getD]

private lemma eolToks_getD_pred (I : EndOfTheLineInstance) (t : ℕ) :
    (eolToks I).getD (3 + 3 * I.succCircuit.size + I.dim + t) 0 =
      (circToks I.predCircuit).getD t 0 := by
  rw [eolToks, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp [length_circToks, EndOfTheLineInstance.dim_def]; omega),
    List.length_append, show [I.dimMinusOne, I.succCircuit.size,
      I.predCircuit.size].length = 3 by rfl, length_circToks,
    show 3 + 3 * I.succCircuit.size + I.dim + t - (3 + (3 * I.succCircuit.size + I.dim)) = t
      by omega, ← List.getD_eq_getElem?_getD]

private lemma polyTriple_succGate {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → EndOfTheLineInstance} {fr : α → ℕ}
    (hI : ComputableInPolyTime ea encodeEndOfTheLine fI)
    (hr : ComputableInPolyTime ea unaryUnit fr) :
    PolyTriple ea (fun x ↦ if h : fr x < (fI x).succCircuit.size then
      encodeGateCode ((fI x).succCircuit.gates ⟨fr x, h⟩) else (0, 0, 0)) := by
  have hs := computableInPolyTime_eolSuccSize hI
  have hbase := uAdd (uConst 3) (uMul (uConst 3) hr)
  have ht : PolyTriple ea (fun x ↦
      ((eolToks (fI x)).getD (3 + 3 * fr x) 0,
       (eolToks (fI x)).getD (3 + 3 * fr x + 1) 0,
       (eolToks (fI x)).getD (3 + 3 * fr x + 2) 0)) :=
    ⟨computableInPolyTime_eolToks_getD hI hbase,
     computableInPolyTime_eolToks_getD hI (uAdd hbase (uConst 1)),
     computableInPolyTime_eolToks_getD hI (uAdd hbase (uConst 2))⟩
  have hzero : PolyTriple ea (fun _ ↦ (0, 0, 0)) := ⟨uConst 0, uConst 0, uConst 0⟩
  exact (PolyTriple.iteP (uLt hr hs) ht hzero).of_eq fun x ↦ by
    by_cases hlt : fr x < (fI x).succCircuit.size
    · simp only [hlt, ↓reduceIte, ↓reduceDIte]
      have h1 := circToks_getD_gate (fI x).succCircuit hlt
      have h0 := eolToks_getD_succ (fI x) (3 * fr x) (by omega)
      have h2 := eolToks_getD_succ (fI x) (3 * fr x + 1) (by omega)
      have h3 := eolToks_getD_succ (fI x) (3 * fr x + 2) (by omega)
      rw [show 3 + 3 * fr x + 1 = 3 + (3 * fr x + 1) by omega,
        show 3 + 3 * fr x + 2 = 3 + (3 * fr x + 2) by omega, h0, h2, h3, h1.1, h1.2.1, h1.2.2]
    · simp [hlt]

private lemma computableInPolyTime_succOut {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → EndOfTheLineInstance} {fi : α → ℕ}
    (hI : ComputableInPolyTime ea encodeEndOfTheLine fI)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ if h : fi x < (fI x).dim then
      encodeWireNat ((fI x).succCircuit.outputs ⟨fi x, h⟩) else 0) := by
  have hn := computableInPolyTime_eolDim hI
  have hs := computableInPolyTime_eolSuccSize hI
  have hidx := uAdd (uAdd (uConst 3) (uMul (uConst 3) hs)) hi
  exact (pIteP (uLt hi hn) (computableInPolyTime_eolToks_getD hI hidx) (uConst 0)).of_eq
    fun x ↦ by
      by_cases hlt : fi x < (fI x).dim
      · simp only [hlt, ↓reduceIte, ↓reduceDIte]
        rw [show 3 + 3 * (fI x).succCircuit.size + fi x =
          3 + (3 * (fI x).succCircuit.size + fi x) by omega,
          eolToks_getD_succ (fI x) _ (by omega), circToks_getD_out _ hlt]
      · simp [hlt]

private lemma polyTriple_predGate {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → EndOfTheLineInstance} {fr : α → ℕ}
    (hI : ComputableInPolyTime ea encodeEndOfTheLine fI)
    (hr : ComputableInPolyTime ea unaryUnit fr) :
    PolyTriple ea (fun x ↦ if h : fr x < (fI x).predCircuit.size then
      encodeGateCode ((fI x).predCircuit.gates ⟨fr x, h⟩) else (0, 0, 0)) := by
  have hn := computableInPolyTime_eolDim hI
  have hs := computableInPolyTime_eolSuccSize hI
  have hp := computableInPolyTime_eolPredSize hI
  have hpre := uAdd (uAdd (uConst 3) (uMul (uConst 3) hs)) hn
  have hbase := uAdd hpre (uMul (uConst 3) hr)
  have ht : PolyTriple ea (fun x ↦
      ((eolToks (fI x)).getD (3 + 3 * (fI x).succCircuit.size + (fI x).dim + 3 * fr x) 0,
       (eolToks (fI x)).getD (3 + 3 * (fI x).succCircuit.size + (fI x).dim + 3 * fr x + 1) 0,
       (eolToks (fI x)).getD (3 + 3 * (fI x).succCircuit.size + (fI x).dim + 3 * fr x + 2) 0)) :=
    ⟨computableInPolyTime_eolToks_getD hI hbase,
     computableInPolyTime_eolToks_getD hI (uAdd hbase (uConst 1)),
     computableInPolyTime_eolToks_getD hI (uAdd hbase (uConst 2))⟩
  have hzero : PolyTriple ea (fun _ ↦ (0, 0, 0)) := ⟨uConst 0, uConst 0, uConst 0⟩
  exact (PolyTriple.iteP (uLt hr hp) ht hzero).of_eq fun x ↦ by
    by_cases hlt : fr x < (fI x).predCircuit.size
    · simp only [hlt, ↓reduceIte, ↓reduceDIte]
      have h1 := circToks_getD_gate (fI x).predCircuit hlt
      rw [show 3 + 3 * (fI x).succCircuit.size + (fI x).dim + 3 * fr x + 1 =
          3 + 3 * (fI x).succCircuit.size + (fI x).dim + (3 * fr x + 1) by omega,
        show 3 + 3 * (fI x).succCircuit.size + (fI x).dim + 3 * fr x + 2 =
          3 + 3 * (fI x).succCircuit.size + (fI x).dim + (3 * fr x + 2) by omega,
        eolToks_getD_pred, eolToks_getD_pred, eolToks_getD_pred, h1.1, h1.2.1, h1.2.2]
    · simp [hlt]

private lemma computableInPolyTime_predOut {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → EndOfTheLineInstance} {fi : α → ℕ}
    (hI : ComputableInPolyTime ea encodeEndOfTheLine fI)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ if h : fi x < (fI x).dim then
      encodeWireNat ((fI x).predCircuit.outputs ⟨fi x, h⟩) else 0) := by
  have hn := computableInPolyTime_eolDim hI
  have hs := computableInPolyTime_eolSuccSize hI
  have hp := computableInPolyTime_eolPredSize hI
  have hpre := uAdd (uAdd (uConst 3) (uMul (uConst 3) hs)) hn
  have hidx := uAdd hpre (uAdd (uMul (uConst 3) hp) hi)
  exact (pIteP (uLt hi hn) (computableInPolyTime_eolToks_getD hI hidx) (uConst 0)).of_eq
    fun x ↦ by
      by_cases hlt : fi x < (fI x).dim
      · simp only [hlt, ↓reduceIte, ↓reduceDIte]
        rw [eolToks_getD_pred, circToks_getD_out _ hlt]
      · simp [hlt]

/-! ### Polynomial-Time Computability of `spernerGateCode`, `spernerOut1`, `spernerOut2` -/

private lemma uSpernerW0 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fn : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ spernerW0 (fn x)) :=
  (uAdd (uMul (uConst 2) hn) (uConst 12)).of_eq fun x ↦ (spernerW0_def (fn x)).symm

private lemma uSpernerSize {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fs fp : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hs : ComputableInPolyTime ea unaryUnit fs)
    (hp : ComputableInPolyTime ea unaryUnit fp) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ spernerSize (fn x) (fs x) (fp x)) :=
  (uAdd (uAdd (uAdd (uMul (uConst 98) hn) (uMul (uConst 3) hs)) (uMul (uConst 3) hp))
    (uConst finalGateCount)).of_eq fun x ↦ (spernerSize_def (fn x) (fs x) (fp x)).symm

private lemma uSpernerFlagWire {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fs fp fj : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hs : ComputableInPolyTime ea unaryUnit fs)
    (hp : ComputableInPolyTime ea unaryUnit fp)
    (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ spernerFlagWire (fn x) (fs x) (fp x) (fj x)) := by
  have hw0 := uSpernerW0 hn
  have hb := uAdd (uAdd (uMul (uConst 18) hn) (uMul (uConst 3) hs)) (uMul (uConst 3) hp)
  have hwb := uAdd hw0 hb
  have mk (c : ℕ) := uSub (uAdd hwb (uMul (uConst c) hn)) (uConst 1)
  have hres :=
    pIteP (uLt hj (uConst 4)) (uAdd (uConst 2) hj) <|
    pIteP (uLt hj (uConst 8)) (uAdd (uAdd hn (uConst 7)) (uSub hj (uConst 4))) <|
    pIteP (uEq hj (uConst 8)) (uAdd hn (uConst 6)) <|
    pIteP (uEq hj (uConst 9)) (uAdd (uMul (uConst 2) hn) (uConst 11)) <|
    pIteP (uEq hj (uConst 10)) (mk 2) <| pIteP (uEq hj (uConst 11)) (mk 4) <|
    pIteP (uEq hj (uConst 12)) (mk 6) <| pIteP (uEq hj (uConst 13)) (mk 8) <|
    pIteP (uEq hj (uConst 14)) (mk 10) <| pIteP (uEq hj (uConst 15)) (mk 12) <|
    pIteP (uEq hj (uConst 16)) (mk 13) <| pIteP (uEq hj (uConst 17)) (mk 14) <|
    pIteP (uEq hj (uConst 18)) (mk 20) <| pIteP (uEq hj (uConst 19)) (mk 26) <|
    pIteP (uEq hj (uConst 20)) (mk 32) <| pIteP (uEq hj (uConst 21)) (mk 38) <|
    pIteP (uEq hj (uConst 22)) (mk 44) <| pIteP (uEq hj (uConst 23)) (mk 50) <|
    pIteP (uEq hj (uConst 24)) (mk 55) <| pIteP (uEq hj (uConst 25)) (mk 60) <|
    pIteP (uEq hj (uConst 26)) (mk 65) <| pIteP (uEq hj (uConst 27)) (mk 70) <|
    pIteP (uEq hj (uConst 28)) (mk 75) (mk 80)
  exact hres.of_eq fun x ↦ (spernerFlagWire_def (fn x) (fs x) (fp x) (fj x)).symm

private lemma uRelocFinalWire {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fs fp fw : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hs : ComputableInPolyTime ea unaryUnit fs)
    (hp : ComputableInPolyTime ea unaryUnit fp)
    (hw : ComputableInPolyTime ea unaryUnit fw) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ relocFinalWire (fn x) (fs x) (fp x) (fw x)) := by
  have hw0 := uSpernerW0 hn
  have hbf := uAdd (uAdd (uMul (uConst 98) hn) (uMul (uConst 3) hs)) (uMul (uConst 3) hp)
  have hres :=
    pIteP (uEq hw (uConst 0)) (uConst 0) <|
    pIteP (uEq hw (uConst 1)) (uConst 1) <|
    pIteP (uLt hw (uConst 32)) (uSpernerFlagWire hn hs hp (uSub hw (uConst 2))) <|
    uAdd (uAdd hw0 hbf) (uSub hw (uConst 32))
  exact hres.of_eq fun x ↦ (relocFinalWire_def (fn x) (fs x) (fp x) (fw x)).symm

private lemma uSpernerOut1 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fs fp : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hs : ComputableInPolyTime ea unaryUnit fs)
    (hp : ComputableInPolyTime ea unaryUnit fp) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ spernerOut1 (fn x) (fs x) (fp x)) :=
  (uRelocFinalWire hn hs hp (uConst finalOut1)).of_eq fun x ↦
    (spernerOut1_def (fn x) (fs x) (fp x)).symm

private lemma uSpernerOut2 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fs fp : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hs : ComputableInPolyTime ea unaryUnit fs)
    (hp : ComputableInPolyTime ea unaryUnit fp) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ spernerOut2 (fn x) (fs x) (fp x)) :=
  (uRelocFinalWire hn hs hp (uConst finalOut2)).of_eq fun x ↦
    (spernerOut2_def (fn x) (fs x) (fp x)).symm

private lemma polyTriple_decOneGate {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fb fi fr : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn) (hb : ComputableInPolyTime ea unaryUnit fb)
    (hi : ComputableInPolyTime ea unaryUnit fi) (hr : ComputableInPolyTime ea unaryUnit fr) :
    PolyTriple ea (fun x ↦ decOneGate (fn x) (fb x) (fi x) (fr x)) := by
  have hw0 := uAdd (uSpernerW0 hn) hb
  have h5n := uMul (uConst 5) hn
  have hI := uDiv hr (uConst 5); have hJ := uMod hr (uConst 5)
  have hai := uAdd hi hI
  have hbi := pIteP (uEq hI (uConst 0)) (uConst 1)
    (uAdd (uAdd hw0 (uMul (uConst 5) (uSub hI (uConst 1)))) (uConst 3))
  have hw5 := uAdd hw0 (uMul (uConst 5) hI)
  have hbr1 : PolyTriple ea (fun x ↦
      let i := fr x / 5; let j := fr x % 5; let ai := fi x + i
      let bi := if i = 0 then 1 else spernerW0 (fn x) + fb x + 5 * (i - 1) + 3
      if j = 0 then (0, ai, 0)
      else if j = 1 then (0, bi, 0)
      else if j = 2 then (1, ai, spernerW0 (fn x) + fb x + 5 * i + 1)
      else if j = 3 then (1, spernerW0 (fn x) + fb x + 5 * i + 0, bi)
      else (2, spernerW0 (fn x) + fb x + 5 * i + 2, spernerW0 (fn x) + fb x + 5 * i + 3)) :=
    PolyTriple.iteP (uEq hJ (uConst 0)) ⟨uConst 0, hai, uConst 0⟩ <|
    PolyTriple.iteP (uEq hJ (uConst 1)) ⟨uConst 0, hbi, uConst 0⟩ <|
    PolyTriple.iteP (uEq hJ (uConst 2)) ⟨uConst 1, hai, uAdd hw5 (uConst 1)⟩ <|
    PolyTriple.iteP (uEq hJ (uConst 3)) ⟨uConst 1, uAdd hw5 (uConst 0), hbi⟩ <|
      ⟨uConst 2, uAdd hw5 (uConst 2), uAdd hw5 (uConst 3)⟩
  have hoi := uAdd (uAdd hw0 (uMul (uConst 5) (uSub hr h5n))) (uConst 4)
  have hbr2 : PolyTriple ea (fun x ↦
      let oi := spernerW0 (fn x) + fb x + 5 * (fr x - 5 * fn x) + 4
      (2, oi, oi)) := ⟨uConst 2, hoi, hoi⟩
  exact (PolyTriple.iteP (uLt hr h5n) hbr1 hbr2).of_eq fun x ↦
    (decOneGate_def (fn x) (fb x) (fi x) (fr x)).symm

private lemma polyTriple_allZeroGate {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fb fa fr : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn) (hb : ComputableInPolyTime ea unaryUnit fb)
    (ha : ComputableInPolyTime ea unaryUnit fa) (hr : ComputableInPolyTime ea unaryUnit fr) :
    PolyTriple ea (fun x ↦ allZeroGate (fn x) (fb x) (fa x) (fr x)) := by
  have hw0 := uAdd (uSpernerW0 hn) hb
  have hI := uDiv hr (uConst 2)
  have hres :=
    PolyTriple.iteP (uEq (uMod hr (uConst 2)) (uConst 0))
      (PolyTriple.mk3 (uConst 0) (uAdd ha hI) (uConst 0)) <|
    PolyTriple.iteP (uEq hI (uConst 0))
      (PolyTriple.mk3 (uConst 2) (uAdd hw0 (uConst 0)) (uAdd hw0 (uConst 0))) <|
      PolyTriple.mk3 (uConst 1)
        (uAdd (uAdd hw0 (uMul (uConst 2) (uSub hI (uConst 1)))) (uConst 1))
        (uAdd hw0 (uMul (uConst 2) hI))
  exact hres.of_eq fun x ↦ (allZeroGate_def (fn x) (fb x) (fa x) (fr x)).symm

private lemma polyTriple_allOneGate {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fb fa fr : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn) (hb : ComputableInPolyTime ea unaryUnit fb)
    (ha : ComputableInPolyTime ea unaryUnit fa) (hr : ComputableInPolyTime ea unaryUnit fr) :
    PolyTriple ea (fun x ↦ allOneGate (fn x) (fb x) (fa x) (fr x)) := by
  have hw0 := uAdd (uSpernerW0 hn) hb
  have hres :=
    PolyTriple.iteP (uEq hr (uConst 0)) (PolyTriple.mk3 (uConst 2) ha ha)
      (PolyTriple.mk3 (uConst 1) (uAdd hw0 (uSub hr (uConst 1))) (uAdd ha hr))
  exact hres.of_eq fun x ↦ (allOneGate_def (fn x) (fb x) (fa x) (fr x)).symm

private lemma polyTriple_eqVecGate {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fb fa fc fr : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn) (hb : ComputableInPolyTime ea unaryUnit fb)
    (ha : ComputableInPolyTime ea unaryUnit fa) (hc : ComputableInPolyTime ea unaryUnit fc)
    (hr : ComputableInPolyTime ea unaryUnit fr) :
    PolyTriple ea (fun x ↦ eqVecGate (fn x) (fb x) (fa x) (fc x) (fr x)) := by
  have hw0 := uAdd (uSpernerW0 hn) hb
  have hI := uDiv hr (uConst 6); have hJ := uMod hr (uConst 6)
  have hai := uAdd ha hI; have hbi := uAdd hc hI
  have hw6 := uAdd hw0 (uMul (uConst 6) hI)
  have hres :=
    PolyTriple.iteP (uEq hJ (uConst 0)) (PolyTriple.mk3 (uConst 0) hai (uConst 0)) <|
    PolyTriple.iteP (uEq hJ (uConst 1)) (PolyTriple.mk3 (uConst 0) hbi (uConst 0)) <|
    PolyTriple.iteP (uEq hJ (uConst 2)) (PolyTriple.mk3 (uConst 1) hai hbi) <|
    PolyTriple.iteP (uEq hJ (uConst 3))
      (PolyTriple.mk3 (uConst 1) (uAdd hw6 (uConst 0)) (uAdd hw6 (uConst 1))) <|
    PolyTriple.iteP (uEq hJ (uConst 4))
      (PolyTriple.mk3 (uConst 2) (uAdd hw6 (uConst 2)) (uAdd hw6 (uConst 3))) <|
    PolyTriple.iteP (uEq hI (uConst 0))
      (PolyTriple.mk3 (uConst 2) (uAdd hw0 (uConst 4)) (uAdd hw0 (uConst 4))) <|
      PolyTriple.mk3 (uConst 1)
        (uAdd (uAdd hw0 (uMul (uConst 6) (uSub hI (uConst 1)))) (uConst 5))
        (uAdd hw6 (uConst 4))
  exact hres.of_eq fun x ↦ (eqVecGate_def (fn x) (fb x) (fa x) (fc x) (fr x)).symm

private lemma polyTriple_ltVecGate {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fb fa fc fr : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn) (hb : ComputableInPolyTime ea unaryUnit fb)
    (ha : ComputableInPolyTime ea unaryUnit fa) (hc : ComputableInPolyTime ea unaryUnit fc)
    (hr : ComputableInPolyTime ea unaryUnit fr) :
    PolyTriple ea (fun x ↦ ltVecGate (fn x) (fb x) (fa x) (fc x) (fr x)) := by
  have hw0 := uAdd (uSpernerW0 hn) hb
  have hI := uDiv hr (uConst 5); have hJ := uMod hr (uConst 5)
  have hai := uAdd ha hI; have hbi := uAdd hc hI
  have hw5 := uAdd hw0 (uMul (uConst 5) hI)
  have hprev := pIteP (uEq hI (uConst 0)) (uConst 0)
    (uAdd (uAdd hw0 (uMul (uConst 5) (uSub hI (uConst 1)))) (uConst 4))
  have hres :=
    PolyTriple.iteP (uEq hJ (uConst 0)) (PolyTriple.mk3 (uConst 0) hai (uConst 0)) <|
    PolyTriple.iteP (uEq hJ (uConst 1)) (PolyTriple.mk3 (uConst 1) (uAdd hw5 (uConst 0)) hbi) <|
    PolyTriple.iteP (uEq hJ (uConst 2)) (PolyTriple.mk3 (uConst 2) (uAdd hw5 (uConst 0)) hbi) <|
    PolyTriple.iteP (uEq hJ (uConst 3)) (PolyTriple.mk3 (uConst 1) (uAdd hw5 (uConst 2)) hprev) <|
      PolyTriple.mk3 (uConst 2) (uAdd hw5 (uConst 1)) (uAdd hw5 (uConst 3))
  exact hres.of_eq fun x ↦ (ltVecGate_def (fn x) (fb x) (fa x) (fc x) (fr x)).symm

private lemma polyTriple_spernerCmpGate {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fs fp fr : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn) (hs : ComputableInPolyTime ea unaryUnit fs)
    (hp : ComputableInPolyTime ea unaryUnit fp) (hr : ComputableInPolyTime ea unaryUnit fr) :
    PolyTriple ea (fun x ↦ spernerCmpGate (fn x) (fs x) (fp x) (fr x)) := by
  have hw0 := uSpernerW0 hn
  have hXLo := uConst (ea := ea) 6; have hYLo := uAdd hn (uConst 11)
  have hX := uAdd hw0 (uMul (uConst 5) hn); have hY := uAdd hw0 (uMul (uConst 11) hn)
  have hS0 := uAdd (uAdd hw0 (uMul (uConst 12) hn)) hs
  have hPS0 := uAdd (uAdd (uAdd hw0 (uMul (uConst 13) hn)) hs) hp
  have hSY := uAdd (uAdd (uAdd hw0 (uMul (uConst 14) hn)) (uMul (uConst 2) hs)) hp
  have hPSY := uAdd (uAdd (uAdd hw0 (uMul (uConst 15) hn)) (uMul (uConst 2) hs))
    (uMul (uConst 2) hp)
  have hPX := uAdd (uAdd (uAdd hw0 (uMul (uConst 16) hn)) (uMul (uConst 2) hs)) (uMul (uConst 3) hp)
  have hSPX := uAdd (uAdd (uAdd hw0 (uMul (uConst 17) hn)) (uMul (uConst 3) hs))
    (uMul (uConst 3) hp)
  have hb := uAdd (uAdd (uMul (uConst 18) hn) (uMul (uConst 3) hs)) (uMul (uConst 3) hp)
  have hB (c : ℕ) := uAdd hb (uMul (uConst c) hn)
  have hR (c : ℕ) := uSub hr (uMul (uConst c) hn)
  have hLt (c : ℕ) := uLt hr (uMul (uConst c) hn)
  have hres :=
    PolyTriple.iteP (hLt 2) (polyTriple_allZeroGate hn hb hXLo hr) <|
    PolyTriple.iteP (hLt 4) (polyTriple_allZeroGate hn (hB 2) hYLo (hR 2)) <|
    PolyTriple.iteP (hLt 6) (polyTriple_allZeroGate hn (hB 4) hX (hR 4)) <|
    PolyTriple.iteP (hLt 8) (polyTriple_allZeroGate hn (hB 6) hS0 (hR 6)) <|
    PolyTriple.iteP (hLt 10) (polyTriple_allZeroGate hn (hB 8) hPS0 (hR 8)) <|
    PolyTriple.iteP (hLt 12) (polyTriple_allZeroGate hn (hB 10) hSY (hR 10)) <|
    PolyTriple.iteP (hLt 13) (polyTriple_allOneGate hn (hB 12) hXLo (hR 12)) <|
    PolyTriple.iteP (hLt 14) (polyTriple_allOneGate hn (hB 13) hYLo (hR 13)) <|
    PolyTriple.iteP (hLt 20) (polyTriple_eqVecGate hn (hB 14) hSY hY (hR 14)) <|
    PolyTriple.iteP (hLt 26) (polyTriple_eqVecGate hn (hB 20) hPSY hY (hR 20)) <|
    PolyTriple.iteP (hLt 32) (polyTriple_eqVecGate hn (hB 26) hPX hX (hR 26)) <|
    PolyTriple.iteP (hLt 38) (polyTriple_eqVecGate hn (hB 32) hSPX hX (hR 32)) <|
    PolyTriple.iteP (hLt 44) (polyTriple_eqVecGate hn (hB 38) hX hY (hR 38)) <|
    PolyTriple.iteP (hLt 50) (polyTriple_eqVecGate hn (hB 44) hSY hX (hR 44)) <|
    PolyTriple.iteP (hLt 55) (polyTriple_ltVecGate hn (hB 50) hY hX (hR 50)) <|
    PolyTriple.iteP (hLt 60) (polyTriple_ltVecGate hn (hB 55) hX hSY (hR 55)) <|
    PolyTriple.iteP (hLt 65) (polyTriple_ltVecGate hn (hB 60) hSY hX (hR 60)) <|
    PolyTriple.iteP (hLt 70) (polyTriple_ltVecGate hn (hB 65) hX hPX (hR 65)) <|
    PolyTriple.iteP (hLt 75) (polyTriple_ltVecGate hn (hB 70) hPX hY (hR 70)) <|
      polyTriple_ltVecGate hn (hB 75) hY hPX (hR 75)
  exact hres.of_eq fun x ↦ (spernerCmpGate_def (fn x) (fs x) (fp x) (fr x)).symm

private lemma uRelocSubWire {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fb fw : α → ℕ} {inWire : α → ℕ → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn) (hb : ComputableInPolyTime ea unaryUnit fb)
    (hw : ComputableInPolyTime ea unaryUnit fw)
    (hin : ComputableInPolyTime ea unaryUnit (fun x ↦ inWire x (fw x - 2))) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ relocSubWire (fn x) (fb x) (inWire x) (fw x)) := by
  have hw0 := uAdd (uSpernerW0 hn) hb
  have h2n := uAdd (uConst 2) hn
  have hres :=
    pIteP (uEq hw (uConst 0)) (uConst 0) <|
    pIteP (uEq hw (uConst 1)) (uConst 1) <|
    pIteP (uLt hw h2n) hin <|
    uAdd hw0 (uSub hw h2n)
  exact hres.of_eq fun x ↦ (relocSubWire_def (fn x) (fb x) (inWire x) (fw x)).symm

private lemma polyTriple_copyCircGate {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fsz fb fr : α → ℕ} {inWire : α → ℕ → ℕ}
    {subG : α → ℕ → ℕ × ℕ × ℕ} {subO : α → ℕ → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn) (hsz : ComputableInPolyTime ea unaryUnit fsz)
    (hb : ComputableInPolyTime ea unaryUnit fb) (hr : ComputableInPolyTime ea unaryUnit fr)
    (hG : PolyTriple ea (fun x ↦ subG x (fr x)))
    (hO : ComputableInPolyTime ea unaryUnit (fun x ↦ subO x (fr x - fsz x)))
    (hin1 : ComputableInPolyTime ea unaryUnit (fun x ↦ inWire x ((subG x (fr x)).2.1 - 2)))
    (hin2 : ComputableInPolyTime ea unaryUnit (fun x ↦ inWire x ((subG x (fr x)).2.2 - 2)))
    (hinO : ComputableInPolyTime ea unaryUnit
      (fun x ↦ inWire x (subO x (fr x - fsz x) - 2))) :
    PolyTriple ea
      (fun x ↦ copyCircGate (fn x) (fsz x) (fb x) (inWire x) (subG x) (subO x) (fr x)) := by
  have hg1 : PolyTriple ea (fun x ↦ relocSubGate (fn x) (fb x) (inWire x) (subG x (fr x))) :=
    ⟨hG.c1.of_eq fun x ↦ (congrArg Prod.fst (relocSubGate_def _ _ _ _)).symm,
     (uRelocSubWire hn hb hG.c2 hin1).of_eq fun x ↦
       (congrArg (fun t ↦ t.2.1) (relocSubGate_def _ _ _ _)).symm,
     (uRelocSubWire hn hb hG.c3 hin2).of_eq fun x ↦
       (congrArg (fun t ↦ t.2.2) (relocSubGate_def _ _ _ _)).symm⟩
  have ho := uRelocSubWire hn hb hO hinO
  have hg2 : PolyTriple ea (fun x ↦
      let o := relocSubWire (fn x) (fb x) (inWire x) (subO x (fr x - fsz x))
      (2, o, o)) := ⟨uConst 2, ho, ho⟩
  exact (PolyTriple.iteP (uLt hr hsz) hg1 hg2).of_eq fun x ↦
    (copyCircGate_def (fn x) (fsz x) (fb x) (inWire x) (subG x) (subO x) (fr x)).symm

private lemma polyTriple_spernerGateCode {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → EndOfTheLineInstance} {fk : α → ℕ}
    (hI : ComputableInPolyTime ea encodeEndOfTheLine fI)
    (hk : ComputableInPolyTime ea unaryUnit fk) :
    PolyTriple ea (fun x ↦ spernerGateCode (fI x) (fk x)) := by
  have hn := computableInPolyTime_eolDim hI
  have hs := computableInPolyTime_eolSuccSize hI
  have hp := computableInPolyTime_eolPredSize hI
  have hw0 := uSpernerW0 hn
  have hX := uAdd hw0 (uMul (uConst 5) hn)
  have hY := uAdd hw0 (uMul (uConst 11) hn)
  have hbS0 := uMul (uConst 12) hn
  have hbPS0 := uAdd (uMul (uConst 13) hn) hs
  have hbSY := uAdd (uAdd (uMul (uConst 14) hn) hs) hp
  have hbPSY := uAdd (uAdd (uMul (uConst 15) hn) (uMul (uConst 2) hs)) hp
  have hbPX := uAdd (uAdd (uMul (uConst 16) hn) (uMul (uConst 2) hs)) (uMul (uConst 2) hp)
  have hbSPX := uAdd (uAdd (uMul (uConst 17) hn) (uMul (uConst 2) hs)) (uMul (uConst 3) hp)
  have hbCmp := uAdd (uAdd (uMul (uConst 18) hn) (uMul (uConst 3) hs)) (uMul (uConst 3) hp)
  have hbFinal := uAdd (uAdd (uMul (uConst 98) hn) (uMul (uConst 3) hs)) (uMul (uConst 3) hp)
  let succG (x : α) (r : ℕ) := if h : r < (fI x).succCircuit.size then
    encodeGateCode ((fI x).succCircuit.gates ⟨r, h⟩) else (0, 0, 0)
  let succO (x : α) (i : ℕ) := if h : i < (fI x).dim then
    encodeWireNat ((fI x).succCircuit.outputs ⟨i, h⟩) else 0
  let predG (x : α) (r : ℕ) := if h : r < (fI x).predCircuit.size then
    encodeGateCode ((fI x).predCircuit.gates ⟨r, h⟩) else (0, 0, 0)
  let predO (x : α) (i : ℕ) := if h : i < (fI x).dim then
    encodeWireNat ((fI x).predCircuit.outputs ⟨i, h⟩) else 0
  have mkSuccZero (fbase : α → ℕ) (hb : ComputableInPolyTime ea unaryUnit fbase) :=
    let fr := uSub hk hb; let hG := polyTriple_succGate hI fr
    let hO := computableInPolyTime_succOut hI (uSub fr hs)
    polyTriple_copyCircGate (inWire := fun _ _ ↦ 0) (subG := succG) (subO := succO)
      hn hs hb fr hG hO (uConst 0) (uConst 0) (uConst 0)
  have mkSuccOff (fbase : α → ℕ) (hb : ComputableInPolyTime ea unaryUnit fbase)
      (inOff : α → ℕ) (hoff : ComputableInPolyTime ea unaryUnit inOff) :=
    let fr := uSub hk hb; let hG := polyTriple_succGate hI fr
    let hO := computableInPolyTime_succOut hI (uSub fr hs)
    polyTriple_copyCircGate (inWire := fun x j ↦ inOff x + j) (subG := succG) (subO := succO)
      hn hs hb fr hG hO (uAdd hoff (uSub hG.c2 (uConst 2)))
      (uAdd hoff (uSub hG.c3 (uConst 2))) (uAdd hoff (uSub hO (uConst 2)))
  have mkPred (fbase : α → ℕ) (hb : ComputableInPolyTime ea unaryUnit fbase)
      (inOff : α → ℕ) (hoff : ComputableInPolyTime ea unaryUnit inOff) :=
    let fr := uSub hk hb; let hG := polyTriple_predGate hI fr
    let hO := computableInPolyTime_predOut hI (uSub fr hp)
    polyTriple_copyCircGate (inWire := fun x j ↦ inOff x + j) (subG := predG) (subO := predO)
      hn hp hb fr hG hO (uAdd hoff (uSub hG.c2 (uConst 2)))
      (uAdd hoff (uSub hG.c3 (uConst 2))) (uAdd hoff (uSub hO (uConst 2)))
  have hS0 := mkSuccZero _ hbS0
  have hPS0 := mkPred _ hbPS0 _ (uAdd (uAdd hw0 hbS0) hs)
  have hSY := mkSuccOff _ hbSY _ hY
  have hPSY := mkPred _ hbPSY _ (uAdd (uAdd hw0 hbSY) hs)
  have hPX := mkPred _ hbPX _ hX
  have hSPX := mkSuccOff _ hbSPX _ (uAdd (uAdd hw0 hbPX) hp)
  have hkf := uSub hk hbFinal
  let fidx (x : α) := fk x - (98 * (fI x).dim + 3 * (fI x).succCircuit.size +
    3 * (fI x).predCircuit.size)
  have hgFinal1 : ComputableInPolyTime ea unaryUnit
      (fun x ↦ (finalGateList.getD (fidx x) (0, 0, 0)).1) :=
    (hkf.comp (uConstListGetD (finalGateList.map (·.1)))).of_eq fun x ↦ by
      dsimp only [Function.comp_apply, fidx]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
      cases finalGateList[fidx x]? <;> rfl
  have hgFinal2 : ComputableInPolyTime ea unaryUnit
      (fun x ↦ (finalGateList.getD (fidx x) (0, 0, 0)).2.1) :=
    (hkf.comp (uConstListGetD (finalGateList.map (·.2.1)))).of_eq fun x ↦ by
      dsimp only [Function.comp_apply, fidx]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
      cases finalGateList[fidx x]? <;> rfl
  have hgFinal3 : ComputableInPolyTime ea unaryUnit
      (fun x ↦ (finalGateList.getD (fidx x) (0, 0, 0)).2.2) :=
    (hkf.comp (uConstListGetD (finalGateList.map (·.2.2)))).of_eq fun x ↦ by
      dsimp only [Function.comp_apply, fidx]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
      cases finalGateList[fidx x]? <;> rfl
  have hFinal : PolyTriple ea (fun x ↦
      let g := finalGateList.getD (fk x - (98 * (fI x).dim + 3 * (fI x).succCircuit.size +
        3 * (fI x).predCircuit.size)) (0, 0, 0)
      (g.1, relocFinalWire (fI x).dim (fI x).succCircuit.size (fI x).predCircuit.size g.2.1,
        relocFinalWire (fI x).dim (fI x).succCircuit.size (fI x).predCircuit.size g.2.2)) :=
    ⟨hgFinal1, uRelocFinalWire hn hs hp hgFinal2, uRelocFinalWire hn hs hp hgFinal3⟩
  have hres :=
    PolyTriple.iteP (uLt hk (uMul (uConst 6) hn))
      (polyTriple_decOneGate hn (uConst 0) (uConst 6) hk) <|
    PolyTriple.iteP (uLt hk (uMul (uConst 12) hn))
      (polyTriple_decOneGate hn (uMul (uConst 6) hn) (uAdd hn (uConst 11))
        (uSub hk (uMul (uConst 6) hn))) <|
    PolyTriple.iteP (uLt hk hbPS0) hS0 <|
    PolyTriple.iteP (uLt hk hbSY) hPS0 <|
    PolyTriple.iteP (uLt hk hbPSY) hSY <|
    PolyTriple.iteP (uLt hk hbPX) hPSY <|
    PolyTriple.iteP (uLt hk hbSPX) hPX <|
    PolyTriple.iteP (uLt hk hbCmp) hSPX <|
    PolyTriple.iteP (uLt hk hbFinal) (polyTriple_spernerCmpGate hn hs hp (uSub hk hbCmp)) <|
      hFinal
  exact hres.of_eq fun x ↦ by
    rw [spernerGateCode_def, spernerGateCodeRaw_def]

/-! ### Polynomial-Time Computability of Integer Payoffs and `spernerBimatrixGame` -/

private lemma uWirePlayerIdxEq {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fm fS fs fw fi : α → ℕ}
    (hm : ComputableInPolyTime ea unaryUnit fm) (hS : ComputableInPolyTime ea unaryUnit fS)
    (hs : ComputableInPolyTime ea unaryUnit fs) (hw : ComputableInPolyTime ea unaryUnit fw)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (wirePlayerIdx (fm x) (fS x) (fs x) (fw x) = some (fi x))) := by
  have hB : ComputableInPolyTime ea unaryUnit (fun x ↦ spernerBlockSize (fm x) (fS x)) :=
    (uAdd (uAdd (uMul (uConst 4) hm) hS) (uConst 2)).of_eq fun x ↦
      (spernerBlockSize_def (fm x) (fS x)).symm
  have hbase := uAdd (uConst 2) (uMul hs hB)
  have h2m := uAdd (uConst 2) hm
  have h22m := uAdd (uConst 2) (uMul (uConst 2) hm)
  have hval :=
    pIteP (uLt hw h2m)
      (uAdd (uAdd hbase hm) (uSub (uSub hm (uConst 1)) (uSub hw (uConst 2)))) <|
    pIteP (uLt hw h22m)
      (uAdd (uAdd hbase (uMul (uConst 3) hm))
        (uSub (uSub hm (uConst 1)) (uSub (uSub hw (uConst 2)) hm))) <|
    uAdd (uAdd hbase (uMul (uConst 4) hm)) (uSub hw h22m)
  exact (bAndP (uLe (uConst 2) hw) (uEq hval hi)).of_eq fun x ↦ by
    rw [wirePlayerIdx_def]
    by_cases hlt2 : fw x < 2
    · have : ¬ (2 ≤ fw x) := by omega
      simp [hlt2, this]
    · have hge2 : 2 ≤ fw x := by omega
      simp only [hlt2, hge2, ↓reduceIte, true_and]
      split_ifs <;> simp

private lemma zWireConstInt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fw : α → ℕ}
    (hw : ComputableInPolyTime ea unaryUnit fw) :
    ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (wireConstInt (fw x) : ℚ)) :=
  (zIteP (uEq hw (uConst 1)) (zConst 1) (zConst 0)).of_eq fun x ↦ by
    rw [wireConstInt_def]

private lemma zScalePow {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fm : α → ℕ}
    (hm : ComputableInPolyTime ea unaryUnit fm) :
    ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (spernerScalePow (fm x) : ℚ)) :=
  (zPowTwo (uAdd hm (uConst 3))).of_eq fun x ↦ by rw [spernerScalePow_def]

private lemma zBiasLInt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fm fS fi : α → ℕ}
    (hm : ComputableInPolyTime ea unaryUnit fm) (hS : ComputableInPolyTime ea unaryUnit fS)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (biasLInt (fm x) (fS x) (fi x) : ℚ)) := by
  have hP := zScalePow hm
  have hB : ComputableInPolyTime ea unaryUnit (fun x ↦ spernerBlockSize (fm x) (fS x)) :=
    (uAdd (uAdd (uMul (uConst 4) hm) hS) (uConst 2)).of_eq fun x ↦
      (spernerBlockSize_def (fm x) (fS x)).symm
  have hoff := uMod (uSub hi (uConst 2)) hB
  have hcond := bOrP (uLt hoff hm)
    (bAndP (uLe (uMul (uConst 2) hm) hoff) (uLt hoff (uMul (uConst 3) hm)))
  have h49P := zMul (zConst 49) hP
  have hm49P := zMul (zConst (-49)) hP
  exact (zIteP (uLt hi (uConst 2)) h49P (zIteP hcond h49P hm49P)).of_eq fun x ↦ by
    rw [biasLInt_def]

private lemma zWeightLInt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fm fS fi fj : α → ℕ}
    (hm : ComputableInPolyTime ea unaryUnit fm) (hS : ComputableInPolyTime ea unaryUnit fS)
    (hi : ComputableInPolyTime ea unaryUnit fi) (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBinaryRat
      (fun x ↦ (weightLInt (fm x) (fS x) (fi x) (fj x) : ℚ)) := by
  have hP := zScalePow hm
  have hB : ComputableInPolyTime ea unaryUnit (fun x ↦ spernerBlockSize (fm x) (fS x)) :=
    (uAdd (uAdd (uMul (uConst 4) hm) hS) (uConst 2)).of_eq fun x ↦
      (spernerBlockSize_def (fm x) (fS x)).symm
  have hoff := uMod (uSub hi (uConst 2)) hB
  have hcond := bOrP (uLt hoff hm)
    (bAndP (uLe (uMul (uConst 2) hm) hoff) (uLt hoff (uMul (uConst 3) hm)))
  have h98P := zMul (zConst 98) hP
  have hm98P := zMul (zConst (-98)) hP
  exact (zIteP (bNotP (uEq hi hj)) (zConst 0)
    (zIteP (uLt hi (uConst 2)) hm98P (zIteP hcond hm98P h98P))).of_eq fun x ↦ by
      rw [weightLInt_def]

private lemma uInstM {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → EndOfTheLineInstance} (hI : ComputableInPolyTime ea encodeEndOfTheLine fI) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (fI x).dim + 5) :=
  uAdd (computableInPolyTime_eolDim hI) (uConst 5)

private lemma uInstS {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → EndOfTheLineInstance} (hI : ComputableInPolyTime ea encodeEndOfTheLine fI) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ spernerSize (fI x).dim (fI x).succCircuit.size (fI x).predCircuit.size) :=
  uSpernerSize (computableInPolyTime_eolDim hI) (computableInPolyTime_eolSuccSize hI)
    (computableInPolyTime_eolPredSize hI)

private lemma uInstB {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → EndOfTheLineInstance} (hI : ComputableInPolyTime ea encodeEndOfTheLine fI) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ spernerBlockSize ((fI x).dim + 5)
      (spernerSize (fI x).dim (fI x).succCircuit.size (fI x).predCircuit.size)) :=
  (uAdd (uAdd (uMul (uConst 4) (uInstM hI)) (uInstS hI)) (uConst 2)).of_eq fun _ ↦
    (spernerBlockSize_def _ _).symm

private lemma uInstN {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → EndOfTheLineInstance} (hI : ComputableInPolyTime ea encodeEndOfTheLine fI) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ spernerPlayerCount ((fI x).dim + 5)
      (spernerSize (fI x).dim (fI x).succCircuit.size (fI x).predCircuit.size)) :=
  (uAdd (uConst 2) (uMul (uConst 49) (uInstB hI))).of_eq fun _ ↦ (spernerPlayerCount_def _ _).symm

private lemma zBiasRInt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → EndOfTheLineInstance} {fj : α → ℕ}
    (hI : ComputableInPolyTime ea encodeEndOfTheLine fI)
    (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBinaryRat (fun x ↦
      (biasRInt ((fI x).dim + 5)
        (spernerSize (fI x).dim (fI x).succCircuit.size (fI x).predCircuit.size)
        (spernerGateCode (fI x))
        (spernerOut1 (fI x).dim (fI x).succCircuit.size (fI x).predCircuit.size)
        (spernerOut2 (fI x).dim (fI x).succCircuit.size (fI x).predCircuit.size)
        (fj x) : ℚ)) := by
  have hm := uInstM hI; have hS := uInstS hI; have hB := uInstB hI
  have hout1 := uSpernerOut1 (computableInPolyTime_eolDim hI)
    (computableInPolyTime_eolSuccSize hI) (computableInPolyTime_eolPredSize hI)
  have hout2 := uSpernerOut2 (computableInPolyTime_eolDim hI)
    (computableInPolyTime_eolSuccSize hI) (computableInPolyTime_eolPredSize hI)
  have hP := zScalePow hm; have h49P := zMul (zConst 49) hP
  have hsIdx := uDiv (uSub hj (uConst 2)) hB
  have hoff := uMod (uSub hj (uConst 2)) hB
  have ha := zOfUnary (uDiv hsIdx (uConst 7))
  have hb := zOfUnary (uMod hsIdx (uConst 7))
  have h4m := uMul (uConst 4) hm; have h4mS := uAdd h4m hS
  have hg := polyTriple_spernerGateCode hI (uSub hoff h4m)
  have hc1 := zWireConstInt hg.c2; have hc2 := zWireConstInt hg.c3
  have hGate :=
    zIteP (uEq hg.c1 (uConst 0))
      (zMul (zSub (zConst 1) (zMul (zConst 2) hc1)) h49P) <|
    zIteP (uEq hg.c1 (uConst 1))
      (zMul (zSub (zAdd (zMul (zConst 2) hc1) (zMul (zConst 2) hc2)) (zConst 3)) h49P) <|
      zMul (zSub (zAdd (zMul (zConst 2) hc1) (zMul (zConst 2) hc2)) (zConst 1)) h49P
  have hres :=
    zIteP (uEq hj (uConst 0)) (zMul (zConst 196) hP) <|
    zIteP (uEq hj (uConst 1)) (zMul (zConst 98) hP) <|
    zIteP (uEq hoff (uConst 0)) (zMul (zConst (-49)) (zAdd (zMul (zConst 2) ha) (zConst 1))) <|
    zIteP (uLt hoff hm) (zConst 0) <|
    zIteP (uLt hoff (uMul (uConst 2) hm)) (zMul (zConst (-49)) hP) <|
    zIteP (uEq hoff (uMul (uConst 2) hm))
      (zMul (zConst (-49)) (zAdd (zMul (zConst 2) hb) (zConst 1))) <|
    zIteP (uLt hoff (uMul (uConst 3) hm)) (zConst 0) <|
    zIteP (uLt hoff h4m) (zMul (zConst (-49)) hP) <|
    zIteP (uLt hoff h4mS) hGate <|
    zIteP (uEq hoff h4mS)
      (zMul (zSub (zMul (zConst 2) (zWireConstInt hout1)) (zConst 1)) h49P) <|
      zMul (zSub (zMul (zConst 2) (zWireConstInt hout2)) (zConst 1)) h49P
  exact hres.of_eq fun x ↦ by rw [biasRInt_def]

private lemma zWeightRInt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → EndOfTheLineInstance} {fj fi : α → ℕ}
    (hI : ComputableInPolyTime ea encodeEndOfTheLine fI)
    (hj : ComputableInPolyTime ea unaryUnit fj)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBinaryRat (fun x ↦
      (weightRInt ((fI x).dim + 5)
        (spernerSize (fI x).dim (fI x).succCircuit.size (fI x).predCircuit.size)
        (spernerGateCode (fI x))
        (spernerOut1 (fI x).dim (fI x).succCircuit.size (fI x).predCircuit.size)
        (spernerOut2 (fI x).dim (fI x).succCircuit.size (fI x).predCircuit.size)
        (fj x) (fi x) : ℚ)) := by
  have hm := uInstM hI; have hS := uInstS hI; have hB := uInstB hI
  have hout1 := uSpernerOut1 (computableInPolyTime_eolDim hI)
    (computableInPolyTime_eolSuccSize hI) (computableInPolyTime_eolPredSize hI)
  have hout2 := uSpernerOut2 (computableInPolyTime_eolDim hI)
    (computableInPolyTime_eolSuccSize hI) (computableInPolyTime_eolPredSize hI)
  have hP := zScalePow hm
  have h98P := zMul (zConst 98) hP; have hm98P := zMul (zConst (-98)) hP
  have hm196P := zMul (zConst (-196)) hP; have hm6P := zMul (zConst (-6)) hP
  have h4m := uMul (uConst 4) hm; have h4mS := uAdd h4m hS; have h4mS1 := uAdd h4mS (uConst 1)
  have hioff := uMod (uSub hi (uConst 2)) hB
  have hj0 := zIteP (bAndP (uLe (uConst 2) hi) (bOrP (uEq hioff h4mS) (uEq hioff h4mS1)))
    hm6P (zConst 0)
  have hj1 := zIteP (bAndP (uLe (uConst 2) hi) (uEq hioff h4mS1)) hm6P (zConst 0)
  have hsIdx := uDiv (uSub hj (uConst 2)) hB
  have hoff := uMod (uSub hj (uConst 2)) hB
  have hbase := uAdd (uConst 2) (uMul hsIdx hB)
  have hstep3 := zAdd (zAdd (zIteP (uEq hi (uAdd hbase hoff)) h98P (zConst 0))
      (zIteP (uEq hi (uSub (uAdd hbase hoff) (uConst 1))) hm196P (zConst 0)))
    (zIteP (uEq hi (uSub (uAdd (uAdd hbase hm) hoff) (uConst 1))) h98P (zConst 0))
  have hg := polyTriple_spernerGateCode hI (uSub hoff h4m)
  have hGate :=
    zIteP (uEq hg.c1 (uConst 0))
      (zIteP (uWirePlayerIdxEq hm hS hsIdx hg.c2 hi) hm98P (zConst 0)) <|
    zAdd (zIteP (uWirePlayerIdxEq hm hS hsIdx hg.c2 hi) h98P (zConst 0))
      (zIteP (uWirePlayerIdxEq hm hS hsIdx hg.c3 hi) h98P (zConst 0))
  have hres :=
    zIteP (uEq hj (uConst 0)) hj0 <|
    zIteP (uEq hj (uConst 1)) hj1 <|
    zIteP (uEq hoff (uConst 0))
      (zAdd (zIteP (uEq hi hbase) h98P (zConst 0))
        (zIteP (uEq hi (uConst 0)) (zSub (zConst 686) h98P) (zConst 0))) <|
    zIteP (uLt hoff hm) hstep3 <|
    zIteP (uLt hoff (uMul (uConst 2) hm))
      (zIteP (uEq hi (uAdd hbase (uSub hoff hm))) h98P (zConst 0)) <|
    zIteP (uEq hoff (uMul (uConst 2) hm))
      (zAdd (zIteP (uEq hi (uAdd hbase (uMul (uConst 2) hm))) h98P (zConst 0))
        (zIteP (uEq hi (uConst 1)) (zSub (zConst 686) h98P) (zConst 0))) <|
    zIteP (uLt hoff (uMul (uConst 3) hm)) hstep3 <|
    zIteP (uLt hoff h4m) (zIteP (uEq hi (uAdd hbase (uSub hoff hm))) h98P (zConst 0)) <|
    zIteP (uLt hoff h4mS) hGate <|
    zIteP (uEq hoff h4mS) (zIteP (uWirePlayerIdxEq hm hS hsIdx hout1 hi) h98P (zConst 0)) <|
      zIteP (uWirePlayerIdxEq hm hS hsIdx hout2 hi) h98P (zConst 0)
  exact hres.of_eq fun x ↦ by rw [weightRInt_def]

private lemma zPayoff1Int {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → EndOfTheLineInstance} {fr fc : α → ℕ}
    (hI : ComputableInPolyTime ea encodeEndOfTheLine fI)
    (hr : ComputableInPolyTime ea unaryUnit fr) (hc : ComputableInPolyTime ea unaryUnit fc) :
    ComputableInPolyTime ea encodeBinaryRat
      (fun x ↦ (spernerPayoff1Int (fI x) (fr x) (fc x) : ℚ)) := by
  have hm := uInstM hI; have hS := uInstS hI; have hNZ := zOfUnary (uInstN hI)
  have hP := zScalePow hm
  have hSc := zMul (zConst 98) hP
  have hHS := zMul (zMul (zConst 192) (zMul hNZ hNZ)) (zMul hP hP)
  have hi := uDiv hr (uConst 2); have hj := uDiv hc (uConst 2)
  have hres := zAdd (zIteP (uEq hi hj) (zMul hSc hHS) (zConst 0)) <|
    zIteP (uEq (uMod hr (uConst 2)) (uConst 1))
      (zAdd (zBiasLInt hm hS hi)
        (zIteP (uEq (uMod hc (uConst 2)) (uConst 1)) (zMul hNZ (zWeightLInt hm hS hi hj))
          (zConst 0)))
      (zConst 0)
  exact hres.of_eq fun x ↦ by
    rw [spernerPayoff1Int_def]; dsimp only
    rw [spernerScaleInt_def, spernerHideSeekInt_def]
    simp only [sq]

private lemma zPayoff2Int {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → EndOfTheLineInstance} {fr fc : α → ℕ}
    (hI : ComputableInPolyTime ea encodeEndOfTheLine fI)
    (hr : ComputableInPolyTime ea unaryUnit fr) (hc : ComputableInPolyTime ea unaryUnit fc) :
    ComputableInPolyTime ea encodeBinaryRat
      (fun x ↦ (spernerPayoff2Int (fI x) (fr x) (fc x) : ℚ)) := by
  have hNZ := zOfUnary (uInstN hI); have hP := zScalePow (uInstM hI)
  have hSc := zMul (zConst 98) hP
  have hHS := zMul (zMul (zConst 192) (zMul hNZ hNZ)) (zMul hP hP)
  have hi := uDiv hr (uConst 2); have hj := uDiv hc (uConst 2)
  have hres := zAdd (zIteP (uEq hi hj) (zNeg (zMul hSc hHS)) (zConst 0)) <|
    zIteP (uEq (uMod hc (uConst 2)) (uConst 1))
      (zAdd (zBiasRInt hI hj)
        (zIteP (uEq (uMod hr (uConst 2)) (uConst 1)) (zMul hNZ (zWeightRInt hI hj hi))
          (zConst 0)))
      (zConst 0)
  exact hres.of_eq fun x ↦ by
    rw [spernerPayoff2Int_def]; dsimp only
    rw [spernerScaleInt_def, spernerHideSeekInt_def]
    simp only [sq]

private lemma encodeBinaryRatList_eq_flatMap (qs : List ℚ) :
    encodeBinaryRatList qs = qs.flatMap encodeBinaryRat := by
  induction qs with
  | nil => simp
  | cons q qs ih => simp [ih]

/-- The forward reduction `I ↦ spernerBimatrixGame I` is computable in deterministic polynomial
time from `encodeEndOfTheLine` to `encodeRatBimatrixGame`. -/
theorem computableInPolyTime_spernerBimatrixGame :
    ComputableInPolyTime encodeEndOfTheLine encodeRatBimatrixGame spernerBimatrixGame := by
  let enc := encodeProdList encodeEndOfTheLine unaryUnit
  have hI0 : ComputableInPolyTime encodeEndOfTheLine encodeEndOfTheLine id := pid
  have hn0 := computableInPolyTime_eolDim hI0
  have hs0 := computableInPolyTime_eolSuccSize hI0
  have hp0 := computableInPolyTime_eolPredSize hI0
  have hN0 : ComputableInPolyTime encodeEndOfTheLine unaryUnit (fun I ↦
      spernerPlayerCount (I.dim + 5)
        (spernerSize I.dim I.succCircuit.size I.predCircuit.size)) :=
    (uAdd (uConst 2) (uMul (uConst 49)
      (uAdd (uAdd (uMul (uConst 4) (uAdd hn0 (uConst 5))) (uSpernerSize hn0 hs0 hp0))
        (uConst 2)))).of_eq fun _ ↦ by rw [spernerPlayerCount_def, spernerBlockSize_def]; rfl
  have hM0 := uMul (uConst 2) hN0
  have hD0 := uAdd (uConst 2) (uMul (uConst 2) (uMul hM0 hM0))
  have hI : ComputableInPolyTime enc encodeEndOfTheLine Prod.fst := pfst
  have hk : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hM := hI.comp hM0
  have hM1 := uSub hM (uConst 1)
  have hMM := uMul hM hM
  have hk2 := uSub hk (uConst 2)
  have hk2M := uSub hk2 hMM
  have hentryQ : ComputableInPolyTime enc encodeBinaryRat (fun p : EndOfTheLineInstance × ℕ ↦
      let M := 2 * spernerPlayerCount (p.1.dim + 5)
        (spernerSize p.1.dim p.1.succCircuit.size p.1.predCircuit.size)
      if p.2 = 0 then (((M - 1 : ℕ) : ℤ) : ℚ)
      else if p.2 = 1 then (((M - 1 : ℕ) : ℤ) : ℚ)
      else if p.2 - 2 < M * M then
        (spernerPayoff1Int p.1 ((p.2 - 2) / M) ((p.2 - 2) % M) : ℚ)
      else
        (spernerPayoff2Int p.1 ((p.2 - 2 - M * M) / M) ((p.2 - 2 - M * M) % M) : ℚ)) :=
    pIteP (uEq hk (uConst 0)) (zOfUnary hM1) <|
    pIteP (uEq hk (uConst 1)) (zOfUnary hM1) <|
    pIteP (uLt hk2 hMM) (zPayoff1Int hI (uDiv hk2 hM) (uMod hk2 hM)) <|
      zPayoff2Int hI (uDiv hk2M hM) (uMod hk2M hM)
  have hentryBits : ComputableInPolyTime enc (id : List Bool → List Bool) _ :=
    hentryQ.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hhead := (hD0.comp computableInPolyTime_encodeBinaryNat).comp
    computableInPolyTime_wrapBinaryNatBits
  have hbody := hD0.build_flatMap_bool hentryBits
  refine ((hhead.prodMk hbody).comp computableInPolyTime_list_append).of_encode_eq fun I ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [encodeRatBimatrixGame_def, encodeRatVec_eq_append, wrapBinaryNatBits_encodeBinaryNat,
    encodeBinaryRatList_eq_flatMap, List.flatMap_map]
  let M := 2 * spernerPlayerCount (I.dim + 5)
    (spernerSize I.dim I.succCircuit.size I.predCircuit.size)
  have hNpos : 0 < spernerPlayerCount (I.dim + 5)
      (spernerSize I.dim I.succCircuit.size I.predCircuit.size) := by
    rw [spernerPlayerCount_def]; omega
  have hrows : (spernerBimatrixGame I).rowsMinusOne + 1 = M := by
    rw [spernerBimatrixGame_rowsMinusOne]; dsimp only [M]; omega
  have hcols : (spernerBimatrixGame I).colsMinusOne + 1 = M := by
    rw [spernerBimatrixGame_colsMinusOne]; dsimp only [M]; omega
  have hdim : (ratBimatrixGameToRatVec (spernerBimatrixGame I)).1 = 2 + 2 * (M * M) := by
    rw [fst_ratBimatrixGameToRatVec, hrows, hcols]
  congr 1
  · rw [hdim]
  have hcast_eq : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (v : Fin d₁ → ℚ),
      (List.finRange d₁).flatMap (fun k ↦ encodeBinaryRat (v k)) =
      (List.range d₂).flatMap (fun k ↦
        if hk : k < d₂ then encodeBinaryRat (v ⟨k, hd.symm ▸ hk⟩) else []) := by
    rintro d₁ _ rfl v
    rw [List.finRange_eq_pmap_range]
    have hpmap : ∀ (l : List ℕ) (hP : ∀ a ∈ l, a < d₁),
        (l.pmap (fun a ha ↦ (⟨a, ha⟩ : Fin d₁)) hP).flatMap
          (fun k ↦ encodeBinaryRat (v k)) =
          l.flatMap (fun k ↦ if hk : k < d₁ then encodeBinaryRat (v ⟨k, hk⟩) else []) := by
      intro l hP
      induction l with
      | nil => rfl
      | cons a as ih =>
        have ha : a < d₁ := hP a (by simp)
        simp only [List.pmap_cons, List.flatMap_cons, ha, ↓reduceDIte]
        rw [ih (fun b hb ↦ hP b (by simp [hb]))]
    exact hpmap (List.range d₁) (fun _ ha ↦ List.mem_range.mp ha)
  rw [hcast_eq hdim (ratBimatrixGameToRatVec (spernerBimatrixGame I)).2]
  refine List.flatMap_congr fun k hk ↦ ?_
  have hk' : k < 2 + 2 * (M * M) := List.mem_range.mp hk
  simp only [hk', ↓reduceDIte]
  congr 1
  dsimp only [ratBimatrixGameToRatVec]
  by_cases h0 : k = 0
  · simp only [h0, ↓reduceIte, spernerBimatrixGame_rowsMinusOne, Int.cast_natCast]
  · by_cases h1 : k = 1
    · simp only [h1, Nat.one_ne_zero, ↓reduceIte, spernerBimatrixGame_colsMinusOne,
        Int.cast_natCast]
    · simp only [h0, h1, ↓reduceIte, hrows, hcols]
      dsimp only [M]
      by_cases h2 : k - 2 < 2 * spernerPlayerCount (I.dim + 5)
          (spernerSize I.dim I.succCircuit.size I.predCircuit.size) *
          (2 * spernerPlayerCount (I.dim + 5)
            (spernerSize I.dim I.succCircuit.size I.predCircuit.size))
      · simp only [h2, ↓reduceIte, ↓reduceDIte]
        rw [spernerBimatrixGame_payoff1_eq]
      · simp only [h2, ↓reduceIte, ↓reduceDIte]
        rw [spernerBimatrixGame_payoff2_eq]

/-! ### Polynomial-Time Witness Recovery `recoverEOLSolution` -/

private lemma computableInPolyTime_zeroIsEOLSolution :
    ComputableInPolyTime encodeEndOfTheLine encodeBool zeroIsEOLSolution := by
  obtain ⟨_, V, hV, hV_iff, _⟩ := endOfTheLineProblem_inTFNP
  have hdim := computableInPolyTime_eolDim (pid (ea := encodeEndOfTheLine))
  have hzv := (hdim.prodMk (pconst false)).comp computableInPolyTime_list_replicate
  refine ((pid.prodMk hzv).comp hV).of_eq fun I ↦ ?_
  dsimp only [Function.comp_apply]
  apply Bool.eq_iff_iff.mpr
  rw [hV_iff]
  change IsEndOfTheLineSolution I (List.replicate I.dim false) ↔ zeroIsEOLSolution I = true
  rw [isEndOfTheLineSolution_iff, zeroIsEOLSolution_def]
  have hv : (fun i : Fin I.dim ↦ (List.replicate I.dim false).getD i.1 false) = zeroVertex := by
    ext i; rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp only [i.2, ↓reduceIte]; rfl
  dsimp only; rw [hv]
  simp only [List.length_replicate, true_and, ne_eq, not_true_eq_false, false_and, or_false,
    Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_false_iff_not, isSome_outNeighbor?_iff,
    Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none, isSome_inNeighbor?_iff]
  change ¬((_ ∧ _) ∧ ¬(_ ∧ _)) ↔ (¬_ ∨ ¬_) ∨ (_ ∧ _)
  tauto

private lemma getD_encodeBinaryNat (m j : ℕ) :
    (encodeBinaryNat m).getD j false = m.testBit j := by
  induction j generalizing m with
  | zero =>
    by_cases hm : m = 0
    · subst hm; simp
    · rw [encodeBinaryNat_eq_cons_of_ne m hm, List.getD_cons_zero,
        Nat.testBit_eq_decide_div_mod_eq]; simp
  | succ j ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · rw [encodeBinaryNat_eq_cons_of_ne m hm, List.getD_cons_succ, ih, Nat.testBit_succ]

private lemma rat_nonneg_eq_div_natAbs (x : ℚ) (hx : 0 ≤ x) :
    x = (x.num.natAbs : ℚ) / (x.den : ℚ) := by
  have hnum : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hx)
  conv_lhs => rw [← Rat.num_div_den x, ← hnum, Int.cast_natCast]

private lemma div_step_bit_eq (NUM DEN Q sh : ℕ) (hDEN : 0 < DEN) (hQ : Q = NUM / DEN) :
    let q := Q / 2 ^ (sh + 1)
    (if (2 * q + 1) * (2 ^ sh * DEN) ≤ NUM then 2 * q + 1 else 2 * q) = Q / 2 ^ sh := by
  intro q
  have hdiv : q = (Q / 2 ^ sh) / 2 := by
    dsimp only [q]; rw [pow_succ, Nat.div_div_eq_div_mul]
  have hmod : Q / 2 ^ sh = 2 * q + (Q / 2 ^ sh) % 2 := by
    rw [hdiv]; have := Nat.div_add_mod (Q / 2 ^ sh) 2; omega
  have hiff : (2 * q + 1) * (2 ^ sh * DEN) ≤ NUM ↔ 2 * q + 1 ≤ Q / 2 ^ sh := by
    rw [hQ, Nat.le_div_iff_mul_le (Nat.two_pow_pos sh), Nat.le_div_iff_mul_le hDEN, mul_assoc]
  by_cases hle : (2 * q + 1) * (2 ^ sh * DEN) ≤ NUM
  · simp only [hle, ↓reduceIte]; have := hiff.mp hle; omega
  · simp only [hle, ↓reduceIte]; have := mt hiff.mpr hle; omega

/-- The witness recovery map `(I, w) ↦ recoverEOLSolution I w` is computable in deterministic
polynomial time. -/
theorem computableInPolyTime_recoverEOLSolution :
    ComputableInPolyTime
      (encodeProdList encodeEndOfTheLine (encodeProdList encodeRatVec encodeRatVec))
      (id : List Bool → List Bool)
      (fun p ↦ recoverEOLSolution p.1 p.2) := by
  let enc := encodeProdList encodeEndOfTheLine (encodeProdList encodeRatVec encodeRatVec)
  let enc0 := (id : List Bool → List Bool)
  have hI : ComputableInPolyTime enc encodeEndOfTheLine Prod.fst := pfst
  have hw1 : ComputableInPolyTime enc encodeRatVec (fun p ↦ p.2.1) := psnd.comp pfst
  have hdim : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.dim) :=
    computableInPolyTime_eolDim hI
  have hx0 : ComputableInPolyTime enc encodeBinaryRat
      (fun p ↦ if h0 : 0 < p.2.1.1 then p.2.1.2 ⟨0, h0⟩ else 0) :=
    (hw1.prodMk (uConst 0)).comp computableInPolyTime_ratVec_entry
  have hx1 : ComputableInPolyTime enc encodeBinaryRat
      (fun p ↦ if h1 : 1 < p.2.1.1 then p.2.1.2 ⟨1, h1⟩ else 0) :=
    (hw1.prodMk (uConst 1)).comp computableInPolyTime_ratVec_entry
  have hneg0 := computableInPolyTime_rat_isNeg hx0
  have hneg1 := computableInPolyTime_rat_isNeg hx1
  have hn0 := computableInPolyTime_rat_numAbsBits hx0
  have hd0 := computableInPolyTime_rat_denBits hx0
  have hn1 := computableInPolyTime_rat_numAbsBits hx1
  have hd1 := computableInPolyTime_rat_denBits hx1
  have hpos0 := ((pconst (ea := enc) [true]).prodMk hn0).comp computableInPolyTime_leBinaryNatBits
  have hpos1 := ((pconst (ea := enc) [true]).prodMk hn1).comp computableInPolyTime_leBinaryNatBits
  have hvalid := (hneg0.not.and hneg1.not).and (hpos0.or hpos1)
  have hfallback := (hI.comp computableInPolyTime_zeroIsEOLSolution).or hvalid.not
  have hA := (hn1.prodMk hd0).comp computableInPolyTime_mulBinaryNatBits
  have hB := (((hn0.prodMk hd1).comp computableInPolyTime_mulBinaryNatBits).prodMk hA).comp
    computableInPolyTime_addBinaryNatBits
  have hpow9 := ((uAdd hdim (uConst 9)).prodMk (uConst 1)).comp
    computableInPolyTime_encodeBinaryPowTwoMul
  have hcoef := (hpow9.prodMk (pconst (ea := enc) (encodeBinaryNat 14))).comp
    computableInPolyTime_subBinaryNatBits
  have hNUM := (((hcoef.prodMk hA).comp computableInPolyTime_mulBinaryNatBits).prodMk hB).comp
    computableInPolyTime_addBinaryNatBits
  have hDEN := ((pconst (ea := enc) (encodeBinaryNat 256)).prodMk hB).comp
    computableInPolyTime_mulBinaryNatBits
  let encS := encodeProdList (encodeProdList enc unaryUnit) enc0
  have hsh : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.1.1.dim - q.1.2) :=
    uSub ((pfst.comp pfst).comp hdim) (pfst.comp psnd)
  have hshDen := (((hsh.prodMk (pconst false)).comp computableInPolyTime_list_replicate).prodMk
    ((pfst.comp pfst).comp hDEN)).comp computableInPolyTime_list_append
  have hstTrue := ((pconst (ea := encS) (eb := encodeBool) true).prodMk psnd).comp
    computableInPolyTime_list_cons
  have hstFalse := ((pconst (ea := encS) (eb := encodeBool) false).prodMk psnd).comp
    computableInPolyTime_list_cons
  have hcmp := (((hstTrue.prodMk hshDen).comp computableInPolyTime_mulBinaryNatBits).prodMk
    ((pfst.comp pfst).comp hNUM)).comp computableInPolyTime_leBinaryNatBits
  let step := fun q : ((EndOfTheLineInstance × (RatVec × RatVec)) × ℕ) × List Bool ↦
    let p := q.1.1; let k := q.1.2; let st := q.2
    let x0 := if h0 : 0 < p.2.1.1 then p.2.1.2 ⟨0, h0⟩ else 0
    let x1 := if h1 : 1 < p.2.1.1 then p.2.1.2 ⟨1, h1⟩ else 0
    let A := mulBinaryNatBits (encodeBinaryNat x1.num.natAbs) (encodeBinaryNat x0.den)
    let B := addBinaryNatBits
      (mulBinaryNatBits (encodeBinaryNat x0.num.natAbs) (encodeBinaryNat x1.den)) A
    let NUM := addBinaryNatBits (mulBinaryNatBits
      (subBinaryNatBits (encodeBinaryNat (2 ^ (p.1.dim + 9) * 1)) (encodeBinaryNat 14)) A) B
    let DEN := mulBinaryNatBits (encodeBinaryNat 256) B
    if leBinaryNatBits (mulBinaryNatBits (true :: st)
        (List.replicate (p.1.dim - k) false ++ DEN)) NUM then
      true :: st
    else false :: st
  have hstep : ComputableInPolyTime encS enc0 step :=
    (ComputableInPolyTime.ite hcmp hstTrue hstFalse).of_eq fun _ ↦ rfl
  have hite_len : ∀ (b : Bool) (l : List Bool),
      (if b = true then true :: l else false :: l).length = l.length + 1 :=
    fun b l ↦ by cases b <;> simp
  have hlen_step : ∀ p j, (iterUnary step (fun _ ↦ []) p j).length = j := fun p j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterUnary_succ]; dsimp only [step]; rw [hite_len, ih]
  have hbound := uAdd hdim (uConst 1)
  have hquotBits : ComputableInPolyTime enc enc0
      (fun p ↦ iterUnary step (fun _ ↦ []) p (p.1.dim + 1)) :=
    hbound.iterate_unary (pconst []) hstep (Polynomial.X + Polynomial.C 1) fun p j hj ↦ by
      rw [hlen_step p j]
      have hdim_le : p.1.dim ≤ (enc p).length := by
        have h1 := dim_le_length_encodeEndOfTheLine p.1
        have h2 : (encodeEndOfTheLine p.1).length ≤ (enc p).length := by
          simp [enc]
        omega
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
  have hqSub1 := (hquotBits.prodMk (pconst (ea := enc) [true])).comp
    computableInPolyTime_subBinaryNatBits
  have hbitsOut := hdim.build_bool_list
    (((pfst.comp hqSub1).prodMk psnd).comp computableInPolyTime_list_getD)
  have hzeroOut := (hdim.prodMk (pconst false)).comp computableInPolyTime_list_replicate
  refine (ComputableInPolyTime.ite hfallback hzeroOut hbitsOut).of_eq fun ⟨I, w⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [recoverEOLSolution_def]
  set x0 := if h0 : 0 < w.1.1 then w.1.2 ⟨0, h0⟩ else 0
  set x1 := if h1 : 1 < w.1.1 then w.1.2 ⟨1, h1⟩ else 0
  have hval_eq : ((!decide (x0 < 0) && !decide (x1 < 0)) &&
      (leBinaryNatBits [true] (encodeBinaryNat x0.num.natAbs) ||
        leBinaryNatBits [true] (encodeBinaryNat x1.num.natAbs))) =
      (decide (0 ≤ x0) && decide (0 ≤ x1) && decide (0 < x0 + x1)) := by
    have h1bits : ([true] : List Bool) = encodeBinaryNat 1 := by
      rw [encodeBinaryNat_eq_cons_of_ne 1 (by decide)]; simp [encodeBinaryNat_def]
    rw [leBinaryNatBits_eq_decide, leBinaryNatBits_eq_decide, h1bits,
      decodeBinaryBits_encodeBinaryNat, decodeBinaryBits_encodeBinaryNat,
      decodeBinaryBits_encodeBinaryNat]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hpos⟩
      refine ⟨⟨hx0, hx1⟩, ?_⟩
      rcases hpos with h | h
      · have : x0 ≠ 0 := fun hz ↦ by simp [hz] at h
        linarith [lt_of_le_of_ne hx0 this.symm]
      · have : x1 ≠ 0 := fun hz ↦ by simp [hz] at h
        linarith [lt_of_le_of_ne hx1 this.symm]
    · rintro ⟨⟨hx0, hx1⟩, hsum⟩
      refine ⟨⟨hx0, hx1⟩, ?_⟩
      by_cases h0 : x0 = 0
      · right; have h1 : x1 ≠ 0 := by linarith
        have : x1.num ≠ 0 := fun hn ↦ h1 (Rat.num_eq_zero.mp hn)
        omega
      · left; have : x0.num ≠ 0 := fun hn ↦ h0 (Rat.num_eq_zero.mp hn)
        omega
  let c1 := zeroIsEOLSolution I || !(!decide (x0 < 0) && !decide (x1 < 0) &&
    (leBinaryNatBits [true] (encodeBinaryNat x0.num.natAbs) ||
      leBinaryNatBits [true] (encodeBinaryNat x1.num.natAbs)))
  let c2 := zeroIsEOLSolution I ||
    !(decide (0 ≤ x0) && decide (0 ≤ x1) && decide (0 < x0 + x1))
  have hcond_eq : c1 = c2 := by dsimp only [c1, c2]; rw [hval_eq]
  change (if c1 = true then _ else _) = (if c2 = true then _ else _)
  by_cases hfb : c2 = true
  · simp only [hcond_eq, hfb, ↓reduceIte]
  · simp only [hcond_eq, hfb, Bool.false_eq_true, ↓reduceIte]
    have hcond : (0 ≤ x0 ∧ 0 ≤ x1) ∧ 0 < x0 + x1 := by
      dsimp only [c2] at hfb
      cases hz : zeroIsEOLSolution I with
      | true => simp [hz] at hfb
      | false => simpa [hz] using hfb
    obtain ⟨⟨hx0, hx1⟩, hsum⟩ := hcond
    let n0 := x0.num.natAbs; let d0 := x0.den
    let n1 := x1.num.natAbs; let d1 := x1.den
    let A := n1 * d0; let B := n0 * d1 + n1 * d0
    have hd0_pos : 0 < d0 := x0.den_pos
    have hd1_pos : 0 < d1 := x1.den_pos
    have hx0_eq : x0 = (n0 : ℚ) / (d0 : ℚ) := rat_nonneg_eq_div_natAbs x0 hx0
    have hx1_eq : x1 = (n1 : ℚ) / (d1 : ℚ) := rat_nonneg_eq_div_natAbs x1 hx1
    have hB_pos : 0 < B := by
      by_contra h0
      have hn0z : n0 = 0 := by
        have : n0 * d1 = 0 := by omega
        exact (Nat.mul_eq_zero.mp this).resolve_right hd1_pos.ne'
      have hn1z : n1 = 0 := by
        have : n1 * d0 = 0 := by omega
        exact (Nat.mul_eq_zero.mp this).resolve_right hd0_pos.ne'
      rw [hx0_eq, hx1_eq, hn0z, hn1z] at hsum; norm_num at hsum
    have hA_le_B : A ≤ B := by omega
    let NUM := (2 ^ (I.dim + 9) - 14) * A + B
    let DEN := 256 * B
    have hDEN_pos : 0 < DEN := by omega
    have h14_le : 14 ≤ 2 ^ (I.dim + 9) := by
      have : 2 ^ 9 ≤ 2 ^ (I.dim + 9) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hu0_eq : (2 ^ (I.dim + 5) : ℚ) *
        ((1 - 7 * spernerStepH (I.dim + 5)) * (x1 / (x0 + x1)) +
          1 / 2 * spernerStepH (I.dim + 5)) = (NUM : ℚ) / ((16 * B : ℕ) : ℚ) := by
      have hp0_eq : x1 / (x0 + x1) = (A : ℚ) / (B : ℚ) := by
        rw [hx0_eq, hx1_eq]
        have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB_pos.ne'
        have hd0q : (d0 : ℚ) ≠ 0 := by exact_mod_cast hd0_pos.ne'
        have hd1q : (d1 : ℚ) ≠ 0 := by exact_mod_cast hd1_pos.ne'
        have hsum_ne : (n0 : ℚ) / (d0 : ℚ) + (n1 : ℚ) / (d1 : ℚ) ≠ 0 := by
          rw [← hx0_eq, ← hx1_eq]; exact hsum.ne'
        dsimp only [A, B]; push_cast
        field_simp [hd0q, hd1q, hsum_ne, hBq]
      have hstep : (2 ^ (I.dim + 5) : ℚ) * spernerStepH (I.dim + 5) = 1 / 8 := by
        rw [spernerStepH_def, spernerScalePow_def]; push_cast
        have h2p : (2 : ℚ) ^ (I.dim + 5 + 3) = (2 : ℚ) ^ (I.dim + 5) * 8 := by
          rw [pow_add]; norm_num
        rw [h2p]; field_simp
      have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB_pos.ne'
      have hNUMq : (NUM : ℚ) = ((2 : ℚ) ^ (I.dim + 9) - 14) * (A : ℚ) + (B : ℚ) := by
        dsimp only [NUM]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h14_le]; push_cast; rfl
      have hpow9 : (2 : ℚ) ^ (I.dim + 9) = 16 * (2 : ℚ) ^ (I.dim + 5) := by
        rw [show I.dim + 9 = (I.dim + 5) + 4 by omega, pow_add]; norm_num; ring
      let P : ℚ := (2 : ℚ) ^ (I.dim + 5)
      let H : ℚ := spernerStepH (I.dim + 5)
      have hlin : P * ((1 - 7 * H) * ((A : ℚ) / (B : ℚ)) + 1 / 2 * H) =
          (P - 7 * (P * H)) * ((A : ℚ) / (B : ℚ)) + 1 / 2 * (P * H) := by ring
      rw [hp0_eq, hlin, hstep, hNUMq, hpow9]; push_cast; field_simp [hBq]; ring
    have hfl_eq : Int.toNat ⌊(NUM : ℚ) / ((16 * B : ℕ) : ℚ)⌋ = NUM / (16 * B) := by
      have hfl : ⌊(NUM : ℚ) / ((16 * B : ℕ) : ℚ)⌋ = ((NUM / (16 * B) : ℕ) : ℤ) := by
        rw [Int.floor_eq_iff, Int.cast_natCast]
        have hpos : (0 : ℚ) < ((16 * B : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 16 * B)
        have hdmq : ((16 * B : ℕ) : ℚ) * ((NUM / (16 * B) : ℕ) : ℚ) +
            ((NUM % (16 * B) : ℕ) : ℚ) = (NUM : ℚ) := by
          exact_mod_cast Nat.div_add_mod NUM (16 * B)
        have hmltq : ((NUM % (16 * B) : ℕ) : ℚ) < ((16 * B : ℕ) : ℚ) := by
          exact_mod_cast Nat.mod_lt NUM (by omega : 0 < 16 * B)
        have hmnn : (0 : ℚ) ≤ ((NUM % (16 * B) : ℕ) : ℚ) := by positivity
        constructor
        · rw [le_div_iff₀ hpos]; linarith
        · rw [div_lt_iff₀ hpos]; linarith
      rw [hfl]; rfl
    have hQ_eq : Int.toNat ⌊(2 ^ (I.dim + 5) : ℚ) *
        ((1 - 7 * spernerStepH (I.dim + 5)) * (x1 / (x0 + x1)) +
          1 / 2 * spernerStepH (I.dim + 5))⌋ / 16 = NUM / DEN := by
      rw [hu0_eq, hfl_eq, Nat.div_div_eq_div_mul]; dsimp only [DEN]
      rw [show 16 * B * 16 = 256 * B by ring]
    let Q := NUM / DEN
    have hQ_lt : Q < 2 ^ (I.dim + 1) := by
      rw [Nat.div_lt_iff_lt_mul hDEN_pos]
      have hpow : 2 ^ (I.dim + 9) = 2 ^ (I.dim + 1) * 256 := by
        rw [show I.dim + 9 = (I.dim + 1) + 8 by omega, pow_add]; norm_num
      have h1 : (2 ^ (I.dim + 9) - 14) * A ≤ (2 ^ (I.dim + 9) - 14) * B :=
        Nat.mul_le_mul_left _ hA_le_B
      have h2 : (2 ^ (I.dim + 9) - 14) * B + B < 2 ^ (I.dim + 9) * B := by
        have : 2 ^ (I.dim + 9) * B = (2 ^ (I.dim + 9) - 14) * B + 14 * B := by
          rw [← Nat.add_mul, Nat.sub_add_cancel h14_le]
        omega
      dsimp only [NUM, DEN]
      rw [show 2 ^ (I.dim + 1) * (256 * B) = 2 ^ (I.dim + 9) * B by rw [hpow]; ring]; omega
    have hinv : ∀ k ≤ I.dim + 1,
        decodeBinaryBits (iterUnary step (fun _ ↦ []) (I, w) k) = Q / 2 ^ (I.dim + 1 - k) := by
      intro k hk
      induction k with
      | zero =>
        rw [iterUnary_zero, Nat.sub_zero,
          show ([] : List Bool) = encodeBinaryNat 0 by simp [encodeBinaryNat_def],
          decodeBinaryBits_encodeBinaryNat]
        exact (Nat.div_eq_of_lt hQ_lt).symm
      | succ k ih =>
        rw [iterUnary_succ]; dsimp only [step]
        have hih := ih (by omega)
        have hsh_eq : I.dim + 1 - k = (I.dim - k) + 1 := by omega
        have hsh2 : I.dim + 1 - (k + 1) = I.dim - k := by omega
        generalize iterUnary step (fun _ ↦ []) (I, w) k = st at hih ⊢
        simp only [mul_one, addBinaryNatBits_encodeBinaryNat,
          subBinaryNatBits_encodeBinaryNat, leBinaryNatBits_eq_decide,
          mulBinaryNatBits_eq_encodeBinaryNat, decodeBinaryBits_encodeBinaryNat,
          decodeBinaryBits_append, decodeBinaryBits_replicate_false, List.length_replicate,
          zero_add, decodeBinaryBits_cons, Bool.cond_true]
        rw [hih, hsh_eq, hsh2]
        have hNUM_def : (2 ^ (I.dim + 9) - 14) * (x1.num.natAbs * x0.den) +
            (x0.num.natAbs * x1.den + x1.num.natAbs * x0.den) = NUM := rfl
        have hDEN_def : 256 * (x0.num.natAbs * x1.den + x1.num.natAbs * x0.den) = DEN := rfl
        rw [hNUM_def, hDEN_def,
          show (1 + 2 * (Q / 2 ^ (I.dim - k + 1))) = 2 * (Q / 2 ^ (I.dim - k + 1)) + 1 by omega]
        have hstep_eq := div_step_bit_eq NUM DEN Q (I.dim - k) hDEN_pos rfl
        dsimp only at hstep_eq
        by_cases hle : (2 * (Q / 2 ^ (I.dim - k + 1)) + 1) * (2 ^ (I.dim - k) * DEN) ≤ NUM
        · simp only [hle, decide_true, ↓reduceIte] at hstep_eq ⊢
          rw [decodeBinaryBits_cons, Bool.cond_true, hih, hsh_eq]; omega
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte] at hstep_eq ⊢
          rw [decodeBinaryBits_cons, Bool.cond_false, zero_add, hih, hsh_eq]; exact hstep_eq
    have hfinal := hinv (I.dim + 1) le_rfl
    simp only [Nat.sub_self, pow_zero, Nat.div_one] at hfinal
    have h1dec : decodeBinaryBits [true] = 1 := by
      rw [show ([true] : List Bool) = encodeBinaryNat 1 by
        rw [encodeBinaryNat_eq_cons_of_ne 1 (by decide)]; simp [encodeBinaryNat_def],
        decodeBinaryBits_encodeBinaryNat]
    rw [subBinaryNatBits_eq_encodeBinaryNat, hfinal, h1dec, hQ_eq]
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
    rw [getD_encodeBinaryNat, natToBits_def]; rfl

/-! ### Unconditional Proof of Bimatrix Nash PPAD-Hardness -/

/-- **Daskalakis–Goldberg–Papadimitriou (2009) / Chen–Deng–Teng (2009)**:
computing a rational mixed-strategy Nash equilibrium of a two-player bimatrix game is PPAD-hard. -/
theorem dgp_cdt_bimatrixNash_isPPADHard_proved :
    IsPPADHard encodeRatBimatrixGame (encodeProdList encodeRatVec encodeRatVec)
      bimatrixNashProblem :=
  ⟨spernerBimatrixGame, fun p ↦ recoverEOLSolution p.1 p.2,
    computableInPolyTime_spernerBimatrixGame,
    computableInPolyTime_recoverEOLSolution,
    isEndOfTheLineSolution_recoverEOLSolution⟩

end PaperLib.Optimization.GameTheory.BimatrixPPAD

end
