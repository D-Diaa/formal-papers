/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Complexity
public import Cslib.Computability.Circuit.Composition
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Circuit.Encoding.Combinators
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Radical.Basic

import CslibFrontier.Computability.Circuit.Encoding.Check
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-Free Straight-Line Programs, Arithmetic Circuit Complexity, and Polynomial Radicals

This module formalizes constant-free arithmetic straight-line programs (`ConstFreeSLP`, `IntSLP`,
`UnivariateSLP`) over the signature `{1, +, -, ×}`, their canonical binary encodings and total
polynomial-time decoders, polynomial-time SLP constructors for binary integers and Chebyshev
polynomials, general arithmetic circuit node complexity $L(f)$, univariate polynomial multiplication
complexity $M(m)$, unique-factorization radicals of univariate and multivariate integer polynomials,
and the published Factor and Radical Conjectures in algebraic complexity theory.

## Main definitions

* `PaperLib.Computability.ConstFreeOp`, `PaperLib.Computability.constFreeSignature`,
  `PaperLib.Computability.constFreeInterpretation`: the constant-free ring basis `{1, +, -, ×}`.
* `PaperLib.Computability.ConstFreeSLP`, `PaperLib.Computability.IntSLP`,
  `PaperLib.Computability.UnivariateSLP`: constant-free straight-line programs.
* `PaperLib.Computability.encConstFreeOp`, `PaperLib.Computability.encConstFreeSLP`,
  `PaperLib.Computability.encIntSLP`, `PaperLib.Computability.encUnivariateSLP`,
  `PaperLib.Computability.constFreeSLPDecoder`: binary encodings and total polynomial-time decoders.
* `PaperLib.Computability.natConstSLP`, `PaperLib.Computability.intConstSLP`,
  `PaperLib.Computability.chebyshevSLP`, `PaperLib.Computability.chebyshevMulSLP`: polynomial-time
  SLP constructors for binary integers and Chebyshev polynomials $T_k$ and $T_{pq}$.
* `PaperLib.Computability.univariateSLPComplexity`, `PaperLib.Computability.arithCircuitSize`,
  `PaperLib.Computability.polyMulComplexity`: minimal SLP size $\tau(f)$, arithmetic circuit node
  complexity $L(f)$, and univariate degree-$m$ polynomial multiplication complexity $M(m)$.
* `PaperLib.Computability.intPolyRadical`, `PaperLib.Computability.intMvPolyRadical`: squarefree
  radical $\mathrm{rad}(f)$ over $\mathbb{Z}[X]$ and $\mathbb{Z}[X_1,\dots,X_n]$.
* `PaperLib.Computability.FactorConjecture`, `PaperLib.Computability.RadicalConjecture`: canonical
  open-conjecture `Prop` definitions in algebraic complexity theory.

## Main results

* `PaperLib.Computability.natAbs_intSLPVal_le`: every integer SLP of gate count $s$ computes an
  integer of magnitude at most $2^{2^s}$.
* `PaperLib.Computability.size_chebyshevSLP`, `PaperLib.Computability.size_chebyshevMulSLP`: $T_k$
  has an SLP of size $3k + 1$ and $T_{pq}$ has an SLP of size $3(p + q) + 2$.
* `PaperLib.Computability.univariate_radical_bound_of_radicalConjecture`: the multivariate Radical
  Conjecture implies $L(\mathrm{rad}(f)) \le \mathrm{poly}(L(f))$ for nonzero $f \in \mathbb{Z}[X]$.

## References

* P. Bürgisser (2000), *Completeness and Reduction in Algebraic Complexity Theory*, Algorithms and
  Computation in Mathematics, vol. 7, Springer, Conjecture 8.3, `doi:10.1007/978-3-662-04179-6`.
* E. Allender, P. Bürgisser, J. Kjeldgaard-Pedersen, and P. B. Miltersen (2009), *On the complexity
  of numerical analysis*, SIAM Journal on Computing 38(5):1987–2006, `doi:10.1137/070697926`.
* D. Perrucci and J. Sabia (2007), *Real roots of univariate polynomials and straight line
  programs*, Journal of Discrete Algorithms 5(3):471–478, Lemma 1, `doi:10.1016/j.jda.2006.07.001`.
* P. Dutta, N. Saxena, and A. Sinhababu (2022), *Discovering the roots: Uniform closure results for
  algebraic classes under factoring*, Journal of the ACM 69(3), Article 18, Conjecture 1,
  `doi:10.1145/3524060`.
-/

public section

namespace PaperLib.Computability

open Cslib.Circuits Turing.MultiTapeTM

/-! ### Constant-free straight-line program basis and semantics -/

/-- Operations of a constant-free arithmetic straight-line program: constant `1`, addition,
subtraction, and multiplication. -/
inductive ConstFreeOp : Type
  /-- The constant `1`. -/
  | one
  /-- Binary addition. -/
  | add
  /-- Binary subtraction. -/
  | sub
  /-- Binary multiplication. -/
  | mul
  deriving DecidableEq, Repr

/-- Arity of a constant-free operation: `0` for `.one`, and `2` for `.add`, `.sub`, `.mul`. -/
abbrev ConstFreeOp.arity : ConstFreeOp → ℕ
  | .one => 0
  | .add | .sub | .mul => 2

/-- Equivalence between `ConstFreeOp` and `Bool × Bool`. -/
@[expose] def ConstFreeOp.equivBoolProd : ConstFreeOp ≃ Bool × Bool where
  toFun
    | .one => (false, false)
    | .add => (false, true)
    | .sub => (true, false)
    | .mul => (true, true)
  invFun
    | (false, false) => .one
    | (false, true) => .add
    | (true, false) => .sub
    | (true, true) => .mul
  left_inv op := by cases op <;> rfl
  right_inv p := by rcases p with ⟨_ | _, _ | _⟩ <;> rfl

instance instFintypeConstFreeOp : Fintype ConstFreeOp :=
  Fintype.ofEquiv (Bool × Bool) ConstFreeOp.equivBoolProd.symm

/-- Circuit signature for constant-free straight-line programs. -/
abbrev constFreeSignature : Signature where
  Op := ConstFreeOp
  Arity := ConstFreeOp.arity

/-- Standard ring interpretation of `constFreeSignature` over any ring `R`. -/
@[expose] def constFreeInterpretation (R : Type*) [Ring R] :
    Interpretation constFreeSignature R
  | .one, _ => 1
  | .add, x => x ⟨0, by decide⟩ + x ⟨1, by decide⟩
  | .sub, x => x ⟨0, by decide⟩ - x ⟨1, by decide⟩
  | .mul, x => x ⟨0, by decide⟩ * x ⟨1, by decide⟩

/-- `constFreeInterpretation` maps `.one` to `1`. -/
@[simp]
theorem constFreeInterpretation_one (R : Type*) [Ring R]
    (x : Fin (constFreeSignature.Arity .one) → R) :
    constFreeInterpretation R .one x = 1 := rfl

/-- `constFreeInterpretation` maps `.add` to the sum of its two wire inputs. -/
@[simp]
theorem constFreeInterpretation_add (R : Type*) [Ring R]
    (x : Fin (constFreeSignature.Arity .add) → R) :
    constFreeInterpretation R .add x = x ⟨0, by decide⟩ + x ⟨1, by decide⟩ := rfl

/-- `constFreeInterpretation` maps `.sub` to the difference of its two wire inputs. -/
@[simp]
theorem constFreeInterpretation_sub (R : Type*) [Ring R]
    (x : Fin (constFreeSignature.Arity .sub) → R) :
    constFreeInterpretation R .sub x = x ⟨0, by decide⟩ - x ⟨1, by decide⟩ := rfl

/-- `constFreeInterpretation` maps `.mul` to the product of its two wire inputs. -/
@[simp]
theorem constFreeInterpretation_mul (R : Type*) [Ring R]
    (x : Fin (constFreeSignature.Arity .mul) → R) :
    constFreeInterpretation R .mul x = x ⟨0, by decide⟩ * x ⟨1, by decide⟩ := rfl

/-- A single-output constant-free straight-line program on `n` input variables. -/
abbrev ConstFreeSLP (n : ℕ) : Type := Circuit constFreeSignature n 1

/-- A variable-free straight-line program computing an integer. -/
abbrev IntSLP : Type := ConstFreeSLP 0

/-- A constant-free straight-line program in one variable computing an integer polynomial. -/
abbrev UnivariateSLP : Type := ConstFreeSLP 1

/-- Evaluate a `ConstFreeSLP n` on inputs `x : Fin n → R` in any ring `R`. -/
@[expose] def evalConstFreeSLP {n : ℕ} (P : ConstFreeSLP n) {R : Type*} [Ring R]
    (x : Fin n → R) : R :=
  P.eval (constFreeInterpretation R) x 0

/-- The integer computed by a variable-free straight-line program `P : IntSLP`. -/
@[expose] def intSLPVal (P : IntSLP) : ℤ :=
  evalConstFreeSLP P Fin.elim0

/-- The univariate integer polynomial computed by `P : UnivariateSLP`. -/
@[expose] noncomputable def univariateSLPPoly (P : UnivariateSLP) : Polynomial ℤ :=
  evalConstFreeSLP P (fun _ ↦ Polynomial.X)

/-- Ring homomorphisms commute with `evalConstFreeSLP`. -/
theorem map_evalConstFreeSLP {n : ℕ} (P : ConstFreeSLP n) {R S : Type*} [Ring R] [Ring S]
    (φ : R →+* S) (x : Fin n → R) :
    φ (evalConstFreeSLP P x) = evalConstFreeSLP P (φ ∘ x) := by
  let hom : Homomorphism (constFreeInterpretation R) (constFreeInterpretation S) :=
    ⟨φ, fun op args ↦ by cases op <;> simp [constFreeInterpretation]⟩
  simpa [evalConstFreeSLP, hom, Function.comp_def] using congrFun (P.map_eval hom x) 0

/-- Evaluating the formal polynomial `univariateSLPPoly P` at `r` agrees with evaluating `P`
directly at `r` in any commutative ring `R`. -/
theorem aeval_univariateSLPPoly (P : UnivariateSLP) {R : Type*} [CommRing R] (r : R) :
    Polynomial.aeval r (univariateSLPPoly P) = evalConstFreeSLP P (fun _ ↦ r) := by
  rw [Polynomial.aeval_def]
  have h := map_evalConstFreeSLP P (Polynomial.eval₂RingHom (algebraMap ℤ R) r)
    (fun _ ↦ (Polynomial.X : Polynomial ℤ))
  simpa [univariateSLPPoly, Function.comp_def] using h

private lemma natAbs_trace_le_two_pow_two_pow :
    ∀ {k : ℕ} (prog : Program constFreeSignature 0 k) (w : Wire 0 k),
      (prog.trace (constFreeInterpretation ℤ) Fin.elim0 w).natAbs ≤ 2 ^ (2 ^ k)
  | 0, .empty, .input i => i.elim0
  | 0, .empty, .gate j => j.elim0
  | k + 1, .gate prog line, w => by
    have hpow_le : 2 ^ (2 ^ k) ≤ 2 ^ (2 ^ (k + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
    have htwo_mul : 2 * 2 ^ (2 ^ k) ≤ 2 ^ (2 ^ (k + 1)) := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      calc 2 * 2 ^ (2 ^ k) = 2 ^ (2 ^ k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ 2 ^ (2 ^ k + 2 ^ k) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 ^ (2 ^ (k + 1)) := by rw [Nat.pow_succ, Nat.mul_two]
    cases w using Wire.lastCases with
    | castSucc w' =>
      rw [Program.trace_gate_castSucc]
      exact (natAbs_trace_le_two_pow_two_pow prog w').trans hpow_le
    | last =>
      change ((prog.gate line).eval (constFreeInterpretation ℤ) Fin.elim0
        (Fin.last k)).natAbs ≤ 2 ^ (2 ^ (k + 1))
      rw [Program.eval_gate_last, Line.eval]
      rcases line with ⟨op, wires⟩
      have harg (i : Fin (constFreeSignature.Arity op)) :=
        natAbs_trace_le_two_pow_two_pow prog (wires i)
      cases op with
      | one => simp [Nat.one_le_two_pow]
      | add =>
        exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add (harg ⟨0, by decide⟩)
          (harg ⟨1, by decide⟩)).trans (by rw [← Nat.two_mul]; exact htwo_mul))
      | sub =>
        exact (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add (harg ⟨0, by decide⟩)
          (harg ⟨1, by decide⟩)).trans (by rw [← Nat.two_mul]; exact htwo_mul))
      | mul =>
        exact (Int.natAbs_mul _ _).le.trans ((Nat.mul_le_mul (harg ⟨0, by decide⟩)
          (harg ⟨1, by decide⟩)).trans (by rw [← Nat.pow_add, Nat.pow_succ, Nat.mul_two]))

/-- Every variable-free SLP `P : IntSLP` computes an integer whose absolute value is at most
`2 ^ (2 ^ P.size)`. -/
theorem natAbs_intSLPVal_le (P : IntSLP) : (intSLPVal P).natAbs ≤ 2 ^ (2 ^ P.size) :=
  natAbs_trace_le_two_pow_two_pow P.program (P.outputs 0)

/-! ### Binary encodings and total polynomial-time decoders -/

/-- Binary encoding of `ConstFreeOp` via `ConstFreeOp.equivBoolProd` and
`encPair encBool encBool`. -/
@[expose] def encConstFreeOp : ConstFreeOp ↪ List Bool :=
  ConstFreeOp.equivBoolProd.toEmbedding.trans (encPair encBool encBool)

/-- Total polynomial-time decoder for `encConstFreeOp`. -/
def constFreeOpDecoder : Decoder encConstFreeOp :=
  (Decoder.bool.pair Decoder.bool).map ConstFreeOp.equivBoolProd.symm ConstFreeOp.equivBoolProd
    (fun op ↦ ConstFreeOp.equivBoolProd.symm_apply_apply op)
    (fun p ↦ by simp [encConstFreeOp])

/-- Binary encoding of `ConstFreeSLP n` via `Circuit.code` and `Circuit.encCode encConstFreeOp`. -/
@[expose] def encConstFreeSLP (n : ℕ) : ConstFreeSLP n ↪ List Bool :=
  (⟨Circuit.code, Circuit.code_injective⟩ : ConstFreeSLP n ↪ _).trans
    (Circuit.encCode encConstFreeOp)

/-- Binary encoding of `IntSLP`. -/
abbrev encIntSLP : IntSLP ↪ List Bool := encConstFreeSLP 0

/-- Binary encoding of `UnivariateSLP`. -/
abbrev encUnivariateSLP : UnivariateSLP ↪ List Bool := encConstFreeSLP 1

/-- The 1-gate `ConstFreeSLP n` computing the constant `1`. -/
@[expose] def oneConstFreeSLP (n : ℕ) : ConstFreeSLP n :=
  Circuit.oneGate (σ := constFreeSignature) ConstFreeOp.one Fin.elim0

private def validConstFreeCode (n : ℕ) (raw : List (ConstFreeOp × List ℕ) × List ℕ) : Bool :=
  Cslib.Circuits.codeCheck constFreeSignature n raw.1 &&
    (!raw.2.isEmpty && raw.2.tail.isEmpty) &&
    raw.2.all (· < n + raw.1.length)

private lemma isSome_ofCode_iff_validConstFreeCode (n : ℕ)
    (raw : List (ConstFreeOp × List ℕ) × List ℕ) :
    (Circuit.ofCode (σ := constFreeSignature) n 1 raw).isSome ↔
      validConstFreeCode n raw = true := by
  have hlen1 : (!raw.2.isEmpty && raw.2.tail.isEmpty) = true ↔ raw.2.length = 1 := by
    rcases raw.2 with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp
  rw [Circuit.isSome_ofCode_iff, validConstFreeCode, Bool.and_eq_true, Bool.and_eq_true,
    Cslib.Circuits.codeCheck_eq_true_iff, hlen1, List.all_eq_true]
  simp only [decide_eq_true_eq, and_assoc]

/-- Total polynomial-time decoder for `encConstFreeSLP n`, falling back to `oneConstFreeSLP n` on
malformed bit strings. -/
def constFreeSLPDecoder (n : ℕ) : Decoder (encConstFreeSLP n) :=
  let rawDec : Decoder (Circuit.encCode encConstFreeOp) :=
    (constFreeOpDecoder.pair Decoder.nat.list).list.pair Decoder.nat.list
  { decode := fun w ↦ (Circuit.ofCode n 1 (rawDec.decode w)).getD (oneConstFreeSLP n)
    decode_enc := fun c ↦ by
      change (Circuit.ofCode n 1 (rawDec.decode (Circuit.encCode encConstFreeOp c.code))).getD
        (oneConstFreeSLP n) = c
      rw [rawDec.decode_enc, Circuit.ofCode_code, Option.getD_some]
    computable := by
      open ComputableInPolyTime in
      have hraw := rawDec.computableInPolyTime
      have hgates := hraw.fst'; have houts := hraw.snd'
      have hchk1 := Cslib.Circuits.computableInPolyTime_codeCheck (σ := constFreeSignature)
        (eOp := encConstFreeOp) (of_finite _) (const n) hgates
      have hchk2 : ComputableInPolyTime
          (fun w ↦ !(rawDec.decode w).2.isEmpty && (rawDec.decode w).2.tail.isEmpty)
          encBits encBool := by fun_prop
      have hbound : ComputableInPolyTime
          (fun p : List Bool × ℕ ↦ decide (p.2 < n + (rawDec.decode p.1).1.length))
          (encPair encBits encNat) encBool :=
        binary_lt' (snd encBits encNat) (unary_to_binary.comp (unary_add' (const n)
          ((length_list (Circuit.encGate encConstFreeOp)).comp (hgates.comp (fst encBits encNat)))))
      have hvalid : ComputableInPolyTime (fun w ↦ validConstFreeCode n (rawDec.decode w))
          encBits encBool := bool_and' (bool_and' hchk1 hchk2) (allWithInput houts hbound)
      refine ((hvalid.ite' hraw (const (oneConstFreeSLP n).code)).of_enc_eq fun w ↦
        congrArg (Circuit.encCode encConstFreeOp) ?_).exists_degree
      rcases h : Circuit.ofCode (σ := constFreeSignature) n 1 (rawDec.decode w) with _ | c
      · have hv : validConstFreeCode n (rawDec.decode w) = false :=
          Bool.eq_false_iff.mpr fun ht ↦ by
            have := (isSome_ofCode_iff_validConstFreeCode n (rawDec.decode w)).mpr ht
            simp [h] at this
        simp [h, hv]
      · simp [h, (isSome_ofCode_iff_validConstFreeCode n (rawDec.decode w)).mp (by simp [h]),
          Circuit.code_of_ofCode_eq_some h] }

/-- Total polynomial-time decoder for `encIntSLP`. -/
def intSLPDecoder : Decoder encIntSLP := constFreeSLPDecoder 0

/-- Total polynomial-time decoder for `encUnivariateSLP`. -/
def univariateSLPDecoder : Decoder encUnivariateSLP := constFreeSLPDecoder 1

/-! ### Algebraic combinators and polynomial-time SLP constructors -/

/-- The 0-gate univariate SLP computing the variable `X`. -/
@[expose] def varUnivariateSLP : UnivariateSLP :=
  Circuit.wiring constFreeSignature _root_.id

/-- Pointwise addition of two `ConstFreeSLP n` programs. -/
@[expose] def addConstFreeSLP {n : ℕ} (P Q : ConstFreeSLP n) : ConstFreeSLP n :=
  (Circuit.oneGate (σ := constFreeSignature) ConstFreeOp.add _root_.id).comp (P.append Q)

/-- Pointwise subtraction of two `ConstFreeSLP n` programs. -/
@[expose] def subConstFreeSLP {n : ℕ} (P Q : ConstFreeSLP n) : ConstFreeSLP n :=
  (Circuit.oneGate (σ := constFreeSignature) ConstFreeOp.sub _root_.id).comp (P.append Q)

/-- Pointwise multiplication of two `ConstFreeSLP n` programs. -/
@[expose] def mulConstFreeSLP {n : ℕ} (P Q : ConstFreeSLP n) : ConstFreeSLP n :=
  (Circuit.oneGate (σ := constFreeSignature) ConstFreeOp.mul _root_.id).comp (P.append Q)

/-- Squaring a `ConstFreeSLP n` program using a single shared-wire multiplication gate. -/
@[expose] def sqConstFreeSLP {n : ℕ} (P : ConstFreeSLP n) : ConstFreeSLP n :=
  (Circuit.oneGate (σ := constFreeSignature) ConstFreeOp.mul (fun _ ↦ (0 : Fin 1))).comp P

/-- A 3-gate `ConstFreeSLP n` computing `0 = 1 - 1`. -/
@[expose] def zeroConstFreeSLP (n : ℕ) : ConstFreeSLP n :=
  (Circuit.oneGate (σ := constFreeSignature) ConstFreeOp.sub (fun _ ↦ (0 : Fin 1))).comp
    (oneConstFreeSLP n)

/-- Sequential composition `F ∘ G` of two univariate straight-line programs. -/
@[expose] def compUnivariateSLP (F G : UnivariateSLP) : UnivariateSLP :=
  F.comp G

/-- `oneConstFreeSLP n` has gate count `1`. -/
@[simp]
theorem size_oneConstFreeSLP (n : ℕ) : (oneConstFreeSLP n).size = 1 := rfl

/-- `zeroConstFreeSLP n` has gate count `2`. -/
@[simp]
theorem size_zeroConstFreeSLP (n : ℕ) : (zeroConstFreeSLP n).size = 2 := rfl

/-- `varUnivariateSLP` has gate count `0`. -/
@[simp]
theorem size_varUnivariateSLP : varUnivariateSLP.size = 0 := rfl

/-- `addConstFreeSLP P Q` has gate count `P.size + Q.size + 1`. -/
@[simp]
theorem size_addConstFreeSLP {n : ℕ} (P Q : ConstFreeSLP n) :
    (addConstFreeSLP P Q).size = P.size + Q.size + 1 := rfl

/-- `subConstFreeSLP P Q` has gate count `P.size + Q.size + 1`. -/
@[simp]
theorem size_subConstFreeSLP {n : ℕ} (P Q : ConstFreeSLP n) :
    (subConstFreeSLP P Q).size = P.size + Q.size + 1 := rfl

/-- `mulConstFreeSLP P Q` has gate count `P.size + Q.size + 1`. -/
@[simp]
theorem size_mulConstFreeSLP {n : ℕ} (P Q : ConstFreeSLP n) :
    (mulConstFreeSLP P Q).size = P.size + Q.size + 1 := rfl

/-- `sqConstFreeSLP P` has gate count `P.size + 1`. -/
@[simp]
theorem size_sqConstFreeSLP {n : ℕ} (P : ConstFreeSLP n) :
    (sqConstFreeSLP P).size = P.size + 1 := rfl

/-- `compUnivariateSLP F G` has gate count `G.size + F.size`. -/
@[simp]
theorem size_compUnivariateSLP (F G : UnivariateSLP) :
    (compUnivariateSLP F G).size = G.size + F.size := rfl

/-- `oneConstFreeSLP n` evaluates to `1`. -/
@[simp]
theorem eval_oneConstFreeSLP (n : ℕ) {R : Type*} [Ring R] (x : Fin n → R) :
    evalConstFreeSLP (oneConstFreeSLP n) x = 1 := rfl

/-- `zeroConstFreeSLP n` evaluates to `0`. -/
@[simp]
theorem eval_zeroConstFreeSLP (n : ℕ) {R : Type*} [Ring R] (x : Fin n → R) :
    evalConstFreeSLP (zeroConstFreeSLP n) x = 0 := by
  rw [evalConstFreeSLP, zeroConstFreeSLP, Circuit.eval_comp, Circuit.eval_oneGate]
  exact sub_self (evalConstFreeSLP (oneConstFreeSLP n) x)

/-- `varUnivariateSLP` evaluates to its single input `x 0`. -/
@[simp]
theorem eval_varUnivariateSLP {R : Type*} [Ring R] (x : Fin 1 → R) :
    evalConstFreeSLP varUnivariateSLP x = x 0 := rfl

/-- `addConstFreeSLP P Q` evaluates to `evalConstFreeSLP P x + evalConstFreeSLP Q x`. -/
@[simp]
theorem eval_addConstFreeSLP {n : ℕ} (P Q : ConstFreeSLP n) {R : Type*} [Ring R]
    (x : Fin n → R) :
    evalConstFreeSLP (addConstFreeSLP P Q) x = evalConstFreeSLP P x + evalConstFreeSLP Q x := by
  rw [evalConstFreeSLP, addConstFreeSLP, Circuit.eval_comp, Circuit.eval_oneGate,
    Circuit.eval_append]; rfl

/-- `subConstFreeSLP P Q` evaluates to `evalConstFreeSLP P x - evalConstFreeSLP Q x`. -/
@[simp]
theorem eval_subConstFreeSLP {n : ℕ} (P Q : ConstFreeSLP n) {R : Type*} [Ring R]
    (x : Fin n → R) :
    evalConstFreeSLP (subConstFreeSLP P Q) x = evalConstFreeSLP P x - evalConstFreeSLP Q x := by
  rw [evalConstFreeSLP, subConstFreeSLP, Circuit.eval_comp, Circuit.eval_oneGate,
    Circuit.eval_append]; rfl

/-- `mulConstFreeSLP P Q` evaluates to `evalConstFreeSLP P x * evalConstFreeSLP Q x`. -/
@[simp]
theorem eval_mulConstFreeSLP {n : ℕ} (P Q : ConstFreeSLP n) {R : Type*} [Ring R]
    (x : Fin n → R) :
    evalConstFreeSLP (mulConstFreeSLP P Q) x = evalConstFreeSLP P x * evalConstFreeSLP Q x := by
  rw [evalConstFreeSLP, mulConstFreeSLP, Circuit.eval_comp, Circuit.eval_oneGate,
    Circuit.eval_append]; rfl

/-- `sqConstFreeSLP P` evaluates to `(evalConstFreeSLP P x) ^ 2`. -/
@[simp]
theorem eval_sqConstFreeSLP {n : ℕ} (P : ConstFreeSLP n) {R : Type*} [Ring R] (x : Fin n → R) :
    evalConstFreeSLP (sqConstFreeSLP P) x = evalConstFreeSLP P x ^ 2 := by
  rw [evalConstFreeSLP, sqConstFreeSLP, Circuit.eval_comp, Circuit.eval_oneGate, sq]; rfl

/-- `oneConstFreeSLP 0` computes integer `1`. -/
@[simp]
theorem intSLPVal_oneConstFreeSLP : intSLPVal (oneConstFreeSLP 0) = 1 := rfl

/-- `zeroConstFreeSLP 0` computes integer `0`. -/
@[simp]
theorem intSLPVal_zeroConstFreeSLP : intSLPVal (zeroConstFreeSLP 0) = 0 :=
  eval_zeroConstFreeSLP 0 Fin.elim0

/-- `addConstFreeSLP` on `IntSLP` adds integer values. -/
@[simp]
theorem intSLPVal_addConstFreeSLP (P Q : IntSLP) :
    intSLPVal (addConstFreeSLP P Q) = intSLPVal P + intSLPVal Q :=
  eval_addConstFreeSLP P Q Fin.elim0

/-- `subConstFreeSLP` on `IntSLP` subtracts integer values. -/
@[simp]
theorem intSLPVal_subConstFreeSLP (P Q : IntSLP) :
    intSLPVal (subConstFreeSLP P Q) = intSLPVal P - intSLPVal Q :=
  eval_subConstFreeSLP P Q Fin.elim0

/-- `mulConstFreeSLP` on `IntSLP` multiplies integer values. -/
@[simp]
theorem intSLPVal_mulConstFreeSLP (P Q : IntSLP) :
    intSLPVal (mulConstFreeSLP P Q) = intSLPVal P * intSLPVal Q :=
  eval_mulConstFreeSLP P Q Fin.elim0

/-- `oneConstFreeSLP 1` computes polynomial `1`. -/
@[simp]
theorem univariateSLPPoly_oneConstFreeSLP : univariateSLPPoly (oneConstFreeSLP 1) = 1 := rfl

/-- `zeroConstFreeSLP 1` computes polynomial `0`. -/
@[simp]
theorem univariateSLPPoly_zeroConstFreeSLP : univariateSLPPoly (zeroConstFreeSLP 1) = 0 :=
  eval_zeroConstFreeSLP 1 _

/-- `varUnivariateSLP` computes polynomial `Polynomial.X`. -/
@[simp]
theorem univariateSLPPoly_varUnivariateSLP : univariateSLPPoly varUnivariateSLP = Polynomial.X :=
  rfl

/-- `addConstFreeSLP` on `UnivariateSLP` adds formal polynomials. -/
@[simp]
theorem univariateSLPPoly_addConstFreeSLP (P Q : UnivariateSLP) :
    univariateSLPPoly (addConstFreeSLP P Q) = univariateSLPPoly P + univariateSLPPoly Q :=
  eval_addConstFreeSLP P Q _

/-- `subConstFreeSLP` on `UnivariateSLP` subtracts formal polynomials. -/
@[simp]
theorem univariateSLPPoly_subConstFreeSLP (P Q : UnivariateSLP) :
    univariateSLPPoly (subConstFreeSLP P Q) = univariateSLPPoly P - univariateSLPPoly Q :=
  eval_subConstFreeSLP P Q _

/-- `mulConstFreeSLP` on `UnivariateSLP` multiplies formal polynomials. -/
@[simp]
theorem univariateSLPPoly_mulConstFreeSLP (P Q : UnivariateSLP) :
    univariateSLPPoly (mulConstFreeSLP P Q) = univariateSLPPoly P * univariateSLPPoly Q :=
  eval_mulConstFreeSLP P Q _

/-- `sqConstFreeSLP` on `UnivariateSLP` squares formal polynomials. -/
@[simp]
theorem univariateSLPPoly_sqConstFreeSLP (P : UnivariateSLP) :
    univariateSLPPoly (sqConstFreeSLP P) = univariateSLPPoly P ^ 2 :=
  eval_sqConstFreeSLP P _

/-- `compUnivariateSLP F G` computes `(univariateSLPPoly F).comp (univariateSLPPoly G)`. -/
@[simp]
theorem univariateSLPPoly_compUnivariateSLP (F G : UnivariateSLP) :
    univariateSLPPoly (compUnivariateSLP F G) =
      (univariateSLPPoly F).comp (univariateSLPPoly G) := by
  let compHom : Polynomial ℤ →+* Polynomial ℤ :=
    { toFun := fun p ↦ p.comp (univariateSLPPoly G)
      map_one' := by simp, map_mul' := by simp, map_zero' := by simp, map_add' := by simp }
  have hmap := map_evalConstFreeSLP F compHom (fun _ ↦ Polynomial.X)
  change (univariateSLPPoly F).comp (univariateSLPPoly G) =
    evalConstFreeSLP F (fun _ ↦ Polynomial.X.comp (univariateSLPPoly G)) at hmap
  simp only [Polynomial.X_comp] at hmap
  rw [hmap, compUnivariateSLP, univariateSLPPoly, evalConstFreeSLP, Circuit.eval_comp]
  congr 1; funext i; fin_cases i; rfl

private theorem computableInPolyTime_encConstFreeSLP_code (n : ℕ) :
    ComputableInPolyTime (fun P : ConstFreeSLP n ↦ P.code)
      (encConstFreeSLP n) (Circuit.encCode encConstFreeOp) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem computableInPolyTime_binOpConstFreeSLP (n : ℕ)
    (G : Circuit constFreeSignature 2 1)
    (f : ConstFreeSLP n → ConstFreeSLP n → ConstFreeSLP n)
    (hf : ∀ P Q, f P Q = G.comp (P.append Q)) :
    ComputableInPolyTime (fun p : ConstFreeSLP n × ConstFreeSLP n ↦ f p.1 p.2)
      (encPair (encConstFreeSLP n) (encConstFreeSLP n)) (encConstFreeSLP n) := by
  open ComputableInPolyTime in
  have hc1 := (computableInPolyTime_encConstFreeSLP_code n).comp
    (fst (encConstFreeSLP n) (encConstFreeSLP n))
  have hc2 := (computableInPolyTime_encConstFreeSLP_code n).comp
    (snd (encConstFreeSLP n) (encConstFreeSLP n))
  have happ := Circuit.computableInPolyTime_appendCode (const n) hc1 hc2
  have hcomp := Circuit.computableInPolyTime_compCode (const n) (const G.code) happ
  refine hcomp.of_enc_eq fun p ↦ congrArg (Circuit.encCode encConstFreeOp) ?_
  change (f p.1 p.2).code = _
  rw [hf, Circuit.code_comp, Circuit.code_append]; rfl

/-- `addConstFreeSLP` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_addConstFreeSLP (n : ℕ) :
    ComputableInPolyTime (fun p : ConstFreeSLP n × ConstFreeSLP n ↦ addConstFreeSLP p.1 p.2)
      (encPair (encConstFreeSLP n) (encConstFreeSLP n)) (encConstFreeSLP n) :=
  computableInPolyTime_binOpConstFreeSLP n (Circuit.oneGate .add _root_.id) addConstFreeSLP
    fun _ _ ↦ rfl

/-- `subConstFreeSLP` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_subConstFreeSLP (n : ℕ) :
    ComputableInPolyTime (fun p : ConstFreeSLP n × ConstFreeSLP n ↦ subConstFreeSLP p.1 p.2)
      (encPair (encConstFreeSLP n) (encConstFreeSLP n)) (encConstFreeSLP n) :=
  computableInPolyTime_binOpConstFreeSLP n (Circuit.oneGate .sub _root_.id) subConstFreeSLP
    fun _ _ ↦ rfl

/-- `mulConstFreeSLP` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_mulConstFreeSLP (n : ℕ) :
    ComputableInPolyTime (fun p : ConstFreeSLP n × ConstFreeSLP n ↦ mulConstFreeSLP p.1 p.2)
      (encPair (encConstFreeSLP n) (encConstFreeSLP n)) (encConstFreeSLP n) :=
  computableInPolyTime_binOpConstFreeSLP n (Circuit.oneGate .mul _root_.id) mulConstFreeSLP
    fun _ _ ↦ rfl

/-- `sqConstFreeSLP` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_sqConstFreeSLP (n : ℕ) :
    ComputableInPolyTime (sqConstFreeSLP (n := n))
      (encConstFreeSLP n) (encConstFreeSLP n) := by
  open ComputableInPolyTime in
  have hc := computableInPolyTime_encConstFreeSLP_code n
  have hcomp := Circuit.computableInPolyTime_compCode (const n)
    (const (Circuit.oneGate (σ := constFreeSignature) ConstFreeOp.mul
      (fun _ ↦ (0 : Fin 1))).code) hc
  refine hcomp.of_enc_eq fun P ↦ congrArg (Circuit.encCode encConstFreeOp) ?_
  change (sqConstFreeSLP P).code = _
  rw [sqConstFreeSLP, Circuit.code_comp]

/-- `compUnivariateSLP` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_compUnivariateSLP :
    ComputableInPolyTime (fun p : UnivariateSLP × UnivariateSLP ↦ compUnivariateSLP p.1 p.2)
      (encPair encUnivariateSLP encUnivariateSLP) encUnivariateSLP := by
  open ComputableInPolyTime in
  have hc1 := (computableInPolyTime_encConstFreeSLP_code 1).comp
    (fst encUnivariateSLP encUnivariateSLP)
  have hc2 := (computableInPolyTime_encConstFreeSLP_code 1).comp
    (snd encUnivariateSLP encUnivariateSLP)
  have hcomp := Circuit.computableInPolyTime_compCode (const 1) hc1 hc2
  refine hcomp.of_enc_eq fun p ↦ congrArg (Circuit.encCode encConstFreeOp) ?_
  change (compUnivariateSLP p.1 p.2).code = _
  rw [compUnivariateSLP, Circuit.code_comp]
  rfl

/-! ### Binary expansion SLPs for natural numbers and integers -/

private def natPairInit (n : ℕ) : Circuit constFreeSignature n 2 :=
  (oneConstFreeSLP n).append (zeroConstFreeSLP n)

private def natBit0Step : Circuit constFreeSignature 2 2 where
  size := 1
  program := Program.empty.gate ⟨ConstFreeOp.add, fun _ ↦ .input 1⟩
  outputs := ![.input 0, .gate (Fin.last 0)]

private def natBit1Step : Circuit constFreeSignature 2 2 where
  size := 2
  program := (Program.empty.gate ⟨ConstFreeOp.add, fun _ ↦ .input 1⟩).gate
    ⟨ConstFreeOp.add, ![.gate (Fin.last 0), .input 0]⟩
  outputs := ![.input 0, .gate (Fin.last 1)]

private def natBitStep (b : Bool) : Circuit constFreeSignature 2 2 :=
  if b then natBit1Step else natBit0Step

private def natBitsCircuit (n : ℕ) (bits : List Bool) : Circuit constFreeSignature n 2 :=
  bits.foldl (fun c b ↦ (natBitStep b).comp c) (natPairInit n)

/-- Construct a constant-free SLP on `n` variables of gate count $O(\log m)$ computing `(m : R)`
via Horner binary expansion along `(encNat m).reverse`. -/
def natConstSLP (n : ℕ) (m : ℕ) : ConstFreeSLP n :=
  (natBitsCircuit n (encNat m).reverse).comapOutputs (fun _ ↦ 1)

private lemma size_natBitsCircuit_le (n : ℕ) (bits : List Bool) :
    (natBitsCircuit n bits).size ≤ 3 + 2 * bits.length := by
  induction bits using List.reverseRecOn with
  | nil => change 1 + (1 + 1) ≤ 3 + 2 * 0; decide
  | append_singleton bits b ih =>
    simp only [natBitsCircuit, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Circuit.size_comp, List.length_append, List.length_singleton]
    have hstep : (natBitStep b).size ≤ 2 := by cases b <;> decide
    change (natBitsCircuit n bits).size + (natBitStep b).size ≤ _; omega

/-- `natConstSLP n m` uses at most `3 + 2 * m.size` gates. -/
theorem size_natConstSLP_le (n m : ℕ) :
    (natConstSLP n m).size ≤ 3 + 2 * m.size := by
  simpa [natConstSLP, Circuit.comapOutputs_size, Nat.size_eq_bits_len] using
    size_natBitsCircuit_le n (encNat m).reverse

private lemma eval_natBitsCircuit (n : ℕ) (bits : List Bool) {R : Type*} [Ring R]
    (x : Fin n → R) :
    (natBitsCircuit n bits).eval (constFreeInterpretation R) x =
      ![1, ((bits.foldl (fun acc b ↦ 2 * acc + b.toNat) 0 : ℕ) : R)] := by
  induction bits using List.reverseRecOn with
  | nil =>
    funext j; rw [natBitsCircuit, List.foldl_nil, natPairInit, Circuit.eval_append]
    fin_cases j
    · exact (Fin.append_left _ _ (0 : Fin 1)).trans (eval_oneConstFreeSLP n x)
    · exact (Fin.append_right _ _ (0 : Fin 1)).trans
        ((eval_zeroConstFreeSLP n x).trans (Nat.cast_zero (R := R)).symm)
  | append_singleton bits b ih =>
    simp only [natBitsCircuit, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Circuit.eval_comp]
    change (natBitStep b).eval (constFreeInterpretation R)
      ((natBitsCircuit n bits).eval (constFreeInterpretation R) x) = _
    rw [ih]
    set v := bits.foldl (fun acc b ↦ 2 * acc + b.toNat) 0
    funext j; cases b <;> fin_cases j
    · rfl
    · change (v : R) + (v : R) = ((2 * v + 0 : ℕ) : R); rw [Nat.add_zero, two_mul, Nat.cast_add]
    · rfl
    · change ((v : R) + (v : R)) + 1 = ((2 * v + 1 : ℕ) : R)
      rw [two_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]

/-- `natConstSLP n m` evaluates to `(m : R)` in every ring `R`. -/
@[simp]
theorem eval_natConstSLP (n m : ℕ) {R : Type*} [Ring R] (x : Fin n → R) :
    evalConstFreeSLP (natConstSLP n m) x = (m : R) := by
  have hval : ((encNat m).reverse.foldl (fun acc b ↦ 2 * acc + b.toNat) 0) = m := by
    simpa [encNat_apply, Cslib.BitString.binaryValue] using
      Cslib.BitString.binaryValue_reverse_bits m
  have h1 := congrFun (eval_natBitsCircuit n (encNat m).reverse x) 1
  simp only [natConstSLP, evalConstFreeSLP, Circuit.eval_comapOutputs, Function.comp_apply]
  rw [h1, hval]; rfl

private lemma encCode_length_le_of_gates (n : ℕ)
    (raw : List (ConstFreeOp × List ℕ) × List ℕ) (hout : raw.2.length ≤ 3)
    (harity : ∀ g ∈ raw.1, g.2.length ≤ 2) (hwires : ∀ g ∈ raw.1, ∀ w ∈ g.2, w < n + raw.1.length)
    (houtw : ∀ w ∈ raw.2, w < n + raw.1.length) :
    (Circuit.encCode encConstFreeOp raw).length ≤
      (raw.1.length + 4) * (16 * (n + raw.1.length + 1) + 20) := by
  have hbit (w : ℕ) (hw : w < n + raw.1.length) : (encNat w).length ≤ n + raw.1.length := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact (Nat.size_le_self w).trans hw.le
  have hop (op : ConstFreeOp) : (encConstFreeOp op).length ≤ 4 := by cases op <;> decide
  have hlist_bd {α : Type} (e : α ↪ List Bool) (K : ℕ) :
      ∀ l : List α, (∀ x ∈ l, (e x).length ≤ K) → (encList e l).length ≤ l.length * (2 * K + 1) :=
    fun l hl ↦ by
      induction l with
      | nil => simp
      | cons x xs ih =>
        have hx := hl x (by simp); have hxs := ih (fun u hu ↦ hl u (by simp [hu]))
        rw [length_encList] at hxs ⊢
        simp only [List.map_cons, List.sum_cons, List.length_cons] at hxs ⊢; nlinarith
  have hlist_nat (l : List ℕ) (hl : ∀ w ∈ l, w < n + raw.1.length) :
      (encList encNat l).length ≤ l.length * (2 * (n + raw.1.length) + 1) :=
    hlist_bd encNat (n + raw.1.length) l fun w hw ↦ hbit w (hl w hw)
  have hgate (g : ConstFreeOp × List ℕ) (hg : g ∈ raw.1) :
      (Circuit.encGate encConstFreeOp g).length ≤ 4 * (n + raw.1.length) + 11 := by
    rw [Circuit.encGate, length_encPair]
    have hl := (hlist_nat g.2 (hwires g hg)).trans (Nat.mul_le_mul_right _ (harity g hg))
    have ho := hop g.1; omega
  have hlist1 : (encList (Circuit.encGate encConstFreeOp) raw.1).length ≤
      raw.1.length * (8 * (n + raw.1.length) + 23) := by
    have hh := hlist_bd (Circuit.encGate encConstFreeOp) (4 * (n + raw.1.length) + 11) raw.1 hgate
    nlinarith
  have hlist2 : (encList encNat raw.2).length ≤ 6 * (n + raw.1.length) + 3 := by
    have hl := (hlist_nat raw.2 houtw).trans (Nat.mul_le_mul_right _ hout); nlinarith
  rw [Circuit.encCode, length_encPair]; nlinarith

/-- Quadratic bit-length bound for the encoded wire-list code of a constant-free circuit with at
most `3` outputs. -/
theorem encCode_circuit_length_le {n m : ℕ} (hm : m ≤ 3)
    (c : Circuit constFreeSignature n m) :
    (Circuit.encCode encConstFreeOp c.code).length ≤
      (c.size + 4) * (16 * (n + c.size + 1) + 20) := by
  have hvalid := (Circuit.isSome_ofCode_iff (σ := constFreeSignature) (n := n) (m := m)
    (code := c.code)).mp (by simp)
  have hlen : c.code.1.length = c.size := Circuit.length_code_fst c
  rw [← hlen]
  refine encCode_length_le_of_gates n c.code (by rw [hvalid.2.1]; exact hm) ?_ ?_ hvalid.2.2
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    rw [(hvalid.1.getElem j hj).1]; cases c.code.1[j].1 <;> decide
  · intro g hg w hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    have hw' := (hvalid.1.getElem j hj).2 w hw; omega

/-- Quadratic bit-length bound for the binary encoding `encConstFreeSLP n P`. -/
theorem length_encConstFreeSLP_le {n : ℕ} (P : ConstFreeSLP n) :
    (encConstFreeSLP n P).length ≤ (P.size + 4) * (16 * (n + P.size + 1) + 20) :=
  encCode_circuit_length_le (by decide : 1 ≤ 3) P

/-- `natConstSLP n` is computable in polynomial time on binary-encoded naturals. -/
@[fun_prop]
theorem computableInPolyTime_natConstSLP (n : ℕ) :
    ComputableInPolyTime (natConstSLP n) encNat (encConstFreeSLP n) := by
  open ComputableInPolyTime in
  let stepRaw (c : List (ConstFreeOp × List ℕ) × List ℕ) (b : Bool) :=
    Circuit.compCode n (natBitStep b).code c
  have hbits : ComputableInPolyTime (fun m : ℕ ↦ (encNat m).reverse) encNat encBits :=
    bitsReverse.comp natBits
  have hstep : ComputableInPolyTime
      (fun p : (List (ConstFreeOp × List ℕ) × List ℕ) × Bool ↦ stepRaw p.1 p.2)
      (encPair (Circuit.encCode encConstFreeOp) encBool)
      (Circuit.encCode encConstFreeOp) := by
    have hbitCode : ComputableInPolyTime (fun b : Bool ↦ (natBitStep b).code)
        encBool (Circuit.encCode encConstFreeOp) := of_finite _
    exact Circuit.computableInPolyTime_compCode (const n)
      (hbitCode.comp (snd _ _)) (fst _ _)
  have hfold_eq (bits : List Bool) :
      bits.foldl stepRaw (natPairInit n).code = (natBitsCircuit n bits).code := by
    induction bits using List.reverseRecOn with
    | nil => rfl
    | append_singleton bits b ih =>
      simp [natBitsCircuit, stepRaw, ih, Circuit.code_comp]
  have hfold : ComputableInPolyTime
      (fun m : ℕ ↦ ((encNat m).reverse).foldl stepRaw (natPairInit n).code)
      encNat (Circuit.encCode encConstFreeOp) := by
    refine foldl' hbits (const (natPairInit n).code) hstep
      (B := fun m ↦ (2 * (encNat m).length + 7) * (16 * (n + 2 * (encNat m).length + 4) + 20))
      ?_ ?_
    · exact (((PolyBounded.const 2).mul .self).add (.const 7)).mul
        (((PolyBounded.const 16).mul ((PolyBounded.const n).add
          (((PolyBounded.const 2).mul .self).add (.const 4)))).add (.const 20))
    · intro m i hi
      rw [hfold_eq]
      have hsize := size_natBitsCircuit_le n ((encNat m).reverse.take i)
      have htake : ((encNat m).reverse.take i).length ≤ (encNat m).length := by
        simp
      have hlen := encCode_circuit_length_le (by decide : 2 ≤ 3)
        (natBitsCircuit n ((encNat m).reverse.take i))
      nlinarith
  have hproj : ComputableInPolyTime
      (fun raw : List (ConstFreeOp × List ℕ) × List ℕ ↦ (raw.1, [raw.2.getD 1 0]))
      (Circuit.encCode encConstFreeOp) (Circuit.encCode encConstFreeOp) :=
    (fst _ _).prod (((listGetD_binary 0 (snd _ _) (const 1)).cons' (const [])))
  refine (hproj.comp hfold).of_enc_eq fun m ↦ congrArg (Circuit.encCode encConstFreeOp) ?_
  rw [Function.comp_apply, hfold_eq]
  simp [natConstSLP, Circuit.code, List.getD_eq_getElem?_getD]

/-- Construct a constant-free SLP on `n` variables computing any signed integer `z : ℤ`. -/
def intConstSLP (n : ℕ) (z : ℤ) : ConstFreeSLP n :=
  if z < 0 then subConstFreeSLP (zeroConstFreeSLP n) (natConstSLP n z.natAbs)
  else natConstSLP n z.natAbs

/-- `intConstSLP n z` uses at most `7 + 2 * z.natAbs.size` gates. -/
theorem size_intConstSLP_le (n : ℕ) (z : ℤ) :
    (intConstSLP n z).size ≤ 7 + 2 * z.natAbs.size := by
  unfold intConstSLP
  have hnat := size_natConstSLP_le n z.natAbs
  split_ifs
  · change ((1 + 1) + (natConstSLP n z.natAbs).size) + 1 ≤ 7 + 2 * z.natAbs.size
    omega
  · omega

/-- `intConstSLP n z` evaluates to `(z : R)` in every ring `R`. -/
@[simp]
theorem eval_intConstSLP (n : ℕ) (z : ℤ) {R : Type*} [Ring R] (x : Fin n → R) :
    evalConstFreeSLP (intConstSLP n z) x = (z : R) := by
  unfold intConstSLP
  split_ifs with hz
  · have hneg : -(z.natAbs : ℤ) = z := by omega
    rw [eval_subConstFreeSLP, eval_zeroConstFreeSLP, eval_natConstSLP, zero_sub, ← Int.cast_natCast,
      ← Int.cast_neg, hneg]
  · have hnonneg : (z.natAbs : ℤ) = z := by omega
    rw [eval_natConstSLP, ← Int.cast_natCast, hnonneg]

/-- `intConstSLP n` is computable in polynomial time on binary signed integers. -/
@[fun_prop]
theorem computableInPolyTime_intConstSLP (n : ℕ) :
    ComputableInPolyTime (intConstSLP n) encIntBin (encConstFreeSLP n) := by
  open ComputableInPolyTime in
  have hpos := (computableInPolyTime_natConstSLP n).comp intBin_natAbs
  have hneg := (computableInPolyTime_subConstFreeSLP n).comp
    ((const (zeroConstFreeSLP n)).prod hpos)
  refine (intBin_isNeg.ite' hneg hpos).of_enc_eq fun z ↦ ?_
  unfold intConstSLP
  by_cases hz : z < 0 <;> simp [hz]

/-! ### Straight-line programs for Chebyshev polynomials $T_k$ and $T_{pq}$ -/

private def chebyshevInit : Circuit constFreeSignature 1 3 where
  size := 1
  program := Program.empty.gate ⟨ConstFreeOp.one, Fin.elim0⟩
  outputs := ![.input 0, .gate (Fin.last 0), .input 0]

private def chebyshevStep : Circuit constFreeSignature 3 3 where
  size := 3
  program := (((Program.empty.gate ⟨ConstFreeOp.add, fun _ ↦ .input 0⟩).gate
    ⟨ConstFreeOp.mul, ![.gate (Fin.last 0), .input 2]⟩).gate
    ⟨ConstFreeOp.sub, ![.gate (Fin.last 1), .input 1]⟩)
  outputs := ![.input 0, .input 2, .gate (Fin.last 2)]

private def chebyshevTriple (k : ℕ) : Circuit constFreeSignature 1 3 :=
  (fun c ↦ chebyshevStep.comp c)^[k] chebyshevInit

/-- Constant-free univariate SLP of gate count `3 * k + 1` computing the $k$-th Chebyshev
polynomial $T_k(X) \in \mathbb{Z}[X]$. -/
def chebyshevSLP (k : ℕ) : UnivariateSLP :=
  (chebyshevTriple k).comapOutputs (fun _ ↦ 1)

private lemma size_chebyshevTriple (k : ℕ) : (chebyshevTriple k).size = 3 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [chebyshevTriple, Function.iterate_succ_apply', Circuit.size_comp]
    change (chebyshevTriple k).size + chebyshevStep.size = _
    rw [ih]
    change 3 * k + 1 + 3 = 3 * (k + 1) + 1
    omega

/-- `chebyshevSLP k` has exact gate count `3 * k + 1`. -/
theorem size_chebyshevSLP (k : ℕ) : (chebyshevSLP k).size = 3 * k + 1 :=
  size_chebyshevTriple k

private lemma eval_chebyshevTriple (k : ℕ) :
    (chebyshevTriple k).eval (constFreeInterpretation (Polynomial ℤ)) (fun _ ↦ Polynomial.X) =
      ![Polynomial.X, Polynomial.Chebyshev.T ℤ k, Polynomial.Chebyshev.T ℤ (k + 1)] := by
  induction k with
  | zero =>
    funext j
    fin_cases j
    · rfl
    · change (1 : Polynomial ℤ) = Polynomial.Chebyshev.T ℤ 0
      exact (Polynomial.Chebyshev.T_zero ℤ).symm
    · change Polynomial.X = Polynomial.Chebyshev.T ℤ 1
      exact (Polynomial.Chebyshev.T_one ℤ).symm
  | succ k ih =>
    simp only [chebyshevTriple, Function.iterate_succ_apply', Circuit.eval_comp]
    change chebyshevStep.eval (constFreeInterpretation (Polynomial ℤ))
      ((chebyshevTriple k).eval (constFreeInterpretation (Polynomial ℤ))
        (fun _ ↦ Polynomial.X)) = _
    rw [ih]
    funext j
    fin_cases j
    · rfl
    · rfl
    · change (Polynomial.X + Polynomial.X) * Polynomial.Chebyshev.T ℤ (k + 1) -
        Polynomial.Chebyshev.T ℤ k = Polynomial.Chebyshev.T ℤ ((k + 1 + 1 : ℕ) : ℤ)
      push_cast
      rw [show ((k : ℤ) + 1 + 1) = (k : ℤ) + 2 by ring, Polynomial.Chebyshev.T_add_two]; ring

/-- `chebyshevSLP k` computes `Polynomial.Chebyshev.T ℤ k`. -/
@[simp]
theorem univariateSLPPoly_chebyshevSLP (k : ℕ) :
    univariateSLPPoly (chebyshevSLP k) = Polynomial.Chebyshev.T ℤ k := by
  simpa [chebyshevSLP, univariateSLPPoly, evalConstFreeSLP] using
    congrFun (eval_chebyshevTriple k) 1

/-- `chebyshevSLP` is computable in polynomial time from unary `k`. -/
@[fun_prop]
theorem computableInPolyTime_chebyshevSLP :
    ComputableInPolyTime chebyshevSLP encUnary encUnivariateSLP := by
  open ComputableInPolyTime in
  let stepRaw (c : List (ConstFreeOp × List ℕ) × List ℕ) :=
    Circuit.compCode 1 chebyshevStep.code c
  have hstep : ComputableInPolyTime (fun p : Option Bool × _ ↦ stepRaw p.2)
      (encPair (encOption encBool) (Circuit.encCode encConstFreeOp))
      (Circuit.encCode encConstFreeOp) :=
    Circuit.computableInPolyTime_compCode (const 1) (const chebyshevStep.code) (snd _ _)
  have hit_eq (k : ℕ) : stepRaw^[k] chebyshevInit.code = (chebyshevTriple k).code := by
    induction k with
    | zero => rfl
    | succ k ih => simp [chebyshevTriple, Function.iterate_succ_apply', stepRaw, ih,
        Circuit.code_comp]
  have hit : ComputableInPolyTime (fun k : ℕ ↦ stepRaw^[k] chebyshevInit.code)
      encUnary (Circuit.encCode encConstFreeOp) := by
    refine iterateWith (encPar := encOption encBool) (par := fun _ ↦ none) (count := fun k ↦ k)
      (init := fun _ ↦ chebyshevInit.code) (step := fun _ ↦ stepRaw)
      (const none) id' (const chebyshevInit.code) hstep
      (bound := fun k ↦ (3 * k + 5) * (16 * (3 * k + 3) + 20)) ?_ ?_
    · have hid : PolyBounded (fun k : ℕ ↦ (encUnary k).length) (fun k ↦ k) := by
        simpa [encUnary_apply] using
          (PolyBounded.self : PolyBounded (fun k : ℕ ↦ k) (fun k : ℕ ↦ k))
      exact (((PolyBounded.const 3).mul hid).add (.const 5)).mul
        (((PolyBounded.const 16).mul (((PolyBounded.const 3).mul hid).add (.const 3))).add
          (.const 20))
    · intro k i hi
      rw [hit_eq]
      have hlen := encCode_circuit_length_le (by decide : 3 ≤ 3) (chebyshevTriple i)
      rw [size_chebyshevTriple] at hlen
      nlinarith
  have hproj : ComputableInPolyTime
      (fun raw : List (ConstFreeOp × List ℕ) × List ℕ ↦ (raw.1, [raw.2.getD 1 0]))
      (Circuit.encCode encConstFreeOp) (Circuit.encCode encConstFreeOp) :=
    (fst _ _).prod (((listGetD_binary 0 (snd _ _) (const 1)).cons' (const [])))
  refine (hproj.comp hit).of_enc_eq fun k ↦ congrArg (Circuit.encCode encConstFreeOp) ?_
  rw [Function.comp_apply, hit_eq]
  simp [chebyshevSLP, Circuit.code, List.getD_eq_getElem?_getD]

/-- Constant-free univariate SLP of gate count `3 * (p + q) + 2` computing $T_{pq}(X) = T_p(T_q(X))$
by sequential composition (Perrucci–Sabia 2007, Lemma 1). -/
def chebyshevMulSLP (p q : ℕ) : UnivariateSLP :=
  compUnivariateSLP (chebyshevSLP p) (chebyshevSLP q)

/-- `chebyshevMulSLP p q` has exact gate count `3 * (p + q) + 2`. -/
theorem size_chebyshevMulSLP (p q : ℕ) :
    (chebyshevMulSLP p q).size = 3 * (p + q) + 2 := by
  simp only [chebyshevMulSLP, compUnivariateSLP, Circuit.size_comp, size_chebyshevSLP]
  omega

/-- `chebyshevMulSLP p q` computes `Polynomial.Chebyshev.T ℤ (p * q)`. -/
@[simp]
theorem univariateSLPPoly_chebyshevMulSLP (p q : ℕ) :
    univariateSLPPoly (chebyshevMulSLP p q) = Polynomial.Chebyshev.T ℤ (p * q) := by
  rw [chebyshevMulSLP, univariateSLPPoly_compUnivariateSLP, univariateSLPPoly_chebyshevSLP,
    univariateSLPPoly_chebyshevSLP, ← Polynomial.Chebyshev.T_mul, ← Nat.cast_mul]

/-! ### SLP complexity $\tau(f)$, arithmetic circuit complexity $L(f)$, and multiplication $M(m)$ -/

private noncomputable def polyHornerSLP (f : Polynomial ℤ) : UnivariateSLP :=
  (List.range (f.natDegree + 1)).foldr
    (fun i acc ↦ addConstFreeSLP (intConstSLP 1 (f.coeff i))
      (mulConstFreeSLP varUnivariateSLP acc))
    (zeroConstFreeSLP 1)

private lemma univariateSLPPoly_polyHornerSLP (f : Polynomial ℤ) :
    univariateSLPPoly (polyHornerSLP f) = f := by
  have hfold : ∀ (d : ℕ) (k : ℕ),
      univariateSLPPoly ((List.range d).foldr
        (fun i acc ↦ addConstFreeSLP (intConstSLP 1 (f.coeff (k + i)))
          (mulConstFreeSLP varUnivariateSLP acc))
        (zeroConstFreeSLP 1)) =
        ∑ j ∈ Finset.range d, Polynomial.C (f.coeff (k + j)) * Polynomial.X ^ j := by
    intro d
    induction d with
    | zero => simp [univariateSLPPoly]
    | succ d ih =>
      intro k
      have hhead : List.range (d + 1) = 0 :: (List.range d).map (· + 1) :=
        List.range_succ_eq_map
      rw [hhead, List.foldr_cons, List.foldr_map]
      simp only [univariateSLPPoly, eval_addConstFreeSLP, eval_intConstSLP, eval_mulConstFreeSLP,
        eval_varUnivariateSLP, Nat.add_zero]
      have hshift : (fun i acc ↦ addConstFreeSLP (intConstSLP 1 (f.coeff (k + (i + 1))))
          (mulConstFreeSLP varUnivariateSLP acc)) =
          (fun i acc ↦ addConstFreeSLP (intConstSLP 1 (f.coeff ((k + 1) + i)))
          (mulConstFreeSLP varUnivariateSLP acc)) := by
        funext i acc; congr 3; omega
      change Polynomial.C (f.coeff k) + Polynomial.X * univariateSLPPoly _ = _
      rw [hshift, ih (k + 1), Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, mul_one, add_comm (Polynomial.C (f.coeff k))]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hk : k + 1 + j = k + (j + 1) := by omega
      rw [hk, pow_succ']
      ring
  have h0 := hfold (f.natDegree + 1) 0
  simp only [Nat.zero_add] at h0
  rw [polyHornerSLP, h0]
  exact (Polynomial.as_sum_range_C_mul_X_pow f).symm

/-- Constant-free straight-line program complexity $\tau(f)$ of an integer polynomial
`f : Polynomial ℤ`: the minimum gate count `P.size` among all `P : UnivariateSLP` computing `f`. -/
noncomputable def univariateSLPComplexity (f : Polynomial ℤ) : ℕ :=
  sInf {s : ℕ | ∃ P : UnivariateSLP, univariateSLPPoly P = f ∧ P.size = s}

/-- Every `P : UnivariateSLP` computing `f` bounds `univariateSLPComplexity f`. -/
theorem univariateSLPComplexity_le_size (P : UnivariateSLP) :
    univariateSLPComplexity (univariateSLPPoly P) ≤ P.size :=
  Nat.sInf_le ⟨P, rfl, rfl⟩

/-- Every `f : Polynomial ℤ` is computed by a `UnivariateSLP` achieving
`univariateSLPComplexity f`. -/
theorem exists_size_eq_univariateSLPComplexity (f : Polynomial ℤ) :
    ∃ P : UnivariateSLP, univariateSLPPoly P = f ∧ P.size = univariateSLPComplexity f := by
  have hne : {s : ℕ | ∃ P : UnivariateSLP, univariateSLPPoly P = f ∧ P.size = s}.Nonempty :=
    ⟨(polyHornerSLP f).size, polyHornerSLP f, univariateSLPPoly_polyHornerSLP f, rfl⟩
  exact Nat.sInf_mem hne

private lemma exists_computedWithin {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) :
    ∃ s : ℕ, Arithmetic.ComputedWithin f s := by
  classical
  have hterm (m : σ →₀ ℕ) :
      ∃ s : ℕ, Arithmetic.ComputedWithin (MvPolynomial.monomial m (f.coeff m)) s := by
    have hpow (v : σ) : ∀ e : ℕ, ∃ s : ℕ, Arithmetic.ComputedWithin
        ((MvPolynomial.X v : MvPolynomial σ R) ^ e) s := by
      intro e
      induction e with
      | zero => exact ⟨1, by simpa using Arithmetic.computedWithin_C (σ := σ) (1 : R)⟩
      | succ e ih =>
        obtain ⟨s, hs⟩ := ih
        exact ⟨s + 1 + 1, by rw [pow_succ]; exact hs.mul (Arithmetic.computedWithin_X v)⟩
    choose sp hsp using fun v : m.support ↦ hpow v.1 (m v.1)
    let S := (Finset.univ : Finset m.support).sup sp + 1
    have hprod : Arithmetic.ComputedWithin
        (∏ v ∈ m.support, (MvPolynomial.X v : MvPolynomial σ R) ^ m v)
        (m.support.card * (S + 1) + 1) := by
      refine Arithmetic.ComputedWithin.prod m.support (s := S) fun v hv ↦ ?_
      exact (hsp ⟨v, hv⟩).mono ((Finset.le_sup (Finset.mem_univ (⟨v, hv⟩ : m.support))).trans
        (Nat.le_succ _))
    refine ⟨1 + (m.support.card * (S + 1) + 1) + 1, ?_⟩
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    exact (Arithmetic.computedWithin_C (f.coeff m)).mul hprod
  choose st hst using hterm
  let B := f.support.sup st + 1
  refine ⟨f.support.card * (B + 1) + 1, ?_⟩
  conv_lhs => rw [f.as_sum]
  exact Arithmetic.ComputedWithin.sum f.support (s := B) fun m hm ↦
    (hst m).mono ((Finset.le_sup hm).trans (Nat.le_succ _))

/-- Arithmetic circuit node complexity $L(f)$ of a multivariate polynomial `f : MvPolynomial σ R`:
the minimum node count `s` (inputs plus gates) of an arithmetic circuit over `R` computing `f`
(`Cslib.Circuits.Arithmetic.ComputedWithin f s`). -/
noncomputable def arithCircuitSize {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) : ℕ :=
  sInf {s : ℕ | Arithmetic.ComputedWithin f s}

/-- `arithCircuitSize f` is achieved by a witness of `ComputedWithin f (arithCircuitSize f)`. -/
theorem exists_computedWithin_arithCircuitSize {σ R : Type*} [CommSemiring R]
    (f : MvPolynomial σ R) :
    Arithmetic.ComputedWithin f (arithCircuitSize f) := by
  have hne : {s : ℕ | Arithmetic.ComputedWithin f s}.Nonempty := exists_computedWithin f
  exact Nat.sInf_mem hne

/-- Every `ComputedWithin f s` bound yields `arithCircuitSize f ≤ s`. -/
theorem arithCircuitSize_le_of_computedWithin {σ R : Type*} [CommSemiring R]
    {f : MvPolynomial σ R} {s : ℕ} (h : Arithmetic.ComputedWithin f s) :
    arithCircuitSize f ≤ s :=
  Nat.sInf_le h

/-- Every polynomial has positive arithmetic circuit node complexity (`1 ≤ L(f)`). -/
theorem one_le_arithCircuitSize {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) :
    1 ≤ arithCircuitSize f :=
  (exists_computedWithin_arithCircuitSize f).pos

/-- The number of active variables `f.vars.card` is bounded by `arithCircuitSize f`. -/
theorem card_vars_le_arithCircuitSize {σ R : Type*} [CommSemiring R]
    (f : MvPolynomial σ R) :
    f.vars.card ≤ arithCircuitSize f := by
  classical
  obtain ⟨n, x, c, hs, rfl⟩ := exists_computedWithin_arithCircuitSize f
  calc
    (MvPolynomial.rename x (c.polynomial 0)).vars.card
      ≤ ((c.polynomial 0).vars.image x).card := Finset.card_le_card (MvPolynomial.vars_rename x _)
    _ ≤ (Finset.univ.image x).card :=
        Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := by simp
    _ ≤ arithCircuitSize (MvPolynomial.rename x (c.polynomial 0)) := by omega

/-- Horner's rule bounds the arithmetic circuit complexity of any univariate polynomial embedded in
`MvPolynomial (Fin 1) R` by `4 * f.natDegree + 5`. -/
theorem univariate_arithCircuitSize_le {R : Type*} [CommSemiring R] (f : Polynomial R) :
    arithCircuitSize (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) f) ≤
      4 * f.natDegree + 5 := by
  let x0 : MvPolynomial (Fin 1) R := MvPolynomial.X (0 : Fin 1)
  have hhorner : ∀ (d k : ℕ),
      Arithmetic.ComputedWithin
        (∑ j ∈ Finset.range d, MvPolynomial.C (f.coeff (k + j)) * x0 ^ j)
        (4 * d + 1) := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using Arithmetic.computedWithin_C (σ := Fin 1) (K := R) (0 : R)
    | succ d ih =>
      intro k
      rw [Finset.sum_range_succ']
      have hrew : (∑ x ∈ Finset.range d,
          MvPolynomial.C (f.coeff (k + (x + 1))) * x0 ^ (x + 1)) =
          x0 * ∑ x ∈ Finset.range d,
            MvPolynomial.C (f.coeff (k + 1 + x)) * x0 ^ x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hk : k + (x + 1) = k + 1 + x := by omega
        rw [hk, pow_succ']
        ring
      rw [pow_zero, mul_one, hrew, add_comm _ (MvPolynomial.C (f.coeff (k + 0)))]
      have hmul := (Arithmetic.computedWithin_X (K := R) (0 : Fin 1)).mul (ih (k + 1))
      have hadd := (Arithmetic.computedWithin_C (σ := Fin 1) (K := R) (f.coeff (k + 0))).add hmul
      exact hadd.mono (by omega)
  have heq : Polynomial.aeval x0 f =
      ∑ j ∈ Finset.range (f.natDegree + 1), MvPolynomial.C (f.coeff (0 + j)) * x0 ^ j := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
    simp [map_sum]
  change arithCircuitSize (Polynomial.aeval x0 f) ≤ _
  rw [heq]
  exact (arithCircuitSize_le_of_computedWithin (hhorner (f.natDegree + 1) 0)).trans (by omega)

/-- Bilinear coefficient map multiplying two degree-`≤ m` univariate polynomials over `F`. -/
@[expose] def polyMulTarget (F : Type*) [CommSemiring F] (m : ℕ)
    (ab : Fin (2 * (m + 1)) → F) : Fin (2 * m + 1) → F :=
  fun k ↦ ∑ ij ∈ (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
      (fun p ↦ p.1.val + p.2.val = k.val),
    ab ⟨ij.1.val, by omega⟩ * ab ⟨m + 1 + ij.2.val, by omega⟩

/-- Expansion of `polyMulTarget F m ab k` as a sum over index pairs summing to `k`. -/
theorem polyMulTarget_eq_sum (F : Type*) [CommSemiring F] (m : ℕ) (ab : Fin (2 * (m + 1)) → F)
    (k : Fin (2 * m + 1)) : polyMulTarget F m ab k =
      ∑ ij ∈ (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
        (fun p ↦ p.1.val + p.2.val = k.val),
      ab ⟨ij.1.val, by omega⟩ * ab ⟨m + 1 + ij.2.val, by omega⟩ := rfl

private lemma exists_computes_polyMulTarget (F : Type*) [CommSemiring F] (m : ℕ) :
    ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
      c.Computes (arithInterpretation F) (polyMulTarget F m) ∧
      c.size ≤ 2 * (m + 1) ^ 2 := by
  let S (k : Fin (2 * m + 1)) : Finset (Fin (m + 1) × Fin (m + 1)) :=
    Finset.univ.filter (fun p ↦ p.1.val + p.2.val = k.val)
  have hout (k : Fin (2 * m + 1)) :
      ∃ ck : Circuit (arithSignature F) (2 * (m + 1)) 1,
        (∀ ab, ck.eval (arithInterpretation F) ab 0 = polyMulTarget F m ab k) ∧
        ck.size ≤ 2 * (S k).card := by
    have hne : (S k).Nonempty := by
      by_cases hkm : k.val ≤ m
      · exact ⟨(⟨k.val, by omega⟩, ⟨0, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      · exact ⟨(⟨m, by omega⟩, ⟨k.val - m, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
    have hlist : ∀ l : List (Fin (m + 1) × Fin (m + 1)), l ≠ [] →
        ∃ cl : Circuit (arithSignature F) (2 * (m + 1)) 1,
          (∀ ab, cl.eval (arithInterpretation F) ab 0 =
            (l.map fun p ↦ ab ⟨p.1.val, by omega⟩ * ab ⟨m + 1 + p.2.val, by omega⟩).sum) ∧
          cl.size ≤ 2 * l.length := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons p ps ih =>
        intro _
        let cmul : Circuit (arithSignature F) (2 * (m + 1)) 1 :=
          Circuit.oneGate (σ := arithSignature F) .mul
            ![⟨p.1.val, by omega⟩, ⟨m + 1 + p.2.val, by omega⟩]
        rcases ps with _ | ⟨q, qs⟩
        · refine ⟨cmul, fun ab ↦ ?_, by change 1 ≤ 2 * 1; decide⟩
          simp [cmul, Circuit.eval_oneGate, arithInterpretation]
        · obtain ⟨cps, hcps, hsps⟩ := ih (List.cons_ne_nil q qs)
          let cadd := (Circuit.oneGate (σ := arithSignature F) .add _root_.id).comp
            (cmul.append cps)
          refine ⟨cadd, fun ab ↦ ?_, ?_⟩
          · rw [List.map_cons, List.sum_cons, ← hcps ab]
            rw [show cadd.eval (arithInterpretation F) ab 0 =
              cmul.eval (arithInterpretation F) ab 0 + cps.eval (arithInterpretation F) ab 0 by
                rw [Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_append]; rfl]
            simp [cmul, Circuit.eval_oneGate, arithInterpretation]
          · change (1 + cps.size) + 1 ≤ 2 * (qs.length + 2)
            simp only [List.length_cons] at hsps
            omega
    obtain ⟨cl, hcl, hsl⟩ := hlist (S k).toList hne.toList_ne_nil
    refine ⟨cl, fun ab ↦ ?_, ?_⟩
    · rw [hcl ab, Finset.sum_map_toList]
      rfl
    · simpa [Finset.length_toList] using hsl
  choose cs hcs hsz using hout
  have hpi : ∀ r : ℕ, (hr : r ≤ 2 * m + 1) →
      ∃ cr : Circuit (arithSignature F) (2 * (m + 1)) r,
        (∀ ab (j : Fin r), cr.eval (arithInterpretation F) ab j =
          polyMulTarget F m ab ⟨j.val, by omega⟩) ∧
        cr.size ≤ ∑ j : Fin r, 2 * (S ⟨j.val, by omega⟩).card := by
    intro r
    induction r with
    | zero => intro _; exact ⟨Circuit.wiring _ Fin.elim0, fun _ j ↦ j.elim0, by simp⟩
    | succ r ih =>
      intro hr
      obtain ⟨cr, hcr, hsr⟩ := ih (by omega)
      refine ⟨cr.append (cs ⟨r, hr⟩), fun ab j ↦ ?_, ?_⟩
      · rw [Circuit.eval_append]
        refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
        · simp [hcr ab i]
        · fin_cases i
          simpa using hcs ⟨r, hr⟩ ab
      · rw [Circuit.size_append, Fin.sum_univ_castSucc]
        exact Nat.add_le_add hsr (hsz ⟨r, hr⟩)
  obtain ⟨c, hc, hs⟩ := hpi (2 * m + 1) le_rfl
  refine ⟨c, fun ab ↦ funext fun j ↦ hc ab j, hs.trans ?_⟩
  rw [← Finset.mul_sum]
  refine Nat.mul_le_mul_left 2 ?_
  have hsum_S : (∑ k : Fin (2 * m + 1), (S k).card) = (m + 1) ^ 2 := by
    have hdisj : ∀ k₁ ∈ (Finset.univ : Finset (Fin (2 * m + 1))),
        ∀ k₂ ∈ (Finset.univ : Finset (Fin (2 * m + 1))), k₁ ≠ k₂ → Disjoint (S k₁) (S k₂) := by
      intro k₁ _ k₂ _ hne
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
      exact hne (Fin.ext (by omega))
    have hunion : Finset.univ.biUnion S =
        (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, S, iff_true]
      exact ⟨⟨p.1.val + p.2.val, by omega⟩, rfl⟩
    have hcard := (Finset.card_biUnion hdisj).symm.trans (congrArg Finset.card hunion)
    simpa [sq] using hcard
  exact hsum_S.le

/-- Univariate degree-$m$ polynomial multiplication complexity $M(m)$ over `F`: the minimum gate
count of an arithmetic circuit over `F` computing `polyMulTarget F m`, plus `1` when `F` is
subsingleton so `1 ≤ M(m)` holds uniformly; over any nontrivial `F`, the minimum gate count itself
is already at least `1`. -/
@[expose] noncomputable def polyMulComplexity (F : Type*) [CommSemiring F] (m : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
    c.Computes (arithInterpretation F) (polyMulTarget F m) ∧ c.size = s}

/-- Over any nontrivial commutative semiring `F`, multiplying degree-$m$ polynomials requires at
least one arithmetic gate (`1 ≤ M(m)`). -/
theorem one_le_polyMulComplexity (F : Type*) [CommSemiring F] [Nontrivial F] (m : ℕ) :
    1 ≤ polyMulComplexity F m := by
  obtain ⟨c₀, hc₀, _⟩ := exists_computes_polyMulTarget F m
  have hne : {s : ℕ | ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
      c.Computes (arithInterpretation F) (polyMulTarget F m) ∧ c.size = s}.Nonempty :=
    ⟨c₀.size, c₀, hc₀, rfl⟩
  obtain ⟨c, hc, hsize⟩ := Nat.sInf_mem hne
  rw [polyMulComplexity, ← hsize]
  by_contra hlt
  have hz : c.size = 0 := by omega
  cases c with
  | @mk sz prog outs =>
    dsimp only at hz
    subst hz
    cases prog
    rcases houts0 : outs 0 with i | j
    · have heval (ab : Fin (2 * (m + 1)) → F) :
          ab i = ab ⟨0, by omega⟩ * ab ⟨m + 1, by omega⟩ := by
        have h0 := congrFun (hc ab) 0
        have hfilt : ((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
            (fun p ↦ p.1.val + p.2.val = (0 : Fin (2 * m + 1)).val)) = {(0, 0)} := by
          ext p
          rw [Finset.mem_filter, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff,
            Fin.val_zero, Fin.val_zero]
          exact ⟨fun ⟨_, h⟩ ↦ ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨Finset.mem_univ _, by omega⟩⟩
        change Program.empty.trace (arithInterpretation F) ab (outs 0) =
          polyMulTarget F m ab 0 at h0
        rw [houts0, polyMulTarget, hfilt, Finset.sum_singleton] at h0
        exact h0
      by_cases hi0 : i.val = 0
      · have h := heval (fun t ↦ if t.val = 0 then 1 else 0); simp [hi0] at h
      · by_cases him : i.val = m + 1
        · have h := heval (fun t ↦ if t.val = m + 1 then 1 else 0); simp [him] at h
        · have h := heval (fun t ↦ if t.val = 0 ∨ t.val = m + 1 then 1 else 0)
          simp [hi0, him] at h
    · exact j.elim0

/-- Schoolbook multiplication bounds `polyMulComplexity F m` by `2 * (m + 1) ^ 2 = O(m^2)`. -/
theorem polyMulComplexity_le (F : Type*) [CommSemiring F] (m : ℕ) :
    polyMulComplexity F m ≤ 2 * (m + 1) ^ 2 := by
  obtain ⟨c, hc, hs⟩ := exists_computes_polyMulTarget F m
  exact (Nat.sInf_le (s := {s | ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
    c.Computes (arithInterpretation F) (polyMulTarget F m) ∧ c.size = s}) ⟨c, hc, rfl⟩).trans hs

/-! ### Squarefree radicals of integer polynomials and open conjectures -/

@[instance_reducible]
private noncomputable def polyIntNorm : NormalizationMonoid (Polynomial ℤ) :=
  (UniqueFactorizationMonoid.strongNormalizationMonoid (α := Polynomial ℤ)).toNormalizationMonoid

@[instance_reducible]
private noncomputable def mvPolyIntNorm (σ : Type*) : NormalizationMonoid (MvPolynomial σ ℤ) :=
  (UniqueFactorizationMonoid.strongNormalizationMonoid
    (α := MvPolynomial σ ℤ)).toNormalizationMonoid

/-- Canonical squarefree radical $\mathrm{rad}(f) \in \mathbb{Z}[X]$ of a univariate integer
polynomial `f` (`0` for `f = 0`, and `UniqueFactorizationMonoid.radical f` for `f ≠ 0`). -/
noncomputable def intPolyRadical (f : Polynomial ℤ) : Polynomial ℤ :=
  if f = 0 then 0 else @UniqueFactorizationMonoid.radical (Polynomial ℤ) _ polyIntNorm _ f

/-- `intPolyRadical f` divides `f` for every `f : Polynomial ℤ`. -/
theorem intPolyRadical_dvd_self (f : Polynomial ℤ) : intPolyRadical f ∣ f := by
  by_cases hf : f = 0
  · simp [intPolyRadical, hf]
  · rw [intPolyRadical, ite_eq_right hf]
    exact @UniqueFactorizationMonoid.radical_dvd_self (Polynomial ℤ) _ polyIntNorm _ f

/-- For nonzero `f : Polynomial ℤ`, `intPolyRadical f` is squarefree. -/
theorem squarefree_intPolyRadical {f : Polynomial ℤ} (hf : f ≠ 0) :
    Squarefree (intPolyRadical f) := by
  rw [intPolyRadical, ite_eq_right hf]
  exact @UniqueFactorizationMonoid.squarefree_radical (Polynomial ℤ) _ polyIntNorm _ f

/-- For nonzero `f : Polynomial ℤ` and squarefree `g : Polynomial ℤ`, `g ∣ intPolyRadical f` iff
`g ∣ f`. -/
theorem dvd_intPolyRadical_iff {f g : Polynomial ℤ} (hf : f ≠ 0) (hg : Squarefree g) :
    g ∣ intPolyRadical f ↔ g ∣ f := by
  rw [intPolyRadical, ite_eq_right hf]
  exact @UniqueFactorizationMonoid.dvd_radical_iff (Polynomial ℤ) _ polyIntNorm _ g f
    hg.isRadical hf

/-- For nonzero `f : Polynomial ℤ`, `intPolyRadical f ≠ 0`. -/
theorem intPolyRadical_ne_zero {f : Polynomial ℤ} (hf : f ≠ 0) :
    intPolyRadical f ≠ 0 :=
  (squarefree_intPolyRadical hf).ne_zero

/-- Canonical squarefree radical $\mathrm{rad}(f) \in \mathbb{Z}[X_1,\dots,X_n]$ of a multivariate
integer polynomial `f` (`0` for `f = 0`, and `UniqueFactorizationMonoid.radical f` for `f ≠ 0`). -/
noncomputable def intMvPolyRadical {σ : Type*} (f : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  @ite _ (f = 0) (Classical.propDecidable _) 0
    (@UniqueFactorizationMonoid.radical (MvPolynomial σ ℤ) _ (mvPolyIntNorm σ) _ f)

/-- `intMvPolyRadical f` divides `f` for every `f : MvPolynomial σ ℤ`. -/
theorem intMvPolyRadical_dvd_self {σ : Type*} (f : MvPolynomial σ ℤ) :
    intMvPolyRadical f ∣ f := by
  classical
  by_cases hf : f = 0
  · simp [intMvPolyRadical, hf]
  · rw [intMvPolyRadical, ite_eq_right hf]
    exact @UniqueFactorizationMonoid.radical_dvd_self (MvPolynomial σ ℤ) _ (mvPolyIntNorm σ) _ f

/-- For nonzero `f : MvPolynomial σ ℤ`, `intMvPolyRadical f` is squarefree. -/
theorem squarefree_intMvPolyRadical {σ : Type*} {f : MvPolynomial σ ℤ} (hf : f ≠ 0) :
    Squarefree (intMvPolyRadical f) := by
  classical
  rw [intMvPolyRadical, ite_eq_right hf]
  exact @UniqueFactorizationMonoid.squarefree_radical (MvPolynomial σ ℤ) _ (mvPolyIntNorm σ) _ f

/-- For nonzero `f : MvPolynomial σ ℤ` and squarefree `g`, `g ∣ intMvPolyRadical f` iff `g ∣ f`. -/
theorem dvd_intMvPolyRadical_iff {σ : Type*} {f g : MvPolynomial σ ℤ} (hf : f ≠ 0)
    (hg : Squarefree g) :
    g ∣ intMvPolyRadical f ↔ g ∣ f := by
  classical
  rw [intMvPolyRadical, ite_eq_right hf]
  exact @UniqueFactorizationMonoid.dvd_radical_iff (MvPolynomial σ ℤ) _ (mvPolyIntNorm σ) _ g f
    hg.isRadical hf

/-- For nonzero `f : MvPolynomial σ ℤ`, `intMvPolyRadical f ≠ 0`. -/
theorem intMvPolyRadical_ne_zero {σ : Type*} {f : MvPolynomial σ ℤ} (hf : f ≠ 0) :
    intMvPolyRadical f ≠ 0 :=
  (squarefree_intMvPolyRadical hf).ne_zero

/-- **Factor Conjecture** (Bürgisser 2000, *Completeness and Reduction in Algebraic Complexity
Theory*, Conjecture 8.3): over a field `F` of characteristic zero, the arithmetic circuit
complexity $L(g)$ of any factor $g$ of a nonzero polynomial $f \in F[X_1,\dots,X_n]$ is bounded by
a polynomial in $L(f) + \deg g$. -/
def FactorConjecture (F : Type*) [Field F] : Prop :=
  CharZero F ∧
  ∃ C c : ℕ, 1 ≤ C ∧ 1 ≤ c ∧
    ∀ {n : ℕ} (f g : MvPolynomial (Fin n) F), f ≠ 0 → g ∣ f →
      arithCircuitSize g ≤ C * (arithCircuitSize f + g.totalDegree) ^ c

/-- Over any characteristic-zero field `F`, `FactorConjecture F` simplifies to the polynomial bound
on factor circuit size. -/
theorem factorConjecture_iff (F : Type*) [Field F] [CharZero F] :
    FactorConjecture F ↔
      ∃ C c : ℕ, 1 ≤ C ∧ 1 ≤ c ∧
        ∀ {n : ℕ} (f g : MvPolynomial (Fin n) F), f ≠ 0 → g ∣ f →
          arithCircuitSize g ≤ C * (arithCircuitSize f + g.totalDegree) ^ c :=
  and_iff_right inferInstance

/-- **Radical Conjecture** (Dutta, Saxena, and Sinhababu 2022, *J. ACM* 69(3), Conjecture 1):
there exist constants $C, c \ge 1$ such that for every nonzero multivariate integer polynomial
$f \in \mathbb{Z}[X_1,\dots,X_n]$,
$\min(\deg(\mathrm{rad}(f)), L(\mathrm{rad}(f))) \le C \cdot L(f)^c$. -/
def RadicalConjecture : Prop :=
  ∃ C c : ℕ, 1 ≤ C ∧ 1 ≤ c ∧
    ∀ {n : ℕ} (f : MvPolynomial (Fin n) ℤ), f ≠ 0 →
      min (intMvPolyRadical f).totalDegree (arithCircuitSize (intMvPolyRadical f)) ≤
        C * arithCircuitSize f ^ c

/-- Unfolding characterization of `RadicalConjecture`. -/
theorem radicalConjecture_iff :
    RadicalConjecture ↔
      ∃ C c : ℕ, 1 ≤ C ∧ 1 ≤ c ∧
        ∀ {n : ℕ} (f : MvPolynomial (Fin n) ℤ), f ≠ 0 →
          min (intMvPolyRadical f).totalDegree (arithCircuitSize (intMvPolyRadical f)) ≤
            C * arithCircuitSize f ^ c :=
  Iff.rfl

/-- For univariate integer polynomials embedded in `MvPolynomial (Fin 1) ℤ`, `RadicalConjecture`
implies $L(\mathrm{rad}(f)) \le \mathrm{poly}(L(f))$ because $L(g) = O(\deg g)$ in one variable. -/
theorem univariate_radical_bound_of_radicalConjecture (hRad : RadicalConjecture) :
    ∃ C c : ℕ, 1 ≤ C ∧ 1 ≤ c ∧
      ∀ f : Polynomial ℤ, f ≠ 0 →
        arithCircuitSize
          (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ)
            (intPolyRadical f)) ≤
          C * arithCircuitSize
            (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) f) ^ c := by
  obtain ⟨C, c, hC, hc, hbound⟩ := hRad
  let x0 : MvPolynomial (Fin 1) ℤ := MvPolynomial.X (0 : Fin 1)
  let φ : Polynomial ℤ ≃+* MvPolynomial (Fin 1) ℤ :=
    (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).symm.toRingEquiv
  have hφ_apply (p : Polynomial ℤ) : Polynomial.aeval x0 p = φ p := by
    rw [Polynomial.aeval_def, MvPolynomial.algebraMap_eq]; rfl
  have map_sq {A B : Type} [Monoid A] [Monoid B] (e : A ≃* B) (a : A) :
      Squarefree (e a) ↔ Squarefree a :=
    ⟨fun h d hd ↦ (MulEquiv.isUnit_map e).mp (h (e d) (by simpa [map_mul] using map_dvd e hd)),
     fun h b hb ↦ by
       have hd : e.symm b * e.symm b ∣ a := by simpa [← map_mul] using map_dvd e.symm hb
       simpa using (h _ hd).map e⟩
  refine ⟨9 * C, c, by omega, hc, fun f hf ↦ ?_⟩
  have hφf_ne : φ f ≠ 0 := fun h0 ↦ hf (φ.injective (h0.trans (map_zero φ).symm))
  have hrad_assoc : Associated (φ (intPolyRadical f)) (intMvPolyRadical (φ f)) := by
    have hsq1 := (map_sq φ.toMulEquiv _).2 (squarefree_intPolyRadical hf)
    have hsq2 := squarefree_intMvPolyRadical hφf_ne
    refine associated_of_dvd_dvd
      ((dvd_intMvPolyRadical_iff hφf_ne hsq1).2 (map_dvd φ (intPolyRadical_dvd_self f))) ?_
    obtain ⟨r, hr⟩ : ∃ r, φ r = intMvPolyRadical (φ f) := ⟨φ.symm _, φ.apply_symm_apply _⟩
    rw [← hr]
    have hr_sq : Squarefree r := (map_sq φ.toMulEquiv r).1 (hr ▸ hsq2)
    exact map_dvd φ ((dvd_intPolyRadical_iff hf hr_sq).2
      ((map_dvd_iff φ).1 (hr ▸ intMvPolyRadical_dvd_self (φ f))))
  obtain ⟨u, hu⟩ := hrad_assoc
  have hu_int : (u : MvPolynomial (Fin 1) ℤ) = 1 ∨ (u : MvPolynomial (Fin 1) ℤ) = -1 := by
    obtain ⟨r, hr_unit, hr_eq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
    rcases Int.isUnit_iff.mp hr_unit with rfl | rfl <;> [left; right] <;> simp [hr_eq]
  have hdeg_aeval (p : Polynomial ℤ) : (Polynomial.aeval x0 p).totalDegree = p.natDegree := by
    classical
    have hsum : Polynomial.aeval x0 p =
        ∑ i ∈ p.support, MvPolynomial.monomial (Finsupp.single (0 : Fin 1) i) (p.coeff i) := by
      conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
      exact MvPolynomial.C_mul_X_pow_eq_monomial
    apply le_antisymm
    · rw [hsum]
      refine (MvPolynomial.totalDegree_finsetSum p.support _).trans (Finset.sup_le fun i hi ↦ ?_)
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans
        (by simpa using Polynomial.le_natDegree_of_mem_supp i hi)
    · by_cases hp0 : p = 0
      · simp [hp0]
      · have hmem : Finsupp.single (0 : Fin 1) p.natDegree ∈ (Polynomial.aeval x0 p).support := by
          rw [MvPolynomial.mem_support_iff, hsum, MvPolynomial.coeff_sum,
            Finset.sum_eq_single p.natDegree]
          · simp [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero.mpr hp0]
          · intro b _ hne; rw [MvPolynomial.coeff_monomial]
            exact ite_eq_right_iff.mpr fun heq ↦
              absurd (by simpa using Finsupp.ext_iff.mp heq 0) hne
          · intro hnot
            exact absurd (Polynomial.mem_support_iff.mpr
              (Polynomial.leadingCoeff_ne_zero.mpr hp0)) hnot
        simpa using MvPolynomial.le_totalDegree hmem
  have hdeg_eq : (intMvPolyRadical (φ f)).totalDegree = (intPolyRadical f).natDegree := by
    rw [← hu]; rcases hu_int with hu1 | hum1
    · rw [hu1, mul_one, ← hφ_apply, hdeg_aeval]
    · rw [hum1, mul_neg, mul_one, MvPolynomial.totalDegree_neg, ← hφ_apply, hdeg_aeval]
  have hsize_le : arithCircuitSize (Polynomial.aeval x0 (intPolyRadical f)) ≤
      arithCircuitSize (intMvPolyRadical (φ f)) + 2 := by
    rw [hφ_apply]; rcases hu_int with hu1 | hum1
    · rw [show φ (intPolyRadical f) = intMvPolyRadical (φ f) by simpa [hu1] using hu]; omega
    · have hneg : -(φ (intPolyRadical f)) = intMvPolyRadical (φ f) := by simpa [hum1] using hu
      rw [show φ (intPolyRadical f) = MvPolynomial.C (-1 : ℤ) * intMvPolyRadical (φ f) by
        rw [← hneg]; simp]
      exact arithCircuitSize_le_of_computedWithin
        (((Cslib.Circuits.Arithmetic.computedWithin_C (-1 : ℤ)).mul
          (exists_computedWithin_arithCircuitSize (intMvPolyRadical (φ f)))).mono (by omega))
  have hmin := hbound (φ f) hφf_ne
  have hLpos : 1 ≤ arithCircuitSize (φ f) ^ c := Nat.one_le_pow c _ (one_le_arithCircuitSize _)
  change arithCircuitSize (Polynomial.aeval x0 (intPolyRadical f)) ≤
    9 * C * arithCircuitSize (Polynomial.aeval x0 f) ^ c
  rw [hφ_apply f]
  rcases min_cases (intMvPolyRadical (φ f)).totalDegree
      (arithCircuitSize (intMvPolyRadical (φ f))) with ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
  · rw [hmin_eq, hdeg_eq] at hmin
    have hhorner := univariate_arithCircuitSize_le (intPolyRadical f)
    change arithCircuitSize (Polynomial.aeval x0 (intPolyRadical f)) ≤ _ at hhorner; nlinarith
  · rw [hmin_eq] at hmin; nlinarith

end PaperLib.Computability
