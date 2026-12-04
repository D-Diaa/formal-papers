module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeCertEngine
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.Ring

/-!
# Balanced-Tree Modular Exponentiation and Lucas Primality Certificates

This module provides a pure-`Nat` balanced binary tree representation of positive integers
(`PaperLib.NumberTheory.Prime.BitTree`, `PaperLib.NumberTheory.Prime.PosTree`) supporting
low-recursion-depth kernel modular exponentiation (`PaperLib.NumberTheory.Prime.PosTree.powMod`),
together with recursive Lucas primality certificates (`PaperLib.NumberTheory.Prime.LucasCert`)
verified under standard Lean axioms on top of Mathlib's `lucas_primality` and the base primorial
sieve `ExplicitPrimeAbundancy.prime_of_coprime_primorial863` (covering primes up to
`877 ^ 2 - 1 = 769128`).

## Main definitions

* `PaperLib.NumberTheory.Prime.BitTree`, `PaperLib.NumberTheory.Prime.PosTree`: balanced binary
  bit-trees representing positive integers `≥ 1` with logarithmic recursion depth for kernel
  evaluation.
* `PaperLib.NumberTheory.Prime.BitTree.valPair`, `PaperLib.NumberTheory.Prime.BitTree.foldVal`,
  `PaperLib.NumberTheory.Prime.PosTree.val`: integer value decoding of balanced bit-trees.
* `PaperLib.NumberTheory.Prime.BitTree.powModFold`,
  `PaperLib.NumberTheory.Prime.PosTree.powMod`: fast balanced-tree modular exponentiation
  `a ^ k % N`.
* `PaperLib.NumberTheory.Prime.LucasCert`, `PaperLib.NumberTheory.Prime.LucasFactorList`,
  `PaperLib.NumberTheory.Prime.LucasCert.target`,
  `PaperLib.NumberTheory.Prime.LucasCert.check`, `PaperLib.NumberTheory.Prime.lucasStepCheck`,
  `PaperLib.NumberTheory.Prime.isSmallPrimeCert`: recursive and single-step Lucas primality
  certificates and executable boolean verifiers.

## Main results

* `PaperLib.NumberTheory.Prime.PosTree.powMod_eq`: soundness of balanced-tree modular
  exponentiation (`t.powMod N a = a ^ t.val % N`).
* `PaperLib.NumberTheory.Prime.prime_of_isSmallPrimeCert`: soundness of the small-prime
  primorial verifier below `877 ^ 2`.
* `PaperLib.NumberTheory.Prime.prime_of_lucasStepCheck`,
  `PaperLib.NumberTheory.Prime.LucasCert.prime`: soundness theorems proving primality from
  verified single-step and recursive Lucas certificates.
* `PaperLib.NumberTheory.Prime.prime_1000003`,
  `PaperLib.NumberTheory.Prime.prime_1082987312549587`,
  `PaperLib.NumberTheory.Prime.carmichael_561_not_prime`,
  `PaperLib.NumberTheory.Prime.composite_91_lucas_order_sharpness`: positive primality witnesses
  and hypothesis-sharpness counterexamples.

## References

* V. R. Pratt, *Every Prime Has a Succinct Certificate*, SIAM J. Comput. 4(3) (1975), 214–220.
  DOI: `10.1137/0204018`.
* J. Brillhart, D. H. Lehmer, J. L. Selfridge, *New Primality Criteria and Factorizations of
  $2^m \pm 1$*, Math. Comp. 29 (1975), 620–647. DOI: `10.2307/2005583`.
* H. Cohen, *A Course in Computational Algebraic Number Theory*, Springer (1993).
  DOI: `10.1007/978-3-662-02945-9`.
* P. Ribenboim, *The New Book of Prime Number Records*, Springer (1996).
  DOI: `10.1007/978-1-4612-0759-7`.
-/

public section

namespace PaperLib.NumberTheory.Prime

/-! ### Balanced-tree representation of positive scalars and modular exponentiation -/

/-- Balanced binary tree of bits for representing a scalar extension in double-and-add /
square-and-multiply chains with logarithmic recursion depth. -/
inductive BitTree : Type where
  | leaf (b : Bool) : BitTree
  | node (l r : BitTree) : BitTree
  deriving DecidableEq, Repr

/-- Balanced binary tree representing a positive integer `≥ 1` (leading `1`-bit followed by bits
from a `BitTree`). -/
inductive PosTree : Type where
  | one : PosTree
  | bits (t : BitTree) : PosTree
  deriving DecidableEq, Repr

/-- Computes `(2 ^ len, suffixVal)` for a `BitTree` in logarithmic recursion depth. -/
@[expose]
def BitTree.valPair : BitTree → ℕ × ℕ
  | .leaf false => (2, 0)
  | .leaf true => (2, 1)
  | .node l r =>
    let lp := l.valPair
    let rp := r.valPair
    (lp.1 * rp.1, lp.2 * rp.1 + rp.2)

/-- Folds a `BitTree` over a scalar accumulator `acc`, doubling and optionally adding `1` at each
leaf. -/
@[expose]
def BitTree.foldVal (acc : ℕ) : BitTree → ℕ
  | .leaf false => 2 * acc
  | .leaf true => 2 * acc + 1
  | .node l r => r.foldVal (l.foldVal acc)

@[simp, grind =]
theorem BitTree.foldVal_leaf_false (acc : ℕ) :
    (BitTree.leaf false).foldVal acc = 2 * acc := rfl

@[simp, grind =]
theorem BitTree.foldVal_leaf_true (acc : ℕ) :
    (BitTree.leaf true).foldVal acc = 2 * acc + 1 := rfl

@[simp, grind =]
theorem BitTree.foldVal_node (acc : ℕ) (l r : BitTree) :
    (BitTree.node l r).foldVal acc = r.foldVal (l.foldVal acc) := rfl

/-- Divide-and-conquer identity expressing `t.foldVal acc` in logarithmic depth via `t.valPair`. -/
theorem BitTree.foldVal_eq_valPair (t : BitTree) :
    ∀ acc : ℕ, t.foldVal acc = acc * t.valPair.1 + t.valPair.2 := by
  induction t with
  | leaf b => intro acc; cases b <;> simp [BitTree.valPair, mul_comm]
  | node l r ihl ihr =>
    intro acc
    simp only [BitTree.foldVal, BitTree.valPair, ihl, ihr]
    ring

/-- The positive integer denoted by a `PosTree`, obtained by folding from initial leading bit
`1`. -/
@[expose]
def PosTree.val : PosTree → ℕ
  | .one => 1
  | .bits t => t.valPair.1 + t.valPair.2

@[simp, grind =]
theorem PosTree.val_one : PosTree.one.val = 1 := rfl

@[simp, grind =]
theorem PosTree.val_bits (t : BitTree) : (PosTree.bits t).val = t.foldVal 1 := by
  simp [PosTree.val, BitTree.foldVal_eq_valPair]

/-- Evaluates `acc * a ^ suffix` modulo `N` along a `BitTree`, forcing reduction at internal
nodes. -/
@[expose]
def BitTree.powModFold (N a acc : ℕ) : BitTree → ℕ
  | .leaf false => (acc * acc) % N
  | .leaf true => (((acc * acc) % N) * a) % N
  | .node l r =>
    let mid := l.powModFold N a acc
    if mid < N then r.powModFold N a mid else r.powModFold N a mid

/-- Evaluates `a ^ t.val % N` via balanced square-and-multiply along `t : PosTree`. -/
@[expose]
def PosTree.powMod (N a : ℕ) : PosTree → ℕ
  | .one => a % N
  | .bits t => t.powModFold N a (a % N)

@[simp, grind =]
theorem PosTree.powMod_one (N a : ℕ) : PosTree.one.powMod N a = a % N := rfl

private theorem BitTree.powModFold_eq (N a : ℕ) (t : BitTree) :
    ∀ acc k : ℕ, acc % N = a ^ k % N → t.powModFold N a acc = a ^ t.foldVal k % N := by
  induction t with
  | leaf b =>
    intro acc k hacc
    cases b <;> simp only [BitTree.powModFold, BitTree.foldVal]
    · calc
        (acc * acc) % N = ((acc % N) * (acc % N)) % N := by rw [Nat.mul_mod]
        _ = ((a ^ k % N) * (a ^ k % N)) % N := by rw [hacc]
        _ = (a ^ k * a ^ k) % N := by rw [← Nat.mul_mod]
        _ = a ^ (2 * k) % N := by rw [two_mul, pow_add]
    · calc
        (((acc * acc) % N) * a) % N = (((acc % N) * (acc % N) % N) * a) % N := by
          rw [← Nat.mul_mod]
        _ = (((a ^ k % N) * (a ^ k % N) % N) * a) % N := by rw [hacc]
        _ = ((a ^ k * a ^ k) * a) % N := by
          rw [← Nat.mul_mod, Nat.mod_mul_mod]
        _ = a ^ (2 * k + 1) % N := by rw [two_mul, pow_add, pow_add, pow_one]
  | node l r ihl ihr =>
    intro acc k hacc
    simp only [BitTree.powModFold, BitTree.foldVal, ite_self]
    exact ihr _ _ (by rw [ihl acc k hacc, Nat.mod_mod])

/-- Soundness of balanced-tree modular exponentiation: `t.powMod N a = a ^ t.val % N`. -/
@[simp]
theorem PosTree.powMod_eq (N a : ℕ) (t : PosTree) :
    t.powMod N a = a ^ t.val % N := by
  cases t with
  | one => simp [PosTree.powMod, PosTree.val]
  | bits t =>
    rw [PosTree.val_bits]
    exact BitTree.powModFold_eq N a t (a % N) 1 (by simp [pow_one])

/-- Every `PosTree` represents a strictly positive integer (`1 ≤ t.val`). -/
theorem PosTree.val_pos (t : PosTree) : 1 ≤ t.val := by
  have hfold : ∀ (b : BitTree) (acc : ℕ), 1 ≤ acc → 1 ≤ b.foldVal acc := by
    intro b
    induction b with
    | leaf bit => intro acc hacc; cases bit <;> simp; omega
    | node _ _ ihl ihr => intro acc hacc; exact ihr _ (ihl _ hacc)
  cases t with
  | one => decide
  | bits b => rw [PosTree.val_bits]; exact hfold b 1 le_rfl

/-- Builds a balanced `BitTree` representing the low `len` bits of `val` (`len ≥ 1`) in
logarithmic depth by dividing `val` at `2 ^ (len / 2)`. -/
@[expose]
def BitTree.ofNatAux : ℕ → ℕ → ℕ → BitTree
  | 0, _, val => .leaf (val % 2 == 1)
  | fuel + 1, len, val =>
    if len ≤ 1 then .leaf (val % 2 == 1)
    else
      let rlen := len / 2
      let llen := len - rlen
      let base := 2 ^ rlen
      .node (BitTree.ofNatAux fuel llen (val / base)) (BitTree.ofNatAux fuel rlen (val % base))

/-- Converts a positive integer `k` with `Nat.log2 k = len` into a balanced `PosTree` without
evaluating `Nat.log2` in the kernel (`k = 1` gives `.one`). -/
@[expose]
def PosTree.ofBits (len k : ℕ) : PosTree :=
  if len == 0 then .one
  else .bits (BitTree.ofNatAux len len k)

/-- Converts a positive integer `k` into a balanced `PosTree` (returning `.one` if `k ≤ 1`). -/
@[expose]
def PosTree.ofNat (k : ℕ) : PosTree :=
  if k ≤ 1 then .one
  else PosTree.ofBits (Nat.log2 k) k

/-! ### Recursive Lucas Primality Certificates -/

mutual

/-- A recursive Pratt / Lucas primality certificate:
* `.small p` certifies a prime `p < 877 ^ 2` via `ExplicitPrimeAbundancy.isPrimeSmall` or
  coprimality with `ExplicitPrimeAbundancy.primorial863`;
* `.lucas p a tFull factors` certifies `p` via base `a`, `tFull` encoding `p - 1`, and
  `factors` giving the prime-power factorization of `p - 1` together with `(p - 1) / q` for
  each prime factor `q`. -/
inductive LucasCert : Type where
  | small (p : ℕ) : LucasCert
  | lucas (p a : ℕ) (tFull : PosTree) (factors : LucasFactorList) : LucasCert
  deriving Repr

/-- Factor-list node in a `LucasCert`, storing `(subCert, exp, tSub, rest)` as a true mutual
inductive so structural recursion compiles without well-founded `Acc` overhead. -/
inductive LucasFactorList : Type where
  | nil : LucasFactorList
  | cons (cert : LucasCert) (exp : ℕ) (tSub : PosTree) (rest : LucasFactorList) :
      LucasFactorList
  deriving Repr

end

/-- Extracts the target candidate integer from a `LucasCert`. -/
@[expose]
def LucasCert.target : LucasCert → ℕ
  | .small p => p
  | .lucas p _ _ _ => p

@[simp, grind =]
theorem LucasCert.target_small (p : ℕ) : (LucasCert.small p).target = p := rfl

@[simp, grind =]
theorem LucasCert.target_lucas (p a : ℕ) (tFull : PosTree) (factors : LucasFactorList) :
    (LucasCert.lucas p a tFull factors).target = p := rfl

/-- Converts a `LucasFactorList` into an ordinary `List (ℕ × ℕ × PosTree)` of
`(q, exp, tSub)` triples. -/
@[expose]
def LucasFactorList.toTriples : LucasFactorList → List (ℕ × ℕ × PosTree)
  | .nil => []
  | .cons c e tSub rest => (c.target, e, tSub) :: rest.toTriples

mutual

/-- Executable boolean verifier for a `LucasCert`. -/
@[expose]
def LucasCert.check : LucasCert → Bool
  | .small p =>
    (decide (p < 877) && ExplicitPrimeAbundancy.isPrimeSmall p) ||
      (decide (863 < p && p < 877 * 877) && Nat.gcd p ExplicitPrimeAbundancy.primorial863 == 1)
  | .lucas p a tFull factors =>
    let r := factors.check p a
    decide (2 ≤ p) && (tFull.val == p - 1) && (tFull.powMod p a == 1) &&
      r.1 && (r.2 == p - 1)

/-- Checks a `LucasFactorList` against `(p, a)`, verifying every recursive sub-certificate,
positive exponent, `q * tSub.val = p - 1`, and `a ^ tSub.val % p ≠ 1`, while returning `∏ q ^ e`. -/
@[expose]
def LucasFactorList.check (p a : ℕ) : LucasFactorList → Bool × ℕ
  | .nil => (true, 1)
  | .cons c e tSub rest =>
    let q := c.target
    let okItem := c.check && decide (0 < e) && (q * tSub.val == p - 1) &&
      (tSub.powMod p a != 1)
    let r := rest.check p a
    (okItem && r.1, q ^ e * r.2)

end

/-- Single-step structural verifier for Lucas primality given already-certified prime factors
`factors : List (ℕ × ℕ × PosTree)` (avoiding `mutual` recursion overhead on deep chains). -/
@[expose]
def lucasStepCheck (p a : ℕ) (tFull : PosTree) (factors : List (ℕ × ℕ × PosTree)) : Bool :=
  let r := factors.foldr
    (fun entry acc ↦
      (decide (0 < entry.2.1) && (entry.1 * entry.2.2.val == p - 1) &&
        (entry.2.2.powMod p a != 1) && acc.1,
       entry.1 ^ entry.2.1 * acc.2))
    (true, 1)
  decide (2 ≤ p) && (tFull.val == p - 1) && (tFull.powMod p a == 1) &&
    r.1 && (r.2 == p - 1)

/-- Executable verifier for small primes `< 877 ^ 2` backed by `ExplicitPrimeAbundancy`. -/
@[expose]
def isSmallPrimeCert (p : ℕ) : Bool :=
  (decide (p < 877) && ExplicitPrimeAbundancy.isPrimeSmall p) ||
    (decide (863 < p && p < 877 * 877) && Nat.gcd p ExplicitPrimeAbundancy.primorial863 == 1)

/-- Soundness of `isSmallPrimeCert`: every `p` passing `isSmallPrimeCert` is prime. -/
theorem prime_of_isSmallPrimeCert {p : ℕ} (h : isSmallPrimeCert p = true) : p.Prime := by
  simp only [isSmallPrimeCert, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with ⟨hlt, hsm⟩ | ⟨⟨hlo, hhi⟩, hgcd⟩
  · exact (ExplicitPrimeAbundancy.isPrimeSmall_iff hlt).mp hsm
  · exact ExplicitPrimeAbundancy.prime_of_coprime_primorial863 hlo hhi hgcd

private theorem lucas_zmod_pow_eq_one_iff {p a k : ℕ} (hp2 : 2 ≤ p) :
    (a : ZMod p) ^ k = 1 ↔ a ^ k % p = 1 := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨hp2⟩
  have h1 : ((1 : ZMod p)).val = 1 := ZMod.val_one p
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [← Nat.cast_pow, ZMod.val_natCast, h1] at hv
    exact hv
  · intro h
    apply ZMod.val_injective p
    rw [← Nat.cast_pow, ZMod.val_natCast, h1]
    exact h

private theorem prime_dvd_triples_pow_prod {q : ℕ} (hq : q.Prime) :
    ∀ l : List (ℕ × ℕ × PosTree),
      (∀ entry ∈ l, entry.1.Prime) →
      q ∣ (l.map fun entry ↦ entry.1 ^ entry.2.1).prod →
      ∃ entry ∈ l, q = entry.1
  | [], _, hdvd => by
    simp only [List.map_nil, List.prod_nil] at hdvd
    exact absurd (Nat.dvd_one.mp hdvd) hq.ne_one
  | hd :: tl, hprimes, hdvd => by
    simp only [List.map_cons, List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with hhd | htl
    · have hp : hd.1.Prime := hprimes hd (List.mem_cons_self ..)
      have hq_dvd : q ∣ hd.1 := hq.dvd_of_dvd_pow hhd
      have heq : q = hd.1 := ((hp.dvd_iff_eq hq.ne_one).mp hq_dvd).symm
      exact ⟨hd, List.mem_cons_self .., heq⟩
    · obtain ⟨entry, hmem, heq⟩ :=
        prime_dvd_triples_pow_prod hq tl (fun x hx ↦ hprimes x (List.mem_cons_of_mem _ hx)) htl
      exact ⟨entry, List.mem_cons_of_mem _ hmem, heq⟩

private theorem lucasFold_spec (p a : ℕ) :
    ∀ l : List (ℕ × ℕ × PosTree),
      (l.foldr
        (fun entry acc ↦
          (decide (0 < entry.2.1) && (entry.1 * entry.2.2.val == p - 1) &&
            (entry.2.2.powMod p a != 1) && acc.1,
           entry.1 ^ entry.2.1 * acc.2))
        (true, 1)).1 = true →
      (∀ entry ∈ l, 0 < entry.2.1 ∧ entry.1 * entry.2.2.val = p - 1 ∧
        entry.2.2.powMod p a ≠ 1) ∧
      (l.foldr
        (fun entry acc ↦
          (decide (0 < entry.2.1) && (entry.1 * entry.2.2.val == p - 1) &&
            (entry.2.2.powMod p a != 1) && acc.1,
           entry.1 ^ entry.2.1 * acc.2))
        (true, 1)).2 = (l.map fun entry ↦ entry.1 ^ entry.2.1).prod
  | [], _ => ⟨fun _ hx ↦ by simp at hx, rfl⟩
  | hd :: tl, h => by
    simp only [List.foldr_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      bne_iff_ne] at h
    rcases h with ⟨⟨⟨he, hdiv⟩, hne⟩, htl⟩
    obtain ⟨ih_all, ih_prod⟩ := lucasFold_spec p a tl htl
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨he, hdiv, hne⟩
      · exact ih_all x hx'
    · simp only [List.foldr_cons, List.map_cons, List.prod_cons, ih_prod]

/-- Single-step Lucas primality theorem: if `factors` is a list of `(q, exp, tSub)` triples whose
first components are prime and `lucasStepCheck p a tFull factors = true`, then `p.Prime`. -/
theorem prime_of_lucasStepCheck {p a : ℕ} {tFull : PosTree}
    {factors : List (ℕ × ℕ × PosTree)}
    (hprimes : ∀ entry ∈ factors, entry.1.Prime)
    (hchk : lucasStepCheck p a tFull factors = true) : p.Prime := by
  dsimp only [lucasStepCheck] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hp2, htFull⟩, hpowFull⟩, hfac1⟩, hfacProd⟩
  obtain ⟨hall, hprod_eq⟩ := lucasFold_spec p a factors hfac1
  rw [PosTree.powMod_eq, htFull] at hpowFull
  have hpow_zmod : (a : ZMod p) ^ (p - 1) = 1 :=
    (lucas_zmod_pow_eq_one_iff hp2).mpr hpowFull
  refine lucas_primality p (a : ZMod p) hpow_zmod fun q hq hqd ↦ ?_
  have hq_prod : q ∣ (factors.map fun entry ↦ entry.1 ^ entry.2.1).prod := by
    rwa [← hprod_eq, hfacProd]
  obtain ⟨entry, hmem, rfl⟩ := prime_dvd_triples_pow_prod hq factors hprimes hq_prod
  obtain ⟨_, hmul_sub, hpow_sub⟩ := hall entry hmem
  have hsub_eq : entry.2.2.val = (p - 1) / entry.1 := by
    rw [← hmul_sub, Nat.mul_div_cancel_left _ hq.pos]
  rw [PosTree.powMod_eq, hsub_eq] at hpow_sub
  exact mt (lucas_zmod_pow_eq_one_iff hp2).mp hpow_sub

mutual

/-- Main soundness theorem for `LucasCert`: if `cert.check = true`, then `cert.target` is prime. -/
theorem LucasCert.prime : ∀ cert : LucasCert, cert.check = true → cert.target.Prime
  | .small p, h => prime_of_isSmallPrimeCert h
  | .lucas p a tFull factors, h => by
    have h' := h
    rw [LucasCert.check] at h'
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
    rcases h' with ⟨⟨⟨⟨hp2, htFull⟩, hpowFull⟩, hfac1⟩, hfacProd⟩
    obtain ⟨hall, hprod_eq⟩ := factors.check_spec p a hfac1
    rw [PosTree.powMod_eq, htFull] at hpowFull
    have hpow_zmod : (a : ZMod p) ^ (p - 1) = 1 :=
      (lucas_zmod_pow_eq_one_iff hp2).mpr hpowFull
    refine lucas_primality p (a : ZMod p) hpow_zmod fun q hq hqd ↦ ?_
    have hq_prod : q ∣ (factors.toTriples.map fun entry ↦ entry.1 ^ entry.2.1).prod := by
      rwa [← hprod_eq, hfacProd]
    obtain ⟨entry, hmem, rfl⟩ :=
      prime_dvd_triples_pow_prod hq factors.toTriples (fun x hx ↦ (hall x hx).1) hq_prod
    obtain ⟨_, _, hmul_sub, hpow_sub⟩ := hall entry hmem
    have hsub_eq : entry.2.2.val = (p - 1) / entry.1 := by
      rw [← hmul_sub, Nat.mul_div_cancel_left _ hq.pos]
    rw [PosTree.powMod_eq, hsub_eq] at hpow_sub
    exact mt (lucas_zmod_pow_eq_one_iff hp2).mp hpow_sub

private theorem LucasFactorList.check_spec (p a : ℕ) :
    ∀ l : LucasFactorList,
      (l.check p a).1 = true →
        (∀ entry ∈ l.toTriples, entry.1.Prime ∧ 0 < entry.2.1 ∧
          entry.1 * entry.2.2.val = p - 1 ∧ entry.2.2.powMod p a ≠ 1) ∧
        (l.check p a).2 = (l.toTriples.map fun entry ↦ entry.1 ^ entry.2.1).prod
  | .nil, _ => ⟨fun _ hx ↦ by simp [LucasFactorList.toTriples] at hx, rfl⟩
  | .cons c e tSub rest, h => by
    have h' := h
    rw [LucasFactorList.check] at h'
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h'
    rcases h' with ⟨⟨⟨⟨hc, he⟩, hdiv⟩, hne⟩, htl⟩
    have hc_prime : c.target.Prime := c.prime hc
    obtain ⟨ih_all, ih_prod⟩ := rest.check_spec p a htl
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rw [LucasFactorList.toTriples] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨hc_prime, he, hdiv, hne⟩
      · exact ih_all x hx'
    · rw [LucasFactorList.check, LucasFactorList.toTriples, List.map_cons, List.prod_cons, ih_prod]

end

/-- Helper converting an ordinary list of `(cert, exp, tSub)` triples into a `LucasFactorList`. -/
@[expose]
def LucasFactorList.ofList : List (LucasCert × ℕ × PosTree) → LucasFactorList
  | [] => .nil
  | (c, e, tSub) :: rest => .cons c e tSub (LucasFactorList.ofList rest)

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

/-- Positive witness: `1000003` is certified prime via a single-step `LucasCert` (`1000002 =
2 * 3 * 166667`, with base `a = 2`). -/
theorem prime_1000003 : Nat.Prime 1000003 := by
  let cert : LucasCert :=
    .lucas 1000003 2 (PosTree.ofNat 1000002) <|
      LucasFactorList.ofList
        [(.small 2, 1, PosTree.ofNat 500001),
         (.small 3, 1, PosTree.ofNat 333334),
         (.small 166667, 1, PosTree.ofNat 6)]
  exact cert.prime rfl

/-- Positive witness: the 50-bit prime `1082987312549587` is certified prime in Lean under
standard Lean axioms via two-step `lucasStepCheck`. -/
theorem prime_1082987312549587 : Nat.Prime 1082987312549587 := by
  have h439 : Nat.Prime 439249897 := by
    refine prime_of_lucasStepCheck (p := 439249897) (a := 5)
      (tFull := PosTree.ofBits 28 439249896)
      (factors :=
        [(2, 3, PosTree.ofBits 27 219624948),
         (3, 2, PosTree.ofBits 27 146416632),
         (1103, 1, PosTree.ofBits 18 398232),
         (5531, 1, PosTree.ofBits 16 79416)]) ?_ rfl
    intro entry hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> exact prime_of_isSmallPrimeCert rfl
  refine prime_of_lucasStepCheck (p := 1082987312549587) (a := 5)
    (tFull := PosTree.ofBits 49 1082987312549586)
    (factors :=
      [(2, 1, PosTree.ofBits 48 541493656274793),
       (3, 1, PosTree.ofBits 48 360995770849862),
       (163, 1, PosTree.ofBits 42 6644093942022),
       (2521, 1, PosTree.ofBits 38 429586399266),
       (439249897, 1, PosTree.ofBits 21 2465538)]) ?_ rfl
  intro entry hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact prime_of_isSmallPrimeCert rfl
  · exact prime_of_isSmallPrimeCert rfl
  · exact prime_of_isSmallPrimeCert rfl
  · exact prime_of_isSmallPrimeCert rfl
  · exact h439

/-- Sharpness witness: the Carmichael number `561 = 3 * 11 * 17` satisfies `a ^ 560 = 1` in
`ZMod 561` for every coprime base (e.g. `a = 2`), showing that Fermat's test without checking
all prime divisors of `p - 1` cannot certify primality. -/
theorem carmichael_561_not_prime :
    ((2 : ZMod 561) ^ 560 = 1) ∧ ¬ Nat.Prime 561 := by
  have hcast : (2 : ZMod 561) = ((2 : ℕ) : ZMod 561) := rfl
  refine ⟨?_, fun hp ↦ absurd (hp.eq_one_or_self_of_dvd 3 ⟨187, rfl⟩) (by decide)⟩
  rw [hcast, lucas_zmod_pow_eq_one_iff (by decide : 2 ≤ 561)]
  have hval : (PosTree.ofNat 560).val = 560 := rfl
  rw [← hval, ← PosTree.powMod_eq 561 2 (PosTree.ofNat 560)]
  rfl

/-- Sharpness witness: `91 = 7 * 13` satisfies `(3 : ZMod 91) ^ 90 = 1` and
`(3 : ZMod 91) ^ (90 / 2) ≠ 1`, failing only at the odd prime factors (`q = 3, 5`) of `90`,
showing that omitting prime divisors of `p - 1` breaks Lucas soundness. -/
theorem composite_91_lucas_order_sharpness :
    (3 : ZMod 91) ^ 90 = 1 ∧ (3 : ZMod 91) ^ (90 / 2) ≠ 1 ∧
      (3 : ZMod 91) ^ (90 / 3) = 1 ∧ ¬ Nat.Prime 91 :=
  ⟨by decide, by decide, by decide,
   fun hp ↦ absurd (hp.eq_one_or_self_of_dvd 7 ⟨13, rfl⟩) (by decide)⟩

end PaperLib.NumberTheory.Prime
