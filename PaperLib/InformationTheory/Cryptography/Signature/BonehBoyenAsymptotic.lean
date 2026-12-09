/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import PaperLib.InformationTheory.Cryptography.PolynomialCommitment.KZG
public import PaperLib.InformationTheory.Cryptography.PolynomialCommitment.KZGAsymptotic
public import PaperLib.InformationTheory.Cryptography.Signature.BonehBoyen

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible
import Mathlib.Algebra.Field.ZMod

/-!
# Asymptotic Strict-PPT Security of Weak Boneh–Boyen Signatures Under `t`-SDH

This module establishes uniform strict-PPT asymptotic `sEUF-wCMA` security of the Weak
Boneh–Boyen (`wBB`) signature scheme (Boneh–Boyen, EUROCRYPT 2004 §3; *Journal of Cryptology*
2008 §3) under `KZG.TSDH` over any `Cslib.Crypto.PairingGroupFamily`, matching the Layer-B
pattern of `PaperLib.InformationTheory.Cryptography.PolynomialCommitment.KZGAsymptotic`.

## Main definitions

- `polyMulLinearMod`, `wbbPolyCoeffsMod`, `polyQuotNegMod`, `listToPoly`, `msmWord`: computable
  little-endian polynomial multiplication, Horner synthetic division, and length-capped
  multi-scalar multiplication over prime-order group encodings.
- `sampleUnitModNat`: strict-PPT approximate uniform unit sampler on `(ZMod q)ˣ` within
  statistical distance `1 / 2 ^ n` (avoiding any `1 / q` loss).
- `WBBWordForger`, `WBBWordForger.IsPPT`, `wbbWordWcmaGame`: word-level two-stage `sEUF-wCMA`
  forgers and game.
- `wbbSimWords`, `wbbExtractWord`, `wbbToSDHWord`: computable word-level reduction to
  `KZG.tSDHGame`.

## Main results

- `isPPTOn_wbbToSDHWord`: uniform strict-PPT preservation (with no computability assumption on
  `t : P.G₀.Desc → ℕ`).
- `succProbability_wbbWordWcmaGame_le_tSDHGame`: concrete bound with loss at most `1 / 2 ^ n`.
- `negligible_wbbWordWcmaGame_of_tSDH`: asymptotic `sEUF-wCMA` security under `KZG.TSDH`.

## References

- D. Boneh and X. Boyen, *Short Signatures Without Random Oracles*, EUROCRYPT 2004, LNCS 3027,
  pp. 56–73, doi:10.1007/978-3-540-24676-3_4; *Journal of Cryptology* 21(2), 149–177 (2008),
  doi:10.1007/s00145-007-9005-7.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.Signature.BonehBoyen

open Polynomial Finset Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open PaperLib.InformationTheory.Cryptography.PolynomialCommitment.KZG
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ## Word-Level Strict-PPT Asymptotic Security Under `KZG.TSDH` -/

section WordLevelWBB

/-- Multiply a little-endian polynomial coefficient list `cs` by `X + m` modulo `q`. -/
def polyMulLinearMod (q : ℕ) (cs : List ℕ) (m : ℕ) : List ℕ :=
  (0 :: cs).zipIdx.map fun p => (p.1 + cs.getD p.2 0 * (m % q)) % q

/-- Compute the little-endian coefficient list of `∏_{m ∈ ms} (X + m)` modulo `q` (guarding
`q = 0` so intermediate accumulator sizes stay bounded on all inputs). -/
def wbbPolyCoeffsMod (q : ℕ) (ms : List ℕ) : List ℕ :=
  (if q == 0 then [] else ms).foldl (polyMulLinearMod q) (if q == 0 then [] else [1 % q])

/-- Synthetic division (Horner scheme) of a little-endian coefficient list `cs` by `X + m` modulo
`q`, returning `(quotientCoeffs, remainder)` with `quotientCoeffs` in little-endian order. -/
def polyQuotNegMod (q : ℕ) (cs : List ℕ) (m : ℕ) : List ℕ × ℕ :=
  let rev := cs.reverse
  let negM := (q - m % q) % q
  let tail := if q == 0 then [] else rev.drop 1
  let init : ℕ × List ℕ := if q == 0 then (0, []) else (rev.getD 0 0 % q, [])
  let res := tail.foldl (fun (st : ℕ × List ℕ) c =>
    ((c + negM * st.1) % q, st.1 :: st.2)) init
  if q == 0 then ([], 0) else (res.2, res.1)

/-- Convert a little-endian coefficient list `cs : List ℕ` into a polynomial over `ZMod q`. -/
noncomputable def listToPoly (q : ℕ) (cs : List ℕ) : Polynomial (ZMod q) :=
  ∑ j : Fin cs.length, Polynomial.C (cs[j] : ZMod q) * Polynomial.X ^ j.1

private theorem coeff_listToPoly (q : ℕ) (cs : List ℕ) (k : ℕ) :
    (listToPoly q cs).coeff k = ((cs.getD k 0 : ℕ) : ZMod q) := by
  classical
  have hsum : (listToPoly q cs).coeff k =
      ∑ j : Fin cs.length,
        (Polynomial.C (cs[j] : ZMod q) * Polynomial.X ^ j.1).coeff k := by
    simpa only [listToPoly, Polynomial.lcoeff_apply] using
      map_sum (Polynomial.lcoeff (ZMod q) k)
        (fun j : Fin cs.length => Polynomial.C (cs[j] : ZMod q) * Polynomial.X ^ j.1) Finset.univ
  rw [hsum]
  simp only [coeff_C_mul_X_pow]
  by_cases hk : k < cs.length
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp [List.getD_eq_getElem?_getD, hk]
    · intro j _ hj; simp [show k ≠ j.1 from fun h => hj (Fin.ext h.symm)]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]
    · intro j _; simp [show k ≠ j.1 from fun h => hk (h ▸ j.2)]

private theorem listToPoly_nil (q : ℕ) : listToPoly q [] = 0 := by simp [listToPoly]

private theorem listToPoly_cons (q : ℕ) (c : ℕ) (cs : List ℕ) :
    listToPoly q (c :: cs) = Polynomial.C (c : ZMod q) + Polynomial.X * listToPoly q cs := by
  ext k
  cases k <;> simp [coeff_listToPoly, Polynomial.coeff_X_mul]

private theorem listToPoly_append_singleton (q : ℕ) (cs : List ℕ) (a : ℕ) :
    listToPoly q (cs ++ [a]) =
      listToPoly q cs + Polynomial.X ^ cs.length * Polynomial.C (a : ZMod q) := by
  induction cs with
  | nil => simp [listToPoly_cons, listToPoly_nil]
  | cons c rest ih =>
    rw [List.cons_append, listToPoly_cons, listToPoly_cons, ih, List.length_cons, pow_succ']
    ring

private theorem list_getD_of_le {α : Type*} (l : List α) (d : α) {k : ℕ} (hk : l.length ≤ k) :
    l.getD k d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]
  rfl

private theorem list_getD_of_lt {α : Type*} (l : List α) (d : α) {k : ℕ} (hk : k < l.length) :
    l.getD k d = l[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

private theorem natDegree_listToPoly_lt {q : ℕ} {cs : List ℕ} (hne : cs ≠ []) :
    (listToPoly q cs).natDegree ≤ cs.length - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [coeff_listToPoly, list_getD_of_le cs 0 (by
    have := List.length_pos_of_ne_nil hne; omega), Nat.cast_zero]

private theorem listToPoly_polyMulLinearMod (q : ℕ) (cs : List ℕ) (m : ℕ) :
    listToPoly q (polyMulLinearMod q cs m) =
      listToPoly q cs * (Polynomial.X + Polynomial.C (m : ZMod q)) := by
  ext k
  rw [coeff_listToPoly, mul_add, coeff_add, mul_comm _ Polynomial.X, coeff_mul_C, coeff_listToPoly]
  unfold polyMulLinearMod
  by_cases hk : k < cs.length + 1
  · rw [list_getD_of_lt _ 0 (by simp; omega)]
    simp only [List.getElem_map, List.getElem_zipIdx, zero_add, ZMod.natCast_mod, Nat.cast_add,
      Nat.cast_mul]
    cases k with
    | zero => simp [coeff_listToPoly]
    | succ k =>
      simp only [List.getElem_cons_succ, Polynomial.coeff_X_mul, coeff_listToPoly]
      rw [list_getD_of_lt cs 0 (k := k) (by omega)]
  · rw [list_getD_of_le _ 0 (by simp; omega), Nat.cast_zero]
    cases k with
    | zero => omega
    | succ k =>
      simp only [Polynomial.coeff_X_mul, coeff_listToPoly,
        list_getD_of_le cs 0 (k := k) (by omega), list_getD_of_le cs 0 (k := k + 1) (by omega),
        Nat.cast_zero, zero_mul, add_zero]

private theorem wbbPolyCoeffsMod_spec {q : ℕ} (hq : 0 < q) (ms : List ℕ) :
    listToPoly q (wbbPolyCoeffsMod q ms) =
      (ms.map fun (m : ℕ) => Polynomial.X + Polynomial.C (m : ZMod q)).prod ∧
    (wbbPolyCoeffsMod q ms).length = ms.length + 1 ∧
    ∀ a ∈ wbbPolyCoeffsMod q ms, a < q := by
  have hfold : ∀ (l acc : List ℕ), (∀ a ∈ acc, a < q) →
      listToPoly q (l.foldl (polyMulLinearMod q) acc) =
        listToPoly q acc * (l.map fun (m : ℕ) => Polynomial.X + Polynomial.C (m : ZMod q)).prod ∧
      (l.foldl (polyMulLinearMod q) acc).length = acc.length + l.length ∧
      ∀ a ∈ l.foldl (polyMulLinearMod q) acc, a < q := by
    intro l
    induction l with
    | nil => intro acc h; exact ⟨by simp, by simp, h⟩
    | cons m rest ih =>
      intro acc hacc
      have hlt : ∀ a ∈ polyMulLinearMod q acc m, a < q := fun a ha => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact Nat.mod_lt _ hq
      obtain ⟨h1, h2, h3⟩ := ih _ hlt
      refine ⟨by simpa [List.foldl_cons, listToPoly_polyMulLinearMod, mul_assoc] using h1,
        by rw [List.foldl_cons, h2]; simp [polyMulLinearMod]; omega, h3⟩
  have hne : (q == 0) = false := beq_false_of_ne hq.ne'
  unfold wbbPolyCoeffsMod
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨h1, h2, h3⟩ := hfold ms [1 % q] fun a ha => by
    rw [List.mem_singleton.mp ha]; exact Nat.mod_lt 1 hq
  have hinit : listToPoly q [1 % q] = 1 := by
    simp [listToPoly_cons, listToPoly_nil, ZMod.natCast_mod]
  exact ⟨by rwa [hinit, one_mul] at h1, by simp at h2; omega, h3⟩

private theorem eval_prod_X_add_C {α F : Type*} [Field F] (f : α → F) (ms : List α) (x : F) :
    ((ms.map fun m => Polynomial.X + Polynomial.C (f m)).prod).eval x =
      (ms.map fun m => x + f m).prod := by
  induction ms with
  | nil => simp
  | cons m rest ih => simp [eval_mul, ih]

private theorem polyQuotNegMod_fold_spec {q : ℕ} (hq : 0 < q) (m : ℕ)
    (rest : List ℕ) (rem : ℕ) (qs : List ℕ) :
    let negM := (q - m % q) % q
    let res := rest.foldl (fun (st : ℕ × List ℕ) c =>
      ((c + negM * st.1) % q, st.1 :: st.2)) (rem, qs)
    listToPoly q res.2 * (Polynomial.X + Polynomial.C (m : ZMod q)) +
        Polynomial.C (res.1 : ZMod q) =
      listToPoly q rest.reverse +
        Polynomial.X ^ rest.length *
          (listToPoly q qs * (Polynomial.X + Polynomial.C (m : ZMod q)) +
            Polynomial.C (rem : ZMod q)) := by
  have hneg : (((q - m % q) % q : ℕ) : ZMod q) = -(m : ZMod q) := by
    rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt (Nat.mod_lt m hq)),
      ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
  induction rest generalizing rem qs with
  | nil => simp [listToPoly_nil]
  | cons c rest ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.length_cons]
    rw [ih, listToPoly_append_singleton, List.length_reverse, listToPoly_cons, ZMod.natCast_mod,
      Nat.cast_add, Nat.cast_mul, hneg, map_add, map_mul, map_neg, pow_succ]
    ring

private theorem polyQuotNegMod_fold_inv {q : ℕ} (hq : 0 < q) (m : ℕ)
    (rest : List ℕ) (rem : ℕ) (qs : List ℕ) (hrem : rem < q) (hqs : ∀ a ∈ qs, a < q) :
    let negM := (q - m % q) % q
    let res := rest.foldl (fun (st : ℕ × List ℕ) c =>
      ((c + negM * st.1) % q, st.1 :: st.2)) (rem, qs)
    res.1 < q ∧ res.2.length = qs.length + rest.length ∧ ∀ a ∈ res.2, a < q := by
  induction rest generalizing rem qs with
  | nil => exact ⟨hrem, by simp, hqs⟩
  | cons c rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨h1, h2, h3⟩ := ih _ (rem :: qs) (Nat.mod_lt _ hq) fun a ha =>
      (List.mem_cons.mp ha).elim (· ▸ hrem) (hqs a)
    exact ⟨h1, by simp at h2 ⊢; omega, h3⟩

private theorem polyQuotNegMod_spec {q : ℕ} [Fact q.Prime] (cs : List ℕ) (m : ℕ) :
    let res := polyQuotNegMod q cs m
    listToPoly q res.1 = quotPoly (listToPoly q cs) (-(m : ZMod q)) ∧
      (res.2 : ZMod q) = (listToPoly q cs).eval (-(m : ZMod q)) ∧
      res.1.length ≤ cs.length := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have hne : (q == 0) = false := beq_false_of_ne hq.ne'
  have hdiv_len :
      listToPoly q (polyQuotNegMod q cs m).1 * (Polynomial.X + Polynomial.C (m : ZMod q)) +
          Polynomial.C ((polyQuotNegMod q cs m).2 : ZMod q) = listToPoly q cs ∧
        (polyQuotNegMod q cs m).1.length ≤ cs.length := by
    unfold polyQuotNegMod
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    cases hrev : cs.reverse with
    | nil =>
      have hcs : cs = [] := List.reverse_eq_nil_iff.mp hrev
      simp [hcs, listToPoly_nil]
    | cons top rest =>
      simp only [List.drop_succ_cons, List.drop_zero, List.getD_cons_zero]
      have hcs : rest.reverse ++ [top] = cs := by
        simpa [List.reverse_cons] using (congrArg List.reverse hrev).symm
      have hlen : rest.length + 1 = cs.length := by
        simpa [hrev] using List.length_reverse (as := cs)
      refine ⟨?_, ?_⟩
      · rw [polyQuotNegMod_fold_spec hq m rest (top % q) [], listToPoly_nil, zero_mul, zero_add,
          ZMod.natCast_mod, ← List.length_reverse (as := rest), ← listToPoly_append_singleton, hcs]
      · have hinv := (polyQuotNegMod_fold_inv hq m rest (top % q) [] (Nat.mod_lt _ hq)
          (by simp)).2.1
        simp only [List.length_nil, zero_add] at hinv; omega
  have hrem : ((polyQuotNegMod q cs m).2 : ZMod q) = (listToPoly q cs).eval (-(m : ZMod q)) := by
    have hev := congrArg (Polynomial.eval (-(m : ZMod q))) hdiv_len.1
    simpa [eval_add, eval_mul, eval_X, eval_C] using hev
  refine ⟨?_, hrem, hdiv_len.2⟩
  apply mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero (-(m : ZMod q)))
  rw [quotPoly_mul_X_sub_C, map_neg, sub_neg_eq_add, ← hrem]
  linear_combination hdiv_len.1

/-- Length-capped multi-scalar multiplication on encoded group elements. On canonical encodings
whose length is at most `cap`, `.take cap` is a no-op; on arbitrary words it gives a uniform
polynomial accumulator bound for `ComputableInPolyTime.foldlWith`. -/
def msmWord (addOp : List Bool × List Bool → List Bool)
    (smulOp : ℕ × List Bool → List Bool) (zeroWord : List Bool) (cap : ℕ)
    (coeffs : List ℕ) (powers : List (List Bool)) : List Bool :=
  coeffs.zipIdx.foldl (fun acc p =>
    (addOp (acc, smulOp (p.1, powers.getD p.2 zeroWord))).take cap) zeroWord

private theorem msmWord_encode {F : PrimeOrderGroupFamily} (d : F.Desc) {cap : ℕ}
    (hcap : ∀ x : F.Carrier d, (F.encode d x).length ≤ cap)
    (coeffs : List ℕ) (powers : List (F.Carrier d)) (hlen : coeffs.length ≤ powers.length) :
    msmWord (fun p => F.add (d, p.1, p.2)) (fun p => F.smul (d, p.1, p.2))
      (F.encode d 0) cap coeffs (powers.map (F.encode d)) =
      F.encode d (∑ j : Fin coeffs.length,
        (coeffs[j] : ZMod (F.order d)) • powers[j.1]'(lt_of_lt_of_le j.2 hlen)) := by
  have hgen : ∀ (l : List ℕ) (k : ℕ) (acc : F.Carrier d) (hl : k + l.length ≤ powers.length),
      (l.zipIdx k).foldl (fun w p =>
        (F.add (d, w, F.smul (d, p.1, (powers.map (F.encode d)).getD p.2 (F.encode d 0)))).take cap)
        (F.encode d acc) =
      F.encode d (acc + ∑ j : Fin l.length,
        (l[j] : ZMod (F.order d)) • powers[k + j.1]'(by omega)) := by
    intro l
    induction l with
    | nil => simp
    | cons c rest ih =>
      intro k acc hl
      simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons] at hl ⊢
      have hget : (powers.map (F.encode d)).getD k (F.encode d 0) =
          F.encode d (powers[k]'(by omega)) := by
        rw [list_getD_of_lt _ _ (by simp; omega), List.getElem_map]
      rw [hget, F.smul_encode, F.add_encode, List.take_of_length_le (hcap _),
        ih (k + 1) _ (by omega)]
      congr 1
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, add_assoc]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      exact getElem_congr_idx (by omega)
  simpa [msmWord] using hgen coeffs 0 0 (by simpa using hlen)

private theorem eval_listToPoly {q : ℕ} (coeffs : List ℕ) (α : ZMod q) :
    (listToPoly q coeffs).eval α =
      ∑ j : Fin coeffs.length, (coeffs[j] : ZMod q) * α ^ j.1 := by
  rw [listToPoly, ← Polynomial.coe_evalRingHom, map_sum]
  simp [Polynomial.coe_evalRingHom]

private theorem msmWord_honestG₀ (P : PairingGroupFamily) (d : P.G₀.Desc) (t : ℕ)
    (α : ZMod (P.G₀.order d)) {cap : ℕ}
    (hcap : ∀ x : P.G₀.Carrier d, (P.G₀.encode d x).length ≤ cap)
    (coeffs : List ℕ) (hlen : coeffs.length ≤ t + 1) :
    msmWord (fun p => P.G₀.add (d, p.1, p.2)) (fun p => P.G₀.smul (d, p.1, p.2))
      (P.G₀.encode d 0) cap coeffs (honestSRSWords P d t α).1 =
      P.G₀.encode d (commitPoly (honestSRS (P.G₀.generator d) (P.G₁.generator d) t α)
        (listToPoly (P.G₀.order d) coeffs)) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let powers := (List.range (t + 1)).map fun j => α ^ j • P.G₀.generator d
  have hmap : (honestSRSWords P d t α).1 = powers.map (P.G₀.encode d) := by
    simp [honestSRSWords, powers, List.map_map, Function.comp_def]
  have hdeg : (listToPoly (P.G₀.order d) coeffs).natDegree ≤ t := by
    cases coeffs with
    | nil => simp [listToPoly_nil]
    | cons c cs =>
      exact (natDegree_listToPoly_lt (List.cons_ne_nil c cs)).trans (by
        simp only [List.length_cons] at hlen ⊢; omega)
  rw [hmap, msmWord_encode d hcap coeffs powers (by simp [powers, hlen]),
    commitPoly_honestSRS _ _ α hdeg, eval_listToPoly, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [powers, smul_smul]

private theorem msmWord_honestG₁ (P : PairingGroupFamily) (d : P.G₀.Desc) (t : ℕ)
    (α : ZMod (P.G₀.order d)) {cap : ℕ}
    (hcap : ∀ x : P.G₁.Carrier d, (P.G₁.encode d x).length ≤ cap)
    (coeffs : List ℕ) (hlen : coeffs.length ≤ t + 2) :
    msmWord (fun p => P.G₁.add (d, p.1, p.2)) (fun p => P.G₁.smul (d, p.1, p.2))
      (P.G₁.encode d 0) cap coeffs (honestSRSWords P d t α).2 =
      P.G₁.encode d (commitPolyG₂ (honestSRS (P.G₀.generator d) (P.G₁.generator d) t α)
        (listToPoly (P.G₀.order d) coeffs)) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let powers := (List.range (t + 2)).map fun j => α ^ j • P.G₁.generator d
  have hmap : (honestSRSWords P d t α).2 = powers.map (P.G₁.encode d) := by
    simp [honestSRSWords, powers, List.map_map, Function.comp_def]
  have hdeg : (listToPoly (P.G₀.order d) coeffs).natDegree ≤ t + 1 := by
    cases coeffs with
    | nil => simp [listToPoly_nil]
    | cons c cs =>
      exact (natDegree_listToPoly_lt (List.cons_ne_nil c cs)).trans (by
        simp only [List.length_cons] at hlen ⊢; omega)
  rw [hmap, msmWord_encode (F := P.G₁.toFamily) d hcap coeffs powers (by simp [powers, hlen]),
    commitPolyG₂_honestSRS _ _ α hdeg, eval_listToPoly, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [powers, smul_smul]

private theorem nat_enc_length_le_of_lt {a q : ℕ} (ha : a < q) :
    (encNat a).length ≤ (encNat q).length := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size (le_of_lt ha)

private theorem polyBounded_of_le {α : Type*} {size B : α → ℕ} (c k : ℕ)
    (h : ∀ x, B x ≤ c * (size x + 1) ^ k) : PolyBounded size B :=
  ⟨fun n => c * (n + 1) ^ k, Cslib.polynomiallyBounded_iff_le.mpr ⟨c, k, fun _ => le_rfl⟩, h⟩

private theorem computableInPolyTime_unary_pow {α : Type} {enc : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f enc encUnary) :
    ∀ k : ℕ, ComputableInPolyTime (fun x => (f x) ^ k) enc encUnary
  | 0 => .const 1
  | k + 1 => by
    have h := (computableInPolyTime_unary_pow hf k).unary_mul' hf
    convert h using 1; funext x; rw [pow_succ]

private theorem computableInPolyTime_polyMulLinearMod :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => polyMulLinearMod p.1.1 p.1.2 p.2)
      (encPair (encPair encNat (encList encNat)) encNat) (encList encNat) := by
  unfold polyMulLinearMod
  let encA := encPair (encPair encNat (encList encNat)) encNat
  have hcs0 : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => p.1.2) encA (encList encNat) := by
    fun_prop
  have hlist : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => (0 :: p.1.2).zipIdx)
      encA (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp
      ((ComputableInPolyTime.cons encNat).comp ((ComputableInPolyTime.const 0).prod hcs0))
  refine ComputableInPolyTime.mapWithInput hlist ?_
  have hq : ComputableInPolyTime (fun x : ((ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => x.1.1.1)
      (encPair encA (encPair encNat encUnary)) encNat := by fun_prop
  have hcs : ComputableInPolyTime (fun x : ((ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => x.1.1.2)
      (encPair encA (encPair encNat encUnary)) (encList encNat) := by fun_prop
  have hm : ComputableInPolyTime (fun x : ((ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => x.1.2)
      (encPair encA (encPair encNat encUnary)) encNat := by fun_prop
  have ha : ComputableInPolyTime (fun x : ((ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => x.2.1)
      (encPair encA (encPair encNat encUnary)) encNat := by fun_prop
  have hj : ComputableInPolyTime (fun x : ((ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => x.2.2)
      (encPair encA (encPair encNat encUnary)) encUnary := by fun_prop
  exact ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add' ha
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.listGetDWithInput hcs hj 0)
        (ComputableInPolyTime.binary_mod' hm hq))) hq

private theorem computableInPolyTime_isZeroNat {α : Type} {enc : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun x => f x == 0) enc encBool :=
  hf.beq (.const 0)

private theorem computableInPolyTime_wbbPolyCoeffsMod :
    ComputableInPolyTime (fun p : ℕ × List ℕ => wbbPolyCoeffsMod p.1 p.2)
      (encPair encNat (encList encNat)) (encList encNat) := by
  unfold wbbPolyCoeffsMod
  have hq : ComputableInPolyTime (fun p : ℕ × List ℕ => p.1)
      (encPair encNat (encList encNat)) encNat := by fun_prop
  have hms : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2)
      (encPair encNat (encList encNat)) (encList encNat) := by fun_prop
  have hz := computableInPolyTime_isZeroNat hq
  have hlist := ComputableInPolyTime.ite hz (.const ([] : List ℕ)) hms
  have h1q := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.const 1) hq
  have hinit := ComputableInPolyTime.ite hz (.const ([] : List ℕ))
    ((ComputableInPolyTime.cons encNat).comp (h1q.prod (ComputableInPolyTime.const [])))
  let B : ℕ × List ℕ → ℕ := fun p =>
    ((encPair encNat (encList encNat) p).length + 1) *
      (2 * (encPair encNat (encList encNat) p).length + 1)
  have hB : PolyBounded (fun p : ℕ × List ℕ => (encPair encNat (encList encNat) p).length) B :=
    polyBounded_of_le 3 2 fun p => by dsimp only [B]; nlinarith
  refine ComputableInPolyTime.foldlWith hq hlist hinit computableInPolyTime_polyMulLinearMod hB ?_
  intro p i _
  by_cases hq0 : p.1 = 0
  · simp [hq0, encList_nil]
  · have hqpos : 0 < p.1 := Nat.pos_of_ne_zero hq0
    have hne : (p.1 == 0) = false := beq_false_of_ne hq0
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hsp := wbbPolyCoeffsMod_spec hqpos (p.2.take i)
    unfold wbbPolyCoeffsMod at hsp
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hsp
    have hq_len : (encNat p.1).length ≤ (encPair encNat (encList encNat) p).length := by
      simp [encPair_apply, List.length_append, length_frame]; omega
    have hl_len : p.2.length ≤ (encPair encNat (encList encNat) p).length :=
      (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.2).trans (by
        simp [encPair_apply, List.length_append, length_frame])
    refine (length_encList_le encNat _ fun a ha =>
      (nat_enc_length_le_of_lt (hsp.2.2 a ha)).trans hq_len).trans ?_
    refine Nat.mul_le_mul_right _ ?_
    rw [hsp.2.1, List.length_take]; omega

private theorem computableInPolyTime_polyQuotNegMod :
    ComputableInPolyTime (fun p : ℕ × List ℕ × ℕ => polyQuotNegMod p.1 p.2.1 p.2.2)
      (encPair encNat (encPair (encList encNat) encNat)) (encPair (encList encNat) encNat) := by
  unfold polyQuotNegMod
  let encIn := encPair encNat (encPair (encList encNat) encNat)
  have hq : ComputableInPolyTime (fun p : ℕ × List ℕ × ℕ => p.1) encIn encNat := by fun_prop
  have hcs : ComputableInPolyTime (fun p : ℕ × List ℕ × ℕ => p.2.1) encIn (encList encNat) := by
    fun_prop
  have hm : ComputableInPolyTime (fun p : ℕ × List ℕ × ℕ => p.2.2) encIn encNat := by fun_prop
  have hz := computableInPolyTime_isZeroNat hq
  have hrev := (ComputableInPolyTime.listReverse encNat).comp hcs
  have hnegM : ComputableInPolyTime (fun p : ℕ × List ℕ × ℕ => (p.1 - p.2.2 % p.1) % p.1)
      encIn encNat := .binary_mod' (.binary_sub' hq (.binary_mod' hm hq)) hq
  have htail := ComputableInPolyTime.ite hz (.const ([] : List ℕ))
    (ComputableInPolyTime.listDropWithInput hrev (.const 1))
  have hheadMod := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.listGetDWithInput hrev (.const 0) 0) hq
  have hinit : ComputableInPolyTime
      (fun p : ℕ × List ℕ × ℕ =>
        if (p.1 == 0) = true then ((0 : ℕ), ([] : List ℕ))
        else (p.2.1.reverse.getD 0 0 % p.1, [])) encIn (encPair encNat (encList encNat)) :=
    ComputableInPolyTime.ite hz (.const ((0 : ℕ), ([] : List ℕ)))
      (hheadMod.prod (ComputableInPolyTime.const []))
  have hstep : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ =>
        ((x.2 + x.1.1.2 * x.1.2.1) % x.1.1.1, x.1.2.1 :: x.1.2.2))
      (encPair (encPair (encPair encNat encNat) (encPair encNat (encList encNat))) encNat)
      (encPair encNat (encList encNat)) := by
    let encStep :=
      encPair (encPair (encPair encNat encNat) (encPair encNat (encList encNat))) encNat
    have h1 : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ => x.1.1.1) encStep encNat := by fun_prop
    have h2 : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ => x.1.1.2) encStep encNat := by fun_prop
    have h3 : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ => x.1.2.1) encStep encNat := by fun_prop
    have h4 : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ => x.1.2.2) encStep (encList encNat) := by fun_prop
    have h5 : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ => x.2) encStep encNat := by fun_prop
    exact (ComputableInPolyTime.binary_mod' (.binary_add' h5 (.binary_mul' h2 h3)) h1).prod
      ((ComputableInPolyTime.cons encNat).comp (h3.prod h4))
  let B : ℕ × List ℕ × ℕ → ℕ := fun p =>
    2 * (encIn p).length + 1 + (encIn p).length * (2 * (encIn p).length + 1)
  have hB : PolyBounded (fun p : ℕ × List ℕ × ℕ => (encIn p).length) B :=
    polyBounded_of_le 4 2 fun p => by dsimp only [B]; nlinarith
  have hfold := ComputableInPolyTime.foldlWith (encA := encNat)
    (step := fun (par : ℕ × ℕ) (st : ℕ × List ℕ) (c : ℕ) =>
      ((c + par.2 * st.1) % par.1, st.1 :: st.2))
    (hq.prod hnegM) htail hinit hstep hB (by
    intro p i _
    by_cases hq0 : p.1 = 0
    · simp [hq0, encPair_apply, encNat_apply, encList_nil, B]; omega
    · have hqpos : 0 < p.1 := Nat.pos_of_ne_zero hq0
      have hne : (p.1 == 0) = false := beq_false_of_ne hq0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      simp only [Function.comp_def]
      set res := ((p.2.1.reverse.drop 1).take i).foldl
        (fun (st : ℕ × List ℕ) c => ((c + (p.1 - p.2.2 % p.1) % p.1 * st.1) % p.1, st.1 :: st.2))
        (p.2.1.reverse.getD 0 0 % p.1, [])
      have hinv : res.1 < p.1 ∧ res.2.length = [].length + ((p.2.1.reverse.drop 1).take i).length ∧
          ∀ a ∈ res.2, a < p.1 :=
        polyQuotNegMod_fold_inv hqpos p.2.2 ((p.2.1.reverse.drop 1).take i)
          (p.2.1.reverse.getD 0 0 % p.1) [] (Nat.mod_lt _ hqpos) (by simp)
      obtain ⟨hr, hl, hmem⟩ := hinv
      have hq_len : (encNat p.1).length ≤ (encIn p).length := by
        simp [encIn, encPair_apply, List.length_append, length_frame]; omega
      have hcs_len : p.2.1.length ≤ (encIn p).length :=
        (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.2.1).trans (by
          simp [encIn, encPair_apply, List.length_append, length_frame]; omega)
      have hle1 : (encNat res.1).length ≤ (encIn p).length :=
        (nat_enc_length_le_of_lt hr).trans hq_len
      have hle2 : (encList encNat res.2).length ≤
          (encIn p).length * (2 * (encIn p).length + 1) := by
        refine (length_encList_le encNat res.2 fun a ha =>
          (nat_enc_length_le_of_lt (hmem a ha)).trans hq_len).trans ?_
        refine Nat.mul_le_mul_right _ ?_
        simp only [List.length_nil, zero_add, List.length_take, List.length_drop,
          List.length_reverse] at hl
        omega
      simp only [encPair_apply, List.length_append, length_frame, B]
      omega)
  have hswap : ComputableInPolyTime (fun p : ℕ × List ℕ => (p.2, p.1))
      (encPair encNat (encList encNat)) (encPair (encList encNat) encNat) := by fun_prop
  exact ComputableInPolyTime.ite hz (.const ([], 0)) (hswap.comp hfold)

private theorem computableInPolyTime_msmWord {F : PrimeOrderGroupFamily} (c k : ℕ) :
    ComputableInPolyTime
      (fun p : F.Desc × List ℕ × List (List Bool) =>
        msmWord (fun q => F.add (p.1, q.1, q.2)) (fun q => F.smul (p.1, q.1, q.2))
          (F.encode p.1 0) (c * ((F.encDesc p.1).length + 1) ^ k) p.2.1 p.2.2)
      (encPair F.encDesc (encPair (encList encNat) (encList encBits))) encBits := by
  unfold msmWord
  let encIn := encPair F.encDesc (encPair (encList encNat) (encList encBits))
  have hd : ComputableInPolyTime (fun p : F.Desc × List ℕ × List (List Bool) => p.1)
      encIn F.encDesc := by fun_prop
  have hcs : ComputableInPolyTime (fun p : F.Desc × List ℕ × List (List Bool) => p.2.1)
      encIn (encList encNat) := by fun_prop
  have hpows : ComputableInPolyTime (fun p : F.Desc × List ℕ × List (List Bool) => p.2.2)
      encIn (encList encBits) := by fun_prop
  have hcap : ComputableInPolyTime
      (fun p : F.Desc × List ℕ × List (List Bool) => c * ((F.encDesc p.1).length + 1) ^ k)
      encIn encUnary :=
    (ComputableInPolyTime.const c).unary_mul' (computableInPolyTime_unary_pow
      (((ComputableInPolyTime.encoding_length F.encDesc).comp hd).unary_add' (.const 1)) k)
  have hzero : ComputableInPolyTime
      (fun p : F.Desc × List ℕ × List (List Bool) => F.encode p.1 0) encIn encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd
  have hpar := (hd.prod hpows).prod (hzero.prod hcap)
  have hlist := (ComputableInPolyTime.zipIdx encNat).comp hcs
  let encP := encPair (encPair F.encDesc (encList encBits)) (encPair encBits encUnary)
  have hstep : ComputableInPolyTime
      (fun x : (((F.Desc × List (List Bool)) × (List Bool × ℕ)) × List Bool) × (ℕ × ℕ) =>
        (F.add (x.1.1.1.1, x.1.2,
          F.smul (x.1.1.1.1, x.2.1, x.1.1.1.2.getD x.2.2 x.1.1.2.1))).take x.1.1.2.2)
      (encPair (encPair encP encBits) (encPair encNat encUnary)) encBits := by
    let encStep := encPair (encPair encP encBits) (encPair encNat encUnary)
    have hd' : ComputableInPolyTime
        (fun x : (((F.Desc × List (List Bool)) × (List Bool × ℕ)) × List Bool) × (ℕ × ℕ) =>
          x.1.1.1.1) encStep F.encDesc := by fun_prop
    have hp' : ComputableInPolyTime
        (fun x : (((F.Desc × List (List Bool)) × (List Bool × ℕ)) × List Bool) × (ℕ × ℕ) =>
          x.1.1.1.2) encStep (encList encBits) := by fun_prop
    have hz' : ComputableInPolyTime
        (fun x : (((F.Desc × List (List Bool)) × (List Bool × ℕ)) × List Bool) × (ℕ × ℕ) =>
          x.1.1.2.1) encStep encBits := by fun_prop
    have hc' : ComputableInPolyTime
        (fun x : (((F.Desc × List (List Bool)) × (List Bool × ℕ)) × List Bool) × (ℕ × ℕ) =>
          x.1.1.2.2) encStep encUnary := by fun_prop
    have hacc : ComputableInPolyTime
        (fun x : (((F.Desc × List (List Bool)) × (List Bool × ℕ)) × List Bool) × (ℕ × ℕ) =>
          x.1.2) encStep encBits := by fun_prop
    have hcoef : ComputableInPolyTime
        (fun x : (((F.Desc × List (List Bool)) × (List Bool × ℕ)) × List Bool) × (ℕ × ℕ) =>
          x.2.1) encStep encNat := by fun_prop
    have hidx : ComputableInPolyTime
        (fun x : (((F.Desc × List (List Bool)) × (List Bool × ℕ)) × List Bool) × (ℕ × ℕ) =>
          x.2.2) encStep encUnary := by fun_prop
    have hget : ComputableInPolyTime
        (fun x : (((F.Desc × List (List Bool)) × (List Bool × ℕ)) × List Bool) × (ℕ × ℕ) =>
          x.1.1.1.2.getD x.2.2 x.1.1.2.1) encStep encBits := by
      have hlen := (ComputableInPolyTime.length_list encBits).comp hp'
      have hlt : ComputableInPolyTime
          (fun x : (((F.Desc × List (List Bool)) × (List Bool × ℕ)) × List Bool) × (ℕ × ℕ) =>
            decide (x.2.2 < x.1.1.1.2.length)) encStep encBool := by fun_prop
      have hite := ComputableInPolyTime.ite hlt (ComputableInPolyTime.listGetDWithInput hp' hidx [])
        hz'
      convert hite using 1
      funext x
      by_cases h : x.2.2 < x.1.1.1.2.length
      · simp only [decide_eq_true h, ↓reduceIte]
        rw [list_getD_of_lt _ _ h, list_getD_of_lt _ _ h]
      · simp only [decide_eq_false (not_lt.mpr (Nat.le_of_not_lt h)), Bool.false_eq_true,
          ↓reduceIte]
        exact list_getD_of_le _ _ (Nat.le_of_not_lt h)
    have hsm := PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd' hcoef hget
    have hadd := PrimeOrderGroupFamily.computableInPolyTime_add_comp hd' hacc hsm
    exact ComputableInPolyTime.bitsTake.comp (hadd.prod hc')
  obtain ⟨pz, hpz, hcz⟩ := hzero.polyBounded_length
  obtain ⟨cz, kz, hpz_le⟩ := Cslib.polynomiallyBounded_iff_le.mp hpz
  let B : F.Desc × List ℕ × List (List Bool) → ℕ := fun p =>
    max (cz * ((encIn p).length + 1) ^ kz) (c * ((encIn p).length + 1) ^ k)
  have hB : PolyBounded (fun p => (encIn p).length) B :=
    polyBounded_of_le (cz + c) (max kz k) fun p => by
      dsimp only [B]
      have h1 : ((encIn p).length + 1) ^ kz ≤ ((encIn p).length + 1) ^ max kz k :=
        Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have h2 : ((encIn p).length + 1) ^ k ≤ ((encIn p).length + 1) ^ max kz k :=
        Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      exact max_le
        ((Nat.mul_le_mul_left cz h1).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
        ((Nat.mul_le_mul_left c h2).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  refine ComputableInPolyTime.foldlWith (encA := encPair encNat encUnary)
    (step := fun (par : (F.Desc × List (List Bool)) × (List Bool × ℕ))
        (acc : List Bool) (el : ℕ × ℕ) =>
      (F.add (par.1.1, acc, F.smul (par.1.1, el.1, par.1.2.getD el.2 par.2.1))).take par.2.2)
    hpar hlist hzero hstep hB ?_
  intro p i _
  have hd_len : (F.encDesc p.1).length ≤ (encIn p).length := by
    simp [encIn, encPair_apply, List.length_append, length_frame]; omega
  have hgen : ∀ (l : List (ℕ × ℕ)) (w : List Bool),
      w.length ≤ B p →
      (l.foldl (fun acc q =>
        (F.add (p.1, acc, F.smul (p.1, q.1, p.2.2.getD q.2 (F.encode p.1 0)))).take
          (c * ((F.encDesc p.1).length + 1) ^ k)) w).length ≤ B p := by
    intro l
    induction l with
    | nil => intro w hw; exact hw
    | cons _ rest ih =>
      intro w _
      refine ih _ ((List.length_take_le _ _).trans (le_trans ?_ (le_max_right _ _)))
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)
  exact hgen _ _ (((hcz p).trans (hpz_le _)).trans (le_max_left _ _))

/-- Sample an approximately uniform unit `μ ∈ {1, ..., q - 1}` via `ProbComp.sampleModNat` using
`n + |encNat q|` fair coins. -/
noncomputable def sampleUnitModNat (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp ℕ :=
  (· + 1) <$> ProbComp.sampleModNat (n + (encNat (P.G₀.order d)).length) (P.G₀.order d - 1)

private theorem isPPTOn_sampleUnitModNat (P : PairingGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {n : γ → ℕ} {d : γ → P.G₀.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc) :
    IsPPTOn encIn encNat (fun a => sampleUnitModNat P (n a) (d a)) := by
  have hord := P.G₀.computableInPolyTime_order.comp hd
  have hmod := isPPTOn_sampleModNat
    (hn.unary_add' ((ComputableInPolyTime.encoding_length encNat).comp hord))
    (.binary_sub' hord (.const 1))
  exact hmod.map (.binary_add' ComputableInPolyTime.id' (.const 1))

private def unitOfZModPred {q : ℕ} [Fact q.Prime] (r : ZMod (q - 1)) : (ZMod q)ˣ :=
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  haveI : NeZero (q - 1) := ⟨by omega⟩
  Units.mk0 ((r.val + 1 : ℕ) : ZMod q) (by
    intro h0
    have hlt : r.val + 1 < q := by have := r.val_lt; omega
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
    omega)

private theorem unitOfZModPred_bijective {q : ℕ} [Fact q.Prime] :
    Function.Bijective (unitOfZModPred (q := q)) := by
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have : NeZero (q - 1) := ⟨by omega⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro r₁ r₂ h
    have hval := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q).val) h
    have h1 : r₁.val + 1 < q := by have := r₁.val_lt; omega
    have h2 : r₂.val + 1 < q := by have := r₂.val_lt; omega
    simp only [unitOfZModPred, Units.val_mk0, ZMod.val_natCast_of_lt h1,
      ZMod.val_natCast_of_lt h2] at hval
    exact ZMod.val_injective (q - 1) (by omega)
  · rw [ZMod.card, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]

private theorem advantage_bind_sampleUnit_le (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (k : (ZMod (P.G₀.order d))ˣ → Game) :
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    Game.advantage
      ((ProbComp.eval (sampleUnitModNat P n d)).bind fun μ =>
        k (if h : (μ : ZMod (P.G₀.order d)) ≠ 0 then Units.mk0 _ h else 1))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind k) ≤
      1 / 2 ^ n := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hq2 : 2 ≤ P.G₀.order d := (P.G₀.prime_order d).two_le
  have : NeZero (P.G₀.order d - 1) := ⟨by omega⟩
  let f : ZMod (P.G₀.order d - 1) → Game := fun r => k (unitOfZModPred r)
  have heqR : (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind k =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d - 1))).bind f :=
    (Cslib.Probability.PMF.uniformOfFintype_bind_bijective unitOfZModPred_bijective
      fun _ => rfl).symm
  have heqL :
      ((ProbComp.eval (sampleUnitModNat P n d)).bind fun μ =>
        k (if h : (μ : ZMod (P.G₀.order d)) ≠ 0 then Units.mk0 _ h else 1)) =
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat (P.G₀.order d)).length)
        (P.G₀.order d - 1))).map (Nat.cast : ℕ → ZMod (P.G₀.order d - 1))).bind f := by
    unfold sampleUnitModNat
    rw [ProbComp.eval_map, PMF.bind_map, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    have hrlt : r < P.G₀.order d - 1 :=
      ProbComp.lt_of_mem_support_sampleModNat (by omega) hr
    have hne : ((r + 1 : ℕ) : ZMod (P.G₀.order d)) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
    have hu : (if h : ((r + 1 : ℕ) : ZMod (P.G₀.order d)) ≠ 0 then Units.mk0 _ h else 1) =
        unitOfZModPred (r : ZMod (P.G₀.order d - 1)) := by
      split_ifs
      apply Units.ext; simp [unitOfZModPred, ZMod.val_natCast_of_lt hrlt]
    simp only [Function.comp_def, f]; rw [hu]
  have hord_le : ((P.G₀.order d - 1 : ℕ) : ℝ) ≤ 2 ^ (encNat (P.G₀.order d)).length := by
    exact_mod_cast ((Nat.sub_le _ 1).trans (by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using
        (Nat.lt_size_self (P.G₀.order d)).le))
  dsimp only
  rw [heqL, heqR, ← NNReal.coe_le_coe, Game.advantage_eq_nndist, coe_nndist]
  refine (PMF.dist_bind_le _ _ f).trans
    ((ProbComp.dist_map_natCast_eval_sampleModNat_le _ _).trans ?_)
  rw [Nat.add_comm n, pow_add, ← div_div]
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat] using
    div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr hord_le) (by positivity)

/-- Encoding of stage-1 input `(n, d)` for a word-level weak-CMA forger. -/
abbrev encWbbStage1Input (P : PairingGroupFamily) : (ℕ × P.G₀.Desc) ↪ List Bool :=
  encPair encUnary P.G₀.encDesc

/-- Encoding of stage-1 output `(ms, st)` (`ms` as framed list of binary scalars, `st` as bits). -/
abbrev encWbbStage1Output : (List ℕ × List Bool) ↪ List Bool :=
  encPair (encList encNat) encBits

/-- Encoding of stage-2 input `(n, d, g₀'Word, g₁'Word, vk'Word, sigWords, st)`. -/
abbrev encWbbStage2Input (P : PairingGroupFamily) :
    (ℕ × P.G₀.Desc × List Bool × List Bool × List Bool × List (List Bool) × List Bool) ↪
      List Bool :=
  encPair encUnary (encPair P.G₀.encDesc (encPair encBits (encPair encBits
    (encPair encBits (encPair (encList encBits) encBits)))))

/-- A two-stage word-level weak-CMA forger against Weak Boneh–Boyen over `PairingGroupFamily`. -/
structure WBBWordForger (P : PairingGroupFamily) where
  /-- Stage 1: given `(n, d)`, commit to messages `ms : List ℕ` and state `st : List Bool`. -/
  commit : ℕ → P.G₀.Desc → ProbComp (List ℕ × List Bool)
  /-- Stage 2: given `(n, d, g₀', g₁', vk, sigs, st)`, output `(m*, σ*Word)`. -/
  forge : ℕ → P.G₀.Desc × List Bool × List Bool × List Bool × List (List Bool) × List Bool →
    ProbComp (ℕ × List Bool)

/-- A word-level `wBB` weak-CMA forger is uniform strict PPT when both stages are `IsPPTOn`. -/
def WBBWordForger.IsPPT {P : PairingGroupFamily} (A : WBBWordForger P) : Prop :=
  IsPPTOn (encWbbStage1Input P) encWbbStage1Output (fun x => A.commit x.1 x.2) ∧
    IsPPTOn (encWbbStage2Input P) encTSDHOutput (fun x => A.forge x.1 x.2)

/-- Word-level `sEUF-wCMA` security game for Weak Boneh–Boyen over `(P, setup, t)`. -/
noncomputable def wbbWordWcmaGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (t : P.G₀.Desc → ℕ) (A : WBBWordForger P) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    (ProbComp.eval (A.commit n d)).bind fun ⟨ms, st⟩ =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun γ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
          let g₀' := (γ : ZMod (P.G₀.order d)) • P.G₀.generator d
          let g₁' := (γ : ZMod (P.G₀.order d)) • P.G₁.generator d
          let vk := x • g₁'
          let sigs := ms.map fun (m : ℕ) => wbbSign g₀' x (m : ZMod (P.G₀.order d))
          (ProbComp.eval (A.forge n
            (d, P.G₀.encode d g₀', P.G₁.encode d g₁', P.G₁.encode d vk,
              sigs.map (P.G₀.encode d), st))).bind fun ⟨mStar, σWord⟩ =>
            letI := Classical.propDecidable
            PMF.pure (decide (ms.length ≤ t d ∧ ∃ σStar : P.G₀.Carrier d,
              σWord = P.G₀.encode d σStar ∧
              wbbVerify (P.pair d) g₀' g₁' vk (mStar : ZMod (P.G₀.order d)) σStar ∧
              ((mStar : ZMod (P.G₀.order d)), σStar) ∉
                (ms.map (Nat.cast : ℕ → ZMod (P.G₀.order d))).zip sigs))

private noncomputable def g₀CapConst (P : PairingGroupFamily) : ℕ × ℕ :=
  (Classical.choose P.G₀.exists_length_encode_le,
    Classical.choose (Classical.choose_spec P.G₀.exists_length_encode_le))

private noncomputable def g₁CapConst (P : PairingGroupFamily) : ℕ × ℕ :=
  (Classical.choose P.G₁.toFamily.exists_length_encode_le,
    Classical.choose (Classical.choose_spec P.G₁.toFamily.exists_length_encode_le))

private theorem length_encode_le_g₀Cap (P : PairingGroupFamily) (d : P.G₀.Desc)
    (x : P.G₀.Carrier d) :
    (P.G₀.encode d x).length ≤
      (g₀CapConst P).1 * ((P.G₀.encDesc d).length + 1) ^ (g₀CapConst P).2 :=
  Classical.choose_spec (Classical.choose_spec P.G₀.exists_length_encode_le) d x

private theorem length_encode_le_g₁Cap (P : PairingGroupFamily) (d : P.G₀.Desc)
    (x : P.G₁.Carrier d) :
    (P.G₁.encode d x).length ≤
      (g₁CapConst P).1 * ((P.G₀.encDesc d).length + 1) ^ (g₁CapConst P).2 :=
  Classical.choose_spec (Classical.choose_spec P.G₁.toFamily.exists_length_encode_le) d x

/-- Deterministic word-level simulation setup for `wbbToSDHWord`. -/
noncomputable def wbbSimWords (P : PairingGroupFamily) (d : P.G₀.Desc)
    (powsG₀ powsG₁ : List (List Bool)) (ms : List ℕ) (μ : ℕ) :
    List Bool × List Bool × List Bool × List (List Bool) × List ℕ :=
  let q := P.G₀.order d
  let cap₀ := (g₀CapConst P).1 * ((P.G₀.encDesc d).length + 1) ^ (g₀CapConst P).2
  let cap₁ := (g₁CapConst P).1 * ((P.G₀.encDesc d).length + 1) ^ (g₁CapConst P).2
  let fCoeffs := wbbPolyCoeffsMod q ms
  let msm0 cs := msmWord (fun p => P.G₀.add (d, p.1, p.2))
    (fun p => P.G₀.smul (d, p.1, p.2)) (P.G₀.encode d 0) cap₀ cs powsG₀
  let msm1 cs := msmWord (fun p => P.G₁.add (d, p.1, p.2))
    (fun p => P.G₁.smul (d, p.1, p.2)) (P.G₁.encode d 0) cap₁ cs powsG₁
  let g₀' := P.G₀.smul (d, μ, msm0 fCoeffs)
  let g₁' := P.G₁.smul (d, μ, msm1 fCoeffs)
  let vk' := P.G₁.smul (d, μ, msm1 (0 :: fCoeffs))
  let sigs := ms.map fun m => P.G₀.smul (d, μ, msm0 (polyQuotNegMod q fCoeffs m).1)
  (g₀', g₁', vk', sigs, fCoeffs)

/-- Deterministic word-level `t`-SDH extractor for `wbbToSDHWord`. -/
noncomputable def wbbExtractWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (powsG₀ : List (List Bool)) (fCoeffs : List ℕ) (μ : ℕ) (out : ℕ × List Bool) :
    ℕ × List Bool :=
  let q := P.G₀.order d
  let cap₀ := (g₀CapConst P).1 * ((P.G₀.encDesc d).length + 1) ^ (g₀CapConst P).2
  let (qCoeffs, rRem) := polyQuotNegMod q fCoeffs out.1
  let invMu := PrimeOrderGroupFamily.extractNat q μ 1 0 0
  let invRem := PrimeOrderGroupFamily.extractNat q rRem 1 0 0
  let qComm := msmWord (fun p => P.G₀.add (d, p.1, p.2))
    (fun p => P.G₀.smul (d, p.1, p.2)) (P.G₀.encode d 0) cap₀ qCoeffs powsG₀
  let unblind := P.G₀.smul (d, invMu, out.2)
  let diff := P.G₀.add (d, unblind, P.G₀.smul (d, q - 1, qComm))
  (out.1 % q, P.G₀.smul (d, invRem, diff))

/-- Uniform strict-PPT word-level reduction turning any `WBBWordForger P` into a
`KZG.TSDHAdversary P`. -/
noncomputable def wbbToSDHWord (P : PairingGroupFamily) (A : WBBWordForger P) :
    TSDHAdversary P := fun n input => do
  let d := input.1
  let powsG₀ := input.2.1
  let powsG₁ := input.2.2
  let (ms, st) ← A.commit n d
  let root? := ms.find? fun m =>
    P.G₁.add (d, powsG₁.getD 1 [], P.G₁.smul (d, m, powsG₁.getD 0 [])) == P.G₁.encode d 0
  match root? with
  | some m => return ((1 + m) % P.G₀.order d, powsG₀.getD 0 [])
  | none =>
    let μ ← sampleUnitModNat P n d
    let (g₀', g₁', vk', sigs, fCoeffs) := wbbSimWords P d powsG₀ powsG₁ ms μ
    let out ← A.forge n (d, g₀', g₁', vk', sigs, st)
    return wbbExtractWord P d powsG₀ fCoeffs μ out

private abbrev WbbRedT1 (P : PairingGroupFamily) : Type :=
  (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) × (List ℕ × List Bool)

private abbrev WbbRedT2 (P : PairingGroupFamily) : Type := WbbRedT1 P × ℕ

private abbrev WbbRedT3 (P : PairingGroupFamily) : Type := WbbRedT2 P × (ℕ × List Bool)

/-- **Uniform strict-PPT preservation** for `wbbToSDHWord`: requires no computability assumption
on the degree bound `t : P.G₀.Desc → ℕ`. -/
theorem isPPTOn_wbbToSDHWord (P : PairingGroupFamily) {A : WBBWordForger P} (hA : A.IsPPT) :
    IsPPTOn (encSRSInput P) encTSDHOutput (fun x => wbbToSDHWord P A x.1 x.2) := by
  unfold wbbToSDHWord
  have hst1 : IsPPTOn (encSRSInput P) encWbbStage1Output
      (fun x => A.commit x.1 x.2.1) := by
    have hproj : ComputableInPolyTime
        (fun x : ℕ × P.G₀.Desc × List (List Bool) × List (List Bool) => (x.1, x.2.1))
        (encSRSInput P) (encWbbStage1Input P) :=
      ComputableInPolyTime.prod (by fun_prop) (by fun_prop)
    exact hA.1.preprocess hproj
  refine hst1.bind_with ?_
  let enc1 := encPair (encSRSInput P) encWbbStage1Output
  have hn1 : ComputableInPolyTime (fun p : (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) ×
      (List ℕ × List Bool) => p.1.1) enc1 encUnary := by fun_prop
  have hd1 : ComputableInPolyTime (fun p : (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) ×
      (List ℕ × List Bool) => p.1.2.1) enc1 P.G₀.encDesc := by fun_prop
  have hp01 : ComputableInPolyTime (fun p : (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) ×
      (List ℕ × List Bool) => p.1.2.2.1) enc1 (encList encBits) := by fun_prop
  have hp11 : ComputableInPolyTime (fun p : (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) ×
      (List ℕ × List Bool) => p.1.2.2.2) enc1 (encList encBits) := by fun_prop
  have hms1 : ComputableInPolyTime (fun p : (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) ×
      (List ℕ × List Bool) => p.2.1) enc1 (encList encNat) := by fun_prop
  have hfind : ComputableInPolyTime
      (fun p : WbbRedT1 P =>
        p.2.1.find? fun m =>
          P.G₁.add (p.1.2.1, p.1.2.2.2.getD 1 [], P.G₁.smul (p.1.2.1, m, p.1.2.2.2.getD 0 [])) ==
            P.G₁.encode p.1.2.1 0) enc1 (encOption encNat) := by
    refine ComputableInPolyTime.findWithInput hms1 ?_
    have hdd : ComputableInPolyTime (fun x : WbbRedT1 P × ℕ => x.1.1.2.1)
        (encPair enc1 encNat) P.G₀.encDesc := by fun_prop
    have hpp : ComputableInPolyTime (fun x : WbbRedT1 P × ℕ => x.1.1.2.2.2)
        (encPair enc1 encNat) (encList encBits) := by fun_prop
    have hmm : ComputableInPolyTime (fun x : WbbRedT1 P × ℕ => x.2)
        (encPair enc1 encNat) encNat := by fun_prop
    have hg0 := ComputableInPolyTime.listGetDWithInput hpp (.const 0) []
    have hg1 := ComputableInPolyTime.listGetDWithInput hpp (.const 1) []
    have hsm := PrimeOrderGroupFamily.computableInPolyTime_smul_comp (F := P.G₁.toFamily)
      hdd hmm hg0
    have hadd := PrimeOrderGroupFamily.computableInPolyTime_add_comp (F := P.G₁.toFamily)
      hdd hg1 hsm
    have hz := PrimeOrderGroupFamily.computableInPolyTime_encode_zero (F := P.G₁.toFamily) hdd
    exact (hadd.beq hz)
  have hisSome : ComputableInPolyTime (fun p : WbbRedT1 P => (p.2.1.find? fun m =>
      P.G₁.add (p.1.2.1, p.1.2.2.2.getD 1 [], P.G₁.smul (p.1.2.1, m, p.1.2.2.2.getD 0 [])) ==
        P.G₁.encode p.1.2.1 0).isSome) enc1 encBool := by fun_prop
  have hbranchSome : IsPPTOn enc1 encTSDHOutput (fun p : WbbRedT1 P =>
      pure (((1 + (p.2.1.find? fun m =>
        P.G₁.add (p.1.2.1, p.1.2.2.2.getD 1 [], P.G₁.smul (p.1.2.1, m, p.1.2.2.2.getD 0 [])) ==
          P.G₁.encode p.1.2.1 0).getD 0) % P.G₀.order p.1.2.1), p.1.2.2.1.getD 0 [])) := by
    have hq1 := P.G₀.computableInPolyTime_order.comp hd1
    have hgetm := ComputableInPolyTime.optionGetDWithInput hfind (.const 0)
    have hc := ComputableInPolyTime.binary_mod' (.binary_add' (.const 1) hgetm) hq1
    have hg0 := ComputableInPolyTime.listGetDWithInput hp01 (.const 0) []
    exact (hc.prod hg0).isPPTOn
  have hbranchNone : IsPPTOn enc1 encTSDHOutput (fun p : WbbRedT1 P => do
      let μ ← sampleUnitModNat P p.1.1 p.1.2.1
      let s := wbbSimWords P p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 μ
      (fun out => wbbExtractWord P p.1.2.1 p.1.2.2.1 s.2.2.2.2 μ out) <$>
        A.forge p.1.1 (p.1.2.1, s.1, s.2.1, s.2.2.1, s.2.2.2.1, p.2.2)) := by
    refine (isPPTOn_sampleUnitModNat P hn1 hd1).bind_with ?_
    let enc2 := encPair enc1 encNat
    have hn2 : ComputableInPolyTime (fun x : WbbRedT2 P => x.1.1.1) enc2 encUnary := by fun_prop
    have hd2 : ComputableInPolyTime (fun x : WbbRedT2 P => x.1.1.2.1) enc2 P.G₀.encDesc := by
      fun_prop
    have hp02 : ComputableInPolyTime (fun x : WbbRedT2 P => x.1.1.2.2.1) enc2 (encList encBits) :=
      by fun_prop
    have hp12 : ComputableInPolyTime (fun x : WbbRedT2 P => x.1.1.2.2.2) enc2 (encList encBits) :=
      by fun_prop
    have hms2 : ComputableInPolyTime (fun x : WbbRedT2 P => x.1.2.1) enc2 (encList encNat) := by
      fun_prop
    have hst2 : ComputableInPolyTime (fun x : WbbRedT2 P => x.1.2.2) enc2 encBits := by fun_prop
    have hμ2 : ComputableInPolyTime (fun x : WbbRedT2 P => x.2) enc2 encNat := by fun_prop
    have hq2 := P.G₀.computableInPolyTime_order.comp hd2
    have hfC := computableInPolyTime_wbbPolyCoeffsMod.comp (hq2.prod hms2)
    have hmsm0 := computableInPolyTime_msmWord (F := P.G₀) (g₀CapConst P).1 (g₀CapConst P).2
    have hmsm1 := computableInPolyTime_msmWord (F := P.G₁.toFamily)
      (g₁CapConst P).1 (g₁CapConst P).2
    have hg₀' := PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd2 hμ2
      (hmsm0.comp (hd2.prod (hfC.prod hp02)))
    have hg₁' := PrimeOrderGroupFamily.computableInPolyTime_smul_comp (F := P.G₁.toFamily) hd2 hμ2
      (hmsm1.comp (hd2.prod (hfC.prod hp12)))
    have hXf := (ComputableInPolyTime.cons encNat).comp ((ComputableInPolyTime.const 0).prod hfC)
    have hvk' := PrimeOrderGroupFamily.computableInPolyTime_smul_comp (F := P.G₁.toFamily) hd2 hμ2
      (hmsm1.comp (hd2.prod (hXf.prod hp12)))
    have hsigs : ComputableInPolyTime (fun x : WbbRedT2 P =>
        (x.1.2.1.map fun m => P.G₀.smul (x.1.1.2.1, x.2,
          msmWord (fun p => P.G₀.add (x.1.1.2.1, p.1, p.2))
            (fun p => P.G₀.smul (x.1.1.2.1, p.1, p.2)) (P.G₀.encode x.1.1.2.1 0)
            ((g₀CapConst P).1 * ((P.G₀.encDesc x.1.1.2.1).length + 1) ^ (g₀CapConst P).2)
            (polyQuotNegMod (P.G₀.order x.1.1.2.1)
              (wbbPolyCoeffsMod (P.G₀.order x.1.1.2.1) x.1.2.1) m).1 x.1.1.2.2.1)))
        enc2 (encList encBits) := by
      refine ComputableInPolyTime.mapWithInput hms2 ?_
      have hd3 : ComputableInPolyTime (fun x : WbbRedT2 P × ℕ => x.1.1.1.2.1)
          (encPair enc2 encNat) P.G₀.encDesc := by fun_prop
      have hμ3 : ComputableInPolyTime (fun x : WbbRedT2 P × ℕ => x.1.2)
          (encPair enc2 encNat) encNat := by fun_prop
      have hp03 : ComputableInPolyTime (fun x : WbbRedT2 P × ℕ => x.1.1.1.2.2.1)
          (encPair enc2 encNat) (encList encBits) := by fun_prop
      have hm3 : ComputableInPolyTime (fun x : WbbRedT2 P × ℕ => x.2)
          (encPair enc2 encNat) encNat := by fun_prop
      have hq3 := P.G₀.computableInPolyTime_order.comp hd3
      have hf3 := hfC.comp (ComputableInPolyTime.fst enc2 encNat)
      have hqt := (ComputableInPolyTime.fst _ _).comp
        (computableInPolyTime_polyQuotNegMod.comp (hq3.prod (hf3.prod hm3)))
      exact PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd3 hμ3
        (hmsm0.comp (hd3.prod (hqt.prod hp03)))
    have hstage2 : IsPPTOn enc2 encTSDHOutput (fun x : WbbRedT2 P =>
        let s := wbbSimWords P x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2 x.1.2.1 x.2
        A.forge x.1.1.1 (x.1.1.2.1, s.1, s.2.1, s.2.2.1, s.2.2.2.1, x.1.2.2)) :=
      hA.2.preprocess (hn2.prod (hd2.prod (hg₀'.prod (hg₁'.prod (hvk'.prod (hsigs.prod hst2))))))
    refine hstage2.map_with ?_
    let enc3 := encPair enc2 encTSDHOutput
    have hd3 : ComputableInPolyTime (fun x : WbbRedT3 P => x.1.1.1.2.1) enc3 P.G₀.encDesc := by
      fun_prop
    have hp03 : ComputableInPolyTime (fun x : WbbRedT3 P => x.1.1.1.2.2.1) enc3
        (encList encBits) := by fun_prop
    have hμ3 : ComputableInPolyTime (fun x : WbbRedT3 P => x.1.2) enc3 encNat := by fun_prop
    have hm3 : ComputableInPolyTime (fun x : WbbRedT3 P => x.2.1) enc3 encNat := by fun_prop
    have hσ3 : ComputableInPolyTime (fun x : WbbRedT3 P => x.2.2) enc3 encBits := by fun_prop
    have hq3 := P.G₀.computableInPolyTime_order.comp hd3
    have hf3 := hfC.comp (ComputableInPolyTime.fst enc2 encTSDHOutput)
    have hqr := computableInPolyTime_polyQuotNegMod.comp (hq3.prod (hf3.prod hm3))
    have hinvMu := PrimeOrderGroupFamily.computableInPolyTime_extractNat hd3 hμ3 (.const 1)
      (.const 0) (.const 0)
    have hinvRem := PrimeOrderGroupFamily.computableInPolyTime_extractNat hd3
      ((ComputableInPolyTime.snd _ _).comp hqr) (.const 1) (.const 0) (.const 0)
    have hqComm := hmsm0.comp (hd3.prod (((ComputableInPolyTime.fst _ _).comp hqr).prod hp03))
    have hunb := PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd3 hinvMu hσ3
    have hneg := PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd3
      (.binary_sub' hq3 (.const 1)) hqComm
    have hdiff := PrimeOrderGroupFamily.computableInPolyTime_add_comp hd3 hunb hneg
    have hW := PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd3 hinvRem hdiff
    exact (ComputableInPolyTime.binary_mod' hm3 hq3).prod hW
  have hcond := hbranchSome.cond hisSome hbranchNone
  convert hcond using 1
  funext ⟨⟨n, d, p0, p1⟩, ⟨ms, st⟩⟩
  dsimp only
  cases ms.find? fun m =>
      P.G₁.add (d, p1.getD 1 [], P.G₁.smul (d, m, p1.getD 0 [])) == P.G₁.encode d 0 with
  | some m => rfl
  | none =>
    dsimp only
    congr 1; funext μ
    simp only [bind_pure_comp]

private theorem pure_decide_le {P Q : Prop} {iP : Decidable P} {iQ : Decidable Q} (h : P → Q) :
    (PMF.pure (@decide P iP)) true ≤ (PMF.pure (@decide Q iQ)) true := by
  simp only [PMF.pure_apply]
  by_cases hp : P
  · have hq := h hp; simp [hp, hq]
  · simp [hp]

private theorem bind_pull_third {α β γ δ : Type*} (μ₁ : PMF α) (μ₂ : PMF β) (μ₃ : PMF γ)
    (f : α → β → γ → PMF δ) :
    (μ₁.bind fun a => μ₂.bind fun b => μ₃.bind fun c => f a b c) =
      (μ₃.bind fun c => μ₁.bind fun a => μ₂.bind fun b => f a b c) := by
  have h : ∀ a, (μ₂.bind fun b => μ₃.bind fun c => f a b c) =
      (μ₃.bind fun c => μ₂.bind fun b => f a b c) := fun a => PMF.bind_comm μ₂ μ₃ (f a)
  simp_rw [h]
  exact PMF.bind_comm μ₁ μ₃ _

/-- Concrete security bound for `wbbWordWcmaGame`: every (even unbounded) word-level `wBB`
weak-CMA forger succeeds with probability at most `wbbToSDHWord P A`'s `t`-SDH success probability
plus `1 / 2 ^ n` (solely from strict-PPT approximate sampling of `μ ∈ (ZMod q)ˣ`). -/
theorem succProbability_wbbWordWcmaGame_le_tSDHGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (t : P.G₀.Desc → ℕ) (A : WBBWordForger P) (n : ℕ) :
    Game.succProbability (wbbWordWcmaGame P setup t A n) ≤
      Game.succProbability (tSDHGame P setup t (wbbToSDHWord P A) n) + 1 / 2 ^ n := by
  let idealGame : Game := (setup n).bind fun d =>
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
      let powsG₀ := (honestSRSWords P d (t d) α).1
      let powsG₁ := (honestSRSWords P d (t d) α).2
      (ProbComp.eval (A.commit n d)).bind fun ⟨ms, st⟩ =>
        match ms.find? fun m =>
            P.G₁.add (d, powsG₁.getD 1 [], P.G₁.smul (d, m, powsG₁.getD 0 [])) ==
              P.G₁.encode d 0 with
        | some m =>
          letI := Classical.propDecidable
          PMF.pure (decide (IsEncodedSDHSolution P d α
            ((1 + m) % P.G₀.order d, powsG₀.getD 0 [])))
        | none =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun μ =>
            let s := wbbSimWords P d powsG₀ powsG₁ ms (μ : ZMod (P.G₀.order d)).val
            (ProbComp.eval (A.forge n (d, s.1, s.2.1, s.2.2.1, s.2.2.2.1, st))).bind fun out =>
              letI := Classical.propDecidable
              PMF.pure (decide (IsEncodedSDHSolution P d α
                (wbbExtractWord P d powsG₀ s.2.2.2.2 (μ : ZMod (P.G₀.order d)).val out)))
  have hstep1 : Game.succProbability (wbbWordWcmaGame P setup t A n) ≤
      Game.succProbability idealGame := by
    refine Game.succProbability_mono ?_
    unfold wbbWordWcmaGame
    refine PMF.bind_apply_mono_on_support (setup n) true fun d _ => ?_
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    have hqpos : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
    have hinj := pair_left_injective_of_surj (P.G₀.smul_generator_surjective d)
      (P.pair_generator_ne_zero (d := d))
    let body (st1 : List ℕ × List Bool) (γ : (ZMod (P.G₀.order d))ˣ)
        (x : ZMod (P.G₀.order d)) : Game :=
      let g₀' := (γ : ZMod (P.G₀.order d)) • P.G₀.generator d
      let g₁' := (γ : ZMod (P.G₀.order d)) • P.G₁.generator d
      let vk := x • g₁'
      let sigs := st1.1.map fun (m : ℕ) => wbbSign g₀' x (m : ZMod (P.G₀.order d))
      (ProbComp.eval (A.forge n (d, P.G₀.encode d g₀', P.G₁.encode d g₁',
        P.G₁.encode d vk, sigs.map (P.G₀.encode d), st1.2))).bind fun ⟨mStar, σWord⟩ =>
        letI := Classical.propDecidable
        PMF.pure (decide (st1.1.length ≤ t d ∧ ∃ σStar : P.G₀.Carrier d,
          σWord = P.G₀.encode d σStar ∧
          wbbVerify (P.pair d) g₀' g₁' vk (mStar : ZMod (P.G₀.order d)) σStar ∧
          ((mStar : ZMod (P.G₀.order d)), σStar) ∉
            (st1.1.map (Nat.cast : ℕ → ZMod (P.G₀.order d))).zip sigs))
    have hswap :
        ((ProbComp.eval (A.commit n d)).bind fun a =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun γ =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x => body a γ x) =
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
          (ProbComp.eval (A.commit n d)).bind fun a =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun γ => body a γ α) :=
      bind_pull_third _ _ _ body
    rw [show ((ProbComp.eval (A.commit n d)).bind fun ⟨ms, st⟩ =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun γ =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x => body (ms, st) γ x) =
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
          (ProbComp.eval (A.commit n d)).bind fun ⟨ms, st⟩ =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun γ => body (ms, st) γ α) from
      hswap]
    refine PMF.bind_apply_mono_on_support _ true fun α _ => ?_
    refine PMF.bind_apply_mono_on_support _ true fun ⟨ms, st⟩ _ => ?_
    set srs := honestSRS (P.G₀.generator d) (P.G₁.generator d) (t d) α
    have hg0d : (honestSRSWords P d (t d) α).1.getD 0 [] = P.G₀.encode d (P.G₀.generator d) := by
      rw [honestSRSWords, list_getD_of_lt _ _ (by simp)]; simp
    have hg1d0 : (honestSRSWords P d (t d) α).2.getD 0 [] = P.G₁.encode d (P.G₁.generator d) := by
      rw [honestSRSWords, list_getD_of_lt _ _ (by simp)]; simp
    have hg1d1 : (honestSRSWords P d (t d) α).2.getD 1 [] =
        P.G₁.encode d (α • P.G₁.generator d) := by
      rw [honestSRSWords, list_getD_of_lt _ _ (by simp)]; simp
    have htest : ∀ m : ℕ,
        (P.G₁.add (d, (honestSRSWords P d (t d) α).2.getD 1 [],
          P.G₁.smul (d, m, (honestSRSWords P d (t d) α).2.getD 0 [])) == P.G₁.encode d 0) = true ↔
          α + (m : ZMod (P.G₀.order d)) = 0 := by
      intro m
      rw [hg1d0, hg1d1, P.G₁.smul_encode, P.G₁.add_encode, beq_iff_eq,
        (P.G₁.encode_injective d).eq_iff, ← add_smul, smul_eq_zero]
      simp [P.G₁.generator_ne_zero d]
    dsimp only
    cases hfind : ms.find? fun m =>
        P.G₁.add (d, (honestSRSWords P d (t d) α).2.getD 1 [],
          P.G₁.smul (d, m, (honestSRSWords P d (t d) α).2.getD 0 [])) == P.G₁.encode d 0 with
    | some m =>
      have hpred := List.find?_some hfind
      have hroot : α + (m : ZMod (P.G₀.order d)) = 0 := (htest m).mp hpred
      have hsol : IsEncodedSDHSolution P d α
          ((1 + m) % P.G₀.order d, (honestSRSWords P d (t d) α).1.getD 0 []) := by
        refine ⟨P.G₀.generator d, hg0d, ?_⟩
        simpa [ZMod.natCast_mod] using wbb_extract_tSDH_of_root (P.G₀.generator d) hroot
      classical
      simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, hsol, ↓reduceIte]
      exact PMF.coe_le_one _ true
    | none =>
      by_cases hlen : ms.length ≤ t d
      · have hnoRoot : ∀ m ∈ ms, α + (m : ZMod (P.G₀.order d)) ≠ 0 := fun m hm h0 => by
          have := List.find?_eq_none.mp hfind m hm
          exact this ((htest m).mpr h0)
        obtain ⟨hfPoly, hfLen, _⟩ := wbbPolyCoeffsMod_spec hqpos ms
        set f := listToPoly (P.G₀.order d) (wbbPolyCoeffsMod (P.G₀.order d) ms)
        have hfdeg : f.natDegree ≤ t d :=
          (natDegree_listToPoly_lt (by intro h; simp [h] at hfLen)).trans (by omega)
        have hfα : f.eval α ≠ 0 := by
          rw [hfPoly, eval_prod_X_add_C (Nat.cast : ℕ → ZMod (P.G₀.order d))]
          exact List.prod_ne_zero fun h0 => by
            obtain ⟨m, hm, heq⟩ := List.mem_map.mp h0
            exact hnoRoot m hm heq
        let u : (ZMod (P.G₀.order d))ˣ := Units.mk0 (f.eval α) hfα
        rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.mulRight u)]
        refine PMF.bind_apply_mono_on_support _ true fun μ _ => ?_
        have hμcast : (((μ : ZMod (P.G₀.order d)).val : ℕ) : ZMod (P.G₀.order d)) = μ :=
          ZMod.natCast_zmod_val _
        have hcap₀ := length_encode_le_g₀Cap P d
        have hcap₁ := length_encode_le_g₁Cap P d
        have hg₀_eq : (wbbSimWords P d (honestSRSWords P d (t d) α).1
            (honestSRSWords P d (t d) α).2 ms (μ : ZMod (P.G₀.order d)).val).1 =
            P.G₀.encode d (((μ * u : (ZMod (P.G₀.order d))ˣ) : ZMod (P.G₀.order d)) •
              P.G₀.generator d) := by
          simp only [wbbSimWords]
          rw [msmWord_honestG₀ P d (t d) α hcap₀ _ (by omega), P.G₀.smul_encode, hμcast,
            commitPoly_honestSRS _ _ α hfdeg, smul_smul]; rfl
        have hg₁_eq : (wbbSimWords P d (honestSRSWords P d (t d) α).1
            (honestSRSWords P d (t d) α).2 ms (μ : ZMod (P.G₀.order d)).val).2.1 =
            P.G₁.encode d (((μ * u : (ZMod (P.G₀.order d))ˣ) : ZMod (P.G₀.order d)) •
              P.G₁.generator d) := by
          simp only [wbbSimWords]
          rw [msmWord_honestG₁ P d (t d) α hcap₁ _ (by omega), P.G₁.smul_encode, hμcast,
            commitPolyG₂_honestSRS _ _ α (hfdeg.trans (Nat.le_succ _)), smul_smul]; rfl
        have hvk_eq : (wbbSimWords P d (honestSRSWords P d (t d) α).1
            (honestSRSWords P d (t d) α).2 ms (μ : ZMod (P.G₀.order d)).val).2.2.1 =
            P.G₁.encode d (α • (((μ * u : (ZMod (P.G₀.order d))ˣ) : ZMod (P.G₀.order d)) •
              P.G₁.generator d)) := by
          simp only [wbbSimWords]
          rw [msmWord_honestG₁ P d (t d) α hcap₁ _ (by simp; omega), P.G₁.smul_encode, hμcast]
          have h0f : listToPoly (P.G₀.order d) (0 :: wbbPolyCoeffsMod (P.G₀.order d) ms) =
              Polynomial.X * f := by simp [f, listToPoly_cons]
          rw [h0f, commitPolyG₂_honestSRS _ _ α
            (natDegree_mul_le.trans (by rw [natDegree_X]; omega)), eval_mul, eval_X,
            smul_smul, smul_smul]
          congr 2; change (μ : ZMod _) * (α * f.eval α) = α * ((μ : ZMod _) * f.eval α); ring
        have hsigs_eq : (wbbSimWords P d (honestSRSWords P d (t d) α).1
            (honestSRSWords P d (t d) α).2 ms (μ : ZMod (P.G₀.order d)).val).2.2.2.1 =
            (ms.map fun (m : ℕ) => wbbSign
              (((μ * u : (ZMod (P.G₀.order d))ˣ) : ZMod (P.G₀.order d)) • P.G₀.generator d)
              α (m : ZMod (P.G₀.order d))).map (P.G₀.encode d) := by
          simp only [wbbSimWords, List.map_map, Function.comp_def]
          refine List.map_congr_left fun m hm => ?_
          obtain ⟨hqP, hqR, hqL⟩ :=
            polyQuotNegMod_spec (q := P.G₀.order d) (wbbPolyCoeffsMod (P.G₀.order d) ms) m
          rw [msmWord_honestG₀ P d (t d) α hcap₀ _ (by omega), P.G₀.smul_encode, hμcast, hqP,
            commitPoly_honestSRS _ _ α (natDegree_quotPoly_le _ hfdeg), smul_smul]
          congr 1; unfold wbbSign; rw [smul_smul]; congr 1
          have hαm := hnoRoot m hm
          have hfneg : f.eval (-(m : ZMod (P.G₀.order d))) = 0 := by
            rw [hfPoly, eval_prod_X_add_C (Nat.cast : ℕ → ZMod (P.G₀.order d))]
            exact List.prod_eq_zero (List.mem_map.mpr ⟨m, hm, neg_add_cancel _⟩)
          have hev := eval_quotPoly_mul f (-(m : ZMod (P.G₀.order d))) α
          rw [sub_neg_eq_add, hfneg, sub_zero] at hev
          apply mul_right_cancel₀ hαm
          calc (μ : ZMod (P.G₀.order d)) * (quotPoly f (-(m : ZMod (P.G₀.order d)))).eval α *
                (α + (m : ZMod (P.G₀.order d)))
              = (μ : ZMod (P.G₀.order d)) * ((quotPoly f (-(m : ZMod (P.G₀.order d)))).eval α *
                  (α + (m : ZMod (P.G₀.order d)))) := by ring
            _ = (μ : ZMod (P.G₀.order d)) * f.eval α := by rw [hev]
            _ = (α + (m : ZMod (P.G₀.order d)))⁻¹ * ((μ : ZMod (P.G₀.order d)) * f.eval α) *
                  (α + (m : ZMod (P.G₀.order d))) := by field_simp [hαm]
        dsimp only [body]
        simp only [Equiv.coe_mulRight, ← hg₀_eq, ← hg₁_eq, ← hvk_eq, ← hsigs_eq]
        refine PMF.bind_apply_mono_on_support _ true fun ⟨mStar, σWord⟩ _ => ?_
        refine pure_decide_le fun ⟨_, σStar, hσw, hver, hfreshPair⟩ => ?_
        dsimp only at hσw hver hfreshPair
        subst hσw
        have hfresh : (mStar : ZMod (P.G₀.order d)) ∉
            ms.map (Nat.cast : ℕ → ZMod (P.G₀.order d)) := by
          intro hmem
          obtain ⟨m, hm, hmeq⟩ := List.mem_map.mp hmem
          have hc : ((μ * u : (ZMod (P.G₀.order d))ˣ) : ZMod (P.G₀.order d)) ≠ 0 := (μ * u).ne_zero
          have hσeq := (wbbVerify_eq_wbbSign
            (pair_rebased_ne_zero P.pair_generator_ne_zero hc)
            (pair_left_injective_rebased hinj hc) hver).2
          apply hfreshPair
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
          exact List.mem_iff_getElem.mpr ⟨i, by simp [hi], by simp [hmeq, hσeq]⟩
        have hfneg : f.eval (-(mStar : ZMod (P.G₀.order d))) ≠ 0 := by
          rw [hfPoly, eval_prod_X_add_C (Nat.cast : ℕ → ZMod (P.G₀.order d))]
          exact List.prod_ne_zero fun h0 => by
            obtain ⟨m, hm, heq⟩ := List.mem_map.mp h0
            exact hfresh (List.mem_map.mpr ⟨m, hm, by linear_combination heq⟩)
        have hver' : wbbVerify (P.pair d) ((μ : ZMod (P.G₀.order d)) • commitPoly srs f)
            ((μ : ZMod (P.G₀.order d)) • commitPolyG₂ srs f)
            ((μ : ZMod (P.G₀.order d)) • commitPolyG₂ srs (Polynomial.X * f))
            (mStar : ZMod (P.G₀.order d)) σStar := by
          rw [commitPoly_honestSRS _ _ α hfdeg,
            commitPolyG₂_honestSRS _ _ α (hfdeg.trans (Nat.le_succ _)),
            commitPolyG₂_honestSRS _ _ α (natDegree_mul_le.trans (by rw [natDegree_X]; omega)),
            eval_mul, eval_X, smul_smul, smul_smul, smul_smul]
          have hcomm : ((μ : ZMod (P.G₀.order d)) * (α * f.eval α)) • P.G₁.generator d =
              α • (((μ : ZMod (P.G₀.order d)) * f.eval α) • P.G₁.generator d) := by
            rw [smul_smul]; congr 1; ring
          rw [hcomm]; exact hver
        have hsdh := wbb_extract_tSDH_of_poly (P.pair d) (P.G₀.generator d) (P.G₁.generator d)
          P.pair_generator_ne_zero hinj α hfdeg hfα μ.ne_zero hfneg hver'
        obtain ⟨hqP, hqR, hqL⟩ :=
          polyQuotNegMod_spec (q := P.G₀.order d) (wbbPolyCoeffsMod (P.G₀.order d) ms) mStar
        refine ⟨(f.eval (-(mStar : ZMod (P.G₀.order d))))⁻¹ •
          ((μ : ZMod (P.G₀.order d))⁻¹ • σStar -
            commitPoly srs (quotPoly f (-(mStar : ZMod (P.G₀.order d))))), ?_, ?_⟩
        · simp only [wbbExtractWord, wbbSimWords]
          have hinvMu : (PrimeOrderGroupFamily.extractNat (P.G₀.order d)
              (μ : ZMod (P.G₀.order d)).val 1 0 0 : ZMod (P.G₀.order d)) =
              (μ : ZMod (P.G₀.order d))⁻¹ := by
            rw [PrimeOrderGroupFamily.extractNat_cast
                (by rw [hμcast, Nat.cast_zero]; exact μ.ne_zero),
              hμcast, Nat.cast_zero, Nat.cast_one, sub_zero, sub_zero, mul_one]
          have hinvRem : (PrimeOrderGroupFamily.extractNat (P.G₀.order d)
              (polyQuotNegMod (P.G₀.order d) (wbbPolyCoeffsMod (P.G₀.order d) ms) mStar).2
              1 0 0 : ZMod (P.G₀.order d)) =
              (f.eval (-(mStar : ZMod (P.G₀.order d))))⁻¹ := by
            rw [PrimeOrderGroupFamily.extractNat_cast
                (by rw [hqR, Nat.cast_zero]; exact hfneg),
              hqR, Nat.cast_zero, Nat.cast_one, sub_zero, sub_zero, mul_one]
          have hneg1 : (((P.G₀.order d - 1 : ℕ) : ZMod (P.G₀.order d))) = -1 := by
            rw [Nat.cast_sub (Nat.succ_le_of_lt hqpos), ZMod.natCast_self, Nat.cast_one, zero_sub]
          rw [msmWord_honestG₀ P d (t d) α hcap₀ _ (by omega), hqP,
            P.G₀.smul_encode, hinvMu, P.G₀.smul_encode, hneg1, neg_one_smul,
            P.G₀.add_encode, ← sub_eq_add_neg, P.G₀.smul_encode, hinvRem]
        · unfold wbbExtractWord; dsimp only; rw [ZMod.natCast_mod]; exact hsdh
      · have hzero :
            ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun γ => body (ms, st) γ α) true =
              0 := by
          simp [body, hlen]
        rw [hzero]; exact zero_le
  have hstep2 : Game.advantage (tSDHGame P setup t (wbbToSDHWord P A) n) idealGame ≤ 1 / 2 ^ n := by
    have hreal : tSDHGame P setup t (wbbToSDHWord P A) n =
        (setup n).bind fun d =>
          letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
            let powsG₀ := (honestSRSWords P d (t d) α).1
            let powsG₁ := (honestSRSWords P d (t d) α).2
            (ProbComp.eval (A.commit n d)).bind fun ⟨ms, st⟩ =>
              match ms.find? fun m =>
                  P.G₁.add (d, powsG₁.getD 1 [], P.G₁.smul (d, m, powsG₁.getD 0 [])) ==
                    P.G₁.encode d 0 with
              | some m =>
                letI := Classical.propDecidable
                PMF.pure (decide (IsEncodedSDHSolution P d α
                  ((1 + m) % P.G₀.order d, powsG₀.getD 0 [])))
              | none =>
                (ProbComp.eval (sampleUnitModNat P n d)).bind fun μ =>
                  let s := wbbSimWords P d powsG₀ powsG₁ ms μ
                  (ProbComp.eval (A.forge n (d, s.1, s.2.1, s.2.2.1, s.2.2.2.1, st))).bind
                    fun out =>
                      letI := Classical.propDecidable
                      PMF.pure (decide (IsEncodedSDHSolution P d α
                        (wbbExtractWord P d powsG₀ s.2.2.2.2 μ out))) := by
      unfold tSDHGame wbbToSDHWord
      refine PMF.bind_congr_on_support _ _ _ fun d _ => ?_
      refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
      change (ProbComp.eval ((A.commit n d) >>= _)).bind _ = _
      rw [ProbComp.eval_bind, PMF.bind_bind]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨ms, st⟩ _ => ?_
      dsimp only
      cases ms.find? fun m =>
          P.G₁.add (d, (honestSRSWords P d (t d) α).2.getD 1 [],
            P.G₁.smul (d, m, (honestSRSWords P d (t d) α).2.getD 0 [])) == P.G₁.encode d 0 with
      | some m =>
        change (ProbComp.eval (pure _)).bind _ = _
        rw [ProbComp.eval_pure, PMF.pure_bind]; rfl
      | none =>
        change (ProbComp.eval (sampleUnitModNat P n d >>= fun μ =>
          let s := wbbSimWords P d (honestSRSWords P d (t d) α).1
              (honestSRSWords P d (t d) α).2 ms μ
          A.forge n (d, s.1, s.2.1, s.2.2.1, s.2.2.2.1, st) >>= fun out =>
            pure (wbbExtractWord P d (honestSRSWords P d (t d) α).1 s.2.2.2.2 μ out))).bind _ = _
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
        rfl
    rw [hreal]
    refine Game.advantage_bind_le_of_support _ _ _ fun d _ => ?_
    refine Game.advantage_bind_le_of_support _ _ _ fun α _ => ?_
    refine Game.advantage_bind_le_of_support _ _ _ fun ⟨ms, st⟩ _ => ?_
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    dsimp only
    cases ms.find? fun m =>
        P.G₁.add (d, (honestSRSWords P d (t d) α).2.getD 1 [],
          P.G₁.smul (d, m, (honestSRSWords P d (t d) α).2.getD 0 [])) == P.G₁.encode d 0 with
    | some _ => rw [Game.advantage_self]; exact zero_le
    | none =>
      let k : (ZMod (P.G₀.order d))ˣ → Game := fun u =>
        let s := wbbSimWords P d (honestSRSWords P d (t d) α).1
          (honestSRSWords P d (t d) α).2 ms (u : ZMod (P.G₀.order d)).val
        (ProbComp.eval (A.forge n (d, s.1, s.2.1, s.2.2.1, s.2.2.2.1, st))).bind fun out =>
          letI := Classical.propDecidable
          PMF.pure (decide (IsEncodedSDHSolution P d α
            (wbbExtractWord P d (honestSRSWords P d (t d) α).1 s.2.2.2.2
              (u : ZMod (P.G₀.order d)).val out)))
      have hcongr :
          ((ProbComp.eval (sampleUnitModNat P n d)).bind fun μ =>
            let s := wbbSimWords P d (honestSRSWords P d (t d) α).1
              (honestSRSWords P d (t d) α).2 ms μ
            (ProbComp.eval (A.forge n (d, s.1, s.2.1, s.2.2.1, s.2.2.2.1, st))).bind fun out =>
              letI := Classical.propDecidable
              PMF.pure (decide (IsEncodedSDHSolution P d α
                (wbbExtractWord P d (honestSRSWords P d (t d) α).1 s.2.2.2.2 μ out)))) =
          ((ProbComp.eval (sampleUnitModNat P n d)).bind fun μ =>
            k (if h : (μ : ZMod (P.G₀.order d)) ≠ 0 then Units.mk0 _ h else 1)) := by
        refine PMF.bind_congr_on_support _ _ _ fun μ hμ => ?_
        unfold sampleUnitModNat at hμ
        rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hμ
        obtain ⟨r, hr, rfl⟩ := hμ
        have hq2 := (P.G₀.prime_order d).two_le
        have hrlt : r < P.G₀.order d - 1 :=
          ProbComp.lt_of_mem_support_sampleModNat (by omega) hr
        have hne : ((r + 1 : ℕ) : ZMod (P.G₀.order d)) ≠ 0 := by
          intro h0; have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
        have hu : ((if h : ((r + 1 : ℕ) : ZMod (P.G₀.order d)) ≠ 0 then Units.mk0 _ h else 1 :
            (ZMod (P.G₀.order d))ˣ) : ZMod (P.G₀.order d)).val = r + 1 := by
          split_ifs
          rw [Units.val_mk0, ZMod.val_natCast_of_lt (by omega)]
        dsimp only [k]; rw [hu]
      rw [hcongr]
      exact advantage_bind_sampleUnit_le P n d k
  exact hstep1.trans (Game.succProbability_le_add_of_advantage_le
    (by rwa [Game.advantage_comm]))

/-- **Asymptotic `sEUF-wCMA` security of Weak Boneh–Boyen under `KZG.TSDH`** (BB04 §3 / BB08 §3):
if `TSDH P setup t` holds, then every uniform strict-PPT word-level weak-CMA forger succeeds with
negligible probability. -/
theorem negligible_wbbWordWcmaGame_of_tSDH (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (t : P.G₀.Desc → ℕ) (hTSDH : TSDH P setup t)
    {A : WBBWordForger P} (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (wbbWordWcmaGame P setup t A n) := by
  have h1 := hTSDH (wbbToSDHWord P A) (isPPTOn_wbbToSDHWord P hA)
  have h2 : Negligible (fun n : ℕ => (1 / 2 ^ n : ℝ≥0)) := by
    simpa [one_div] using negligible_inv_two_pow_of_le (f := id) fun _ => le_rfl
  exact negligible_of_le (h1.add h2) (succProbability_wbbWordWcmaGame_le_tSDHGame P setup t A)

end WordLevelWBB

end PaperLib.InformationTheory.Cryptography.Signature.BonehBoyen
