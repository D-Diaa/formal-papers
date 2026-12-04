/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Rat.Floor

import Mathlib.Data.Rat.Lemmas

/-!
# FRACTRAN Programs, Encodings, and Operational Semantics

This module establishes the foundational definitions, effective encodings, and deterministic
small-step operational semantics for Conway's FRACTRAN register-machine language under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Positive rationals (`PosRat`)**: extensional structure of strictly positive rationals, its
   reduced coprime-pair bijection `posRatEquivCoprime`, constructive `Primcodable` and `Denumerable`
   encodings, and primitive recursiveness of rational construction (`PosRat.mkPos`) and
   numerator/denominator extraction.
2. **FRACTRAN programs (`FractranProgram`)**: finite lists of positive rational fractions with
   extensionality, list bijection `fractranProgramEquivList`, `Primcodable` instance, and
   primitive recursive constructors/destructors.
3. **Operational semantics**: single-fraction multiplication `PosRat.tryMul`, deterministic step
   functions `FractranProgram.step` and `FractranProgram.stepOrZero`, iterated execution
   `FractranProgram.trajectory`, halting predicates `FractranProgram.Halts` and
   `FractranProgram.UniversalHalts`, primitive recursiveness of step and trajectory evaluation,
   and ceiling-based step upper bounds `FractranProgram.ceilBound`.
4. **Canonical benchmarks**: the universally halting empty program `emptyFractran`, the diverging
   unit-loop program `loopFractran`, and Conway's 7-fraction Hamming-weight program
   `hammingWeightFractran` on input `8 = 2 ^ 3` reaching `169 = 13 ^ 2` in 9 steps.

## Main declarations

- `PaperLib.Computability.PosRat`, `PaperLib.Computability.posRat_val_eq_div`,
  `PaperLib.Computability.posRatEquivCoprime`,
  `PaperLib.Computability.instPrimcodablePosRat`, `PaperLib.Computability.posRatDenumerable`,
  `PaperLib.Computability.PosRat.mkPos`, `PaperLib.Computability.PosRat.mkPos_val`,
  `PaperLib.Computability.primrec₂_posRat_mkPos`,
  `PaperLib.Computability.primrec_posRat_numNat`, `PaperLib.Computability.primrec_posRat_den`.
- `PaperLib.Computability.FractranProgram`, `PaperLib.Computability.fractranProgramEquivList`,
  `PaperLib.Computability.instPrimcodableFractranProgram`,
  `PaperLib.Computability.primrec_fractranProgram_mk`,
  `PaperLib.Computability.primrec_fractranProgram_fractions`.
- `PaperLib.Computability.PosRat.tryMul`, `PaperLib.Computability.PosRat.tryMul_def`,
  `PaperLib.Computability.PosRat.tryMul_eq_some_iff`, `PaperLib.Computability.PosRat.tryMul_pos`,
  `PaperLib.Computability.primrec₂_posRat_tryMul`,
  `PaperLib.Computability.FractranProgram.step`, `PaperLib.Computability.FractranProgram.step_def`,
  `PaperLib.Computability.FractranProgram.step_zero`,
  `PaperLib.Computability.FractranProgram.step_of_pos`,
  `PaperLib.Computability.FractranProgram.step_pos`,
  `PaperLib.Computability.primrec₂_fractranProgram_step`,
  `PaperLib.Computability.FractranProgram.stepOrZero`,
  `PaperLib.Computability.FractranProgram.stepOrZero_def`,
  `PaperLib.Computability.FractranProgram.stepOrZero_zero`,
  `PaperLib.Computability.FractranProgram.stepOrZero_eq_of_step`,
  `PaperLib.Computability.FractranProgram.stepOrZero_eq_zero_of_step_none`,
  `PaperLib.Computability.FractranProgram.stepOrZero_eq_zero_iff`,
  `PaperLib.Computability.primrec₂_fractranProgram_stepOrZero`,
  `PaperLib.Computability.FractranProgram.trajectory`,
  `PaperLib.Computability.FractranProgram.trajectory_def`,
  `PaperLib.Computability.FractranProgram.trajectory_zero`,
  `PaperLib.Computability.FractranProgram.trajectory_succ`,
  `PaperLib.Computability.FractranProgram.trajectory_add`,
  `PaperLib.Computability.FractranProgram.trajectory_eq_zero_of_le`,
  `PaperLib.Computability.primrec_fractranProgram_trajectory`,
  `PaperLib.Computability.primrec_fractranProgram_trajectory_eval`,
  `PaperLib.Computability.FractranProgram.Halts`,
  `PaperLib.Computability.FractranProgram.halts_def`,
  `PaperLib.Computability.FractranProgram.halts_zero`,
  `PaperLib.Computability.FractranProgram.halts_iff_trajectory_eq_zero`,
  `PaperLib.Computability.FractranProgram.UniversalHalts`,
  `PaperLib.Computability.FractranProgram.universalHalts_def`,
  `PaperLib.Computability.FractranProgram.ceilBound`,
  `PaperLib.Computability.FractranProgram.ceilBound_def`,
  `PaperLib.Computability.FractranProgram.one_le_ceilBound`,
  `PaperLib.Computability.FractranProgram.le_ceilBound_of_mem`,
  `PaperLib.Computability.FractranProgram.stepOrZero_le_mul_ceilBound`,
  `PaperLib.Computability.FractranProgram.stepOrZero_lt_mul_ceilBound_add_one`.
- `PaperLib.Computability.emptyFractran`, `PaperLib.Computability.emptyFractran_universalHalts`,
  `PaperLib.Computability.loopFractran`, `PaperLib.Computability.loopFractran_not_halts_one`,
  `PaperLib.Computability.loopFractran_not_universalHalts`,
  `PaperLib.Computability.hammingWeightFractran`,
  `PaperLib.Computability.hammingWeightFractran_trajectory_nine`,
  `PaperLib.Computability.hammingWeightFractran_step_169`,
  `PaperLib.Computability.hammingWeightFractran_halts_eight`.

## References

- J. H. Conway, *FRACTRAN: A Simple Universal Programming Language for Arithmetic*, in
  *Open Problems in Communication and Computation*, Springer, New York, 1987, 4–26,
  DOI `10.1007/978-1-4612-4808-8_2`.
- W. K. Czerwiński and Ł. Orlikowski, *Synthetic Undecidability of MSELL via FRACTRAN
  Mechanised in Coq*, FSCD 2021, LIPIcs **195**, 18:1–18:16,
  DOI `10.4230/lipics.fscd.2021.18`.
- P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural Numbers*,
  Elsevier, 1989, ISBN `978-0-444-87295-1`.
- M. M. Carneiro, *Formalizing Computability Theory via Partial Recursive Functions*, ITP 2019,
  LIPIcs **141**, 12:1–12:17, DOI `10.4230/lipics.itp.2019.12`.
-/

public section

namespace PaperLib.Computability

/-! ### Positive rationals and effective encodings -/

/-- A strictly positive rational number. -/
@[ext]
structure PosRat where
  /-- The underlying rational value. -/
  val : ℚ
  /-- Proof that the rational value is strictly positive. -/
  pos : 0 < val

/-- Every positive rational equals the ratio of its natural-number numerator `q.1.num.natAbs` and
denominator `q.1.den`. -/
theorem posRat_val_eq_div (q : PosRat) : q.1 = (q.1.num.natAbs : ℚ) / (q.1.den : ℚ) := by
  have hnum_pos : 0 < q.1.num := Rat.num_pos.mpr q.2
  have hnum_abs : (q.1.num.natAbs : ℤ) = q.1.num := Int.natAbs_of_nonneg hnum_pos.le
  calc
    q.1 = (q.1.num : ℚ) / (q.1.den : ℚ) := (Rat.num_div_den q.1).symm
    _ = ((q.1.num.natAbs : ℤ) : ℚ) / (q.1.den : ℚ) := by rw [hnum_abs]
    _ = (q.1.num.natAbs : ℚ) / (q.1.den : ℚ) := by rw [Int.cast_natCast]

private lemma rat_num_div_eq_of_coprime_nat {m n : ℕ} (hn : 0 < n) (hcop : Nat.Coprime m n) :
    ((m : ℚ) / (n : ℚ)).num = (m : ℤ) := by
  have hm_eq : (m : ℚ) = ((m : ℤ) : ℚ) := (Rat.cast_intCast m).symm
  have hn_eq : (n : ℚ) = ((n : ℤ) : ℚ) := (Rat.cast_intCast n).symm
  have hn0 : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hcop' : Nat.Coprime (m : ℤ).natAbs (n : ℤ).natAbs := by
    rw [Int.natAbs_natCast, Int.natAbs_natCast]
    exact hcop
  rw [hm_eq, hn_eq]
  exact Rat.num_div_eq_of_coprime hn0 hcop'

private lemma rat_den_div_eq_of_coprime_nat {m n : ℕ} (hn : 0 < n) (hcop : Nat.Coprime m n) :
    ((m : ℚ) / (n : ℚ)).den = n := by
  have hm_eq : (m : ℚ) = ((m : ℤ) : ℚ) := (Rat.cast_intCast m).symm
  have hn_eq : (n : ℚ) = ((n : ℤ) : ℚ) := (Rat.cast_intCast n).symm
  have hn0 : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hcop' : Nat.Coprime (m : ℤ).natAbs (n : ℤ).natAbs := by
    rw [Int.natAbs_natCast, Int.natAbs_natCast]
    exact hcop
  rw [hm_eq, hn_eq]
  have hden := Rat.den_div_eq_of_coprime hn0 hcop'
  exact Int.ofNat.inj hden

/-- Canonical bijection between positive rationals `PosRat` and shifted coprime pairs
`{ p : ℕ × ℕ // Nat.Coprime (p.1 + 1) (p.2 + 1) }`. -/
def posRatEquivCoprime : PosRat ≃ { p : ℕ × ℕ // Nat.Coprime (p.1 + 1) (p.2 + 1) } where
  toFun q := ⟨(q.1.num.natAbs - 1, q.1.den - 1), by
    have hnum_pos : 0 < q.1.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr q.2).ne'
    have hden_pos : 0 < q.1.den := q.1.den_pos
    rw [Nat.sub_add_cancel hnum_pos, Nat.sub_add_cancel hden_pos]
    exact q.1.reduced⟩
  invFun p := ⟨((p.1.1 + 1 : ℕ) : ℚ) / ((p.1.2 + 1 : ℕ) : ℚ), by positivity⟩
  left_inv q := by
    apply PosRat.ext
    have hnum_pos : 0 < q.1.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr q.2).ne'
    have hden_pos : 0 < q.1.den := q.1.den_pos
    dsimp only
    rw [Nat.sub_add_cancel hnum_pos, Nat.sub_add_cancel hden_pos]
    exact (posRat_val_eq_div q).symm
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, hcop⟩
    apply Subtype.ext
    apply Prod.ext <;> dsimp only
    · rw [rat_num_div_eq_of_coprime_nat (Nat.succ_pos b) hcop, Int.natAbs_natCast,
        Nat.add_sub_cancel]
    · rw [rat_den_div_eq_of_coprime_nat (Nat.succ_pos b) hcop]
      exact Nat.succ_sub_one b

@[simp, grind =]
theorem posRatEquivCoprime_apply (q : PosRat) :
    (posRatEquivCoprime q).1 = (q.1.num.natAbs - 1, q.1.den - 1) := by rfl

@[simp, grind =]
theorem posRatEquivCoprime_symm_apply
    (p : { p : ℕ × ℕ // Nat.Coprime (p.1 + 1) (p.2 + 1) }) :
    (posRatEquivCoprime.symm p).1 = ((p.1.1 + 1 : ℕ) : ℚ) / ((p.1.2 + 1 : ℕ) : ℚ) := by rfl

private def gcdStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 = 0 then p else (p.2, p.1 % p.2)

private lemma gcdStep_gcd (p : ℕ × ℕ) :
    Nat.gcd (gcdStep p).1 (gcdStep p).2 = Nat.gcd p.1 p.2 := by
  dsimp only [gcdStep]
  split_ifs with h
  · rfl
  · rw [Nat.gcd_comm p.2, ← Nat.gcd_rec, Nat.gcd_comm]

private lemma gcdStep_iterate_gcd (k : ℕ) (p : ℕ × ℕ) :
    Nat.gcd (gcdStep^[k] p).1 (gcdStep^[k] p).2 = Nat.gcd p.1 p.2 := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, gcdStep_gcd]

private lemma gcdStep_iterate_snd_eq_zero (k : ℕ) (p : ℕ × ℕ) (hp : p.2 ≤ k) :
    (gcdStep^[k] p).2 = 0 := by
  induction k generalizing p with
  | zero => simpa using hp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine ih _ ?_
    dsimp only [gcdStep]
    split_ifs with h
    · omega
    · have hlt := Nat.mod_lt p.1 (Nat.pos_of_ne_zero h)
      omega

private lemma primrec_nat_gcd : Primrec₂ Nat.gcd := by
  have hstep : Primrec gcdStep :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) Primrec.id
      (Primrec.pair Primrec.snd Primrec.nat_mod)
  refine (Primrec.fst.comp
    (Primrec.nat_iterate Primrec.snd Primrec.id (hstep.comp Primrec.snd).to₂)).to₂.of_eq
    fun a b ↦ ?_
  have hgcd := gcdStep_iterate_gcd b (a, b)
  rwa [gcdStep_iterate_snd_eq_zero b (a, b) le_rfl, Nat.gcd_zero_right] at hgcd

private lemma primrecRel_nat_coprime : PrimrecRel Nat.Coprime :=
  (Primrec.eq.comp primrec_nat_gcd (Primrec.const 1)).primrecRel

private lemma primrecPred_coprimePair :
    PrimrecPred fun p : ℕ × ℕ ↦ Nat.Coprime (p.1 + 1) (p.2 + 1) :=
  primrecRel_nat_coprime.comp (Primrec.succ.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)

/-- Local primitive-recursive encoding on shifted coprime pairs
`{ p : ℕ × ℕ // Nat.Coprime (p.1 + 1) (p.2 + 1) }`. -/
local instance instPrimcodableCoprimePair :
    Primcodable { p : ℕ × ℕ // Nat.Coprime (p.1 + 1) (p.2 + 1) } :=
  Primcodable.subtype (by exact primrecPred_coprimePair)

/-- Canonical primitive-recursive encoding on `PosRat` via `posRatEquivCoprime`. -/
instance instPrimcodablePosRat : Primcodable PosRat :=
  Primcodable.ofEquiv { p : ℕ × ℕ // Nat.Coprime (p.1 + 1) (p.2 + 1) } posRatEquivCoprime

private def coprimePairEquivNatSubtype :
    { p : ℕ × ℕ // Nat.Coprime (p.1 + 1) (p.2 + 1) } ≃
      { n : ℕ // Nat.Coprime (n.unpair.1 + 1) (n.unpair.2 + 1) } where
  toFun p := ⟨Nat.pair p.1.1 p.1.2, by simpa using p.2⟩
  invFun n := ⟨n.1.unpair, n.2⟩
  left_inv p := Subtype.ext (Nat.unpair_pair p.1.1 p.1.2)
  right_inv n := Subtype.ext (Nat.pair_unpair n.1)

private lemma infinite_coprimeNatSubtype :
    Infinite { n : ℕ // Nat.Coprime (n.unpair.1 + 1) (n.unpair.2 + 1) } := by
  refine Infinite.of_injective (fun m : ℕ ↦ ⟨Nat.pair m 0, by simp⟩) fun m₁ m₂ h ↦ ?_
  have hval := congrArg Subtype.val h
  have hfst := congrArg (fun k : ℕ ↦ k.unpair.1) hval
  simpa using hfst

/-- Constructive `Denumerable` structure on `PosRat` obtained via `Denumerable.ofEquiv` from
`Nat.Subtype.denumerable` (kept as an `@[instance_reducible]` definition rather than a global
instance so `Encodable PosRat` remains uniquely determined by `instPrimcodablePosRat`). -/
@[instance_reducible]
def posRatDenumerable : Denumerable PosRat :=
  have : Infinite { n : ℕ // Nat.Coprime (n.unpair.1 + 1) (n.unpair.2 + 1) } :=
    infinite_coprimeNatSubtype
  let d := Nat.Subtype.denumerable { n : ℕ | Nat.Coprime (n.unpair.1 + 1) (n.unpair.2 + 1) }
  @Denumerable.ofEquiv _ PosRat d (posRatEquivCoprime.trans coprimePairEquivNatSubtype)

/-- `PosRat` is infinite. -/
instance instInfinitePosRat : Infinite PosRat := by
  refine Infinite.of_injective (fun m : ℕ ↦ ⟨(m + 1 : ℕ), by positivity⟩) fun m₁ m₂ h ↦ ?_
  have hq : ((m₁ + 1 : ℕ) : ℚ) = ((m₂ + 1 : ℕ) : ℚ) := congrArg PosRat.val h
  exact Nat.succ.inj (Nat.cast_injective hq)

/-- Construct the positive rational `(a + 1) / (b + 1)` from natural numbers `a` and `b`. -/
def PosRat.mkPos (a b : ℕ) : PosRat :=
  ⟨((a + 1 : ℕ) : ℚ) / ((b + 1 : ℕ) : ℚ), by positivity⟩

/-- Definitional unfolding of the rational value of `PosRat.mkPos`. -/
theorem PosRat.mkPos_val (a b : ℕ) :
    (PosRat.mkPos a b).1 = ((a + 1 : ℕ) : ℚ) / ((b + 1 : ℕ) : ℚ) := by rfl

private lemma mkPos_val_reduced (a b : ℕ) :
    (PosRat.mkPos a b).1 =
      (((a + 1) / Nat.gcd (a + 1) (b + 1) : ℕ) : ℚ) /
        (((b + 1) / Nat.gcd (a + 1) (b + 1) : ℕ) : ℚ) := by
  set m := a + 1
  set n := b + 1
  set g := Nat.gcd m n
  have hg : 0 < g := Nat.gcd_pos_of_pos_right m (Nat.succ_pos b)
  have hm : m = g * (m / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm
  have hn : n = g * (n / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm
  have hgq : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  change (m : ℚ) / (n : ℚ) = ((m / g : ℕ) : ℚ) / ((n / g : ℕ) : ℚ)
  conv_lhs => rw [hm, hn]
  rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hgq]

private lemma mkPos_numNat_eq (a b : ℕ) :
    (PosRat.mkPos a b).1.num.natAbs = (a + 1) / Nat.gcd (a + 1) (b + 1) := by
  have hg : 0 < Nat.gcd (a + 1) (b + 1) :=
    Nat.gcd_pos_of_pos_right (a + 1) (Nat.succ_pos b)
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have hden : 0 < (b + 1) / Nat.gcd (a + 1) (b + 1) :=
    Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos b) (Nat.gcd_dvd_right (a + 1) (b + 1))) hg
  rw [mkPos_val_reduced, rat_num_div_eq_of_coprime_nat hden hcop, Int.natAbs_natCast]

private lemma mkPos_den_eq (a b : ℕ) :
    (PosRat.mkPos a b).1.den = (b + 1) / Nat.gcd (a + 1) (b + 1) := by
  have hg : 0 < Nat.gcd (a + 1) (b + 1) :=
    Nat.gcd_pos_of_pos_right (a + 1) (Nat.succ_pos b)
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have hden : 0 < (b + 1) / Nat.gcd (a + 1) (b + 1) :=
    Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos b) (Nat.gcd_dvd_right (a + 1) (b + 1))) hg
  rw [mkPos_val_reduced, rat_den_div_eq_of_coprime_nat hden hcop]

/-- Constructing positive rationals `PosRat.mkPos` is binary primitive recursive. -/
theorem primrec₂_posRat_mkPos : Primrec₂ PosRat.mkPos := by
  refine Primrec₂.mk <| (Primrec.of_equiv_iff posRatEquivCoprime).mp ?_
  refine Primrec.subtype_val_iff.mp ?_
  have hg : Primrec fun p : ℕ × ℕ ↦ Nat.gcd (p.1 + 1) (p.2 + 1) :=
    primrec_nat_gcd.comp (Primrec.succ.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)
  have hnum : Primrec fun p : ℕ × ℕ ↦ (p.1 + 1) / Nat.gcd (p.1 + 1) (p.2 + 1) - 1 :=
    Primrec.pred.comp (Primrec.nat_div.comp (Primrec.succ.comp Primrec.fst) hg)
  have hden : Primrec fun p : ℕ × ℕ ↦ (p.2 + 1) / Nat.gcd (p.1 + 1) (p.2 + 1) - 1 :=
    Primrec.pred.comp (Primrec.nat_div.comp (Primrec.succ.comp Primrec.snd) hg)
  exact (Primrec.pair hnum hden).of_eq fun p ↦ by
    simp [posRatEquivCoprime_apply, mkPos_numNat_eq, mkPos_den_eq]

/-- Extracting the reduced positive numerator `q ↦ q.1.num.natAbs` on `PosRat` is primitive
recursive. -/
theorem primrec_posRat_numNat : Primrec (fun q : PosRat ↦ q.1.num.natAbs) := by
  have h : Primrec fun q : PosRat ↦ (posRatEquivCoprime q).1.1 + 1 :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.subtype_val.comp Primrec.of_equiv))
  refine h.of_eq fun q ↦ ?_
  have hpos : 0 < q.1.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr q.2).ne'
  simp [posRatEquivCoprime_apply, Nat.sub_add_cancel hpos]

/-- Extracting the reduced positive denominator `q ↦ q.1.den` on `PosRat` is primitive
recursive. -/
theorem primrec_posRat_den : Primrec (fun q : PosRat ↦ q.1.den) := by
  have h : Primrec fun q : PosRat ↦ (posRatEquivCoprime q).1.2 + 1 :=
    Primrec.succ.comp (Primrec.snd.comp (Primrec.subtype_val.comp Primrec.of_equiv))
  refine h.of_eq fun q ↦ ?_
  simp [posRatEquivCoprime_apply, Nat.sub_add_cancel q.1.den_pos]

/-! ### FRACTRAN programs and effective encoding -/

/-- A FRACTRAN program is a finite ordered list of strictly positive rational fractions. -/
@[ext]
structure FractranProgram where
  /-- The ordered list of positive rational multipliers executed from left to right. -/
  fractions : List PosRat

/-- Canonical equivalence between `FractranProgram` and `List PosRat`. -/
def fractranProgramEquivList : FractranProgram ≃ List PosRat where
  toFun := FractranProgram.fractions
  invFun := FractranProgram.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem fractranProgramEquivList_apply (F : FractranProgram) :
    fractranProgramEquivList F = F.fractions := by rfl

@[simp, grind =]
theorem fractranProgramEquivList_symm_apply (l : List PosRat) :
    fractranProgramEquivList.symm l = ⟨l⟩ := by rfl

/-- Canonical `Primcodable` encoding on `FractranProgram` via `List PosRat`. -/
instance instPrimcodableFractranProgram : Primcodable FractranProgram :=
  Primcodable.ofEquiv (List PosRat) fractranProgramEquivList

/-- Constructing a `FractranProgram` from a list of positive rationals is primitive recursive. -/
theorem primrec_fractranProgram_mk : Primrec FractranProgram.mk :=
  (Primrec.of_equiv_symm (e := fractranProgramEquivList)).of_eq fun _ ↦ rfl

/-- Extracting the fraction list `FractranProgram.fractions` is primitive recursive. -/
theorem primrec_fractranProgram_fractions : Primrec FractranProgram.fractions :=
  (Primrec.of_equiv (e := fractranProgramEquivList)).of_eq fun _ ↦ rfl

/-! ### Operational semantics -/

/-- Attempt a single FRACTRAN multiplication by `q : PosRat` on natural number `n`: returns
`some ((n / q.1.den) * q.1.num.natAbs)` if `q.1.den ∣ n`, and `none` otherwise. -/
def PosRat.tryMul (q : PosRat) (n : ℕ) : Option ℕ :=
  if q.1.den ∣ n then some ((n / q.1.den) * q.1.num.natAbs) else none

/-- Definitional unfolding of `PosRat.tryMul`. -/
theorem PosRat.tryMul_def (q : PosRat) (n : ℕ) :
    q.tryMul n = if q.1.den ∣ n then some ((n / q.1.den) * q.1.num.natAbs) else none := by rfl

/-- A single-fraction transition `q.tryMul n = some m` holds if and only if `(n : ℚ) * q.1 = m`
in `ℚ`. -/
theorem PosRat.tryMul_eq_some_iff (q : PosRat) (n m : ℕ) :
    q.tryMul n = some m ↔ (n : ℚ) * q.1 = (m : ℚ) := by
  constructor
  · intro h
    dsimp only [PosRat.tryMul] at h
    split_ifs at h with hdvd
    · simp only [Option.some.injEq] at h
      obtain ⟨k, hk⟩ := hdvd
      have hden_pos : 0 < q.1.den := q.1.den_pos
      have hden_ne : (q.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
      have hdiv : n / q.1.den = k := by rw [hk, Nat.mul_div_cancel_left k hden_pos]
      rw [hdiv] at h
      subst h
      conv_lhs => rw [posRat_val_eq_div q]
      rw [hk, Nat.cast_mul, Nat.cast_mul]
      calc
        ((q.1.den : ℚ) * (k : ℚ)) * ((q.1.num.natAbs : ℚ) / (q.1.den : ℚ)) =
            (k : ℚ) * ((q.1.den : ℚ) * ((q.1.num.natAbs : ℚ) / (q.1.den : ℚ))) := by ring
        _ = (k : ℚ) * (q.1.num.natAbs : ℚ) := by rw [mul_div_cancel₀ _ hden_ne]
  · intro h
    have hden_pos : 0 < q.1.den := q.1.den_pos
    have hden_ne : (q.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    have hrat : (n : ℚ) * (q.1.num.natAbs : ℚ) = (m : ℚ) * (q.1.den : ℚ) := by
      conv_lhs at h => rw [posRat_val_eq_div q]
      calc
        (n : ℚ) * (q.1.num.natAbs : ℚ) =
            (n : ℚ) * (((q.1.num.natAbs : ℚ) / (q.1.den : ℚ)) * (q.1.den : ℚ)) := by
          rw [div_mul_cancel₀ _ hden_ne]
        _ = ((n : ℚ) * ((q.1.num.natAbs : ℚ) / (q.1.den : ℚ))) * (q.1.den : ℚ) := by ring
        _ = (m : ℚ) * (q.1.den : ℚ) := by rw [h]
    have hnat : n * q.1.num.natAbs = m * q.1.den := by exact_mod_cast hrat
    have hdvd_mul : q.1.den ∣ n * q.1.num.natAbs := ⟨m, by rw [hnat, mul_comm]⟩
    have hcop : Nat.Coprime q.1.den q.1.num.natAbs := q.1.reduced.symm
    have hdvd : q.1.den ∣ n := hcop.dvd_of_dvd_mul_right hdvd_mul
    dsimp only [PosRat.tryMul]
    rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hdvd).elim), Option.some.injEq]
    have hmul : ((n / q.1.den) * q.1.num.natAbs) * q.1.den = m * q.1.den := by
      calc
        ((n / q.1.den) * q.1.num.natAbs) * q.1.den =
            (n / q.1.den * q.1.den) * q.1.num.natAbs := by ring
        _ = n * q.1.num.natAbs := by rw [Nat.div_mul_cancel hdvd]
        _ = m * q.1.den := hnat
    exact Nat.mul_right_cancel hden_pos hmul

/-- Applying a positive rational transition `PosRat.tryMul` to a positive natural number produces
a positive natural number. -/
theorem PosRat.tryMul_pos {q : PosRat} {n m : ℕ} (hn : 0 < n) (h : q.tryMul n = some m) :
    0 < m := by
  have hrat := (PosRat.tryMul_eq_some_iff q n m).mp h
  have hq : (0 : ℚ) < (m : ℚ) := by
    rw [← hrat]
    exact mul_pos (Nat.cast_pos.mpr hn) q.2
  exact Nat.cast_pos.mp hq

/-- Single-fraction transition `PosRat.tryMul` is binary primitive recursive. -/
theorem primrec₂_posRat_tryMul : Primrec₂ PosRat.tryMul := by
  have hdvd : PrimrecRel fun (q : PosRat) (n : ℕ) ↦ q.1.den ∣ n :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (primrec_posRat_den.comp Primrec.fst))
      (Primrec.const 0)).primrecRel.of_eq fun q n ↦ by
      rw [Nat.dvd_iff_mod_eq_zero]
  have hval : Primrec fun p : PosRat × ℕ ↦ (p.2 / p.1.1.den) * p.1.1.num.natAbs :=
    Primrec.nat_mul.comp
      (Primrec.nat_div.comp Primrec.snd (primrec_posRat_den.comp Primrec.fst))
      (primrec_posRat_numNat.comp Primrec.fst)
  exact Primrec₂.mk <|
    Primrec.ite hdvd (Primrec.option_some.comp hval) (Primrec.const (none : Option ℕ))

/-- One deterministic FRACTRAN step from state `n : ℕ`: returns `none` if `n = 0` or if no
fraction denominator divides `n`, and `some m` for the first applicable fraction in
`F.fractions`. -/
def FractranProgram.step (F : FractranProgram) (n : ℕ) : Option ℕ :=
  if n = 0 then none else F.fractions.findSome? (fun q ↦ q.tryMul n)

/-- Definitional unfolding of `FractranProgram.step`. -/
theorem FractranProgram.step_def (F : FractranProgram) (n : ℕ) :
    F.step n = if n = 0 then none else F.fractions.findSome? (fun q ↦ q.tryMul n) := by rfl

@[simp, grind =]
theorem FractranProgram.step_zero (F : FractranProgram) : F.step 0 = none := by rfl

/-- On positive states `0 < n`, `F.step n` searches `F.fractions` from left to right using
`PosRat.tryMul`. -/
theorem FractranProgram.step_of_pos (F : FractranProgram) {n : ℕ} (hn : 0 < n) :
    F.step n = F.fractions.findSome? (fun q ↦ q.tryMul n) :=
  ite_eq_right_iff.mpr fun h0 ↦ (hn.ne' h0).elim

private lemma findSome?_eq_some_exists {α β : Type*} (l : List α) (f : α → Option β) (b : β) :
    l.findSome? f = some b → ∃ a ∈ l, f a = some b := by
  induction l with
  | nil => simp [List.findSome?]
  | cons a l ih =>
    simp only [List.findSome?]
    cases hfa : f a with
    | none =>
      intro h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩
    | some y =>
      intro h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨a, List.mem_cons_self, hfa⟩

/-- Any non-halting transition `F.step n = some m` produces a positive state `0 < m`. -/
theorem FractranProgram.step_pos {F : FractranProgram} {n m : ℕ} (h : F.step n = some m) :
    0 < m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at h
  · rw [F.step_of_pos hn] at h
    obtain ⟨q, _, hq⟩ := findSome?_eq_some_exists F.fractions (fun q ↦ q.tryMul n) m h
    exact PosRat.tryMul_pos hn hq

private lemma list_findSome?_eq_filterMap_head? {α β : Type*} (l : List α) (f : α → Option β) :
    l.findSome? f = (l.filterMap f).head? := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hfa : f a <;> simp only [List.findSome?, List.filterMap, hfa, List.head?_cons, ih]

/-- Deterministic FRACTRAN single-step evaluation `FractranProgram.step` is binary primitive
recursive. -/
theorem primrec₂_fractranProgram_step : Primrec₂ FractranProgram.step := by
  have hfind : Primrec fun p : FractranProgram × ℕ ↦
      p.1.fractions.findSome? (fun q ↦ q.tryMul p.2) := by
    have hf : Primrec fun p : FractranProgram × ℕ ↦ p.1.fractions :=
      primrec_fractranProgram_fractions.comp Primrec.fst
    have hg : Primrec₂ fun (p : FractranProgram × ℕ) (q : PosRat) ↦ q.tryMul p.2 :=
      Primrec₂.mk <|
        primrec₂_posRat_tryMul.comp (Primrec.snd (α := FractranProgram × ℕ) (β := PosRat))
          (Primrec.snd.comp Primrec.fst)
    exact (Primrec.list_head?.comp (Primrec.listFilterMap hf hg)).of_eq fun p ↦
      (list_findSome?_eq_filterMap_head? _ _).symm
  exact Primrec₂.mk <|
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
      (Primrec.const (none : Option ℕ)) hfind

/-- Totalized FRACTRAN step returning `0` on halting (`F.step n = none`) and `m` when
`F.step n = some m`. -/
def FractranProgram.stepOrZero (F : FractranProgram) (n : ℕ) : ℕ :=
  (F.step n).getD 0

/-- Definitional unfolding of `FractranProgram.stepOrZero`. -/
theorem FractranProgram.stepOrZero_def (F : FractranProgram) (n : ℕ) :
    F.stepOrZero n = (F.step n).getD 0 := by rfl

@[simp, grind =]
theorem FractranProgram.stepOrZero_zero (F : FractranProgram) : F.stepOrZero 0 = 0 := by rfl

/-- When `F.step n = some m`, `F.stepOrZero n` equals `m`. -/
theorem FractranProgram.stepOrZero_eq_of_step {F : FractranProgram} {n m : ℕ}
    (h : F.step n = some m) : F.stepOrZero n = m := by
  simp [FractranProgram.stepOrZero, h]

/-- When `F.step n = none`, `F.stepOrZero n` equals `0`. -/
theorem FractranProgram.stepOrZero_eq_zero_of_step_none {F : FractranProgram} {n : ℕ}
    (h : F.step n = none) : F.stepOrZero n = 0 := by
  simp [FractranProgram.stepOrZero, h]

/-- Totalized step `F.stepOrZero n` vanishes if and only if `F.step n = none`. -/
theorem FractranProgram.stepOrZero_eq_zero_iff (F : FractranProgram) (n : ℕ) :
    F.stepOrZero n = 0 ↔ F.step n = none := by
  rcases h : F.step n with _ | m
  · simp [F.stepOrZero_eq_zero_of_step_none h]
  · have hm : 0 < m := FractranProgram.step_pos h
    simp [F.stepOrZero_eq_of_step h, hm.ne']

/-- Totalized FRACTRAN single-step transition `FractranProgram.stepOrZero` is binary primitive
recursive. -/
theorem primrec₂_fractranProgram_stepOrZero : Primrec₂ FractranProgram.stepOrZero :=
  Primrec.option_getD.comp₂ primrec₂_fractranProgram_step (Primrec₂.const 0)

/-- The `k`-th state along the deterministic FRACTRAN trajectory starting from `n : ℕ`, with
halting absorbed into `0`. -/
def FractranProgram.trajectory (F : FractranProgram) (n : ℕ) (k : ℕ) : ℕ :=
  F.stepOrZero^[k] n

/-- Definitional unfolding of `FractranProgram.trajectory`. -/
theorem FractranProgram.trajectory_def (F : FractranProgram) (n k : ℕ) :
    F.trajectory n k = F.stepOrZero^[k] n := by rfl

@[simp, grind =]
theorem FractranProgram.trajectory_zero (F : FractranProgram) (n : ℕ) :
    F.trajectory n 0 = n := by rfl

@[simp, grind =]
theorem FractranProgram.trajectory_succ (F : FractranProgram) (n k : ℕ) :
    F.trajectory n (k + 1) = F.stepOrZero (F.trajectory n k) :=
  Function.iterate_succ_apply' F.stepOrZero k n

/-- Additive composition of FRACTRAN trajectories: running `a + b` steps equals running `b`
steps from the `a`-th state. -/
theorem FractranProgram.trajectory_add (F : FractranProgram) (n a b : ℕ) :
    F.trajectory n (a + b) = F.trajectory (F.trajectory n a) b := by
  simp only [FractranProgram.trajectory]
  rw [Nat.add_comm, Function.iterate_add_apply]

/-- Once a FRACTRAN trajectory reaches `0`, all subsequent states remain `0`. -/
theorem FractranProgram.trajectory_eq_zero_of_le {F : FractranProgram} {n k j : ℕ}
    (hk : F.trajectory n k = 0) (hkj : k ≤ j) : F.trajectory n j = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  clear hkj
  rw [F.trajectory_add, hk]
  induction d with
  | zero => rfl
  | succ d ih => rw [F.trajectory_succ, ih, F.stepOrZero_zero]

/-- Iterated execution `F.trajectory n` is primitive recursive in the step count `k`. -/
theorem primrec_fractranProgram_trajectory (F : FractranProgram) (n : ℕ) :
    Primrec (F.trajectory n) :=
  (Primrec.nat_iterate Primrec.id (Primrec.const n)
    (primrec₂_fractranProgram_stepOrZero.comp (Primrec.const F) Primrec.snd).to₂).of_eq
    fun _ ↦ rfl

/-- Universal trajectory evaluation `(F, n, k) ↦ F.trajectory n k` is primitive recursive. -/
theorem primrec_fractranProgram_trajectory_eval :
    Primrec (fun p : FractranProgram × ℕ × ℕ ↦ p.1.trajectory p.2.1 p.2.2) :=
  (Primrec.nat_iterate (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
    (Primrec₂.mk <| primrec₂_fractranProgram_stepOrZero.comp
      (Primrec.fst.comp Primrec.fst) Primrec.snd)).of_eq
    fun _ ↦ rfl

/-- A FRACTRAN program `F` halts on input `n` when some step `k` reaches a state where
`F.step (F.trajectory n k) = none`. -/
def FractranProgram.Halts (F : FractranProgram) (n : ℕ) : Prop :=
  ∃ k : ℕ, F.step (F.trajectory n k) = none

/-- Definitional characterization of `FractranProgram.Halts`. -/
theorem FractranProgram.halts_def (F : FractranProgram) (n : ℕ) :
    F.Halts n ↔ ∃ k : ℕ, F.step (F.trajectory n k) = none := Iff.rfl

/-- Every FRACTRAN program halts immediately on input `0`. -/
theorem FractranProgram.halts_zero (F : FractranProgram) : F.Halts 0 :=
  ⟨0, by simp⟩

/-- A FRACTRAN program halts on input `n` if and only if its totalized trajectory reaches `0`. -/
theorem FractranProgram.halts_iff_trajectory_eq_zero (F : FractranProgram) (n : ℕ) :
    F.Halts n ↔ ∃ k : ℕ, F.trajectory n k = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [F.trajectory_succ, F.stepOrZero_eq_zero_of_step_none hk]
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk, F.step_zero]⟩

/-- A FRACTRAN program `F` is universally halting if it halts on every natural number input. -/
def FractranProgram.UniversalHalts (F : FractranProgram) : Prop :=
  ∀ n : ℕ, F.Halts n

/-- Definitional characterization of `FractranProgram.UniversalHalts`. -/
theorem FractranProgram.universalHalts_def (F : FractranProgram) :
    F.UniversalHalts ↔ ∀ n : ℕ, F.Halts n := Iff.rfl

/-- A positive natural-number upper bound on the ceilings of all fractions in `F`. -/
def FractranProgram.ceilBound (F : FractranProgram) : ℕ :=
  F.fractions.foldr (fun q acc ↦ max ⌈q.1⌉₊ acc) 1

/-- Definitional unfolding of `FractranProgram.ceilBound`. -/
theorem FractranProgram.ceilBound_def (F : FractranProgram) :
    F.ceilBound = F.fractions.foldr (fun q acc ↦ max ⌈q.1⌉₊ acc) 1 := by rfl

private lemma foldr_max_ceil_ge (l : List PosRat) (b : ℕ) :
    b ≤ l.foldr (fun q acc ↦ max ⌈q.1⌉₊ acc) b := by
  induction l with
  | nil => exact le_rfl
  | cons q l ih => exact le_max_of_le_right ih

private lemma ceil_le_foldr_max_ceil {l : List PosRat} {b : ℕ} {q : PosRat} (hq : q ∈ l) :
    ⌈q.1⌉₊ ≤ l.foldr (fun r acc ↦ max ⌈r.1⌉₊ acc) b := by
  induction l with
  | nil => simp at hq
  | cons r l ih =>
    rcases List.mem_cons.mp hq with rfl | hql
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hql)

/-- The ceiling bound `F.ceilBound` is always at least `1`. -/
theorem FractranProgram.one_le_ceilBound (F : FractranProgram) : 1 ≤ F.ceilBound :=
  foldr_max_ceil_ge F.fractions 1

/-- Every fraction `q ∈ F.fractions` is bounded above by `(F.ceilBound : ℚ)`. -/
theorem FractranProgram.le_ceilBound_of_mem (F : FractranProgram) {q : PosRat}
    (hq : q ∈ F.fractions) : (q.1 : ℚ) ≤ (F.ceilBound : ℚ) := by
  have hle : ⌈q.1⌉₊ ≤ F.ceilBound := ceil_le_foldr_max_ceil hq
  exact (Nat.le_ceil q.1).trans (Nat.cast_le.mpr hle)

/-- Every single step `F.stepOrZero n` is bounded above by `n * F.ceilBound`. -/
theorem FractranProgram.stepOrZero_le_mul_ceilBound (F : FractranProgram) (n : ℕ) :
    F.stepOrZero n ≤ n * F.ceilBound := by
  rcases hstep : F.step n with _ | m
  · simp [F.stepOrZero_eq_zero_of_step_none hstep]
  · rw [F.stepOrZero_eq_of_step hstep]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hstep
    · rw [F.step_of_pos hn] at hstep
      obtain ⟨q, hq_mem, hq_try⟩ :=
        findSome?_eq_some_exists F.fractions (fun q ↦ q.tryMul n) m hstep
      have hrat := (PosRat.tryMul_eq_some_iff q n m).mp hq_try
      have hle : (m : ℚ) ≤ ((n * F.ceilBound : ℕ) : ℚ) := by
        rw [← hrat, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (F.le_ceilBound_of_mem hq_mem) (Nat.cast_nonneg n)
      exact_mod_cast hle

/-- On positive states `0 < n`, `F.stepOrZero n` is strictly bounded above by
`n * (F.ceilBound + 1)`. -/
theorem FractranProgram.stepOrZero_lt_mul_ceilBound_add_one (F : FractranProgram) {n : ℕ}
    (hn : 0 < n) : F.stepOrZero n < n * (F.ceilBound + 1) := by
  have hle := F.stepOrZero_le_mul_ceilBound n
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-! ### Benchmark witnesses -/

/-- The empty FRACTRAN program with no fractions. -/
@[expose] def emptyFractran : FractranProgram := ⟨[]⟩

/-- The empty FRACTRAN program halts on every natural number input. -/
theorem emptyFractran_universalHalts : emptyFractran.UniversalHalts := by
  intro n
  refine ⟨0, ?_⟩
  cases n <;> simp [emptyFractran, FractranProgram.step]

/-- The single-fraction looping FRACTRAN program `[1]`. -/
@[expose] def loopFractran : FractranProgram := ⟨[⟨1, by positivity⟩]⟩

private lemma loopFractran_step_one : loopFractran.step 1 = some 1 := by
  have htry : PosRat.tryMul ⟨(1 : ℚ), by positivity⟩ 1 = some 1 := by
    rw [PosRat.tryMul_eq_some_iff]
    norm_num
  rw [loopFractran, FractranProgram.step_of_pos _ Nat.one_pos]
  simp only [List.findSome?]
  rw [htry]

private lemma loopFractran_trajectory_one (k : ℕ) : loopFractran.trajectory 1 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [FractranProgram.trajectory_succ, ih,
      FractranProgram.stepOrZero_eq_of_step loopFractran_step_one]

/-- The single-fraction program `loopFractran` does not halt on input `1`. -/
theorem loopFractran_not_halts_one : ¬ loopFractran.Halts 1 := by
  rintro ⟨k, hk⟩
  rw [loopFractran_trajectory_one k, loopFractran_step_one] at hk
  cases hk

/-- The single-fraction program `loopFractran` is not universally halting. -/
theorem loopFractran_not_universalHalts : ¬ loopFractran.UniversalHalts :=
  fun h ↦ loopFractran_not_halts_one (h 1)

/-- Conway's 7-fraction FRACTRAN program computing the binary Hamming weight `s₂(m)` as
`2 ^ m ↦ ... ↦ 13 ^ s₂(m)`: `[33/20, 5/11, 13/10, 1/5, 2/3, 10/7, 7/2]`. -/
@[expose] def hammingWeightFractran : FractranProgram :=
  ⟨[⟨33 / 20, by norm_num⟩, ⟨5 / 11, by norm_num⟩, ⟨13 / 10, by norm_num⟩,
    ⟨1 / 5, by norm_num⟩, ⟨2 / 3, by norm_num⟩, ⟨10 / 7, by norm_num⟩,
    ⟨7 / 2, by norm_num⟩]⟩

private lemma tryMul_eq_some_of_div {q : PosRat} (a b : ℕ) (hb : 0 < b)
    (hq : q.1 = (a : ℚ) / (b : ℚ)) {n : ℕ} (hdvd : b ∣ n) :
    PosRat.tryMul q n = some ((n / b) * a) := by
  rw [PosRat.tryMul_eq_some_iff, hq]
  obtain ⟨k, rfl⟩ := hdvd
  rw [Nat.mul_div_cancel_left k hb]
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [Nat.cast_mul, Nat.cast_mul]
  calc
    ((b : ℚ) * (k : ℚ)) * ((a : ℚ) / (b : ℚ)) =
        (k : ℚ) * ((b : ℚ) * ((a : ℚ) / (b : ℚ))) := by ring
    _ = (k : ℚ) * (a : ℚ) := by rw [mul_div_cancel₀ _ hbq]

private lemma tryMul_eq_none_of_div {q : PosRat} (a b : ℕ) (hb : 0 < b)
    (hcop : a.Coprime b) (hq : q.1 = (a : ℚ) / (b : ℚ)) {n : ℕ} (hndvd : ¬ b ∣ n) :
    PosRat.tryMul q n = none := by
  rcases h : PosRat.tryMul q n with _ | m
  · rfl
  · exfalso
    rw [PosRat.tryMul_eq_some_iff, hq] at h
    have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hrat : (n : ℚ) * (a : ℚ) = (m : ℚ) * (b : ℚ) := by
      calc
        (n : ℚ) * (a : ℚ) = (n : ℚ) * (((a : ℚ) / (b : ℚ)) * (b : ℚ)) := by
          rw [div_mul_cancel₀ _ hbq]
        _ = ((n : ℚ) * ((a : ℚ) / (b : ℚ))) * (b : ℚ) := by ring
        _ = (m : ℚ) * (b : ℚ) := by rw [h]
    have hnat : n * a = m * b := by exact_mod_cast hrat
    have hdvd_mul : b ∣ n * a := ⟨m, by rw [hnat, mul_comm]⟩
    exact hndvd (hcop.symm.dvd_of_dvd_mul_right hdvd_mul)

private lemma tryMul_eq_ite_of_div {q : PosRat} (a b : ℕ) (hb : 0 < b) (hcop : a.Coprime b)
    (hq : q.1 = (a : ℚ) / (b : ℚ)) (n : ℕ) :
    PosRat.tryMul q n = if b ∣ n then some ((n / b) * a) else none := by
  by_cases h : b ∣ n
  · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim]
    exact tryMul_eq_some_of_div a b hb hq h
  · rw [ite_eq_right_iff.mpr fun hyes ↦ (h hyes).elim]
    exact tryMul_eq_none_of_div a b hb hcop hq h

private lemma findSome?_tryMul_cons_of_div (l : List PosRat) (q : PosRat) (a b n : ℕ)
    (hb : 0 < b) (hcop : a.Coprime b) (hq : q.1 = (a : ℚ) / (b : ℚ)) :
    (q :: l).findSome? (fun r ↦ r.tryMul n) =
      if b ∣ n then some ((n / b) * a) else l.findSome? (fun r ↦ r.tryMul n) := by
  have hq' := tryMul_eq_ite_of_div a b hb hcop hq n
  by_cases h : b ∣ n <;> simp [List.findSome?, hq', h]

private lemma hamming_step_eq (n : ℕ) (hn : 0 < n) :
    hammingWeightFractran.step n =
      if 20 ∣ n then some ((n / 20) * 33)
      else if 11 ∣ n then some ((n / 11) * 5)
      else if 10 ∣ n then some ((n / 10) * 13)
      else if 5 ∣ n then some ((n / 5) * 1)
      else if 3 ∣ n then some ((n / 3) * 2)
      else if 7 ∣ n then some ((n / 7) * 10)
      else if 2 ∣ n then some ((n / 2) * 7)
      else none := by
  rw [hammingWeightFractran, FractranProgram.step_of_pos _ hn]
  dsimp only
  rw [findSome?_tryMul_cons_of_div _ _ 33 20 n (by norm_num) (by decide) (by norm_num)]
  rw [findSome?_tryMul_cons_of_div _ _ 5 11 n (by norm_num) (by decide) (by norm_num)]
  rw [findSome?_tryMul_cons_of_div _ _ 13 10 n (by norm_num) (by decide) (by norm_num)]
  rw [findSome?_tryMul_cons_of_div _ _ 1 5 n (by norm_num) (by decide) (by norm_num)]
  rw [findSome?_tryMul_cons_of_div _ _ 2 3 n (by norm_num) (by decide) (by norm_num)]
  rw [findSome?_tryMul_cons_of_div _ _ 10 7 n (by norm_num) (by decide) (by norm_num)]
  rw [findSome?_tryMul_cons_of_div _ _ 7 2 n (by norm_num) (by decide) (by norm_num)]
  rfl

/-- Starting from `8 = 2 ^ 3`, Conway's Hamming-weight FRACTRAN program reaches `169 = 13 ^ 2`
in 9 steps (`8 ↦ 28 ↦ 40 ↦ 66 ↦ 30 ↦ 39 ↦ 26 ↦ 91 ↦ 130 ↦ 169`). -/
theorem hammingWeightFractran_trajectory_nine :
    hammingWeightFractran.trajectory 8 9 = 169 := by
  have hstep : ∀ n m : ℕ, 0 < n → hammingWeightFractran.step n = some m →
      hammingWeightFractran.stepOrZero n = m :=
    fun _ _ _ h ↦ FractranProgram.stepOrZero_eq_of_step h
  have s0 : hammingWeightFractran.stepOrZero 8 = 28 :=
    hstep 8 28 (by norm_num) (by rw [hamming_step_eq 8 (by norm_num)]; decide)
  have s1 : hammingWeightFractran.stepOrZero 28 = 40 :=
    hstep 28 40 (by norm_num) (by rw [hamming_step_eq 28 (by norm_num)]; decide)
  have s2 : hammingWeightFractran.stepOrZero 40 = 66 :=
    hstep 40 66 (by norm_num) (by rw [hamming_step_eq 40 (by norm_num)]; decide)
  have s3 : hammingWeightFractran.stepOrZero 66 = 30 :=
    hstep 66 30 (by norm_num) (by rw [hamming_step_eq 66 (by norm_num)]; decide)
  have s4 : hammingWeightFractran.stepOrZero 30 = 39 :=
    hstep 30 39 (by norm_num) (by rw [hamming_step_eq 30 (by norm_num)]; decide)
  have s5 : hammingWeightFractran.stepOrZero 39 = 26 :=
    hstep 39 26 (by norm_num) (by rw [hamming_step_eq 39 (by norm_num)]; decide)
  have s6 : hammingWeightFractran.stepOrZero 26 = 91 :=
    hstep 26 91 (by norm_num) (by rw [hamming_step_eq 26 (by norm_num)]; decide)
  have s7 : hammingWeightFractran.stepOrZero 91 = 130 :=
    hstep 91 130 (by norm_num) (by rw [hamming_step_eq 91 (by norm_num)]; decide)
  have s8 : hammingWeightFractran.stepOrZero 130 = 169 :=
    hstep 130 169 (by norm_num) (by rw [hamming_step_eq 130 (by norm_num)]; decide)
  change hammingWeightFractran.stepOrZero^[9] 8 = 169
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, s0, s1, s2, s3, s4, s5,
    s6, s7, s8]

/-- Conway's Hamming-weight FRACTRAN program halts at state `169 = 13 ^ 2`. -/
theorem hammingWeightFractran_step_169 : hammingWeightFractran.step 169 = none := by
  rw [hamming_step_eq 169 (by norm_num)]
  decide

/-- Conway's Hamming-weight FRACTRAN program halts on input `8`. -/
theorem hammingWeightFractran_halts_eight : hammingWeightFractran.Halts 8 :=
  ⟨9, by rw [hammingWeightFractran_trajectory_nine, hammingWeightFractran_step_169]⟩

end PaperLib.Computability
