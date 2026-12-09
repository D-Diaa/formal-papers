/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Foundations.Algebra.Negacyclic
public import CslibFrontier.Foundations.Data.ZMod.ModulusSwitch
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.VReInsPIRe
public import PaperLib.InformationTheory.Cryptography.RingLWE.AutomorphismKeySwitch

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FHEW / TFHE Blind Rotation and Programmable Bootstrapping

Formalizes the complete FHEW/TFHE programmable bootstrapping pipeline over
`Negacyclic (ZMod q) d` using the RGSW external product and CMux gate from `VReInsPIRe` (`M9`)
and base-`2^b` gadget decomposition from `AutomorphismKeySwitch` (`M6`):

1. **Negacyclic LUT Test Polynomial** (`monomialNeg`, `IsNegacyclicLUT`, `testPoly`,
   `coeffs_zero_monomial_mul_testPoly`): for any `f : ZMod (2 * d) → ZMod q` satisfying
   `f (k + d) = -f k`, multiplying `testPoly f` by `X^{-k}` places `f k` at coefficient `0`.
2. **`n`-Step CMux Blind Rotation** (`monomialMul`, `IsTFHEBootstrappingKey`, `tfheBlindRotate`,
   `tfheBlindRotate_phase_and_noise_le`): iterating `rgswCMux` over a binary LWE secret
   `s_in : Fin n → Bool` shifts the test polynomial by `-(b - ∑ i, s_in i * a_i)` with
   purely additive noise `‖e_br‖_∞ ≤ n * (2 * ℓ * d * B_u * B_rgsw)`.
3. **Sample Extraction** (`TFHELWECt`, `lwePhase`, `sampleExtract`, `sampleExtract_phase_eq`):
   extracts coefficient `0` of an RLWE ciphertext into a dimension-`d` LWE ciphertext under
   `S.coeffs` with exact phase equality.
4. **LWE Key-Switching** (`scalarDecomp`, `LWEKeySwitchKey`, `IsLWEKeySwitchKey`, `lweKeySwitch`,
   `lweKeySwitch_phase_and_noise_le`): base-`2^b_ks` key-switching from `S.coeffs` back to
   `s_in` with additive noise `≤ d * ℓ_ks * B_ks * B_lweks`.
5. **End-to-End Programmable Bootstrapping** (`lweModSwitch`, `tfhePBS`,
   `tfhePBS_phase_and_noise_le`, `tfhePBS_correct`): mod-switching `q → 2 * d`, blind rotation,
   sample extraction, and LWE key-switching yields a fresh LWE ciphertext of `f m` under `s_in`
   with output noise `n * (2 * ℓ * d * B_u * B_rgsw) + d * ℓ_ks * B_ks * B_lweks` independent
   of input noise, plus exact mod-switch rounding tolerance `(1 + hw(s_in)) / 2`.
6. **Non-Vacuity Witness** (`tfheWitnessLUT`, `witness_tfhe_d4_n2_q257`): concrete `d = 4,
   n = 2, q = 257` instantiation with a negacyclic sign LUT, non-zero input noise, and non-zero
   bootstrapping/key-switching noise.

## References
* L. Ducas and D. Micciancio, *FHEW: Bootstrapping Homomorphic Encryption in Less Than a
  Second*, EUROCRYPT 2015, LNCS 9056, pp. 617–640 (doi:10.1007/978-3-662-46800-5_24).
* I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*, ASIACRYPT 2016, LNCS 10031, pp. 3–33
  (doi:10.1007/978-3-662-53887-6_1).
* I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *TFHE: Fast Fully Homomorphic
  Encryption Over the Torus*, Journal of Cryptology 33 (2020), pp. 34–91
  (doi:10.1007/s00145-019-09319-x).
* C. Gentry, A. Sahai, and B. R. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*, CRYPTO 2013, LNCS 8042,
  pp. 75–92 (doi:10.1007/978-3-642-40041-4_5).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.RingLWE

open PaperLib.InformationTheory.Cryptography.ComputationalPIR
open Cslib
open scoped BigOperators Matrix

/-! ## Section 1: Negacyclic Monomials and LUT Test Polynomial -/

/-- Negacyclic monomial `X^e mod (X^d + 1)` in `Negacyclic R d` (and `0` when `d = 0`). -/
@[expose] def monomialNeg {R : Type*} [CommRing R] {d : ℕ} (e : ℕ) : Negacyclic R d :=
  if hd : d = 0 then 0 else negacyclicMonomial hd e

theorem monomialNeg_eq {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0) (e : ℕ) :
    monomialNeg (R := R) (d := d) e = negacyclicMonomial hd e :=
  dite_eq_right hd

theorem monomialNeg_add {R : Type*} [CommRing R] {d : ℕ} (e₁ e₂ : ℕ) :
    monomialNeg (R := R) (d := d) (e₁ + e₂) =
      monomialNeg (R := R) (d := d) e₁ * monomialNeg (R := R) (d := d) e₂ := by
  by_cases hd : d = 0
  · subst hd; simp [monomialNeg]
  · simp only [monomialNeg_eq hd, negacyclicMonomial_add]

theorem monomialNeg_mod_two_mul {R : Type*} [CommRing R] {d : ℕ} (e : ℕ) :
    monomialNeg (R := R) (d := d) (e % (2 * d)) = monomialNeg (R := R) (d := d) e := by
  by_cases hd : d = 0
  · subst hd; simp [monomialNeg]
  · simp only [monomialNeg_eq hd, negacyclicMonomial_mod_two_mul]

theorem castPoly_monomialNeg {d q : ℕ} (e : ℕ) :
    castPoly (q := q) (monomialNeg (R := ℤ) (d := d) e) =
      monomialNeg (R := ZMod q) (d := d) e := by
  by_cases hd : d = 0
  · subst hd; simp [monomialNeg]
  · simp only [monomialNeg_eq hd]
    exact mapPoly_negacyclicMonomial (Int.castRingHom (ZMod q)) hd e

theorem abs_monomialNeg_mul_le {d : ℕ} (e : ℕ) {p : Negacyclic ℤ d} {B : ℕ}
    (hp : ∀ j, |p.coeffs j| ≤ (B : ℤ)) (i : Fin d) :
    |(monomialNeg (R := ℤ) e * p).coeffs i| ≤ (B : ℤ) := by
  by_cases hd : d = 0
  · subst hd; exact Fin.elim0 i
  · rw [monomialNeg_eq hd]
    exact abs_negacyclicMonomial_mul_le hd e hp i

/-- A lookup table `f : ZMod (2 * d) → ZMod q` is negacyclic if `f (k + d) = -f k` for all
`k : ZMod (2 * d)`. -/
@[expose] def IsNegacyclicLUT (d q : ℕ) (f : ZMod (2 * d) → ZMod q) : Prop :=
  ∀ k : ZMod (2 * d), f (k + d) = -f k

/-- Encode a lookup table `f : ZMod (2 * d) → ZMod q` into the negacyclic test polynomial
`∑ j : Fin d, f j • X^j` in `Negacyclic (ZMod q) d`. -/
@[expose] def testPoly {d q : ℕ} (f : ZMod (2 * d) → ZMod q) : Negacyclic (ZMod q) d :=
  Negacyclic.ofCoeffs fun j : Fin d => f (j.val : ZMod (2 * d))

@[simp] theorem coeffs_testPoly {d q : ℕ} (f : ZMod (2 * d) → ZMod q) (j : Fin d) :
    (testPoly f).coeffs j = f (j.val : ZMod (2 * d)) := rfl

/-- **Test-polynomial lookup theorem**: for any negacyclic LUT `f` (`f (k + d) = -f k`) and
every `k : ℕ`, rotating `testPoly f` by `X^{-k}` (`monomialNeg (2 * d - k % (2 * d))`) places
`f k` at coefficient `0`. -/
theorem coeffs_zero_monomial_mul_testPoly {d q : ℕ} [NeZero d]
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (k : ℕ) :
    (monomialNeg (2 * d - k % (2 * d)) * testPoly f).coeffs 0 = f k := by
  have hd : d ≠ 0 := NeZero.ne d
  have hpos : 0 < d := Nat.pos_of_ne_zero hd
  set r : ℕ := k % (2 * d)
  have hr_lt : r < 2 * d := Nat.mod_lt k (by omega)
  let : NeZero (2 * d) := ⟨by omega⟩
  have hk_cast : (k : ZMod (2 * d)) = (r : ZMod (2 * d)) := by
    conv_lhs => rw [← Nat.div_add_mod k (2 * d)]
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  let j₀ : Fin d := ⟨(2 * d - r) % d, Nat.mod_lt _ hpos⟩
  rw [monomialNeg_eq hd, mul_comm, Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec,
    dotProduct, Finset.sum_eq_single j₀]
  · simp only [coeffs_negacyclicMonomial, j₀, ↓reduceIte, rotMatrix, Matrix.of_apply,
      coeffs_testPoly, Fin.val_zero, Nat.le_zero, Nat.zero_sub, add_zero]
    by_cases hr0 : r = 0
    · have hj0 : (2 * d - r) % d = 0 := by rw [hr0, Nat.sub_zero]; exact Nat.mul_mod_left 2 d
      have hdiv : (2 * d - r) / d = 2 := by
        rw [hr0, Nat.sub_zero, Nat.mul_div_cancel 2 hpos]
      rw [dite_eq_left hj0, hdiv, pow_two]
      simp only [neg_one_mul, neg_neg, mul_one, Nat.cast_zero, hk_cast, hr0]
    · by_cases hrd : r < d
      · have hmod : (2 * d - r) % d = d - r := by
          have hsub : 2 * d - r = d + (d - r) := by omega
          rw [hsub, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (by omega)]
        have hdiv : (2 * d - r) / d = 1 := by
          have hsub : 2 * d - r = d * 1 + (d - r) := by omega
          rw [hsub, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), add_zero]
        have hne : ¬((2 * d - r) % d = 0) := by rw [hmod]; omega
        have hidx : d - (2 * d - r) % d = r := by rw [hmod]; omega
        rw [dite_eq_right hne, hidx, hdiv, pow_one]
        simp only [mul_neg_one, neg_neg, hk_cast]
      · by_cases hreq : r = d
        · have hj0 : (2 * d - r) % d = 0 := by
            rw [hreq, show 2 * d - d = d by omega, Nat.mod_self]
          have hdiv : (2 * d - r) / d = 1 := by
            rw [hreq, show 2 * d - d = d by omega, Nat.div_self hpos]
          rw [dite_eq_left hj0, hdiv, pow_one, mul_neg_one, hk_cast, hreq]
          simpa only [Nat.cast_zero, zero_add] using (hf 0).symm
        · have hlt : 2 * d - r < d := by omega
          have hmod : (2 * d - r) % d = 2 * d - r := Nat.mod_eq_of_lt hlt
          have hdiv : (2 * d - r) / d = 0 := Nat.div_eq_of_lt hlt
          have hne : ¬((2 * d - r) % d = 0) := by rw [hmod]; omega
          have hidx : d - (2 * d - r) % d = r - d := by rw [hmod]; omega
          have hnat : r - d + d = r := by omega
          have hadd : ((r - d : ℕ) : ZMod (2 * d)) + (d : ZMod (2 * d)) = (r : ZMod (2 * d)) := by
            rw [← Nat.cast_add, hnat]
          rw [dite_eq_right hne, hidx, hdiv, pow_zero, mul_one, hk_cast, ← hadd, hf]
  · intro j _ hj
    have hne : (2 * d - r) % d ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [coeffs_negacyclicMonomial, hne]
  · intro hj; exact absurd (Finset.mem_univ j₀) hj

/-- `ZMod (2 * d)`-indexed variant of `coeffs_zero_monomial_mul_testPoly`. -/
theorem coeffs_zero_monomial_mul_testPoly_zmod {d q : ℕ} [NeZero d]
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (x : ZMod (2 * d)) :
    (monomialNeg (2 * d - x.val % (2 * d)) * testPoly f).coeffs 0 = f x := by
  simpa only [ZMod.natCast_zmod_val] using coeffs_zero_monomial_mul_testPoly f hf x.val

/-! ## Section 2: `n`-Step CMux Blind Rotation -/

/-- Multiply an RLWE ciphertext componentwise by the negacyclic monomial `X^e`. -/
@[expose] def monomialMul {d q : ℕ} (e : ℕ) (ct : RLWECt d q) : RLWECt d q :=
  (monomialNeg e * ct.1, monomialNeg e * ct.2)

theorem rlwePhase_monomialMul {d q : ℕ} (S : Negacyclic (ZMod q) d)
    (e : ℕ) (ct : RLWECt d q) :
    rlwePhase S (monomialMul e ct) = monomialNeg e * rlwePhase S ct :=
  rlwePhase_mul_const S (monomialNeg e) ct

/-- TFHE RGSW bootstrapping key predicate: `bk i` is a valid base-`2^b_g` RGSW encryption of
`if s_in i then 1 else 0` under RLWE secret `S` with integer noise `(e0 i, e1 i)`. -/
@[expose] def IsTFHEBootstrappingKey {d q ℓ n : ℕ} (b_g : ℕ)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCt d q ℓ) (e0 e1 : Fin n → Fin ℓ → Negacyclic ℤ d) : Prop :=
  ∀ i : Fin n, IsRGSWCt b_g S (if s_in i then 1 else 0) (bk i) (e0 i) (e1 i)

/-- Iterate `k` CMux blind-rotation steps over `(bk, a)` starting from accumulator `acc`. -/
@[expose] def tfheBlindRotateSteps {d q : ℕ} (b_g ℓ : ℕ) :
    ∀ k : ℕ, (Fin k → RGSWCt d q ℓ) → (Fin k → ZMod (2 * d)) → RLWECt d q → RLWECt d q
  | 0, _, _, acc => acc
  | k + 1, bk, a, acc =>
    let acc' := rgswCMux b_g ℓ (bk 0) acc (monomialMul (a 0).val acc)
    tfheBlindRotateSteps b_g ℓ k (fun i => bk i.succ) (fun i => a i.succ) acc'

/-- **TFHE `n`-step CMux Blind Rotation (`tfheBlindRotate`)**:
initializes accumulator `(0, X^{-b} * tv)` and iterates `rgswCMux b_g ℓ (bk i) acc (X^{a_i} * acc)`
over `i : Fin n`. -/
@[expose] def tfheBlindRotate {d q ℓ n : ℕ} (b_g : ℕ)
    (bk : Fin n → RGSWCt d q ℓ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) : RLWECt d q :=
  tfheBlindRotateSteps b_g ℓ n bk a (0, monomialNeg (2 * d - b.val % (2 * d)) * tv)

private lemma monomialNeg_step_exp {d q : ℕ} [NeZero d] (x y : ZMod (2 * d)) :
    monomialNeg (R := ZMod q) (d := d) y.val *
        monomialNeg (R := ZMod q) (d := d) (2 * d - x.val % (2 * d)) =
      monomialNeg (R := ZMod q) (d := d) (2 * d - (x - y).val % (2 * d)) := by
  have hd : d ≠ 0 := NeZero.ne d
  let : NeZero (2 * d) := ⟨by omega⟩
  have h2d : 0 < 2 * d := by omega
  have hx : x.val < 2 * d := ZMod.val_lt x
  have hxy : (x - y).val < 2 * d := ZMod.val_lt (x - y)
  have hmod : (y.val + (2 * d - x.val % (2 * d))) % (2 * d) =
      (2 * d - (x - y).val % (2 * d)) % (2 * d) := by
    have hcast : ((y.val + (2 * d - x.val % (2 * d)) : ℕ) : ZMod (2 * d)) =
        ((2 * d - (x - y).val % (2 * d) : ℕ) : ZMod (2 * d)) := by
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hxy,
        Nat.cast_add, Nat.cast_sub hx.le, Nat.cast_sub hxy.le,
        ZMod.natCast_self, zero_sub, zero_sub, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    have hval := congrArg ZMod.val hcast
    simpa only [ZMod.val_natCast] using hval
  rw [← monomialNeg_add, ← monomialNeg_mod_two_mul, hmod, monomialNeg_mod_two_mul]

private theorem tfheBlindRotateSteps_phase_aux {d q ℓ : ℕ} [NeZero d] [NeZero q]
    (b_g B_u B_rgsw : ℕ) (hq : q ≤ 2 ^ (ℓ * b_g)) (hBu : 2 ^ b_g ≤ B_u)
    (S : Negacyclic (ZMod q) d) (tv : Negacyclic (ZMod q) d) :
    ∀ (k B_in : ℕ) (s_in : Fin k → Bool) (bk : Fin k → RGSWCt d q ℓ)
      (e0 e1 : Fin k → Fin ℓ → Negacyclic ℤ d)
      (_hbk : IsTFHEBootstrappingKey b_g S s_in bk e0 e1)
      (_he0 : ∀ r j i, |(e0 r j).coeffs i| ≤ B_rgsw)
      (_he1 : ∀ r j i, |(e1 r j).coeffs i| ≤ B_rgsw)
      (a : Fin k → ZMod (2 * d)) (accExp : ZMod (2 * d)) (acc : RLWECt d q)
      (e_in : Negacyclic ℤ d)
      (_hacc : rlwePhase S acc =
        monomialNeg (2 * d - accExp.val % (2 * d)) * tv + castPoly e_in)
      (_hein : ∀ i : Fin d, |e_in.coeffs i| ≤ B_in),
      ∃ e_out : Negacyclic ℤ d,
        rlwePhase S (tfheBlindRotateSteps b_g ℓ k bk a acc) =
          monomialNeg (2 * d - (accExp - ∑ r : Fin k, if s_in r then a r else 0).val %
            (2 * d)) * tv + castPoly e_out ∧
        ∀ i : Fin d, |e_out.coeffs i| ≤ B_in + k * (2 * ℓ * d * B_u * B_rgsw)
  | 0, B_in, s_in, _, _, _, _, _, _, a, accExp, acc, e_in, hacc, hein => by
      refine ⟨e_in, ?_, fun i => (hein i).trans (by omega)⟩
      simpa only [tfheBlindRotateSteps, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
        using hacc
  | k + 1, B_in, s_in, bk, e0, e1, hbk, he0, he1, a, accExp, acc, e_in, hacc, hein => by
      let acc1 := monomialMul (a 0).val acc
      let acc' := rgswCMux b_g ℓ (bk 0) acc acc1
      let accExp' := accExp - if s_in 0 then a 0 else 0
      let e_ext := rgswExtNoise b_g ℓ (acc1 - acc) (e0 0) (e1 0)
      let e' := (if s_in 0 then monomialNeg (a 0).val * e_in else e_in) + e_ext
      have hphase1 : rlwePhase S acc1 =
          monomialNeg (2 * d - (accExp - a 0).val % (2 * d)) * tv +
            castPoly (monomialNeg (a 0).val * e_in) := by
        rw [show acc1 = monomialMul (a 0).val acc from rfl, rlwePhase_monomialMul, hacc,
          mul_add, ← mul_assoc, monomialNeg_step_exp, map_mul, castPoly_monomialNeg]
      have hcmux := rgswCMux_phase_bool b_g ℓ B_u B_rgsw hq hBu S (s_in 0) (bk 0)
        (e0 0) (e1 0) (hbk 0) (he0 0) (he1 0) acc acc1
      have hacc' : rlwePhase S acc' =
          monomialNeg (2 * d - accExp'.val % (2 * d)) * tv + castPoly e' := by
        dsimp only [acc', accExp', e']
        rw [hcmux.1]
        cases hbit : s_in 0
        · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, hacc, map_add, add_assoc]
          rfl
        · simp only [↓reduceIte, hphase1, map_add, add_assoc]
          rfl
      have he' : ∀ i : Fin d, |e'.coeffs i| ≤ B_in + 2 * ℓ * d * B_u * B_rgsw := fun i => by
        have hbase : |(if s_in 0 then monomialNeg (a 0).val * e_in else e_in).coeffs i| ≤
            (B_in : ℤ) := by
          cases s_in 0
          · simpa only [Bool.false_eq_true, ↓reduceIte] using hein i
          · simpa only [↓reduceIte] using abs_monomialNeg_mul_le (a 0).val hein i
        dsimp only [e']
        rw [Negacyclic.coeffs_add, Pi.add_apply]
        simpa only [Nat.cast_add] using (abs_add_le _ _).trans (add_le_add hbase (hcmux.2 i))
      obtain ⟨e_out, hout_ph, hout_bd⟩ := tfheBlindRotateSteps_phase_aux b_g B_u B_rgsw hq hBu S
        tv k (B_in + 2 * ℓ * d * B_u * B_rgsw) (fun r => s_in r.succ) (fun r => bk r.succ)
        (fun r => e0 r.succ) (fun r => e1 r.succ) (fun r => hbk r.succ) (fun r => he0 r.succ)
        (fun r => he1 r.succ) (fun r => a r.succ) accExp' acc' e' hacc' he'
      have hexp_eq : accExp' - ∑ r : Fin k, (if s_in r.succ then a r.succ else 0) =
          accExp - ∑ r : Fin (k + 1), if s_in r then a r else 0 := by
        rw [Fin.sum_univ_succ]; dsimp only [accExp']; ring
      refine ⟨e_out, ?_, fun i => (hout_bd i).trans_eq (by push_cast; ring)⟩
      simpa only [tfheBlindRotateSteps, acc', acc1, hexp_eq] using hout_ph

/-- **`n`-Step CMux Blind Rotation Phase and Purely Additive Noise Bound
(`tfheBlindRotate_phase_and_noise_le`)**:
blind-rotating `tv` over `(a, b)` under valid bootstrapping key `bk` for binary secret `s_in`
produces an RLWE encryption of `X^{-(b - ∑ i, s_in i * a_i)} * tv` with purely additive noise
`‖e_br‖_∞ ≤ n * (2 * ℓ * d * B_u * B_rgsw)`. -/
theorem tfheBlindRotate_phase_and_noise_le {d q ℓ n : ℕ} [NeZero d] [NeZero q]
    (b_g B_u B_rgsw : ℕ) (hq : q ≤ 2 ^ (ℓ * b_g)) (hBu : 2 ^ b_g ≤ B_u)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool) (bk : Fin n → RGSWCt d q ℓ)
    (e0 e1 : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsTFHEBootstrappingKey b_g S s_in bk e0 e1)
    (he0 : ∀ k j i, |(e0 k j).coeffs i| ≤ B_rgsw)
    (he1 : ∀ k j i, |(e1 k j).coeffs i| ≤ B_rgsw)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) :
    ∃ e_br : Negacyclic ℤ d,
      rlwePhase S (tfheBlindRotate b_g bk a b tv) =
        monomialNeg (2 * d - (b - ∑ i : Fin n, if s_in i then a i else 0).val % (2 * d)) *
          tv + castPoly e_br ∧
      ∀ i : Fin d, |e_br.coeffs i| ≤ n * (2 * ℓ * d * B_u * B_rgsw) := by
  obtain ⟨e_out, hph, hbd⟩ :=
    tfheBlindRotateSteps_phase_aux b_g B_u B_rgsw hq hBu S tv n 0 s_in bk e0 e1 hbk he0 he1 a b
      (0, monomialNeg (2 * d - b.val % (2 * d)) * tv) 0
      (by simp [rlwePhase]) (fun i => by simp)
  exact ⟨e_out, hph, fun i => by simpa only [tfheBlindRotate, Nat.cast_zero, zero_add] using hbd i⟩

/-- Blind rotation of `testPoly f` places `f (b - ∑ i, s_in i * a_i)` at coefficient `0` with
purely additive noise `‖e_br‖_∞ ≤ n * (2 * ℓ * d * B_u * B_rgsw)`. -/
theorem tfheBlindRotate_testPoly_coeff0 {d q ℓ n : ℕ} [NeZero d] [NeZero q]
    (b_g B_u B_rgsw : ℕ) (hq : q ≤ 2 ^ (ℓ * b_g)) (hBu : 2 ^ b_g ≤ B_u)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool) (bk : Fin n → RGSWCt d q ℓ)
    (e0 e1 : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsTFHEBootstrappingKey b_g S s_in bk e0 e1)
    (he0 : ∀ k j i, |(e0 k j).coeffs i| ≤ B_rgsw)
    (he1 : ∀ k j i, |(e1 k j).coeffs i| ≤ B_rgsw)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) :
    ∃ e_br : Negacyclic ℤ d,
      (rlwePhase S (tfheBlindRotate b_g bk a b (testPoly f))).coeffs 0 =
        f (b - ∑ i : Fin n, if s_in i then a i else 0) + (castPoly e_br).coeffs 0 ∧
      ∀ i : Fin d, |e_br.coeffs i| ≤ n * (2 * ℓ * d * B_u * B_rgsw) := by
  obtain ⟨e_br, hph, hbd⟩ := tfheBlindRotate_phase_and_noise_le b_g B_u B_rgsw hq hBu S s_in bk e0
    e1 hbk he0 he1 a b (testPoly f)
  refine ⟨e_br, ?_, hbd⟩
  rw [hph, Negacyclic.coeffs_add, Pi.add_apply, coeffs_zero_monomial_mul_testPoly_zmod f hf]

/-! ## Section 3: Sample Extraction -/

/-- A dimension-`n` LWE ciphertext `(a, b)` over `ZMod q`. -/
abbrev TFHELWECt (n q : ℕ) : Type :=
  (Fin n → ZMod q) × ZMod q

/-- Decryption phase `b - a ⬝ᵥ s` of an LWE ciphertext `ct = (a, b)` under secret `s`. -/
@[expose] def lwePhase {n q : ℕ} (s : Fin n → ZMod q) (ct : TFHELWECt n q) : ZMod q :=
  ct.2 - ct.1 ⬝ᵥ s

/-- **Sample Extraction (`sampleExtract`)**: extracts coefficient `0` of an RLWE ciphertext
`(A, B)` over `Negacyclic (ZMod q) d` into an LWE ciphertext `(a_ext, B.coeffs 0)` under
`S.coeffs`, where `a_ext 0 = A.coeffs 0` and `a_ext j = -A.coeffs (d - j)` for `j > 0`. -/
@[expose] def sampleExtract {d q : ℕ} [NeZero d] (ct : RLWECt d q) : TFHELWECt d q :=
  (fun j : Fin d =>
    if hj : j.val = 0 then ct.1.coeffs 0
    else -ct.1.coeffs ⟨d - j.val, by have := j.isLt; omega⟩,
   ct.2.coeffs 0)

/-- **Exact Sample Extraction Phase Identity (`sampleExtract_phase_eq`)**:
`(sampleExtract ct).2 - (sampleExtract ct).1 ⬝ᵥ S.coeffs = (rlwePhase S ct).coeffs 0`. -/
theorem sampleExtract_phase_eq {d q : ℕ} [NeZero d]
    (S : Negacyclic (ZMod q) d) (ct : RLWECt d q) :
    (sampleExtract ct).2 - (sampleExtract ct).1 ⬝ᵥ S.coeffs = (rlwePhase S ct).coeffs 0 := by
  simp only [sampleExtract, rlwePhase, Negacyclic.coeffs_sub, Pi.sub_apply,
    Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [rotMatrix, Matrix.of_apply, Fin.val_zero, Nat.le_zero, Nat.zero_sub, add_zero]
  split_ifs <;> rfl

/-! ## Section 4: LWE Key-Switching -/

/-- Least-significant-first base-`2^b_ks` digit decomposition of a scalar `x : ZMod q` into
`ℓ_ks` integer digits. -/
@[expose] def scalarDecomp {q : ℕ} (b_ks ℓ_ks : ℕ) (x : ZMod q) : Fin ℓ_ks → ℤ :=
  fun r => ↑((x.val / 2 ^ (r.val * b_ks)) % 2 ^ b_ks)

theorem abs_scalarDecomp_le {q : ℕ} (b_ks ℓ_ks : ℕ) (x : ZMod q) (r : Fin ℓ_ks) :
    |scalarDecomp b_ks ℓ_ks x r| ≤ (2 ^ b_ks : ℕ) := by
  have hp : (polyDecomp (d := 1) b_ks ℓ_ks (Negacyclic.ofCoeffs fun _ => x) r).coeffs 0 =
      scalarDecomp b_ks ℓ_ks x r := rfl
  rw [← hp]
  exact abs_polyDecomp_le b_ks ℓ_ks _ r 0

theorem scalarDecomp_recompose {q : ℕ} [NeZero q] (b_ks ℓ_ks : ℕ) (hq : q ≤ 2 ^ (ℓ_ks * b_ks))
    (x : ZMod q) :
    (∑ r : Fin ℓ_ks, (2 ^ (r.val * b_ks) : ZMod q) * (scalarDecomp b_ks ℓ_ks x r : ZMod q)) =
      x := by
  let p : Negacyclic (ZMod q) 1 := Negacyclic.ofCoeffs fun _ => x
  have hrec := congrArg (fun q_p : Negacyclic (ZMod q) 1 => q_p.coeffs 0)
    (polyDecomp_recompose b_ks ℓ_ks hq p)
  simpa only [scalarDecomp, Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul,
    Pi.smul_apply, coeffs_castPoly, coeffs_polyDecomp, smul_eq_mul, p,
    Negacyclic.coeffs_ofCoeffs, Int.cast_natCast] using hrec

/-- Base-`2^b_ks` LWE key-switching key from `d` coordinates to `n` coordinates with gadget
length `ℓ_ks`. -/
abbrev LWEKeySwitchKey (d n q ℓ_ks : ℕ) : Type :=
  Fin d → Fin ℓ_ks → TFHELWECt n q

/-- Validity predicate for an LWE key-switching key from `S_in : Fin d → ZMod q` to
`s_out : Fin n → ZMod q` with integer errors `e_ksk`. -/
@[expose] def IsLWEKeySwitchKey {d n q ℓ_ks : ℕ} (b_ks : ℕ)
    (s_out : Fin n → ZMod q) (S_in : Fin d → ZMod q)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ) : Prop :=
  ∀ (j : Fin d) (r : Fin ℓ_ks),
    lwePhase s_out (ksk j r) = (2 ^ (r.val * b_ks) : ZMod q) * S_in j + (e_ksk j r : ZMod q)

/-- **LWE Key-Switching (`lweKeySwitch`)**: switches a dimension-`d` LWE ciphertext under `S_in`
to a dimension-`n` LWE ciphertext under `s_out`. -/
@[expose] def lweKeySwitch {d n q ℓ_ks : ℕ} (b_ks : ℕ)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (ct : TFHELWECt d q) : TFHELWECt n q :=
  let u := fun j => scalarDecomp b_ks ℓ_ks (ct.1 j)
  (-∑ j : Fin d, ∑ r : Fin ℓ_ks, (u j r : ZMod q) • (ksk j r).1,
    ct.2 - ∑ j : Fin d, ∑ r : Fin ℓ_ks, (u j r : ZMod q) * (ksk j r).2)

/-- Integer key-switching noise scalar `∑ j, ∑ r, u j r * e_ksk j r`. -/
@[expose] def lweKSNoise {d q ℓ_ks : ℕ} (b_ks : ℕ) (a_in : Fin d → ZMod q)
    (e_ksk : Fin d → Fin ℓ_ks → ℤ) : ℤ :=
  ∑ j : Fin d, ∑ r : Fin ℓ_ks, scalarDecomp b_ks ℓ_ks (a_in j) r * e_ksk j r

/-- **Exact LWE key-switching phase identity and additive noise bound**
(`|e_ks| ≤ d * ℓ_ks * B_ks * B_lweks`). -/
theorem lweKeySwitch_phase_and_noise_le {d n q ℓ_ks : ℕ} [NeZero q]
    (b_ks B_ks B_lweks : ℕ) (hq : q ≤ 2 ^ (ℓ_ks * b_ks)) (hBks : 2 ^ b_ks ≤ B_ks)
    (s_out : Fin n → ZMod q) (S_in : Fin d → ZMod q)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks s_out S_in ksk e_ksk)
    (he : ∀ j r, |e_ksk j r| ≤ B_lweks) (ct : TFHELWECt d q) :
    let e_ks := lweKSNoise b_ks ct.1 e_ksk
    lwePhase s_out (lweKeySwitch b_ks ksk ct) = lwePhase S_in ct - (e_ks : ZMod q) ∧
    |e_ks| ≤ (d * ℓ_ks * B_ks * B_lweks : ℕ) := by
  let u := fun j => scalarDecomp b_ks ℓ_ks (ct.1 j)
  have hsum :
      (∑ j : Fin d, ∑ r : Fin ℓ_ks, (u j r : ZMod q) * (ksk j r).2) -
        (∑ j : Fin d, ∑ r : Fin ℓ_ks, (u j r : ZMod q) • (ksk j r).1) ⬝ᵥ s_out =
      ct.1 ⬝ᵥ S_in + (lweKSNoise b_ks ct.1 e_ksk : ZMod q) := by
    have hdot :
        (∑ j : Fin d, ∑ r : Fin ℓ_ks, (u j r : ZMod q) • (ksk j r).1) ⬝ᵥ s_out =
          ∑ j : Fin d, ∑ r : Fin ℓ_ks, (u j r : ZMod q) * ((ksk j r).1 ⬝ᵥ s_out) := by
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Finset.mul_sum, mul_assoc]
    rw [hdot, ← Finset.sum_sub_distrib]
    calc
      ∑ j : Fin d, ((∑ r : Fin ℓ_ks, (u j r : ZMod q) * (ksk j r).2) -
          ∑ r : Fin ℓ_ks, (u j r : ZMod q) * ((ksk j r).1 ⬝ᵥ s_out))
          = ∑ j : Fin d, ∑ r : Fin ℓ_ks, (u j r : ZMod q) * lwePhase s_out (ksk j r) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [lwePhase]; ring
      _ = ∑ j : Fin d, ∑ r : Fin ℓ_ks,
            ((2 ^ (r.val * b_ks) : ZMod q) * (u j r : ZMod q) * S_in j +
              (u j r : ZMod q) * (e_ksk j r : ZMod q)) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
            rw [hksk j r]; ring
      _ = (∑ j : Fin d, (∑ r : Fin ℓ_ks,
              (2 ^ (r.val * b_ks) : ZMod q) * (u j r : ZMod q)) * S_in j) +
            (lweKSNoise b_ks ct.1 e_ksk : ZMod q) := by
            simp only [Finset.sum_add_distrib, Finset.sum_mul, lweKSNoise, Int.cast_sum,
              Int.cast_mul]; rfl
      _ = ct.1 ⬝ᵥ S_in + (lweKSNoise b_ks ct.1 e_ksk : ZMod q) := by
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [scalarDecomp_recompose b_ks ℓ_ks hq (ct.1 j)]
  refine ⟨?_, ?_⟩
  · simp only [lwePhase, lweKeySwitch, neg_dotProduct, sub_neg_eq_add]
    linear_combination -hsum
  · dsimp only [lweKSNoise]
    calc
      |∑ j : Fin d, ∑ r : Fin ℓ_ks, u j r * e_ksk j r|
          ≤ ∑ j : Fin d, |∑ r : Fin ℓ_ks, u j r * e_ksk j r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d, ∑ r : Fin ℓ_ks, |u j r * e_ksk j r| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, ∑ _r : Fin ℓ_ks, (B_ks : ℤ) * (B_lweks : ℤ) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ => by
            rw [abs_mul]
            exact mul_le_mul ((abs_scalarDecomp_le b_ks ℓ_ks (ct.1 j) r).trans
              (Int.ofNat_le.mpr hBks)) (he j r) (abs_nonneg _) (Int.natCast_nonneg _)
      _ = ((d * ℓ_ks * B_ks * B_lweks : ℕ) : ℤ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring

/-! ## Section 5: End-to-End Programmable Bootstrapping (`tfhePBS`) -/

/-- Binary secret vector `s_in : Fin n → Bool` lifted to `Fin n → ZMod q`. -/
@[expose] def tfheSecretZMod (q : ℕ) {n : ℕ} (s_in : Fin n → Bool) : Fin n → ZMod q :=
  fun i => if s_in i then 1 else 0

/-- Hamming weight `|{i | s_in i = true}|` of a binary secret `s_in : Fin n → Bool`. -/
@[expose] def tfheHammingWeight {n : ℕ} (s_in : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => s_in i = true).card

theorem tfheHammingWeight_le {n : ℕ} (s_in : Fin n → Bool) : tfheHammingWeight s_in ≤ n :=
  (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => s_in i = true)).trans_eq
    (Fintype.card_fin n)

/-- Coefficientwise nearest-integer modulus switch on an LWE ciphertext from `q` to `q'`. -/
@[expose] def lweModSwitch {n q : ℕ} (q' : ℕ) (ct : TFHELWECt n q) : TFHELWECt n q' :=
  (fun i => ZMod.modulusSwitch q' (ct.1 i), ZMod.modulusSwitch q' ct.2)

/-- **LWE Modulus-Switching Phase Rounding Bound (`lweModSwitch_phase_error_le`)**:
for `0 < q` and `0 < q'`, if `ct` has phase `(μ_q : ZMod q)` under binary secret `s_in`, then
`lweModSwitch q' ct` has an integer phase representative `μ_ms` satisfying
`|μ_ms - (q' / q) * μ_q| ≤ (1 + hw(s_in)) / 2`. -/
theorem lweModSwitch_phase_error_le {n q q' : ℕ} (hq : 0 < q) (hq' : 0 < q')
    (s_in : Fin n → Bool) (ct : TFHELWECt n q) (μ_q : ℤ)
    (hct : lwePhase (tfheSecretZMod q s_in) ct = (μ_q : ZMod q)) :
    ∃ μ_ms : ℤ,
      lwePhase (tfheSecretZMod q' s_in) (lweModSwitch q' ct) = (μ_ms : ZMod q') ∧
      |(μ_ms : ℚ) - (q' : ℚ) / q * μ_q| ≤ (1 + (tfheHammingWeight s_in : ℚ)) / 2 := by
  have _ : NeZero q := ⟨hq.ne'⟩
  have _ : NeZero q' := ⟨hq'.ne'⟩
  let u : Fin n → ℤ := fun i => (ct.1 i).valMinAbs
  let v : ℤ := ct.2.valMinAbs
  let s_int : Fin n → ℤ := fun i => if s_in i then 1 else 0
  have hcast_dot :
      ((v - ∑ i : Fin n, u i * s_int i : ℤ) : ZMod q) = (μ_q : ZMod q) := by
    rw [← hct]
    simp only [lwePhase, dotProduct, tfheSecretZMod, Int.cast_sub, Int.cast_sum, Int.cast_mul,
      u, v, s_int, ZMod.coe_valMinAbs]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    cases s_in i <;> simp
  obtain ⟨w, hw⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast_dot.symm
  have hphase_int : v - ∑ i : Fin n, u i * s_int i = μ_q + q * w := by omega
  let c : ℚ := (q' : ℚ) / q
  let ur : Fin n → ℤ := fun i => round (c * u i)
  let vr : ℤ := round (c * v)
  let μ_ms : ℤ := vr - ∑ i : Fin n, ur i * s_int i - q' * w
  refine ⟨μ_ms, ?_, ?_⟩
  · have hmod_s : ∀ i : Fin n, (s_int i : ZMod q') = tfheSecretZMod q' s_in i := fun i => by
      cases s_in i <;> simp [s_int, tfheSecretZMod]
    simp only [lwePhase, lweModSwitch, dotProduct, μ_ms, Int.cast_sub, Int.cast_sum,
      Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero]
    have hms_v : ZMod.modulusSwitch q' ct.2 = (vr : ZMod q') := by
      rw [← ZMod.coe_valMinAbs ct.2, ZMod.modulusSwitch_intCast hq.ne']
    have hms_u : ∀ i, ZMod.modulusSwitch q' (ct.1 i) = (ur i : ZMod q') := fun i => by
      rw [← ZMod.coe_valMinAbs (ct.1 i), ZMod.modulusSwitch_intCast hq.ne']
    rw [hms_v]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hms_u i, hmod_s i]
  · have hc_q : c * q = (q' : ℚ) := div_mul_cancel₀ _ (by exact_mod_cast hq.ne')
    have hq_phase : (v : ℚ) - ∑ i : Fin n, (u i : ℚ) * (s_int i : ℚ) =
        (μ_q : ℚ) + (q : ℚ) * w := by
      exact_mod_cast hphase_int
    have herr : (μ_ms : ℚ) - c * μ_q =
        ((vr : ℚ) - c * v) - ∑ i : Fin n, ((ur i : ℚ) - c * u i) * (s_int i : ℚ) := by
      dsimp only [μ_ms]
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      linear_combination c * hq_phase + (w : ℚ) * hc_q
    have hvr : |(vr : ℚ) - c * v| ≤ 1 / 2 := by
      rw [abs_sub_comm]; exact abs_sub_round _
    have hur : ∀ i : Fin n, |(ur i : ℚ) - c * u i| ≤ 1 / 2 := fun i => by
      rw [abs_sub_comm]; exact abs_sub_round _
    have hsum_s : (∑ i : Fin n, |(s_int i : ℚ)|) = (tfheHammingWeight s_in : ℚ) := by
      have hite : ∀ i : Fin n, |(s_int i : ℚ)| = if s_in i = true then 1 else 0 := fun i => by
        cases h : s_in i <;> simp [s_int, h]
      simp only [hite, Finset.sum_boole, tfheHammingWeight]
    have hsum_le : |∑ i : Fin n, ((ur i : ℚ) - c * u i) * (s_int i : ℚ)| ≤
        (tfheHammingWeight s_in : ℚ) / 2 := by
      calc
        |∑ i : Fin n, ((ur i : ℚ) - c * u i) * (s_int i : ℚ)|
            ≤ ∑ i : Fin n, |((ur i : ℚ) - c * u i) * (s_int i : ℚ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, (1 / 2 : ℚ) * |(s_int i : ℚ)| :=
            Finset.sum_le_sum fun i _ => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hur i) (abs_nonneg _)
        _ = (tfheHammingWeight s_in : ℚ) / 2 := by
            rw [← Finset.mul_sum, hsum_s]; ring
    rw [herr]
    calc
      |((vr : ℚ) - c * v) - ∑ i : Fin n, ((ur i : ℚ) - c * u i) * (s_int i : ℚ)|
          ≤ |(vr : ℚ) - c * v| + |∑ i : Fin n, ((ur i : ℚ) - c * u i) * (s_int i : ℚ)| :=
            abs_sub _ _
      _ ≤ 1 / 2 + (tfheHammingWeight s_in : ℚ) / 2 := add_le_add hvr hsum_le
      _ = (1 + (tfheHammingWeight s_in : ℚ)) / 2 := by ring

/-- **TFHE Programmable Bootstrapping (`tfhePBS`)**:
mod-switches `ct_in` from `q` to `2 * d`, blind-rotates `testPoly f`, sample-extracts coefficient
`0`, and key-switches from `S.coeffs` back to `s_in`. -/
@[expose] def tfhePBS {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (bk : Fin n → RGSWCt d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct_in : TFHELWECt n q) : TFHELWECt n q :=
  let ct_ms := lweModSwitch (2 * d) ct_in
  let acc := tfheBlindRotate b_g bk ct_ms.1 ct_ms.2 (testPoly f)
  let ct_ext := sampleExtract acc
  lweKeySwitch b_ks ksk ct_ext

/-- Output noise bound `n * (2 * ℓ * d * B_u * B_rgsw) + d * ℓ_ks * B_ks * B_lweks` of
`tfhePBS`, independent of the input ciphertext's noise. -/
@[expose] def tfhePBSNoiseBound (n d ℓ B_u B_rgsw ℓ_ks B_ks B_lweks : ℕ) : ℕ :=
  n * (2 * ℓ * d * B_u * B_rgsw) + d * ℓ_ks * B_ks * B_lweks

/-- **Raw PBS Phase and Input-Independent Noise Theorem (`tfhePBS_phase_and_noise_le`)**:
links the mod-switched phase `μ_ms` (within `(1 + hw(s_in)) / 2` of `(2 * d / q) * μ_q`) to the
refreshed LWE ciphertext encrypting `f μ_ms` with noise `≤ tfhePBSNoiseBound` independent of input
noise. -/
theorem tfhePBS_phase_and_noise_le {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_u B_rgsw B_ks B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hBu : 2 ^ b_g ≤ B_u)
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hBks : 2 ^ b_ks ≤ B_ks)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCt d q ℓ) (e0 e1 : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsTFHEBootstrappingKey b_g S s_in bk e0 e1)
    (he0 : ∀ k j i, |(e0 k j).coeffs i| ≤ B_rgsw)
    (he1 : ∀ k j i, |(e1 k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (tfheSecretZMod q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct_in : TFHELWECt n q) (μ_q : ℤ)
    (hct : lwePhase (tfheSecretZMod q s_in) ct_in = (μ_q : ZMod q)) :
    ∃ (μ_ms e_out : ℤ),
      lwePhase (tfheSecretZMod (2 * d) s_in) (lweModSwitch (2 * d) ct_in) =
        (μ_ms : ZMod (2 * d)) ∧
      |(μ_ms : ℚ) - (2 * d : ℚ) / q * μ_q| ≤ (1 + (tfheHammingWeight s_in : ℚ)) / 2 ∧
      lwePhase (tfheSecretZMod q s_in) (tfhePBS b_g b_ks bk ksk f ct_in) =
        f (μ_ms : ZMod (2 * d)) + (e_out : ZMod q) ∧
      |e_out| ≤ (tfhePBSNoiseBound n d ℓ B_u B_rgsw ℓ_ks B_ks B_lweks : ℕ) := by
  have hd_pos : 0 < 2 * d := by have := NeZero.pos d; omega
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ :=
    lweModSwitch_phase_error_le (NeZero.pos q) hd_pos s_in ct_in μ_q hct
  set ct_ms := lweModSwitch (2 * d) ct_in
  set acc := tfheBlindRotate b_g bk ct_ms.1 ct_ms.2 (testPoly f)
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := tfheBlindRotate_testPoly_coeff0 b_g B_u B_rgsw hq_g hBu S
    s_in bk e0 e1 hbk he0 he1 ct_ms.1 ct_ms.2 f hf
  have hms_eq : ct_ms.2 - ∑ i : Fin n, (if s_in i then ct_ms.1 i else 0) =
      (μ_ms : ZMod (2 * d)) := by
    rw [← hms_ph]
    simp only [lwePhase, dotProduct, tfheSecretZMod]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    cases s_in i <;> simp
  have hbr0 : (rlwePhase S acc).coeffs 0 = f (μ_ms : ZMod (2 * d)) + (castPoly e_br).coeffs 0 := by
    simpa only [hms_eq] using hbr_ph
  have hext : lwePhase S.coeffs (sampleExtract acc) = (rlwePhase S acc).coeffs 0 :=
    sampleExtract_phase_eq S acc
  obtain ⟨hks_ph, hks_bd⟩ := lweKeySwitch_phase_and_noise_le b_ks B_ks B_lweks hq_ks hBks
    (tfheSecretZMod q s_in) S.coeffs ksk e_ksk hksk he_ksk (sampleExtract acc)
  set e_ks := lweKSNoise b_ks (sampleExtract acc).1 e_ksk
  refine ⟨μ_ms, e_br.coeffs 0 - e_ks, hms_ph,
    by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hms_bd, ?_, ?_⟩
  · change lwePhase (tfheSecretZMod q s_in) (lweKeySwitch b_ks ksk (sampleExtract acc)) = _
    rw [hks_ph, hext, hbr0, coeffs_castPoly, Int.cast_sub]
    ring
  · calc
      |e_br.coeffs 0 - e_ks| ≤ |e_br.coeffs 0| + |e_ks| := abs_sub _ _
      _ ≤ (n * (2 * ℓ * d * B_u * B_rgsw) : ℕ) + (d * ℓ_ks * B_ks * B_lweks : ℕ) :=
          add_le_add (hbr_bd 0) hks_bd
      _ = (tfhePBSNoiseBound n d ℓ B_u B_rgsw ℓ_ks B_ks B_lweks : ℕ) := by
          simp only [tfhePBSNoiseBound, Nat.cast_add]

/-- **End-to-End TFHE Programmable Bootstrapping Correctness (`tfhePBS_correct`)**:
given any input LWE ciphertext `ct_in` whose scaled phase `(2 * d / q) * μ_q` lies within tolerance
`tol` of `m.val`, and a negacyclic LUT `f` constant on `{m + δ | |δ| ≤ tol + (1 + hw(s_in))/2}`,
`tfhePBS` outputs a fresh LWE ciphertext of `f m` under `s_in` with noise
`≤ n * (2 * ℓ * d * B_u * B_rgsw) + d * ℓ_ks * B_ks * B_lweks` independent of the input noise.
-/
theorem tfhePBS_correct {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_u B_rgsw B_ks B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hBu : 2 ^ b_g ≤ B_u)
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hBks : 2 ^ b_ks ≤ B_ks)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCt d q ℓ) (e0 e1 : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsTFHEBootstrappingKey b_g S s_in bk e0 e1)
    (he0 : ∀ k j i, |(e0 k j).coeffs i| ≤ B_rgsw)
    (he1 : ∀ k j i, |(e1 k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (tfheSecretZMod q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct_in : TFHELWECt n q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ)
    (hct : lwePhase (tfheSecretZMod q s_in) ct_in = (μ_q : ZMod q))
    (htol : |(2 * d : ℚ) / q * μ_q - (m.val : ℚ)| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + (tfheHammingWeight s_in : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m) :
    ∃ e_out : ℤ,
      lwePhase (tfheSecretZMod q s_in) (tfhePBS b_g b_ks bk ksk f ct_in) =
        f m + (e_out : ZMod q) ∧
      |e_out| ≤ (tfhePBSNoiseBound n d ℓ B_u B_rgsw ℓ_ks B_ks B_lweks : ℕ) := by
  obtain ⟨μ_ms, e_out, _, hms_bd, hpbs_ph, hpbs_bd⟩ :=
    tfhePBS_phase_and_noise_le b_g b_ks B_u B_rgsw B_ks B_lweks hq_g hBu hq_ks hBks S s_in bk e0
      e1 hbk he0 he1 ksk e_ksk hksk he_ksk f hf ct_in μ_q hct
  let δ : ℤ := μ_ms - (m.val : ℤ)
  have hδ_le : |(δ : ℚ)| ≤ tol + (1 + (tfheHammingWeight s_in : ℚ)) / 2 := by
    have hsub : (δ : ℚ) = ((μ_ms : ℚ) - (2 * d : ℚ) / q * μ_q) +
        ((2 * d : ℚ) / q * μ_q - (m.val : ℚ)) := by
      dsimp only [δ]; push_cast; ring
    rw [hsub]
    exact (abs_add_le _ _).trans (by linarith [hms_bd, htol])
  have hm_eq : m + (δ : ZMod (2 * d)) = (μ_ms : ZMod (2 * d)) := by
    dsimp only [δ]
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  refine ⟨e_out, ?_, hpbs_bd⟩
  rwa [← hm_eq, hflat δ hδ_le] at hpbs_ph

/-- Convenience specialization of `tfhePBS_correct` for a `⌊q / (2 * d)⌋`-scaled input LWE
ciphertext `ct_in` with phase `m.val * ⌊q / (2 * d)⌋ + e_in`, computing the exact input
rounding+noise tolerance `(2 * d / q) * |e_in| + (m.val * (q % (2 * d))) / q`. -/
theorem tfhePBS_correct_of_scaled {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_u B_rgsw B_ks B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hBu : 2 ^ b_g ≤ B_u)
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hBks : 2 ^ b_ks ≤ B_ks)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCt d q ℓ) (e0 e1 : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsTFHEBootstrappingKey b_g S s_in bk e0 e1)
    (he0 : ∀ k j i, |(e0 k j).coeffs i| ≤ B_rgsw)
    (he1 : ∀ k j i, |(e1 k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (tfheSecretZMod q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct_in : TFHELWECt n q) (m : ZMod (2 * d)) (e_in : ℤ)
    (hct : lwePhase (tfheSecretZMod q s_in) ct_in =
      (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q))
    (hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ ((2 * d : ℚ) / q * |(e_in : ℚ)| +
          (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q) +
        (1 + (tfheHammingWeight s_in : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m) :
    ∃ e_out : ℤ,
      lwePhase (tfheSecretZMod q s_in) (tfhePBS b_g b_ks bk ksk f ct_in) =
        f m + (e_out : ZMod q) ∧
      |e_out| ≤ (tfhePBSNoiseBound n d ℓ B_u B_rgsw ℓ_ks B_ks B_lweks : ℕ) := by
  let μ_q : ℤ := (m.val : ℤ) * (q / (2 * d) : ℕ) + e_in
  have hq_pos : (0 : ℚ) < q := by exact_mod_cast NeZero.pos q
  have hdiv : (2 * d : ℚ) * (q / (2 * d) : ℕ) + ((q % (2 * d) : ℕ) : ℚ) = q := by
    exact_mod_cast Nat.div_add_mod q (2 * d)
  have hdiff : (2 * d : ℚ) / q * μ_q - (m.val : ℚ) =
      (2 * d : ℚ) / q * e_in - (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q := by
    dsimp only [μ_q]
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    have hsub : (2 * d : ℚ) * (q / (2 * d) : ℕ) - q = -((q % (2 * d) : ℕ) : ℚ) := by
      linarith [hdiv]
    calc
      (2 * d : ℚ) / q * ((m.val : ℚ) * (q / (2 * d) : ℕ) + e_in) - (m.val : ℚ)
          = (m.val : ℚ) * ((2 * d : ℚ) * (q / (2 * d) : ℕ) - q) / q +
              (2 * d : ℚ) / q * e_in := by
            field_simp [hq_pos.ne']; ring
      _ = (2 * d : ℚ) / q * e_in - (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q := by
          rw [hsub]; ring
  have htol : |(2 * d : ℚ) / q * μ_q - (m.val : ℚ)| ≤
      (2 * d : ℚ) / q * |(e_in : ℚ)| + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q := by
    rw [hdiff]
    calc
      |(2 * d : ℚ) / q * e_in - (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q|
          ≤ |(2 * d : ℚ) / q * e_in| + |(m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q| :=
            abs_sub _ _
      _ = (2 * d : ℚ) / q * |(e_in : ℚ)| + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q := by
          congr 1
          · rw [abs_mul, abs_of_nonneg (by positivity)]
          · rw [abs_of_nonneg (by positivity)]
  exact tfhePBS_correct b_g b_ks B_u B_rgsw B_ks B_lweks hq_g hBu hq_ks hBks S s_in bk e0 e1
    hbk he0 he1 ksk e_ksk hksk he_ksk f hf ct_in m μ_q _ hct htol hflat

/-- When `f m` encodes `outMsg : ZMod p` at scale `⌊q / p⌋` and `2 * p * B_out + q % p < q`,
`reinspireRoundDecode q p` recovers `outMsg` from the refreshed ciphertext `tfhePBS ... ct_in`. -/
theorem tfhePBS_decode_correct {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero q] [NeZero p]
    (hp : 2 ≤ p) (b_g b_ks B_u B_rgsw B_ks B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hBu : 2 ^ b_g ≤ B_u)
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hBks : 2 ^ b_ks ≤ B_ks)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCt d q ℓ) (e0 e1 : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsTFHEBootstrappingKey b_g S s_in bk e0 e1)
    (he0 : ∀ k j i, |(e0 k j).coeffs i| ≤ B_rgsw)
    (he1 : ∀ k j i, |(e1 k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (tfheSecretZMod q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct_in : TFHELWECt n q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ) (outMsg : ZMod p)
    (hct : lwePhase (tfheSecretZMod q s_in) ct_in = (μ_q : ZMod q))
    (htol : |(2 * d : ℚ) / q * μ_q - (m.val : ℚ)| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + (tfheHammingWeight s_in : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hfm : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget : 2 * p * tfhePBSNoiseBound n d ℓ B_u B_rgsw ℓ_ks B_ks B_lweks + q % p < q) :
    reinspireRoundDecode q p (lwePhase (tfheSecretZMod q s_in)
      (tfhePBS b_g b_ks bk ksk f ct_in)) = outMsg := by
  obtain ⟨e_out, hpbs_ph, hpbs_bd⟩ :=
    tfhePBS_correct b_g b_ks B_u B_rgsw B_ks B_lweks hq_g hBu hq_ks hBks S s_in bk e0 e1 hbk
      he0 he1 ksk e_ksk hksk he_ksk f hf ct_in m μ_q tol hct htol hflat
  rw [hpbs_ph, hfm]
  have he_abs : e_out.natAbs ≤ tfhePBSNoiseBound n d ℓ B_u B_rgsw ℓ_ks B_ks B_lweks := by
    have h1 : (e_out.natAbs : ℤ) ≤ (tfhePBSNoiseBound n d ℓ B_u B_rgsw ℓ_ks B_ks B_lweks : ℤ) := by
      simpa only [Int.natCast_natAbs] using hpbs_bd
    exact Int.ofNat_le.mp h1
  have hmargin : 2 * p * e_out.natAbs + q % p < q := by
    have hmul : 2 * p * e_out.natAbs ≤
        2 * p * tfhePBSNoiseBound n d ℓ B_u B_rgsw ℓ_ks B_ks B_lweks :=
      Nat.mul_le_mul_left (2 * p) he_abs
    omega
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using
    reinspireRoundDecode_eq hp outMsg e_out hmargin

/-! ## Section 6: Concrete Non-Vacuity Witness (`d = 4, n = 2, q = 257`) -/

/-- Explicit negacyclic sign-LUT on `ZMod 8` (`2 * d = 8`) over `ZMod 257`, mapping `{0,1,2,3}`
to `+64` and `{4,5,6,7}` to `-64`. -/
@[expose] def tfheWitnessLUT : ZMod (2 * 4) → ZMod 257 :=
  fun k => if k.val < 4 then (64 : ZMod 257) else (-64 : ZMod 257)

theorem tfheWitnessLUT_isNegacyclic : IsNegacyclicLUT 4 257 tfheWitnessLUT := by
  intro k
  fin_cases k <;> decide

private lemma tfheWitnessLUT_flat_six (δ : ℤ)
    (hδ : |(δ : ℚ)| ≤ ((2 * 4 : ℚ) / 257 * |(3 : ℚ)| +
        ((6 : ZMod (2 * 4)).val : ℚ) * ((257 % (2 * 4) : ℕ) : ℚ) / 257) +
      (1 + (1 : ℚ)) / 2) :
    tfheWitnessLUT ((6 : ZMod (2 * 4)) + (δ : ZMod (2 * 4))) = tfheWitnessLUT 6 := by
  have hm_val : ((6 : ZMod (2 * 4)).val : ℚ) = 6 := by decide
  rw [hm_val] at hδ
  have hδ_lt : |(δ : ℚ)| < (2 : ℤ) := by norm_num at hδ ⊢; linarith
  rcases abs_lt.mp hδ_lt with ⟨h1, h2⟩
  have h1z : (-2 : ℤ) < δ := by exact_mod_cast h1
  have h2z : δ < (2 : ℤ) := by exact_mod_cast h2
  have hcases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

/-- Concrete non-vacuity witness at `d = 4, n = 2, q = 257`, `b_g = b_ks = 3, ℓ = ℓ_ks = 3`
(`257 ≤ 512`), `B_u = B_ks = 8`, `B_rgsw = B_lweks = 1`, exercising:
1. `coeffs_zero_monomial_mul_testPoly` for all `k : ℕ` on `tfheWitnessLUT`,
2. `tfheBlindRotate_phase_and_noise_le` over mixed binary secret `s_in = ![true, false]` with
   `‖e_br‖_∞ ≤ 384`,
3. `sampleExtract_phase_eq`, and
4. `tfhePBS_correct_of_scaled` (`tfhePBS_correct`) on a noisy input LWE ciphertext of `m = 6`
   (`e_in = 3`), recovering `tfheWitnessLUT 6 = -64` with input-independent output noise
   `|e_out| ≤ 480`. -/
theorem witness_tfhe_d4_n2_q257
    (bkA0 bkA1 : Fin 2 → Fin 3 → Negacyclic (ZMod 257) 4)
    (kskA : Fin 4 → Fin 3 → Fin 2 → ZMod 257)
    (a_in : Fin 2 → ZMod 257) (a_br : Fin 2 → ZMod 8) (b_br : ZMod 8) :
    let S : Negacyclic (ZMod 257) 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let s_in : Fin 2 → Bool := ![true, false]
    let e0 : Fin 2 → Fin 3 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let e1 : Fin 2 → Fin 3 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let bk : Fin 2 → RGSWCt 4 257 3 := fun i =>
      rgswEncrypt 3 S (if s_in i then 1 else 0) (bkA0 i) (bkA1 i) (e0 i) (e1 i)
    let e_ksk : Fin 4 → Fin 3 → ℤ := fun _ _ => 1
    let ksk : LWEKeySwitchKey 4 2 257 3 := fun j r =>
      (kskA j r, kskA j r ⬝ᵥ tfheSecretZMod 257 s_in +
        (2 ^ (r.val * 3) : ZMod 257) * S.coeffs j + (e_ksk j r : ZMod 257))
    let m : ZMod 8 := 6
    let ct_in : TFHELWECt 2 257 :=
      (a_in, a_in ⬝ᵥ tfheSecretZMod 257 s_in + (((m.val : ℤ) * (257 / 8 : ℕ) + 3 : ℤ) : ZMod 257))
    let br_ct := tfheBlindRotate 3 bk a_br b_br (testPoly tfheWitnessLUT)
    (∀ k : ℕ, (monomialNeg (2 * 4 - k % (2 * 4)) * testPoly tfheWitnessLUT).coeffs 0 =
      tfheWitnessLUT k) ∧
    (∃ e_br : Negacyclic ℤ 4,
      rlwePhase S br_ct =
        monomialNeg (2 * 4 - (b_br - ∑ i : Fin 2, if s_in i then a_br i else 0).val % 8) *
          testPoly tfheWitnessLUT + castPoly e_br ∧
      ∀ i : Fin 4, |e_br.coeffs i| ≤ 384) ∧
    ((sampleExtract br_ct).2 - (sampleExtract br_ct).1 ⬝ᵥ S.coeffs =
      (rlwePhase S br_ct).coeffs 0) ∧
    (∃ e_out : ℤ,
      lwePhase (tfheSecretZMod 257 s_in) (tfhePBS 3 3 bk ksk tfheWitnessLUT ct_in) =
        (-64 : ZMod 257) + (e_out : ZMod 257) ∧
      |e_out| ≤ 480) := by
  extract_lets S s_in e0 e1 bk e_ksk ksk m ct_in br_ct
  have hbk : IsTFHEBootstrappingKey 3 S s_in bk e0 e1 := fun i =>
    isRGSWCt_rgswEncrypt 3 S (if s_in i then 1 else 0) (bkA0 i) (bkA1 i) (e0 i) (e1 i)
  have he0 : ∀ k j i, |(e0 k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have he1 : ∀ k j i, |(e1 k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have hksk : IsLWEKeySwitchKey 3 (tfheSecretZMod 257 s_in) S.coeffs ksk e_ksk := fun j r => by
    simp only [ksk, lwePhase]; ring
  have he_ksk : ∀ j r, |e_ksk j r| ≤ (1 : ℕ) := fun _ _ => by decide
  have hct : lwePhase (tfheSecretZMod 257 s_in) ct_in =
      (((m.val : ℤ) * (257 / 8 : ℕ) + 3 : ℤ) : ZMod 257) := by
    simp only [ct_in, lwePhase]; ring
  have hhw : tfheHammingWeight s_in = 1 := by decide
  have hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ ((2 * 4 : ℚ) / 257 * |(3 : ℚ)| +
          (m.val : ℚ) * ((257 % (2 * 4) : ℕ) : ℚ) / 257) +
        (1 + (tfheHammingWeight s_in : ℚ)) / 2 →
      tfheWitnessLUT (m + (δ : ZMod (2 * 4))) = tfheWitnessLUT m := by
    intro δ hδ
    rw [hhw] at hδ
    exact tfheWitnessLUT_flat_six δ (by simpa only [Nat.cast_one] using hδ)
  refine ⟨fun k => coeffs_zero_monomial_mul_testPoly tfheWitnessLUT tfheWitnessLUT_isNegacyclic k,
    ?_, sampleExtract_phase_eq S br_ct, ?_⟩
  · obtain ⟨e_br, hbr_ph, hbr_bd⟩ :=
      tfheBlindRotate_phase_and_noise_le 3 8 1 (by decide) (by decide)
        S s_in bk e0 e1 hbk he0 he1 a_br b_br (testPoly tfheWitnessLUT)
    exact ⟨e_br, by simpa only [show (2 * 4 : ℕ) = 8 by decide] using hbr_ph,
      fun i => (hbr_bd i).trans (by decide)⟩
  · have hm_val_eq : tfheWitnessLUT m = (-64 : ZMod 257) := by decide
    have hpbs := tfhePBS_correct_of_scaled 3 3 8 1 8 1 (by decide) (by decide) (by decide)
      (by decide) S s_in bk e0 e1 hbk he0 he1 ksk e_ksk hksk he_ksk tfheWitnessLUT
      tfheWitnessLUT_isNegacyclic ct_in m 3 hct hflat
    simpa only [hm_val_eq,
      show ((tfhePBSNoiseBound 2 4 3 8 1 3 8 1 : ℕ) : ℤ) = 480 by decide] using hpbs

end PaperLib.InformationTheory.Cryptography.RingLWE
