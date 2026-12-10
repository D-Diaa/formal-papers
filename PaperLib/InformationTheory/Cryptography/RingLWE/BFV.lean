module

public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Basic.Real.Basic
public import PaperLib.InformationTheory.Cryptography.RingLWE.AutomorphismKeySwitch

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BFV '12 Scale-Invariant RLWE Fully Homomorphic Encryption

Formalizes the Brakerski–Fan–Vercauteren (BFV '12) scale-invariant Ring-LWE FHE scheme over
`R_q = ℤ_q[X] / (X^d + 1)` built on `AutomorphismKeySwitch`:

1. **MSB Scaling, Rounding Division, Encryption, and Decryption** (`bfvDelta`, `bfvRem`,
   `bfvRoundDiv`, `bfvEncrypt`, `bfvDecrypt`, `bfvDecrypt_correct`, `bfvDecrypt_correct_of_dvd`,
   `bfvDecrypt_bfvEncrypt`): encodes plaintexts `m ∈ R_t` in the most significant bits via
   `Δ = ⌊q / t⌋` with remainder `r_t = q % t` (`q = t * Δ + r_t`), recovering `m` whenever
   `2 * (t * ‖v‖_∞ + r_t * (t - 1)) < q` (simplifying to `2 * t * ‖v‖_∞ < q` when `t ∣ q`).
2. **Homomorphic Addition** (`bfvAdd`, `bfvAdd_phase_and_noise_le`, `bfvAdd_correct`): exact
   Fan–Vercauteren wrap-around analysis `‖v_add‖_∞ ≤ ‖v₁‖_∞ + ‖v₂‖_∞ + r_t`.
3. **Homomorphic Multiplication, Unscaled Relinearization, and Automorphisms** (`bfvTensorMulInt`,
   `bfvTensorMul`, `bfvRelin`, `bfvMul`, `bfvTensorMul_phase_and_noise_le`,
   `bfvMul_phase_and_noise_le`, `bfvMul_correct`, `bfvAutomorphKS`, `bfvAutomorphKS_correct`):
   exact integer tensor product scaled by `roundDiv (t * c_r) q` followed by unscaled `M6`
   key-switching (no `t` factor in KSK!) with closed-form linear noise growth bound.
4. **IND-CPA Security from Rank-1 `DecisionModuleLWE` & Relin Circular Security**
   (`bfv_indcpa_advantage_le`, `bfv_indcpa_of_moduleLWEWith`, `bfv_indcpa_of_moduleLWE`,
   `BFVCircularSecure`, `bfv_relin_indcpa_advantage_le`, `bfv_relin_indcpa_of_circularSecure`):
   requires no coprimality between `t` and `q`, working directly for power-of-two moduli.
5. **Non-Vacuity Witnesses**: `witness_bfv_d4_t2_q2048` (`d = 4, t = 2, q = 2048, r_t = 0`) and
   `witness_bfv_d4_t3_q2048_nonzero_rem` (`d = 4, t = 3, q = 2048, Δ = 682, r_t = 2`).

## References
* Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical GapSVP*,
  CRYPTO 2012, LNCS 7417, pp. 868–886 (doi:10.1007/978-3-642-32009-5_50).
* J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic Encryption*,
  IACR Cryptology ePrint Archive, Report 2012/144 (https://eprint.iacr.org/2012/144).
* V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*, EUROCRYPT 2010, LNCS 6110, pp. 1–23 (doi:10.1007/978-3-642-13190-5_1).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.RingLWE

open Cslib Cslib.Crypto Probability
open scoped NNReal

/-! ## Section 1: Scaling Parameters, Lifts, Rounding, BFV Encryption, and Decryption -/

/-- BFV MSB plaintext scaling factor `Δ = ⌊q / t⌋`. -/
@[expose] def bfvDelta (q t : ℕ) : ℕ := q / t
/-- BFV modulus remainder `r_t = q % t` satisfying `q = t * bfvDelta q t + bfvRem q t`. -/
@[expose] def bfvRem (q t : ℕ) : ℕ := q % t
/-- Exact Euclidean relation `t * Δ + r_t = q`. -/
theorem bfvDelta_mul_add_rem (q t : ℕ) : t * bfvDelta q t + bfvRem q t = q := Nat.div_add_mod q t
/-- Integer form of the BFV scaling relation `t * Δ + r_t = q`. -/
theorem bfvDelta_mul_add_rem_int (q t : ℕ) :
    (t : ℤ) * (bfvDelta q t : ℤ) + (bfvRem q t : ℤ) = (q : ℤ) := by
  exact_mod_cast bfvDelta_mul_add_rem q t
/-- `bfvRem q t = 0` iff `t ∣ q`. -/
theorem bfvRem_eq_zero_iff (q t : ℕ) : bfvRem q t = 0 ↔ t ∣ q := Nat.dvd_iff_mod_eq_zero.symm

/-- Coefficientwise centered integer lift `(-q/2, q/2]` of a polynomial in
`Negacyclic (ZMod q) d`. -/
@[expose] def bfvCenterLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => (p.coeffs i).valMinAbs

@[simp] theorem coeffs_bfvCenterLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) (i : Fin d) :
    (bfvCenterLiftPoly p).coeffs i = (p.coeffs i).valMinAbs := rfl

/-- Reducing `bfvCenterLiftPoly p` modulo `q` recovers `p`. -/
@[simp] theorem castPoly_bfvCenterLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) :
    castPoly (q := q) (bfvCenterLiftPoly p) = p := by ext i; simp [castPoly, bfvCenterLiftPoly]

/-- Every coefficient of `bfvCenterLiftPoly p` has magnitude at most `q / 2`. -/
theorem abs_bfvCenterLiftPoly_le {d q : ℕ} [NeZero q] (p : Negacyclic (ZMod q) d) (i : Fin d) :
    |(bfvCenterLiftPoly p).coeffs i| ≤ (q / 2 : ℕ) := by
  rw [coeffs_bfvCenterLiftPoly, ← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le (p.coeffs i))

/-- Coefficientwise canonical unsigned lift `[0, t - 1]` of a plaintext in
`Negacyclic (ZMod t) d`. -/
@[expose] def bfvPlainLift {d t : ℕ} (m : Negacyclic (ZMod t) d) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => ((m.coeffs i).val : ℤ)

@[simp] theorem coeffs_bfvPlainLift {d t : ℕ} (m : Negacyclic (ZMod t) d) (i : Fin d) :
    (bfvPlainLift m).coeffs i = ((m.coeffs i).val : ℤ) := rfl

/-- Reducing `bfvPlainLift m` modulo `t` recovers `m`. -/
@[simp] theorem castPoly_bfvPlainLift {d t : ℕ} [NeZero t] (m : Negacyclic (ZMod t) d) :
    castPoly (q := t) (bfvPlainLift m) = m := by ext i; simp [castPoly, bfvPlainLift]

/-- Every coefficient of `bfvPlainLift m` is nonnegative. -/
theorem bfvPlainLift_nonneg {d t : ℕ} (m : Negacyclic (ZMod t) d) (i : Fin d) :
    0 ≤ (bfvPlainLift m).coeffs i := Int.natCast_nonneg _

/-- Every coefficient of `bfvPlainLift m` is at most `t - 1` when `t ≠ 0`. -/
theorem bfvPlainLift_le {d t : ℕ} [NeZero t] (m : Negacyclic (ZMod t) d) (i : Fin d) :
    (bfvPlainLift m).coeffs i ≤ (t - 1 : ℕ) := by
  have hlt := ZMod.val_lt (m.coeffs i); have ht := NeZero.pos t
  exact Int.ofNat_le.mpr (by omega)

/-- Every coefficient of `bfvPlainLift m` has magnitude at most `t - 1` when `t ≠ 0`. -/
theorem abs_bfvPlainLift_le {d t : ℕ} [NeZero t] (m : Negacyclic (ZMod t) d) (i : Fin d) :
    |(bfvPlainLift m).coeffs i| ≤ (t - 1 : ℕ) := by
  rw [abs_of_nonneg (bfvPlainLift_nonneg m i)]; exact bfvPlainLift_le m i

/-- Pure-integer nearest-integer rounding division `⌊x / q + 1/2⌋ = ⌊(2 * x + q) / (2 * q)⌋`. -/
@[expose] def bfvRoundDiv (x : ℤ) (q : ℕ) : ℤ := (2 * x + (q : ℤ)) / (2 * (q : ℤ))

/-- Pure-integer rounding residual bound: for `0 < q`, `2 * |q * roundDiv x q - x| ≤ q`. -/
theorem two_mul_abs_bfvRoundDiv_error_le {q : ℕ} (hq : 0 < q) (x : ℤ) :
    2 * |(q : ℤ) * bfvRoundDiv x q - x| ≤ (q : ℤ) := by
  have h2q : (0 : ℤ) < 2 * (q : ℤ) := by positivity
  have hdiv := Int.mul_ediv_add_emod (2 * x + (q : ℤ)) (2 * (q : ℤ))
  have hmod_lo : 0 ≤ (2 * x + (q : ℤ)) % (2 * (q : ℤ)) := Int.emod_nonneg _ h2q.ne'
  have hmod_hi : (2 * x + (q : ℤ)) % (2 * (q : ℤ)) < 2 * (q : ℤ) := Int.emod_lt_of_pos _ h2q
  have hrel : 2 * ((q : ℤ) * bfvRoundDiv x q - x) =
      (q : ℤ) - (2 * x + (q : ℤ)) % (2 * (q : ℤ)) := by unfold bfvRoundDiv; linarith
  rw [show 2 * |(q : ℤ) * bfvRoundDiv x q - x| = |2 * ((q : ℤ) * bfvRoundDiv x q - x)| by
    rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)], hrel, abs_le]
  constructor <;> linarith

/-- Exact rounding recovery: if `2 * |e| < q` (so `|e / q| < 1/2`), then
`bfvRoundDiv (q * z + e) q = z`. -/
theorem bfvRoundDiv_mul_add_eq {q : ℕ} (hq : 0 < q) (z e : ℤ) (he : 2 * |e| < (q : ℤ)) :
    bfvRoundDiv ((q : ℤ) * z + e) q = z := by
  have h2q : (0 : ℤ) < 2 * (q : ℤ) := by positivity
  have habs : -(q : ℤ) < 2 * e ∧ 2 * e < (q : ℤ) := by
    rcases le_or_gt 0 e with h0 | h0 <;> [rw [abs_of_nonneg h0] at he; rw [abs_of_neg h0] at he] <;>
      omega
  have hnum : 2 * ((q : ℤ) * z + e) + (q : ℤ) = (2 * e + (q : ℤ)) + (2 * (q : ℤ)) * z := by ring
  unfold bfvRoundDiv
  rw [hnum, Int.add_mul_ediv_left _ _ h2q.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
    zero_add]

/-- Coefficientwise rounding division `p ↦ ⌊p / q + 1/2⌋` on `Negacyclic ℤ d`. -/
@[expose] def bfvRoundDivPoly {d : ℕ} (p : Negacyclic ℤ d) (q : ℕ) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => bfvRoundDiv (p.coeffs i) q

@[simp] theorem coeffs_bfvRoundDivPoly {d : ℕ} (p : Negacyclic ℤ d) (q : ℕ) (i : Fin d) :
    (bfvRoundDivPoly p q).coeffs i = bfvRoundDiv (p.coeffs i) q := rfl

private theorem bfvCastPoly_smul_self {d q : ℕ} (p : Negacyclic ℤ d) :
    castPoly (q := q) ((q : ℤ) • p) = 0 := by
  ext i
  simp only [coeffs_castPoly, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_self, zero_mul, Negacyclic.coeffs_zero, Pi.zero_apply]

private theorem bfvExists_quot_of_castPoly_eq {d : ℕ} (m : ℕ) (p₁ p₂ : Negacyclic ℤ d)
    (h : castPoly (q := m) p₁ = castPoly (q := m) p₂) :
    ∃ K : Negacyclic ℤ d, p₁ = p₂ + (m : ℤ) • K := by
  have hdvd : ∀ i : Fin d, (m : ℤ) ∣ (p₁ - p₂).coeffs i := fun i => by
    have hi := congrArg (fun p : Negacyclic (ZMod m) d => p.coeffs i) (sub_eq_zero.mpr h)
    rw [← map_sub] at hi
    simp only [coeffs_castPoly, Negacyclic.coeffs_zero, Pi.zero_apply] at hi
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hi
  refine ⟨Negacyclic.ofCoeffs fun i => (p₁ - p₂).coeffs i / (m : ℤ), ?_⟩
  ext i
  have hmul := Int.mul_ediv_cancel' (hdvd i)
  simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmul ⊢
  linarith

/-- Symmetric BFV RLWE encryption of `m : Negacyclic (ZMod t) d` under secret `s`, mask `a`, and
integer noise `v`: produces `(a, a * s + Δ • m + v)` over `Negacyclic (ZMod q) d` where
`Δ = ⌊q / t⌋`. -/
@[expose] def bfvEncrypt (t : ℕ) {d q : ℕ} (s a : Negacyclic (ZMod q) d)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) : RLWECt d q :=
  (a, a * s + castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m + v))

/-- BFV decryption: scales the centered lift of `rlwePhase s ct = b - a * s` by `t / q`, rounds to
the nearest integer via `bfvRoundDiv`, and reduces modulo `t`. -/
@[expose] def bfvDecrypt (t : ℕ) {d q : ℕ} (s : Negacyclic (ZMod q) d)
    (ct : RLWECt d q) : Negacyclic (ZMod t) d :=
  castPoly (q := t) (bfvRoundDivPoly ((t : ℤ) • bfvCenterLiftPoly (rlwePhase s ct)) q)

/-- Decryption phase of a fresh BFV ciphertext is `castPoly (Δ • bfvPlainLift m + v)`. -/
@[simp] theorem rlwePhase_bfvEncrypt (t : ℕ) {d q : ℕ} (s a : Negacyclic (ZMod q) d)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) :
    rlwePhase s (bfvEncrypt t s a v m) = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m + v) := by
  simp only [rlwePhase, bfvEncrypt]; ring

/-- General BFV decryption correctness for any integer message representative `m_int` with
`‖m_int‖_∞ ≤ t - 1` whenever `2 * (t * |v_i| + r_t * (t - 1)) < q`. -/
theorem bfvDecrypt_correct_int {d t q : ℕ} [NeZero q]
    (s : Negacyclic (ZMod q) d) (ct : RLWECt d q) (m_int v : Negacyclic ℤ d)
    (hphase : rlwePhase s ct = castPoly ((bfvDelta q t : ℤ) • m_int + v))
    (hm : ∀ i : Fin d, |m_int.coeffs i| ≤ (t - 1 : ℕ))
    (hnoise : ∀ i : Fin d,
      2 * ((t : ℤ) * |v.coeffs i| + (bfvRem q t : ℤ) * (t - 1 : ℕ)) < (q : ℤ)) :
    bfvDecrypt t s ct = castPoly (q := t) m_int := by
  have hq : 0 < q := NeZero.pos q
  have hqt := bfvDelta_mul_add_rem_int q t
  obtain ⟨K, hK⟩ := bfvExists_quot_of_castPoly_eq q (bfvCenterLiftPoly (rlwePhase s ct))
    ((bfvDelta q t : ℤ) • m_int + v) ((castPoly_bfvCenterLiftPoly (rlwePhase s ct)).trans hphase)
  ext i
  simp only [bfvDecrypt, coeffs_castPoly, coeffs_bfvRoundDivPoly, Negacyclic.coeffs_smul,
    Pi.smul_apply, smul_eq_mul]
  have hy : (bfvCenterLiftPoly (rlwePhase s ct)).coeffs i =
      (bfvDelta q t : ℤ) * m_int.coeffs i + v.coeffs i + (q : ℤ) * K.coeffs i := by
    have hi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) hK
    simpa only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] using hi
  have hscaled : (t : ℤ) * (bfvCenterLiftPoly (rlwePhase s ct)).coeffs i =
      (q : ℤ) * (m_int.coeffs i + (t : ℤ) * K.coeffs i) +
        ((t : ℤ) * v.coeffs i - (bfvRem q t : ℤ) * m_int.coeffs i) := by
    rw [hy]; linear_combination m_int.coeffs i * hqt
  have herr : 2 * |(t : ℤ) * v.coeffs i - (bfvRem q t : ℤ) * m_int.coeffs i| < (q : ℤ) := by
    have htri := abs_sub ((t : ℤ) * v.coeffs i) ((bfvRem q t : ℤ) * m_int.coeffs i)
    rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg t),
      abs_of_nonneg (Int.natCast_nonneg _)] at htri
    have hrm := mul_le_mul_of_nonneg_left (hm i) (Int.natCast_nonneg (bfvRem q t))
    linarith [hnoise i]
  rw [hscaled, bfvRoundDiv_mul_add_eq hq _ _ herr]
  simp [Int.cast_add, Int.cast_mul]

/-- **BFV decryption correctness**: recovers `m : Negacyclic (ZMod t) d` exactly whenever
`rlwePhase s ct = castPoly (Δ • bfvPlainLift m + v)` and
`2 * (t * ‖v‖_∞ + r_t * (t - 1)) < q`. -/
theorem bfvDecrypt_correct {d t q : ℕ} [NeZero t] [NeZero q]
    (s : Negacyclic (ZMod q) d) (ct : RLWECt d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hphase : rlwePhase s ct = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m + v))
    (hnoise : ∀ i : Fin d,
      2 * ((t : ℤ) * |v.coeffs i| + (bfvRem q t : ℤ) * (t - 1 : ℕ)) < (q : ℤ)) :
    bfvDecrypt t s ct = m := by
  simpa only [castPoly_bfvPlainLift] using
    bfvDecrypt_correct_int s ct (bfvPlainLift m) v hphase (abs_bfvPlainLift_le m) hnoise

/-- **BFV decryption correctness when `t ∣ q`** (`r_t = 0`): simplifies the guard to
`2 * (t * ‖v‖_∞) < q`. -/
theorem bfvDecrypt_correct_of_dvd {d t q : ℕ} [NeZero t] [NeZero q]
    (hdvd : t ∣ q) (s : Negacyclic (ZMod q) d) (ct : RLWECt d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hphase : rlwePhase s ct = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m + v))
    (hnoise : ∀ i : Fin d, 2 * ((t : ℤ) * |v.coeffs i|) < (q : ℤ)) :
    bfvDecrypt t s ct = m := by
  have hrem : bfvRem q t = 0 := (bfvRem_eq_zero_iff q t).mpr hdvd
  exact bfvDecrypt_correct s ct m v hphase fun i => by simpa [hrem] using hnoise i

/-- Real-valued noise-bound bridge to `bfvDecrypt_correct`. -/
theorem bfvDecrypt_correct_of_real_bound {d t q : ℕ} [NeZero t] [NeZero q]
    (s : Negacyclic (ZMod q) d) (ct : RLWECt d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d) {B : ℝ}
    (hphase : rlwePhase s ct = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m + v))
    (hv : ∀ i : Fin d, |(v.coeffs i : ℝ)| ≤ B)
    (hq : 2 * ((t : ℝ) * B + (bfvRem q t : ℝ) * (t - 1 : ℕ)) < (q : ℝ)) :
    bfvDecrypt t s ct = m := by
  refine bfvDecrypt_correct s ct m v hphase fun i => ?_
  have hi : (2 : ℝ) * ((t : ℝ) * |(v.coeffs i : ℝ)| +
      (bfvRem q t : ℝ) * (t - 1 : ℕ)) < (q : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left (hv i) (Nat.cast_nonneg t); linarith
  exact_mod_cast hi

private theorem bfvDecrypt_of_nat_bound {d t q B : ℕ} [NeZero t] [NeZero q]
    (s : Negacyclic (ZMod q) d) (ct : RLWECt d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : rlwePhase s ct = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m + v))
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B) (hq : 2 * (t * B + bfvRem q t * (t - 1)) < q) :
    bfvDecrypt t s ct = m := by
  refine bfvDecrypt_correct s ct m v hph fun i => ?_
  have hmul := mul_le_mul_of_nonneg_left (hv i) (Int.natCast_nonneg t)
  have hq' : (2 : ℤ) * ((t : ℤ) * (B : ℤ) + (bfvRem q t : ℤ) * (t - 1 : ℕ)) < (q : ℤ) := by
    exact_mod_cast hq
  linarith

/-- Fresh BFV encryption decrypts to `m` whenever `‖v‖_∞ ≤ B_v` and
`2 * (t * B_v + r_t * (t - 1)) < q`. -/
theorem bfvDecrypt_bfvEncrypt {d t q B_v : ℕ} [NeZero t] [NeZero q]
    (s a : Negacyclic (ZMod q) d) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B_v)
    (hq : 2 * (t * B_v + bfvRem q t * (t - 1)) < q) :
    bfvDecrypt t s (bfvEncrypt t s a v m) = m :=
  bfvDecrypt_of_nat_bound s _ m v (rlwePhase_bfvEncrypt t s a v m) hv hq

/-! ## Section 2: Homomorphic Addition with Exact Wrap-Around Noise -/

/-- Homomorphic addition of two BFV ciphertexts at the same modulus `q`. -/
@[expose] def bfvAdd {d q : ℕ} (ct₁ ct₂ : RLWECt d q) : RLWECt d q := ct₁ + ct₂

/-- Plaintext carry indicator `w_i = ((m₁_i.val + m₂_i.val) / t) ∈ {0, 1}` for modular addition
`bfvPlainLift m₁ + bfvPlainLift m₂ = bfvPlainLift (m₁ + m₂) + t • w`. -/
@[expose] def bfvAddWrap {d t : ℕ} (m₁ m₂ : Negacyclic (ZMod t) d) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => (((m₁.coeffs i).val + (m₂.coeffs i).val) / t : ℕ)

private theorem bfvPlainLift_add_eq {d t : ℕ} [NeZero t] (m₁ m₂ : Negacyclic (ZMod t) d) :
    bfvPlainLift m₁ + bfvPlainLift m₂ =
      bfvPlainLift (m₁ + m₂) + (t : ℤ) • bfvAddWrap m₁ m₂ := by
  ext i
  simp only [Negacyclic.coeffs_add, Pi.add_apply, coeffs_bfvPlainLift, Negacyclic.coeffs_smul,
    Pi.smul_apply, smul_eq_mul, bfvAddWrap, ZMod.val_add]
  have hdiv := Nat.div_add_mod ((m₁.coeffs i).val + (m₂.coeffs i).val) t
  exact_mod_cast (show (m₁.coeffs i).val + (m₂.coeffs i).val =
    ((m₁.coeffs i).val + (m₂.coeffs i).val) % t +
      t * (((m₁.coeffs i).val + (m₂.coeffs i).val) / t) by omega)

private theorem abs_bfvAddWrap_le_one {d t : ℕ} [NeZero t]
    (m₁ m₂ : Negacyclic (ZMod t) d) (i : Fin d) : |(bfvAddWrap m₁ m₂).coeffs i| ≤ 1 := by
  simp only [bfvAddWrap, Negacyclic.coeffs_ofCoeffs, abs_of_nonneg (Int.natCast_nonneg _)]
  have h1 := ZMod.val_lt (m₁.coeffs i); have h2 := ZMod.val_lt (m₂.coeffs i)
  exact_mod_cast Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))

/-- **BFV homomorphic addition phase and noise bound**: modular plaintext wrap-around
`m₁ + m₂ = (m₁ + m₂ mod t) + t • w` contributes `-r_t • w` to the invariant noise, yielding
`‖v_add‖_∞ ≤ B₁ + B₂ + r_t`. -/
theorem bfvAdd_phase_and_noise_le {d t q B₁ B₂ : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (ct₁ ct₂ : RLWECt d q)
    (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : rlwePhase s ct₁ = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m₁ + v₁))
    (hph₂ : rlwePhase s ct₂ = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m₂ + v₂))
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂) :
    let v_add := v₁ + v₂ - (bfvRem q t : ℤ) • bfvAddWrap m₁ m₂
    rlwePhase s (bfvAdd ct₁ ct₂) =
        castPoly ((bfvDelta q t : ℤ) • bfvPlainLift (m₁ + m₂) + v_add) ∧
      ∀ i : Fin d, |v_add.coeffs i| ≤ (B₁ + B₂ + bfvRem q t : ℕ) := by
  have hqt := bfvDelta_mul_add_rem_int q t
  have hpoly :
      (bfvDelta q t : ℤ) • bfvPlainLift m₁ + v₁ + ((bfvDelta q t : ℤ) • bfvPlainLift m₂ + v₂) =
        (bfvDelta q t : ℤ) • bfvPlainLift (m₁ + m₂) +
          (v₁ + v₂ - (bfvRem q t : ℤ) • bfvAddWrap m₁ m₂) +
          (q : ℤ) • bfvAddWrap m₁ m₂ := by
    have hsum : (bfvDelta q t : ℤ) • bfvPlainLift m₁ + (bfvDelta q t : ℤ) • bfvPlainLift m₂ =
        (bfvDelta q t : ℤ) • (bfvPlainLift (m₁ + m₂) + (t : ℤ) • bfvAddWrap m₁ m₂) := by
      rw [← smul_add, bfvPlainLift_add_eq]
    ext i
    have hsi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) hsum
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Negacyclic.coeffs_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsi ⊢
    linear_combination hsi + (bfvAddWrap m₁ m₂).coeffs i * hqt
  refine ⟨?_, fun i => ?_⟩
  · rw [bfvAdd, rlwePhase_add, hph₁, hph₂, ← map_add, hpoly, map_add,
      bfvCastPoly_smul_self, add_zero]
  · simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := abs_sub (v₁.coeffs i + v₂.coeffs i) ((bfvRem q t : ℤ) * (bfvAddWrap m₁ m₂).coeffs i)
    have h2 := abs_add_le (v₁.coeffs i) (v₂.coeffs i)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at h1
    have hw := mul_le_mul_of_nonneg_left (abs_bfvAddWrap_le_one m₁ m₂ i)
      (Int.natCast_nonneg (bfvRem q t))
    have := hv₁ i; have := hv₂ i; push_cast; linarith

/-- **BFV homomorphic addition correctness**: decrypts to `m₁ + m₂` whenever
`2 * (t * (B₁ + B₂ + r_t) + r_t * (t - 1)) < q`. -/
theorem bfvAdd_correct {d t q B₁ B₂ : ℕ} [NeZero t] [NeZero q]
    (s : Negacyclic (ZMod q) d) (ct₁ ct₂ : RLWECt d q)
    (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : rlwePhase s ct₁ = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m₁ + v₁))
    (hph₂ : rlwePhase s ct₂ = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m₂ + v₂))
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hq : 2 * (t * (B₁ + B₂ + bfvRem q t) + bfvRem q t * (t - 1)) < q) :
    bfvDecrypt t s (bfvAdd ct₁ ct₂) = m₁ + m₂ := by
  obtain ⟨hph, hbd⟩ := bfvAdd_phase_and_noise_le s ct₁ ct₂ m₁ m₂ v₁ v₂ hph₁ hph₂ hv₁ hv₂
  exact bfvDecrypt_of_nat_bound s _ (m₁ + m₂) _ hph hbd hq

/-! ## Section 3: BFV Tensor Multiplication, Unscaled Relinearization, and Automorphisms -/

/-- A 3-component BFV tensor-product ciphertext `(c₀, c₁, c₂)` with quadratic phase
`c₀ + c₁ * s + c₂ * s^2`. -/
abbrev BFVQuadCt (d q : ℕ) : Type :=
  Negacyclic (ZMod q) d × Negacyclic (ZMod q) d × Negacyclic (ZMod q) d

/-- Quadratic decryption phase `c₀ + c₁ * s + c₂ * s^2` of a 3-component BFV ciphertext. -/
@[expose] def bfvQuadPhase {d q : ℕ} (s : Negacyclic (ZMod q) d) (qct : BFVQuadCt d q) :
    Negacyclic (ZMod q) d := qct.1 + qct.2.1 * s + qct.2.2 * s ^ 2

/-- Exact integer BFV tensor product scaled by `t / q` and rounded componentwise:
lifts `ct₁, ct₂` to `(-q/2, q/2]`, forms the integer tensor triple
`(b₁ b₂, -(a₁ b₂ + a₂ b₁), a₁ a₂)`, and applies `bfvRoundDivPoly (t • c_r) q`. -/
@[expose] def bfvTensorMulInt (t q : ℕ) {d : ℕ} (ct₁ ct₂ : RLWECt d q) :
    Negacyclic ℤ d × Negacyclic ℤ d × Negacyclic ℤ d :=
  let a₁ := bfvCenterLiftPoly ct₁.1; let b₁ := bfvCenterLiftPoly ct₁.2
  let a₂ := bfvCenterLiftPoly ct₂.1; let b₂ := bfvCenterLiftPoly ct₂.2
  (bfvRoundDivPoly ((t : ℤ) • (b₁ * b₂)) q,
   bfvRoundDivPoly ((t : ℤ) • (-(a₁ * b₂ + a₂ * b₁))) q,
   bfvRoundDivPoly ((t : ℤ) • (a₁ * a₂)) q)

/-- BFV tensor multiplication `RLWECt d q → RLWECt d q → BFVQuadCt d q`: reduces the rounded
integer tensor triple `bfvTensorMulInt t q ct₁ ct₂` modulo `q`. -/
@[expose] def bfvTensorMul (t : ℕ) {d q : ℕ} (ct₁ ct₂ : RLWECt d q) : BFVQuadCt d q :=
  let c := bfvTensorMulInt t q ct₁ ct₂
  (castPoly c.1, castPoly c.2.1, castPoly c.2.2)

/-- Closed-form Fan–Vercauteren `ℓ_∞` noise bound for `bfvTensorMul`:
linear in `B₁ + B₂` with factor `d * (t * B_K + (t - 1))` (where `B_K = (d * B_s + 3) / 2`),
scale-suppressed quadratic term `(t / q) * d * B₁ * B₂`, remainder wrap penalty
`2 * r_t * d * (t - 1) * (1 + B_K)` (vanishing when `t ∣ q`), plus rounding error
`(1/2) * (1 + d * B_s + d^2 * B_s^2)`. -/
@[expose] noncomputable def bfvTensorNoiseBound (d t q B_s B₁ B₂ : ℕ) : ℝ :=
  let B_K : ℕ := (d * B_s + 3) / 2
  (d : ℝ) * ((t : ℝ) * (B_K : ℝ) + ((t - 1 : ℕ) : ℝ)) * ((B₁ : ℝ) + (B₂ : ℝ)) +
    ((t : ℝ) / (q : ℝ)) * ((d : ℝ) * (B₁ : ℝ) * (B₂ : ℝ)) +
    2 * (bfvRem q t : ℝ) * (d : ℝ) * ((t - 1 : ℕ) : ℝ) * (1 + (B_K : ℝ)) +
    (1 / 2 : ℝ) * (1 + (d : ℝ) * (B_s : ℝ) + ((d : ℝ) ^ 2) * ((B_s : ℝ) ^ 2))

private theorem bfvAbs_mul_real_le {d α β : ℕ} {a b : Negacyclic ℤ d}
    (ha : ∀ i, |a.coeffs i| ≤ α) (hb : ∀ i, |b.coeffs i| ≤ β) (i : Fin d) :
    |((a * b).coeffs i : ℝ)| ≤ (d : ℝ) * (α : ℝ) * (β : ℝ) := by
  exact_mod_cast (show |(a * b).coeffs i| ≤ (d : ℤ) * (α : ℤ) * (β : ℤ) by
    simpa only [Negacyclic.coeffs_mul] using abs_negacyclicMul_le ha hb i)

private theorem bfvQuot_exists_and_bound {d t q B_s B_v : ℕ} [NeZero t] [NeZero q]
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (ct : RLWECt d q) (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : rlwePhase (castPoly s) ct = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m + v))
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B_v) (hB : 2 * B_v < q) :
    ∃ K : Negacyclic ℤ d,
      bfvCenterLiftPoly ct.2 - bfvCenterLiftPoly ct.1 * s =
        (bfvDelta q t : ℤ) • bfvPlainLift m + v + (q : ℤ) • K ∧
      ∀ i : Fin d, |K.coeffs i| ≤ ((d * B_s + 3) / 2 : ℕ) := by
  have hq_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (NeZero.pos q)
  obtain ⟨K, hK_eq⟩ := bfvExists_quot_of_castPoly_eq q
    (bfvCenterLiftPoly ct.2 - bfvCenterLiftPoly ct.1 * s)
    ((bfvDelta q t : ℤ) • bfvPlainLift m + v) (by
      rw [map_sub, map_mul, castPoly_bfvCenterLiftPoly, castPoly_bfvCenterLiftPoly]; exact hph)
  refine ⟨K, hK_eq, fun i => ?_⟩
  have hqK : (q : ℤ) * K.coeffs i = (bfvCenterLiftPoly ct.2).coeffs i -
      (bfvCenterLiftPoly ct.1 * s).coeffs i - (bfvDelta q t : ℤ) * (bfvPlainLift m).coeffs i -
      v.coeffs i := by
    have hi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) hK_eq
    simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi; linarith
  have hq2 : (2 : ℤ) * ((q / 2 : ℕ) : ℤ) ≤ (q : ℤ) := by exact_mod_cast Nat.mul_div_le q 2
  have hb : 2 * |(bfvCenterLiftPoly ct.2).coeffs i| ≤ (q : ℤ) := by
    have := abs_bfvCenterLiftPoly_le ct.2 i; linarith
  have has : 2 * |(bfvCenterLiftPoly ct.1 * s).coeffs i| ≤ (q : ℤ) * (d : ℤ) * (B_s : ℤ) := by
    have h1 : |(bfvCenterLiftPoly ct.1 * s).coeffs i| ≤ (d : ℤ) * (q / 2 : ℕ) * (B_s : ℤ) := by
      simpa only [Negacyclic.coeffs_mul] using
        abs_negacyclicMul_le (abs_bfvCenterLiftPoly_le ct.1) hs i
    have h3 := mul_le_mul_of_nonneg_right hq2 (Int.natCast_nonneg (d * B_s))
    rw [Nat.cast_mul] at h3; nlinarith
  have hdm : |(bfvDelta q t : ℤ) * (bfvPlainLift m).coeffs i| ≤ (q : ℤ) := by
    rw [abs_of_nonneg (mul_nonneg (Int.natCast_nonneg _) (bfvPlainLift_nonneg m i))]
    have h1 := mul_le_mul_of_nonneg_left (bfvPlainLift_le m i) (Int.natCast_nonneg (bfvDelta q t))
    have h2 : (bfvDelta q t : ℤ) * (t - 1 : ℕ) ≤ (q : ℤ) := by
      exact_mod_cast (calc bfvDelta q t * (t - 1) ≤ bfvDelta q t * t :=
          Nat.mul_le_mul_left _ (Nat.sub_le t 1)
        _ = t * bfvDelta q t := Nat.mul_comm _ _
        _ ≤ q := by have := bfvDelta_mul_add_rem q t; omega)
    linarith
  have hv_lt : 2 * |v.coeffs i| < (q : ℤ) := by
    have hB' : (2 : ℤ) * (B_v : ℤ) < (q : ℤ) := by exact_mod_cast hB
    linarith [hv i]
  have htri : |(q : ℤ) * K.coeffs i| ≤ |(bfvCenterLiftPoly ct.2).coeffs i| +
      |(bfvCenterLiftPoly ct.1 * s).coeffs i| + |(bfvDelta q t : ℤ) * (bfvPlainLift m).coeffs i| +
      |v.coeffs i| := by
    rw [hqK]
    have t1 := abs_sub ((bfvCenterLiftPoly ct.2).coeffs i - (bfvCenterLiftPoly ct.1 * s).coeffs i -
      (bfvDelta q t : ℤ) * (bfvPlainLift m).coeffs i) (v.coeffs i)
    have t2 := abs_sub ((bfvCenterLiftPoly ct.2).coeffs i - (bfvCenterLiftPoly ct.1 * s).coeffs i)
      ((bfvDelta q t : ℤ) * (bfvPlainLift m).coeffs i)
    have t3 := abs_sub ((bfvCenterLiftPoly ct.2).coeffs i) ((bfvCenterLiftPoly ct.1 * s).coeffs i)
    linarith
  rw [abs_mul, abs_of_pos hq_pos] at htri
  have h2K : 2 * |K.coeffs i| < ((d * B_s + 4 : ℕ) : ℤ) := by
    have h2qK : (q : ℤ) * (2 * |K.coeffs i|) < (q : ℤ) * ((d * B_s + 4 : ℕ) : ℤ) := by
      push_cast; linarith
    nlinarith
  have hnat : 2 * (K.coeffs i).natAbs < d * B_s + 4 := by
    have hcoe : ((K.coeffs i).natAbs : ℤ) = |K.coeffs i| := Int.natCast_natAbs _; omega
  rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr (by omega)

private theorem bfvPlainMulWrap_exists {d t : ℕ} [NeZero t] (m₁ m₂ : Negacyclic (ZMod t) d) :
    ∃ W : Negacyclic ℤ d,
      bfvPlainLift m₁ * bfvPlainLift m₂ = bfvPlainLift (m₁ * m₂) + (t : ℤ) • W ∧
      ∀ i : Fin d, |W.coeffs i| ≤ (d * (t - 1) : ℕ) := by
  have ht_pos : 0 < t := NeZero.pos t
  obtain ⟨W, hW_eq⟩ := bfvExists_quot_of_castPoly_eq t
    (bfvPlainLift m₁ * bfvPlainLift m₂) (bfvPlainLift (m₁ * m₂)) (by
      rw [map_mul, castPoly_bfvPlainLift, castPoly_bfvPlainLift, castPoly_bfvPlainLift])
  refine ⟨W, hW_eq, fun i => ?_⟩
  have hd_pos : 1 ≤ d := Fin.pos i
  have htW : (t : ℤ) * W.coeffs i =
      (bfvPlainLift m₁ * bfvPlainLift m₂).coeffs i - (bfvPlainLift (m₁ * m₂)).coeffs i := by
    have hi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) hW_eq
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hi; linarith
  have hprod : |(bfvPlainLift m₁ * bfvPlainLift m₂).coeffs i| ≤
      (d : ℤ) * (t - 1 : ℕ) * (t - 1 : ℕ) := by
    simpa only [Negacyclic.coeffs_mul] using
      abs_negacyclicMul_le (abs_bfvPlainLift_le m₁) (abs_bfvPlainLift_le m₂) i
  have hmp_lo := bfvPlainLift_nonneg (m₁ * m₂) i; have hmp_hi := bfvPlainLift_le (m₁ * m₂) i
  have hpb := abs_le.mp hprod
  have hbound : |(t : ℤ) * W.coeffs i| ≤ (t : ℤ) * ((d * (t - 1) : ℕ) : ℤ) := by
    rw [htW, abs_le]
    have h1 : (d : ℤ) * (t - 1 : ℕ) * (t - 1 : ℕ) + (t - 1 : ℕ) ≤
        (t : ℤ) * ((d * (t - 1) : ℕ) : ℤ) := by
      have hstep : d * (t - 1) + 1 ≤ d * t := by
        have hdt : d * (t - 1) + d = d * t := by
          rw [← mul_add_one, show t - 1 + 1 = t by omega]
        omega
      exact_mod_cast (calc d * (t - 1) * (t - 1) + (t - 1) = (d * (t - 1) + 1) * (t - 1) := by ring
        _ ≤ (d * t) * (t - 1) := Nat.mul_le_mul_right _ hstep
        _ = t * (d * (t - 1)) := by ring)
    constructor <;> linarith
  rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr ht_pos)] at hbound
  exact le_of_mul_le_mul_left hbound (Int.natCast_pos.mpr ht_pos)

private theorem bfvRoundError_poly_bound {d q B_s : ℕ}
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (δ₀ δ₁ δ₂ : Negacyclic ℤ d)
    (hδ₀ : ∀ i : Fin d, 2 * |δ₀.coeffs i| ≤ (q : ℤ))
    (hδ₁ : ∀ i : Fin d, 2 * |δ₁.coeffs i| ≤ (q : ℤ))
    (hδ₂ : ∀ i : Fin d, 2 * |δ₂.coeffs i| ≤ (q : ℤ)) (i : Fin d) :
    2 * |(δ₀ + δ₁ * s + δ₂ * s ^ 2).coeffs i| ≤
      (q : ℤ) * (1 + (d : ℤ) * (B_s : ℤ) + (d : ℤ) ^ 2 * (B_s : ℤ) ^ 2) := by
  have h2δ (δ : Negacyclic ℤ d) (hδ : ∀ j, 2 * |δ.coeffs j| ≤ (q : ℤ)) (j : Fin d) :
      |((2 : ℤ) • δ).coeffs j| ≤ (q : ℕ) := by
    simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (by decide : (0 : ℤ) < 2)]; exact hδ j
  have hs2 : ∀ j : Fin d, |(s ^ 2).coeffs j| ≤ (d * B_s ^ 2 : ℕ) := fun j => by
    rw [sq]; simpa only [Negacyclic.coeffs_mul, sq, Nat.cast_mul, mul_assoc] using
      abs_negacyclicMul_le hs hs j
  have hterm1 : 2 * |(δ₁ * s).coeffs i| ≤ (q : ℤ) * ((d : ℤ) * (B_s : ℤ)) := by
    have h := abs_negacyclicMul_le (h2δ δ₁ hδ₁) hs i
    have hsmul : ((2 : ℤ) • δ₁ * s).coeffs i = 2 * (δ₁ * s).coeffs i := by
      rw [smul_mul_assoc, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
    rw [← Negacyclic.coeffs_mul, hsmul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at h
    linarith
  have hterm2 : 2 * |(δ₂ * s ^ 2).coeffs i| ≤ (q : ℤ) * ((d : ℤ) ^ 2 * (B_s : ℤ) ^ 2) := by
    have h := abs_negacyclicMul_le (h2δ δ₂ hδ₂) hs2 i
    have hsmul : ((2 : ℤ) • δ₂ * s ^ 2).coeffs i = 2 * (δ₂ * s ^ 2).coeffs i := by
      rw [smul_mul_assoc, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
    rw [← Negacyclic.coeffs_mul, hsmul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at h
    push_cast at h; linarith
  have htri : |(δ₀ + δ₁ * s + δ₂ * s ^ 2).coeffs i| ≤
      |δ₀.coeffs i| + |(δ₁ * s).coeffs i| + |(δ₂ * s ^ 2).coeffs i| := by
    simp only [Negacyclic.coeffs_add, Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have := hδ₀ i; linarith

private theorem bfvAbs_lin7_le (x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ℝ) :
    |-x₁ - x₂ + x₃ + x₄ - x₅ + x₆ + x₇| ≤
      |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| + |x₇| := by
  have h1 := abs_add_le (-x₁ - x₂ + x₃ + x₄ - x₅ + x₆) x₇
  have h2 := abs_add_le (-x₁ - x₂ + x₃ + x₄ - x₅) x₆
  have h3 := abs_sub (-x₁ - x₂ + x₃ + x₄) x₅
  have h4 := abs_add_le (-x₁ - x₂ + x₃) x₄; have h5 := abs_add_le (-x₁ - x₂) x₃
  have h6 := abs_sub (-x₁) x₂; rw [abs_neg] at h6; linarith

private theorem bfvAbs_mul_add_le {c x y A B : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |c * (x + y)| ≤ c * (A + B) := by
  rw [abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left ((abs_add_le x y).trans (add_le_add hx hy)) hc

/-- **BFV tensor multiplication phase identity and closed-form noise bound** (Fan–Vercauteren '12,
Lemma 2): the rounded integer tensor triple `(c'₀, c'₁, c'₂) = bfvTensorMulInt t q ct₁ ct₂`
satisfies the exact integer equation
`c'₀ + c'₁ * s + c'₂ * s^2 = Δ • bfvPlainLift (m₁ * m₂) + v_tensor + q • k_prod`
with `‖v_tensor‖_∞ ≤ bfvTensorNoiseBound d t q B_s B₁ B₂`. -/
theorem bfvTensorMul_phase_and_noise_le {d t q B_s B₁ B₂ : ℕ} [NeZero t] [NeZero q]
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (ct₁ ct₂ : RLWECt d q) (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : rlwePhase (castPoly s) ct₁ = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m₁ + v₁))
    (hph₂ : rlwePhase (castPoly s) ct₂ = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m₂ + v₂))
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hB₁ : 2 * B₁ < q) (hB₂ : 2 * B₂ < q) :
    let c := bfvTensorMulInt t q ct₁ ct₂
    ∃ v_tensor k_prod : Negacyclic ℤ d,
      c.1 + c.2.1 * s + c.2.2 * s ^ 2 =
        (bfvDelta q t : ℤ) • bfvPlainLift (m₁ * m₂) + v_tensor + (q : ℤ) • k_prod ∧
      bfvQuadPhase (castPoly s) (bfvTensorMul t ct₁ ct₂) =
        castPoly ((bfvDelta q t : ℤ) • bfvPlainLift (m₁ * m₂) + v_tensor) ∧
      ∀ i : Fin d, |(v_tensor.coeffs i : ℝ)| ≤ bfvTensorNoiseBound d t q B_s B₁ B₂ := by
  have hq_pos : 0 < q := NeZero.pos q
  have hq_real : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  obtain ⟨K₁, hK₁_eq, hK₁_bd⟩ := bfvQuot_exists_and_bound s hs ct₁ m₁ v₁ hph₁ hv₁ hB₁
  obtain ⟨K₂, hK₂_eq, hK₂_bd⟩ := bfvQuot_exists_and_bound s hs ct₂ m₂ v₂ hph₂ hv₂ hB₂
  obtain ⟨W, hW_eq, hW_bd⟩ := bfvPlainMulWrap_exists m₁ m₂
  let a₁ := bfvCenterLiftPoly ct₁.1; let b₁ := bfvCenterLiftPoly ct₁.2
  let a₂ := bfvCenterLiftPoly ct₂.1; let b₂ := bfvCenterLiftPoly ct₂.2
  let M₁ := bfvPlainLift m₁; let M₂ := bfvPlainLift m₂; let M_prod := bfvPlainLift (m₁ * m₂)
  let C₀ := b₁ * b₂; let C₁ := -(a₁ * b₂ + a₂ * b₁); let C₂ := a₁ * a₂
  let c₀ := bfvRoundDivPoly ((t : ℤ) • C₀) q; let c₁ := bfvRoundDivPoly ((t : ℤ) • C₁) q
  let c₂ := bfvRoundDivPoly ((t : ℤ) • C₂) q
  let δ₀ := (q : ℤ) • c₀ - (t : ℤ) • C₀; let δ₁ := (q : ℤ) • c₁ - (t : ℤ) • C₁
  let δ₂ := (q : ℤ) • c₂ - (t : ℤ) • C₂
  let k_prod := W + M₁ * K₂ + M₂ * K₁ + (t : ℤ) • (K₁ * K₂)
  let v_tensor := (c₀ + c₁ * s + c₂ * s ^ 2) - (bfvDelta q t : ℤ) • M_prod - (q : ℤ) • k_prod
  have hint_eq : c₀ + c₁ * s + c₂ * s ^ 2 =
      (bfvDelta q t : ℤ) • M_prod + v_tensor + (q : ℤ) • k_prod := by simp only [v_tensor]; abel
  have hmod_eq : bfvQuadPhase (castPoly s) (bfvTensorMul t ct₁ ct₂) =
      castPoly ((bfvDelta q t : ℤ) • M_prod + v_tensor) := by
    have hcast := congrArg (castPoly (q := q)) hint_eq
    simp only [bfvQuadPhase, bfvTensorMul, bfvTensorMulInt, map_add, map_mul, map_pow,
      bfvCastPoly_smul_self, add_zero] at hcast ⊢
    exact hcast
  have hqt_poly : algebraMap ℤ (Negacyclic ℤ d) (q : ℤ) =
      algebraMap ℤ (Negacyclic ℤ d) (t : ℤ) * algebraMap ℤ (Negacyclic ℤ d) (bfvDelta q t : ℤ) +
        algebraMap ℤ (Negacyclic ℤ d) (bfvRem q t : ℤ) := by
    rw [← map_mul, ← map_add, bfvDelta_mul_add_rem_int]
  have hqv : (q : ℤ) • v_tensor =
      -((q : ℤ) • ((bfvRem q t : ℤ) • W)) -
      (bfvRem q t : ℤ) • ((bfvDelta q t : ℤ) • (M₁ * M₂)) +
      (t : ℤ) • ((bfvDelta q t : ℤ) • (M₁ * v₂ + M₂ * v₁)) +
      (t : ℤ) • (v₁ * v₂) -
      (q : ℤ) • ((bfvRem q t : ℤ) • (M₁ * K₂ + M₂ * K₁)) +
      (q : ℤ) • ((t : ℤ) • (v₁ * K₂ + v₂ * K₁)) +
      (δ₀ + δ₁ * s + δ₂ * s ^ 2) := by
    have hC_phase : C₀ + C₁ * s + C₂ * s ^ 2 =
        ((bfvDelta q t : ℤ) • M₁ + v₁ + (q : ℤ) • K₁) *
          ((bfvDelta q t : ℤ) • M₂ + v₂ + (q : ℤ) • K₂) := by
      rw [← hK₁_eq, ← hK₂_eq]; simp only [C₀, C₁, C₂, a₁, b₁, a₂, b₂]; ring
    have hq_c : (q : ℤ) • (c₀ + c₁ * s + c₂ * s ^ 2) =
        (t : ℤ) • (C₀ + C₁ * s + C₂ * s ^ 2) + (δ₀ + δ₁ * s + δ₂ * s ^ 2) := by
      simp only [δ₀, δ₁, δ₂, smul_add]; ring
    have hW' : M₁ * M₂ = M_prod + algebraMap ℤ (Negacyclic ℤ d) (t : ℤ) * W := by
      simpa only [Algebra.smul_def] using hW_eq
    have hC' : C₀ + C₁ * s + C₂ * s ^ 2 =
        (algebraMap ℤ (Negacyclic ℤ d) (bfvDelta q t : ℤ) * M₁ + v₁ +
            algebraMap ℤ (Negacyclic ℤ d) (q : ℤ) * K₁) *
          (algebraMap ℤ (Negacyclic ℤ d) (bfvDelta q t : ℤ) * M₂ + v₂ +
            algebraMap ℤ (Negacyclic ℤ d) (q : ℤ) * K₂) := by
      simpa only [Algebra.smul_def] using hC_phase
    have hqc' : algebraMap ℤ (Negacyclic ℤ d) (q : ℤ) * (c₀ + c₁ * s + c₂ * s ^ 2) =
        algebraMap ℤ (Negacyclic ℤ d) (t : ℤ) * (C₀ + C₁ * s + C₂ * s ^ 2) +
          (δ₀ + δ₁ * s + δ₂ * s ^ 2) := by simpa only [Algebra.smul_def] using hq_c
    simp only [v_tensor, k_prod, Algebra.smul_def]
    linear_combination hqc' + algebraMap ℤ (Negacyclic ℤ d) (t : ℤ) * hC' +
      algebraMap ℤ (Negacyclic ℤ d) (q : ℤ) * algebraMap ℤ (Negacyclic ℤ d) (bfvDelta q t : ℤ) *
        hW' +
      (-(algebraMap ℤ (Negacyclic ℤ d) (bfvDelta q t : ℤ) * (M₁ * M₂)) -
        algebraMap ℤ (Negacyclic ℤ d) (q : ℤ) * (W + M₁ * K₂ + M₂ * K₁)) * hqt_poly
  refine ⟨v_tensor, k_prod, hint_eq, hmod_eq, fun i => ?_⟩
  let B_K : ℕ := (d * B_s + 3) / 2
  have hδ_bd (C : Negacyclic ℤ d) (j : Fin d) :
      2 * |((q : ℤ) • bfvRoundDivPoly ((t : ℤ) • C) q - (t : ℤ) • C).coeffs j| ≤ (q : ℤ) := by
    simpa only [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, coeffs_bfvRoundDivPoly,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
      two_mul_abs_bfvRoundDiv_error_le hq_pos (((t : ℤ) • C).coeffs j)
  have hround_real : |((δ₀ + δ₁ * s + δ₂ * s ^ 2).coeffs i : ℝ)| ≤
      (q : ℝ) * ((1 / 2 : ℝ) * (1 + (d : ℝ) * (B_s : ℝ) + (d : ℝ) ^ 2 * (B_s : ℝ) ^ 2)) := by
    have h1 : (2 : ℝ) * |((δ₀ + δ₁ * s + δ₂ * s ^ 2).coeffs i : ℝ)| ≤
        (q : ℝ) * (1 + (d : ℝ) * (B_s : ℝ) + (d : ℝ) ^ 2 * (B_s : ℝ) ^ 2) := by
      exact_mod_cast bfvRoundError_poly_bound s hs δ₀ δ₁ δ₂ (hδ_bd C₀) (hδ_bd C₁) (hδ_bd C₂) i
    linarith
  have hM1M2 := bfvAbs_mul_real_le (abs_bfvPlainLift_le m₁) (abs_bfvPlainLift_le m₂) i
  have hM1v2 := bfvAbs_mul_real_le (abs_bfvPlainLift_le m₁) hv₂ i
  have hM2v1 := bfvAbs_mul_real_le (abs_bfvPlainLift_le m₂) hv₁ i
  have hv1v2 := bfvAbs_mul_real_le hv₁ hv₂ i
  have hM1K2 := bfvAbs_mul_real_le (abs_bfvPlainLift_le m₁) hK₂_bd i
  have hM2K1 := bfvAbs_mul_real_le (abs_bfvPlainLift_le m₂) hK₁_bd i
  have hv1K2 := bfvAbs_mul_real_le hv₁ hK₂_bd i; have hv2K1 := bfvAbs_mul_real_le hv₂ hK₁_bd i
  have hW_real : |(W.coeffs i : ℝ)| ≤ (d : ℝ) * ((t - 1 : ℕ) : ℝ) := by
    have h := hW_bd i
    exact_mod_cast (by simpa only [Nat.cast_mul] using h : |W.coeffs i| ≤ (d : ℤ) * (t - 1 : ℕ))
  have htDelta_le : (t : ℝ) * (bfvDelta q t : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (show t * bfvDelta q t ≤ q by have := bfvDelta_mul_add_rem q t; omega)
  have hDelta_tm1_le : (bfvDelta q t : ℝ) * ((t - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (calc bfvDelta q t * (t - 1) ≤ bfvDelta q t * t :=
        Nat.mul_le_mul_left _ (Nat.sub_le t 1)
      _ = t * bfvDelta q t := Nat.mul_comm _ _
      _ ≤ q := by have := bfvDelta_mul_add_rem q t; omega)
  have hqv_i : (q : ℝ) * (v_tensor.coeffs i : ℝ) =
      -((q : ℝ) * (bfvRem q t : ℝ) * (W.coeffs i : ℝ)) -
      (bfvRem q t : ℝ) * (bfvDelta q t : ℝ) * ((M₁ * M₂).coeffs i : ℝ) +
      (t : ℝ) * (bfvDelta q t : ℝ) * (((M₁ * v₂).coeffs i : ℝ) + ((M₂ * v₁).coeffs i : ℝ)) +
      (t : ℝ) * ((v₁ * v₂).coeffs i : ℝ) -
      (q : ℝ) * (bfvRem q t : ℝ) * (((M₁ * K₂).coeffs i : ℝ) + ((M₂ * K₁).coeffs i : ℝ)) +
      (q : ℝ) * (t : ℝ) * (((v₁ * K₂).coeffs i : ℝ) + ((v₂ * K₁).coeffs i : ℝ)) +
      ((δ₀ + δ₁ * s + δ₂ * s ^ 2).coeffs i : ℝ) := by
    have hi := congrArg (fun p : Negacyclic ℤ d => (p.coeffs i : ℝ)) hqv
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Negacyclic.coeffs_neg,
      Negacyclic.coeffs_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_natCast] at hi ⊢
    linarith
  have h1 : |(q : ℝ) * (bfvRem q t : ℝ) * (W.coeffs i : ℝ)| ≤
      (q : ℝ) * ((bfvRem q t : ℝ) * (d : ℝ) * ((t - 1 : ℕ) : ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_pos hq_real, abs_of_nonneg (Nat.cast_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_left hW_real (by positivity : (0 : ℝ) ≤ q * bfvRem q t)]
  have h2 : |(bfvRem q t : ℝ) * (bfvDelta q t : ℝ) * ((M₁ * M₂).coeffs i : ℝ)| ≤
      (q : ℝ) * ((bfvRem q t : ℝ) * (d : ℝ) * ((t - 1 : ℕ) : ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    have s1 := mul_le_mul_of_nonneg_left hM1M2 (by positivity : (0 : ℝ) ≤ bfvRem q t * bfvDelta q t)
    have s2 := mul_le_mul_of_nonneg_left hDelta_tm1_le
      (by positivity : (0 : ℝ) ≤ (bfvRem q t : ℝ) * d * (t - 1 : ℕ))
    linarith
  have h3 : |(t : ℝ) * (bfvDelta q t : ℝ) *
      (((M₁ * v₂).coeffs i : ℝ) + ((M₂ * v₁).coeffs i : ℝ))| ≤
      (q : ℝ) * ((d : ℝ) * ((t - 1 : ℕ) : ℝ) * ((B₁ : ℝ) + (B₂ : ℝ))) := by
    have s1 := bfvAbs_mul_add_le (by positivity : (0 : ℝ) ≤ (t : ℝ) * bfvDelta q t) hM1v2 hM2v1
    have s2 := mul_le_mul_of_nonneg_right htDelta_le
      (by positivity : (0 : ℝ) ≤ (d : ℝ) * (t - 1 : ℕ) * (B₁ + B₂))
    linarith
  have h4 : |(t : ℝ) * ((v₁ * v₂).coeffs i : ℝ)| ≤
      (q : ℝ) * (((t : ℝ) / (q : ℝ)) * ((d : ℝ) * (B₁ : ℝ) * (B₂ : ℝ))) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg t),
      show (q : ℝ) * (((t : ℝ) / (q : ℝ)) * ((d : ℝ) * (B₁ : ℝ) * (B₂ : ℝ))) =
        (t : ℝ) * ((d : ℝ) * (B₁ : ℝ) * (B₂ : ℝ)) by field_simp]
    exact mul_le_mul_of_nonneg_left hv1v2 (Nat.cast_nonneg t)
  have h5 : |(q : ℝ) * (bfvRem q t : ℝ) *
      (((M₁ * K₂).coeffs i : ℝ) + ((M₂ * K₁).coeffs i : ℝ))| ≤
      (q : ℝ) * (2 * (bfvRem q t : ℝ) * (d : ℝ) * ((t - 1 : ℕ) : ℝ) * (B_K : ℝ)) := by
    have := bfvAbs_mul_add_le (by positivity : (0 : ℝ) ≤ (q : ℝ) * bfvRem q t) hM1K2 hM2K1
    linarith
  have h6 : |(q : ℝ) * (t : ℝ) * (((v₁ * K₂).coeffs i : ℝ) + ((v₂ * K₁).coeffs i : ℝ))| ≤
      (q : ℝ) * ((d : ℝ) * (t : ℝ) * (B_K : ℝ) * ((B₁ : ℝ) + (B₂ : ℝ))) := by
    have := bfvAbs_mul_add_le (by positivity : (0 : ℝ) ≤ (q : ℝ) * t) hv1K2 hv2K1; linarith
  have htotal : (q : ℝ) * |(v_tensor.coeffs i : ℝ)| ≤
      (q : ℝ) * bfvTensorNoiseBound d t q B_s B₁ B₂ := by
    rw [show (q : ℝ) * |(v_tensor.coeffs i : ℝ)| = |(q : ℝ) * (v_tensor.coeffs i : ℝ)| by
      rw [abs_mul, abs_of_pos hq_real], hqv_i]
    refine (bfvAbs_lin7_le _ _ _ _ _ _ _).trans ?_
    have hsum_eq : (q : ℝ) * ((bfvRem q t : ℝ) * d * (t - 1 : ℕ)) +
        (q : ℝ) * ((bfvRem q t : ℝ) * d * (t - 1 : ℕ)) +
        (q : ℝ) * ((d : ℝ) * (t - 1 : ℕ) * (B₁ + B₂)) +
        (q : ℝ) * (((t : ℝ) / q) * ((d : ℝ) * B₁ * B₂)) +
        (q : ℝ) * (2 * (bfvRem q t : ℝ) * d * (t - 1 : ℕ) * B_K) +
        (q : ℝ) * ((d : ℝ) * t * B_K * (B₁ + B₂)) +
        (q : ℝ) * ((1 / 2 : ℝ) * (1 + (d : ℝ) * B_s + (d : ℝ) ^ 2 * (B_s : ℝ) ^ 2)) =
        (q : ℝ) * bfvTensorNoiseBound d t q B_s B₁ B₂ := by
      unfold bfvTensorNoiseBound; dsimp only [B_K]; ring
    linarith
  exact le_of_mul_le_mul_left htotal hq_real

/-- **Unscaled BFV key-switching key**: unlike BGV, BFV KSK errors carry NO `t` factor
(`rlwePhase s (ksk j) = 2^(j * b) • s_in + castPoly (e_int j)`), because plaintexts sit in the
MSBs (`Δ • m`) while noise sits in the LSBs. -/
@[expose] def IsBFVKSK {d q ℓ : ℕ} (b : ℕ) (s s_in : Negacyclic (ZMod q) d)
    (ksk : RLWEKeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d) : Prop :=
  ∀ j : Fin ℓ, rlwePhase s (ksk j) = (2 ^ (j.val * b) : ZMod q) • s_in + castPoly (e_int j)

/-- BFV relinearization mapping `(c₀, c₁, c₂)` back to `RLWECt d q` via `M6`'s `rlweKeySwitch`
using an unscaled relinearization key `rlk` for `s^2 → s`. -/
@[expose] def bfvRelin {d q : ℕ} (b ℓ : ℕ) (rlk : RLWEKeySwitchKey d q ℓ) (qct : BFVQuadCt d q) :
    RLWECt d q := (-qct.2.1, qct.1) - rlweKeySwitch b ℓ rlk (qct.2.2, 0)

/-- Full BFV homomorphic multiplication: `bfvTensorMul` followed by `bfvRelin`. -/
@[expose] def bfvMul (t : ℕ) {d q : ℕ} (b ℓ : ℕ) (rlk : RLWEKeySwitchKey d q ℓ)
    (ct₁ ct₂ : RLWECt d q) : RLWECt d q := bfvRelin b ℓ rlk (bfvTensorMul t ct₁ ct₂)

/-- Exact phase identity and `ℓ_∞` noise bound `≤ ℓ * d * B_u * B_ksk` for unscaled BFV
relinearization via `M6`'s `rlweKeySwitch`. -/
theorem bfvRelin_phase_and_noise_le {d q : ℕ} [NeZero q] (b ℓ B_u B_ksk : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u)
    (s : Negacyclic (ZMod q) d) (rlk : RLWEKeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d) (hrlk : IsBFVKSK b s (s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (qct : BFVQuadCt d q) :
    let e_ks := ksNoise (polyDecomp b ℓ qct.2.2) e_int
    rlwePhase s (bfvRelin b ℓ rlk qct) = bfvQuadPhase s qct + castPoly e_ks ∧
      ∀ i : Fin d, |e_ks.coeffs i| ≤ (ℓ * d * B_u * B_ksk : ℕ) := by
  obtain ⟨hks_ph, hks_bd⟩ := rlweKeySwitch_phase_noise_le b ℓ B_u B_ksk hq hBu s (s ^ 2) rlk
    e_int hrlk he (qct.2.2, 0)
  refine ⟨?_, fun i => by simpa only [Nat.cast_mul] using hks_bd i⟩
  rw [bfvRelin, rlwePhase_sub, hks_ph]; simp only [rlwePhase, bfvQuadPhase]; ring

/-- **BFV multiplication + relinearization phase and closed-form noise bound**:
proves both the exact integer tensor identity
`c'₀ + c'₁ * s + c'₂ * s^2 = Δ • bfvPlainLift (m₁ * m₂) + v_tensor + q • k_prod`
and the relinearized ciphertext phase `Δ • bfvPlainLift (m₁ * m₂) + v_mul` with
`‖v_mul‖_∞ ≤ bfvTensorNoiseBound d t q B_s B₁ B₂ + ℓ * d * B_u * B_ksk`. -/
theorem bfvMul_phase_and_noise_le {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_u B_ksk B_s B₁ B₂ : ℕ) (hq : q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u)
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (rlk : RLWEKeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsBFVKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct₁ ct₂ : RLWECt d q) (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : rlwePhase (castPoly s) ct₁ = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m₁ + v₁))
    (hph₂ : rlwePhase (castPoly s) ct₂ = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m₂ + v₂))
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hB₁ : 2 * B₁ < q) (hB₂ : 2 * B₂ < q) :
    let c := bfvTensorMulInt t q ct₁ ct₂
    ∃ v_tensor k_prod v_mul : Negacyclic ℤ d,
      c.1 + c.2.1 * s + c.2.2 * s ^ 2 =
        (bfvDelta q t : ℤ) • bfvPlainLift (m₁ * m₂) + v_tensor + (q : ℤ) • k_prod ∧
      rlwePhase (castPoly s) (bfvMul t b ℓ rlk ct₁ ct₂) =
        castPoly ((bfvDelta q t : ℤ) • bfvPlainLift (m₁ * m₂) + v_mul) ∧
      ∀ i : Fin d, |(v_mul.coeffs i : ℝ)| ≤
        bfvTensorNoiseBound d t q B_s B₁ B₂ + ((ℓ * d * B_u * B_ksk : ℕ) : ℝ) := by
  obtain ⟨v_tensor, k_prod, hint_eq, hquad_ph, hv_tensor_bd⟩ :=
    bfvTensorMul_phase_and_noise_le s hs ct₁ ct₂ m₁ m₂ v₁ v₂ hph₁ hph₂ hv₁ hv₂ hB₁ hB₂
  obtain ⟨hrelin_ph, hrelin_bd⟩ :=
    bfvRelin_phase_and_noise_le b ℓ B_u B_ksk hq hBu (castPoly s) rlk e_int hrlk he
      (bfvTensorMul t ct₁ ct₂)
  let e_ks := ksNoise (polyDecomp b ℓ (bfvTensorMul t ct₁ ct₂).2.2) e_int
  refine ⟨v_tensor, k_prod, v_tensor + e_ks, hint_eq, ?_, fun i => ?_⟩
  · rw [bfvMul, hrelin_ph, hquad_ph, ← map_add, add_assoc]
  · have htri : |((v_tensor + e_ks).coeffs i : ℝ)| ≤
        |(v_tensor.coeffs i : ℝ)| + |(e_ks.coeffs i : ℝ)| := by
      simp only [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add]; exact abs_add_le _ _
    have hks : |(e_ks.coeffs i : ℝ)| ≤ ((ℓ * d * B_u * B_ksk : ℕ) : ℝ) := by
      exact_mod_cast hrelin_bd i
    linarith [hv_tensor_bd i]

/-- **BFV homomorphic multiplication correctness**: `bfvMul t b ℓ rlk ct₁ ct₂` decrypts to
`m₁ * m₂` whenever the closed-form multiplication noise bound satisfies the decryption guard. -/
theorem bfvMul_correct {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_u B_ksk B_s B₁ B₂ : ℕ) (hq : q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u)
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (rlk : RLWEKeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsBFVKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct₁ ct₂ : RLWECt d q) (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : rlwePhase (castPoly s) ct₁ = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m₁ + v₁))
    (hph₂ : rlwePhase (castPoly s) ct₂ = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m₂ + v₂))
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hB₁ : 2 * B₁ < q) (hB₂ : 2 * B₂ < q)
    (hdec : 2 * ((t : ℝ) * (bfvTensorNoiseBound d t q B_s B₁ B₂ +
        ((ℓ * d * B_u * B_ksk : ℕ) : ℝ)) + (bfvRem q t : ℝ) * ((t - 1 : ℕ) : ℝ)) < (q : ℝ)) :
    bfvDecrypt t (castPoly s) (bfvMul t b ℓ rlk ct₁ ct₂) = m₁ * m₂ := by
  obtain ⟨_, _, v_mul, _, hph, hbd⟩ :=
    bfvMul_phase_and_noise_le b ℓ B_u B_ksk B_s B₁ B₂ hq hBu s hs rlk e_int hrlk he
      ct₁ ct₂ m₁ m₂ v₁ v₂ hph₁ hph₂ hv₁ hv₂ hB₁ hB₂
  exact bfvDecrypt_correct_of_real_bound (castPoly s) _ (m₁ * m₂) v_mul hph hbd hdec

/-- BFV Galois automorphism key-switching: applies `τ_k` via `M6`'s `rlweAutomorphKS` with an
unscaled automorphism key `autk` for `τ_k(s) → s`. -/
@[expose] def bfvAutomorphKS {d q : ℕ} (hd : d ≠ 0) (b ℓ k : ℕ) (hk : Odd k)
    (autk : RLWEKeySwitchKey d q ℓ) (ct : RLWECt d q) : RLWECt d q :=
  rlweAutomorphKS hd b ℓ k hk autk ct

/-- **BFV Galois automorphism phase and noise bound**: when `Nat.Coprime k d`, `bfvAutomorphKS`
evaluates `τ_k(m)` with additive noise `‖v_aut‖_∞ ≤ B_v + ℓ * d * B_u * B_ksk + r_t`. -/
theorem bfvAutomorphKS_phase_and_noise_le {d t q : ℕ} [NeZero t] [NeZero q] (hd : d ≠ 0)
    (b ℓ B_u B_ksk B_v : ℕ) (hq : q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u)
    (k : ℕ) (hk : Odd k) (hcop : Nat.Coprime k d)
    (s : Negacyclic (ZMod q) d) (autk : RLWEKeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hautk : IsBFVKSK b s (galoisAutomorph hd k hk s) autk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct : RLWECt d q) (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : rlwePhase s ct = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m + v))
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B_v) :
    ∃ v_aut : Negacyclic ℤ d,
      rlwePhase s (bfvAutomorphKS hd b ℓ k hk autk ct) =
        castPoly ((bfvDelta q t : ℤ) • bfvPlainLift (galoisAutomorph hd k hk m) + v_aut) ∧
      ∀ i : Fin d, |v_aut.coeffs i| ≤ (B_v + ℓ * d * B_u * B_ksk + bfvRem q t : ℕ) := by
  have ht_pos : 0 < t := NeZero.pos t
  obtain ⟨hks_ph, hks_bd⟩ :=
    rlweAutomorphKS_phase hd b ℓ B_u B_ksk hq hBu k hk s autk e_int hautk he ct
  let e_ks := ksNoise (polyDecomp b ℓ (galoisAutomorph hd k hk ct.1)) e_int
  let m_tau := galoisAutomorph hd k hk m
  let m_tau_int := galoisAutomorph hd k hk (bfvPlainLift m)
  obtain ⟨w, hw_eq⟩ := bfvExists_quot_of_castPoly_eq t m_tau_int (bfvPlainLift m_tau) (by
    rw [castPoly_galoisAutomorph, castPoly_bfvPlainLift, castPoly_bfvPlainLift])
  have hw_bd : ∀ i : Fin d, |w.coeffs i| ≤ 1 := fun i => by
    have hm_bd := abs_le.mp (abs_galoisAutomorph_le hd hk hcop (abs_bfvPlainLift_le m) i)
    have hl_lo := bfvPlainLift_nonneg m_tau i; have hl_hi := bfvPlainLift_le m_tau i
    have htw : (t : ℤ) * w.coeffs i = m_tau_int.coeffs i - (bfvPlainLift m_tau).coeffs i := by
      have hi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) hw_eq
      simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hi; linarith
    have hbd2 : |(t : ℤ) * w.coeffs i| < 2 * (t : ℤ) := by
      dsimp only [m_tau_int] at htw; rw [htw, abs_lt]; constructor <;> omega
    rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr ht_pos)] at hbd2
    have hlt2 : |w.coeffs i| < 2 := by nlinarith
    omega
  let v_aut := galoisAutomorph hd k hk v - e_ks - (bfvRem q t : ℤ) • w
  have hqt := bfvDelta_mul_add_rem_int q t
  refine ⟨v_aut, ?_, fun i => ?_⟩
  · rw [bfvAutomorphKS, hks_ph, hph, ← castPoly_galoisAutomorph, map_add,
      galoisAutomorph_smul, ← map_sub]
    have hpoly : (bfvDelta q t : ℤ) • m_tau_int + galoisAutomorph hd k hk v - e_ks =
        (bfvDelta q t : ℤ) • bfvPlainLift m_tau + v_aut + (q : ℤ) • w := by
      ext i
      have hwi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) hw_eq
      simp only [v_aut, Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Negacyclic.coeffs_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hwi ⊢
      linear_combination (bfvDelta q t : ℤ) * hwi + w.coeffs i * hqt
    rw [hpoly, map_add, bfvCastPoly_smul_self, add_zero]
  · simp only [v_aut, Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    have t1 := abs_sub ((galoisAutomorph hd k hk v).coeffs i - e_ks.coeffs i)
      ((bfvRem q t : ℤ) * w.coeffs i)
    have t2 := abs_sub ((galoisAutomorph hd k hk v).coeffs i) (e_ks.coeffs i)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at t1
    have hv_tau := abs_galoisAutomorph_le hd hk hcop hv i
    have hks := hks_bd i
    have hrm := mul_le_mul_of_nonneg_left (hw_bd i) (Int.natCast_nonneg (bfvRem q t))
    push_cast at hks ⊢; linarith

/-- **BFV Galois automorphism decryption correctness**. -/
theorem bfvAutomorphKS_correct {d t q : ℕ} [NeZero t] [NeZero q] (hd : d ≠ 0)
    (b ℓ B_u B_ksk B_v : ℕ) (hq : q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u)
    (k : ℕ) (hk : Odd k) (hcop : Nat.Coprime k d)
    (s : Negacyclic (ZMod q) d) (autk : RLWEKeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hautk : IsBFVKSK b s (galoisAutomorph hd k hk s) autk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct : RLWECt d q) (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : rlwePhase s ct = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m + v))
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B_v)
    (hdec : 2 * (t * (B_v + ℓ * d * B_u * B_ksk + bfvRem q t) + bfvRem q t * (t - 1)) < q) :
    bfvDecrypt t s (bfvAutomorphKS hd b ℓ k hk autk ct) = galoisAutomorph hd k hk m := by
  obtain ⟨v_aut, hph_aut, hbd⟩ := bfvAutomorphKS_phase_and_noise_le hd b ℓ B_u B_ksk B_v
    hq hBu k hk hcop s autk e_int hautk he ct m v hph hv
  exact bfvDecrypt_of_nat_bound s _ (galoisAutomorph hd k hk m) v_aut hph_aut hbd hdec

/-! ## Section 4: IND-CPA Security from Rank-1 `DecisionModuleLWE` and Circular Security -/

/-- Identification of rank-1, single-sample `(1 × 1)` Module-LWE pairs with `RLWECt d q`. -/
@[expose] def bfvPairToCtEquiv (d q : ℕ) :
    (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) ≃ RLWECt d q where
  toFun p := (Negacyclic.ofCoeffs (p.1 0 0), Negacyclic.ofCoeffs (p.2 0))
  invFun ct := (Matrix.of fun _ _ => ct.1.coeffs, fun _ => ct.2.coeffs)
  left_inv p := Prod.ext (Matrix.ext fun i j => by fin_cases i; fin_cases j; rfl)
    (funext fun i => by fin_cases i; rfl)
  right_inv _ := rfl

@[simp] theorem bfvPairToCtEquiv_apply (d q : ℕ)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    bfvPairToCtEquiv d q p = (Negacyclic.ofCoeffs (p.1 0 0), Negacyclic.ofCoeffs (p.2 0)) := rfl

/-- Shift an RLWE pair `(a, b)` by a scaled message `m_scaled`: `(a, b) ↦ (a, b + m_scaled)`. -/
@[expose] def bfvShiftCt {d q : ℕ} (m_scaled : Negacyclic (ZMod q) d)
    (ct : RLWECt d q) : RLWECt d q := (ct.1, ct.2 + m_scaled)

/-- `bfvShiftCt m_scaled` is a bijection on `RLWECt d q` for ANY modulus `q` (no coprimality
needed!). -/
@[expose] def bfvShiftCtEquiv {d q : ℕ} (m_scaled : Negacyclic (ZMod q) d) :
    RLWECt d q ≃ RLWECt d q := (Equiv.refl _).prodCongr (Equiv.addRight m_scaled)

/-- Shift on rank-1 `(1 × 1)` Module-LWE pairs `(A, b) ↦ (A, b + m_scaled)`. -/
@[expose] def bfvShiftSample {d q : ℕ} (m_scaled : Negacyclic (ZMod q) d)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q) :=
  (bfvPairToCtEquiv d q).symm (bfvShiftCt m_scaled (bfvPairToCtEquiv d q p))

/-- Lift a rank-1 `ModuleLWE` vector law to `Negacyclic (ZMod q) d`. -/
noncomputable abbrev bfvPolyLaw {d q : ℕ} (L : PMF (Fin 1 → Fin d → ZMod q)) :
    PMF (Negacyclic (ZMod q) d) := L.map fun v => Negacyclic.ofCoeffs (v 0)

private theorem bfvUniform_map_mat {d q : ℕ} [NeZero q] :
    (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))).map
        (fun A => Negacyclic.ofCoeffs (A 0 0)) =
      PMF.uniformOfFintype (Negacyclic (ZMod q) d) := by
  let eMat : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) ≃ Negacyclic (ZMod q) d :=
    { toFun := fun A => Negacyclic.ofCoeffs (A 0 0)
      invFun := fun a => Matrix.of fun _ _ => a.coeffs
      left_inv := fun A => Matrix.ext fun i j => by fin_cases i; fin_cases j; rfl
      right_inv := fun _ => rfl }
  exact PMF.uniformOfFintype_map_equiv eMat

private theorem bfvOfCoeffs_sample_one {d q : ℕ}
    (A : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q)) (s e : Fin 1 → Fin d → ZMod q) :
    Negacyclic.ofCoeffs (ModuleLWE.sample A s e 0) =
      Negacyclic.ofCoeffs (A 0 0) * Negacyclic.ofCoeffs (s 0) + Negacyclic.ofCoeffs (e 0) := by
  ext i; simp [ModuleLWE.sample, moduleSISMap]

private theorem uniform_map_bfvShiftSample {d q : ℕ} [NeZero q]
    (m_scaled : Negacyclic (ZMod q) d) :
    (PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q))).map
        (bfvShiftSample m_scaled) =
      PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :=
  PMF.uniformOfFintype_map_equiv
    (((bfvPairToCtEquiv d q).trans (bfvShiftCtEquiv m_scaled)).trans (bfvPairToCtEquiv d q).symm)

/-- Scaled plaintext embedding `Δ • castPoly (bfvPlainLift m)` in `Negacyclic (ZMod q) d`. -/
@[expose] def bfvScalePlain {d q t : ℕ} (m : Negacyclic (ZMod t) d) : Negacyclic (ZMod q) d :=
  (bfvDelta q t : ZMod q) • castPoly (bfvPlainLift m)

/-- Distribution of a BFV ciphertext `(a, a * s + e + Δ • m)` encrypting `m`. -/
noncomputable def bfvCiphertextLaw {d q t : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m : Negacyclic (ZMod t) d) : PMF (RLWECt d q) := do
  let s ← secretLaw; let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d); let e ← errorLaw
  return (a, a * s + e + bfvScalePlain (q := q) m)

/-- **BFV-to-ModuleLWE law identity**: pushing forward rank-1 `ModuleLWE.sampleLaw` through
`(a, b) ↦ (a, b + Δ • m)` yields `bfvCiphertextLaw` for ANY modulus `q` (no coprimality
needed!). -/
theorem bfvCiphertextLaw_eq_moduleLWE_map {d q t : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m : Negacyclic (ZMod t) d) :
    bfvCiphertextLaw (bfvPolyLaw secretLaw) (bfvPolyLaw errorLaw) m =
      (ModuleLWE.sampleLaw secretLaw errorLaw).map
        (fun p => bfvShiftCt (bfvScalePlain (q := q) m) (bfvPairToCtEquiv d q p)) := by
  unfold bfvCiphertextLaw ModuleLWE.sampleLaw; simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [← bfvUniform_map_mat, PMF.bind_map]; dsimp only [Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun A =>
    congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_))
  simp only [bfvShiftCt, bfvPairToCtEquiv_apply, bfvOfCoeffs_sample_one]

/-- Pushing forward a uniform rank-1 pair under `bfvShiftCt m_scaled` yields uniform `RLWECt`. -/
theorem uniform_map_bfvShiftCt {d q : ℕ} [NeZero q] (m_scaled : Negacyclic (ZMod q) d) :
    (PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q))).map
        (fun p => bfvShiftCt m_scaled (bfvPairToCtEquiv d q p)) =
      PMF.uniformOfFintype (RLWECt d q) :=
  PMF.uniformOfFintype_map_equiv ((bfvPairToCtEquiv d q).trans (bfvShiftCtEquiv m_scaled))

/-- **Concrete two-message BFV IND-CPA advantage bound from rank-1 `ModuleLWE`**: valid for any
modulus `q` (including powers of two `q = 2^k` with `t = 2`). -/
theorem bfv_indcpa_advantage_le {d q t : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m₀ m₁ : Negacyclic (ZMod t) d)
    (D : RLWECt d q → ProbComp Bool) :
    Game.advantage
        ((bfvCiphertextLaw (bfvPolyLaw secretLaw) (bfvPolyLaw errorLaw) m₀).bind fun ct =>
          ProbComp.eval (D ct))
        ((bfvCiphertextLaw (bfvPolyLaw secretLaw) (bfvPolyLaw errorLaw) m₁).bind fun ct =>
          ProbComp.eval (D ct)) ≤
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (bfvShiftCt (bfvScalePlain (q := q) m₀) (bfvPairToCtEquiv d q (A, b)))) +
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (bfvShiftCt (bfvScalePlain (q := q) m₁) (bfvPairToCtEquiv d q (A, b)))) := by
  have hgame (m : Negacyclic (ZMod t) d) :
      (bfvCiphertextLaw (bfvPolyLaw secretLaw) (bfvPolyLaw errorLaw) m).bind
          (fun ct => ProbComp.eval (D ct)) =
        ModuleLWE.realGame secretLaw errorLaw (fun A b =>
          D (bfvShiftCt (bfvScalePlain (q := q) m) (bfvPairToCtEquiv d q (A, b)))) := by
    rw [bfvCiphertextLaw_eq_moduleLWE_map]
    simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, ModuleLWE.sampleLaw, pmf_norm]
    congr 1 with s : 1; rw [PMF.bind_comm]
  have hrand (m : Negacyclic (ZMod t) d) :
      (PMF.uniformOfFintype (RLWECt d q)).bind (fun ct => ProbComp.eval (D ct)) =
        ModuleLWE.randomGame (fun A b =>
          D (bfvShiftCt (bfvScalePlain (q := q) m) (bfvPairToCtEquiv d q (A, b)))) := by
    rw [← uniform_map_bfvShiftCt (bfvScalePlain (q := q) m), PMF.bind_map,
      ModuleLWE.randomGame_eq]; rfl
  rw [hgame m₀, hgame m₁]
  refine (Game.advantage_triangle _
    ((PMF.uniformOfFintype (RLWECt d q)).bind fun ct => ProbComp.eval (D ct)) _).trans ?_
  nth_rw 1 [hrand m₀]; rw [hrand m₁, Game.advantage_comm (ModuleLWE.randomGame _)]; rfl

section BFVAsymptoticINDCPA

open Turing.MultiTapeTM

/-- Canonical residue list of `bfvScalePlain (q := q) m` for rank-1 `flattenPolyVec`. -/
@[expose] def bfvScaledMsgCoeffs {d t : ℕ} (q : ℕ) (m : Negacyclic (ZMod t) d) : List ℕ :=
  List.ofFn fun c : Fin (1 * d) =>
    (flattenPolyVec (fun _ : Fin 1 => (bfvScalePlain (q := q) m).coeffs) c).val

/-- Word-level realization of `bfvShiftSample` on `ModuleLWE.encodeSample (A, b)`: leaves the
encoded matrix `A` untouched and adds `mScaledCoeffs` coordinatewise to `b` modulo `q`. -/
@[expose] def bfvShiftWord (q : ℕ) (mScaledCoeffs : List ℕ) (word : List Bool) : List Bool :=
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
  let shiftedB := (List.range p.2.length).map fun idx =>
    (p.2.getD idx 0 + mScaledCoeffs.getD idx 0) % q
  encPair encBits (encList encNat) (p.1, shiftedB)

private theorem bfvShiftWord_encodeSample {d q t : ℕ} [NeZero q]
    (m : Negacyclic (ZMod t) d)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    bfvShiftWord q (bfvScaledMsgCoeffs q m) (ModuleLWE.encodeSample p) =
      ModuleLWE.encodeSample (bfvShiftSample (bfvScalePlain (q := q) m) p) := by
  rcases p with ⟨A, b⟩
  let m_sc : Negacyclic (ZMod q) d := bfvScalePlain (q := q) m
  unfold bfvShiftWord ModuleLWE.encodeSample
  rw [Decoder.decode_enc]
  refine congrArg (encPair encBits (encList encNat)) (Prod.ext ?_ ?_)
  · refine congrArg ModuleSIS.encodeMatrix (Matrix.ext fun i j => ?_)
    fin_cases i; fin_cases j; rfl
  · refine List.ext_getElem (by simp) fun c hc _ => ?_
    have hc' : c < 1 * d := by simpa using hc
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, bfvScaledMsgCoeffs,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hc', Option.getD_some]
    have hb : flattenPolyVec (bfvShiftSample m_sc (A, b)).2 ⟨c, hc'⟩ =
        flattenPolyVec b ⟨c, hc'⟩ + flattenPolyVec (fun _ : Fin 1 => m_sc.coeffs) ⟨c, hc'⟩ := by
      simp only [flattenPolyVec, Function.comp_apply, Function.uncurry, bfvShiftSample,
        bfvShiftCt, bfvPairToCtEquiv]
      rw [Fin.eq_zero (finProdFinEquiv.symm ⟨c, hc'⟩).1]; rfl
    rw [hb]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val
      (show (((flattenPolyVec b ⟨c, hc'⟩).val +
          (flattenPolyVec (fun _ : Fin 1 => m_sc.coeffs) ⟨c, hc'⟩).val : ℕ) : ZMod q) =
          flattenPolyVec b ⟨c, hc'⟩ +
            flattenPolyVec (fun _ : Fin 1 => m_sc.coeffs) ⟨c, hc'⟩ by simp [Nat.cast_add])

private theorem computableInPolyTime_bfvShiftWord
    {q : ℕ → ℕ} {mCoeffs : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => bfvShiftWord (q p.1) (mCoeffs p.1) p.2)
      (encPair encUnary encBits) encBits := by
  open ComputableInPolyTime in
  unfold bfvShiftWord
  let encIn := encPair encUnary encBits
  let dec := Decoder.pair Decoder.bits (Decoder.list Decoder.nat)
  have hdec := dec.computableInPolyTime.comp (snd encUnary encBits)
  have haBits := (fst encBits (encList encNat)).comp hdec
  have hbList := (snd encBits (encList encNat)).comp hdec
  have hq_in := hq.comp (fst encUnary encBits); have hm_in := hm.comp (fst encUnary encBits)
  have hshiftEntry : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ =>
        ((dec.decode p.1.2).2.getD p.2 0 + (mCoeffs p.1.1).getD p.2 0) % q p.1.1)
      (encPair encIn encUnary) encNat :=
    binary_mod' (binary_add'
      (listGetDWithInput (hbList.comp (fst encIn encUnary)) (snd encIn encUnary) 0)
      (listGetDWithInput (hm_in.comp (fst encIn encUnary)) (snd encIn encUnary) 0))
      (hq_in.comp (fst encIn encUnary))
  have hshiftedB : ComputableInPolyTime
      (fun p : ℕ × List Bool => (List.range (dec.decode p.2).2.length).map fun idx =>
        ((dec.decode p.2).2.getD idx 0 + (mCoeffs p.1).getD idx 0) % q p.1)
      encIn (encList encNat) :=
    mapWithInput (range.comp ((length_list encNat).comp hbList)) hshiftEntry
  exact (haBits.prod hshiftedB).of_enc_eq fun _ => rfl

/-- Canonical word-level encoding of a BFV ciphertext via `ModuleLWE.encodeSample`. -/
@[expose] def encodeBFVCt {d q : ℕ} (ct : RLWECt d q) : List Bool :=
  ModuleLWE.encodeSample ((bfvPairToCtEquiv d q).symm ct)

/-- Encoded BFV ciphertext ensemble encrypting plaintext family `m κ` at security parameter `κ`. -/
noncomputable def bfvEncodedEnsemble (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (κ : ℕ) : PMF (List Bool) :=
  (bfvCiphertextLaw (secret κ) (error κ) (m κ)).map encodeBFVCt

private theorem bfvShiftWord_comp_encodeSample {d q t : ℕ} [NeZero q]
    (m : Negacyclic (ZMod t) d) :
    (bfvShiftWord q (bfvScaledMsgCoeffs q m) ∘ ModuleLWE.encodeSample) =
      (encodeBFVCt ∘ fun p => bfvShiftCt (bfvScalePlain (q := q) m) (bfvPairToCtEquiv d q p)) :=
  funext (bfvShiftWord_encodeSample m)

/-- **Asymptotic IND-CPA security of BFV from rank-1 `DecisionModuleLWEWith`**: shifting
`(a, a * s + e) ↦ (a, a * s + e + Δ • m)` in polynomial time requires no coprimality between
`t κ` and `q κ` and proves `ComputationallyIndistinguishable` for any two poly-time computable
scaled plaintext families `m₀, m₁`. -/
theorem bfv_indcpa_of_moduleLWEWith (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => bfvScaledMsgCoeffs (q κ) (m₀ κ)) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => bfvScaledMsgCoeffs (q κ) (m₁ κ)) encUnary (encList encNat))
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret error) :
    ComputationallyIndistinguishable
      (bfvEncodedEnsemble d q t (fun κ => bfvPolyLaw (secret κ))
        (fun κ => bfvPolyLaw (error κ)) m₀)
      (bfvEncodedEnsemble d q t (fun κ => bfvPolyLaw (secret κ))
        (fun κ => bfvPolyLaw (error κ)) m₁) := by
  have h_unif (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
      (hm : ComputableInPolyTime
        (fun κ => bfvScaledMsgCoeffs (q κ) (m κ)) encUnary (encList encNat)) :
      ComputationallyIndistinguishable
        (bfvEncodedEnsemble d q t (fun κ => bfvPolyLaw (secret κ))
          (fun κ => bfvPolyLaw (error κ)) m)
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q) := by
    have hmap := (DecisionModuleLWEWith.encoded hlwe).map
      (f := fun κ word => bfvShiftWord (q κ) (bfvScaledMsgCoeffs (q κ) (m κ)) word)
      (@computableInPolyTime_bfvShiftWord q (fun κ => bfvScaledMsgCoeffs (q κ) (m κ)) hq hm)
    have hL : (fun κ => (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ).map
          (bfvShiftWord (q κ) (bfvScaledMsgCoeffs (q κ) (m κ)))) =
        bfvEncodedEnsemble d q t (fun κ => bfvPolyLaw (secret κ))
          (fun κ => bfvPolyLaw (error κ)) m := funext fun κ => by
      rw [ModuleLWE.realEnsemble, bfvEncodedEnsemble, bfvCiphertextLaw_eq_moduleLWE_map,
        PMF.map_comp, PMF.map_comp]
      exact congrArg (PMF.map · _) (bfvShiftWord_comp_encodeSample (m κ))
    have hR : (fun κ => (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ).map
          (bfvShiftWord (q κ) (bfvScaledMsgCoeffs (q κ) (m κ)))) =
        ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q := funext fun κ => by
      rw [ModuleLWE.uniformEnsemble, PMF.map_comp,
        show (bfvShiftWord (q κ) (bfvScaledMsgCoeffs (q κ) (m κ)) ∘ ModuleLWE.encodeSample) =
          (ModuleLWE.encodeSample ∘ bfvShiftSample (bfvScalePlain (q := q κ) (m κ))) from
          funext fun p => bfvShiftWord_encodeSample (m κ) p,
        ← PMF.map_comp, uniform_map_bfvShiftSample (bfvScalePlain (q := q κ) (m κ))]
    rwa [hL, hR] at hmap
  exact (h_unif m₀ hm₀).trans (h_unif m₁ hm₁).symm

/-- **Asymptotic IND-CPA security of BFV from rank-1 `DecisionModuleLWE`** (uniform secret and
independent polynomial errors). -/
theorem bfv_indcpa_of_moduleLWE (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (noise : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => bfvScaledMsgCoeffs (q κ) (m₀ κ)) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => bfvScaledMsgCoeffs (q κ) (m₁ κ)) encUnary (encList encNat))
    (hlwe : DecisionModuleLWE (fun _ => 1) (fun _ => 1) d q noise) :
    ComputationallyIndistinguishable
      (bfvEncodedEnsemble d q t
        (fun κ => bfvPolyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => bfvPolyLaw (PMF.pi fun _ : Fin 1 => noise κ)) m₀)
      (bfvEncodedEnsemble d q t
        (fun κ => bfvPolyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => bfvPolyLaw (PMF.pi fun _ : Fin 1 => noise κ)) m₁) :=
  bfv_indcpa_of_moduleLWEWith d q t _ _ m₀ m₁ hq hm₀ hm₁
    ((decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp hlwe)

/-! ### Explicit BFV Relinearization Circular Security -/

/-- Distribution of an unscaled BFV KSK encrypting `2^(j * b) • s_in` under secret `s`
(no `t` factor on errors). -/
noncomputable def bfvKSKLaw {d q : ℕ} (ℓ : ℕ) [NeZero q] (b : ℕ)
    (errorLaw : PMF (Negacyclic (ZMod q) d))
    (s s_in : Negacyclic (ZMod q) d) : PMF (RLWEKeySwitchKey d q ℓ) :=
  PMF.pi fun j : Fin ℓ => do
    let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d); let e ← errorLaw
    return (a, a * s + (2 ^ (j.val * b) : ZMod q) • s_in + e)

/-- Joint distribution of an unscaled BFV relinearization key (`s^2 → s`) paired with a BFV
encryption of `m` under the same secret `s`. -/
noncomputable def bfvWithRelinKeyLaw {d q t : ℕ} (ℓ : ℕ) [NeZero q] (b : ℕ)
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m : Negacyclic (ZMod t) d) : PMF (RLWEKeySwitchKey d q ℓ × RLWECt d q) := do
  let s ← secretLaw; let rlk ← bfvKSKLaw ℓ b errorLaw s (s ^ 2)
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d); let e ← errorLaw
  return (rlk, (a, a * s + e + bfvScalePlain (q := q) m))

/-- Hybrid joint distribution with an independent uniform relinearization key. -/
noncomputable def bfvWithUniformRelinKeyLaw {d q t : ℕ} (ℓ : ℕ) [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d)) (m : Negacyclic (ZMod t) d) :
    PMF (RLWEKeySwitchKey d q ℓ × RLWECt d q) := do
  let rlk ← PMF.uniformOfFintype (RLWEKeySwitchKey d q ℓ)
  let ct ← bfvCiphertextLaw secretLaw errorLaw m; return (rlk, ct)

/-- **Four-hop concrete BFV IND-CPA bound with relinearization key**: separates circular-security
advantage (decoupling `rlk(s)` from `s`) from rank-1 `ModuleLWE` advantage. -/
theorem bfv_relin_indcpa_advantage_le {d q t ℓ : ℕ} [NeZero q] (b : ℕ)
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m₀ m₁ : Negacyclic (ZMod t) d)
    (D : RLWEKeySwitchKey d q ℓ × RLWECt d q → ProbComp Bool) :
    let evalD (p : PMF (RLWEKeySwitchKey d q ℓ × RLWECt d q)) : Game :=
      p.bind fun x => ProbComp.eval (D x)
    let realG m := evalD (bfvWithRelinKeyLaw ℓ b
      (bfvPolyLaw secretLaw) (bfvPolyLaw errorLaw) m)
    let unifG m := evalD (bfvWithUniformRelinKeyLaw ℓ
      (bfvPolyLaw secretLaw) (bfvPolyLaw errorLaw) m)
    let D_lwe m A b_vec := do
      let rlk ← ProbComp.uniform (RLWEKeySwitchKey d q ℓ)
      D (rlk, bfvShiftCt (bfvScalePlain (q := q) m) (bfvPairToCtEquiv d q (A, b_vec)))
    Game.advantage (realG m₀) (realG m₁) ≤
      Game.advantage (realG m₀) (unifG m₀) + Game.advantage (realG m₁) (unifG m₁) +
      (ModuleLWE.advantage secretLaw errorLaw (D_lwe m₀) +
       ModuleLWE.advantage secretLaw errorLaw (D_lwe m₁)) := by
  dsimp only
  let secP := bfvPolyLaw secretLaw; let errP := bfvPolyLaw errorLaw
  let evalD (p : PMF (RLWEKeySwitchKey d q ℓ × RLWECt d q)) : Game :=
    p.bind fun x => ProbComp.eval (D x)
  let D_unif (ct : RLWECt d q) : ProbComp Bool := do
    let rlk ← ProbComp.uniform (RLWEKeySwitchKey d q ℓ); D (rlk, ct)
  have hhyb_eq (m : Negacyclic (ZMod t) d) :
      evalD (bfvWithUniformRelinKeyLaw ℓ secP errP m) =
        (bfvCiphertextLaw secP errP m).bind fun ct => ProbComp.eval (D_unif ct) := by
    simp only [evalD, bfvWithUniformRelinKeyLaw, D_unif, pmf_norm, ProbComp.eval_uniform]
    rw [PMF.bind_comm]
  have hmid := bfv_indcpa_advantage_le secretLaw errorLaw m₀ m₁ D_unif
  rw [← hhyb_eq m₀, ← hhyb_eq m₁] at hmid
  have h1 := Game.advantage_triangle (evalD (bfvWithRelinKeyLaw ℓ b secP errP m₀))
    (evalD (bfvWithUniformRelinKeyLaw ℓ secP errP m₀)) (evalD (bfvWithRelinKeyLaw ℓ b secP errP m₁))
  have h2 := Game.advantage_triangle (evalD (bfvWithUniformRelinKeyLaw ℓ secP errP m₀))
    (evalD (bfvWithUniformRelinKeyLaw ℓ secP errP m₁)) (evalD (bfvWithRelinKeyLaw ℓ b secP errP m₁))
  rw [Game.advantage_comm (evalD (bfvWithUniformRelinKeyLaw ℓ secP errP m₁))] at h2
  have hre : ∀ a b c d : ℝ≥0, a + (c + d + b) = a + b + (c + d) := fun _ _ _ _ => by ac_rfl
  simpa only [hre] using h1.trans (add_le_add le_rfl (h2.trans (add_le_add hmid le_rfl)))

/-- Canonical encoding of a BFV key-switching key `ksk : RLWEKeySwitchKey d q ℓ`. -/
@[expose] def encodeBFVKsk {d q ℓ : ℕ} (ksk : RLWEKeySwitchKey d q ℓ) : List Bool :=
  encList encBits (List.ofFn fun j : Fin ℓ => encodeBFVCt (ksk j))
/-- Canonical encoding of `(rlk, sampleWord)`. -/
@[expose] def encodeBFVRelinAndSample {d q ℓ : ℕ} (rlk : RLWEKeySwitchKey d q ℓ)
    (sampleWord : List Bool) : List Bool := encPair encBits encBits (encodeBFVKsk rlk, sampleWord)

/-- Real BFV circular-security ensemble: unscaled `rlk(s)` paired with `(a, a * s + e)`. -/
noncomputable def bfvCircularRealEnsemble (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) (κ : ℕ) : PMF (List Bool) := do
  let s ← secret κ; let sP := Negacyclic.ofCoeffs (s 0)
  let rlk ← bfvKSKLaw (ℓ κ) (b κ) (bfvPolyLaw (error κ)) sP (sP ^ 2)
  let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)))
  let e ← error κ
  return encodeBFVRelinAndSample rlk (ModuleLWE.encodeSample (A, ModuleLWE.sample A s e))

/-- Ideal BFV circular-security ensemble: uniform `rlk` paired with uniform `(a, u)`. -/
noncomputable def bfvCircularIdealEnsemble (d q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ) :
    PMF (List Bool) := do
  let rlk ← PMF.uniformOfFintype (RLWEKeySwitchKey (d κ) (q κ) (ℓ κ))
  let p ← PMF.uniformOfFintype
    (Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) × (Fin 1 → Fin (d κ) → ZMod (q κ)))
  return encodeBFVRelinAndSample rlk (ModuleLWE.encodeSample p)

/-- **Explicit BFV circular-security assumption** for unscaled relinearization keys (`s^2 → s`). -/
def BFVCircularSecure (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) : Prop :=
  ComputationallyIndistinguishable (bfvCircularRealEnsemble d q b ℓ secret error)
    (bfvCircularIdealEnsemble d q ℓ)

/-- Encoded joint ensemble of BFV relinearization key `rlk` and encryption of `m`. -/
noncomputable def bfvRelinEncodedEnsemble (d q t b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (κ : ℕ) : PMF (List Bool) :=
  (bfvWithRelinKeyLaw (ℓ κ) (b κ) (bfvPolyLaw (secret κ))
    (bfvPolyLaw (error κ)) (m κ)).map fun x => encodeBFVRelinAndSample x.1 (encodeBFVCt x.2)

/-- **Asymptotic IND-CPA security with BFV relinearization key**: under `BFVCircularSecure`, the
joint encoded distributions `(rlk, ct(m₀))` and `(rlk, ct(m₁))` are
`ComputationallyIndistinguishable`. -/
theorem bfv_relin_indcpa_of_circularSecure (d q t b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => bfvScaledMsgCoeffs (q κ) (m₀ κ)) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => bfvScaledMsgCoeffs (q κ) (m₁ κ)) encUnary (encList encNat))
    (hcirc : BFVCircularSecure d q b ℓ secret error) :
    ComputationallyIndistinguishable (bfvRelinEncodedEnsemble d q t b ℓ secret error m₀)
      (bfvRelinEncodedEnsemble d q t b ℓ secret error m₁) := by
  have h_unif (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
      (hm : ComputableInPolyTime
        (fun κ => bfvScaledMsgCoeffs (q κ) (m κ)) encUnary (encList encNat)) :
      ComputationallyIndistinguishable (bfvRelinEncodedEnsemble d q t b ℓ secret error m)
        (bfvCircularIdealEnsemble d q ℓ) := by
    let post : ℕ → List Bool → List Bool := fun κ word =>
      let pair := (Decoder.pair Decoder.bits Decoder.bits).decode word
      encPair encBits encBits (pair.1, bfvShiftWord (q κ) (bfvScaledMsgCoeffs (q κ) (m κ)) pair.2)
    have hpost : ComputableInPolyTime (fun p : ℕ × List Bool => post p.1 p.2)
        (encPair encUnary encBits) encBits := by
      open ComputableInPolyTime in
      have hdec := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp
        (snd encUnary encBits)
      exact (((fst _ _).comp hdec).prod ((computableInPolyTime_bfvShiftWord hq hm).comp
        ((fst encUnary encBits).prod ((snd _ _).comp hdec)))).of_enc_eq fun _ => rfl
    have hpost_apply (κ : ℕ) (rlk : RLWEKeySwitchKey (d κ) (q κ) (ℓ κ))
        (p : Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) × (Fin 1 → Fin (d κ) → ZMod (q κ))) :
        post κ (encodeBFVRelinAndSample rlk (ModuleLWE.encodeSample p)) =
          encodeBFVRelinAndSample rlk (ModuleLWE.encodeSample
            (bfvShiftSample (bfvScalePlain (q := q κ) (m κ)) p)) := by
      simp only [post, encodeBFVRelinAndSample, Decoder.decode_enc, bfvShiftWord_encodeSample]
    have hmap := hcirc.map (f := post) hpost
    have hL : (fun κ => (bfvCircularRealEnsemble d q b ℓ secret error κ).map (post κ)) =
        bfvRelinEncodedEnsemble d q t b ℓ secret error m := funext fun κ => by
      unfold bfvCircularRealEnsemble bfvRelinEncodedEnsemble bfvWithRelinKeyLaw
      simp only [pmf_norm]
      refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.bind _) (funext fun rlk => ?_))
      rw [← bfvUniform_map_mat, PMF.bind_map]; dsimp only [Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun A =>
        congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_))
      rw [hpost_apply]
      refine congrArg (encodeBFVRelinAndSample rlk)
        (congrArg ModuleLWE.encodeSample (congrArg (bfvPairToCtEquiv (d κ) (q κ)).symm ?_))
      simp only [bfvShiftCt, bfvPairToCtEquiv_apply, bfvOfCoeffs_sample_one]
    have hR : (fun κ => (bfvCircularIdealEnsemble d q ℓ κ).map (post κ)) =
        bfvCircularIdealEnsemble d q ℓ := funext fun κ => by
      unfold bfvCircularIdealEnsemble; simp only [pmf_norm]
      refine congrArg (PMF.bind _) (funext fun rlk => ?_)
      conv_rhs => rw [← uniform_map_bfvShiftSample (bfvScalePlain (q := q κ) (m κ)), PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun p => congrArg PMF.pure (hpost_apply κ rlk p))
    rwa [hL, hR] at hmap
  exact (h_unif m₀ hm₀).trans (h_unif m₁ hm₁).symm

end BFVAsymptoticINDCPA

/-! ## Section 5: Concrete Non-Vacuity Witnesses (`r_t = 0` and `r_t ≠ 0`) -/

/-- Concrete ternary secret `s ∈ Negacyclic ℤ 4` (`‖s‖_∞ ≤ 1`) shared by both BFV witnesses. -/
@[expose] def bfvWitnessS : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
/-- First concrete binary plaintext `m₁ ∈ Negacyclic (ZMod 2) 4`. -/
@[expose] def bfvWitnessM₁ : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![1, 1, 0, 1]
/-- Second concrete binary plaintext `m₂ ∈ Negacyclic (ZMod 2) 4`. -/
@[expose] def bfvWitnessM₂ : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![1, 0, 1, 1]
/-- First concrete ternary plaintext `m₁' ∈ Negacyclic (ZMod 3) 4` (`r_t = 2` witness). -/
@[expose] def bfvWitnessM₁Mod3 : Negacyclic (ZMod 3) 4 := Negacyclic.ofCoeffs ![2, 1, 2, 0]
/-- Second concrete ternary plaintext `m₂' ∈ Negacyclic (ZMod 3) 4` (triggers mod-3 wrap). -/
@[expose] def bfvWitnessM₂Mod3 : Negacyclic (ZMod 3) 4 := Negacyclic.ofCoeffs ![2, 2, 1, 2]
/-- First concrete ciphertext mask at `q = 2048`. -/
@[expose] def bfvWitnessA₁ : Negacyclic (ZMod 2048) 4 := Negacyclic.ofCoeffs ![31, 145, 509, 887]
/-- Second concrete ciphertext mask at `q = 2048`. -/
@[expose] def bfvWitnessA₂ : Negacyclic (ZMod 2048) 4 := Negacyclic.ofCoeffs ![73, 412, 19, 603]
/-- First concrete encryption error polynomial (`‖v₁‖_∞ ≤ 1`). -/
@[expose] def bfvWitnessV₁ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 0]
/-- Second concrete encryption error polynomial (`‖v₂‖_∞ ≤ 1`). -/
@[expose] def bfvWitnessV₂ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![0, -1, 1, 0]
/-- Concrete base-`2^2` relinearization masks for `q = 2048` (`ℓ = 6`, `2048 ≤ 4096`). -/
@[expose] def bfvWitnessRlkA : Fin 6 → Negacyclic (ZMod 2048) 4 :=
  ![Negacyclic.ofCoeffs ![11, 23, 37, 53], Negacyclic.ofCoeffs ![71, 89, 101, 131],
    Negacyclic.ofCoeffs ![157, 193, 211, 241], Negacyclic.ofCoeffs ![277, 307, 331, 359],
    Negacyclic.ofCoeffs ![401, 439, 463, 503], Negacyclic.ofCoeffs ![547, 577, 607, 641]]
/-- Concrete nonzero KSK error polynomials (`‖e‖_∞ ≤ 1`) for the unscaled BFV relin key. -/
@[expose] def bfvWitnessERlk : Fin 6 → Negacyclic ℤ 4 :=
  ![Negacyclic.ofCoeffs ![1, 0, -1, 0], Negacyclic.ofCoeffs ![0, 1, 0, -1],
    Negacyclic.ofCoeffs ![-1, 0, 1, 0], Negacyclic.ofCoeffs ![0, -1, 1, 0],
    Negacyclic.ofCoeffs ![1, -1, 0, 1], Negacyclic.ofCoeffs ![-1, 1, 0, -1]]
/-- Concrete unscaled BFV relinearization key (`s^2 → s`) at `d = 4, q = 2048, b = 2, ℓ = 6`
(plaintext-modulus independent: works identically for both `t = 2` and `t = 3`!). -/
@[expose] def bfvWitnessRlk : RLWEKeySwitchKey 4 2048 6 := fun j =>
  let s_q : Negacyclic (ZMod 2048) 4 := castPoly bfvWitnessS
  (bfvWitnessRlkA j, bfvWitnessRlkA j * s_q + (2 ^ (j.val * 2) : ZMod 2048) • (s_q ^ 2) +
    castPoly (bfvWitnessERlk j))

private theorem bfvWitness_eval_ok {t B_add : ℕ} [NeZero t] {B_mul : ℝ}
    (m₁ m₂ : Negacyclic (ZMod t) 4)
    (hf1 : 2 * (t * 1 + bfvRem 2048 t * (t - 1)) < 2048)
    (hadd_b : 1 + 1 + bfvRem 2048 t ≤ B_add)
    (hadd_dec : 2 * (t * (1 + 1 + bfvRem 2048 t) + bfvRem 2048 t * (t - 1)) < 2048)
    (hmul_lt : bfvTensorNoiseBound 4 t 2048 1 1 1 + ((6 * 4 * 4 * 1 : ℕ) : ℝ) < B_mul)
    (hmul_dec : 2 * ((t : ℝ) * (bfvTensorNoiseBound 4 t 2048 1 1 1 +
      ((6 * 4 * 4 * 1 : ℕ) : ℝ)) + (bfvRem 2048 t : ℝ) * ((t - 1 : ℕ) : ℝ)) < (2048 : ℝ)) :
    let s_q : Negacyclic (ZMod 2048) 4 := castPoly bfvWitnessS
    let ct₁ := bfvEncrypt t s_q bfvWitnessA₁ bfvWitnessV₁ m₁
    let ct₂ := bfvEncrypt t s_q bfvWitnessA₂ bfvWitnessV₂ m₂
    let ct_mul := bfvMul t 2 6 bfvWitnessRlk ct₁ ct₂
    (bfvDecrypt t s_q ct₁ = m₁ ∧ bfvDecrypt t s_q ct₂ = m₂) ∧
    (bfvDecrypt t s_q (bfvAdd ct₁ ct₂) = m₁ + m₂ ∧
      ∃ v_add : Negacyclic ℤ 4,
        rlwePhase s_q (bfvAdd ct₁ ct₂) =
          castPoly ((bfvDelta 2048 t : ℤ) • bfvPlainLift (m₁ + m₂) + v_add) ∧
        ∀ i : Fin 4, |v_add.coeffs i| ≤ B_add) ∧
    (bfvDecrypt t s_q ct_mul = m₁ * m₂ ∧
      ∃ v_mul : Negacyclic ℤ 4,
        rlwePhase s_q ct_mul =
          castPoly ((bfvDelta 2048 t : ℤ) • bfvPlainLift (m₁ * m₂) + v_mul) ∧
        ∀ i : Fin 4, |(v_mul.coeffs i : ℝ)| < B_mul) := by
  dsimp only
  set s_q : Negacyclic (ZMod 2048) 4 := castPoly bfvWitnessS
  set ct₁ := bfvEncrypt t s_q bfvWitnessA₁ bfvWitnessV₁ m₁
  set ct₂ := bfvEncrypt t s_q bfvWitnessA₂ bfvWitnessV₂ m₂
  have hs : ∀ i : Fin 4, |bfvWitnessS.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hv₁ : ∀ i : Fin 4, |bfvWitnessV₁.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hv₂ : ∀ i : Fin 4, |bfvWitnessV₂.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have he : ∀ (j : Fin 6) (i : Fin 4), |(bfvWitnessERlk j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  have hrlk : IsBFVKSK 2 s_q (s_q ^ 2) bfvWitnessRlk bfvWitnessERlk :=
    fun j => by simp only [rlwePhase, bfvWitnessRlk, s_q]; abel
  have hph₁ := rlwePhase_bfvEncrypt t s_q bfvWitnessA₁ bfvWitnessV₁ m₁
  have hph₂ := rlwePhase_bfvEncrypt t s_q bfvWitnessA₂ bfvWitnessV₂ m₂
  obtain ⟨hadd_ph, hadd_bd⟩ := bfvAdd_phase_and_noise_le s_q ct₁ ct₂ m₁ m₂ _ _ hph₁ hph₂ hv₁ hv₂
  obtain ⟨_, _, v_mul, _, hmul_ph, hmul_bd⟩ := bfvMul_phase_and_noise_le (t := t) 2 6 4 1 1 1 1
    (by decide) (by decide) bfvWitnessS hs bfvWitnessRlk bfvWitnessERlk hrlk he ct₁ ct₂ m₁ m₂
    bfvWitnessV₁ bfvWitnessV₂ hph₁ hph₂ hv₁ hv₂ (by decide) (by decide)
  refine ⟨⟨bfvDecrypt_bfvEncrypt s_q _ _ _ hv₁ hf1, bfvDecrypt_bfvEncrypt s_q _ _ _ hv₂ hf1⟩,
    ⟨bfvAdd_correct s_q ct₁ ct₂ _ _ _ _ hph₁ hph₂ hv₁ hv₂ hadd_dec,
      ⟨_, hadd_ph, fun i => (hadd_bd i).trans (Int.ofNat_le.mpr hadd_b)⟩⟩,
    ⟨bfvMul_correct (t := t) 2 6 4 1 1 1 1 (by decide) (by decide) bfvWitnessS hs bfvWitnessRlk
        bfvWitnessERlk hrlk he ct₁ ct₂ _ _ _ _ hph₁ hph₂ hv₁ hv₂ (by decide) (by decide) hmul_dec,
      ⟨v_mul, hmul_ph, fun i => lt_of_le_of_lt (hmul_bd i) hmul_lt⟩⟩⟩

/-- **Primary non-vacuity witness** at `d = 4, t = 2, q = 2048` (`Δ = 1024, r_t = 0`, `2 ∣ 2048`,
`2048 ≤ 2^(6 * 2)`), verifying `bfvDecrypt_correct`, `bfvAdd`, and `bfvTensorMul` + `bfvRelin`
exact decryption on `m₁ * m₂` with closed-form `‖v_mul‖_∞ < 163`. -/
theorem witness_bfv_d4_t2_q2048 :
    let s_q : Negacyclic (ZMod 2048) 4 := castPoly bfvWitnessS
    let ct₁ := bfvEncrypt 2 s_q bfvWitnessA₁ bfvWitnessV₁ bfvWitnessM₁
    let ct₂ := bfvEncrypt 2 s_q bfvWitnessA₂ bfvWitnessV₂ bfvWitnessM₂
    let ct_mul := bfvMul 2 2 6 bfvWitnessRlk ct₁ ct₂
    (bfvDelta 2048 2 = 1024 ∧ bfvRem 2048 2 = 0 ∧ 2 ∣ 2048) ∧
    (bfvDecrypt 2 s_q ct₁ = bfvWitnessM₁ ∧ bfvDecrypt 2 s_q ct₂ = bfvWitnessM₂) ∧
    (bfvDecrypt 2 s_q (bfvAdd ct₁ ct₂) = bfvWitnessM₁ + bfvWitnessM₂ ∧
      ∃ v_add : Negacyclic ℤ 4,
        rlwePhase s_q (bfvAdd ct₁ ct₂) =
          castPoly ((bfvDelta 2048 2 : ℤ) • bfvPlainLift (bfvWitnessM₁ + bfvWitnessM₂) + v_add) ∧
        ∀ i : Fin 4, |v_add.coeffs i| ≤ 2) ∧
    (bfvDecrypt 2 s_q ct_mul = bfvWitnessM₁ * bfvWitnessM₂ ∧
      ∃ v_mul : Negacyclic ℤ 4,
        rlwePhase s_q ct_mul =
          castPoly ((bfvDelta 2048 2 : ℤ) • bfvPlainLift (bfvWitnessM₁ * bfvWitnessM₂) + v_mul) ∧
        ∀ i : Fin 4, |(v_mul.coeffs i : ℝ)| < 163) :=
  ⟨⟨by decide, by decide, by decide⟩,
    bfvWitness_eval_ok bfvWitnessM₁ bfvWitnessM₂ (by decide) (by decide) (by decide)
      (by unfold bfvTensorNoiseBound bfvRem; norm_num)
      (by unfold bfvTensorNoiseBound bfvRem; norm_num)⟩

/-- **Nonzero-remainder non-vacuity witness** at `d = 4, t = 3, q = 2048` (`Δ = 682, r_t = 2 ≠ 0`),
reusing the exact same unscaled relinearization key `bfvWitnessRlk`, verifying `bfvDecrypt_correct`,
`bfvAdd` wrap-around noise (`≤ 1 + 1 + 2 = 4`), and `bfvMul` exact decryption on `m₁' * m₂'` with
closed-form `‖v_mul‖_∞ < 323` and `2 * (3 * 323 + 2 * 2) = 1946 < 2048`. -/
theorem witness_bfv_d4_t3_q2048_nonzero_rem :
    let s_q : Negacyclic (ZMod 2048) 4 := castPoly bfvWitnessS
    let ct₁ := bfvEncrypt 3 s_q bfvWitnessA₁ bfvWitnessV₁ bfvWitnessM₁Mod3
    let ct₂ := bfvEncrypt 3 s_q bfvWitnessA₂ bfvWitnessV₂ bfvWitnessM₂Mod3
    let ct_mul := bfvMul 3 2 6 bfvWitnessRlk ct₁ ct₂
    (bfvDelta 2048 3 = 682 ∧ bfvRem 2048 3 = 2 ∧ ¬ 3 ∣ 2048) ∧
    (bfvDecrypt 3 s_q ct₁ = bfvWitnessM₁Mod3 ∧ bfvDecrypt 3 s_q ct₂ = bfvWitnessM₂Mod3) ∧
    (bfvDecrypt 3 s_q (bfvAdd ct₁ ct₂) = bfvWitnessM₁Mod3 + bfvWitnessM₂Mod3 ∧
      ∃ v_add : Negacyclic ℤ 4,
        rlwePhase s_q (bfvAdd ct₁ ct₂) =
          castPoly ((bfvDelta 2048 3 : ℤ) •
            bfvPlainLift (bfvWitnessM₁Mod3 + bfvWitnessM₂Mod3) + v_add) ∧
        ∀ i : Fin 4, |v_add.coeffs i| ≤ 4) ∧
    (bfvDecrypt 3 s_q ct_mul = bfvWitnessM₁Mod3 * bfvWitnessM₂Mod3 ∧
      ∃ v_mul : Negacyclic ℤ 4,
        rlwePhase s_q ct_mul =
          castPoly ((bfvDelta 2048 3 : ℤ) •
            bfvPlainLift (bfvWitnessM₁Mod3 * bfvWitnessM₂Mod3) + v_mul) ∧
        ∀ i : Fin 4, |(v_mul.coeffs i : ℝ)| < 323) :=
  ⟨⟨by decide, by decide, by decide⟩,
    bfvWitness_eval_ok bfvWitnessM₁Mod3 bfvWitnessM₂Mod3 (by decide) (by decide) (by decide)
      (by unfold bfvTensorNoiseBound bfvRem; norm_num)
      (by unfold bfvTensorNoiseBound bfvRem; norm_num)⟩

end PaperLib.InformationTheory.Cryptography.RingLWE
