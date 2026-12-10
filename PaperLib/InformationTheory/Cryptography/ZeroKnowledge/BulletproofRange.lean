/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.PedersenCommitment
public import PaperLib.InformationTheory.Cryptography.ZeroKnowledge.BulletproofRange.IPA

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Bulletproofs Range Proofs (Bünz et al., IEEE S&P 2018, §4)

This module formalizes the logarithmic-size zero-knowledge range proof of Bulletproofs (Bünz,
Bootle, Boneh, Poelstra, Wuille, and Maxwell, IEEE S&P 2018, Section 4), built on top of the
multi-round inner-product argument in
`PaperLib.InformationTheory.Cryptography.ZeroKnowledge.BulletproofRange.IPA`, proved under
standard Lean axioms.

## Main results

- `PaperLib.InformationTheory.Cryptography.ZeroKnowledge.bulletproof_range_iff_three_eqs` and
  `PaperLib.InformationTheory.Cryptography.ZeroKnowledge.bulletproof_val_lt_iff_three_eqs`:
  exact equivalence between `v ∈ [0, 2 ^ n)` (guarded by `2 ^ n < q` to preclude wraparound)
  and the three bit-vector equations.
- `PaperLib.InformationTheory.Cryptography.ZeroKnowledge.bulletproof_range_poly_identity`:
  constant-term identity `t₀ = z² * v + δ(y, z)` for `l(X), r(X), t(X) = l(X) ⬝ᵥ r(X)`.
- `PaperLib.InformationTheory.Cryptography.ZeroKnowledge.bulletproofRange_complete`:
  completeness for `n = 2 ^ k` with compressed proof size `2 * k + 9` elements.
- `PaperLib.InformationTheory.Cryptography.ZeroKnowledge.bulletproofRange_specialSound` and
  `PaperLib.InformationTheory.Cryptography.ZeroKnowledge.bulletproofRange_compressed_specialSound`:
  special soundness over `n` distinct `y`, `3` distinct nonzero `z`, and `3` distinct `x`
  challenges (and end-to-end from `4 ^ k`-ary `IPATree`s).
- `PaperLib.InformationTheory.Cryptography.ZeroKnowledge.bulletproofRange_specialHVZK` and
  `PaperLib.InformationTheory.Cryptography.ZeroKnowledge.pedersenRange_specialHVZK`: exact
  `PMF` equality between the real range-proof transcript distribution and the zero-knowledge
  simulator given only the commitment `V` and public challenges.
- `PaperLib.InformationTheory.Cryptography.ZeroKnowledge.pedersenRange_extract_dl`: exact
  discrete-logarithm recovery from a Pedersen binding relation in any `PrimeOrderGroupFamily`.

## References

- B. Bünz, J. Bootle, D. Boneh, A. Poelstra, P. Wuille, and G. Maxwell, *Bulletproofs: Short
  Proofs for Confidential Transactions and More*, 2018 IEEE Symposium on Security and Privacy
  (SP), pp. 315–334, doi:10.1109/SP.2018.00020, OpenAlex:W2883748642.
- J. Bootle, A. Cerulli, P. Chaidos, J. Groth, and C. Petit, *Efficient Zero-Knowledge Arguments
  for Arithmetic Circuits in the Discrete Log Setting*, EUROCRYPT 2016, LNCS 9666, pp. 327–357,
  doi:10.1007/978-3-662-49896-5_12, OpenAlex:W2473389213.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ZeroKnowledge

open Finset Matrix Cslib.Probability

/-! ### Section 1: Bulletproofs §4 Range Encoding and Polynomial Identity -/

section RangeEncoding

variable {q : ℕ}

private lemma sum_two_pow_add_one (n : ℕ) : (∑ i : Fin n, 2 ^ i.1) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pow_succ, mul_two]
    omega

private lemma binary_decomp_eq {n v : ℕ} (hv : v < 2 ^ n) :
    ∑ i : Fin n, ((v / 2 ^ i.1) % 2) * 2 ^ i.1 = v := by
  induction n generalizing v with
  | zero => simp at hv; simp [hv]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have hv2 : v / 2 < 2 ^ m := by
      rw [pow_succ, mul_comm] at hv
      omega
    have hstep : ∑ i : Fin m, (v / 2 ^ (i.1 + 1) % 2) * 2 ^ (i.1 + 1) =
        2 * ∑ i : Fin m, ((v / 2) / 2 ^ i.1 % 2) * 2 ^ i.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', Nat.div_div_eq_div_mul]
      ring
    rw [hstep, ih hv2]
    omega

/-- **Bulletproofs §4 bit-decomposition equivalence** (Bünz+ '18, §4.1): a field element `v`
represents an integer in `[0, 2 ^ n)` if and only if there exist `aL, aR : Fin n → ZMod q`
satisfying the three Bulletproofs range equations. -/
theorem bulletproof_range_iff_three_eqs [Fact q.Prime] {n : ℕ} (v : ZMod q) :
    (∃ v_nat : ℕ, v_nat < 2 ^ n ∧ (v_nat : ZMod q) = v) ↔
      ∃ aL aR : Fin n → ZMod q,
        aL ⬝ᵥ twoPowVec n = v ∧
        (∀ i, aL i * aR i = 0) ∧
        (∀ i, aL i - 1 - aR i = 0) := by
  constructor
  · rintro ⟨v_nat, hv_lt, rfl⟩
    let aL : Fin n → ZMod q := fun i => (((v_nat / 2 ^ i.1) % 2 : ℕ) : ZMod q)
    let aR : Fin n → ZMod q := fun i => aL i - 1
    refine ⟨aL, aR, ?_, ?_, fun i => by simp [aR]⟩
    · have hnat := binary_decomp_eq hv_lt
      have hcast := congrArg (Nat.cast (R := ZMod q)) hnat
      simpa [dotProduct, aL, twoPowVec, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using hcast
    · intro i
      have hmod : (v_nat / 2 ^ i.1) % 2 = 0 ∨ (v_nat / 2 ^ i.1) % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · simp [aL, aR, h0]
      · simp [aL, aR, h1]
  · rintro ⟨aL, aR, hdot, hmul, hsub⟩
    have hbit : ∀ i : Fin n, aL i = 0 ∨ aL i = 1 := fun i => by
      have haR : aR i = aL i - 1 := by linear_combination -(hsub i)
      have h0 : aL i * (aL i - 1) = 0 := by rw [← haR]; exact hmul i
      rcases mul_eq_zero.mp h0 with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    let b : Fin n → ℕ := fun i => if aL i = 0 then 0 else 1
    refine ⟨∑ i : Fin n, b i * 2 ^ i.1, ?_, ?_⟩
    · have hle : ∑ i : Fin n, b i * 2 ^ i.1 ≤ ∑ i : Fin n, 2 ^ i.1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        dsimp [b]; split_ifs <;> simp
      have hsum := sum_two_pow_add_one n
      omega
    · rw [← hdot]
      simp only [dotProduct, twoPowVec, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hbit i with h0 | h1
      · simp [b, h0]
      · simp [b, h1]

/-- **No-wraparound range equivalence** under the guard `2 ^ n < q`: the canonical
representative `v.val` lies in `[0, 2 ^ n)` if and only if the three range equations hold. -/
theorem bulletproof_val_lt_iff_three_eqs [Fact q.Prime] {n : ℕ} (h2n : 2 ^ n < q) (v : ZMod q) :
    v.val < 2 ^ n ↔
      ∃ aL aR : Fin n → ZMod q,
        aL ⬝ᵥ twoPowVec n = v ∧
        (∀ i, aL i * aR i = 0) ∧
        (∀ i, aL i - 1 - aR i = 0) := by
  rw [← bulletproof_range_iff_three_eqs]
  constructor
  · intro hv
    exact ⟨v.val, hv, ZMod.natCast_zmod_val v⟩
  · rintro ⟨v_nat, hv_lt, rfl⟩
    rw [ZMod.val_natCast_of_lt (hv_lt.trans h2n)]
    exact hv_lt

/-- Public verifier offset `δ(y, z) = (z - z²) ⟨1ⁿ, yⁿ⟩ - z³ ⟨1ⁿ, 2ⁿ⟩` (Bünz+ '18, eq. (39)). -/
@[expose] def bulletproofDelta (n : ℕ) (y z : ZMod q) : ZMod q :=
  (z - z ^ 2) * (oneVec n ⬝ᵥ powVec n y) - z ^ 3 * (oneVec n ⬝ᵥ twoPowVec n)

/-- Left range-proof vector polynomial `l(x) = (aL - z · 1ⁿ) + x · sL`. -/
@[expose] def bulletproofL {n : ℕ} (aL sL : Fin n → ZMod q) (z x : ZMod q) :
    Fin n → ZMod q :=
  fun i => (aL i - z) + x * sL i

/-- Right range-proof vector polynomial `r(x) = yⁿ ∘ (aR + z · 1ⁿ + x · sR) + z² · 2ⁿ`. -/
@[expose] def bulletproofR {n : ℕ} (aR sR : Fin n → ZMod q) (y z x : ZMod q) :
    Fin n → ZMod q :=
  fun i => y ^ i.1 * (aR i + z + x * sR i) + z ^ 2 * (2 : ZMod q) ^ i.1

/-- Constant term `t₀` of `t(X) = ⟨l(X), r(X)⟩`. -/
@[expose] def bulletproofT0 {n : ℕ} (aL aR : Fin n → ZMod q) (y z : ZMod q) : ZMod q :=
  bulletproofL aL 0 z 0 ⬝ᵥ bulletproofR aR 0 y z 0

/-- Linear coefficient `t₁` of `t(X) = ⟨l(X), r(X)⟩`. -/
@[expose] def bulletproofT1 {n : ℕ} (aL aR sL sR : Fin n → ZMod q) (y z : ZMod q) : ZMod q :=
  (fun i => aL i - z) ⬝ᵥ (fun i => y ^ i.1 * sR i) +
    sL ⬝ᵥ (fun i => y ^ i.1 * (aR i + z) + z ^ 2 * (2 : ZMod q) ^ i.1)

/-- Quadratic coefficient `t₂` of `t(X) = ⟨l(X), r(X)⟩`. -/
@[expose] def bulletproofT2 {n : ℕ} (sL sR : Fin n → ZMod q) (y : ZMod q) : ZMod q :=
  sL ⬝ᵥ (fun i => y ^ i.1 * sR i)

/-- Exact evaluation identity `⟨l(x), r(x)⟩ = t₀ + t₁ · x + t₂ · x²`. -/
theorem bulletproof_t_eval_eq {n : ℕ} (aL aR sL sR : Fin n → ZMod q) (y z x : ZMod q) :
    bulletproofL aL sL z x ⬝ᵥ bulletproofR aR sR y z x =
      bulletproofT0 aL aR y z + bulletproofT1 aL aR sL sR y z * x +
        bulletproofT2 sL sR y * x ^ 2 := by
  simp only [dotProduct, bulletproofL, bulletproofR, bulletproofT0, bulletproofT1, bulletproofT2,
    Pi.zero_apply, mul_zero, add_zero, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Exact algebraic expansion of `t₀ - δ(y, z)` as a degree-`2` polynomial in `z`. -/
theorem bulletproofT0_sub_delta {n : ℕ} (aL aR : Fin n → ZMod q) (y z : ZMod q) :
    bulletproofT0 aL aR y z - bulletproofDelta n y z =
      (∑ i : Fin n, y ^ i.1 * (aL i * aR i)) +
        z * (∑ i : Fin n, y ^ i.1 * (aL i - 1 - aR i)) +
        z ^ 2 * (aL ⬝ᵥ twoPowVec n) := by
  simp only [bulletproofT0, bulletproofL, bulletproofR, bulletproofDelta, dotProduct, oneVec,
    powVec, twoPowVec, Pi.zero_apply, mul_zero, add_zero, one_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Bulletproofs §4 polynomial constant-term identity** (Bünz+ '18, §4.1): whenever `(aL, aR)`
satisfies the three range equations for `v`, `t₀ = z² * v + δ(y, z)`. -/
theorem bulletproof_range_poly_identity {n : ℕ} (aL aR : Fin n → ZMod q) (v y z : ZMod q)
    (hdot : aL ⬝ᵥ twoPowVec n = v)
    (hmul : ∀ i, aL i * aR i = 0)
    (hsub : ∀ i, aL i - 1 - aR i = 0) :
    bulletproofT0 aL aR y z = z ^ 2 * v + bulletproofDelta n y z := by
  have h := bulletproofT0_sub_delta aL aR y z
  simp only [hmul, hsub, mul_zero, Finset.sum_const_zero, zero_add, hdot] at h
  linear_combination h

end RangeEncoding

/-! ### Section 4: Bulletproofs §4 Range Proof Protocol and Completeness -/

section RangeProtocol

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Public generator tuple `(g, h, gVec, hVec, u)` for a `2 ^ k`-bit Bulletproofs range proof. -/
structure BulletproofRangeParams (q : ℕ) (G : Type*) (k : ℕ) where
  /-- Value-commitment message generator `g`. -/
  gVal : G
  /-- Value-commitment blinding generator `h`. -/
  hVal : G
  /-- Left vector-commitment generators `gVec`. -/
  gVec : Fin (2 ^ k) → G
  /-- Right vector-commitment generators `hVec`. -/
  hVec : Fin (2 ^ k) → G
  /-- Inner-product argument generator `u`. -/
  u : G

/-- Prover randomness tuple `(α, ρ, sL, sR, τ₁, τ₂)` for a `2 ^ k`-bit range proof. -/
abbrev RangeRandTuple (q k : ℕ) :=
  ZMod q × ZMod q × (Fin (2 ^ k) → ZMod q) × (Fin (2 ^ k) → ZMod q) × ZMod q × ZMod q

/-- Public verifier challenges `(y, z, x, w, xIPA)` for a `2 ^ k`-bit range proof. -/
structure BulletproofRangeChallenges (q : ℕ) (k : ℕ) where
  /-- Nonzero challenge `y ∈ ℤ_qˣ` weighting bit constraints. -/
  y : (ZMod q)ˣ
  /-- Challenge `z ∈ ℤ_q` combining the three range equations. -/
  z : ZMod q
  /-- Nonzero polynomial evaluation challenge `x ∈ ℤ_qˣ`. -/
  x : (ZMod q)ˣ
  /-- Nonzero IPA generator-scaling challenge `w ∈ ℤ_qˣ` (Bünz+ '18, §4.2). -/
  w : (ZMod q)ˣ
  /-- `k` nonzero halving challenges for the inner-product argument. -/
  xIPA : Fin k → (ZMod q)ˣ

/-- Compressed Bulletproofs §4.2 range proof (`2 * k + 9` group and field elements total). -/
structure BulletproofRangeProof (q : ℕ) (G : Type*) (k : ℕ) where
  /-- Commitment to bit vectors `(aL, aR)` with blinding `α`. -/
  A : G
  /-- Commitment to blinding vectors `(sL, sR)` with blinding `ρ`. -/
  S : G
  /-- Commitment to linear polynomial coefficient `t₁` with blinding `τ₁`. -/
  T1 : G
  /-- Commitment to quadratic polynomial coefficient `t₂` with blinding `τ₂`. -/
  T2 : G
  /-- Blinding opening `τₓ = τ₂ x² + τ₁ x + z² γ`. -/
  τx : ZMod q
  /-- Vector-commitment blinding opening `μ = α + ρ x`. -/
  μ : ZMod q
  /-- Claimed polynomial evaluation `t̂ = ⟨l(x), r(x)⟩`. -/
  tHat : ZMod q
  /-- Logarithmic-size `k`-round inner-product proof for `⟨l(x), r(x)⟩ = t̂`. -/
  ipa : IPAProof q G k

/-- Communication complexity of a compressed range proof: `4 + 3 + (2 * k + 2) = 2 * k + 9`. -/
@[expose] def BulletproofRangeProof.size {k : ℕ} (pf : BulletproofRangeProof q G k) : ℕ :=
  4 + 3 + pf.ipa.size

omit [AddCommGroup G] [Module (ZMod q) G] in
theorem BulletproofRangeProof.size_eq {k : ℕ} (pf : BulletproofRangeProof q G k) :
    pf.size = 2 * k + 9 := by
  simp [BulletproofRangeProof.size, IPAProof.size]; omega

/-- Verifier's derived vector commitment `P_vec` in Bulletproofs §4.2 (eq. (66)). -/
@[expose] def bulletproofPvec {k : ℕ} (pp : BulletproofRangeParams q G k)
    (A S : G) (μ : ZMod q) (y : (ZMod q)ˣ) (z x : ZMod q) : G :=
  let h' := scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec
  A + x • S + msm ((-z) • oneVec (q := q) (2 ^ k)) pp.gVec +
    msm (fun i => z * (y : ZMod q) ^ i.1 + z ^ 2 * (2 : ZMod q) ^ i.1) h' - μ • pp.hVal

/-- Honest `P_vec` equals the Pedersen vector commitment to `(l(x), r(x))` under `(gVec, h')`. -/
theorem bulletproofPvec_honest {k : ℕ} (pp : BulletproofRangeParams q G k)
    (aL aR sL sR : Fin (2 ^ k) → ZMod q) (α ρ : ZMod q)
    (y : (ZMod q)ˣ) (z x : ZMod q) :
    let h' := scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec
    let A := msm aL pp.gVec + msm aR pp.hVec + α • pp.hVal
    let S := msm sL pp.gVec + msm sR pp.hVec + ρ • pp.hVal
    bulletproofPvec pp A S (α + ρ * x) y z x =
      msm (bulletproofL aL sL z x) pp.gVec + msm (bulletproofR aR sR y z x) h' := by
  intro h' A S
  have hL : msm (bulletproofL aL sL z x) pp.gVec =
      msm aL pp.gVec + x • msm sL pp.gVec + msm ((-z) • oneVec (q := q) (2 ^ k)) pp.gVec := by
    rw [← msm_smul_left, ← msm_add_left, ← msm_add_left]
    congr 1; funext i; simp [bulletproofL, oneVec]; ring
  have hR : msm (bulletproofR aR sR y z x) h' =
      msm aR pp.hVec + x • msm sR pp.hVec +
        msm (fun i => z * (y : ZMod q) ^ i.1 + z ^ 2 * (2 : ZMod q) ^ i.1) h' := by
    rw [← msm_scaleGen_inv y aR pp.hVec, ← msm_scaleGen_inv y sR pp.hVec, ← msm_smul_left,
      ← msm_add_left, ← msm_add_left]
    congr 1; funext i; simp [bulletproofR]; ring
  simp only [bulletproofPvec, A, S, hL, hR, smul_add, add_smul, smul_smul, mul_comm ρ x]
  abel

/-- Honest Bulletproofs §4.2 range-proof prover. -/
@[expose] def bulletproofRangeProve {k : ℕ} (pp : BulletproofRangeParams q G k)
    (aL aR : Fin (2 ^ k) → ZMod q) (γ : ZMod q) (rand : RangeRandTuple q k)
    (ch : BulletproofRangeChallenges q k) : BulletproofRangeProof q G k :=
  let (α, ρ, sL, sR, τ1, τ2) := rand
  let A := msm aL pp.gVec + msm aR pp.hVec + α • pp.hVal
  let S := msm sL pp.gVec + msm sR pp.hVec + ρ • pp.hVal
  let t1 := bulletproofT1 aL aR sL sR (ch.y : ZMod q) ch.z
  let t2 := bulletproofT2 sL sR (ch.y : ZMod q)
  let T1 := t1 • pp.gVal + τ1 • pp.hVal
  let T2 := t2 • pp.gVal + τ2 • pp.hVal
  let l := bulletproofL aL sL ch.z (ch.x : ZMod q)
  let r := bulletproofR aR sR (ch.y : ZMod q) ch.z (ch.x : ZMod q)
  let tHat := l ⬝ᵥ r
  let τx := τ2 * (ch.x : ZMod q) ^ 2 + τ1 * (ch.x : ZMod q) + ch.z ^ 2 * γ
  let μ := α + ρ * (ch.x : ZMod q)
  let h' := scaleGen (((ch.y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec
  let ipa := ipaProve pp.gVec h' ((ch.w : ZMod q) • pp.u) l r ch.xIPA
  ⟨A, S, T1, T2, τx, μ, tHat, ipa⟩

/-- Bulletproofs §4.2 range-proof verifier (polynomial commitment check + IPA check). -/
@[expose] def bulletproofRangeVerify {k : ℕ} (pp : BulletproofRangeParams q G k)
    (V : G) (ch : BulletproofRangeChallenges q k) (pf : BulletproofRangeProof q G k) : Prop :=
  pf.tHat • pp.gVal + pf.τx • pp.hVal =
    ch.z ^ 2 • V + bulletproofDelta (2 ^ k) (ch.y : ZMod q) ch.z • pp.gVal +
      (ch.x : ZMod q) • pf.T1 + (ch.x : ZMod q) ^ 2 • pf.T2 ∧
  ipaVerify pp.gVec (scaleGen (((ch.y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec)
    ((ch.w : ZMod q) • pp.u)
    (bulletproofPvec pp pf.A pf.S pf.μ ch.y ch.z (ch.x : ZMod q) +
      ((ch.w : ZMod q) * pf.tHat) • pp.u)
    ch.xIPA pf.ipa

/-- Completeness of the Bulletproofs §4.2 range proof from any valid bit vectors `(aL, aR)`. -/
theorem bulletproofRange_complete_of_three_eqs [Fact q.Prime] {k : ℕ}
    (pp : BulletproofRangeParams q G k) (v γ : ZMod q) (aL aR : Fin (2 ^ k) → ZMod q)
    (hdot : aL ⬝ᵥ twoPowVec (2 ^ k) = v)
    (hmul : ∀ i, aL i * aR i = 0)
    (hsub : ∀ i, aL i - 1 - aR i = 0)
    (rand : RangeRandTuple q k) (ch : BulletproofRangeChallenges q k) :
    bulletproofRangeVerify pp (v • pp.gVal + γ • pp.hVal) ch
      (bulletproofRangeProve pp aL aR γ rand ch) := by
  rcases rand with ⟨α, ρ, sL, sR, τ1, τ2⟩
  refine ⟨?_, ?_⟩
  · simp only [bulletproofRangeProve]
    rw [bulletproof_t_eval_eq, bulletproof_range_poly_identity aL aR v _ _ hdot hmul hsub]
    simp only [add_smul, smul_add, smul_smul,
      mul_comm (bulletproofT1 aL aR sL sR (ch.y : ZMod q) ch.z) (ch.x : ZMod q),
      mul_comm (bulletproofT2 sL sR (ch.y : ZMod q)) ((ch.x : ZMod q) ^ 2),
      mul_comm τ1 (ch.x : ZMod q), mul_comm τ2 ((ch.x : ZMod q) ^ 2)]
    abel
  · simp only [bulletproofRangeProve]
    rw [bulletproofPvec_honest]
    have hP : msm (bulletproofL aL sL ch.z (ch.x : ZMod q)) pp.gVec +
        msm (bulletproofR aR sR (ch.y : ZMod q) ch.z (ch.x : ZMod q))
          (scaleGen (((ch.y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec) +
        ((ch.w : ZMod q) *
          (bulletproofL aL sL ch.z (ch.x : ZMod q) ⬝ᵥ
            bulletproofR aR sR (ch.y : ZMod q) ch.z (ch.x : ZMod q))) • pp.u =
        ipaCommit pp.gVec (scaleGen (((ch.y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec)
          ((ch.w : ZMod q) • pp.u) (bulletproofL aL sL ch.z (ch.x : ZMod q))
          (bulletproofR aR sR (ch.y : ZMod q) ch.z (ch.x : ZMod q)) := by
      simp only [ipaCommit, smul_smul, mul_comm (ch.w : ZMod q)]
    rw [hP]
    exact ipa_complete _ _ _ _ _ _

/-- **Bulletproofs §4.2 range-proof completeness** (Bünz+ '18, Theorem 2): for every
`v_nat < 2 ^ (2 ^ k)`, blinding `γ`, randomness `rand`, and challenges `ch`, there exist bit
vectors `(aL, aR)` whose compressed proof of size `2 * k + 9` verifies. -/
theorem bulletproofRange_complete [Fact q.Prime] {k : ℕ}
    (pp : BulletproofRangeParams q G k) {v_nat : ℕ} (hv : v_nat < 2 ^ (2 ^ k)) (γ : ZMod q)
    (rand : RangeRandTuple q k) (ch : BulletproofRangeChallenges q k) :
    ∃ pf : BulletproofRangeProof q G k,
      pf.size = 2 * k + 9 ∧
      bulletproofRangeVerify pp ((v_nat : ZMod q) • pp.gVal + γ • pp.hVal) ch pf := by
  obtain ⟨aL, aR, hdot, hmul, hsub⟩ :=
    (bulletproof_range_iff_three_eqs (q := q) (n := 2 ^ k) (v_nat : ZMod q)).mp ⟨v_nat, hv, rfl⟩
  exact ⟨bulletproofRangeProve pp aL aR γ rand ch, BulletproofRangeProof.size_eq _,
    bulletproofRange_complete_of_three_eqs pp (v_nat : ZMod q) γ aL aR hdot hmul hsub rand ch⟩

end RangeProtocol

/-! ### Section 5: Bulletproofs §4 Special Soundness -/

section RangeSoundness

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- A nontrivial discrete-logarithm relation between the Pedersen value generators `(g, h)`. -/
@[expose] def HasPedersenDLRelation (q : ℕ) {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (gVal hVal : G) : Prop :=
  ∃ c₁ c₂ : ZMod q, c₁ • gVal + c₂ • hVal = 0 ∧ (c₁ ≠ 0 ∨ c₂ ≠ 0)

/-- Existence of a nontrivial DL relation among either the vector generators `(gVec, hVec, hVal)`
or the value-commitment generators `(gVal, hVal)`. -/
@[expose] def HasRangeDLRelation (q : ℕ) {k : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (pp : BulletproofRangeParams q G k) : Prop :=
  HasDLRelation q pp.gVec pp.hVec pp.hVal ∨ HasPedersenDLRelation q pp.gVal pp.hVal

/-- Extracted un-compressed range-proof opening at challenge `(y, z, x)` satisfying both the
vector-commitment equation and the polynomial-commitment equation. -/
@[expose] def RangeOpeningValid {k : ℕ} (pp : BulletproofRangeParams q G k)
    (V A S T1 T2 : G) (y : (ZMod q)ˣ) (z x : ZMod q)
    (l r : Fin (2 ^ k) → ZMod q) (τx μ tHat : ZMod q) : Prop :=
  l ⬝ᵥ r = tHat ∧
  msm l pp.gVec + msm r (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec) =
    bulletproofPvec pp A S μ y z x ∧
  tHat • pp.gVal + τx • pp.hVal =
    z ^ 2 • V + bulletproofDelta (2 ^ k) (y : ZMod q) z • pp.gVal + x • T1 + x ^ 2 • T2

/-- Extract vector openings of `A` and `S` from two distinct `x`-challenges at fixed `(y, z)`. -/
private lemma range_extract_AS_of_two_x [Fact q.Prime] {k : ℕ}
    (pp : BulletproofRangeParams q G k) (A S : G) (y : (ZMod q)ˣ) (z x₀ x₁ : ZMod q)
    (hx : x₀ ≠ x₁) (l₀ r₀ l₁ r₁ : Fin (2 ^ k) → ZMod q) (μ₀ μ₁ : ZMod q)
    (h0 : msm l₀ pp.gVec + msm r₀ (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec) =
      bulletproofPvec pp A S μ₀ y z x₀)
    (h1 : msm l₁ pp.gVec + msm r₁ (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec) =
      bulletproofPvec pp A S μ₁ y z x₁) :
    ∃ aL aR sL sR : Fin (2 ^ k) → ZMod q, ∃ α ρ : ZMod q,
      A = msm aL pp.gVec + msm aR pp.hVec + α • pp.hVal ∧
      S = msm sL pp.gVec + msm sR pp.hVec + ρ • pp.hVal := by
  let invD := (x₁ - x₀)⁻¹
  have hD : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  let sL : Fin (2 ^ k) → ZMod q := invD • (l₁ - l₀)
  let sR : Fin (2 ^ k) → ZMod q :=
    fun i => invD * ((y⁻¹ : (ZMod q)ˣ) : ZMod q) ^ i.1 * (r₁ i - r₀ i)
  let ρ := invD * (μ₁ - μ₀)
  let aL : Fin (2 ^ k) → ZMod q := fun i => l₀ i + z - x₀ * sL i
  let aR : Fin (2 ^ k) → ZMod q := fun i =>
    ((y⁻¹ : (ZMod q)ˣ) : ZMod q) ^ i.1 * (r₀ i - z ^ 2 * (2 : ZMod q) ^ i.1) - z - x₀ * sR i
  let α := μ₀ - x₀ * ρ
  have hS : S = msm sL pp.gVec + msm sR pp.hVec + ρ • pp.hVal := by
    have hdiff : (x₁ - x₀) • S =
        msm (l₁ - l₀) pp.gVec +
          msm (r₁ - r₀) (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec) +
          (μ₁ - μ₀) • pp.hVal := by
      have hsub := congrArg₂ (· - ·) h1 h0
      simp only [bulletproofPvec] at hsub
      have hsub' : msm (l₁ - l₀) pp.gVec +
          msm (r₁ - r₀) (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec) =
          (x₁ - x₀) • S - (μ₁ - μ₀) • pp.hVal := by
        rw [msm_sub_left, msm_sub_left, sub_smul, sub_smul]
        calc (msm l₁ pp.gVec - msm l₀ pp.gVec) +
              (msm r₁ (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec) -
                msm r₀ (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec))
            = (msm l₁ pp.gVec + msm r₁ (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec)) -
              (msm l₀ pp.gVec + msm r₀ (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec)) := by abel
          _ = _ := by rw [hsub]; abel
      exact eq_add_of_sub_eq hsub'.symm
    have hscale := congrArg (invD • ·) hdiff
    rw [smul_smul, inv_mul_cancel₀ hD, one_smul] at hscale
    rw [hscale]
    simp only [smul_add, smul_smul, ← msm_smul_left, msm_scaleGen]
    congr 2; congr 1; funext i
    simp only [sR, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hA : A = msm aL pp.gVec + msm aR pp.hVec + α • pp.hVal := by
    have hA0 : A = msm l₀ pp.gVec +
        msm r₀ (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec) + μ₀ • pp.hVal -
        x₀ • S - msm ((-z) • oneVec (q := q) (2 ^ k)) pp.gVec -
        msm (fun i => z * (y : ZMod q) ^ i.1 + z ^ 2 * (2 : ZMod q) ^ i.1)
          (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec) := by
      simp only [bulletproofPvec] at h0
      rw [h0]; abel
    rw [hA0, hS]
    have hg : msm aL pp.gVec =
        msm l₀ pp.gVec - x₀ • msm sL pp.gVec - msm ((-z) • oneVec (q := q) (2 ^ k)) pp.gVec := by
      rw [← msm_smul_left, ← msm_sub_left, ← msm_sub_left]
      congr 1; funext i; simp [aL, oneVec]; ring
    have hh : msm aR pp.hVec =
        msm r₀ (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec) - x₀ • msm sR pp.hVec -
          msm (fun i => z * (y : ZMod q) ^ i.1 + z ^ 2 * (2 : ZMod q) ^ i.1)
            (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec) := by
      rw [msm_scaleGen, msm_scaleGen, ← msm_smul_left, ← msm_sub_left, ← msm_sub_left]
      congr 1; funext i
      have hy1 : (y : ZMod q) ^ i.1 * ((y⁻¹ : (ZMod q)ˣ) : ZMod q) ^ i.1 = 1 := by
        rw [← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow]
      simp only [aR, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination z * hy1
    rw [hg, hh]
    simp only [α, smul_add, sub_smul, smul_smul]; abel
  exact ⟨aL, aR, sL, sR, α, ρ, hA, hS⟩

/-- From fixed openings of `A, S` and three distinct `x`-challenges at `(y, z)`, either
extract a vector DL relation or show `z² • V = (t₀ - δ(y, z)) • gVal + τ₀ • hVal`. -/
private lemma range_extract_t0_of_three_x [Fact q.Prime] {k : ℕ}
    (pp : BulletproofRangeParams q G k) (V A S T1 T2 : G)
    (aL aR sL sR : Fin (2 ^ k) → ZMod q) (α ρ : ZMod q)
    (hA : A = msm aL pp.gVec + msm aR pp.hVec + α • pp.hVal)
    (hS : S = msm sL pp.gVec + msm sR pp.hVec + ρ • pp.hVal)
    (y : (ZMod q)ˣ) (z : ZMod q) (x : Fin 3 → ZMod q) (hx : Function.Injective x)
    (l r : Fin 3 → Fin (2 ^ k) → ZMod q) (τx μ tHat : Fin 3 → ZMod q)
    (hval : ∀ m : Fin 3,
      RangeOpeningValid pp V A S T1 T2 y z (x m) (l m) (r m) (τx m) (μ m) (tHat m)) :
    (∃ τ₀ : ZMod q,
      z ^ 2 • V = (bulletproofT0 aL aR (y : ZMod q) z -
        bulletproofDelta (2 ^ k) (y : ZMod q) z) • pp.gVal + τ₀ • pp.hVal) ∨
      HasDLRelation q pp.gVec pp.hVec pp.hVal := by
  have hmatch : (∀ m : Fin 3, l m = bulletproofL aL sL z (x m) ∧
      r m = bulletproofR aR sR (y : ZMod q) z (x m)) ∨
      HasDLRelation q pp.gVec pp.hVec pp.hVal := by
    by_cases hall : ∀ m : Fin 3, l m = bulletproofL aL sL z (x m) ∧
        r m = bulletproofR aR sR (y : ZMod q) z (x m)
    · exact Or.inl hall
    · push Not at hall
      rcases hall with ⟨m, hm⟩
      right
      let l' := bulletproofL aL sL z (x m)
      let r' := bulletproofR aR sR (y : ZMod q) z (x m)
      let μ' := α + ρ * x m
      have hhon : msm l' pp.gVec +
          msm r' (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec) =
          bulletproofPvec pp A S μ' y z (x m) := by
        rw [hA, hS]; exact (bulletproofPvec_honest pp aL aR sL sR α ρ y z (x m)).symm
      let dL := l m - l'
      let dR : Fin (2 ^ k) → ZMod q :=
        fun i => (r m i - r' i) * ((y⁻¹ : (ZMod q)ˣ) : ZMod q) ^ i.1
      let dH := μ m - μ'
      refine ⟨dL, dR, dH, ?_, ?_⟩
      · have hsub := congrArg₂ (· - ·) (hval m).2.1 hhon
        simp only [bulletproofPvec] at hsub
        have hR : msm dR pp.hVec =
            msm (r m) (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec) -
              msm r' (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec) := by
          rw [msm_scaleGen, msm_scaleGen, ← msm_sub_left]
          congr 1; funext i; simp only [dR, Pi.sub_apply]; ring
        rw [msm_sub_left, hR, sub_smul]
        calc (msm (l m) pp.gVec - msm l' pp.gVec) +
              (msm (r m) (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec) -
                msm r' (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec)) +
              (μ m • pp.hVal - μ' • pp.hVal)
            = ((msm (l m) pp.gVec +
                  msm (r m) (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec)) -
                (msm l' pp.gVec +
                  msm r' (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec))) +
              (μ m • pp.hVal - μ' • pp.hVal) := by abel
          _ = 0 := by rw [hsub]; abel
      · by_cases hl : dL ≠ 0
        · exact Or.inl hl
        · push Not at hl
          have hlEq : l m = l' := sub_eq_zero.mp hl
          have hrNe : r m ≠ r' := hm hlEq
          right; left
          intro hr0; apply hrNe; funext i
          have hi := congrFun hr0 i
          simp only [dR, Pi.zero_apply] at hi
          exact sub_eq_zero.mp
            ((mul_eq_zero.mp hi).resolve_right (pow_ne_zero i.1 (y⁻¹ : (ZMod q)ˣ).ne_zero))
  rcases hmatch with hlr | hdl
  · left
    have h01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hx h; omega)
    have h02 : x 0 - x 2 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hx h; omega)
    have h12 : x 1 - x 2 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hx h; omega)
    have h10 : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hx h; omega)
    have h20 : x 2 - x 0 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hx h; omega)
    have h21 : x 2 - x 1 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hx h; omega)
    let lam : Fin 3 → ZMod q := fun m =>
      match m with
      | ⟨0, _⟩ => x 1 * x 2 / ((x 0 - x 1) * (x 0 - x 2))
      | ⟨1, _⟩ => x 0 * x 2 / ((x 1 - x 0) * (x 1 - x 2))
      | ⟨2, _⟩ => x 0 * x 1 / ((x 2 - x 0) * (x 2 - x 1))
    have hsum0 : ∑ m : Fin 3, lam m = 1 := by
      rw [Fin.sum_univ_three]; dsimp only [lam]; field_simp [h01, h02, h12, h10, h20, h21]; ring
    have hsum1 : ∑ m : Fin 3, lam m * x m = 0 := by
      rw [Fin.sum_univ_three]; dsimp only [lam]; field_simp [h01, h02, h12, h10, h20, h21]; ring
    have hsum2 : ∑ m : Fin 3, lam m * x m ^ 2 = 0 := by
      rw [Fin.sum_univ_three]; dsimp only [lam]; field_simp [h01, h02, h12, h10, h20, h21]; ring
    have htHat_sum : ∑ m : Fin 3, lam m * tHat m = bulletproofT0 aL aR (y : ZMod q) z := by
      have hterm : ∀ m : Fin 3, lam m * tHat m =
          lam m * bulletproofT0 aL aR (y : ZMod q) z +
            (lam m * x m) * bulletproofT1 aL aR sL sR (y : ZMod q) z +
            (lam m * x m ^ 2) * bulletproofT2 sL sR (y : ZMod q) := fun m => by
        rw [← (hval m).1, (hlr m).1, (hlr m).2, bulletproof_t_eval_eq]; ring
      simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum0, hsum1, hsum2, one_mul,
        zero_mul, add_zero]
    refine ⟨∑ m : Fin 3, lam m * τx m, ?_⟩
    have hcomb : ∑ m : Fin 3, lam m • (tHat m • pp.gVal + τx m • pp.hVal) =
        ∑ m : Fin 3, lam m • (z ^ 2 • V +
          bulletproofDelta (2 ^ k) (y : ZMod q) z • pp.gVal +
          x m • T1 + x m ^ 2 • T2) :=
      Finset.sum_congr rfl fun m _ => congrArg (lam m • ·) (hval m).2.2
    simp only [smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_mul,
      hsum0, hsum1, hsum2, htHat_sum, zero_smul, add_zero, one_mul] at hcomb
    rw [sub_smul]
    have hcomb' : bulletproofT0 aL aR (y : ZMod q) z • pp.gVal +
        (∑ m : Fin 3, lam m * τx m) • pp.hVal =
        z ^ 2 • V + bulletproofDelta (2 ^ k) (y : ZMod q) z • pp.gVal := hcomb
    calc z ^ 2 • V
        = (z ^ 2 • V + bulletproofDelta (2 ^ k) (y : ZMod q) z • pp.gVal) -
            bulletproofDelta (2 ^ k) (y : ZMod q) z • pp.gVal := by abel
      _ = (bulletproofT0 aL aR (y : ZMod q) z • pp.gVal +
            (∑ m : Fin 3, lam m * τx m) • pp.hVal) -
            bulletproofDelta (2 ^ k) (y : ZMod q) z • pp.gVal := by rw [← hcomb']
      _ = _ := by abel
  · exact Or.inr hdl

/-- From three distinct nonzero `z`-challenges at fixed `y`, either extract a Pedersen DL
relation or extract an opening `(v, γ)` of `V` and the two `y`-weighted bit-equation sums. -/
private lemma range_extract_z_poly [Fact q.Prime] {k : ℕ}
    (pp : BulletproofRangeParams q G k) (V : G) (aL aR : Fin (2 ^ k) → ZMod q)
    (y : (ZMod q)ˣ) (z : Fin 3 → (ZMod q)ˣ) (hz : Function.Injective z)
    (τ₀ : Fin 3 → ZMod q)
    (hV : ∀ j : Fin 3,
      (z j : ZMod q) ^ 2 • V =
        (bulletproofT0 aL aR (y : ZMod q) (z j : ZMod q) -
          bulletproofDelta (2 ^ k) (y : ZMod q) (z j : ZMod q)) • pp.gVal +
          τ₀ j • pp.hVal) :
    (∃ v γ : ZMod q, V = v • pp.gVal + γ • pp.hVal ∧
      aL ⬝ᵥ twoPowVec (2 ^ k) = v ∧
      (∑ i : Fin (2 ^ k), (y : ZMod q) ^ i.1 * (aL i * aR i)) = 0 ∧
      (∑ i : Fin (2 ^ k), (y : ZMod q) ^ i.1 * (aL i - 1 - aR i)) = 0) ∨
      HasPedersenDLRelation q pp.gVal pp.hVal := by
  let K0 := ∑ i : Fin (2 ^ k), (y : ZMod q) ^ i.1 * (aL i * aR i)
  let K1 := ∑ i : Fin (2 ^ k), (y : ZMod q) ^ i.1 * (aL i - 1 - aR i)
  let K2 := aL ⬝ᵥ twoPowVec (2 ^ k)
  let v_of : Fin 3 → ZMod q := fun j =>
    ((z j : ZMod q) ^ 2)⁻¹ * (K0 + (z j : ZMod q) * K1 + (z j : ZMod q) ^ 2 * K2)
  let γ_of : Fin 3 → ZMod q := fun j => ((z j : ZMod q) ^ 2)⁻¹ * τ₀ j
  have hopen : ∀ j : Fin 3, V = v_of j • pp.gVal + γ_of j • pp.hVal := fun j => by
    have h := congrArg (((z j : ZMod q) ^ 2)⁻¹ • ·) (hV j)
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 (z j).ne_zero), one_smul,
      bulletproofT0_sub_delta] at h
    simpa only [v_of, γ_of, K0, K1, K2, smul_add, smul_smul] using h
  by_cases hsame : ∀ j : Fin 3, v_of j = v_of 0 ∧ γ_of j = γ_of 0
  · left
    let v0 := v_of 0
    let c : Fin 3 → ZMod q := fun d =>
      match d with | ⟨0, _⟩ => K0 | ⟨1, _⟩ => K1 | ⟨2, _⟩ => K2 - v0
    have hvan : ∀ j : Fin 3, ∑ d : Fin 3, (z j : ZMod q) ^ d.1 * c d = 0 := fun j => by
      have hvj : ((z j : ZMod q) ^ 2)⁻¹ * (K0 + (z j : ZMod q) * K1 + (z j : ZMod q) ^ 2 * K2) =
          v0 := (hsame j).1
      have hmul := congrArg ((z j : ZMod q) ^ 2 * ·) hvj
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (z j).ne_zero), one_mul] at hmul
      rw [Fin.sum_univ_three]
      change (z j : ZMod q) ^ 0 * K0 + (z j : ZMod q) ^ 1 * K1 +
        (z j : ZMod q) ^ 2 * (K2 - v0) = 0
      linear_combination hmul
    have hz_val : Function.Injective (fun j : Fin 3 => (z j : ZMod q)) :=
      fun i j h => hz (Units.ext h)
    have h0 := coeff_eq_zero_of_sum_pow_eq_zero c (fun j => (z j : ZMod q)) hz_val hvan
    exact ⟨v0, γ_of 0, hopen 0, sub_eq_zero.mp (h0 2), h0 0, h0 1⟩
  · push Not at hsame
    rcases hsame with ⟨j, hj⟩
    right
    refine ⟨v_of j - v_of 0, γ_of j - γ_of 0, ?_, ?_⟩
    · have hsub := congrArg₂ (· - ·) (hopen j) (hopen 0)
      rw [sub_self] at hsub
      rw [sub_smul, sub_smul]
      calc (v_of j • pp.gVal - v_of 0 • pp.gVal) + (γ_of j • pp.hVal - γ_of 0 • pp.hVal)
          = (v_of j • pp.gVal + γ_of j • pp.hVal) - (v_of 0 • pp.gVal + γ_of 0 • pp.hVal) := by
            abel
        _ = 0 := hsub.symm
    · by_cases hv : v_of j - v_of 0 ≠ 0
      · exact Or.inl hv
      · push Not at hv
        exact Or.inr (sub_ne_zero.mpr (hj (sub_eq_zero.mp hv)))

/-- **Bulletproofs §4 range-proof special soundness** (Bünz+ '18, Theorem 2): from accepting
extracted `(l, r, τx, μ, tHat)` transcripts over `2 ^ k` distinct nonzero `y`, `3` distinct
nonzero `z`, and `3` distinct `x` challenges, extracts either an in-range opening
`(v_nat < 2 ^ (2 ^ k), γ)` of `V` or a nontrivial discrete-logarithm relation. -/
theorem bulletproofRange_specialSound [Fact q.Prime] {k : ℕ}
    (pp : BulletproofRangeParams q G k) (V A S : G)
    (y : Fin (2 ^ k) → (ZMod q)ˣ) (hy : Function.Injective y)
    (z : Fin (2 ^ k) → Fin 3 → (ZMod q)ˣ) (hz : ∀ j, Function.Injective (z j))
    (x : Fin (2 ^ k) → Fin 3 → Fin 3 → ZMod q) (hx : ∀ j m, Function.Injective (x j m))
    (T1 T2 : Fin (2 ^ k) → Fin 3 → G)
    (l r : Fin (2 ^ k) → Fin 3 → Fin 3 → Fin (2 ^ k) → ZMod q)
    (τx μ tHat : Fin (2 ^ k) → Fin 3 → Fin 3 → ZMod q)
    (hacc : ∀ j m s,
      RangeOpeningValid pp V A S (T1 j m) (T2 j m) (y j) (z j m : ZMod q) (x j m s)
        (l j m s) (r j m s) (τx j m s) (μ j m s) (tHat j m s)) :
    (∃ v_nat : ℕ, v_nat < 2 ^ (2 ^ k) ∧ ∃ γ : ZMod q,
      V = (v_nat : ZMod q) • pp.gVal + γ • pp.hVal) ∨
      HasRangeDLRelation q pp := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  let j0 : Fin (2 ^ k) := ⟨0, hpos⟩
  have hx01 : x j0 0 0 ≠ x j0 0 1 := fun h => by have := hx j0 0 h; omega
  obtain ⟨aL, aR, sL, sR, α, ρ, hA, hS⟩ :=
    range_extract_AS_of_two_x pp A S (y j0) (z j0 0 : ZMod q) (x j0 0 0) (x j0 0 1) hx01
      (l j0 0 0) (r j0 0 0) (l j0 0 1) (r j0 0 1) (μ j0 0 0) (μ j0 0 1)
      (hacc j0 0 0).2.1 (hacc j0 0 1).2.1
  by_cases hdl : HasRangeDLRelation q pp
  · exact Or.inr hdl
  · left
    have hnoVec : ¬ HasDLRelation q pp.gVec pp.hVec pp.hVal := fun h => hdl (Or.inl h)
    have hnoPed : ¬ HasPedersenDLRelation q pp.gVal pp.hVal := fun h => hdl (Or.inr h)
    have ht0 : ∀ j m, ∃ τ₀ : ZMod q,
        (z j m : ZMod q) ^ 2 • V =
          (bulletproofT0 aL aR (y j : ZMod q) (z j m : ZMod q) -
            bulletproofDelta (2 ^ k) (y j : ZMod q) (z j m : ZMod q)) • pp.gVal +
            τ₀ • pp.hVal := fun j m =>
      (range_extract_t0_of_three_x pp V A S (T1 j m) (T2 j m) aL aR sL sR α ρ hA hS
        (y j) (z j m : ZMod q) (x j m) (hx j m) (l j m) (r j m) (τx j m) (μ j m) (tHat j m)
        (hacc j m)).resolve_right hnoVec
    choose τ₀ hτ₀ using ht0
    have hy_all : ∀ j : Fin (2 ^ k), ∃ v γ : ZMod q, V = v • pp.gVal + γ • pp.hVal ∧
        aL ⬝ᵥ twoPowVec (2 ^ k) = v ∧
        (∑ i : Fin (2 ^ k), (y j : ZMod q) ^ i.1 * (aL i * aR i)) = 0 ∧
        (∑ i : Fin (2 ^ k), (y j : ZMod q) ^ i.1 * (aL i - 1 - aR i)) = 0 := fun j =>
      (range_extract_z_poly pp V aL aR (y j) (z j) (hz j) (τ₀ j) (hτ₀ j)).resolve_right hnoPed
    have hy_val : Function.Injective (fun j : Fin (2 ^ k) => (y j : ZMod q)) :=
      fun i j h => hy (Units.ext h)
    have hmul : ∀ i : Fin (2 ^ k), aL i * aR i = 0 :=
      coeff_eq_zero_of_sum_pow_eq_zero (fun i => aL i * aR i) (fun j => (y j : ZMod q)) hy_val
        fun j => (hy_all j).choose_spec.choose_spec.2.2.1
    have hsub : ∀ i : Fin (2 ^ k), aL i - 1 - aR i = 0 :=
      coeff_eq_zero_of_sum_pow_eq_zero (fun i => aL i - 1 - aR i) (fun j => (y j : ZMod q)) hy_val
        fun j => (hy_all j).choose_spec.choose_spec.2.2.2
    obtain ⟨v, γ, hV, hdot, _, _⟩ := hy_all j0
    obtain ⟨v_nat, hv_lt, hv_eq⟩ :=
      (bulletproof_range_iff_three_eqs (q := q) (n := 2 ^ k) v).mpr ⟨aL, aR, hdot, hmul, hsub⟩
    exact ⟨v_nat, hv_lt, γ, hv_eq ▸ hV⟩

/-- **End-to-end compressed Bulletproofs §4.2 special soundness**: composes `ipa_treeExtract_sound`,
`ipa_extract_split_u`, and `bulletproofRange_specialSound` from `4 ^ k`-ary accepting `IPATree`s
to extract either an in-range opening of `V` or a nontrivial DL relation. -/
theorem bulletproofRange_compressed_specialSound [Fact q.Prime] {k : ℕ}
    (pp : BulletproofRangeParams q G k) (V A S : G)
    (y : Fin (2 ^ k) → (ZMod q)ˣ) (hy : Function.Injective y)
    (z : Fin (2 ^ k) → Fin 3 → (ZMod q)ˣ) (hz : ∀ j, Function.Injective (z j))
    (x : Fin (2 ^ k) → Fin 3 → Fin 3 → ZMod q) (hx : ∀ j m, Function.Injective (x j m))
    (T1 T2 : Fin (2 ^ k) → Fin 3 → G)
    (τx μ tHat : Fin (2 ^ k) → Fin 3 → Fin 3 → ZMod q)
    (hpoly : ∀ j m s,
      tHat j m s • pp.gVal + τx j m s • pp.hVal =
        (z j m : ZMod q) ^ 2 • V +
          bulletproofDelta (2 ^ k) (y j : ZMod q) (z j m : ZMod q) • pp.gVal +
          x j m s • T1 j m + x j m s ^ 2 • T2 j m)
    (w : Fin 2 → (ZMod q)ˣ) (hw : w 0 ≠ w 1)
    (trees : Fin (2 ^ k) → Fin 3 → Fin 3 → Fin 2 → IPATree q G k)
    (htree : ∀ j m s b,
      (trees j m s b).Accepts pp.gVec
        (scaleGen (((y j)⁻¹ : (ZMod q)ˣ).val) pp.hVec) ((w b : ZMod q) • pp.u)
        (bulletproofPvec pp A S (μ j m s) (y j) (z j m : ZMod q) (x j m s) +
          ((w b : ZMod q) * tHat j m s) • pp.u)) :
    (∃ v_nat : ℕ, v_nat < 2 ^ (2 ^ k) ∧ ∃ γ : ZMod q,
      V = (v_nat : ZMod q) • pp.gVal + γ • pp.hVal) ∨
      HasRangeDLRelation q pp ∨ HasDLRelation q pp.gVec pp.hVec pp.u := by
  by_cases hdl : HasDLRelation q pp.gVec pp.hVec pp.u
  · exact Or.inr (Or.inr hdl)
  · have hleaf : ∀ j m s, ∃ l r : Fin (2 ^ k) → ZMod q,
        RangeOpeningValid pp V A S (T1 j m) (T2 j m) (y j) (z j m : ZMod q) (x j m s)
          l r (τx j m s) (μ j m s) (tHat j m s) := fun j m s => by
      have hscale_dl : ∀ b : Fin 2,
          ¬ HasDLRelation q pp.gVec (scaleGen (((y j)⁻¹ : (ZMod q)ˣ).val) pp.hVec)
              ((w b : ZMod q) • pp.u) := fun b ⟨α, β, γ, heq, hne⟩ => by
        apply hdl
        refine ⟨α, fun i => β i * ((y j)⁻¹ : (ZMod q)ˣ).val ^ i.1, γ * (w b : ZMod q), ?_, ?_⟩
        · simpa only [msm_scaleGen, smul_smul] using heq
        · rcases hne with hα | hβ | hγ
          · exact Or.inl hα
          · right; left; intro h0; apply hβ; funext i
            have hi := congrFun h0 i
            exact (mul_eq_zero.mp hi).resolve_right (pow_ne_zero i.1 ((y j)⁻¹ : (ZMod q)ˣ).ne_zero)
          · exact Or.inr (Or.inr (mul_ne_zero hγ (w b).ne_zero))
      obtain ⟨l0, r0, h0⟩ :=
        (ipa_treeExtract_sound _ _ _ _ (trees j m s 0) (htree j m s 0)).resolve_right (hscale_dl 0)
      obtain ⟨l1, r1, h1⟩ :=
        (ipa_treeExtract_sound _ _ _ _ (trees j m s 1) (htree j m s 1)).resolve_right (hscale_dl 1)
      obtain ⟨hdot, hpvec⟩ := (ipa_extract_split_u pp.gVec pp.hVec pp.u
        (bulletproofPvec pp A S (μ j m s) (y j) (z j m : ZMod q) (x j m s))
        (y j) (tHat j m s) (w 0) (w 1) hw l0 r0 l1 r1 h0 h1).resolve_right hdl
      exact ⟨l0, r0, hdot, hpvec, hpoly j m s⟩
    choose l r hlr using hleaf
    rcases bulletproofRange_specialSound pp V A S y hy z hz x hx T1 T2 l r τx μ tHat hlr with
      hwit | hr
    · exact Or.inl hwit
    · exact Or.inr (Or.inl hr)

end RangeSoundness

/-! ### Section 6: Bulletproofs §4 Special HVZK (`PMF` Equality) and Pedersen Bridge -/

section RangeHVZK

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Distribution of honest Bulletproofs §4.2 range-proof transcripts under uniform prover
randomness `(α, ρ, sL, sR, τ₁, τ₂)`. -/
noncomputable def bulletproofRangeRealPMF [NeZero q] {k : ℕ}
    (pp : BulletproofRangeParams q G k) (aL aR : Fin (2 ^ k) → ZMod q) (γ : ZMod q)
    (ch : BulletproofRangeChallenges q k) : PMF (BulletproofRangeProof q G k) :=
  (Cslib.Probability.PMF.uniformOfFintype (RangeRandTuple q k)).map
    (fun rand => bulletproofRangeProve pp aL aR γ rand ch)

/-- Deterministic transcript constructor for the Bulletproofs §4.2 HVZK simulator given ONLY
the commitment `V`, public challenges `ch`, and uniform simulator coins
`(τx, μ, l, r, sExp, t2Exp)`. -/
@[expose] def bulletproofRangeSimOfRand {k : ℕ} (pp : BulletproofRangeParams q G k)
    (V : G) (ch : BulletproofRangeChallenges q k) (simRand : RangeRandTuple q k) :
    BulletproofRangeProof q G k :=
  let (τx, μ, l, r, sExp, t2Exp) := simRand
  let h' := scaleGen (((ch.y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec
  let S := sExp • pp.hVal
  let T2 := t2Exp • pp.hVal
  let tHat := l ⬝ᵥ r
  let A := msm l pp.gVec + msm r h' + μ • pp.hVal - (ch.x : ZMod q) • S -
    msm ((-ch.z) • oneVec (q := q) (2 ^ k)) pp.gVec -
    msm (fun i => ch.z * (ch.y : ZMod q) ^ i.1 + ch.z ^ 2 * (2 : ZMod q) ^ i.1) h'
  let T1 := ((ch.x⁻¹ : (ZMod q)ˣ) : ZMod q) •
    (tHat • pp.gVal + τx • pp.hVal - ch.z ^ 2 • V -
      bulletproofDelta (2 ^ k) (ch.y : ZMod q) ch.z • pp.gVal - (ch.x : ZMod q) ^ 2 • T2)
  let ipa := ipaProve pp.gVec h' ((ch.w : ZMod q) • pp.u) l r ch.xIPA
  ⟨A, S, T1, T2, τx, μ, tHat, ipa⟩

/-- Distribution of the Bulletproofs §4.2 HVZK simulator (independent of `v`, `γ`, `aL`, `aR`). -/
noncomputable def bulletproofRangeSimPMF [NeZero q] {k : ℕ}
    (pp : BulletproofRangeParams q G k) (V : G) (ch : BulletproofRangeChallenges q k) :
    PMF (BulletproofRangeProof q G k) :=
  (Cslib.Probability.PMF.uniformOfFintype (RangeRandTuple q k)).map
    (bulletproofRangeSimOfRand pp V ch)

/-- **Perfect Special Honest-Verifier Zero-Knowledge of Bulletproofs §4.2** (Bünz+ '18,
Theorem 2): whenever `c ↦ c • hVal` is bijective (every prime-order cyclic group with
`hVal ≠ 0`), the honest range-proof transcript distribution equals the simulator distribution
exactly as `PMF`s, leaking zero information about `(v, γ)`. -/
theorem bulletproofRange_specialHVZK [NeZero q] [Fact q.Prime] {k : ℕ}
    (pp : BulletproofRangeParams q G k) (v γ : ZMod q) (aL aR : Fin (2 ^ k) → ZMod q)
    (hdot : aL ⬝ᵥ twoPowVec (2 ^ k) = v)
    (hmul : ∀ i, aL i * aR i = 0)
    (hsub : ∀ i, aL i - 1 - aR i = 0)
    (hGen : Function.Bijective fun c : ZMod q => c • pp.hVal)
    (ch : BulletproofRangeChallenges q k) :
    bulletproofRangeRealPMF pp aL aR γ ch =
      bulletproofRangeSimPMF pp (v • pp.gVal + γ • pp.hVal) ch := by
  let logH : G ≃ ZMod q := (Equiv.ofBijective _ hGen).symm
  have hlog : ∀ X : G, logH X • pp.hVal = X := fun X =>
    (Equiv.ofBijective _ hGen).apply_symm_apply X
  have hx1 : (ch.x : ZMod q) * ((ch.x⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  let fwd : RangeRandTuple q k → RangeRandTuple q k := fun (α, ρ, sL, sR, τ1, τ2) =>
    (τ2 * (ch.x : ZMod q) ^ 2 + τ1 * (ch.x : ZMod q) + ch.z ^ 2 * γ,
     α + ρ * (ch.x : ZMod q),
     bulletproofL aL sL ch.z (ch.x : ZMod q),
     bulletproofR aR sR (ch.y : ZMod q) ch.z (ch.x : ZMod q),
     logH (msm sL pp.gVec + msm sR pp.hVec) + ρ,
     logH (bulletproofT2 sL sR (ch.y : ZMod q) • pp.gVal) + τ2)
  let bwd : RangeRandTuple q k → RangeRandTuple q k := fun (τx, μ, l, r, sExp, t2Exp) =>
    let sL : Fin (2 ^ k) → ZMod q := fun i =>
      ((ch.x⁻¹ : (ZMod q)ˣ) : ZMod q) * (l i - (aL i - ch.z))
    let sR : Fin (2 ^ k) → ZMod q := fun i =>
      ((ch.x⁻¹ : (ZMod q)ˣ) : ZMod q) *
        (((ch.y⁻¹ : (ZMod q)ˣ) : ZMod q) ^ i.1 * (r i - ch.z ^ 2 * (2 : ZMod q) ^ i.1) -
          (aR i + ch.z))
    let ρ := sExp - logH (msm sL pp.gVec + msm sR pp.hVec)
    let α := μ - ρ * (ch.x : ZMod q)
    let τ2 := t2Exp - logH (bulletproofT2 sL sR (ch.y : ZMod q) • pp.gVal)
    let τ1 := ((ch.x⁻¹ : (ZMod q)ˣ) : ZMod q) * (τx - τ2 * (ch.x : ZMod q) ^ 2 - ch.z ^ 2 * γ)
    (α, ρ, sL, sR, τ1, τ2)
  have hy_pow : ∀ i : Fin (2 ^ k),
      ((ch.y⁻¹ : (ZMod q)ˣ) : ZMod q) ^ i.1 * (ch.y : ZMod q) ^ i.1 = 1 := fun i => by
    rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
  let e : RangeRandTuple q k ≃ RangeRandTuple q k :=
    { toFun := fwd, invFun := bwd
      left_inv := fun ⟨α, ρ, sL, sR, τ1, τ2⟩ => by
        have hsL : (fun i => ((ch.x⁻¹ : (ZMod q)ˣ) : ZMod q) *
            (bulletproofL aL sL ch.z (ch.x : ZMod q) i - (aL i - ch.z))) = sL := by
          funext i; simp only [bulletproofL]; linear_combination sL i * hx1
        have hsR : (fun i => ((ch.x⁻¹ : (ZMod q)ˣ) : ZMod q) *
            (((ch.y⁻¹ : (ZMod q)ˣ) : ZMod q) ^ i.1 *
              (bulletproofR aR sR (ch.y : ZMod q) ch.z (ch.x : ZMod q) i -
                ch.z ^ 2 * (2 : ZMod q) ^ i.1) - (aR i + ch.z))) = sR := by
          funext i; simp only [bulletproofR]
          linear_combination ((ch.x⁻¹ : (ZMod q)ˣ) : ZMod q) *
            (aR i + ch.z + (ch.x : ZMod q) * sR i) * hy_pow i + sR i * hx1
        dsimp only [fwd, bwd]
        rw [hsL, hsR]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))))
        · ring
        · ring
        · linear_combination τ1 * hx1
        · ring
      right_inv := fun ⟨τx, μ, l, r, sExp, t2Exp⟩ => by
        dsimp only [fwd, bwd]
        have hl : bulletproofL aL (fun i => ((ch.x⁻¹ : (ZMod q)ˣ) : ZMod q) *
            (l i - (aL i - ch.z))) ch.z (ch.x : ZMod q) = l := by
          funext i; simp only [bulletproofL]; linear_combination (l i - (aL i - ch.z)) * hx1
        have hr : bulletproofR aR (fun i => ((ch.x⁻¹ : (ZMod q)ˣ) : ZMod q) *
            (((ch.y⁻¹ : (ZMod q)ˣ) : ZMod q) ^ i.1 * (r i - ch.z ^ 2 * (2 : ZMod q) ^ i.1) -
              (aR i + ch.z))) (ch.y : ZMod q) ch.z (ch.x : ZMod q) = r := by
          funext i; simp only [bulletproofR]
          have h1 : (ch.x : ZMod q) * (((ch.x⁻¹ : (ZMod q)ˣ) : ZMod q) *
              (((ch.y⁻¹ : (ZMod q)ˣ) : ZMod q) ^ i.1 * (r i - ch.z ^ 2 * (2 : ZMod q) ^ i.1) -
                (aR i + ch.z))) =
              ((ch.y⁻¹ : (ZMod q)ˣ) : ZMod q) ^ i.1 * (r i - ch.z ^ 2 * (2 : ZMod q) ^ i.1) -
                (aR i + ch.z) := by
            linear_combination (((ch.y⁻¹ : (ZMod q)ˣ) : ZMod q) ^ i.1 *
              (r i - ch.z ^ 2 * (2 : ZMod q) ^ i.1) - (aR i + ch.z)) * hx1
          rw [h1]
          linear_combination (r i - ch.z ^ 2 * (2 : ZMod q) ^ i.1) * hy_pow i
        rw [hl, hr]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))))
        · linear_combination (τx - (t2Exp - logH _) * (ch.x : ZMod q) ^ 2 - ch.z ^ 2 * γ) * hx1
        · ring
        · ring
        · ring }
  rw [bulletproofRangeRealPMF, bulletproofRangeSimPMF]
  conv_rhs => rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, _root_.PMF.map_comp]
  congr 1; funext ⟨α, ρ, sL, sR, τ1, τ2⟩
  have hcomp := (bulletproofRange_complete_of_three_eqs pp v γ aL aR hdot hmul hsub
    (α, ρ, sL, sR, τ1, τ2) ch).1
  have hS : (logH (msm sL pp.gVec + msm sR pp.hVec) + ρ) • pp.hVal =
      msm sL pp.gVec + msm sR pp.hVec + ρ • pp.hVal := by rw [add_smul, hlog]
  have hT2 : (logH (bulletproofT2 sL sR (ch.y : ZMod q) • pp.gVal) + τ2) • pp.hVal =
      bulletproofT2 sL sR (ch.y : ZMod q) • pp.gVal + τ2 • pp.hVal := by rw [add_smul, hlog]
  have hA : msm aL pp.gVec + msm aR pp.hVec + α • pp.hVal =
      msm (bulletproofL aL sL ch.z (ch.x : ZMod q)) pp.gVec +
        msm (bulletproofR aR sR (ch.y : ZMod q) ch.z (ch.x : ZMod q))
          (scaleGen (((ch.y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec) +
        (α + ρ * (ch.x : ZMod q)) • pp.hVal -
        (ch.x : ZMod q) • (msm sL pp.gVec + msm sR pp.hVec + ρ • pp.hVal) -
        msm ((-ch.z) • oneVec (q := q) (2 ^ k)) pp.gVec -
        msm (fun i => ch.z * (ch.y : ZMod q) ^ i.1 + ch.z ^ 2 * (2 : ZMod q) ^ i.1)
          (scaleGen (((ch.y⁻¹ : (ZMod q)ˣ) : ZMod q)) pp.hVec) := by
    have hp := bulletproofPvec_honest pp aL aR sL sR α ρ ch.y ch.z (ch.x : ZMod q)
    simp only [bulletproofPvec] at hp
    rw [← hp]; abel
  have hT1 : bulletproofT1 aL aR sL sR (ch.y : ZMod q) ch.z • pp.gVal + τ1 • pp.hVal =
      ((ch.x⁻¹ : (ZMod q)ˣ) : ZMod q) •
        ((bulletproofL aL sL ch.z (ch.x : ZMod q) ⬝ᵥ
            bulletproofR aR sR (ch.y : ZMod q) ch.z (ch.x : ZMod q)) • pp.gVal +
          (τ2 * (ch.x : ZMod q) ^ 2 + τ1 * (ch.x : ZMod q) + ch.z ^ 2 * γ) • pp.hVal -
          ch.z ^ 2 • (v • pp.gVal + γ • pp.hVal) -
          bulletproofDelta (2 ^ k) (ch.y : ZMod q) ch.z • pp.gVal -
          (ch.x : ZMod q) ^ 2 •
            (bulletproofT2 sL sR (ch.y : ZMod q) • pp.gVal + τ2 • pp.hVal)) := by
    simp only [bulletproofRangeProve] at hcomp
    have hmulT : (ch.x : ZMod q) •
        (bulletproofT1 aL aR sL sR (ch.y : ZMod q) ch.z • pp.gVal + τ1 • pp.hVal) =
        (bulletproofL aL sL ch.z (ch.x : ZMod q) ⬝ᵥ
            bulletproofR aR sR (ch.y : ZMod q) ch.z (ch.x : ZMod q)) • pp.gVal +
          (τ2 * (ch.x : ZMod q) ^ 2 + τ1 * (ch.x : ZMod q) + ch.z ^ 2 * γ) • pp.hVal -
          ch.z ^ 2 • (v • pp.gVal + γ • pp.hVal) -
          bulletproofDelta (2 ^ k) (ch.y : ZMod q) ch.z • pp.gVal -
          (ch.x : ZMod q) ^ 2 • (bulletproofT2 sL sR (ch.y : ZMod q) • pp.gVal + τ2 • pp.hVal) := by
      rw [hcomp]; abel
    rw [← hmulT, smul_smul, mul_comm, hx1, one_smul]
  simp only [Function.comp_apply, e, Equiv.coe_fn_mk, fwd, bulletproofRangeProve,
    bulletproofRangeSimOfRand, hS, hT2]
  exact congrArg₂ (fun A' T1' => BulletproofRangeProof.mk A' _ T1' _ _ _ _ _) hA hT1

/-- **Bridge to `CslibFrontier.Crypto.Computational.PedersenCommitment`**: in any
`PrimeOrderGroupFamily` `F` at non-identity commitment key `hVal ≠ 0`, the Bulletproofs
range proof for `V = F.pedersenCommit d hVal v γ` satisfies exact `PMF` special HVZK. -/
theorem pedersenRange_specialHVZK (F : Cslib.Crypto.PrimeOrderGroupFamily) (d : F.Desc)
    {k : ℕ} {hVal : F.Carrier d} (hh : hVal ≠ 0)
    (gVec hVec : Fin (2 ^ k) → F.Carrier d) (u : F.Carrier d)
    (v γ : ZMod (F.order d)) (aL aR : Fin (2 ^ k) → ZMod (F.order d))
    (hdot : aL ⬝ᵥ twoPowVec (2 ^ k) = v)
    (hmul : ∀ i, aL i * aR i = 0)
    (hsub : ∀ i, aL i - 1 - aR i = 0)
    (ch : BulletproofRangeChallenges (F.order d) k) :
    let pp : BulletproofRangeParams (F.order d) (F.Carrier d) k :=
      ⟨F.generator d, hVal, gVec, hVec, u⟩
    bulletproofRangeRealPMF pp aL aR γ ch =
      bulletproofRangeSimPMF pp (F.pedersenCommit d hVal v γ) ch := by
  obtain ⟨α, rfl⟩ := F.smul_generator_surjective d hVal
  have hα : α ≠ 0 := fun h0 => hh (h0 ▸ zero_smul _ _)
  have hGen : Function.Bijective (fun c : ZMod (F.order d) => c • (α • F.generator d)) := by
    have hcomp : (fun c : ZMod (F.order d) => c • (α • F.generator d)) =
        (fun x : ZMod (F.order d) => x • F.generator d) ∘ (Equiv.mulRight₀ α hα) := by
      funext c; simp [smul_smul]
    rw [hcomp]
    exact (F.smul_generator_bijective d).comp (Equiv.mulRight₀ α hα).bijective
  exact bulletproofRange_specialHVZK ⟨F.generator d, α • F.generator d, gVec, hVec, u⟩
    v γ aL aR hdot hmul hsub hGen ch

/-- **Pedersen binding bridge**: any nontrivial two-generator relation between `F.generator d`
and `h = α • F.generator d` directly recovers the discrete logarithm `α`. -/
theorem pedersenRange_extract_dl (F : Cslib.Crypto.PrimeOrderGroupFamily) (d : F.Desc)
    (α : ZMod (F.order d))
    (hrel : HasPedersenDLRelation (F.order d) (F.generator d) (α • F.generator d)) :
    ∃ c₁ c₂ : ZMod (F.order d), c₂ ≠ 0 ∧ (-c₂)⁻¹ * c₁ = α := by
  rcases hrel with ⟨c₁, c₂, heq, hne⟩
  have hped : F.pedersenCommit d (α • F.generator d) c₁ c₂ =
      F.pedersenCommit d (α • F.generator d) 0 0 := by
    simpa [Cslib.Crypto.PrimeOrderGroupFamily.pedersenCommit] using heq
  have hnePair : (c₁, c₂) ≠ (0, 0) := by
    intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hne.elim (· rfl) (· rfl)
  have hc2 : c₂ ≠ 0 := (F.ne_of_pedersenCommit_eq hnePair hped).symm
  refine ⟨c₁, c₂, hc2, ?_⟩
  simpa using F.inv_mul_eq_of_pedersenCommit_eq hnePair hped

end RangeHVZK

/-! ### Section 7: Concrete Non-Vacuity Witnesses (`q = 257`, `n = 4`, `k = 2`, `v = 11`) -/

section ConcreteWitnesses

private lemma prime_257 : Nat.Prime 257 := by norm_num

private def unit257 (a b : ZMod 257) (hab : a * b = 1) : (ZMod 257)ˣ :=
  ⟨a, b, hab, by rw [mul_comm]; exact hab⟩

private def u257_1 : (ZMod 257)ˣ := unit257 1 1 (by decide)
private def u257_2 : (ZMod 257)ˣ := unit257 2 129 (by decide)
private def u257_3 : (ZMod 257)ˣ := unit257 3 86 (by decide)
private def u257_4 : (ZMod 257)ˣ := unit257 4 193 (by decide)
private def u257_7 : (ZMod 257)ˣ := unit257 7 147 (by decide)
private def u257_11 : (ZMod 257)ˣ := unit257 11 187 (by decide)

private lemma three_ne_zero_257 : (3 : ZMod 257) ≠ 0 := by decide

private example :
    2 ^ 4 < 257 ∧
    ((11 : ZMod 257).val < 2 ^ 4) ∧
    (∃ aL aR : Fin 4 → ZMod 257,
      aL ⬝ᵥ twoPowVec 4 = 11 ∧ (∀ i, aL i * aR i = 0) ∧ (∀ i, aL i - 1 - aR i = 0) ∧
      bulletproofT0 aL aR (3 : ZMod 257) (5 : ZMod 257) =
        (5 : ZMod 257) ^ 2 * 11 + bulletproofDelta 4 (3 : ZMod 257) (5 : ZMod 257)) := by
  have : Fact (Nat.Prime 257) := ⟨prime_257⟩
  have h24 : 2 ^ 4 < 257 := by norm_num
  have hv : (11 : ZMod 257).val < 2 ^ 4 := by
    rw [show (11 : ZMod 257) = ((11 : ℕ) : ZMod 257) by norm_num,
      ZMod.val_natCast_of_lt (by norm_num)]
    norm_num
  obtain ⟨aL, aR, hdot, hmul, hsub⟩ :=
    (bulletproof_val_lt_iff_three_eqs (q := 257) (n := 4) h24 11).mp hv
  exact ⟨h24, hv, aL, aR, hdot, hmul, hsub,
    bulletproof_range_poly_identity aL aR 11 3 5 hdot hmul hsub⟩

private lemma four_distinct_sq_257 :
    ∃ x : Fin 4 → (ZMod 257)ˣ,
      Pairwise fun i j : Fin 4 => (x i : ZMod 257) ^ 2 ≠ (x j : ZMod 257) ^ 2 := by
  let x : Fin 4 → (ZMod 257)ˣ := fun i =>
    match i with
    | ⟨0, _⟩ => u257_1 | ⟨1, _⟩ => u257_2 | ⟨2, _⟩ => u257_3 | ⟨3, _⟩ => u257_4
  refine ⟨x, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private example :
    let pp : BulletproofRangeParams 257 (ZMod 257) 2 :=
      ⟨1, 3, ![7, 11, 13, 17], ![19, 23, 29, 31], 5⟩
    let ch : BulletproofRangeChallenges 257 2 :=
      ⟨u257_2, 5, u257_7, u257_11, ![u257_3, u257_4]⟩
    (∃ pf : BulletproofRangeProof 257 (ZMod 257) 2,
      pf.size = 13 ∧
        bulletproofRangeVerify pp ((11 : ZMod 257) • pp.gVal + (42 : ZMod 257) • pp.hVal) ch pf) ∧
    (∃ x : Fin 4 → (ZMod 257)ˣ,
      Pairwise fun i j : Fin 4 => (x i : ZMod 257) ^ 2 ≠ (x j : ZMod 257) ^ 2) ∧
    (∃ aL aR : Fin 4 → ZMod 257,
      bulletproofRangeRealPMF pp aL aR 42 ch =
        bulletproofRangeSimPMF pp
          ((11 : ZMod 257) • pp.gVal + (42 : ZMod 257) • pp.hVal) ch) := by
  have : Fact (Nat.Prime 257) := ⟨prime_257⟩
  intro pp ch
  refine ⟨bulletproofRange_complete pp (v_nat := 11) (by norm_num) 42
    (1, 2, ![1, 0, 1, 0], ![0, 1, 0, 1], 3, 4) ch, four_distinct_sq_257, ?_⟩
  obtain ⟨aL, aR, hdot, hmul, hsub⟩ :=
    (bulletproof_range_iff_three_eqs (q := 257) (n := 4) (11 : ZMod 257)).mp
      ⟨11, by norm_num, rfl⟩
  have hGen : Function.Bijective (fun c : ZMod 257 => c • (3 : ZMod 257)) :=
    (Equiv.mulRight₀ (3 : ZMod 257) three_ne_zero_257).bijective
  exact ⟨aL, aR, bulletproofRange_specialHVZK pp 11 42 aL aR hdot hmul hsub hGen ch⟩

end ConcreteWitnesses

end PaperLib.InformationTheory.Cryptography.ZeroKnowledge
