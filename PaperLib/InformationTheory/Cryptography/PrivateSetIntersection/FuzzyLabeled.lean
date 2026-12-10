module

public import CslibFrontier.Crypto.Computational.FuzzyExtractor.Basic
public import CslibFrontier.Probability.LocalitySensitiveHash.BitSampling
public import PaperLib.InformationTheory.Cryptography.RingLWE.BFV

import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fuzzy Labeled Private Set Intersection (FLPSI) over BFV

Formalizes the fuzzy labeled PSI protocol of Uzun–Chung–Kolesnikov–Boldyreva–Lee (USENIX
Security 2021) for Hamming-space templates `x : Fin n → Bool`, stacked on the BFV '12
scale-invariant RLWE scheme (`PaperLib.InformationTheory.Cryptography.RingLWE.BFV`):

1. **Additive-only homomorphic Hamming distance** (`BFVPhaseRel`, `bfvDecrypt_of_phaseRel`,
   `bfvHammingEval`, `bfvHammingEval_correct`): an integer-message phase invariant closed under
   ciphertext addition, subtraction, and plaintext scalars, with a generalized decryption theorem
   for message representatives of arbitrary size; the server evaluates
   `∑_i (x_i + y_i - 2 x_i y_i)` from per-bit query ciphertexts using no ciphertext
   multiplication, and under the **no-wrap guard `n < t`** the client recovers
   `hammingDist x y` exactly when `2 * (t * (n * B) + r_t * n) < q`.
2. **LSH bit-sampling projection tables** (`projCollisionProb_eq`, `flpsiFNMR_eq`,
   `flpsi_fnmr_le`, `flpsi_fmr_candidate_le`, `flpsi_postVerify_fmr_zero`): one `k`-bit table
   collides with probability `(1 - d_H / n) ^ k`; `L` tables give
   `FNMR = (1 - (1 - d_H / n) ^ k) ^ L ≤ (1 - (1 - θ / n) ^ k) ^ L ≤ exp (-L (1 - θ / n) ^ k)`;
   far candidates collide with probability `≤ (1 - c θ / n) ^ k`, and after the exact BFV
   threshold check the post-verification false-match rate is `0`.
3. **Label release and security** (`flpsiLabelCt`, `flpsiServerLaw`, `flpsiQueryLaw`,
   `flpsiExecLaw`, `flpsi_label_correct`, `flpsi_server_privacy`,
   `flpsiExecLaw_server_privacy`, `flpsi_client_indcpa`, `flpsi_client_indcpa_advantage_le`):
   the server releases `ct_{lbl,j} = r_j * (ct_d - j) + lbl` for `j ∈ {0, …, θ}` with
   independent `r_j ← PMF.uniformOfFintype (ZMod t)`; on a match `d_H = j` the client decrypts
   `lbl`, while for `d_H > θ` (prime `t > n`) all decryptions are jointly perfectly uniform and
   independent of the client's view and of `lbl`. Client query privacy is a direct reduction to
   BFV IND-CPA (`bfv_indcpa_advantage_le`, `bfv_indcpa_of_moduleLWE`) on each query ciphertext,
   whose law is the coordinate marginal of the unified query law (`flpsiQueryLaw_map_coord`).
4. **Secure-sketch bridge** (`flpsi_of_secureSketch_zero_fnmr`): a zero-error Hamming secure
   sketch gives a `CorrectHamming` sketch-and-extract bucket key with FNMR `0`.
5. **Sharpness** (`flpsi_unitMask_leaks`, `flpsi_zeroMask_releases_label`,
   `flpsi_composite_t_leaks`): unit-only masks `r_j ← (ZMod t)ˣ` never output `lbl` (so they are
   NOT perfectly hiding), a zero mask releases `lbl` at any distance, and composite `t = 4`
   leaks the label's parity.
6. **Non-vacuity witness** `witness_flpsi_n8_theta1_t11_k2_L4` (`n = 8`, `θ = 1`, `t = 11`,
   `k = 2`, `L = 4`, `q = 4096`): `FNMR = (15/64)^4 < 0.004`, exact label recovery at distance
   `1`, and uniform label hiding at distance `3`.

Ciphertext-level circuit privacy (noise flooding / re-randomization of `ct_{lbl,j}`) and joint
multi-ciphertext IND-CPA under one key (a multi-sample `ModuleLWE` hybrid) are not formalized;
server privacy is stated for the client's decrypted view.

## References
* E. Uzun, S. P. Chung, V. Kolesnikov, A. Boldyreva, and W. Lee, *Fuzzy Labeled Private Set
  Intersection with Applications to Private Real-Time Biometric Search*, 30th USENIX Security
  Symposium (USENIX Security 21), pp. 911–928, 2021.
* P. Indyk and R. Motwani, *Approximate Nearest Neighbors: Towards Removing the Curse of
  Dimensionality*, STOC 1998.
* J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic Encryption*, IACR ePrint
  2012/144.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.FuzzyLabeled

open Cslib Cslib.Crypto Probability PaperLib.InformationTheory.Cryptography.RingLWE

/-! ## Section 1: Integer-Message BFV Phase Invariant -/

/-- Noiseless trivial BFV encryption `(0, castPoly (Δ • W))` of an integer plaintext
representative `W`. -/
@[expose] def bfvTrivialCt (t : ℕ) {d q : ℕ} (W : Negacyclic ℤ d) : RLWECt d q :=
  (0, castPoly ((bfvDelta q t : ℤ) • W))

/-- Plaintext integer scalar multiplication `c • ct` of a BFV ciphertext. -/
@[expose] def bfvScalarMul {d q : ℕ} (c : ℤ) (ct : RLWECt d q) : RLWECt d q :=
  (c : ZMod q) • ct

/-- Integer-message BFV phase invariant `rlwePhase s ct = castPoly (Δ • M + V)` for an integer
message representative `M` (of arbitrary size) and integer noise `V`. -/
def BFVPhaseRel (t : ℕ) {d q : ℕ} (s : Negacyclic (ZMod q) d) (ct : RLWECt d q)
    (M V : Negacyclic ℤ d) : Prop :=
  rlwePhase s ct = castPoly ((bfvDelta q t : ℤ) • M + V)

namespace BFVPhaseRel

variable {t d q : ℕ} {s : Negacyclic (ZMod q) d}

theorem zero : BFVPhaseRel t s (0 : RLWECt d q) 0 0 := by
  simp [BFVPhaseRel]

theorem trivialCt (W : Negacyclic ℤ d) : BFVPhaseRel t s (bfvTrivialCt t W : RLWECt d q) W 0 := by
  simp [BFVPhaseRel, bfvTrivialCt, rlwePhase]

theorem add {ct₁ ct₂ : RLWECt d q} {M₁ M₂ V₁ V₂ : Negacyclic ℤ d}
    (h₁ : BFVPhaseRel t s ct₁ M₁ V₁) (h₂ : BFVPhaseRel t s ct₂ M₂ V₂) :
    BFVPhaseRel t s (ct₁ + ct₂) (M₁ + M₂) (V₁ + V₂) := by
  unfold BFVPhaseRel at *
  rw [rlwePhase_add, h₁, h₂, ← map_add, smul_add]
  congr 1; abel

theorem sub {ct₁ ct₂ : RLWECt d q} {M₁ M₂ V₁ V₂ : Negacyclic ℤ d}
    (h₁ : BFVPhaseRel t s ct₁ M₁ V₁) (h₂ : BFVPhaseRel t s ct₂ M₂ V₂) :
    BFVPhaseRel t s (ct₁ - ct₂) (M₁ - M₂) (V₁ - V₂) := by
  unfold BFVPhaseRel at *
  rw [rlwePhase_sub, h₁, h₂, ← map_sub, smul_sub]
  congr 1; abel

theorem scalarMul (c : ℤ) {ct : RLWECt d q} {M V : Negacyclic ℤ d}
    (h : BFVPhaseRel t s ct M V) : BFVPhaseRel t s (bfvScalarMul c ct) (c • M) (c • V) := by
  unfold BFVPhaseRel bfvScalarMul at *
  rw [rlwePhase_smul, h]
  ext i
  simp only [Negacyclic.coeffs_smul, coeffs_castPoly, Negacyclic.coeffs_add, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul]
  push_cast; ring

theorem sum {ι : Type*} (S : Finset ι) {ct : ι → RLWECt d q} {M V : ι → Negacyclic ℤ d}
    (h : ∀ i ∈ S, BFVPhaseRel t s (ct i) (M i) (V i)) :
    BFVPhaseRel t s (∑ i ∈ S, ct i) (∑ i ∈ S, M i) (∑ i ∈ S, V i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero : BFVPhaseRel t s (0 : RLWECt d q) 0 0)
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a S)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end BFVPhaseRel

/-- **Generalized BFV decryption correctness** for an integer message representative `M` of
arbitrary size: `bfvDecrypt` returns `M mod t` whenever `2 * (t * |V_i| + r_t * |M_i|) < q`. -/
theorem bfvDecrypt_of_phaseRel {d t q : ℕ} [NeZero q] {s : Negacyclic (ZMod q) d}
    {ct : RLWECt d q} {M V : Negacyclic ℤ d} (h : BFVPhaseRel t s ct M V)
    (hnoise : ∀ i, 2 * ((t : ℤ) * |V.coeffs i| + (bfvRem q t : ℤ) * |M.coeffs i|) < (q : ℤ)) :
    bfvDecrypt t s ct = castPoly (q := t) M := by
  have hq : 0 < q := NeZero.pos q
  have hqt := bfvDelta_mul_add_rem_int q t
  ext i
  have hcast : (((bfvCenterLiftPoly (rlwePhase s ct)).coeffs i : ℤ) : ZMod q) =
      (((bfvDelta q t : ℤ) * M.coeffs i + V.coeffs i : ℤ) : ZMod q) := by
    have h1 := congrArg (fun p : Negacyclic (ZMod q) d => p.coeffs i)
      (castPoly_bfvCenterLiftPoly (rlwePhase s ct))
    have h2 := congrArg (fun p : Negacyclic (ZMod q) d => p.coeffs i) h
    simp only [coeffs_castPoly, Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hcast
  have herr : 2 * |(t : ℤ) * V.coeffs i - (bfvRem q t : ℤ) * M.coeffs i| < (q : ℤ) := by
    have htri := abs_sub ((t : ℤ) * V.coeffs i) ((bfvRem q t : ℤ) * M.coeffs i)
    rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg t),
      abs_of_nonneg (Int.natCast_nonneg _)] at htri
    linarith [hnoise i]
  have hscaled : (t : ℤ) * (bfvCenterLiftPoly (rlwePhase s ct)).coeffs i =
      (q : ℤ) * (M.coeffs i - (t : ℤ) * k) +
        ((t : ℤ) * V.coeffs i - (bfvRem q t : ℤ) * M.coeffs i) := by
    linear_combination (-(t : ℤ)) * hk + M.coeffs i * hqt
  simp only [bfvDecrypt, coeffs_castPoly, coeffs_bfvRoundDivPoly, Negacyclic.coeffs_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [hscaled, bfvRoundDiv_mul_add_eq hq _ _ herr]
  push_cast; simp

/-! ## Section 2: Additive-Only Homomorphic Hamming Distance -/

/-- Broadcast `z` to every coefficient slot of `Negacyclic R d`. -/
@[expose] def slotPoly {R : Type*} {d : ℕ} (z : R) : Negacyclic R d :=
  Negacyclic.ofCoeffs fun _ => z

@[simp] theorem coeffs_slotPoly {R : Type*} {d : ℕ} (z : R) (i : Fin d) :
    (slotPoly z : Negacyclic R d).coeffs i = z := rfl

/-- `castPoly` of a broadcast integer is the broadcast residue. -/
@[simp] theorem castPoly_slotPoly {d q : ℕ} (z : ℤ) :
    castPoly (q := q) (slotPoly z : Negacyclic ℤ d) = slotPoly (z : ZMod q) := by
  ext i; simp

/-- The `0/1` integer encoding of a bit. -/
@[expose] def bitInt (b : Bool) : ℤ := if b then 1 else 0

/-- Per-coordinate XOR via `if b then 1 - a else a = [a ≠ b]` on `0/1` integers. -/
theorem xor_bitInt (a b : Bool) :
    (if b then 1 - bitInt a else bitInt a) = if a ≠ b then (1 : ℤ) else 0 := by
  cases a <;> cases b <;> simp [bitInt]

/-- `∑ i, (x_i + y_i - 2 x_i y_i) = hammingDist x y` over `0/1` integers. -/
theorem sum_xor_bitInt_eq_hammingDist {n : ℕ} (x y : Fin n → Bool) :
    (∑ i, if y i then 1 - bitInt (x i) else bitInt (x i)) = (hammingDist x y : ℤ) := by
  simp only [xor_bitInt, Finset.sum_boole, hammingDist]

/-- **Additive-only BFV homomorphic Hamming distance** against a plaintext template
`y : Fin n → Bool`: `ct_HD = ∑_i (if y_i then Enc(1) - ct_i else ct_i)`, i.e.
`x_i + y_i - 2 x_i y_i` using only ciphertext additions/negations and a noiseless trivial
encryption (no ciphertext-ciphertext multiplication). -/
@[expose] def bfvHammingEval (t : ℕ) {d q n : ℕ} (y : Fin n → Bool) (ct : Fin n → RLWECt d q) :
    RLWECt d q :=
  ∑ i, if y i then bfvTrivialCt t (slotPoly 1) - ct i else ct i

/-- Noise of `bfvHammingEval`: the signed sum `∑_i ±v_i`. -/
@[expose] def hammingNoise {d n : ℕ} (y : Fin n → Bool) (v : Fin n → Negacyclic ℤ d) :
    Negacyclic ℤ d :=
  ∑ i, if y i then 0 - v i else v i

/-- Phase invariant of `bfvHammingEval`: message `slotPoly (hammingDist x y)` and noise
`hammingNoise y v`. -/
theorem phaseRel_bfvHammingEval {d t q n : ℕ} {s : Negacyclic (ZMod q) d}
    (x y : Fin n → Bool) {ct : Fin n → RLWECt d q} {v : Fin n → Negacyclic ℤ d}
    (hct : ∀ i, BFVPhaseRel t s (ct i) (slotPoly (bitInt (x i))) (v i)) :
    BFVPhaseRel t s (bfvHammingEval t y ct) (slotPoly (hammingDist x y : ℤ))
      (hammingNoise y v) := by
  have hmsg : (∑ i, if y i then slotPoly 1 - slotPoly (bitInt (x i)) else
      slotPoly (bitInt (x i)) : Negacyclic ℤ d) = slotPoly (hammingDist x y : ℤ) := by
    ext j
    simp only [Negacyclic.coeffs_sum, Finset.sum_apply, coeffs_slotPoly,
      ← sum_xor_bitInt_eq_hammingDist x y]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [← hmsg]
  refine BFVPhaseRel.sum Finset.univ
    (ct := fun i => if y i then bfvTrivialCt t (slotPoly 1) - ct i else ct i)
    (M := fun i => if y i then slotPoly 1 - slotPoly (bitInt (x i)) else slotPoly (bitInt (x i)))
    (V := fun i => if y i then 0 - v i else v i) fun i _ => ?_
  by_cases hy : y i
  · simpa only [hy, ite_true] using (BFVPhaseRel.trivialCt _).sub (hct i)
  · simpa only [hy, ite_false, Bool.false_eq_true] using hct i

theorem abs_coeffs_hammingNoise_le {d n B : ℕ} (y : Fin n → Bool) {v : Fin n → Negacyclic ℤ d}
    (hv : ∀ i j, |(v i).coeffs j| ≤ B) (j : Fin d) :
    |(hammingNoise y v).coeffs j| ≤ (n * B : ℕ) := by
  simp only [hammingNoise, Negacyclic.coeffs_sum, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |(if y i then 0 - v i else v i).coeffs j| ≤ ∑ _i : Fin n, (B : ℤ) :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp [hv i j]
    _ = (n * B : ℕ) := by simp

/-- **`bfvHammingEval_correct`**: with fresh-style query ciphertexts of noise `‖v_i‖_∞ ≤ B` and
the explicit BFV bound `2 * (t * (n * B) + r_t * n) < q` (i.e. `n * B < q / (2 * t)` when
`t ∣ q`), decryption recovers `(hammingDist x y : ZMod t)` in every slot; under the
**no-wrap guard `n < t`** its canonical lift is exactly `hammingDist x y`. -/
theorem bfvHammingEval_correct {d t q n B : ℕ} [NeZero q]
    (s : Negacyclic (ZMod q) d) (x y : Fin n → Bool) (ct : Fin n → RLWECt d q)
    (v : Fin n → Negacyclic ℤ d)
    (hct : ∀ i, BFVPhaseRel t s (ct i) (slotPoly (bitInt (x i))) (v i))
    (hv : ∀ i j, |(v i).coeffs j| ≤ B) (hnt : n < t)
    (hq : 2 * (t * (n * B) + bfvRem q t * n) < q) :
    bfvDecrypt t s (bfvHammingEval t y ct) = slotPoly (hammingDist x y : ZMod t) ∧
      ∀ j, ((bfvDecrypt t s (bfvHammingEval t y ct)).coeffs j).val = hammingDist x y := by
  have hHD : hammingDist x y ≤ n := by simpa using hammingDist_le_card_fintype (x := x) (y := y)
  have hdec : bfvDecrypt t s (bfvHammingEval t y ct) = slotPoly (hammingDist x y : ZMod t) := by
    rw [bfvDecrypt_of_phaseRel (phaseRel_bfvHammingEval x y hct) fun j => ?_]
    · simp
    have hN := abs_coeffs_hammingNoise_le y hv j
    have hM : |(slotPoly (hammingDist x y : ℤ) : Negacyclic ℤ d).coeffs j| ≤ (n : ℤ) := by
      simp only [coeffs_slotPoly, Nat.abs_cast]; exact_mod_cast hHD
    have hq' : (2 : ℤ) * ((t : ℤ) * ((n * B : ℕ) : ℤ) + (bfvRem q t : ℤ) * n) < q := by
      exact_mod_cast hq
    have h1 := mul_le_mul_of_nonneg_left hN (Int.natCast_nonneg t)
    have h2 := mul_le_mul_of_nonneg_left hM (Int.natCast_nonneg (bfvRem q t))
    linarith
  refine ⟨hdec, fun j => ?_⟩
  rw [hdec, coeffs_slotPoly, ZMod.val_natCast, Nat.mod_eq_of_lt (hHD.trans_lt hnt)]

/-! ## Section 3: Label Release `ct_{lbl,j} = r_j * (ct_d - j) + lbl` -/

/-- Server label-release ciphertext `r * (ct_D - Enc(j)) + Enc(lbl)`, using the canonical lift
`r.val` for the plaintext scalar multiplication. -/
@[expose] def flpsiLabelCt (t : ℕ) {d q : ℕ} (ctD : RLWECt d q) (r : ZMod t) (j : ℕ)
    (lbl : ZMod t) : RLWECt d q :=
  bfvScalarMul (r.val : ℤ) (ctD - bfvTrivialCt t (slotPoly (j : ℤ))) +
    bfvTrivialCt t (slotPoly (lbl.val : ℤ))

private theorem abs_label_msg_le {t D n j θ rv lv : ℕ} (hr : rv < t) (hl : lv < t)
    (hDn : D ≤ n) (hjθ : j ≤ θ) :
    |(rv : ℤ) * ((D : ℤ) - j) + lv| ≤ ((t - 1 : ℕ) : ℤ) * (n + θ + 1) := by
  have ht1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
  have hr' : (rv : ℤ) ≤ (t : ℤ) - 1 := by omega
  have hl' : (lv : ℤ) ≤ (t : ℤ) - 1 := by omega
  have hD' : (D : ℤ) ≤ n := by exact_mod_cast hDn
  have hj' : (j : ℤ) ≤ θ := by exact_mod_cast hjθ
  have h0 : (0 : ℤ) ≤ rv := Int.natCast_nonneg _
  have hD0 : (0 : ℤ) ≤ D := Int.natCast_nonneg _
  have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg _
  have hl0 : (0 : ℤ) ≤ lv := Int.natCast_nonneg _
  rw [ht1, abs_le]
  constructor <;> nlinarith [mul_nonneg h0 hD0, mul_nonneg h0 hj0,
    mul_nonneg (sub_nonneg.2 hr') hD0, mul_nonneg (sub_nonneg.2 hr') hj0,
    mul_nonneg h0 (sub_nonneg.2 hD'),
    mul_nonneg h0 (sub_nonneg.2 hj')]

/-- Decryption of `flpsiLabelCt` on a distance ciphertext `ct_D` with phase message `slotPoly D`
(`D ≤ n`) and noise `‖V‖_∞ ≤ C`, for `j ≤ θ`: returns `r * (D - j) + lbl` in every slot under
`2 * (t * ((t - 1) * C) + r_t * ((t - 1) * (n + θ + 1))) < q`. -/
theorem bfvDecrypt_flpsiLabelCt {d t q D n j θ C : ℕ} [NeZero t] [NeZero q]
    {s : Negacyclic (ZMod q) d} {ctD : RLWECt d q} {V : Negacyclic ℤ d}
    (hD : BFVPhaseRel t s ctD (slotPoly (D : ℤ)) V) (hV : ∀ i, |V.coeffs i| ≤ C)
    (hDn : D ≤ n) (hjθ : j ≤ θ)
    (hq : 2 * (t * ((t - 1) * C) + bfvRem q t * ((t - 1) * (n + θ + 1))) < q)
    (r lbl : ZMod t) :
    bfvDecrypt t s (flpsiLabelCt t ctD r j lbl) = slotPoly (r * ((D : ZMod t) - j) + lbl) := by
  have hrel := ((hD.sub (BFVPhaseRel.trivialCt (slotPoly (j : ℤ)))).scalarMul (r.val : ℤ)).add
    (BFVPhaseRel.trivialCt (t := t) (s := s) (slotPoly (lbl.val : ℤ)))
  rw [flpsiLabelCt, bfvDecrypt_of_phaseRel hrel fun i => ?_]
  · ext i
    simp only [coeffs_castPoly, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
      Negacyclic.coeffs_sub, coeffs_slotPoly, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    push_cast; simp
  have hr := ZMod.val_lt r
  simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Negacyclic.coeffs_sub,
    coeffs_slotPoly, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sub_zero,
    add_zero]
  have hV' : |(r.val : ℤ) * V.coeffs i| ≤ ((t - 1 : ℕ) : ℤ) * C := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (by omega) (hV i) (abs_nonneg _) (Int.natCast_nonneg _)
  have hM' := abs_label_msg_le hr (ZMod.val_lt lbl) hDn hjθ
  have hq' : (2 : ℤ) * (t * (((t - 1 : ℕ) : ℤ) * C) +
      bfvRem q t * (((t - 1 : ℕ) : ℤ) * (n + θ + 1))) < q := by exact_mod_cast hq
  have h1 := mul_le_mul_of_nonneg_left hV' (Int.natCast_nonneg t)
  have h2 := mul_le_mul_of_nonneg_left hM' (Int.natCast_nonneg (bfvRem q t))
  linarith

/-- **Unified FLPSI server execution law**: on query ciphertexts `ct`, the server evaluates
`ct_d = bfvHammingEval t y ct` and releases `ct_{lbl,j} = r_j * (ct_d - j) + lbl` for every
`j ∈ {0, …, θ}` with independent masks `r_j ← PMF.uniformOfFintype (ZMod t)`. -/
noncomputable def flpsiServerLaw (t θ : ℕ) [NeZero t] {d q n : ℕ} (y : Fin n → Bool)
    (ct : Fin n → RLWECt d q) (lbl : ZMod t) : PMF (Fin (θ + 1) → RLWECt d q) :=
  (PMF.uniformOfFintype (Fin (θ + 1) → ZMod t)).map fun r j =>
    flpsiLabelCt t (bfvHammingEval t y ct) (r j) j lbl

/-- **`flpsi_label_correct`**: if `hammingDist x y = j ≤ θ`, then in every server execution
the `j`-th label ciphertext decrypts to `lbl` (in every slot). -/
theorem flpsi_label_correct {d t q n θ B : ℕ} [NeZero t] [NeZero q]
    (s : Negacyclic (ZMod q) d) (x y : Fin n → Bool) (ct : Fin n → RLWECt d q)
    (v : Fin n → Negacyclic ℤ d)
    (hct : ∀ i, BFVPhaseRel t s (ct i) (slotPoly (bitInt (x i))) (v i))
    (hv : ∀ i j, |(v i).coeffs j| ≤ B)
    (hq : 2 * (t * ((t - 1) * (n * B)) + bfvRem q t * ((t - 1) * (n + θ + 1))) < q)
    (lbl : ZMod t) (j : Fin (θ + 1)) (hj : hammingDist x y = j) :
    ∀ resp ∈ (flpsiServerLaw t θ y ct lbl).support, bfvDecrypt t s (resp j) = slotPoly lbl := by
  intro resp hresp
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hresp
  have hHD : hammingDist x y ≤ n := by simpa using hammingDist_le_card_fintype (x := x) (y := y)
  rw [bfvDecrypt_flpsiLabelCt (phaseRel_bfvHammingEval x y hct)
    (abs_coeffs_hammingNoise_le y hv) hHD (Nat.lt_succ_iff.mp j.2) hq, hj, sub_self, mul_zero,
    zero_add]

/-- For distinct `D, j < t`, the residue `(D : ZMod t) - j` is nonzero. -/
theorem natCast_sub_natCast_ne_zero {t D j : ℕ} (hD : D < t) (hj : j < t) (hne : D ≠ j) :
    ((D : ZMod t) - (j : ZMod t)) ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hD, Nat.mod_eq_of_lt hj] at h
  exact hne h

/-- **`flpsi_server_privacy`**: if `hammingDist x y > θ`, with the no-wrap guard `n < t` and prime
`t`, the decryptions of ALL label ciphertexts `(ct_{lbl,j})_{j ≤ θ}` are jointly **perfectly
uniform and independent** over `ZMod t` (zero label leakage). -/
theorem flpsi_server_privacy {d t q n θ B : ℕ} [Fact t.Prime] [NeZero q]
    (s : Negacyclic (ZMod q) d) (x y : Fin n → Bool) (ct : Fin n → RLWECt d q)
    (v : Fin n → Negacyclic ℤ d)
    (hct : ∀ i, BFVPhaseRel t s (ct i) (slotPoly (bitInt (x i))) (v i))
    (hv : ∀ i j, |(v i).coeffs j| ≤ B) (hnt : n < t)
    (hq : 2 * (t * ((t - 1) * (n * B)) + bfvRem q t * ((t - 1) * (n + θ + 1))) < q)
    (lbl : ZMod t) (hfar : θ < hammingDist x y) :
    (flpsiServerLaw t θ y ct lbl).map (fun resp j => bfvDecrypt t s (resp j)) =
      (PMF.uniformOfFintype (Fin (θ + 1) → ZMod t)).map fun u j => slotPoly (u j) := by
  have hHD : hammingDist x y ≤ n := by simpa using hammingDist_le_card_fintype (x := x) (y := y)
  have ha : ∀ j : Fin (θ + 1), ((hammingDist x y : ZMod t) - ((j : ℕ) : ZMod t)) ≠ 0 :=
    fun j => natCast_sub_natCast_ne_zero (hHD.trans_lt hnt) (by omega) (by omega)
  let e : (Fin (θ + 1) → ZMod t) ≃ (Fin (θ + 1) → ZMod t) :=
    Equiv.piCongrRight fun j => (Equiv.mulRight₀ _ (ha j)).trans (Equiv.addRight lbl)
  have hfun : ((fun resp j => bfvDecrypt t s (resp j)) ∘ fun r (j : Fin (θ + 1)) =>
      flpsiLabelCt t (bfvHammingEval t y ct) (r j) j lbl) = (fun u j => slotPoly (u j)) ∘ e := by
    funext r j
    simp only [Function.comp_apply]
    exact bfvDecrypt_flpsiLabelCt (phaseRel_bfvHammingEval x y hct)
      (abs_coeffs_hammingNoise_le y hv) hHD (Nat.lt_succ_iff.mp j.2) hq _ _
  rw [flpsiServerLaw, PMF.map_comp, hfun, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv]

/-! ## Section 4: LSH Bit-Sampling Projection Tables, FNMR, and FMR -/

/-- Seed law of one `k`-bit projection table: `k` independent uniform coordinates of `Fin n`. -/
noncomputable abbrev projSeedLaw (n k : ℕ) [NeZero n] : PMF (Fin k → Fin n) :=
  PMF.iid (PMF.uniformOfFintype (Fin n)) k

/-- The `k`-bit projection (bucket key) `x ↦ (x_{σ_1}, …, x_{σ_k})` of one table. -/
abbrev projHash (n k : ℕ) : (Fin k → Fin n) → (Fin n → Bool) → Fin k → Bool :=
  andHash (fun i (z : Fin n → Bool) => z i) k

/-- **`projCollisionProb_eq`**: one `k`-bit projection table puts `x` and `y` in the same bucket
with probability exactly `(1 - hammingDist x y / n) ^ k`. -/
theorem projCollisionProb_eq {n : ℕ} [NeZero n] (k : ℕ) (x y : Fin n → Bool) :
    collisionProb (projSeedLaw n k) (projHash n k) x y =
      (1 - (hammingDist x y : ℝ) / n) ^ k := by
  rw [collisionProb_andHash, collisionProb_bitSampling, Fintype.card_fin]

/-- False non-match rate of `L` independent `k`-bit projection tables: the probability that no
table puts `x` and `y` in a common bucket. -/
noncomputable def flpsiFNMR (n k L : ℕ) [NeZero n] (x y : Fin n → Bool) : ℝ :=
  1 - orCollisionProb (projSeedLaw n k) (projHash n k) L x y

/-- Exact FNMR: `FNMR(x, y) = (1 - (1 - hammingDist x y / n) ^ k) ^ L`. -/
theorem flpsiFNMR_eq {n : ℕ} [NeZero n] (k L : ℕ) (x y : Fin n → Bool) :
    flpsiFNMR n k L x y = (1 - (1 - (hammingDist x y : ℝ) / n) ^ k) ^ L := by
  rw [flpsiFNMR, orCollisionProb_eq, projCollisionProb_eq]; ring

private theorem hammingDist_div_le_one {n : ℕ} [NeZero n] (x y : Fin n → Bool) :
    (hammingDist x y : ℝ) / n ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [div_le_one hn]
  exact_mod_cast (hammingDist_le_card_fintype (x := x) (y := y)).trans (Fintype.card_fin n).le

/-- **`flpsi_fnmr_le`**: for a genuine match `hammingDist x y ≤ θ ≤ n`,
`FNMR(x, y) ≤ (1 - (1 - θ / n) ^ k) ^ L ≤ exp (-L * (1 - θ / n) ^ k)`. -/
theorem flpsi_fnmr_le {n θ : ℕ} [NeZero n] (k L : ℕ) (x y : Fin n → Bool) (hθn : θ ≤ n)
    (hgen : hammingDist x y ≤ θ) :
    flpsiFNMR n k L x y ≤ (1 - (1 - (θ : ℝ) / n) ^ k) ^ L ∧
      (1 - (1 - (θ : ℝ) / n) ^ k) ^ L ≤ Real.exp (-(L : ℝ) * (1 - (θ : ℝ) / n) ^ k) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hθ1 : (θ : ℝ) / n ≤ 1 := (div_le_one hn).2 (by exact_mod_cast hθn)
  have hle : (hammingDist x y : ℝ) / n ≤ (θ : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast hgen) hn.le
  have hp0 : 0 ≤ 1 - (θ : ℝ) / n := by linarith
  have hpk : (1 - (θ : ℝ) / n) ^ k ≤ (1 - (hammingDist x y : ℝ) / n) ^ k :=
    pow_le_pow_left₀ hp0 (by linarith) k
  have hx1 : (1 - (hammingDist x y : ℝ) / n) ^ k ≤ 1 :=
    pow_le_one₀ (by linarith [hammingDist_div_le_one x y]) (by
      linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (hammingDist x y)) hn.le])
  refine ⟨?_, ?_⟩
  · rw [flpsiFNMR_eq]
    exact pow_le_pow_left₀ (by linarith) (by linarith) L
  · calc (1 - (1 - (θ : ℝ) / n) ^ k) ^ L ≤ Real.exp (-(1 - (θ : ℝ) / n) ^ k) ^ L :=
          pow_le_pow_left₀ (sub_nonneg.2 (pow_le_one₀ hp0
            (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) θ) hn.le])))
            (Real.one_sub_le_exp_neg _) L
      _ = Real.exp (-(L : ℝ) * (1 - (θ : ℝ) / n) ^ k) := by rw [← Real.exp_nat_mul]; ring_nf

/-- **`flpsi_fmr_candidate_le`**: a far item `hammingDist x y ≥ c * θ` (with `0 ≤ c * θ`)
enters a given table's bucket with probability `≤ (1 - c * θ / n) ^ k`, and some bucket among
`L` tables with probability `≤ L * (1 - c * θ / n) ^ k`. -/
theorem flpsi_fmr_candidate_le {n θ : ℕ} [NeZero n] (k L : ℕ) (x y : Fin n → Bool) {c : ℝ}
    (hc : 0 ≤ c * θ) (hfar : c * θ ≤ hammingDist x y) :
    collisionProb (projSeedLaw n k) (projHash n k) x y ≤ (1 - c * θ / n) ^ k ∧
      orCollisionProb (projSeedLaw n k) (projHash n k) L x y ≤ L * (1 - c * θ / n) ^ k := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hp0 : 0 ≤ 1 - (hammingDist x y : ℝ) / n := by linarith [hammingDist_div_le_one x y]
  have hle : 1 - (hammingDist x y : ℝ) / n ≤ 1 - c * θ / n := by
    linarith [div_le_div_of_nonneg_right hfar hn.le]
  have hp1 : 1 - c * θ / n ≤ 1 := by linarith [div_nonneg hc hn.le]
  refine ⟨?_, ?_⟩
  · rw [projCollisionProb_eq]; exact pow_le_pow_left₀ hp0 hle k
  · rw [orCollisionProb_andHash, collisionProb_bitSampling, Fintype.card_fin]
    exact sCurve_le hp0 hle hp1

/-- Exact BFV post-verification: accept iff the decrypted distance in slot `j₀` is `≤ θ`. -/
@[expose] def flpsiVerify {t d : ℕ} (θ : ℕ) (dec : Negacyclic (ZMod t) d) (j₀ : Fin d) : Bool :=
  decide ((dec.coeffs j₀).val ≤ θ)

/-- Post-verification is exact: under the hypotheses of `bfvHammingEval_correct` (in particular
`n < t`), `flpsiVerify` accepts iff `hammingDist x y ≤ θ`. -/
theorem flpsiVerify_bfvHammingEval_iff {d t q n B θ : ℕ} [NeZero q]
    (s : Negacyclic (ZMod q) d) (x y : Fin n → Bool) (ct : Fin n → RLWECt d q)
    (v : Fin n → Negacyclic ℤ d)
    (hct : ∀ i, BFVPhaseRel t s (ct i) (slotPoly (bitInt (x i))) (v i))
    (hv : ∀ i j, |(v i).coeffs j| ≤ B) (hnt : n < t)
    (hq : 2 * (t * (n * B) + bfvRem q t * n) < q) (j₀ : Fin d) :
    flpsiVerify θ (bfvDecrypt t s (bfvHammingEval t y ct)) j₀ = true ↔ hammingDist x y ≤ θ := by
  rw [flpsiVerify, decide_eq_true_iff, (bfvHammingEval_correct s x y ct v hct hv hnt hq).2 j₀]

/-- **`flpsi_postVerify_fmr_zero`**: after the exact BFV threshold check, a far item
(`θ < hammingDist x y`, e.g. `hammingDist x y ≥ c * θ` with `c > 1`, `θ > 0`) is accepted with
probability exactly `0` over the LSH tables: the final post-verification false-match rate is `0`. -/
theorem flpsi_postVerify_fmr_zero {d t q n B θ : ℕ} [NeZero q] [NeZero n] (k L : ℕ)
    (s : Negacyclic (ZMod q) d) (x y : Fin n → Bool) (ct : Fin n → RLWECt d q)
    (v : Fin n → Negacyclic ℤ d)
    (hct : ∀ i, BFVPhaseRel t s (ct i) (slotPoly (bitInt (x i))) (v i))
    (hv : ∀ i j, |(v i).coeffs j| ≤ B) (hnt : n < t)
    (hq : 2 * (t * (n * B) + bfvRem q t * n) < q) (j₀ : Fin d) (hfar : θ < hammingDist x y) :
    ((PMF.iid (projSeedLaw n k) L).toOuterMeasure
      {σ | (∃ l, projHash n k (σ l) x = projHash n k (σ l) y) ∧
        flpsiVerify θ (bfvDecrypt t s (bfvHammingEval t y ct)) j₀ = true}).toReal = 0 := by
  have hrej : flpsiVerify θ (bfvDecrypt t s (bfvHammingEval t y ct)) j₀ = false := by
    rw [← Bool.not_eq_true, flpsiVerify_bfvHammingEval_iff s x y ct v hct hv hnt hq j₀]
    omega
  simp [hrej]

/-! ## Section 5: Secure-Sketch Bridge (Zero FNMR) -/

/-- **`flpsi_of_secureSketch_zero_fnmr`**: a zero-error Hamming secure sketch `ss` (correct up to
distance `θ`) yields, via sketch-and-extract, a `CorrectHamming` fuzzy extractor whose bucket key
is reproduced deterministically: for every genuine pair `hammingDist x y ≤ θ`, the reproduction
game is `PMF.pure true` and its failure probability (the FNMR) is `0`. -/
theorem flpsi_of_secureSketch_zero_fnmr {Sketch Seed Key : Type} [Fintype Seed] [Nonempty Seed]
    [DecidableEq Key] {n θ : ℕ} (ss : SecureSketch (Fin n → Bool) Sketch)
    (hss : ss.Correct hammingDist θ) (ext : (Fin n → Bool) → Seed → Key) :
    FuzzyExtractor.CorrectHamming (ss.sketchAndExtract ext) θ ∧
      ∀ x y : Fin n → Bool, hammingDist x y ≤ θ →
        (ss.sketchAndExtract ext).reproduceGame y x = PMF.pure true ∧
          Game.failProbability ((ss.sketchAndExtract ext).reproduceGame y x) = 0 := by
  have hfe : FuzzyExtractor.CorrectHamming (ss.sketchAndExtract ext) θ := hss.sketchAndExtract ext
  refine ⟨hfe, fun x y hxy => ?_⟩
  have hyx : hammingDist y x ≤ θ := by rwa [hammingDist_comm]
  exact ⟨hfe.reproduceGame_eq_pure_true hyx, le_zero_iff.mp (hfe.correctWithError_zero y x hyx)⟩

/-! ## Section 6: Unified Execution Law, Client Query Privacy (IND-CPA) -/

/-- BFV plaintext of a query bit `b`, broadcast (`0/1`) to every slot. -/
@[expose] def flpsiBitMsg (t d : ℕ) (b : Bool) : Negacyclic (ZMod t) d :=
  slotPoly (bitInt b : ZMod t)

/-- For `1 < t`, the canonical lift of `flpsiBitMsg t d b` is the `0/1` broadcast `bitInt b`. -/
theorem bfvPlainLift_flpsiBitMsg {t d : ℕ} (ht : 1 < t) (b : Bool) :
    bfvPlainLift (flpsiBitMsg t d b) = slotPoly (bitInt b) := by
  have : Fact (1 < t) := ⟨ht⟩
  ext i
  cases b <;> simp [flpsiBitMsg, bitInt, ZMod.val_one]

/-- Phase invariant of a sampled BFV ciphertext `(a, a * s + e + Δ • m)`: message
`bfvPlainLift m` and noise the centered lift of `e`. -/
theorem phaseRel_bfvSample {d t q : ℕ} (s a e : Negacyclic (ZMod q) d)
    (m : Negacyclic (ZMod t) d) :
    BFVPhaseRel t s (a, a * s + e + bfvScalePlain (q := q) m) (bfvPlainLift m)
      (bfvCenterLiftPoly e) := by
  have he := castPoly_bfvCenterLiftPoly e
  unfold BFVPhaseRel rlwePhase bfvScalePlain
  rw [map_add, he]
  ext i
  simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
    coeffs_castPoly, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

/-- **Client query law**: shared secret `s ← S`; for each coordinate `i`, an independent
uniform mask `a_i` and error `e_i ← E`, and the BFV ciphertext `(a_i, a_i * s + e_i + Δ • x_i)`. -/
noncomputable def flpsiQueryLaw (t : ℕ) {d q n : ℕ} [NeZero q]
    (S E : PMF (Negacyclic (ZMod q) d)) (x : Fin n → Bool) :
    PMF (Negacyclic (ZMod q) d × (Fin n → RLWECt d q)) :=
  S.bind fun s => (PMF.iid (PMF.uniformOfFintype (Negacyclic (ZMod q) d)) n).bind fun a =>
    (PMF.iid E n).bind fun e =>
      PMF.pure (s, fun i => (a i, a i * s + e i + bfvScalePlain (q := q) (flpsiBitMsg t d (x i))))

/-- **Unified FLPSI execution law**: client query followed by the server label release
`flpsiServerLaw`; outputs `(s, query, response)`. -/
noncomputable def flpsiExecLaw (t θ : ℕ) [NeZero t] {d q n : ℕ} [NeZero q]
    (S E : PMF (Negacyclic (ZMod q) d)) (x y : Fin n → Bool) (lbl : ZMod t) :
    PMF (Negacyclic (ZMod q) d × (Fin n → RLWECt d q) × (Fin (θ + 1) → RLWECt d q)) :=
  (flpsiQueryLaw t S E x).bind fun sc =>
    (flpsiServerLaw t θ y sc.2 lbl).map fun resp => (sc.1, sc.2, resp)

/-- Every query in the support of `flpsiQueryLaw` satisfies the bit phase invariant with noise
bounded by `B` whenever every error in `E.support` has centered coefficients `≤ B`. -/
theorem flpsiQueryLaw_support {d t q n B : ℕ} [NeZero q] (ht : 1 < t)
    {S E : PMF (Negacyclic (ZMod q) d)} {x : Fin n → Bool}
    (hE : ∀ e ∈ E.support, ∀ j, |(e.coeffs j).valMinAbs| ≤ B)
    {sc : Negacyclic (ZMod q) d × (Fin n → RLWECt d q)}
    (hsc : sc ∈ (flpsiQueryLaw t S E x).support) :
    ∃ v : Fin n → Negacyclic ℤ d,
      (∀ i, BFVPhaseRel t sc.1 (sc.2 i) (slotPoly (bitInt (x i))) (v i)) ∧
        ∀ i j, |(v i).coeffs j| ≤ B := by
  simp only [flpsiQueryLaw, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsc
  obtain ⟨s, -, a, -, e, he, rfl⟩ := hsc
  refine ⟨fun i => bfvCenterLiftPoly (e i), fun i => ?_, fun i j => ?_⟩
  · simpa [bfvPlainLift_flpsiBitMsg ht] using
      phaseRel_bfvSample s (a i) (e i) (flpsiBitMsg t d (x i))
  · have hei : e i ∈ E.support := by
      rw [← PMF.iid_map_eval E i]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨e, he, rfl⟩
    simpa using hE (e i) hei j

/-- **Execution-level label correctness**: in every execution of `flpsiExecLaw` with
`hammingDist x y = j ≤ θ`, the client decrypts `ct_{lbl,j}` to `lbl`. -/
theorem flpsiExecLaw_label_correct {d t q n θ B : ℕ} [NeZero t] [NeZero q] (ht : 1 < t)
    {S E : PMF (Negacyclic (ZMod q) d)} (x y : Fin n → Bool)
    (hE : ∀ e ∈ E.support, ∀ j, |(e.coeffs j).valMinAbs| ≤ B)
    (hq : 2 * (t * ((t - 1) * (n * B)) + bfvRem q t * ((t - 1) * (n + θ + 1))) < q)
    (lbl : ZMod t) (j : Fin (θ + 1)) (hj : hammingDist x y = j) :
    ∀ ω ∈ (flpsiExecLaw t θ S E x y lbl).support, bfvDecrypt t ω.1 (ω.2.2 j) = slotPoly lbl := by
  intro ω hω
  simp only [flpsiExecLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hω
  obtain ⟨sc, hsc, resp, hresp, rfl⟩ := hω
  obtain ⟨v, hct, hv⟩ := flpsiQueryLaw_support ht hE hsc
  exact flpsi_label_correct sc.1 x y sc.2 v hct hv hq lbl j hj resp hresp

/-- **Execution-level server privacy**: for `hammingDist x y > θ`, `n < t`, prime `t`, the
client's entire view `(s, query, (Dec(ct_{lbl,j}))_j)` is distributed as the honest query
together with an INDEPENDENT uniform vector in `ZMod t` — in particular independent of `lbl`. -/
theorem flpsiExecLaw_server_privacy {d t q n θ B : ℕ} [Fact t.Prime] [NeZero q]
    {S E : PMF (Negacyclic (ZMod q) d)} (x y : Fin n → Bool)
    (hE : ∀ e ∈ E.support, ∀ j, |(e.coeffs j).valMinAbs| ≤ B) (hnt : n < t)
    (hq : 2 * (t * ((t - 1) * (n * B)) + bfvRem q t * ((t - 1) * (n + θ + 1))) < q)
    (lbl : ZMod t) (hfar : θ < hammingDist x y) :
    (flpsiExecLaw t θ S E x y lbl).map (fun ω => (ω.1, ω.2.1, fun j => bfvDecrypt t ω.1 (ω.2.2 j)))
      = (flpsiQueryLaw t S E x).bind fun sc =>
          (PMF.uniformOfFintype (Fin (θ + 1) → ZMod t)).map fun u =>
            (sc.1, sc.2, fun j => slotPoly (u j)) := by
  have ht : 1 < t := (Fact.out : t.Prime).one_lt
  rw [flpsiExecLaw, PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun sc hsc => ?_
  obtain ⟨v, hct, hv⟩ := flpsiQueryLaw_support ht hE hsc
  have hpriv := flpsi_server_privacy sc.1 x y sc.2 v hct hv hnt hq lbl hfar
  have h1 := congrArg (PMF.map fun dec => (sc.1, sc.2, dec)) hpriv
  simp only [PMF.map_comp] at h1
  rw [PMF.map_comp]
  exact h1

/-- The client's view in `flpsiExecLaw` is identical for any two labels on far items. -/
theorem flpsiExecLaw_view_indep_label {d t q n θ B : ℕ} [Fact t.Prime] [NeZero q]
    {S E : PMF (Negacyclic (ZMod q) d)} (x y : Fin n → Bool)
    (hE : ∀ e ∈ E.support, ∀ j, |(e.coeffs j).valMinAbs| ≤ B) (hnt : n < t)
    (hq : 2 * (t * ((t - 1) * (n * B)) + bfvRem q t * ((t - 1) * (n + θ + 1))) < q)
    (lbl₀ lbl₁ : ZMod t) (hfar : θ < hammingDist x y) :
    (flpsiExecLaw t θ S E x y lbl₀).map
        (fun ω => (ω.1, ω.2.1, fun j => bfvDecrypt t ω.1 (ω.2.2 j))) =
      (flpsiExecLaw t θ S E x y lbl₁).map
        (fun ω => (ω.1, ω.2.1, fun j => bfvDecrypt t ω.1 (ω.2.2 j))) := by
  rw [flpsiExecLaw_server_privacy x y hE hnt hq lbl₀ hfar,
    flpsiExecLaw_server_privacy x y hE hnt hq lbl₁ hfar]

private theorem iid_bind_eval {α β : Type*} (μ : PMF α) {n : ℕ} (i : Fin n)
    (g : α → PMF β) : (PMF.iid μ n).bind (fun a => g (a i)) = μ.bind g := by
  conv_rhs => rw [← PMF.iid_map_eval μ i]
  rw [PMF.bind_map]; rfl

private theorem uniform_map_ofCoeffs_mat {d q : ℕ} [NeZero q] :
    (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))).map
        (fun A => Negacyclic.ofCoeffs (A 0 0)) =
      PMF.uniformOfFintype (Negacyclic (ZMod q) d) := by
  let eMat : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) ≃ Negacyclic (ZMod q) d :=
    { toFun := fun A => Negacyclic.ofCoeffs (A 0 0)
      invFun := fun a => Matrix.of fun _ _ => a.coeffs
      left_inv := fun A => Matrix.ext fun i j => by fin_cases i; fin_cases j; rfl
      right_inv := fun _ => rfl }
  exact PMF.uniformOfFintype_map_equiv eMat

/-- **Query marginal = BFV ciphertext law**: for rank-1 `ModuleLWE`-style secret and error laws,
the `i`-th query ciphertext of the unified `flpsiQueryLaw` is distributed exactly as
`bfvCiphertextLaw (bfvPolyLaw S) (bfvPolyLaw E) (flpsiBitMsg t d (x i))`. -/
theorem flpsiQueryLaw_map_coord (t : ℕ) {d q n : ℕ} [NeZero q]
    (S E : PMF (Fin 1 → Fin d → ZMod q)) (x : Fin n → Bool) (i : Fin n) :
    (flpsiQueryLaw t (bfvPolyLaw S) (bfvPolyLaw E) x).map (fun sc => sc.2 i) =
      bfvCiphertextLaw (bfvPolyLaw S) (bfvPolyLaw E) (flpsiBitMsg t d (x i)) := by
  rw [bfvCiphertextLaw_eq_moduleLWE_map]
  unfold flpsiQueryLaw ModuleLWE.sampleLaw
  simp only [pmf_norm, PMF.map_bind, PMF.pure_map, PMF.bind_map]
  refine congrArg (PMF.bind S) (funext fun s => ?_)
  rw [iid_bind_eval _ i (fun a' => (PMF.iid (bfvPolyLaw E) n).bind fun e =>
      PMF.pure (a', a' * Negacyclic.ofCoeffs (s 0) + e i +
        bfvScalePlain (q := q) (flpsiBitMsg t d (x i))))]
  rw [← uniform_map_ofCoeffs_mat, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun A => ?_)
  rw [Function.comp_apply, iid_bind_eval _ i (fun e' => PMF.pure (Negacyclic.ofCoeffs (A 0 0),
      Negacyclic.ofCoeffs (A 0 0) * Negacyclic.ofCoeffs (s 0) + e' +
        bfvScalePlain (q := q) (flpsiBitMsg t d (x i))))]
  rw [bfvPolyLaw, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_)
  have hs : Negacyclic.ofCoeffs (ModuleLWE.sample A s e 0) =
      Negacyclic.ofCoeffs (A 0 0) * Negacyclic.ofCoeffs (s 0) + Negacyclic.ofCoeffs (e 0) := by
    ext j; simp [ModuleLWE.sample, moduleSISMap]
  simp only [bfvShiftCt, bfvPairToCtEquiv_apply, hs]

section ClientINDCPA

open Turing.MultiTapeTM

/-- **`flpsi_client_indcpa_advantage_le`** (concrete): any distinguisher `D` on the `i`-th query
ciphertext of the unified query law has advantage between query templates `x₀, x₁` bounded by
two rank-1 `ModuleLWE` advantages (direct reduction to `bfv_indcpa_advantage_le`). -/
theorem flpsi_client_indcpa_advantage_le (t : ℕ) {d q n : ℕ} [NeZero q]
    (S E : PMF (Fin 1 → Fin d → ZMod q)) (x₀ x₁ : Fin n → Bool) (i : Fin n)
    (D : RLWECt d q → ProbComp Bool) :
    Game.advantage
        ((flpsiQueryLaw t (bfvPolyLaw S) (bfvPolyLaw E) x₀).bind fun sc =>
          ProbComp.eval (D (sc.2 i)))
        ((flpsiQueryLaw t (bfvPolyLaw S) (bfvPolyLaw E) x₁).bind fun sc =>
          ProbComp.eval (D (sc.2 i))) ≤
      ModuleLWE.advantage S E (fun A b =>
        D (bfvShiftCt (bfvScalePlain (q := q) (flpsiBitMsg t d (x₀ i)))
          (bfvPairToCtEquiv d q (A, b)))) +
      ModuleLWE.advantage S E (fun A b =>
        D (bfvShiftCt (bfvScalePlain (q := q) (flpsiBitMsg t d (x₁ i)))
          (bfvPairToCtEquiv d q (A, b)))) := by
  have key : ∀ x : Fin n → Bool,
      ((flpsiQueryLaw t (bfvPolyLaw S) (bfvPolyLaw E) x).bind fun sc =>
          ProbComp.eval (D (sc.2 i))) =
        (bfvCiphertextLaw (bfvPolyLaw S) (bfvPolyLaw E) (flpsiBitMsg t d (x i))).bind
          fun ct => ProbComp.eval (D ct) := fun x => by
    rw [← flpsiQueryLaw_map_coord, PMF.bind_map]; rfl
  rw [key x₀, key x₁]
  exact bfv_indcpa_advantage_le S E _ _ D

/-- **`flpsi_client_indcpa`** (asymptotic): client query privacy reduces directly to
`bfv_indcpa_of_moduleLWE`: for query families `x₀, x₁` and coordinate `i`, the encoded `i`-th
query ciphertexts (`bfvEncodedEnsemble`, the encoding of `bfvCiphertextLaw`, which is the
`i`-th marginal of `flpsiQueryLaw` by `flpsiQueryLaw_map_coord`) are computationally
indistinguishable under rank-1 `DecisionModuleLWE`. -/
theorem flpsi_client_indcpa (d q t n : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (noise : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)))
    (x₀ x₁ : (κ : ℕ) → Fin (n κ) → Bool) (i : (κ : ℕ) → Fin (n κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ =>
      bfvScaledMsgCoeffs (q κ) (flpsiBitMsg (t κ) (d κ) (x₀ κ (i κ)))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ =>
      bfvScaledMsgCoeffs (q κ) (flpsiBitMsg (t κ) (d κ) (x₁ κ (i κ)))) encUnary (encList encNat))
    (hlwe : DecisionModuleLWE (fun _ => 1) (fun _ => 1) d q noise) :
    ComputationallyIndistinguishable
      (bfvEncodedEnsemble d q t
        (fun κ => bfvPolyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => bfvPolyLaw (PMF.pi fun _ : Fin 1 => noise κ))
        (fun κ => flpsiBitMsg (t κ) (d κ) (x₀ κ (i κ))))
      (bfvEncodedEnsemble d q t
        (fun κ => bfvPolyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => bfvPolyLaw (PMF.pi fun _ : Fin 1 => noise κ))
        (fun κ => flpsiBitMsg (t κ) (d κ) (x₁ κ (i κ)))) :=
  bfv_indcpa_of_moduleLWE d q t noise _ _ hq hm₀ hm₁ hlwe

end ClientINDCPA

/-! ## Section 7: Sharpness of the Uniform Mask and of Primality -/

open scoped ENNReal in
/-- **Unit-only masks leak**: for `a = d - j ≠ 0` in prime `ZMod t`, masking with
`r ← (ZMod t)ˣ` NEVER outputs `lbl` (`Pr[r * a + lbl = lbl] = 0`), whereas the uniform mask
`r ← ZMod t` outputs `lbl` with probability `1 / t`; unit-only masking is not perfectly hiding. -/
theorem flpsi_unitMask_leaks {t : ℕ} [Fact t.Prime] {a : ZMod t} (ha : a ≠ 0) (lbl : ZMod t) :
    (PMF.uniformOfFintype ((ZMod t)ˣ)).map (fun u : (ZMod t)ˣ => (u : ZMod t) * a + lbl) lbl = 0 ∧
      (PMF.uniformOfFintype (ZMod t)).map (fun r => r * a + lbl) lbl = (t : ℝ≥0∞)⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [PMF.apply_eq_zero_iff, PMF.support_map]
    rintro ⟨u, -, hu⟩
    have h0 : (u : ZMod t) = 0 ∨ a = 0 := by simpa using hu
    exact ha (h0.resolve_left (Units.ne_zero u))
  · rw [show (fun r => r * a + lbl) = ⇑((Equiv.mulRight₀ a ha).trans (Equiv.addRight lbl)) from
      rfl, PMF.uniformOfFintype_map_equiv, PMF.uniformOfFintype_apply, ZMod.card]

/-- **A zero mask releases the label at ANY distance**: with `r = 0`, `ct_{lbl,j}` decrypts to
`lbl` even when `hammingDist x y ≠ j` (so `r_j` must be random, never fixed). -/
theorem flpsi_zeroMask_releases_label {d t q n θ B : ℕ} [NeZero t] [NeZero q]
    (s : Negacyclic (ZMod q) d) (x y : Fin n → Bool) (ct : Fin n → RLWECt d q)
    (v : Fin n → Negacyclic ℤ d)
    (hct : ∀ i, BFVPhaseRel t s (ct i) (slotPoly (bitInt (x i))) (v i))
    (hv : ∀ i j, |(v i).coeffs j| ≤ B)
    (hq : 2 * (t * ((t - 1) * (n * B)) + bfvRem q t * ((t - 1) * (n + θ + 1))) < q)
    (lbl : ZMod t) (j : ℕ) (hj : j ≤ θ) :
    bfvDecrypt t s (flpsiLabelCt t (bfvHammingEval t y ct) 0 j lbl) = slotPoly lbl := by
  have hHD : hammingDist x y ≤ n := by simpa using hammingDist_le_card_fintype (x := x) (y := y)
  rw [bfvDecrypt_flpsiLabelCt (phaseRel_bfvHammingEval x y hct)
    (abs_coeffs_hammingNoise_le y hv) hHD hj hq, zero_mul, zero_add]

/-- **Composite `t` leaks**: in `ZMod 4` with nonzero `a = d - j = 2`, the masked output
`r * 2 + lbl` misses `lbl + 1` for EVERY `r`, so it is not uniform (the label's parity leaks). -/
theorem flpsi_composite_t_leaks (lbl : ZMod 4) :
    (2 : ZMod 4) ≠ 0 ∧ ∀ r : ZMod 4, r * 2 + lbl ≠ lbl + 1 := by
  refine ⟨by decide, ?_⟩
  revert lbl; decide

/-! ## Section 8: Concrete Non-Vacuity Witness -/

/-- **Witness** (`n = 8`, `θ = 1`, `t = 11` prime `> 8`, `k = 2`, `L = 4`, `q = 4096` with
`r_t = 4`, noise `B = 1`): for `x = 0⁸`, `y₁ = 10000000` (distance `1`), and `y₃ = 11100000`
(distance `3`): `FNMR(x, y₁) = (15/64)^4 < 0.004 < 1`; exact BFV label recovery at distance `1`;
and perfectly uniform label hiding at distance `3`. -/
theorem witness_flpsi_n8_theta1_t11_k2_L4 :
    let x : Fin 8 → Bool := fun _ => false
    let y₁ : Fin 8 → Bool := fun i => decide (i.val < 1)
    let y₃ : Fin 8 → Bool := fun i => decide (i.val < 3)
    hammingDist x y₁ = 1 ∧ hammingDist x y₃ = 3 ∧
    (flpsiFNMR 8 2 4 x y₁ = (15 / 64) ^ 4 ∧ ((15 : ℝ) / 64) ^ 4 < 0.004 ∧ (0.004 : ℝ) < 1) ∧
    (∀ (d : ℕ) (s : Negacyclic (ZMod 4096) d) (ct : Fin 8 → RLWECt d 4096)
      (v : Fin 8 → Negacyclic ℤ d),
      (∀ i, BFVPhaseRel 11 s (ct i) (slotPoly (bitInt (x i))) (v i)) →
      (∀ i j, |(v i).coeffs j| ≤ 1) → ∀ lbl : ZMod 11,
      (∀ resp ∈ (flpsiServerLaw 11 1 y₁ ct lbl).support, bfvDecrypt 11 s (resp 1) = slotPoly lbl) ∧
      (flpsiServerLaw 11 1 y₃ ct lbl).map (fun resp j => bfvDecrypt 11 s (resp j)) =
        (PMF.uniformOfFintype (Fin 2 → ZMod 11)).map fun u j => slotPoly (u j)) := by
  intro x y₁ y₃
  have h1 : hammingDist x y₁ = 1 := by decide
  have h3 : hammingDist x y₃ = 3 := by decide
  have hq : 2 * (11 * ((11 - 1) * (8 * 1)) + bfvRem 4096 11 * ((11 - 1) * (8 + 1 + 1))) < 4096 := by
    norm_num [bfvRem]
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  refine ⟨h1, h3, ⟨by rw [flpsiFNMR_eq, h1]; norm_num, by norm_num, by norm_num⟩,
    fun d s ct v hct hv lbl => ⟨?_, ?_⟩⟩
  · exact flpsi_label_correct s x y₁ ct v hct hv hq lbl 1 h1
  · exact flpsi_server_privacy s x y₃ ct v hct hv (by norm_num) hq lbl (by rw [h3]; norm_num)

end PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.FuzzyLabeled
