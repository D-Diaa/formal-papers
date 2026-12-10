/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Crypto.Computational.LWE.Module
public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.LWE
public import PaperLib.InformationTheory.Cryptography.RingLWE.AutomorphismKeySwitch
public import PaperLib.InformationTheory.Cryptography.RingLWE.InspiRING

import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.PPT
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HintlessPIR: Hintless Single-Server Computational PIR

Formalizes the HintlessPIR construction of Li, Micciancio, Raykova, and Schultz-Wu (CRYPTO 2024),
eliminating the large query-independent offline hint `H = D * A` (`r * n * w` bits) of SimplePIR
(Henzinger, Hong, Corrigan-Gibbs, Meiklejohn, and Vaikuntanathan, USENIX Security 2023) by
homomorphically evaluating the hint-secret product `H *ᵥ s` over the negacyclic ring
`R_Q = ℤ_Q[X] / (X^d + 1)` (`d = 2^m`, odd `Q > q = 2^w`):

1. **Parameters & BFV Rounding Decoder (`HintlessPIRParams`, `bfvRoundDecode`,
   `bfvRoundDecode_eq_of_bound`)**: bundles the outer SimplePIR parameters `(r, c, n, B, q = 2^w)`
   and inner RLWE parameters `(d = 2^m, Q)` with zero offline hint (`hintSize = 0`) and exact
   nearest-integer rounding modulo `q` from `ZMod Q` under `|2 * q * x - 2 * Q * m| < Q`.
2. **HintlessPIR Protocol & Exact Correctness (`hintlessQuery`, `hintlessAnswer`,
   `hintlessDecodeHint`, `hintlessDecode`, `hintlessPIR_correct`)**:
   - Client sends the SimplePIR LWE query `q_vec = A *ᵥ s + e + Δ · e_{j*}` together with `n`
     RLWE ciphertexts `ct_s k` encrypting the scaled secret coordinates `(Q / q) · s_k`.
   - Server keeps `H = simplePIRHint D A` locally (`hintSize = 0`), computes `ans = D *ᵥ q_vec`,
     and evaluates `ct_H b = ∑_{k < n} H_block b k * ct_s k` in `R_Q` using centered `ℤ`-lifts
     of `H` grouped into `⌈r / d⌉` blocks of `d` rows.
   - Client decrypts `ct_H (i* / d)` at slot `i* % d` via `bfvRoundDecode` to recover
     `(H *ᵥ s)[i*]` exactly, subtracts it from `ans[i*]`, and runs `lweDecodeBlock`.
   - `hintlessPIR_correct` proves exact recovery of `D (i*, j*)` under the explicit SimplePIR
     noise bound `2 * 2^B * (c * (2^B - 1) * B_e) < q` and RLWE noise bound
     `2 * q * (n * d * (q / 2) * B_rlwe + (Q % q) * n * B_s) < Q`.
3. **InspiRING LWE→RLWE Response Packing (`hintlessPackResponse`, `hintlessPackedPIR_correct`)**:
   composes `RingLWE.preprocessPack` and NTT-free `RingLWE.inspiringPack` with `bfvRoundDecode`
   and `simplePIROnline_correct` to recover `D (i*, j*)` from a 2-KSK InspiRING-packed RLWE
   hint-product response with explicit combined noise bound.
4. **Zero Offline Hint & Exact Online Communication (`hintlessPIR_zero_hint_comm`,
   `hintlessPIR_beats_itpir`)**: proves `hintSize = 0` (eliminating SimplePIR's `r * n * w`-bit
   offline hint), exact fixed-width serialized upload `c * w + 2 * n * d * Q.size`, download
   `r * w + 2 * numBlocks * d * Q.size`, total online communication
   `(r + c) * w + 2 * (n + numBlocks) * d * Q.size`, and strict IT-PIR separation.
5. **Query Privacy (`hintlessPIR_query_advantage_le`, `hintlessPIR_query_private`,
   `hintlessPIR_query_private_of_decisionModuleLWE`)**: two-hybrid reduction to `DecisionLWE`
   (hiding `j*` in `q_vec`, via `LWE.lean`) and rank-1 `DecisionModuleLWE` /
   `DecisionModuleLWEWith` (hiding `s` in `ct_s`), proving both concrete advantage bounds and
   asymptotic uniform strict-PPT computational indistinguishability.
6. **Non-Vacuity Witness (`witness_hintlessPIR_r4_c4_n2_d4`)**: concrete witness at
   `r = 4, c = 4, n = 2, d = 4, B = 1, q = 32, Q = 65537` verifying `hintlessPIR_correct`,
   `hintSize = 0`, and exact online communication `448` bits, plus an InspiRING-packed witness.

## Scope and modeling boundaries

* **Outer LWE & inner RLWE assumptions**: The direct HintlessPIR privacy proof reduces to standard
  `DecisionLWE` (modulus `2 ^ w κ`) and rank-1 `DecisionModuleLWE` / `DecisionModuleLWEWith`
  (odd modulus `Q κ`) with zero circular-security assumption; the optional InspiRING response
  packing layer inherits the 2-KSK algebraic phase and noise guarantees of `RingLWE.InspiRING`.
* **Fixed-width vs. framed wire encodings**: Exact online wire lengths in Section 4 use fixed-width
  binary encodings (`Matrix.toBinary` + `BitString.lowBits Q.size`), while the asymptotic PPT
  privacy ensembles in Section 5 use canonical prefix-free `encPair`/`encList` encodings matching
  upstream `ModuleLWE.encodeSample` and `LWE.realEnsemble`.

## References

* B. Li, D. Micciancio, M. Raykova, and M. Schultz-Wu, *Hintless Single-Server Private Information
  Retrieval*, Advances in Cryptology – CRYPTO 2024, LNCS 14926, pp. 183–217,
  doi:10.1007/978-3-031-68400-5_6.
* A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan,
  *One Server for the Price of Two: Simple and Fast Single-Server Private Information Retrieval*,
  32nd USENIX Security Symposium (USENIX Security 2023), pp. 3889–3905.
* O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*,
  Journal of the ACM 56(6) (2009), Article 34, pp. 1–40, doi:10.1145/1568318.1568324.
* V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*, Advances in Cryptology – EUROCRYPT 2010, LNCS 6110, pp. 1–23,
  doi:10.1007/978-3-642-13190-5_1.
* R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*, IEEE Symposium on Security and Privacy (S&P 2026), pp. 1463–1482,
  doi:10.1109/SP63933.2026.00061.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ComputationalPIR

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open PaperLib.InformationTheory.Cryptography.RingLWE
open scoped BigOperators _root_.Matrix ENNReal NNReal

/-! ### 1. Parameters and BFV Rounding Decoder -/

/-- Parameter bundle for HintlessPIR: outer SimplePIR matrix dimensions `(r, c)`, LWE secret
dimension `n`, block bit-width `B`, LWE modulus bit-width `w` (`q = 2 ^ w`), inner RLWE ring
degree exponent `m` (`d = 2 ^ m`), and inner RLWE ciphertext modulus `Q`. -/
structure HintlessPIRParams where
  /-- Number of database rows `r`. -/
  r : ℕ
  /-- Number of database columns `c`. -/
  c : ℕ
  /-- Outer SimplePIR LWE secret dimension `n`. -/
  n : ℕ
  /-- Plaintext block bit-width `B` (entries live in `Fin (2 ^ B)`). -/
  B : ℕ
  /-- Outer SimplePIR modulus bit-width `w`, giving `q = 2 ^ w`. -/
  w : ℕ
  /-- Inner RLWE degree exponent `m`, giving `d = 2 ^ m`. -/
  m : ℕ
  /-- Inner RLWE ciphertext modulus `Q` (odd, `2 ^ w < Q`). -/
  Q : ℕ

/-- Outer SimplePIR LWE modulus `q = 2 ^ w`. -/
abbrev HintlessPIRParams.q (P : HintlessPIRParams) : ℕ := 2 ^ P.w

/-- Inner RLWE negacyclic ring degree `d = 2 ^ m`. -/
abbrev HintlessPIRParams.d (P : HintlessPIRParams) : ℕ := 2 ^ P.m

/-- Number of `d`-row RLWE ciphertext blocks needed to cover all `r` rows of `H = D * A`. -/
@[expose] def HintlessPIRParams.numBlocks (P : HintlessPIRParams) : ℕ := (P.r + P.d - 1) / P.d

/-- BFV plaintext scaling factor `Δ_Q = ⌊Q / q⌋` embedding `ZMod q` into `ZMod Q`. -/
@[expose] def HintlessPIRParams.rlweScale (P : HintlessPIRParams) : ℕ := P.Q / P.q

/-- Offline client hint size of HintlessPIR: identically `0` bits, since `H = D * A` stays on
the server and is evaluated homomorphically online. -/
@[expose] def HintlessPIRParams.hintSize (_P : HintlessPIRParams) : ℕ := 0

/-- Structural validity conditions on `HintlessPIRParams`: `B < w`, `2 ≤ m` (`d = 2^m ≥ 4`),
odd inner RLWE modulus `Q`, and `q = 2 ^ w < Q`. -/
@[expose] def HintlessPIRParams.Valid (P : HintlessPIRParams) : Prop :=
  P.B < P.w ∧ 2 ≤ P.m ∧ Odd P.Q ∧ P.q < P.Q

theorem HintlessPIRParams.d_pos (P : HintlessPIRParams) : 0 < P.d := Nat.two_pow_pos P.m

theorem HintlessPIRParams.q_pos (P : HintlessPIRParams) : 0 < P.q := Nat.two_pow_pos P.w

theorem HintlessPIRParams.neZero_Q {P : HintlessPIRParams} (h : P.Valid) : NeZero P.Q :=
  ⟨by have := P.q_pos; have := h.2.2.2; omega⟩

theorem HintlessPIRParams.row_div_lt_numBlocks (P : HintlessPIRParams) (i : Fin P.r) :
    i.val / P.d < P.numBlocks := by
  have hd : 0 < P.d := P.d_pos
  have h1 : i.val + P.d ≤ P.r + P.d - 1 := by omega
  have h2 := (Nat.add_div_right i.val hd).symm
  have h3 := Nat.div_le_div_right (c := P.d) h1
  unfold HintlessPIRParams.numBlocks; omega

/-- BFV nearest-integer rounding decoder mapping a canonical residue `val : ℕ` modulo `Q` back to
`[0, q)`: computes `⌊(2 * q * val + Q) / (2 * Q)⌋ mod q` (totalized to `0` when `Q = 0`). -/
@[expose] def bfvRoundDecode (Q q val : ℕ) : ℕ :=
  if Q = 0 then 0 else ((2 * q * val + Q) / (2 * Q)) % q

theorem bfvRoundDecode_lt {Q q : ℕ} (hq : 0 < q) (val : ℕ) : bfvRoundDecode Q q val < q := by
  unfold bfvRoundDecode; split_ifs; · exact hq
  · exact Nat.mod_lt _ hq

private theorem nat_div_eq_of_tight_bounds {a b k : ℕ} (hb : 0 < b) (hlo : k * b ≤ a)
    (hhi : a < (k + 1) * b) : a / b = k :=
  le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).mpr hhi))
    ((Nat.le_div_iff_mul_le hb).mpr hlo)

/-- **Exact BFV rounding recovery**: for `Q > 0`, `q > 0`, `m < q`, and any integer `x : ℤ`
satisfying `|2 * q * x - 2 * Q * m| < Q`, `bfvRoundDecode Q q` recovers `m` from the canonical
residue `(x : ZMod Q).val` (uniformly covering wrap-around modulo `Q`). -/
theorem bfvRoundDecode_eq_of_bound {Q q m : ℕ} [NeZero Q] {x : ℤ} (hq : 0 < q) (hm : m < q)
    (hbound : |2 * (q : ℤ) * x - 2 * (Q : ℤ) * (m : ℤ)| < (Q : ℤ)) :
    bfvRoundDecode Q q (x : ZMod Q).val = m := by
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  simp only [bfvRoundDecode, NeZero.ne Q, ↓reduceIte]
  set y : ℕ := (x : ZMod Q).val
  have hdvd : (Q : ℤ) ∣ (y : ℤ) - x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, show ((y : ℤ) : ZMod Q) = (x : ZMod Q)
      by simp [y], sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have hy : (y : ℤ) = x + (Q : ℤ) * k := by linarith
  have ⟨hloZ, hhiZ⟩ := abs_lt.mp hbound
  have hident : 2 * (q : ℤ) * (y : ℤ) + (Q : ℤ) =
      2 * (Q : ℤ) * ((m : ℤ) + k * (q : ℤ)) +
        (2 * (q : ℤ) * x - 2 * (Q : ℤ) * (m : ℤ)) + (Q : ℤ) := by rw [hy]; ring
  have hQ_z : (0 : ℤ) < (Q : ℤ) := Int.natCast_pos.mpr hQpos
  have h2y_pos : (0 : ℤ) < 2 * (q : ℤ) * (y : ℤ) + (Q : ℤ) := by positivity
  have hmk_nonneg : (0 : ℤ) ≤ (m : ℤ) + k * (q : ℤ) := by
    have : (0 : ℤ) < (m : ℤ) + k * (q : ℤ) + 1 := by nlinarith
    omega
  set N : ℕ := ((m : ℤ) + k * (q : ℤ)).toNat
  have hN : (N : ℤ) = (m : ℤ) + k * (q : ℤ) := Int.toNat_of_nonneg hmk_nonneg
  have hloN : N * (2 * Q) ≤ 2 * q * y + Q := by
    exact_mod_cast (show ((N * (2 * Q) : ℕ) : ℤ) ≤ ((2 * q * y + Q : ℕ) : ℤ) by
      push_cast; rw [hN]; linarith)
  have hhiN : 2 * q * y + Q < (N + 1) * (2 * Q) := by
    exact_mod_cast (show ((2 * q * y + Q : ℕ) : ℤ) < (((N + 1) * (2 * Q) : ℕ) : ℤ) by
      push_cast; rw [hN]; linarith)
  rw [nat_div_eq_of_tight_bounds (by omega : 0 < 2 * Q) hloN hhiN]
  have hmodZ : ((N % q : ℕ) : ℤ) = (m : ℤ) := by
    rw [Int.natCast_emod, hN, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (Int.natCast_nonneg m) (Int.ofNat_lt.mpr hm)]
  exact_mod_cast hmodZ

/-! ### 2. Deterministic HintlessPIR Protocol and Exact Correctness -/

/-- A HintlessPIR client query consisting of the SimplePIR LWE query vector `qVec` and `n` RLWE
ciphertexts `ctS` encrypting the scaled LWE secret coordinates `(Q / q) · s_k`. -/
structure HintlessQuery (P : HintlessPIRParams) where
  /-- Outer SimplePIR online query vector `q_vec = A *ᵥ s + e + Δ · e_{j*}`. -/
  qVec : Fin P.c → ZMod P.q
  /-- Inner RLWE encryptions of the `n` coordinates of the LWE secret `s`. -/
  ctS : Fin P.n → RLWECt P.d P.Q

/-- A HintlessPIR server response consisting of the SimplePIR answer vector `ans = D *ᵥ q_vec`
and `numBlocks` packed RLWE ciphertexts encrypting the rows of `H *ᵥ s`. -/
structure HintlessAnswer (P : HintlessPIRParams) where
  /-- Outer SimplePIR answer vector `ans = D *ᵥ q_vec`. -/
  ans : Fin P.r → ZMod P.q
  /-- Inner homomorphic hint-secret RLWE ciphertexts `ct_H b = ∑_k H_block b k * ct_s k`. -/
  ctH : Fin P.numBlocks → RLWECt P.d P.Q

/-- Centered integer polynomial representing block `b : Fin P.numBlocks` of column `k : Fin P.n`
of the server-side SimplePIR hint `H : Matrix (Fin P.r) (Fin P.n) (ZMod P.q)`: slot `t : Fin P.d`
holds `(H (b * d + t) k).valMinAbs` (zero-padded past `P.r`). -/
@[expose] def hintBlockPoly (P : HintlessPIRParams)
    (H : _root_.Matrix (Fin P.r) (Fin P.n) (ZMod P.q))
    (b : Fin P.numBlocks) (k : Fin P.n) : Negacyclic ℤ P.d :=
  Negacyclic.ofCoeffs fun t : Fin P.d =>
    if h : b.val * P.d + t.val < P.r then
      (H ⟨b.val * P.d + t.val, h⟩ k).valMinAbs
    else 0

/-- Every coefficient of `hintBlockPoly P H b k` has absolute value at most `P.q / 2`. -/
theorem abs_coeffs_hintBlockPoly_le (P : HintlessPIRParams)
    (H : _root_.Matrix (Fin P.r) (Fin P.n) (ZMod P.q))
    (b : Fin P.numBlocks) (k : Fin P.n) (t : Fin P.d) :
    |(hintBlockPoly P H b k).coeffs t| ≤ (P.q / 2 : ℕ) := by
  simp only [hintBlockPoly, Negacyclic.coeffs_ofCoeffs]
  split_ifs with h
  · have hle : (H ⟨b.val * P.d + t.val, h⟩ k).valMinAbs.natAbs ≤ P.q / 2 :=
      ZMod.natAbs_valMinAbs_le _
    rw [← Int.natCast_natAbs]
    exact_mod_cast hle
  · simp only [abs_zero]
    exact Int.natCast_nonneg _

/-- At the block `i / d` and slot `i % d` for any row `i : Fin P.r`, `hintBlockPoly` reduces
modulo `P.q` to `H i k`. -/
theorem hintBlockPoly_cast_eq (P : HintlessPIRParams)
    (H : _root_.Matrix (Fin P.r) (Fin P.n) (ZMod P.q)) (i : Fin P.r) (k : Fin P.n) :
    ((hintBlockPoly P H ⟨i.val / P.d, P.row_div_lt_numBlocks i⟩ k).coeffs
      ⟨i.val % P.d, Nat.mod_lt _ P.d_pos⟩ : ZMod P.q) = H i k := by
  have hidx : i.val / P.d * P.d + i.val % P.d = i.val := by
    rw [mul_comm]; exact Nat.div_add_mod i.val P.d
  have hlt : i.val / P.d * P.d + i.val % P.d < P.r := by omega
  simp only [hintBlockPoly, Negacyclic.coeffs_ofCoeffs, dite_eq_left hlt]
  have hfin : (⟨i.val / P.d * P.d + i.val % P.d, hlt⟩ : Fin P.r) = i := Fin.ext hidx
  rw [hfin]
  exact ZMod.coe_valMinAbs (H i k)

/-- Deterministic HintlessPIR query generator: pairs the SimplePIR online query vector
`simplePIROnlineQuery P.B A s e j` with `n` RLWE encryptions of the scaled secret coordinates
`(P.rlweScale : ZMod P.Q) · s_int k` under RLWE secret `s_rlwe`. -/
@[expose] def hintlessQuery (P : HintlessPIRParams)
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (s : Fin P.n → ZMod P.q) (s_int : Fin P.n → ℤ) (e : Fin P.c → ℤ) (j : Fin P.c)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (a_rlwe : Fin P.n → Negacyclic (ZMod P.Q) P.d)
    (e_rlwe : Fin P.n → Negacyclic ℤ P.d) : HintlessQuery P where
  qVec := simplePIROnlineQuery P.B A s e j
  ctS k :=
    (a_rlwe k,
      a_rlwe k * s_rlwe +
        algebraMap (ZMod P.Q) (Negacyclic (ZMod P.Q) P.d)
          ((P.rlweScale : ZMod P.Q) * (s_int k : ZMod P.Q)) +
        castPoly (e_rlwe k))

/-- Deterministic HintlessPIR server answer generator: keeps `H = simplePIRHint D A` locally
(`hintSize = 0`), evaluates the SimplePIR answer `ans = D *ᵥ q_vec`, and homomorphically computes
the packed hint-secret products `ct_H b = ∑_{k < n} H_block b k * ct_s k` over `R_Q`. -/
@[expose] def hintlessAnswer (P : HintlessPIRParams)
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (query : HintlessQuery P) : HintlessAnswer P :=
  let H := simplePIRHint D A
  { ans := simplePIROnlineAnswer D query.qVec
    ctH := fun b =>
      ∑ k : Fin P.n,
        (castPoly (hintBlockPoly P H b k) * (query.ctS k).1,
          castPoly (hintBlockPoly P H b k) * (query.ctS k).2) }

/-- Decrypt block `i / d` at slot `i % d` of the RLWE hint-product ciphertexts `ctH` via
`bfvRoundDecode P.Q P.q` to recover `(H *ᵥ s) i : ZMod P.q`. -/
@[expose] def hintlessDecodeHint (P : HintlessPIRParams)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (ctH : Fin P.numBlocks → RLWECt P.d P.Q) (i : Fin P.r) : ZMod P.q :=
  let b : Fin P.numBlocks := ⟨i.val / P.d, P.row_div_lt_numBlocks i⟩
  let t : Fin P.d := ⟨i.val % P.d, Nat.mod_lt _ P.d_pos⟩
  (bfvRoundDecode P.Q P.q ((rlwePhase s_rlwe (ctH b)).coeffs t).val : ZMod P.q)

/-- Client-side HintlessPIR reconstruction: recovers `(H *ᵥ s) i` from `answer.ctH` via
`hintlessDecodeHint`, subtracts it from `answer.ans i`, and rounds with `lweDecodeBlock`. -/
@[expose] def hintlessDecode (P : HintlessPIRParams)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (answer : HintlessAnswer P) (i : Fin P.r) : Fin (2 ^ P.B) :=
  let res := (answer.ans i - hintlessDecodeHint P s_rlwe answer.ctH i).val
  ⟨lweDecodeBlock P.w P.B res, lweDecodeBlock_lt P.w P.B res⟩

private theorem rlwePhase_sum_hint {d Q : ℕ} {ι : Type*} (S : Finset ι)
    (s : Negacyclic (ZMod Q) d) (f : ι → RLWECt d Q) :
    rlwePhase s (∑ k ∈ S, f k) = ∑ k ∈ S, rlwePhase s (f k) :=
  map_sum (⟨⟨rlwePhase s, rlwePhase_zero s⟩, rlwePhase_add s⟩ :
    RLWECt d Q →+ Negacyclic (ZMod Q) d) f S

/-- **Exact homomorphic hint-product recovery**: under the RLWE noise bound
`2 * q * (n * d * (q / 2) * B_rlwe + (Q % q) * n * B_s) < Q`, decrypting `ct_H` recovers the exact
SimplePIR hint-secret coordinate `(simplePIRHint D A *ᵥ s) i` modulo `q`. -/
theorem hintlessDecodeHint_eq (P : HintlessPIRParams) [NeZero P.Q]
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (s : Fin P.n → ZMod P.q) (s_int : Fin P.n → ℤ) (e : Fin P.c → ℤ) (j : Fin P.c)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (a_rlwe : Fin P.n → Negacyclic (ZMod P.Q) P.d)
    (e_rlwe : Fin P.n → Negacyclic ℤ P.d)
    (i : Fin P.r) (B_s B_rlwe : ℕ)
    (hs_cast : ∀ k, (s_int k : ZMod P.q) = s k)
    (hs_bound : ∀ k, |s_int k| ≤ B_s)
    (he_rlwe : ∀ k t, |(e_rlwe k).coeffs t| ≤ B_rlwe)
    (hQ_noise :
      2 * P.q * (P.n * P.d * (P.q / 2) * B_rlwe + (P.Q % P.q) * P.n * B_s) < P.Q) :
    hintlessDecodeHint P s_rlwe
      (hintlessAnswer P D A
        (hintlessQuery P A s s_int e j s_rlwe a_rlwe e_rlwe)).ctH i =
      (simplePIRHint D A *ᵥ s) i := by
  set H := simplePIRHint D A
  set b : Fin P.numBlocks := ⟨i.val / P.d, P.row_div_lt_numBlocks i⟩
  set t : Fin P.d := ⟨i.val % P.d, Nat.mod_lt _ P.d_pos⟩
  set M : ℤ := ∑ k : Fin P.n, (hintBlockPoly P H b k).coeffs t * s_int k
  set e_prod : ℤ := (ksNoise (fun k => hintBlockPoly P H b k) e_rlwe).coeffs t
  set m_val : ℕ := ((H *ᵥ s) i).val
  have hphase_ctS : ∀ k : Fin P.n,
      rlwePhase s_rlwe ((hintlessQuery P A s s_int e j s_rlwe a_rlwe e_rlwe).ctS k) =
        algebraMap (ZMod P.Q) (Negacyclic (ZMod P.Q) P.d)
          ((P.rlweScale : ZMod P.Q) * (s_int k : ZMod P.Q)) + castPoly (e_rlwe k) := by
    intro k
    simp only [hintlessQuery, rlwePhase]
    ring
  have hphase_ctH :
      (rlwePhase s_rlwe
        ((hintlessAnswer P D A
          (hintlessQuery P A s s_int e j s_rlwe a_rlwe e_rlwe)).ctH b)).coeffs t =
        (((P.rlweScale : ℤ) * M + e_prod : ℤ) : ZMod P.Q) := by
    have hsum :
        rlwePhase s_rlwe
          ((hintlessAnswer P D A
            (hintlessQuery P A s s_int e j s_rlwe a_rlwe e_rlwe)).ctH b) =
          ∑ k : Fin P.n,
            (((P.rlweScale : ZMod P.Q) * (s_int k : ZMod P.Q)) •
                castPoly (hintBlockPoly P H b k) +
              castPoly (hintBlockPoly P H b k * e_rlwe k)) := by
      simp only [hintlessAnswer]
      rw [rlwePhase_sum_hint]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [rlwePhase_mul_const, hphase_ctS k, mul_add, Algebra.algebraMap_eq_smul_one,
        mul_smul_comm, mul_one, map_mul]
    rw [hsum, Finset.sum_add_distrib, Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_sum,
      Negacyclic.coeffs_sum, Finset.sum_apply, Finset.sum_apply]
    simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, coeffs_castPoly, M, e_prod,
      ksNoise, Negacyclic.coeffs_sum, Finset.sum_apply]
    push_cast
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  have hM_mod : (M : ZMod P.q) = (m_val : ZMod P.q) := by
    have hm_eq : (m_val : ZMod P.q) = (H *ᵥ s) i := ZMod.natCast_zmod_val _
    rw [hm_eq, _root_.Matrix.mulVec, dotProduct]
    simp only [M, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hintBlockPoly_cast_eq P H i k, hs_cast k]
  have hdvd : (P.q : ℤ) ∣ M - (m_val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hM_mod]
  obtain ⟨u, hu⟩ := hdvd
  have hM_eq : M = (m_val : ℤ) + (P.q : ℤ) * u := by linarith
  set x' : ℤ := (P.rlweScale : ℤ) * M + e_prod - u * (P.Q : ℤ)
  have hx'_mod : (x' : ZMod P.Q) = (((P.rlweScale : ℤ) * M + e_prod : ℤ) : ZMod P.Q) := by
    simp [x']
  have hdivmod_nat : P.q * P.rlweScale + P.Q % P.q = P.Q := by
    rw [HintlessPIRParams.rlweScale, mul_comm]; exact Nat.div_add_mod' P.Q P.q
  have hdivmod : (P.q : ℤ) * (P.rlweScale : ℤ) + ((P.Q % P.q : ℕ) : ℤ) = (P.Q : ℤ) := by
    exact_mod_cast hdivmod_nat
  have hdiff :
      2 * (P.q : ℤ) * x' - 2 * (P.Q : ℤ) * (m_val : ℤ) =
        2 * (P.q : ℤ) * e_prod - 2 * ((P.Q % P.q : ℕ) : ℤ) * M := by
    have hq_u : (P.q : ℤ) * u = M - (m_val : ℤ) := by linarith
    have hQ_scale : (P.q : ℤ) * (P.rlweScale : ℤ) = (P.Q : ℤ) - ((P.Q % P.q : ℕ) : ℤ) := by
      linarith
    calc 2 * (P.q : ℤ) * x' - 2 * (P.Q : ℤ) * (m_val : ℤ)
        = 2 * ((P.q : ℤ) * (P.rlweScale : ℤ)) * M + 2 * (P.q : ℤ) * e_prod -
            2 * ((P.q : ℤ) * u) * (P.Q : ℤ) - 2 * (P.Q : ℤ) * (m_val : ℤ) := by
          simp only [x']; ring
      _ = 2 * ((P.Q : ℤ) - ((P.Q % P.q : ℕ) : ℤ)) * M + 2 * (P.q : ℤ) * e_prod -
            2 * (M - (m_val : ℤ)) * (P.Q : ℤ) - 2 * (P.Q : ℤ) * (m_val : ℤ) := by
          rw [hQ_scale, hq_u]
      _ = 2 * (P.q : ℤ) * e_prod - 2 * ((P.Q % P.q : ℕ) : ℤ) * M := by ring
  have he_prod_le : |e_prod| ≤ (P.n : ℤ) * (P.d : ℤ) * ((P.q / 2 : ℕ) : ℤ) * (B_rlwe : ℤ) := by
    simpa [e_prod] using abs_ksNoise_le (abs_coeffs_hintBlockPoly_le P H b) he_rlwe t
  have hM_le : |M| ≤ (P.n : ℤ) * ((P.q / 2 : ℕ) : ℤ) * (B_s : ℤ) := by
    calc |M|
        ≤ ∑ k : Fin P.n, |(hintBlockPoly P H b k).coeffs t * s_int k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin P.n, ((P.q / 2 : ℕ) : ℤ) * (B_s : ℤ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          exact mul_le_mul (abs_coeffs_hintBlockPoly_le P H b k t) (hs_bound k) (abs_nonneg _)
            (Int.natCast_nonneg _)
      _ = (P.n : ℤ) * ((P.q / 2 : ℕ) : ℤ) * (B_s : ℤ) := by
          simp [Finset.sum_const, mul_assoc]
  have h2div : 2 * ((P.q / 2 : ℕ) : ℤ) ≤ (P.q : ℤ) := by
    exact_mod_cast Nat.mul_div_le P.q 2
  have hbound : |2 * (P.q : ℤ) * x' - 2 * (P.Q : ℤ) * (m_val : ℤ)| < (P.Q : ℤ) := by
    rw [hdiff]
    have hsub := abs_sub (2 * (P.q : ℤ) * e_prod) (2 * ((P.Q % P.q : ℕ) : ℤ) * M)
    have ha1 : |2 * (P.q : ℤ) * e_prod| = 2 * (P.q : ℤ) * |e_prod| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * (P.q : ℤ))]
    have ha2 : |2 * ((P.Q % P.q : ℕ) : ℤ) * M| = 2 * ((P.Q % P.q : ℕ) : ℤ) * |M| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * ((P.Q % P.q : ℕ) : ℤ))]
    have h2 : 2 * (P.q : ℤ) * |e_prod| ≤
        2 * (P.q : ℤ) * ((P.n : ℤ) * (P.d : ℤ) * ((P.q / 2 : ℕ) : ℤ) * (B_rlwe : ℤ)) :=
      mul_le_mul_of_nonneg_left he_prod_le (by positivity)
    have h3 : 2 * ((P.Q % P.q : ℕ) : ℤ) * |M| ≤
        2 * (P.q : ℤ) * (((P.Q % P.q : ℕ) : ℤ) * (P.n : ℤ) * (B_s : ℤ)) := by
      have hM_mul := mul_le_mul_of_nonneg_left hM_le
        (by positivity : (0 : ℤ) ≤ 2 * ((P.Q % P.q : ℕ) : ℤ))
      have hq_le := mul_le_mul_of_nonneg_right h2div
        (by positivity : (0 : ℤ) ≤ ((P.Q % P.q : ℕ) : ℤ) * (P.n : ℤ) * (B_s : ℤ))
      have hnn : (0 : ℤ) ≤ (P.q : ℤ) * (((P.Q % P.q : ℕ) : ℤ) * (P.n : ℤ) * (B_s : ℤ)) := by
        positivity
      linarith [show 2 * ((P.Q % P.q : ℕ) : ℤ) * ((P.n : ℤ) * ((P.q / 2 : ℕ) : ℤ) * (B_s : ℤ)) =
          (2 * ((P.q / 2 : ℕ) : ℤ)) * (((P.Q % P.q : ℕ) : ℤ) * (P.n : ℤ) * (B_s : ℤ)) by ring]
    have hQ_z :
        2 * (P.q : ℤ) * ((P.n : ℤ) * (P.d : ℤ) * ((P.q / 2 : ℕ) : ℤ) * (B_rlwe : ℤ) +
          ((P.Q % P.q : ℕ) : ℤ) * (P.n : ℤ) * (B_s : ℤ)) < (P.Q : ℤ) := by
      exact_mod_cast hQ_noise
    linarith
  have hdec : bfvRoundDecode P.Q P.q (x' : ZMod P.Q).val = m_val :=
    bfvRoundDecode_eq_of_bound P.q_pos (ZMod.val_lt ((H *ᵥ s) i)) hbound
  unfold hintlessDecodeHint
  change (bfvRoundDecode P.Q P.q ((rlwePhase s_rlwe
      ((hintlessAnswer P D A
        (hintlessQuery P A s s_int e j s_rlwe a_rlwe e_rlwe)).ctH b)).coeffs t).val :
      ZMod P.q) = (H *ᵥ s) i
  rw [hphase_ctH, ← hx'_mod, hdec]
  exact ZMod.natCast_zmod_val ((H *ᵥ s) i)

/-- **Exact correctness of HintlessPIR (`hintlessPIR_correct`)**: under the outer SimplePIR noise
bound `2 * 2^B * (c * (2^B - 1) * B_e) < q` and the inner RLWE noise bound
`2 * q * (n * d * (q / 2) * B_rlwe + (Q % q) * n * B_s) < Q`, the client recovers the exact
database entry `D (i, j)` with zero offline hint. -/
theorem hintlessPIR_correct (P : HintlessPIRParams) [NeZero P.Q]
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (s : Fin P.n → ZMod P.q) (s_int : Fin P.n → ℤ) (e : Fin P.c → ℤ)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (a_rlwe : Fin P.n → Negacyclic (ZMod P.Q) P.d)
    (e_rlwe : Fin P.n → Negacyclic ℤ P.d)
    (i : Fin P.r) (j : Fin P.c) (B_e B_s B_rlwe : ℕ)
    (hBw : P.B < P.w)
    (he : ∀ k, (e k).natAbs ≤ B_e)
    (hs_cast : ∀ k, (s_int k : ZMod P.q) = s k)
    (hs_bound : ∀ k, |s_int k| ≤ B_s)
    (he_rlwe : ∀ k t, |(e_rlwe k).coeffs t| ≤ B_rlwe)
    (hLWE_noise : 2 * 2 ^ P.B * (P.c * (2 ^ P.B - 1) * B_e) < P.q)
    (hQ_noise :
      2 * P.q * (P.n * P.d * (P.q / 2) * B_rlwe + (P.Q % P.q) * P.n * B_s) < P.Q) :
    hintlessDecode P s_rlwe
      (hintlessAnswer P D A
        (hintlessQuery P A s s_int e j s_rlwe a_rlwe e_rlwe)) i = D (i, j) := by
  have hhint := hintlessDecodeHint_eq P D A s s_int e j s_rlwe a_rlwe e_rlwe i B_s B_rlwe
    hs_cast hs_bound he_rlwe hQ_noise
  have hLWE_noise' : 2 ^ (P.B + 1) * (P.c * (2 ^ P.B - 1) * B_e) < 2 ^ P.w := by
    have hpow : 2 ^ (P.B + 1) = 2 * 2 ^ P.B := by rw [pow_succ, mul_comm]
    simpa [hpow] using hLWE_noise
  apply Fin.ext
  dsimp only [hintlessDecode]
  rw [hhint]
  exact congrArg Fin.val (simplePIROnline_correct D A s e i j hBw he hLWE_noise')

/-! ### 3. InspiRING 2-KSK LWE→RLWE Response Packing -/

/-- Pack `d = 2^m` scalar LWE hint-product ciphertexts `(a_t, b_t)` over `ZMod Q` into a single
RLWE ciphertext via offline CRS preprocessing `preprocessPack` followed by NTT-free single-addition
`inspiringPack`. -/
@[expose] def hintlessPackResponse (P : HintlessPIRParams) {ℓ : ℕ} (b_dec : ℕ)
    (a_crs : Fin P.d → Fin P.d → ZMod P.Q) (kb : InspiRINGKeyBundle P.d P.Q ℓ)
    (b_online : Fin P.d → ZMod P.Q) : RLWECt P.d P.Q :=
  inspiringPack (preprocessPack b_dec a_crs kb) b_online

/-- **Correctness of HintlessPIR with InspiRING LWE→RLWE response packing**: given `d` scalar LWE
encryptions `(a_crs t, b_online t)` of `(Q / q) · (H *ᵥ s)_{b*d + t} + e_slot t` under
`s_rlwe.coeffs`, offline `preprocessPack` + online NTT-free `inspiringPack` followed by
`bfvRoundDecode` and `lweDecodeBlock` recovers the exact database entry `D (i, j)`. -/
theorem hintlessPackedPIR_correct (P : HintlessPIRParams) {ℓ B_u B_ksk B_slot B_e : ℕ}
    [NeZero P.Q] (hValid : P.Valid) (b_dec : ℕ)
    (hQ_decomp : P.Q ≤ 2 ^ (ℓ * b_dec)) (hBu : 2 ^ b_dec ≤ B_u)
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (s : Fin P.n → ZMod P.q) (e : Fin P.c → ℤ) (i : Fin P.r) (j : Fin P.c)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (kb : InspiRINGKeyBundle P.d P.Q ℓ)
    (e5 eNeg : Fin ℓ → Negacyclic ℤ P.d)
    (hkb : IsInspiRINGKeyBundle b_dec s_rlwe kb e5 eNeg)
    (he5 : ∀ r t, |(e5 r).coeffs t| ≤ B_ksk)
    (heNeg : ∀ r t, |(eNeg r).coeffs t| ≤ B_ksk)
    (a_crs : Fin P.d → Fin P.d → ZMod P.Q)
    (b_online : Fin P.d → ZMod P.Q)
    (e_slot : ℤ)
    (hslot :
      let t : Fin P.d := ⟨i.val % P.d, Nat.mod_lt _ P.d_pos⟩
      b_online t - a_crs t ⬝ᵥ s_rlwe.coeffs =
        (((P.rlweScale : ℤ) * (((simplePIRHint D A *ᵥ s) i).val : ℤ) + e_slot : ℤ) : ZMod P.Q))
    (he_slot : |e_slot| ≤ B_slot)
    (he : ∀ k, (e k).natAbs ≤ B_e)
    (hLWE_noise : 2 * 2 ^ P.B * (P.c * (2 ^ P.B - 1) * B_e) < P.q)
    (hPack_noise :
      2 * P.q * (B_slot + inspiringPackNoiseBound P.m ℓ B_u B_ksk) +
        2 * (P.Q % P.q) * (P.q - 1) < P.Q) :
    let ct_packed := hintlessPackResponse P b_dec a_crs kb b_online
    let t : Fin P.d := ⟨i.val % P.d, Nat.mod_lt _ P.d_pos⟩
    let hint_rec : ZMod P.q :=
      (bfvRoundDecode P.Q P.q ((rlwePhase s_rlwe ct_packed).coeffs t).val : ZMod P.q)
    let ans := simplePIROnlineAnswer D (simplePIROnlineQuery P.B A s e j)
    let res := (ans i - hint_rec).val
    (⟨lweDecodeBlock P.w P.B res, lweDecodeBlock_lt P.w P.B res⟩ : Fin (2 ^ P.B)) = D (i, j) := by
  dsimp only
  set t : Fin P.d := ⟨i.val % P.d, Nat.mod_lt _ P.d_pos⟩
  set m_val : ℕ := ((simplePIRHint D A *ᵥ s) i).val
  have ⟨hphase, hnoise⟩ :=
    inspiringPack_phase_and_noise_le hValid.2.1 hValid.2.2.1 b_dec hQ_decomp hBu
      s_rlwe kb e5 eNeg hkb he5 heNeg a_crs b_online
  set e_pack := inspiringPackNoise b_dec a_crs kb e5 eNeg
  have hcoeff :
      (rlwePhase s_rlwe (hintlessPackResponse P b_dec a_crs kb b_online)).coeffs t =
        (((P.rlweScale : ℤ) * (m_val : ℤ) + (e_slot + e_pack.coeffs t) : ℤ) : ZMod P.Q) := by
    unfold hintlessPackResponse
    rw [hphase, Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_ofCoeffs,
      coeffs_castPoly, hslot]
    push_cast
    ring
  have hdivmod_nat : P.q * P.rlweScale + P.Q % P.q = P.Q := by
    rw [HintlessPIRParams.rlweScale, mul_comm]; exact Nat.div_add_mod' P.Q P.q
  have hdivmod : (P.q : ℤ) * (P.rlweScale : ℤ) + ((P.Q % P.q : ℕ) : ℤ) = (P.Q : ℤ) := by
    exact_mod_cast hdivmod_nat
  set x : ℤ := (P.rlweScale : ℤ) * (m_val : ℤ) + (e_slot + e_pack.coeffs t)
  have hdiff :
      2 * (P.q : ℤ) * x - 2 * (P.Q : ℤ) * (m_val : ℤ) =
        2 * (P.q : ℤ) * (e_slot + e_pack.coeffs t) - 2 * ((P.Q % P.q : ℕ) : ℤ) * (m_val : ℤ) := by
    have hQ_eq : (P.Q : ℤ) = (P.q : ℤ) * (P.rlweScale : ℤ) + ((P.Q % P.q : ℕ) : ℤ) := hdivmod.symm
    rw [hQ_eq]
    simp only [x]
    ring
  have hm_lt : m_val < P.q := ZMod.val_lt _
  have hm_le : (m_val : ℤ) ≤ ((P.q - 1 : ℕ) : ℤ) := by
    exact_mod_cast Nat.le_sub_one_of_lt hm_lt
  have hbound : |2 * (P.q : ℤ) * x - 2 * (P.Q : ℤ) * (m_val : ℤ)| < (P.Q : ℤ) := by
    rw [hdiff]
    have hsub := abs_sub (2 * (P.q : ℤ) * (e_slot + e_pack.coeffs t))
      (2 * ((P.Q % P.q : ℕ) : ℤ) * (m_val : ℤ))
    have hmul : |2 * (P.q : ℤ) * (e_slot + e_pack.coeffs t)| ≤
        2 * (P.q : ℤ) * (|e_slot| + |e_pack.coeffs t|) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * (P.q : ℤ))]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    have hm_abs : |2 * ((P.Q % P.q : ℕ) : ℤ) * (m_val : ℤ)| =
        2 * ((P.Q % P.q : ℕ) : ℤ) * (m_val : ℤ) := abs_of_nonneg (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (add_le_add he_slot (hnoise t))
      (by positivity : (0 : ℤ) ≤ 2 * (P.q : ℤ))
    have h4 := mul_le_mul_of_nonneg_left hm_le
      (by positivity : (0 : ℤ) ≤ 2 * ((P.Q % P.q : ℕ) : ℤ))
    have hPack_z :
        2 * (P.q : ℤ) * ((B_slot : ℤ) + (inspiringPackNoiseBound P.m ℓ B_u B_ksk : ℤ)) +
          2 * ((P.Q % P.q : ℕ) : ℤ) * ((P.q - 1 : ℕ) : ℤ) < (P.Q : ℤ) := by
      exact_mod_cast hPack_noise
    linarith
  have hdec : bfvRoundDecode P.Q P.q ((rlwePhase s_rlwe
      (hintlessPackResponse P b_dec a_crs kb b_online)).coeffs t).val = m_val := by
    rw [hcoeff]
    exact bfvRoundDecode_eq_of_bound P.q_pos hm_lt hbound
  have hhint : (bfvRoundDecode P.Q P.q ((rlwePhase s_rlwe
      (hintlessPackResponse P b_dec a_crs kb b_online)).coeffs t).val : ZMod P.q) =
      (simplePIRHint D A *ᵥ s) i := by
    rw [hdec]
    exact ZMod.natCast_zmod_val _
  have hLWE_noise' : 2 ^ (P.B + 1) * (P.c * (2 ^ P.B - 1) * B_e) < 2 ^ P.w := by
    have hpow : 2 ^ (P.B + 1) = 2 * 2 ^ P.B := by rw [pow_succ, mul_comm]
    simpa [hpow] using hLWE_noise
  apply Fin.ext
  dsimp only
  rw [hhint]
  exact congrArg Fin.val (simplePIROnline_correct D A s e i j hValid.1 he hLWE_noise')

/-! ### 4. Zero Offline Hint and Exact Online Communication -/

/-- Fixed-width binary serializer for a vector of `k` RLWE ciphertexts over `Negacyclic (ZMod Q) d`,
using `Q.size` bits per `ZMod Q` coefficient (`2 * k * d * Q.size` bits total). -/
@[expose] def serializeRLWECtVecFixed {k d Q : ℕ} (cts : Fin k → RLWECt d Q) : List Bool :=
  (List.finRange k).flatMap fun r =>
    ((List.finRange d).flatMap fun t => Cslib.BitString.lowBits Q.size ((cts r).1.coeffs t).val) ++
      ((List.finRange d).flatMap fun t => Cslib.BitString.lowBits Q.size ((cts r).2.coeffs t).val)

theorem length_serializeRLWECtVecFixed {k d Q : ℕ} (cts : Fin k → RLWECt d Q) :
    (serializeRLWECtVecFixed cts).length = 2 * k * d * Q.size := by
  simp only [serializeRLWECtVecFixed, List.length_flatMap, List.length_append,
    Cslib.BitString.length_lowBits, List.map_const', List.sum_replicate, List.length_finRange,
    smul_eq_mul]
  ring

/-- Fixed-width binary serializer for a HintlessPIR online query `(q_vec, ct_s)`. -/
@[expose] def serializeHintlessQueryFixed {P : HintlessPIRParams} (q : HintlessQuery P) :
    List Bool :=
  Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => q.qVec) ++
    serializeRLWECtVecFixed q.ctS

/-- Fixed-width binary serializer for a HintlessPIR online answer `(ans, ct_H)`. -/
@[expose] def serializeHintlessAnswerFixed {P : HintlessPIRParams} (a : HintlessAnswer P) :
    List Bool :=
  Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => a.ans) ++
    serializeRLWECtVecFixed a.ctH

/-- Exact unframed HintlessPIR online upload length in bits: `c * w + 2 * n * d * Q.size`. -/
@[expose] def hintlessUploadBits (P : HintlessPIRParams) : ℕ :=
  P.c * P.w + 2 * P.n * P.d * P.Q.size

/-- Exact unframed HintlessPIR online download length in bits:
`r * w + 2 * numBlocks * d * Q.size`. -/
@[expose] def hintlessDownloadBits (P : HintlessPIRParams) : ℕ :=
  P.r * P.w + 2 * P.numBlocks * P.d * P.Q.size

/-- Exact unframed total HintlessPIR online communication in bits. -/
@[expose] def hintlessOnlineCommBits (P : HintlessPIRParams) : ℕ :=
  (P.r + P.c) * P.w + 2 * (P.n + P.numBlocks) * P.d * P.Q.size

/-- **Zero offline hint and exact online communication of HintlessPIR**: eliminates SimplePIR's
`r * n * w`-bit offline hint (`hintSize = 0`) with exact fixed-width serialized upload, download,
and total online communication `(r + c) * w + 2 * (n + numBlocks) * d * Q.size`. -/
theorem hintlessPIR_zero_hint_comm (P : HintlessPIRParams)
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B)) (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (q : HintlessQuery P) :
    P.hintSize = 0 ∧
      (Cslib.Matrix.toBinary (simplePIRHint D A)).length = P.r * P.n * P.w ∧
      (serializeHintlessQueryFixed q).length = hintlessUploadBits P ∧
      (serializeHintlessAnswerFixed (hintlessAnswer P D A q)).length = hintlessDownloadBits P ∧
      (serializeHintlessQueryFixed q).length +
        (serializeHintlessAnswerFixed (hintlessAnswer P D A q)).length =
        hintlessOnlineCommBits P := by
  refine ⟨rfl, simplePIRHint_comm_eq D A, ?_, ?_, ?_⟩
  · simp only [serializeHintlessQueryFixed, List.length_append, Cslib.Matrix.length_toBinary,
      length_serializeRLWECtVecFixed, hintlessUploadBits, one_mul]
  · simp only [serializeHintlessAnswerFixed, List.length_append, Cslib.Matrix.length_toBinary,
      length_serializeRLWECtVecFixed, hintlessDownloadBits, one_mul]
  · simp only [serializeHintlessQueryFixed, serializeHintlessAnswerFixed, List.length_append,
      Cslib.Matrix.length_toBinary, length_serializeRLWECtVecFixed, hintlessOnlineCommBits,
      one_mul]; ring

/-- **Zero-hint communication separation against single-server IT-PIR**: whenever
`hintlessOnlineCommBits P < r * c * B`, HintlessPIR's total (zero-hint!) communication strictly
beats every perfectly correct and perfectly private one-round single-server IT-PIR scheme over
`Fin r × Fin c × Fin B`. -/
theorem hintlessPIR_beats_itpir (P : HintlessPIRParams) {S R QMsg A : Type}
    [Fintype S] [Unique S] [Fintype QMsg] [Fintype A]
    {P_pir : Protocols.PIR.Scheme (Fin P.r × Fin P.c × Fin P.B) S R QMsg A}
    (hcorr : P_pir.IsCorrect) (hpriv : P_pir.IsPrivate)
    (h : hintlessOnlineCommBits P < P.r * P.c * P.B) :
    hintlessOnlineCommBits P < Protocols.PIR.communication S QMsg A := by
  have hcard : Fintype.card (Fin P.r × Fin P.c × Fin P.B) = P.r * P.c * P.B := by
    simp [Fintype.card_prod, Fintype.card_fin, mul_assoc]
  exact h.trans_le (hcard ▸ P_pir.card_le_communication hcorr hpriv)

/-! ### 5. Query Privacy (2-Hybrid Reduction to `DecisionLWE` + Rank-1 `DecisionModuleLWE`) -/

/-- Lift a rank-1 `n × 1` Module-LWE pair `(A_rlwe, b_rlwe)` into `n` RLWE ciphertexts encrypting
the scaled LWE secret `(Q / 2^w) · (s k).val` in the constant coefficient of slot `k`. -/
@[expose] def moduleLWEPairToRLWECtVec {n d w Q : ℕ}
    (s : Fin n → ZMod (2 ^ w))
    (p : _root_.Matrix (Fin n) (Fin 1) (Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q)) :
    Fin n → RLWECt d Q :=
  fun k =>
    (Negacyclic.ofCoeffs (p.1 k 0),
      Negacyclic.ofCoeffs fun t : Fin d =>
        p.2 k t + if t.val = 0 then ((Q / 2 ^ w : ℕ) : ZMod Q) * ((s k).val : ZMod Q) else 0)

private def rlweCtVecEquiv (n d Q : ℕ) :
    (_root_.Matrix (Fin n) (Fin 1) (Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q)) ≃
      (Fin n → RLWECt d Q) where
  toFun p k := (Negacyclic.ofCoeffs (p.1 k 0), Negacyclic.ofCoeffs (p.2 k))
  invFun ct :=
    (_root_.Matrix.of fun k _ => (ct k).1.coeffs, fun k => (ct k).2.coeffs)
  left_inv p := by
    apply Prod.ext
    · ext k j t; rw [Fin.eq_zero j]; rfl
    · funext k t; rfl
  right_inv ct := by
    funext k; apply Prod.ext <;> ext t <;> rfl

private theorem moduleLWEPairToRLWECtVec_uniform_eq {n d w Q : ℕ} [NeZero Q]
    (s : Fin n → ZMod (2 ^ w)) :
    (PMF.uniformOfFintype
        (_root_.Matrix (Fin n) (Fin 1) (Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q))).map
        (moduleLWEPairToRLWECtVec s) =
      PMF.uniformOfFintype (Fin n → RLWECt d Q) := by
  let shift : (_root_.Matrix (Fin n) (Fin 1) (Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q)) ≃
      (_root_.Matrix (Fin n) (Fin 1) (Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q)) :=
    Equiv.prodCongr (Equiv.refl _)
      (Equiv.addRight fun k t =>
        if t.val = 0 then ((Q / 2 ^ w : ℕ) : ZMod Q) * ((s k).val : ZMod Q) else 0)
  have hcomp : moduleLWEPairToRLWECtVec s = rlweCtVecEquiv n d Q ∘ shift := by
    funext ⟨A, b⟩; funext k; apply Prod.ext <;> ext t <;> simp [moduleLWEPairToRLWECtVec,
      rlweCtVecEquiv, shift]
  rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv shift,
    PMF.uniformOfFintype_map_equiv (rlweCtVecEquiv n d Q)]

/-- Real typed HintlessPIR server query distribution for target column `j : Fin c`: pairs the
SimplePIR augmented LWE matrix `[A *ᵥ s + e + Δ · e_j | A]` with `n` RLWE encryptions of
`(Q / 2^w) · (s k).val` under an independent RLWE secret drawn from `rlweSecretLaw`. -/
noncomputable def hintlessQueryLaw {c n d Q : ℕ} [NeZero Q] (w B η : ℕ)
    (rlweSecretLaw : PMF (Fin 1 → Fin d → ZMod Q))
    (rlweErrorLaw : PMF (Fin n → Fin d → ZMod Q)) (j : Fin c) :
    PMF (_root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w)) × (Fin n → RLWECt d Q)) := do
  let keys ← ProbComp.eval (LWE.keyGen n c w η)
  let rlwePair ← ModuleLWE.sampleLaw rlweSecretLaw rlweErrorLaw
  return (shiftCol0Matrix B j.val keys.1, moduleLWEPairToRLWECtVec keys.2 rlwePair)

/-- Hybrid 1 typed query distribution: real SimplePIR query `[A *ᵥ s + e + Δ · e_j | A]` paired
with an independent uniform vector of `n` RLWE ciphertexts. -/
noncomputable def hintlessHybridQueryLaw {c n d Q : ℕ} [NeZero Q] (w B η : ℕ) (j : Fin c) :
    PMF (_root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w)) × (Fin n → RLWECt d Q)) := do
  let qMat ← (LWE.publicMatrixLaw n c (LWE.noiseLaw w η)).map (shiftCol0Matrix B j.val)
  let ctS ← PMF.uniformOfFintype (Fin n → RLWECt d Q)
  return (qMat, ctS)

/-- Ideal uniform typed query distribution (completely independent of `j`): uniform LWE matrix
paired with uniform RLWE ciphertexts. -/
noncomputable def hintlessUniformQueryLaw (c n w d Q : ℕ) [NeZero Q] :
    PMF (_root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w)) × (Fin n → RLWECt d Q)) :=
  PMF.uniformOfFintype _

/-- **Concrete two-hybrid query-privacy advantage bound**: for any distinguisher `D`, the
distinguishing advantage between `hintlessQueryLaw` for column `j` and the index-independent
`hintlessUniformQueryLaw` is bounded by the sum of a rank-1 `ModuleLWE.advantage` (hiding `s` in
`ct_s`) and an `LWE.advantage` (hiding `j` in `q_vec`). -/
theorem hintlessPIR_query_advantage_le {c n d Q : ℕ} [NeZero Q] (w B η : ℕ)
    (rlweSecretLaw : PMF (Fin 1 → Fin d → ZMod Q))
    (rlweErrorLaw : PMF (Fin n → Fin d → ZMod Q)) (j : Fin c)
    (D : _root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w)) × (Fin n → RLWECt d Q) →
      ProbComp Bool) :
    Game.advantage
        ((hintlessQueryLaw w B η rlweSecretLaw rlweErrorLaw j).bind fun v => ProbComp.eval (D v))
        ((hintlessUniformQueryLaw c n w d Q).bind fun v => ProbComp.eval (D v)) ≤
      ModuleLWE.advantage rlweSecretLaw rlweErrorLaw (fun A_r b_r => do
        let keys ← LWE.keyGen n c w η
        D (shiftCol0Matrix B j.val keys.1, moduleLWEPairToRLWECtVec keys.2 (A_r, b_r))) +
      LWE.advantage (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
        (PMF.pi fun _ : Fin c => LWE.noiseLaw w η) (fun A_l b_l => do
          let ctS ← ProbComp.uniform (Fin n → RLWECt d Q)
          D (shiftCol0Matrix B j.val (LWE.augmentedMatrix A_l b_l), ctS)) := by
  have hReal :
      (hintlessQueryLaw w B η rlweSecretLaw rlweErrorLaw j).bind (fun v => ProbComp.eval (D v)) =
        ModuleLWE.realGame rlweSecretLaw rlweErrorLaw (fun A_r b_r => do
          let keys ← LWE.keyGen n c w η
          D (shiftCol0Matrix B j.val keys.1, moduleLWEPairToRLWECtVec keys.2 (A_r, b_r))) := by
    unfold hintlessQueryLaw ModuleLWE.realGame ModuleLWE.sampleLaw
    simp only [ModuleLWE.eval_realExperiment, pmf_norm]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun s_r => ?_)
    rw [PMF.bind_comm (ProbComp.eval (LWE.keyGen n c w η))]
    conv_rhs => rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun A_r => ?_)
    rw [PMF.bind_comm]
  have hHyb1 :
      (hintlessHybridQueryLaw (d := d) (Q := Q) w B η j).bind (fun v => ProbComp.eval (D v)) =
        ModuleLWE.randomGame (fun A_r b_r => do
          let keys ← LWE.keyGen n c w η
          D (shiftCol0Matrix B j.val keys.1, moduleLWEPairToRLWECtVec keys.2 (A_r, b_r))) := by
    rw [ModuleLWE.randomGame_eq]
    simp only [hintlessHybridQueryLaw, pmf_norm, ← LWE.eval_keyGen_publicMatrix n c w η,
      PMF.bind_map, Function.comp_def]
    conv_rhs => rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun keys => ?_)
    rw [← moduleLWEPairToRLWECtVec_uniform_eq keys.2, PMF.bind_map]
    rfl
  have hHyb2 :
      (hintlessHybridQueryLaw (d := d) (Q := Q) w B η j).bind (fun v => ProbComp.eval (D v)) =
        LWE.realGame (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
          (PMF.pi fun _ : Fin c => LWE.noiseLaw w η) (fun A_l b_l => do
            let ctS ← ProbComp.uniform (Fin n → RLWECt d Q)
            D (shiftCol0Matrix B j.val (LWE.augmentedMatrix A_l b_l), ctS)) := by
    unfold hintlessHybridQueryLaw LWE.realGame LWE.publicMatrixLaw
    simp only [LWE.eval_realExperiment, pmf_norm, ProbComp.eval_uniform,
      LWE.publicMatrix_eq_augmentedMatrix]
    refine congrArg (PMF.bind _) (funext fun s_l => ?_)
    rw [PMF.bind_comm]
  have hUnif :
      (hintlessUniformQueryLaw c n w d Q).bind (fun v => ProbComp.eval (D v)) =
        LWE.randomGame (fun A_l b_l => do
          let ctS ← ProbComp.uniform (Fin n → RLWECt d Q)
          D (shiftCol0Matrix B j.val (LWE.augmentedMatrix A_l b_l), ctS)) := by
    unfold hintlessUniformQueryLaw LWE.randomGame
    rw [← PMF.uniformOfFintype_prod]
    have hshift :
        (PMF.uniformOfFintype (_root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w)))).map
            (shiftCol0Matrix B j.val) =
          PMF.uniformOfFintype (_root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w))) :=
      PMF.uniformOfFintype_map_equiv
        (Equiv.addRight (_root_.Matrix.of fun (k : Fin c) (col : Fin (n + 1)) =>
          if k.val = j.val ∧ col = 0 then lweBlockScale w B else 0))
    rw [← hshift, ← LWE.uniformOfFintype_augmentedMatrix]
    simp only [LWE.eval_randomExperiment, pmf_norm, ProbComp.eval_uniform]
  rw [hReal, hUnif]
  refine (Game.advantage_triangle _
    ((hintlessHybridQueryLaw (d := d) (Q := Q) w B η j).bind fun v => ProbComp.eval (D v)) _).trans
      ?_
  rw [hHyb1]
  refine add_le_add le_rfl ?_
  rw [← hHyb1, hHyb2]
  exact le_rfl

/-- Concrete two-index query-privacy advantage bound via triangle inequality through
`hintlessUniformQueryLaw`. -/
theorem hintlessPIR_two_query_advantage_le {c n d Q : ℕ} [NeZero Q] (w B η : ℕ)
    (rlweSecretLaw : PMF (Fin 1 → Fin d → ZMod Q))
    (rlweErrorLaw : PMF (Fin n → Fin d → ZMod Q)) (j₀ j₁ : Fin c)
    (D : _root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w)) × (Fin n → RLWECt d Q) →
      ProbComp Bool) :
    let evalD p := p.bind fun v => ProbComp.eval (D v)
    Game.advantage (evalD (hintlessQueryLaw w B η rlweSecretLaw rlweErrorLaw j₀))
        (evalD (hintlessQueryLaw w B η rlweSecretLaw rlweErrorLaw j₁)) ≤
      Game.advantage (evalD (hintlessQueryLaw w B η rlweSecretLaw rlweErrorLaw j₀))
        (evalD (hintlessUniformQueryLaw c n w d Q)) +
      Game.advantage (evalD (hintlessQueryLaw w B η rlweSecretLaw rlweErrorLaw j₁))
        (evalD (hintlessUniformQueryLaw c n w d Q)) := by
  dsimp only
  simpa only [Game.advantage_comm ((hintlessUniformQueryLaw c n w d Q).bind _)] using
    Game.advantage_triangle _ ((hintlessUniformQueryLaw c n w d Q).bind fun v =>
      ProbComp.eval (D v)) _

/-! #### Asymptotic Uniform Strict-PPT Query Privacy -/

/-- Canonical prefix-free encoding of `n` RLWE ciphertexts over `Negacyclic (ZMod Q) d`. -/
@[expose] def encodeRLWECtVec {n d Q : ℕ} (ct : Fin n → RLWECt d Q) : List Bool :=
  encPair (encList (encList encNat)) (encList (encList encNat))
    (List.ofFn fun k : Fin n => List.ofFn fun t : Fin d => ((ct k).1.coeffs t).val,
     List.ofFn fun k : Fin n => List.ofFn fun t : Fin d => ((ct k).2.coeffs t).val)

theorem encodeRLWECtVec_injective {n d Q : ℕ} [NeZero Q] :
    Function.Injective (encodeRLWECtVec (n := n) (d := d) (Q := Q)) := by
  intro ct₁ ct₂ h
  simp only [encodeRLWECtVec, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  funext k
  apply Prod.ext <;> ext t
  · exact ZMod.val_injective Q
      (congrFun (List.ofFn_injective (congrFun (List.ofFn_injective h1) k)) t)
  · exact ZMod.val_injective Q
      (congrFun (List.ofFn_injective (congrFun (List.ofFn_injective h2) k)) t)

/-- Canonical encoding of a HintlessPIR server query `(qMat, ctS)`. -/
@[expose] def encodeHintlessQueryWord {c n w d Q : ℕ}
    (v : _root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w)) × (Fin n → RLWECt d Q)) : List Bool :=
  encPair encBits encBits (Cslib.Matrix.toBinary v.1, encodeRLWECtVec v.2)

/-- Encoded real HintlessPIR server query ensemble for column family `j κ : Fin (c κ)`. -/
noncomputable def hintlessQueryEnsemble (c n w η B m Q : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (rlweSecret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
    (rlweError : (κ : ℕ) → PMF (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))
    (j : (κ : ℕ) → Fin (c κ)) (κ : ℕ) : PMF (List Bool) :=
  (hintlessQueryLaw (w κ) (B κ) (η κ)
    (rlweSecret κ) (rlweError κ) (j κ)).map encodeHintlessQueryWord

/-- Encoded ideal uniform HintlessPIR server query ensemble (independent of the queried index). -/
noncomputable def hintlessUniformQueryEnsemble (c n w m Q : ℕ → ℕ) [∀ κ, NeZero (Q κ)] (κ : ℕ) :
    PMF (List Bool) :=
  (hintlessUniformQueryLaw (c κ) (n κ) (w κ) (2 ^ m κ) (Q κ)).map encodeHintlessQueryWord

private def extractShiftedRLWECtVecWord (n d w Q : ℕ) (sWord rlweWord : List Bool) : List Bool :=
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode rlweWord
  let mat := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
  let delta := Q / 2 ^ w
  let aList := (List.range n).map fun k =>
    (List.range d).map fun t => (mat.getD (k * d + t) []).getD 0 0
  let bList := (List.range n).map fun k =>
    let sk := Cslib.Matrix.binaryEntry n w sWord 0 k
    (List.range d).map fun t =>
      let cur := p.2.getD (k * d + t) 0
      if decide (t = 0) then (cur + delta * sk) % Q else cur
  encPair (encList (encList encNat)) (encList (encList encNat)) (aList, bList)

private theorem extractShiftedRLWECtVecWord_encodeSample {n d w Q : ℕ} [NeZero Q] (hd : d ≠ 0)
    (s : Fin n → ZMod (2 ^ w))
    (p : _root_.Matrix (Fin n) (Fin 1) (Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q)) :
    extractShiftedRLWECtVecWord n d w Q (LWE.serializeSecret s) (ModuleLWE.encodeSample p) =
      encodeRLWECtVec (moduleLWEPairToRLWECtVec s p) := by
  rcases p with ⟨A, b⟩
  have hpos : 0 < d := Nat.pos_of_ne_zero hd
  unfold extractShiftedRLWECtVecWord ModuleLWE.encodeSample encodeRLWECtVec
    ModuleSIS.encodeMatrix SIS.encodeMatrix
  simp only [Decoder.decode_enc]
  refine congrArg (encPair (encList (encList encNat)) (encList (encList encNat)))
    (Prod.ext ?_ ?_)
  · refine List.ext_getElem (by simp) fun k hk _ => ?_
    have hkn : k < n := by simpa using hk
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    refine List.ext_getElem (by simp) fun t ht _ => ?_
    have htd : t < d := by simpa using ht
    have hidx : k * d + t < n * d := by
      have : (k + 1) * d ≤ n * d := Nat.mul_le_mul_right d hkn
      nlinarith
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hidx, Option.getD_some]
    have h0 : 0 < 1 * d := by omega
    simp only [dite_eq_left h0, Option.getD_some]
    have hp : (⟨k * d + t, hidx⟩ : Fin (n * d)) = finProdFinEquiv (⟨k, hkn⟩, ⟨t, htd⟩) := by
      ext; simp [finProdFinEquiv]; ring
    have hc : (⟨0, h0⟩ : Fin (1 * d)) = finProdFinEquiv (0, ⟨0, hpos⟩) := by
      ext; simp [finProdFinEquiv]
    change (expandModuleMatrix A ⟨k * d + t, hidx⟩ ⟨0, h0⟩).val = _
    rw [hp, hc, expandModuleMatrix_apply]
    simp [rotMatrix, moduleLWEPairToRLWECtVec]
  · refine List.ext_getElem (by simp) fun k hk _ => ?_
    have hkn : k < n := by simpa using hk
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    refine List.ext_getElem (by simp) fun t ht _ => ?_
    have htd : t < d := by simpa using ht
    have hidx : k * d + t < n * d := by
      have : (k + 1) * d ≤ n * d := Nat.mul_le_mul_right d hkn
      nlinarith
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hidx, Option.getD_some]
    have hp : (⟨k * d + t, hidx⟩ : Fin (n * d)) = finProdFinEquiv (⟨k, hkn⟩, ⟨t, htd⟩) := by
      ext; simp [finProdFinEquiv]; ring
    rw [hp, flattenPolyVec_apply]
    have hsk : Cslib.Matrix.binaryEntry n w (LWE.serializeSecret s) 0 k = (s ⟨k, hkn⟩).val := by
      have hbin := Cslib.Matrix.binaryEntry_toBinary
        (fun (_ : Fin 1) => s : _root_.Matrix (Fin 1) (Fin n) (ZMod (2 ^ w))) 0 ⟨k, hkn⟩
      have hlt : Cslib.Matrix.binaryEntry n w (LWE.serializeSecret s) 0 k < 2 ^ w :=
        Cslib.Matrix.binaryEntry_lt n w (LWE.serializeSecret s) 0 k
      have hcast :
          ((Cslib.Matrix.binaryEntry n w (LWE.serializeSecret s) 0 k : ℕ) : ZMod (2 ^ w)) =
            s ⟨k, hkn⟩ := by
        simpa [LWE.serializeSecret] using hbin
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval
    by_cases ht0 : t = 0
    · simp only [ht0, decide_true, ↓reduceIte, hsk, moduleLWEPairToRLWECtVec,
        Negacyclic.coeffs_ofCoeffs]
      simpa only [ZMod.val_natCast] using congrArg ZMod.val
        (show (((b ⟨k, hkn⟩ ⟨0, hpos⟩).val + (Q / 2 ^ w) * (s ⟨k, hkn⟩).val : ℕ) : ZMod Q) =
            b ⟨k, hkn⟩ ⟨0, hpos⟩ + ((Q / 2 ^ w : ℕ) : ZMod Q) * ((s ⟨k, hkn⟩).val : ZMod Q) by
          simp [Nat.cast_add, Nat.cast_mul])
    · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte, moduleLWEPairToRLWECtVec,
        Negacyclic.coeffs_ofCoeffs, add_zero]

private theorem computableInPolyTime_extractShiftedRLWECtVecWord
    {α : Type} {encIn : α ↪ List Bool}
    {n d w Q : α → ℕ} {sWord rlweWord : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn encNat)
    (hsWord : ComputableInPolyTime sWord encIn encBits)
    (hrlwe : ComputableInPolyTime rlweWord encIn encBits) :
    ComputableInPolyTime
      (fun a => extractShiftedRLWECtVecWord (n a) (d a) (w a) (Q a) (sWord a) (rlweWord a))
      encIn encBits := by
  open ComputableInPolyTime in
  unfold extractShiftedRLWECtVecWord
  let decPair := Decoder.pair Decoder.bits (Decoder.list Decoder.nat)
  let decMat := Decoder.list (Decoder.list Decoder.nat)
  have hdec := decPair.computableInPolyTime.comp hrlwe
  have hmat := decMat.computableInPolyTime.comp ((fst encBits (encList encNat)).comp hdec)
  have hbList := (snd encBits (encList encNat)).comp hdec
  let E1 := encPair encIn encUnary
  let E2 := encPair E1 encUnary
  have ha1 := fst encIn encUnary
  have ha2 := ha1.comp (fst E1 encUnary)
  have hk2 := (snd encIn encUnary).comp (fst E1 encUnary)
  have ht2 := snd E1 encUnary
  have hidx := unary_add' (unary_mul' hk2 (hd.comp ha2)) ht2
  have haList : ComputableInPolyTime
      (fun a => (List.range (n a)).map fun k => (List.range (d a)).map fun t =>
        ((decMat.decode (decPair.decode (rlweWord a)).1).getD
          (k * d a + t) []).getD 0 0) encIn (encList (encList encNat)) :=
    mapWithInput (range.comp hn)
      (mapWithInput (range.comp (hd.comp ha1))
        (listGetDWithInput (listGetDWithInput (hmat.comp ha2) hidx []) (const 0) 0))
  have hcur := listGetDWithInput (hbList.comp ha2) hidx 0
  have hdelta := binary_div' (hQ.comp ha2) (binary_pow' (const 2) (hw.comp ha2))
  have hsk := matrixBinaryEntry (hn.comp ha2) (hw.comp ha2) (hsWord.comp ha2) (const 0) hk2
  have hbListOut : ComputableInPolyTime
      (fun a => (List.range (n a)).map fun k => (List.range (d a)).map fun t =>
        if decide (t = 0) then
          ((decPair.decode (rlweWord a)).2.getD (k * d a + t) 0 +
            (Q a / 2 ^ w a) * Cslib.Matrix.binaryEntry (n a) (w a) (sWord a) 0 k) % Q a
        else (decPair.decode (rlweWord a)).2.getD (k * d a + t) 0)
      encIn (encList (encList encNat)) :=
    mapWithInput (range.comp hn)
      (mapWithInput (range.comp (hd.comp ha1))
        (ite (decide_eq' (unary_to_binary.comp ht2) (const 0))
          (binary_mod' (binary_add' hcur (binary_mul' hdelta hsk)) (hQ.comp ha2)) hcur))
  exact (haList.prod hbListOut).of_enc_eq fun _ => rfl

private theorem polynomiallyBounded_of_unary_polyTime {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) : PolynomiallyBounded f := by
  obtain ⟨P, hP⟩ := hf.polyBounded_length.exists_polynomial
  obtain ⟨k, hk⟩ := PolynomiallyBounded.polynomial_eval P
  refine ⟨k, hk.mono fun n hn => le_trans ?_ hn⟩
  have hn' : (List.replicate (f n) true).length ≤ P.eval (List.replicate n true).length := hP n
  simpa only [List.length_replicate] using hn'

private theorem eval_modNat_residue_eq (width q : ℕ) :
    ProbComp.eval (ProbComp.sampleModNat width q) =
      (ProbComp.eval ((Nat.cast : ℕ → ZMod q) <$> ProbComp.sampleModNat width q)).map ZMod.val := by
  rw [ProbComp.eval_map, ProbComp.eval_sampleModNat, PMF.map_comp, PMF.map_comp]
  congr 1 with i : 1
  simp only [Function.comp_apply, ZMod.val_natCast, Nat.mod_mod]

private noncomputable def sampleApproxRLWECtVecWord (n d Q prec : ℕ) : ProbComp (List Bool) :=
  OracleComp.replicate n (OracleComp.replicate d (ProbComp.sampleModNat (Q.size + prec) Q)) >>=
    fun aList =>
      (fun bList => encPair (encList (encList encNat)) (encList (encList encNat))
        (aList, bList)) <$>
        OracleComp.replicate n (OracleComp.replicate d (ProbComp.sampleModNat (Q.size + prec) Q))

private theorem closeTo_exact_approxRLWECtVecWord (n d Q prec : ℕ) [NeZero Q] :
    CloseTo
      ((PMF.uniformOfFintype (Fin n → RLWECt d Q)).map encodeRLWECtVec)
      (ProbComp.eval (sampleApproxRLWECtVecWord n d Q prec))
      ((((2 * n * d : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0) : ℝ≥0∞) := by
  let coeffLaw : PMF (ZMod Q) :=
    (ProbComp.eval (ProbComp.sampleModNat (Q.size + prec) Q)).map (Nat.cast : ℕ → ZMod Q)
  have hcoeff : CloseTo (PMF.uniformOfFintype (ZMod Q)) coeffLaw ((1 : ℝ≥0∞) / 2 ^ prec) := by
    refine (closeTo_uniform_sampleModNat (Q.size + prec) Q).mono ?_
    have hQle : (Q : ℝ≥0∞) ≤ 2 ^ Q.size := by exact_mod_cast (Nat.lt_size_self Q).le
    calc
      (Q : ℝ≥0∞) / 2 ^ (Q.size + prec) ≤ 2 ^ Q.size / 2 ^ (Q.size + prec) := by gcongr
      _ = 1 * 2 ^ Q.size / (2 ^ prec * 2 ^ Q.size) := by rw [one_mul, pow_add, mul_comm]
      _ = 1 / 2 ^ prec := ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness)
  have hmat :
      CloseTo (PMF.uniformOfFintype (Fin n → Fin d → ZMod Q))
        (PMF.pi fun _ : Fin n => PMF.pi fun _ : Fin d => coeffLaw)
        ((n : ℝ≥0∞) * ((d : ℝ≥0∞) * (1 / 2 ^ prec))) := by
    simpa only [PMF.iid_eq_pi, PMF.pi_uniformOfFintype] using (hcoeff.iid d).iid n
  let arrEquiv : (Fin n → RLWECt d Q) ≃
      (Fin n → Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q) :=
    { toFun := fun ct => (fun k t => (ct k).1.coeffs t, fun k t => (ct k).2.coeffs t)
      invFun := fun p k => (Negacyclic.ofCoeffs (p.1 k), Negacyclic.ofCoeffs (p.2 k))
      left_inv := fun ct => funext fun k => Prod.ext (by ext t; rfl) (by ext t; rfl)
      right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => funext fun _ => rfl)
        (funext fun _ => funext fun _ => rfl) }
  let encArr : (Fin n → Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q) → List Bool := fun p =>
    encPair (encList (encList encNat)) (encList (encList encNat))
      (List.ofFn fun k => List.ofFn fun t => (p.1 k t).val,
       List.ofFn fun k => List.ofFn fun t => (p.2 k t).val)
  have hprod :
      CloseTo
        (PMF.uniformOfFintype ((Fin n → Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q)))
        ((PMF.pi fun _ : Fin n => PMF.pi fun _ : Fin d => coeffLaw).bind fun a =>
          (PMF.pi fun _ : Fin n => PMF.pi fun _ : Fin d => coeffLaw).map fun b => (a, b))
        ((n : ℝ≥0∞) * ((d : ℝ≥0∞) * (1 / 2 ^ prec)) +
          (n : ℝ≥0∞) * ((d : ℝ≥0∞) * (1 / 2 ^ prec))) := by
    rw [← PMF.uniformOfFintype_prod]
    exact hmat.bind fun _ _ => hmat.map _
  have hunif :
      (PMF.uniformOfFintype (Fin n → RLWECt d Q)).map encodeRLWECtVec =
        (PMF.uniformOfFintype
          ((Fin n → Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q))).map encArr := by
    rw [← PMF.uniformOfFintype_map_equiv arrEquiv, PMF.map_comp]; rfl
  have hrep :
      ProbComp.eval (OracleComp.replicate n
          (OracleComp.replicate d (ProbComp.sampleModNat (Q.size + prec) Q))) =
        (PMF.pi fun _ : Fin n => PMF.pi fun _ : Fin d => coeffLaw).map
          (fun a => List.ofFn fun k => List.ofFn fun t => (a k t).val) := by
    have h := ProbComp.eval_replicateFin_map
      (ProbComp.eval_replicateFin_map (eval_modNat_residue_eq (Q.size + prec) Q) d) n
    simpa only [ProbComp.eval_replicateFin, ProbComp.eval_map, coeffLaw, PMF.map_comp,
      Function.comp_def] using h
  have hlaw :
      ProbComp.eval (sampleApproxRLWECtVecWord n d Q prec) =
        ((PMF.pi fun _ : Fin n => PMF.pi fun _ : Fin d => coeffLaw).bind fun a =>
          (PMF.pi fun _ : Fin n => PMF.pi fun _ : Fin d => coeffLaw).map fun b => (a, b)).map
          encArr := by
    unfold sampleApproxRLWECtVecWord
    simp only [pmf_norm, hrep, encArr]
  rw [hunif, hlaw]
  refine (hprod.map encArr).mono ?_
  rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat]
  push_cast
  simp only [div_eq_mul_inv, one_mul]
  ring_nf
  rfl

private theorem isPPTOn_sampleApproxRLWECtVecWord {n d Q : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat) :
    IsPPTOn encUnary encBits (fun κ => sampleApproxRLWECtVecWord (n κ) (d κ) (Q κ) κ) := by
  unfold sampleApproxRLWECtVecWord
  have hwidth : ComputableInPolyTime (fun κ => (Q κ).size + κ) encUnary encUnary := by fun_prop
  have hrep : IsPPTOn encUnary (encList (encList encNat))
      (fun κ => OracleComp.replicate (n κ)
        (OracleComp.replicate (d κ) (ProbComp.sampleModNat ((Q κ).size + κ) (Q κ)))) :=
    ((isPPTOn_sampleModNat hwidth hQ).replicate hd).replicate hn
  have hcomb : ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × List (List ℕ) =>
        encPair (encList (encList encNat)) (encList (encList encNat)) (p.1.2, p.2))
      (encPair (encPair encUnary (encList (encList encNat))) (encList (encList encNat)))
      encBits := by
    open ComputableInPolyTime in
    exact (((snd encUnary (encList (encList encNat))).comp (fst _ _)).prod
      (snd _ _)).of_enc_eq fun _ => rfl
  exact hrep.bind_with ((hrep.preprocess (ComputableInPolyTime.fst _ _)).map_with hcomb)

private theorem compIndist_of_closeTo {X Y : ℕ → PMF (List Bool)} {ε : ℕ → ℝ≥0}
    (hclose : ∀ κ, CloseTo (X κ) (Y κ) (ε κ)) (hε : Negligible ε) :
    ComputationallyIndistinguishable X Y :=
  fun _ _ => negligible_of_le hε fun κ => Game.advantage_bind_le_of_closeTo (hclose κ) _

/-- **Asymptotic uniform strict-PPT indistinguishability of HintlessPIR queries from uniform**:
under `DecisionLWE` (hiding `j` in the SimplePIR query) and rank-1 `DecisionModuleLWEWith` (hiding
`s` in the RLWE secret encryptions), the real HintlessPIR query ensemble for any poly-time column
family `j κ : Fin (c κ)` is computationally indistinguishable from the index-independent uniform
ensemble `hintlessUniformQueryEnsemble`. -/
theorem hintlessPIR_query_indistinguishable_uniform (c n w η B m Q : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (rlweSecret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
    (rlweError : (κ : ℕ) → PMF (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))
    (j : (κ : ℕ) → Fin (c κ))
    (hc : ComputableInPolyTime c encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat)
    (hj : ComputableInPolyTime (fun κ => (j κ).val) encUnary encNat)
    (hLWE : DecisionLWE n c w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hMLWE : DecisionModuleLWEWith n (fun _ => 1) (fun κ => 2 ^ m κ) Q rlweSecret rlweError) :
    ComputationallyIndistinguishable
      (hintlessQueryEnsemble c n w η B m Q rlweSecret rlweError j)
      (hintlessUniformQueryEnsemble c n w m Q) := by
  let G₁ : ℕ → PMF (List Bool) := fun κ =>
    ((LWE.realEnsemble n c w (fun k => LWE.noiseLaw (w k) (η k)) κ).map
      (addScaleToCol0 (n κ) (c κ) (w κ) (B κ) (j κ).val)).bind fun qW =>
      ((PMF.uniformOfFintype (Fin (n κ) → RLWECt (2 ^ m κ) (Q κ))).map encodeRLWECtVec).map
        fun ctW => encPair encBits encBits (qW, ctW)
  let G₂ : ℕ → PMF (List Bool) := fun κ =>
    ((LWE.realEnsemble n c w (fun k => LWE.noiseLaw (w k) (η k)) κ).map
      (addScaleToCol0 (n κ) (c κ) (w κ) (B κ) (j κ).val)).bind fun qW =>
      (ProbComp.eval (sampleApproxRLWECtVecWord (n κ) (2 ^ m κ) (Q κ) κ)).map
        fun ctW => encPair encBits encBits (qW, ctW)
  let G₃ : ℕ → PMF (List Bool) := fun κ =>
    ((LWE.uniformEnsemble n c w κ).map
      (addScaleToCol0 (n κ) (c κ) (w κ) (B κ) (j κ).val)).bind fun qW =>
      (ProbComp.eval (sampleApproxRLWECtVecWord (n κ) (2 ^ m κ) (Q κ) κ)).map
        fun ctW => encPair encBits encBits (qW, ctW)
  -- Hop 1: Real ≈_c G₁ via DecisionModuleLWEWith
  have hHop1 : ComputationallyIndistinguishable
      (hintlessQueryEnsemble c n w η B m Q rlweSecret rlweError j) G₁ := by
    let procRLWE : ℕ → List Bool → ProbComp (List Bool) := fun κ sw =>
      (fun keys : List Bool × List Bool => encPair encBits encBits
        (addScaleToCol0 (n κ) (c κ) (w κ) (B κ) (j κ).val keys.1,
          extractShiftedRLWECtVecWord (n κ) (2 ^ m κ) (w κ) (Q κ) keys.2 sw)) <$>
        LWE.keyGenSerialized (n κ) (c κ) (w κ) (η κ)
    have hproc_sample : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
        (fun p : ℕ × List Bool => LWE.keyGenSerialized (n p.1) (c p.1) (w p.1) (η p.1)) :=
      LWE.isPPTOn_keyGenSerialized (hn.comp (ComputableInPolyTime.fst _ _))
        (hc.comp (ComputableInPolyTime.fst _ _)) (hw.comp (ComputableInPolyTime.fst _ _))
        (hη.comp (ComputableInPolyTime.fst _ _))
    have hproc_comb : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × (List Bool × List Bool) =>
          encPair encBits encBits
            (addScaleToCol0 (n q.1.1) (c q.1.1) (w q.1.1) (B q.1.1) (j q.1.1).val q.2.1,
              extractShiftedRLWECtVecWord (n q.1.1) (2 ^ m q.1.1) (w q.1.1) (Q q.1.1)
                q.2.2 q.1.2))
        (encPair (encPair encUnary encBits) (encPair encBits encBits)) encBits := by
      open ComputableInPolyTime in
      let E := encPair (encPair encUnary encBits) (encPair encBits encBits)
      have hκ : ComputableInPolyTime (fun q : (ℕ × List Bool) × (List Bool × List Bool) => q.1.1)
          E encUnary := (fst encUnary encBits).comp (fst _ _)
      have hqW := computableInPolyTime_addScaleToCol0 (hn.comp hκ) (hc.comp hκ) (hw.comp hκ)
        (hB.comp hκ) (hj.comp hκ) ((fst encBits encBits).comp (snd _ _))
      have hctW := computableInPolyTime_extractShiftedRLWECtVecWord (hn.comp hκ) (hd.comp hκ)
        (hw.comp hκ) (hQ.comp hκ) ((snd encBits encBits).comp (snd _ _))
        ((snd encUnary encBits).comp (fst _ _))
      exact (hqW.prod hctW).of_enc_eq fun _ => rfl
    have hproc : IsPPT encBits procRLWE := hproc_sample.map_with hproc_comb
    have hbind := hMLWE.encoded.bind hproc
    have hL : (fun κ =>
        (ModuleLWE.realEnsemble n (fun _ => 1) (fun k => 2 ^ m k) Q rlweSecret rlweError κ).bind
          (fun sw => ProbComp.eval (procRLWE κ sw))) =
        hintlessQueryEnsemble c n w η B m Q rlweSecret rlweError j := by
      funext κ
      simp only [procRLWE, hintlessQueryEnsemble, hintlessQueryLaw, ModuleLWE.realEnsemble,
        LWE.eval_keyGenSerialized, LWE.serializePublicMatrix, encodeHintlessQueryWord, pmf_norm]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun p => congrArg (PMF.bind _) (funext fun keys => ?_))
      dsimp only [Function.comp_apply]
      rw [addScaleToCol0_toBinary,
        extractShiftedRLWECtVecWord_encodeSample (two_pow_ne_zero (m κ))]
    have hR : (fun κ =>
        (ModuleLWE.uniformEnsemble n (fun _ => 1) (fun k => 2 ^ m k) Q κ).bind
          (fun sw => ProbComp.eval (procRLWE κ sw))) = G₁ := by
      funext κ
      simp only [procRLWE, G₁, ModuleLWE.uniformEnsemble, LWE.eval_keyGenSerialized,
        LWE.serializePublicMatrix, LWE.realEnsemble, ← LWE.eval_keyGen_publicMatrix, pmf_norm]
      simp only [PMF.map]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun keys => ?_)
      have hct :
          ((PMF.uniformOfFintype
              (_root_.Matrix (Fin (n κ)) (Fin 1) (Fin (2 ^ m κ) → ZMod (Q κ)) ×
                (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))).map
            fun p => extractShiftedRLWECtVecWord (n κ) (2 ^ m κ) (w κ) (Q κ)
              (LWE.serializeSecret keys.2) (ModuleLWE.encodeSample p)) =
            (PMF.uniformOfFintype (Fin (n κ) → RLWECt (2 ^ m κ) (Q κ))).map encodeRLWECtVec := by
        rw [← moduleLWEPairToRLWECtVec_uniform_eq keys.2, PMF.map_comp]
        exact congrArg (PMF.map · _) (funext fun p =>
          extractShiftedRLWECtVecWord_encodeSample (two_pow_ne_zero (m κ)) keys.2 p)
      have hrew := congrArg (PMF.map fun ctW => encPair encBits encBits
        (addScaleToCol0 (n κ) (c κ) (w κ) (B κ) (j κ).val (Cslib.Matrix.toBinary keys.1), ctW)) hct
      simpa only [pmf_norm, PMF.map] using hrew
    rwa [hL, hR] at hbind
  -- Negligible statistical error for sampleApproxRLWECtVecWord
  have hε_neg : Negligible (fun κ => (((2 * n κ * 2 ^ m κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ)) := by
    have hpoly : PolynomiallyBounded (fun κ => 2 * n κ * 2 ^ m κ) :=
      ((PolynomiallyBounded.const 2).mul (polynomiallyBounded_of_unary_polyTime hn)).mul
        (polynomiallyBounded_of_unary_polyTime hd)
    exact Negligible.polynomiallyBounded_div hpoly negligible_inv_two_pow
  -- Hop 2a: G₁ ≈_s G₂ statistically
  have hHop2a : ComputationallyIndistinguishable G₁ G₂ :=
    compIndist_of_closeTo (fun κ =>
      CloseTo.bind_right _ fun _ _ =>
        (closeTo_exact_approxRLWECtVecWord (n κ) (2 ^ m κ) (Q κ) κ).map _) hε_neg
  -- Hop 2b: G₂ ≈_c G₃ via DecisionLWE
  have hHop2b : ComputationallyIndistinguishable G₂ G₃ := by
    let procLWE : ℕ → List Bool → ProbComp (List Bool) := fun κ matW =>
      (fun ctW => encPair encBits encBits
          (addScaleToCol0 (n κ) (c κ) (w κ) (B κ) (j κ).val matW, ctW)) <$>
        sampleApproxRLWECtVecWord (n κ) (2 ^ m κ) (Q κ) κ
    have hproc_sample : IsPPTOn (encPair encUnary encBits) encBits
        (fun p : ℕ × List Bool => sampleApproxRLWECtVecWord (n p.1) (2 ^ m p.1) (Q p.1) p.1) :=
      (isPPTOn_sampleApproxRLWECtVecWord hn hd hQ).preprocess (ComputableInPolyTime.fst _ _)
    have hproc_comb : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List Bool =>
          encPair encBits encBits
            (addScaleToCol0 (n q.1.1) (c q.1.1) (w q.1.1) (B q.1.1) (j q.1.1).val q.1.2, q.2))
        (encPair (encPair encUnary encBits) encBits) encBits := by
      open ComputableInPolyTime in
      have hκ := (fst encUnary encBits).comp (fst (encPair encUnary encBits) encBits)
      have hqW := computableInPolyTime_addScaleToCol0 (hn.comp hκ) (hc.comp hκ) (hw.comp hκ)
        (hB.comp hκ) (hj.comp hκ) ((snd encUnary encBits).comp (fst _ _))
      exact (hqW.prod (snd _ _)).of_enc_eq fun _ => rfl
    have hproc : IsPPT encBits procLWE := hproc_sample.map_with hproc_comb
    have hbind := hLWE.encoded.bind hproc
    have hL : (fun κ =>
        (LWE.realEnsemble n c w (fun k => LWE.noiseLaw (w k) (η k)) κ).bind
          (fun matW => ProbComp.eval (procLWE κ matW))) = G₂ := by
      funext κ; simp only [procLWE, G₂, pmf_norm]
    have hR : (fun κ =>
        (LWE.uniformEnsemble n c w κ).bind
          (fun matW => ProbComp.eval (procLWE κ matW))) = G₃ := by
      funext κ; simp only [procLWE, G₃, pmf_norm]
    rwa [hL, hR] at hbind
  -- Hop 2c: G₃ ≈_s Ideal Uniform (using translation invariance of LWE.uniformEnsemble)
  have hHop2c : ComputationallyIndistinguishable G₃ (hintlessUniformQueryEnsemble c n w m Q) := by
    have hG4 : hintlessUniformQueryEnsemble c n w m Q = fun κ =>
        ((LWE.uniformEnsemble n c w κ).map
          (addScaleToCol0 (n κ) (c κ) (w κ) (B κ) (j κ).val)).bind fun qW =>
          ((PMF.uniformOfFintype (Fin (n κ) → RLWECt (2 ^ m κ) (Q κ))).map encodeRLWECtVec).map
            fun ctW => encPair encBits encBits (qW, ctW) := by
      funext κ
      rw [map_addScaleToCol0_uniformEnsemble n c w B κ (j κ).val]
      simp only [hintlessUniformQueryEnsemble, hintlessUniformQueryLaw,
        ← PMF.uniformOfFintype_prod, LWE.uniformEnsemble, encodeHintlessQueryWord, pmf_norm]
    rw [hG4]
    exact compIndist_of_closeTo (fun κ =>
      CloseTo.bind_right _ fun _ _ =>
        (closeTo_exact_approxRLWECtVecWord (n κ) (2 ^ m κ) (Q κ) κ).symm.map _) hε_neg
  exact ((hHop1.trans hHop2a).trans hHop2b).trans hHop2c

/-- **HintlessPIR single-server query privacy (`hintlessPIR_query_private`)**: under `DecisionLWE`
and rank-1 `DecisionModuleLWEWith`, any two poly-time computable target column families `j₀, j₁`
induce computationally indistinguishable HintlessPIR server query ensembles. -/
theorem hintlessPIR_query_private (c n w η B m Q : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (rlweSecret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
    (rlweError : (κ : ℕ) → PMF (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))
    (j₀ j₁ : (κ : ℕ) → Fin (c κ))
    (hc : ComputableInPolyTime c encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat)
    (hj₀ : ComputableInPolyTime (fun κ => (j₀ κ).val) encUnary encNat)
    (hj₁ : ComputableInPolyTime (fun κ => (j₁ κ).val) encUnary encNat)
    (hLWE : DecisionLWE n c w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hMLWE : DecisionModuleLWEWith n (fun _ => 1) (fun κ => 2 ^ m κ) Q rlweSecret rlweError) :
    ComputationallyIndistinguishable
      (hintlessQueryEnsemble c n w η B m Q rlweSecret rlweError j₀)
      (hintlessQueryEnsemble c n w η B m Q rlweSecret rlweError j₁) :=
  (hintlessPIR_query_indistinguishable_uniform c n w η B m Q rlweSecret rlweError j₀
      hc hn hw hη hB hd hQ hj₀ hLWE hMLWE).trans
    (hintlessPIR_query_indistinguishable_uniform c n w η B m Q rlweSecret rlweError j₁
      hc hn hw hη hB hd hQ hj₁ hLWE hMLWE).symm

/-- Specialization of `hintlessPIR_query_private` to standard rank-1 `DecisionModuleLWE` (uniform
RLWE secret and i.i.d. polynomial error law `rlweNoise`). -/
theorem hintlessPIR_query_private_of_decisionModuleLWE (c n w η B m Q : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (rlweNoise : (κ : ℕ) → PMF (Fin (2 ^ m κ) → ZMod (Q κ)))
    (j₀ j₁ : (κ : ℕ) → Fin (c κ))
    (hc : ComputableInPolyTime c encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat)
    (hj₀ : ComputableInPolyTime (fun κ => (j₀ κ).val) encUnary encNat)
    (hj₁ : ComputableInPolyTime (fun κ => (j₁ κ).val) encUnary encNat)
    (hLWE : DecisionLWE n c w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hMLWE : DecisionModuleLWE n (fun _ => 1) (fun κ => 2 ^ m κ) Q rlweNoise) :
    ComputationallyIndistinguishable
      (hintlessQueryEnsemble c n w η B m Q
        (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
        (fun κ => PMF.pi fun _ : Fin (n κ) => rlweNoise κ) j₀)
      (hintlessQueryEnsemble c n w η B m Q
        (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
        (fun κ => PMF.pi fun _ : Fin (n κ) => rlweNoise κ) j₁) :=
  hintlessPIR_query_private c n w η B m Q _ _ j₀ j₁ hc hn hw hη hB hd hQ hj₀ hj₁ hLWE
    ((decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp hMLWE)

/-! ### 6. Concrete Non-Vacuity Witness (`r = 4, c = 4, n = 2, d = 4, B = 1, q = 32, Q = 65537`) -/

/-- Concrete HintlessPIR witness parameter set:
`r = 4, c = 4, n = 2, d = 4 (m = 2), B = 1, q = 32 (w = 5), Q = 65537` (`Q.size = 17`,
`numBlocks = 1`, `Q % q = 1`). -/
@[expose] def hintlessWitnessParams : HintlessPIRParams where
  r := 4
  c := 4
  n := 2
  B := 1
  w := 5
  m := 2
  Q := 65537

/-- **Concrete non-vacuity witness** at `r = 4, c = 4, n = 2, d = 4, B = 1, q = 32, Q = 65537`:
1. Verifies `Valid`, `hintSize = 0` (eliminating SimplePIR's `40`-bit hint), and exact online
   communication `448` bits (`292` upload + `156` download).
2. Verifies `hintlessPIR_correct` for every `4 × 4` bit database `D`, public matrix `A`, LWE
   secret `s` (`s_int k = (s k).val`, `B_s = 31`), non-zero LWE error `e = ![-1, 1, -1, 1]`
   (`B_e = 1`), RLWE secret `s_rlwe`, RLWE masks `a_rlwe`, non-zero RLWE error `e_rlwe`
   (`B_rlwe = 1`), and target index `(i, j) : Fin 4 × Fin 4`
   (noise margins: `16 < 32` and `12160 < 65537`). -/
theorem witness_hintlessPIR_r4_c4_n2_d4
    (D : Fin 4 × Fin 4 → Fin (2 ^ 1))
    (A : _root_.Matrix (Fin 4) (Fin 2) (ZMod (2 ^ 5)))
    (s : Fin 2 → ZMod (2 ^ 5))
    (s_rlwe : Negacyclic (ZMod 65537) (2 ^ 2))
    (a_rlwe : Fin 2 → Negacyclic (ZMod 65537) (2 ^ 2))
    (i j : Fin 4) :
    let P := hintlessWitnessParams
    let e : Fin 4 → ℤ := ![-1, 1, -1, 1]
    let e_rlwe : Fin 2 → Negacyclic ℤ (2 ^ 2) :=
      ![Negacyclic.ofCoeffs ![1, 0, -1, 1], Negacyclic.ofCoeffs ![0, -1, 1, 0]]
    let q := hintlessQuery P A s (fun k => ((s k).val : ℤ)) e j s_rlwe a_rlwe e_rlwe
    (P.r = 4 ∧ P.c = 4 ∧ P.n = 2 ∧ P.d = 4 ∧ P.B = 1 ∧ P.q = 32 ∧ P.Q = 65537 ∧ P.Valid) ∧
      (P.hintSize = 0 ∧
        (Cslib.Matrix.toBinary (simplePIRHint D A)).length = 40 ∧
        (serializeHintlessQueryFixed q).length +
          (serializeHintlessAnswerFixed (hintlessAnswer P D A q)).length = 448) ∧
      hintlessDecode P s_rlwe (hintlessAnswer P D A q) i = D (i, j) := by
  dsimp only
  have hvalid : hintlessWitnessParams.Valid :=
    ⟨by decide, by decide, ⟨32768, by decide⟩, by decide⟩
  have : NeZero hintlessWitnessParams.Q := HintlessPIRParams.neZero_Q hvalid
  have hcomm := hintlessPIR_zero_hint_comm hintlessWitnessParams D A
    (hintlessQuery hintlessWitnessParams A s (fun k => ((s k).val : ℤ)) ![-1, 1, -1, 1] j
      s_rlwe a_rlwe ![Negacyclic.ofCoeffs ![1, 0, -1, 1], Negacyclic.ofCoeffs ![0, -1, 1, 0]])
  have hcomm448 : hintlessOnlineCommBits hintlessWitnessParams = 448 := by decide
  refine ⟨⟨rfl, rfl, rfl, by decide, rfl, by decide, rfl, hvalid⟩,
    ⟨hcomm.1, by simp, hcomm.2.2.2.2.trans hcomm448⟩, ?_⟩
  refine hintlessPIR_correct hintlessWitnessParams D A s (fun k => ((s k).val : ℤ))
    ![-1, 1, -1, 1] s_rlwe a_rlwe
    ![Negacyclic.ofCoeffs ![1, 0, -1, 1], Negacyclic.ofCoeffs ![0, -1, 1, 0]]
    i j 1 31 1 (by decide) ?_ ?_ ?_ ?_ (by decide) (by decide)
  · intro k; fin_cases k <;> decide
  · intro k; exact (Int.cast_natCast (s k).val).trans (ZMod.natCast_zmod_val (s k))
  · intro k
    have hlt : (s k).val < 32 := ZMod.val_lt (s k)
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    omega
  · intro k t; fin_cases k <;> fin_cases t <;> decide

/-- Concrete non-vacuity witness for `hintlessPackedPIR_correct` (InspiRING 2-KSK packing) at
`r = 4, c = 4, n = 2, d = 4, B = 1, q = 32, Q = 1048575` (`b_dec = 5, ℓ = 4, B_u = 32, B_ksk = 1`,
`B_slot = 1`): packing noise `≤ 6144` and combined bound `395202 < 1048575`. -/
theorem witness_hintlessPackedPIR_d4_Q1048575
    (D : Fin 4 × Fin 4 → Fin (2 ^ 1))
    (A : _root_.Matrix (Fin 4) (Fin 2) (ZMod (2 ^ 5)))
    (s : Fin 2 → ZMod (2 ^ 5)) (i j : Fin 4)
    (s_rlwe : Negacyclic (ZMod 1048575) (2 ^ 2))
    (a_crs : Fin (2 ^ 2) → Fin (2 ^ 2) → ZMod 1048575)
    (ksk5A kskNegA : Fin 4 → Negacyclic (ZMod 1048575) (2 ^ 2)) :
    let P : HintlessPIRParams := ⟨4, 4, 2, 1, 5, 2, 1048575⟩
    let e5 : Fin 4 → Negacyclic ℤ (2 ^ 2) := fun _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let eNeg : Fin 4 → Negacyclic ℤ (2 ^ 2) := fun _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let kb : InspiRINGKeyBundle (2 ^ 2) 1048575 4 :=
      { ksk5 := fun r => (ksk5A r, ksk5A r * s_rlwe +
          (2 ^ (r.val * 5) : ZMod 1048575) •
            galoisAutomorph (two_pow_ne_zero 2) 5 odd_five s_rlwe + castPoly (e5 r))
        kskNeg := fun r => (kskNegA r, kskNegA r * s_rlwe +
          (2 ^ (r.val * 5) : ZMod 1048575) •
            galoisAutomorph (two_pow_ne_zero 2) (2 * 2 ^ 2 - 1)
              (odd_two_mul_two_pow_sub_one 2) s_rlwe + castPoly (eNeg r)) }
    let b_online : Fin (2 ^ 2) → ZMod 1048575 := fun t =>
      a_crs t ⬝ᵥ s_rlwe.coeffs +
        (((P.rlweScale : ℤ) * (((simplePIRHint D A *ᵥ s) t).val : ℤ) + 1 : ℤ) : ZMod 1048575)
    let ct_packed := hintlessPackResponse P 5 a_crs kb b_online
    let hint_rec : ZMod P.q :=
      (bfvRoundDecode P.Q P.q ((rlwePhase s_rlwe ct_packed).coeffs i).val : ZMod P.q)
    let ans := simplePIROnlineAnswer D (simplePIROnlineQuery P.B A s (fun _ => -1) j)
    let res := (ans i - hint_rec).val
    (⟨lweDecodeBlock P.w P.B res, lweDecodeBlock_lt P.w P.B res⟩ : Fin (2 ^ 1)) = D (i, j) := by
  intro P e5 eNeg kb b_online ct_packed hint_rec ans res
  have hvalid : P.Valid := ⟨by decide, by decide, ⟨524287, by decide⟩, by decide⟩
  have hti : (⟨i.val % P.d, Nat.mod_lt _ P.d_pos⟩ : Fin (2 ^ 2)) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hres := hintlessPackedPIR_correct P (ℓ := 4) (B_u := 32) (B_ksk := 1) (B_slot := 1)
    (B_e := 1) hvalid 5 (by norm_num [P]) (by decide) D A s (fun _ => -1) i j s_rlwe kb e5 eNeg
    ⟨fun _ => by simp only [kb, rlwePhase]; abel, fun _ => by simp only [kb, rlwePhase]; abel⟩
    (fun _ t => by fin_cases t <;> decide) (fun _ t => by fin_cases t <;> decide)
    a_crs b_online 1 (by dsimp only [b_online]; rw [add_sub_cancel_left, hti]; rfl)
    (by decide) (fun _ => by decide) (by norm_num [P]) (by norm_num [P, inspiringPackNoiseBound])
  apply Fin.ext
  have hval := congrArg Fin.val hres
  dsimp only [ct_packed, hint_rec, ans, res] at hval ⊢
  rwa [hti] at hval

end PaperLib.InformationTheory.Cryptography.ComputationalPIR
