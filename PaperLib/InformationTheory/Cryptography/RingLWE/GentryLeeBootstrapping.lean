module

public import CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.Bootstrapping
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Bootstrapping
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import PaperLib.InformationTheory.Cryptography.RingLWE.AutomorphismKeySwitch
public import PaperLib.InformationTheory.Cryptography.RingLWE.CKKS

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gentry '09 Bootstrapping and Cheon+/Lee+ ('18/'21/'22) CKKS Homomorphic-Sine Bootstrapping

Formalizes abstract Gentry bootstrapping for noise-bounded homomorphic encryption together with
the mathematical core of Cheon–Han–Kim–Kim–Song ('18) and Lee–Lee–Lee–Kim–No ('21/'22) CKKS
approximate homomorphic-sine bootstrapping:

1. **Abstract Gentry '09 Bootstrapping (`BootstrappableNoiseScheme`,
   `gentry_unbounded_depth_correct`, `cslib_fixedKey_fhe_of_bootstrappable`)**:
   an abstract leveled homomorphic encryption scheme with gate noise budget
   `gateNoise bFresh bFresh ≤ bMax` and homomorphic decryption refresh `refreshNoise bMax ≤
   bFresh` evaluates Boolean/arithmetic circuits of arbitrary depth `D : ℕ` with noise bounded by
   `bMax` by refreshing after every gate; bridged directly to `CslibFrontier`'s
   `Cslib.Crypto.Homomorphic.FixedKey.fullyHomomorphic` and
   `Cslib.Crypto.Homomorphic.Leveled.correct_fixedWidth_indCPA`.
2. **Diagonal Homomorphic Linear Transform (`diagMatVec`, `diagMatVec_eq_mulVec`,
   `ckksDiagLinear`, `ckksDiagLinear_phase_and_error_le`)**:
   diagonal decomposition of `n × n` complex matrix-vector multiplication for `CoeffToSlot` and
   `SlotToCoeff`, connected to `CKKS`'s `canonicalEmbed_automorph_five` and
   `canonicalEmbed_automorph_five_pow_add` and lifted to RLWE ciphertexts via `ckksRotateBy`.
3. **Scaled Sine Modular Reduction & Double-Angle Chebyshev Iteration (`scaledSin`,
   `abs_sin_sub_le_cube_div_six`, `scaled_sine_mod_approx_le`, `doubleAngleStep`,
   `chebyshev_T_eval_cos`, `doubleAngleStep_iter_cos`, `doubleAngleStep_iter_error_le`)**:
   the cubic Taylor approximation bound `(2π² / (3q²)) |x - k q|³` for scaled sine modular
   reduction, `1`-Lipschitzness of `scaledSin`, trigonometric evaluation of Chebyshev polynomials
   `T_n(cos θ) = cos(n θ)`, double-angle cosine-to-sine recurrence, and exponential error
   amplification bound `5^r * δ₀` under `5^r * δ₀ ≤ 1 / 4`.
4. **Combined Modular-Reduction Error Bound (`ckks_bootstrap_modReduce_error_le`)**:
   end-to-end slotwise bound combining `CoeffToSlot` noise (pushed through `1`-Lipschitz
   `scaledSin`), double-angle Chebyshev approximation error, `EvalMod` noise, `SlotToCoeff` noise,
   and scaled-sine modular reduction error.
5. **Non-Vacuity Witnesses (`witness_gentry_depth10`, `witness_ckks_bootstrap_numeric`)**:
   a concrete noisy `BootstrappableNoiseScheme` evaluating a depth-10 circuit, and concrete numeric
   witnesses (`q = 1000, r = 2, δ₀ = 10⁻⁶`, and `d = 4` `2 × 2` DFT matrix `diagMatVec`).

## References
* C. Gentry, *Fully homomorphic encryption using ideal lattices*, STOC 2009, pp. 169–178
  (doi:10.1145/1536414.1536440).
* J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*, EUROCRYPT 2018, LNCS 10820, pp. 360–384 (doi:10.1007/978-3-319-78381-9_14).
* J.-W. Lee, E. Lee, Y. Lee, Y.-S. Kim, and J.-S. No, *High-Precision Bootstrapping of RNS-CKKS
  Homomorphic Encryption Using Optimal Minimax Polynomial Approximation and Inverse Sine Function*,
  EUROCRYPT 2021, LNCS 12696, pp. 618–647 (doi:10.1007/978-3-030-77870-5_22).
* Y. Lee, J.-W. Lee, Y.-S. Kim, Y. Kim, J.-S. No, and H. Kang, *High-Precision Bootstrapping for
  Approximate Homomorphic Encryption by Error Variance Minimization*, EUROCRYPT 2022, LNCS 13275,
  pp. 551–580 (doi:10.1007/978-3-031-06944-4_19).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.RingLWE

open Cslib Cslib.Crypto Probability Turing.MultiTapeTM

/-! ## Section 1: Abstract Gentry '09 Bootstrapping and CslibFrontier Bridge -/

/-- Abstract noise-tracked homomorphic encryption scheme satisfying Gentry's bootstrappability
condition: a single binary gate on fresh-noise inputs (`≤ bFresh`) stays within the decryption
capacity `bMax`, and homomorphic `refresh` restores noise from `≤ bMax` back down to
`≤ bFresh` while preserving decryption. -/
structure BootstrappableNoiseScheme where
  /-- Plaintext domain. -/
  Plain : Type
  /-- Ciphertext domain. -/
  Ct : Type
  /-- Secret-key domain. -/
  Key : Type
  /-- Binary plaintext gate operation. -/
  gateOp : Plain → Plain → Plain
  /-- Decryption under a secret key. -/
  decrypt : Key → Ct → Plain
  /-- Ciphertext noise magnitude under a secret key. -/
  noise : Key → Ct → ℝ
  /-- Homomorphic evaluation of `gateOp` on two ciphertexts. -/
  evalGate : Ct → Ct → Ct
  /-- Homomorphic ciphertext refresh (bootstrapping). -/
  refresh : Ct → Ct
  /-- Fresh-ciphertext noise budget. -/
  bFresh : ℝ
  /-- Maximum decryptable noise budget. -/
  bMax : ℝ
  /-- Worst-case gate output noise as a function of input noise budgets. -/
  gateNoise : ℝ → ℝ → ℝ
  /-- Worst-case refreshed output noise as a function of input noise budget. -/
  refreshNoise : ℝ → ℝ
  /-- Fresh noise fits inside the decryptable threshold. -/
  fresh_le_max : bFresh ≤ bMax
  /-- One homomorphic gate on fresh-noise ciphertexts stays within `bMax`. -/
  gateNoise_le_max : gateNoise bFresh bFresh ≤ bMax
  /-- Refreshing a ciphertext at noise `≤ bMax` brings noise back within `bFresh`. -/
  refreshNoise_le_fresh : refreshNoise bMax ≤ bFresh
  /-- Homomorphic gate correctness and noise bound on `bFresh`-bounded ciphertexts. -/
  evalGate_correct : ∀ k ct₁ ct₂,
    noise k ct₁ ≤ bFresh → noise k ct₂ ≤ bFresh →
    decrypt k (evalGate ct₁ ct₂) = gateOp (decrypt k ct₁) (decrypt k ct₂) ∧
    noise k (evalGate ct₁ ct₂) ≤ gateNoise bFresh bFresh
  /-- Homomorphic refresh correctness and noise reduction on `bMax`-bounded ciphertexts. -/
  refresh_correct : ∀ k ct,
    noise k ct ≤ bMax →
    decrypt k (refresh ct) = decrypt k ct ∧
    noise k (refresh ct) ≤ refreshNoise bMax

/-- Binary fan-in-2 arithmetic/Boolean circuits over indexed inputs. -/
inductive GentryCircuit : Type
  | input (idx : ℕ) : GentryCircuit
  | gate (c₁ c₂ : GentryCircuit) : GentryCircuit

/-- Multiplicative/gate depth of a `GentryCircuit`. -/
@[expose] def GentryCircuit.depth : GentryCircuit → ℕ
  | .input _ => 0
  | .gate c₁ c₂ => max c₁.depth c₂.depth + 1

/-- Plaintext evaluation of a `GentryCircuit`. -/
@[expose] def GentryCircuit.evalPlain {Plain : Type} (gateOp : Plain → Plain → Plain)
    (inputs : ℕ → Plain) : GentryCircuit → Plain
  | .input idx => inputs idx
  | .gate c₁ c₂ => gateOp (c₁.evalPlain gateOp inputs) (c₂.evalPlain gateOp inputs)

/-- Bootstrapped ciphertext evaluation of a `GentryCircuit`: refreshes after every gate. -/
@[expose] def GentryCircuit.evalBoot (S : BootstrappableNoiseScheme)
    (inCt : ℕ → S.Ct) : GentryCircuit → S.Ct
  | .input idx => inCt idx
  | .gate c₁ c₂ => S.refresh (S.evalGate (c₁.evalBoot S inCt) (c₂.evalBoot S inCt))

/-- **Gentry '09 Unbounded-Depth Bootstrapping Correctness**: by induction on arbitrary circuit
depth `D : ℕ`, refreshing after every gate evaluates any `GentryCircuit` of depth `≤ D` exactly
while maintaining ciphertext noise `≤ S.bFresh ≤ S.bMax`. -/
theorem gentry_unbounded_depth_correct (S : BootstrappableNoiseScheme) (k : S.Key)
    (inputs : ℕ → S.Plain) (inCt : ℕ → S.Ct)
    (hin : ∀ idx, S.decrypt k (inCt idx) = inputs idx ∧ S.noise k (inCt idx) ≤ S.bFresh) :
    ∀ D : ℕ, ∀ c : GentryCircuit, c.depth ≤ D →
      S.decrypt k (c.evalBoot S inCt) = c.evalPlain S.gateOp inputs ∧
      S.noise k (c.evalBoot S inCt) ≤ S.bFresh ∧
      S.noise k (c.evalBoot S inCt) ≤ S.bMax := by
  intro D
  induction D with
  | zero =>
      intro c hc
      cases c with
      | input idx => exact ⟨(hin idx).1, (hin idx).2, (hin idx).2.trans S.fresh_le_max⟩
      | gate c₁ c₂ => simp [GentryCircuit.depth] at hc
  | succ D ih =>
      intro c hc
      cases c with
      | input idx => exact ⟨(hin idx).1, (hin idx).2, (hin idx).2.trans S.fresh_le_max⟩
      | gate c₁ c₂ =>
          have hd₁ : c₁.depth ≤ D := by simp [GentryCircuit.depth] at hc; omega
          have hd₂ : c₂.depth ≤ D := by simp [GentryCircuit.depth] at hc; omega
          obtain ⟨hdec₁, hnf₁, _⟩ := ih c₁ hd₁
          obtain ⟨hdec₂, hnf₂, _⟩ := ih c₂ hd₂
          obtain ⟨hgate_dec, hgate_noise⟩ := S.evalGate_correct k _ _ hnf₁ hnf₂
          have hgate_max : S.noise k (S.evalGate (c₁.evalBoot S inCt) (c₂.evalBoot S inCt)) ≤
              S.bMax := hgate_noise.trans S.gateNoise_le_max
          obtain ⟨href_dec, href_noise⟩ := S.refresh_correct k _ hgate_max
          have href_fresh : S.noise k (GentryCircuit.evalBoot S inCt (.gate c₁ c₂)) ≤
              S.bFresh := href_noise.trans S.refreshNoise_le_fresh
          exact ⟨href_dec.trans (hgate_dec.trans (by simp [GentryCircuit.evalPlain, hdec₁, hdec₂])),
            href_fresh, href_fresh.trans S.fresh_le_max⟩

/-- **CslibFrontier Fixed-Key FHE Bridge**: direct bridge to
`Cslib.Crypto.Homomorphic.FixedKey.fullyHomomorphic`, lifting a circular-secure, IND-CPA,
polynomial-time bootstrappable scheme to an unbounded-depth fixed-key FHE scheme. -/
theorem cslib_fixedKey_fhe_of_bootstrappable {E : Cslib.Crypto.Homomorphic.Scheme}
    {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : Cslib.Crypto.Homomorphic.DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hboot : E.Bootstrappable D)
    (hsecure : Cslib.Crypto.Encryption.INDCPA E.keyGen E.encrypt)
    (hcircular : Cslib.Crypto.Encryption.CircularSecure E.keyGen E.encrypt)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encPair encUnary (encPair encBits encBool)) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    (hevaluate : IsPPTOn
      (encPair encUnary (encPair encBits (encPair (Circuits.Boolean.encCircuit 1)
        (encList encBits))))
      encBits (fun (n, pk, C, cts) => E.evaluate n pk C cts))
    (hD : ComputableInPolyTime
      (fun n => (⟨_, D.circuit n⟩ : Σ m, Circuits.Circuit Circuits.Boolean.signature m 1))
      encUnary (Circuits.Boolean.encCircuit 1)) :
    let F := Cslib.Crypto.Homomorphic.FixedKey.scheme D
    F.Correct ∧ (∀ n c, F.permitted n c) ∧ F.FixedWidth secretWidth ciphertextWidth ∧
      Cslib.Crypto.Encryption.INDCPA F.keyGen F.encrypt := by
  obtain ⟨hF_corr, hF_perm, hF_width, _, _, _, _, _, _, _, hF_ind⟩ :=
    Cslib.Crypto.Homomorphic.FixedKey.fullyHomomorphic D hE hwidth hboot hsecure hcircular
      hkeyGen hencrypt hevaluate hD
  exact ⟨hF_corr, hF_perm, hF_width, hF_ind⟩

/-- **CslibFrontier Leveled FHE Bridge**: direct bridge to
`Cslib.Crypto.Homomorphic.Leveled.correct_fixedWidth_indCPA`, packaging leveled correctness,
budget-independent polynomial widths, and IND-CPA security for any unary depth budget. -/
theorem cslib_leveled_fhe_of_bootstrappable {E : Cslib.Crypto.Homomorphic.Scheme}
    {secretWidth ciphertextWidth budget : ℕ → ℕ}
    (D : Cslib.Crypto.Homomorphic.DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hboot : E.Bootstrappable D)
    (hsecure : Cslib.Crypto.Encryption.INDCPA E.keyGen E.encrypt)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encPair encUnary (encPair encBits encBool)) encBits
      (fun (n, pk, bit) => E.encrypt n pk bit))
    (hD : ComputableInPolyTime
      (fun n => (⟨_, D.circuit n⟩ : Σ m, Circuits.Circuit Circuits.Boolean.signature m 1))
      encUnary (Circuits.Boolean.encCircuit 1))
    (hbudget : ComputableInPolyTime budget encUnary encUnary) :
    (Cslib.Crypto.Homomorphic.Leveled.scheme D budget).Correct ∧
      (Cslib.Crypto.Homomorphic.Leveled.scheme D budget).FixedWidth
        (fun n => 3 * secretWidth n + 1) (fun n => ciphertextWidth n + 1) ∧
      Cslib.Crypto.Encryption.INDCPA
        (Cslib.Crypto.Homomorphic.Leveled.scheme D budget).keyGen
        (Cslib.Crypto.Homomorphic.Leveled.scheme D budget).encrypt := by
  obtain ⟨hL_corr, hL_width, _, _, hL_ind⟩ :=
    Cslib.Crypto.Homomorphic.Leveled.correct_fixedWidth_indCPA D hE hwidth hboot hsecure
      hkeyGen hencrypt hD hbudget
  exact ⟨hL_corr, hL_width, hL_ind⟩

/-! ## Section 2: Diagonal Homomorphic Linear Transform (`CoeffToSlot` / `SlotToCoeff`) -/

/-- Diagonal-sum representation of `M * v`: `∑ k, fun j => M j (j + k) * v (j + k)`, matching
the Halevi–Shoup / Cheon+ diagonal method for `CoeffToSlot` and `SlotToCoeff` via cyclic
rotations. -/
@[expose] noncomputable def diagMatVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) : Fin n → ℂ :=
  ∑ k : Fin n, fun j => M j (j + k) * v (j + k)

/-- **Diagonal Matrix-Vector Identity**: `M.mulVec v = diagMatVec M v`, i.e.
`M.mulVec v = ∑ k, fun j => M j (j + k) * v (j + k)`. -/
theorem diagMatVec_eq_mulVec {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) :
    M.mulVec v = diagMatVec M v := by
  funext j
  simp only [Matrix.mulVec, dotProduct, diagMatVec, Finset.sum_apply]
  exact (Fintype.sum_equiv (Equiv.addLeft j) (fun k => M j (j + k) * v (j + k))
    (fun i => M j i * v i) fun _ => rfl).symm

/-- Plaintext-level `CoeffToSlot` / `SlotToCoeff` identity over `CKKS.canonicalEmbed`: summing
diagonal products `diag k * τ_{5^k}(p)` computes `M.mulVec (canonicalEmbed d hd p)` where
`M j (j + k) = canonicalEmbed d hd (diag k) j`. -/
theorem canonicalEmbed_diagTransform_eq_mulVec {m : ℕ} (hm : 2 ≤ m)
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (diag : Fin (2 ^ m / 2) → Negacyclic ℂ (2 ^ m))
    (hdiag : ∀ j k : Fin (2 ^ m / 2),
      canonicalEmbed (2 ^ m) (two_pow_ne_zero m) (diag k) j = M j (j + k))
    (p : Negacyclic ℂ (2 ^ m)) :
    canonicalEmbed (2 ^ m) (two_pow_ne_zero m)
        (∑ k : Fin (2 ^ m / 2),
          diag k * galoisAutomorph (two_pow_ne_zero m) (5 ^ k.val) (Odd.pow ckksOddFive) p) =
      M.mulVec (canonicalEmbed (2 ^ m) (two_pow_ne_zero m) p) := by
  have : NeZero (2 ^ m / 2) := ⟨(ckksHalfDim_pos hm).ne'⟩
  rw [diagMatVec_eq_mulVec, diagMatVec, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  funext j
  rw [map_mul, Pi.mul_apply, hdiag j k, canonicalEmbed_automorph_five_pow_add hm p j k]

/-- Single-rotation specialization via `CKKS`'s `canonicalEmbed_automorph_five`: rotating by
`τ_5` shifts slots by `+1 mod (d / 2)` as used in the `k = 1` diagonal term. -/
theorem canonicalEmbed_diag_step_one {m : ℕ} (hm : 2 ≤ m)
    (diag₁ p : Negacyclic ℂ (2 ^ m)) (j : Fin (2 ^ m / 2)) :
    canonicalEmbed (2 ^ m) (two_pow_ne_zero m)
        (diag₁ * galoisAutomorph (two_pow_ne_zero m) 5 ckksOddFive p) j =
      canonicalEmbed (2 ^ m) (two_pow_ne_zero m) diag₁ j *
        canonicalEmbed (2 ^ m) (two_pow_ne_zero m) p
          ⟨(j.val + 1) % (2 ^ m / 2), Nat.mod_lt _ (ckksHalfDim_pos hm)⟩ := by
  rw [map_mul, Pi.mul_apply, canonicalEmbed_automorph_five hm p j]

/-- Plaintext-ciphertext multiplication in `Negacyclic (ZMod q) d`. -/
@[expose] def ckksPlainMul {d q : ℕ} (pt : Negacyclic (ZMod q) d)
    (ct : RLWECt d q) : RLWECt d q :=
  (pt * ct.1, pt * ct.2)

theorem rlwePhase_ckksPlainMul {d q : ℕ} (s pt : Negacyclic (ZMod q) d) (ct : RLWECt d q) :
    rlwePhase s (ckksPlainMul pt ct) = pt * rlwePhase s ct := by
  simp only [rlwePhase, ckksPlainMul]; ring

/-- Homomorphic diagonal linear transform (`CoeffToSlot` / `SlotToCoeff`) on an RLWE ciphertext
using rotation keys `rotPow k` for `τ_{5^k}` and integer-encoded diagonal plaintexts `diagPt k`. -/
@[expose] def ckksDiagLinear {m q ℓ : ℕ} (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → RLWEKeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : RLWECt (2 ^ m) q) : RLWECt (2 ^ m) q :=
  ∑ k : Fin (2 ^ m / 2),
    ckksPlainMul (castPoly (diagPt k))
      (ckksRotateBy (two_pow_ne_zero m) b ℓ k.val (rotPow k) ct)

/-- **Homomorphic Diagonal Linear Transform Phase & Error Bound**: given valid rotation keys for
`τ_{5^k}`, evaluating `ckksDiagLinear` on an RLWE ciphertext encrypting `msg + err` yields a
ciphertext encrypting `msg_out + err_out` whose slotwise message vector equals
`M.mulVec (ckksEmbedInt hd msg)` (for `M j (j + k) = ckksEmbedInt hd (diagPt k) j`) and whose
error is bounded slotwise by `∑ k, B_diag k * (B_err + d * ℓ * d * B_u * B_ksk)`. -/
theorem ckksDiagLinear_phase_and_error_le {m q : ℕ} [NeZero q] (hm : 2 ≤ m)
    (b ℓ B_u B_ksk : ℕ) (hq : q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u)
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotPow : Fin (2 ^ m / 2) → RLWEKeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin (2 ^ m / 2) → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrk : ∀ k : Fin (2 ^ m / 2),
      IsCKKSKSK b s (galoisAutomorph (two_pow_ne_zero m) (5 ^ k.val) (Odd.pow ckksOddFive) s)
        (rotPow k) (e_rot k))
    (he : ∀ k j i, |(e_rot k j).coeffs i| ≤ B_ksk)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (hM : ∀ j k : Fin (2 ^ m / 2),
      ckksEmbedInt (two_pow_ne_zero m) (diagPt k) j = M j (j + k))
    (B_diag : Fin (2 ^ m / 2) → ℝ)
    (hBdiag : ∀ k j, ‖ckksEmbedInt (two_pow_ne_zero m) (diagPt k) j‖ ≤ B_diag k)
    (ct : RLWECt (2 ^ m) q) (msg err : Negacyclic ℤ (2 ^ m)) {B_err : ℝ}
    (hph : rlwePhase s ct = castPoly (msg + err))
    (hBerr : ∀ j : Fin (2 ^ m / 2), ‖ckksEmbedInt (two_pow_ne_zero m) err j‖ ≤ B_err) :
    let hd := two_pow_ne_zero m
    let msg_out : Negacyclic ℤ (2 ^ m) := ∑ k : Fin (2 ^ m / 2),
      diagPt k * galoisAutomorph hd (5 ^ k.val) (Odd.pow ckksOddFive) msg
    let err_out : Negacyclic ℤ (2 ^ m) := ∑ k : Fin (2 ^ m / 2),
      diagPt k * (galoisAutomorph hd (5 ^ k.val) (Odd.pow ckksOddFive) err -
        ksNoise (polyDecomp b ℓ (galoisAutomorph hd (5 ^ k.val) (Odd.pow ckksOddFive) ct.1))
          (e_rot k))
    rlwePhase s (ckksDiagLinear b rotPow diagPt ct) = castPoly (msg_out + err_out) ∧
      ckksEmbedInt hd msg_out = M.mulVec (ckksEmbedInt hd msg) ∧
      ∀ j : Fin (2 ^ m / 2), ‖ckksEmbedInt hd err_out j‖ ≤
        ∑ k : Fin (2 ^ m / 2), B_diag k * (B_err +
          ((2 ^ m : ℕ) : ℝ) * (ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) * (B_u : ℝ) * (B_ksk : ℝ)) := by
  let hd := two_pow_ne_zero m
  have hterm : ∀ k : Fin (2 ^ m / 2),
      let rct := ckksRotateBy hd b ℓ k.val (rotPow k) ct
      let e_ks := ksNoise (polyDecomp b ℓ (galoisAutomorph hd (5 ^ k.val) (Odd.pow ckksOddFive)
        ct.1)) (e_rot k)
      let e_k := galoisAutomorph hd (5 ^ k.val) (Odd.pow ckksOddFive) err - e_ks
      rlwePhase s (ckksPlainMul (castPoly (diagPt k)) rct) =
        castPoly (diagPt k * galoisAutomorph hd (5 ^ k.val) (Odd.pow ckksOddFive) msg +
          diagPt k * e_k) ∧
      ∀ j : Fin (2 ^ m / 2), ‖ckksEmbedInt hd e_k j‖ ≤
        B_err + ((2 ^ m : ℕ) : ℝ) * (ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) * (B_u : ℝ) * (B_ksk : ℝ) := by
    intro k
    obtain ⟨hks_ph, hks_bd⟩ := rlweAutomorphKS_phase hd b ℓ B_u B_ksk hq hBu (5 ^ k.val)
      (Odd.pow ckksOddFive) s (rotPow k) (e_rot k) (hrk k) (he k) ct
    refine ⟨?_, fun j => ?_⟩
    · rw [rlwePhase_ckksPlainMul, ckksRotateBy, hks_ph, hph, ← castPoly_galoisAutomorph,
        map_add, ← map_sub, add_sub_assoc, ← map_mul]
      congr 1; ring
    · have hks_emb : ‖ckksEmbedInt hd (ksNoise (polyDecomp b ℓ
          (galoisAutomorph hd (5 ^ k.val) (Odd.pow ckksOddFive) ct.1)) (e_rot k)) j‖ ≤
          ((2 ^ m : ℕ) : ℝ) * (ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) * (B_u : ℝ) * (B_ksk : ℝ) := by
        have h1 : ∀ i : Fin (2 ^ m), |((ksNoise (polyDecomp b ℓ
            (galoisAutomorph hd (5 ^ k.val) (Odd.pow ckksOddFive) ct.1))
              (e_rot k)).coeffs i : ℝ)| ≤
            ((ℓ * (2 ^ m) * B_u * B_ksk : ℕ) : ℝ) := fun i => by
          exact_mod_cast hks_bd i
        have h2 := norm_ckksEmbedInt_le hd _ h1 j
        simpa [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using h2
      have herr_rot : ‖ckksEmbedInt hd
          (galoisAutomorph hd (5 ^ k.val) (Odd.pow ckksOddFive) err) j‖ ≤ B_err := by
        rw [ckksEmbedInt_apply, mapPoly_galoisAutomorph, canonicalEmbed_automorph_five_pow_add hm]
        exact hBerr _
      simp only [map_sub, Pi.sub_apply]
      exact (norm_sub_le _ _).trans (add_le_add herr_rot hks_emb)
  have : NeZero (2 ^ m / 2) := ⟨(ckksHalfDim_pos hm).ne'⟩
  refine ⟨?_, ?_, fun j => ?_⟩
  · have hsum_ph : ∀ (sFin : Finset (Fin (2 ^ m / 2))) (f : Fin (2 ^ m / 2) → RLWECt (2 ^ m) q),
        rlwePhase s (∑ k ∈ sFin, f k) = ∑ k ∈ sFin, rlwePhase s (f k) := by
      intro sFin f
      induction sFin using Finset.induction_on with
      | empty => simp [rlwePhase]
      | insert a sFin ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, rlwePhase_add, ih]
    rw [ckksDiagLinear, hsum_ph]
    calc ∑ k : Fin (2 ^ m / 2), rlwePhase s (ckksPlainMul (castPoly (diagPt k))
            (ckksRotateBy hd b ℓ k.val (rotPow k) ct))
        = ∑ k : Fin (2 ^ m / 2), castPoly (diagPt k *
            galoisAutomorph hd (5 ^ k.val) (Odd.pow ckksOddFive) msg +
            diagPt k * (galoisAutomorph hd (5 ^ k.val) (Odd.pow ckksOddFive) err -
              ksNoise (polyDecomp b ℓ
                (galoisAutomorph hd (5 ^ k.val) (Odd.pow ckksOddFive) ct.1))
                (e_rot k))) := Finset.sum_congr rfl fun k _ => (hterm k).1
      _ = castPoly _ := by rw [← map_sum, Finset.sum_add_distrib]
  · rw [diagMatVec_eq_mulVec, diagMatVec, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    funext j
    rw [map_mul, Pi.mul_apply, hM j k, ckksEmbedInt_apply, mapPoly_galoisAutomorph,
      canonicalEmbed_automorph_five_pow_add hm]
    rfl
  · simp only [map_sum, Finset.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [map_mul, Pi.mul_apply, norm_mul]
    have h1 := hBdiag k j
    have h2 := (hterm k).2 j
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)

/-! ## Section 3: Scaled Sine Modular Reduction & Double-Angle Chebyshev Approximation -/

/-- Scaled sine approximation to modular reduction `(x mod q)`:
`scaledSin q x := (q / (2 * π)) * sin (2 * π * x / q)` (Cheon–Han–Kim–Kim–Song '18). -/
@[expose] noncomputable def scaledSin (q x : ℝ) : ℝ :=
  (q / (2 * Real.pi)) * Real.sin (2 * Real.pi * x / q)

/-- Cubic Taylor remainder bound for sine: `|sin u - u| ≤ |u| ^ 3 / 6` for all `u : ℝ`. -/
theorem abs_sin_sub_le_cube_div_six (u : ℝ) : |Real.sin u - u| ≤ |u| ^ 3 / 6 := by
  rw [abs_sub_comm]
  exact Real.abs_sub_sin_le u

/-- **Cheon+ '18 Scaled-Sine Modular-Reduction Bound**: for any `0 < q`, `x : ℝ`, and `k : ℤ`,
`|scaledSin q x - (x - k * q)| ≤ (2 * π ^ 2 / (3 * q ^ 2)) * |x - k * q| ^ 3`. -/
theorem scaled_sine_mod_approx_le {q : ℝ} (hq : 0 < q) (x : ℝ) (k : ℤ) :
    |scaledSin q x - (x - (k : ℝ) * q)| ≤
      (2 * Real.pi ^ 2 / (3 * q ^ 2)) * |x - (k : ℝ) * q| ^ 3 := by
  let m : ℝ := x - (k : ℝ) * q
  let u : ℝ := 2 * Real.pi * m / q
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_shift : Real.sin (2 * Real.pi * x / q) = Real.sin u := by
    have harg : 2 * Real.pi * x / q = u + (k : ℤ) * (2 * Real.pi) := by
      simp only [u, m]; field_simp [hq.ne']; ring
    rw [harg, Real.sin_add_int_mul_two_pi]
  have hm_eq : m = (q / (2 * Real.pi)) * u := by
    simp only [u]; field_simp [hq.ne', hpi.ne']
  have hdiff : scaledSin q x - m = (q / (2 * Real.pi)) * (Real.sin u - u) := by
    rw [scaledSin, hsin_shift]; nth_rw 1 [hm_eq]; ring
  have hcoeff_nn : 0 ≤ q / (2 * Real.pi) := by positivity
  rw [hdiff, abs_mul, abs_of_nonneg hcoeff_nn]
  have hcube := mul_le_mul_of_nonneg_left (abs_sin_sub_le_cube_div_six u) hcoeff_nn
  have hu_abs : |u| = (2 * Real.pi / q) * |m| := by
    rw [show u = (2 * Real.pi / q) * m by simp only [u]; ring,
      abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / q)]
  refine hcube.trans_eq ?_
  rw [hu_abs, mul_pow]
  dsimp only [m]
  field_simp [hq.ne', hpi.ne']
  ring

/-- `scaledSin q` is `1`-Lipschitz for `0 < q`: `|scaledSin q x₁ - scaledSin q x₂| ≤ |x₁ - x₂|`.
Consequently, `CoeffToSlot` noise `|x_c2s - x| ≤ ε_c2s` enters `EvalMod` with amplification
factor at most `1`. -/
theorem abs_scaledSin_sub_le {q : ℝ} (hq : 0 < q) (x₁ x₂ : ℝ) :
    |scaledSin q x₁ - scaledSin q x₂| ≤ |x₁ - x₂| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hqpi : 0 < q / (2 * Real.pi) := by positivity
  rw [scaledSin, scaledSin, ← mul_sub, abs_mul, abs_of_pos hqpi]
  have hsin := Real.abs_sin_sub_sin_le (2 * Real.pi * x₁ / q) (2 * Real.pi * x₂ / q)
  have harg : |2 * Real.pi * x₁ / q - 2 * Real.pi * x₂ / q| = (2 * Real.pi / q) * |x₁ - x₂| := by
    rw [show 2 * Real.pi * x₁ / q - 2 * Real.pi * x₂ / q = (2 * Real.pi / q) * (x₁ - x₂) by ring,
      abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / q)]
  calc (q / (2 * Real.pi)) * |Real.sin (2 * Real.pi * x₁ / q) - Real.sin (2 * Real.pi * x₂ / q)|
      ≤ (q / (2 * Real.pi)) * ((2 * Real.pi / q) * |x₁ - x₂|) :=
        mul_le_mul_of_nonneg_left (hsin.trans_eq harg) hqpi.le
    _ = |x₁ - x₂| := by field_simp [hq.ne', hpi.ne']

/-- Double-angle cosine step `y ↦ 2 y² - 1`, equal to the Chebyshev polynomial `T₂(y)`. -/
@[expose] noncomputable def doubleAngleStep (y : ℝ) : ℝ := 2 * y ^ 2 - 1

theorem doubleAngleStep_eq_chebyshev_T_two (y : ℝ) :
    doubleAngleStep y = (Polynomial.Chebyshev.T ℝ 2).eval y := by
  rw [Polynomial.Chebyshev.T_two]
  simp [doubleAngleStep]

/-- **Chebyshev Trigonometric Identity**: `(T_n).eval (cos θ) = cos (n * θ)` for all `n : ℕ`
(the basis for Lee+ '21/'22 Chebyshev minimax polynomial evaluation in CKKS bootstrapping). -/
theorem chebyshev_T_eval_cos (n : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.T ℝ n).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ) := by
  simpa only [Int.cast_natCast] using Polynomial.Chebyshev.T_real_cos θ (n : ℤ)

/-- **Iterated Double-Angle Recurrence**: `doubleAngleStep^[r] (cos θ) = cos (2 ^ r * θ)`. -/
theorem doubleAngleStep_iter_cos (r : ℕ) (θ : ℝ) :
    doubleAngleStep^[r] (Real.cos θ) = Real.cos (2 ^ r * θ) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Function.iterate_succ_apply', ih, doubleAngleStep]
      have h2 := Real.cos_two_mul (2 ^ r * θ)
      rw [show (2 : ℝ) ^ (r + 1) * θ = 2 * (2 ^ r * θ) by rw [pow_succ']; ring, h2]

/-- Cosine-to-sine double-angle identity used in CKKS `EvalMod`: evaluating `r` double-angle
steps at `cos ((2π x / q - π / 2) / 2^r)` yields `sin (2π x / q)`. -/
theorem doubleAngleStep_iter_cos_shift_eq_sin {q : ℝ} (hq : q ≠ 0) (r : ℕ) (x : ℝ) :
    doubleAngleStep^[r] (Real.cos ((2 * Real.pi * x / q - Real.pi / 2) / 2 ^ r)) =
      Real.sin (2 * Real.pi * x / q) := by
  have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
  rw [doubleAngleStep_iter_cos,
    show (2 : ℝ) ^ r * ((2 * Real.pi * x / q - Real.pi / 2) / 2 ^ r) =
      2 * Real.pi * x / q - Real.pi / 2 by field_simp [hq, h2r],
    Real.cos_sub_pi_div_two]

private lemma doubleAngleStep_step_error_le {y θ δ : ℝ} (hy : |y - Real.cos θ| ≤ δ)
    (hδ : δ ≤ 1 / 4) :
    |doubleAngleStep y - Real.cos (2 * θ)| ≤ 5 * δ := by
  let e : ℝ := y - Real.cos θ
  have hy_eq : y = Real.cos θ + e := by simp [e]
  have hcos2 : Real.cos (2 * θ) = 2 * (Real.cos θ) ^ 2 - 1 := Real.cos_two_mul θ
  have hdiff : doubleAngleStep y - Real.cos (2 * θ) = (4 * Real.cos θ + 2 * e) * e := by
    rw [doubleAngleStep, hcos2, hy_eq]; ring
  have hfac : |4 * Real.cos θ + 2 * e| ≤ 5 := by
    have h1 := abs_add_le (4 * Real.cos θ) (2 * e)
    have hcos_bd : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have he_bd : |e| ≤ 1 / 4 := hy.trans hδ
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith
  rw [hdiff, abs_mul]
  calc |4 * Real.cos θ + 2 * e| * |e| ≤ 5 * |e| :=
        mul_le_mul_of_nonneg_right hfac (abs_nonneg e)
    _ ≤ 5 * δ := mul_le_mul_of_nonneg_left hy (by norm_num)

/-- **Double-Angle Error Propagation Bound**: if the initial polynomial approximation satisfies
`|y₀ - cos θ₀| ≤ δ₀` and `5 ^ r * δ₀ ≤ 1 / 4`, then `r` double-angle iterations preserve
`|doubleAngleStep^[r] y₀ - cos (2 ^ r * θ₀)| ≤ 5 ^ r * δ₀`. -/
theorem doubleAngleStep_iter_error_le :
    ∀ {r : ℕ} {y₀ θ₀ δ₀ : ℝ},
      |y₀ - Real.cos θ₀| ≤ δ₀ → 5 ^ r * δ₀ ≤ 1 / 4 →
      |doubleAngleStep^[r] y₀ - Real.cos (2 ^ r * θ₀)| ≤ 5 ^ r * δ₀
  | 0, y₀, θ₀, δ₀, hy, _ => by simpa using hy
  | r + 1, y₀, θ₀, δ₀, hy, hδ => by
      have hδ_nn : 0 ≤ δ₀ := (abs_nonneg _).trans hy
      have h5r_le : (5 : ℝ) ^ r * δ₀ ≤ 5 ^ (r + 1) * δ₀ := by
        rw [pow_succ']
        have : (5 : ℝ) ^ r * δ₀ ≤ 5 * ((5 : ℝ) ^ r * δ₀) :=
          le_mul_of_one_le_left (by positivity) (by norm_num)
        linarith
      have ih := doubleAngleStep_iter_error_le (r := r) hy (h5r_le.trans hδ)
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc (2 : ℝ) (2 ^ r) θ₀]
      have hstep := doubleAngleStep_step_error_le ih (h5r_le.trans hδ)
      exact hstep.trans_eq (by rw [pow_succ']; ring)

/-! ## Section 4: Combined CKKS Homomorphic-Sine Modular-Reduction Error Bound -/

/-- **Combined CKKS Homomorphic-Sine Modular-Reduction Error Bound** (Cheon+ '18 / Lee+ '21/'22):
for any `x = m + k * q` with `|m| ≤ ε` (`0 < q`), `CoeffToSlot` slot value `x_c2s` with
`|x_c2s - x| ≤ ε_c2s`, depth-`r` double-angle Chebyshev approximation `y₀` of
`cos ((2π x_c2s / q - π / 2) / 2^r)` with error `δ₀` (`5^r * δ₀ ≤ 1 / 4`), `EvalMod` noise
`ε_eval`, and `SlotToCoeff` noise `ε_s2c`, the final slot output satisfies:
`‖out - m‖ ≤ (2π² / (3q²)) ε³ + (q / (2π)) (5^r δ₀) + ε_c2s + ε_eval + ε_s2c`. -/
theorem ckks_bootstrap_modReduce_error_le
    {q m ε x x_c2s ε_c2s y₀ δ₀ ε_eval ε_s2c : ℝ} {k : ℤ} {r : ℕ}
    {out_eval out : ℂ}
    (hq : 0 < q) (hx : x = m + (k : ℝ) * q) (hm : |m| ≤ ε)
    (hc2s : |x_c2s - x| ≤ ε_c2s)
    (hy : |y₀ - Real.cos ((2 * Real.pi * x_c2s / q - Real.pi / 2) / 2 ^ r)| ≤ δ₀)
    (hδ : 5 ^ r * δ₀ ≤ 1 / 4)
    (heval : ‖out_eval - (((q / (2 * Real.pi)) * doubleAngleStep^[r] y₀ : ℝ) : ℂ)‖ ≤ ε_eval)
    (hs2c : ‖out - out_eval‖ ≤ ε_s2c) :
    ‖out - (m : ℂ)‖ ≤
      (2 * Real.pi ^ 2 / (3 * q ^ 2)) * ε ^ 3 +
      (q / (2 * Real.pi)) * (5 ^ r * δ₀) +
      ε_c2s + ε_eval + ε_s2c := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hqpi : 0 ≤ q / (2 * Real.pi) := by positivity
  let ideal_c2s : ℝ := (q / (2 * Real.pi)) * doubleAngleStep^[r] y₀
  have h_mod : |scaledSin q x - m| ≤ (2 * Real.pi ^ 2 / (3 * q ^ 2)) * ε ^ 3 := by
    have hm_sub : x - (k : ℝ) * q = m := by linarith [hx]
    have happrox := scaled_sine_mod_approx_le hq x k
    rw [hm_sub] at happrox
    have hpow : |m| ^ 3 ≤ ε ^ 3 := pow_le_pow_left₀ (abs_nonneg m) hm 3
    have hcoeff : 0 ≤ 2 * Real.pi ^ 2 / (3 * q ^ 2) := by positivity
    exact happrox.trans (mul_le_mul_of_nonneg_left hpow hcoeff)
  have h_c2s_lip : |scaledSin q x_c2s - scaledSin q x| ≤ ε_c2s :=
    (abs_scaledSin_sub_le hq x_c2s x).trans hc2s
  have h_dbl : |ideal_c2s - scaledSin q x_c2s| ≤ (q / (2 * Real.pi)) * (5 ^ r * δ₀) := by
    have hcos_sin := doubleAngleStep_iter_cos_shift_eq_sin hq.ne' r x_c2s
    have herr := doubleAngleStep_iter_error_le hy hδ
    rw [show (2 : ℝ) ^ r * ((2 * Real.pi * x_c2s / q - Real.pi / 2) / 2 ^ r) =
      2 * Real.pi * x_c2s / q - Real.pi / 2 by field_simp [hq.ne'],
      Real.cos_sub_pi_div_two] at herr
    have hdiff : ideal_c2s - scaledSin q x_c2s =
        (q / (2 * Real.pi)) * (doubleAngleStep^[r] y₀ - Real.sin (2 * Real.pi * x_c2s / q)) := by
      simp only [ideal_c2s, scaledSin]; ring
    rw [hdiff, abs_mul, abs_of_nonneg hqpi]
    exact mul_le_mul_of_nonneg_left herr hqpi
  have h_real : |ideal_c2s - m| ≤
      (2 * Real.pi ^ 2 / (3 * q ^ 2)) * ε ^ 3 + (q / (2 * Real.pi)) * (5 ^ r * δ₀) + ε_c2s := by
    have h1 : |ideal_c2s - m| ≤ |ideal_c2s - scaledSin q x_c2s| + |scaledSin q x_c2s - m| := by
      rw [show ideal_c2s - m = (ideal_c2s - scaledSin q x_c2s) + (scaledSin q x_c2s - m) by ring]
      exact abs_add_le _ _
    have h2 : |scaledSin q x_c2s - m| ≤
        |scaledSin q x_c2s - scaledSin q x| + |scaledSin q x - m| := by
      rw [show scaledSin q x_c2s - m =
        (scaledSin q x_c2s - scaledSin q x) + (scaledSin q x - m) by ring]
      exact abs_add_le _ _
    linarith
  have h_realC : ‖((ideal_c2s : ℝ) : ℂ) - (m : ℂ)‖ ≤
      (2 * Real.pi ^ 2 / (3 * q ^ 2)) * ε ^ 3 + (q / (2 * Real.pi)) * (5 ^ r * δ₀) + ε_c2s := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact h_real
  have h_tri : ‖out - (m : ℂ)‖ ≤
      ‖out - out_eval‖ + ‖out_eval - (ideal_c2s : ℂ)‖ + ‖(ideal_c2s : ℂ) - (m : ℂ)‖ := by
    have hA : ‖out - (m : ℂ)‖ ≤ ‖out - out_eval‖ + ‖out_eval - (m : ℂ)‖ := by
      rw [show out - (m : ℂ) = (out - out_eval) + (out_eval - (m : ℂ)) by ring]
      exact norm_add_le _ _
    have hB : ‖out_eval - (m : ℂ)‖ ≤
        ‖out_eval - (ideal_c2s : ℂ)‖ + ‖(ideal_c2s : ℂ) - (m : ℂ)‖ := by
      rw [show out_eval - (m : ℂ) =
        (out_eval - (ideal_c2s : ℂ)) + ((ideal_c2s : ℂ) - (m : ℂ)) by ring]
      exact norm_add_le _ _
    linarith
  linarith

/-! ## Section 5: Non-Vacuity Witnesses -/

/-- Concrete noisy binary-encoding `BootstrappableNoiseScheme` (`Plain := Bool`, `Ct := ℝ`,
NAND gate `1 - ct₁ * ct₂`, `bFresh = 1 / 16`, `bMax = 1 / 4`, threshold refresh). -/
@[expose] noncomputable def concreteBootScheme : BootstrappableNoiseScheme where
  Plain := Bool
  Ct := ℝ
  Key := Unit
  gateOp a b := !(a && b)
  decrypt _ ct := decide (1 / 2 ≤ ct)
  noise _ ct := |ct - if decide (1 / 2 ≤ ct) then 1 else 0|
  evalGate ct₁ ct₂ := 1 - ct₁ * ct₂
  refresh ct := if decide (1 / 2 ≤ ct) then 1 else 0
  bFresh := 1 / 16
  bMax := 1 / 4
  gateNoise e₁ e₂ := e₁ + e₂ + e₁ * e₂
  refreshNoise _ := 0
  fresh_le_max := by norm_num
  gateNoise_le_max := by norm_num
  refreshNoise_le_fresh := by norm_num
  evalGate_correct _ ct₁ ct₂ h₁ h₂ := by
    by_cases hb1 : (1 / 2 : ℝ) ≤ ct₁ <;> by_cases hb2 : (1 / 2 : ℝ) ≤ ct₂
    · simp only [hb1, hb2, decide_true, ↓reduceIte] at h₁ h₂ ⊢
      let e₁ := ct₁ - 1; let e₂ := ct₂ - 1
      have he₁ : |e₁| ≤ 1 / 16 := h₁
      have he₂ : |e₂| ≤ 1 / 16 := h₂
      have hdiff : 1 - ct₁ * ct₂ = -(e₁ + e₂ + e₁ * e₂) := by simp only [e₁, e₂]; ring
      have hprod : |e₁ * e₂| ≤ (1 / 16) * (1 / 16) := by
        rw [abs_mul]; exact mul_le_mul he₁ he₂ (abs_nonneg _) (by norm_num)
      have herr : |1 - ct₁ * ct₂| ≤ 1 / 16 + 1 / 16 + (1 / 16) * (1 / 16) := by
        rw [hdiff, abs_neg]
        exact (abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add he₁ he₂)) hprod)
      have hdec : ¬ ((1 / 2 : ℝ) ≤ 1 - ct₁ * ct₂) := by
        have := (abs_le.mp herr).2; linarith
      simp only [hdec, decide_false, Bool.false_eq_true, ↓reduceIte, sub_zero]
      exact ⟨rfl, herr⟩
    · simp only [hb1, hb2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        sub_zero] at h₁ h₂ ⊢
      let e₁ := ct₁ - 1; let e₂ := ct₂
      have he₁ : |e₁| ≤ 1 / 16 := h₁
      have he₂ : |e₂| ≤ 1 / 16 := h₂
      have hdiff : 1 - ct₁ * ct₂ - 1 = -(e₂ + e₁ * e₂) := by simp only [e₁, e₂]; ring
      have hprod : |e₁ * e₂| ≤ (1 / 16) * (1 / 16) := by
        rw [abs_mul]; exact mul_le_mul he₁ he₂ (abs_nonneg _) (by norm_num)
      have herr : |1 - ct₁ * ct₂ - 1| ≤ 1 / 16 + 1 / 16 + (1 / 16) * (1 / 16) := by
        rw [hdiff, abs_neg]
        linarith [abs_add_le e₂ (e₁ * e₂)]
      have hdec : (1 / 2 : ℝ) ≤ 1 - ct₁ * ct₂ := by
        have := (abs_le.mp herr).1; linarith
      simp only [hdec, decide_true, ↓reduceIte]
      exact ⟨rfl, herr⟩
    · simp only [hb1, hb2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        sub_zero] at h₁ h₂ ⊢
      let e₁ := ct₁; let e₂ := ct₂ - 1
      have he₁ : |e₁| ≤ 1 / 16 := h₁
      have he₂ : |e₂| ≤ 1 / 16 := h₂
      have hdiff : 1 - ct₁ * ct₂ - 1 = -(e₁ + e₁ * e₂) := by simp only [e₁, e₂]; ring
      have hprod : |e₁ * e₂| ≤ (1 / 16) * (1 / 16) := by
        rw [abs_mul]; exact mul_le_mul he₁ he₂ (abs_nonneg _) (by norm_num)
      have herr : |1 - ct₁ * ct₂ - 1| ≤ 1 / 16 + 1 / 16 + (1 / 16) * (1 / 16) := by
        rw [hdiff, abs_neg]
        linarith [abs_add_le e₁ (e₁ * e₂)]
      have hdec : (1 / 2 : ℝ) ≤ 1 - ct₁ * ct₂ := by
        have := (abs_le.mp herr).1; linarith
      simp only [hdec, decide_true, ↓reduceIte]
      exact ⟨rfl, herr⟩
    · simp only [hb1, hb2, decide_false, Bool.false_eq_true, ↓reduceIte, sub_zero] at h₁ h₂ ⊢
      have hprod : |ct₁ * ct₂| ≤ (1 / 16) * (1 / 16) := by
        rw [abs_mul]; exact mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)
      have herr : |1 - ct₁ * ct₂ - 1| ≤ 1 / 16 + 1 / 16 + (1 / 16) * (1 / 16) := by
        rw [show 1 - ct₁ * ct₂ - 1 = -(ct₁ * ct₂) by ring, abs_neg]; linarith
      have hdec : (1 / 2 : ℝ) ≤ 1 - ct₁ * ct₂ := by
        have := (abs_le.mp herr).1; linarith
      simp only [hdec, decide_true, ↓reduceIte]
      exact ⟨rfl, herr⟩
  refresh_correct _ ct _ := by
    by_cases h : (1 / 2 : ℝ) ≤ ct <;> simp only [h, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num⟩

/-- Depth-`D` linear NAND chain witness circuit. -/
@[expose] def depthChain : ℕ → GentryCircuit
  | 0 => .input 0
  | n + 1 => .gate (depthChain n) (.input (n + 1))

theorem depthChain_depth (D : ℕ) : (depthChain D).depth = D := by
  induction D with
  | zero => rfl
  | succ D ih => simp [depthChain, GentryCircuit.depth, ih]

/-- **Non-Vacuity Witness 1 (Depth-10 Bootstrapping)**: `concreteBootScheme` evaluates the
depth-10 circuit `depthChain 10` on noisy fresh inputs (`0` or `1` with error `1 / 16`)
with exact decryption and final noise `≤ 1 / 16 ≤ 1 / 4`. -/
theorem witness_gentry_depth10 :
    let inputs : ℕ → Bool := fun idx => decide (idx % 2 = 0)
    let inCt : ℕ → concreteBootScheme.Ct := fun idx =>
      (if inputs idx then (1 : ℝ) else 0) + (1 / 16 : ℝ)
    (depthChain 10).depth = 10 ∧
    concreteBootScheme.decrypt () ((depthChain 10).evalBoot concreteBootScheme inCt) =
      (depthChain 10).evalPlain concreteBootScheme.gateOp inputs ∧
    concreteBootScheme.noise () ((depthChain 10).evalBoot concreteBootScheme inCt) ≤
      concreteBootScheme.bMax := by
  dsimp only
  have hin : ∀ idx,
      concreteBootScheme.decrypt ()
          ((if decide (idx % 2 = 0) then (1 : ℝ) else 0) + 1 / 16) =
        decide (idx % 2 = 0) ∧
      concreteBootScheme.noise ()
          ((if decide (idx % 2 = 0) then (1 : ℝ) else 0) + 1 / 16) ≤
        concreteBootScheme.bFresh := by
    intro idx
    by_cases h : idx % 2 = 0
    · simp only [concreteBootScheme, h, decide_true, ↓reduceIte]
      have hdec : (1 / 2 : ℝ) ≤ 1 + 1 / 16 := by norm_num
      simp only [hdec, decide_true, ↓reduceIte]
      exact ⟨by trivial, by norm_num⟩
    · simp only [concreteBootScheme, h, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      have hdec : ¬ ((1 / 2 : ℝ) ≤ 1 / 16) := by norm_num
      simp only [hdec, decide_false, Bool.false_eq_true, ↓reduceIte, sub_zero]
      exact ⟨by trivial, by norm_num⟩
  obtain ⟨hdec, _, hnoise⟩ := gentry_unbounded_depth_correct concreteBootScheme ()
    (fun idx => decide (idx % 2 = 0))
    (fun idx => (if decide (idx % 2 = 0) then (1 : ℝ) else 0) + 1 / 16)
    hin 10 (depthChain 10) (depthChain_depth 10).le
  exact ⟨depthChain_depth 10, hdec, hnoise⟩

/-- **Non-Vacuity Witness 2 (CKKS Homomorphic-Sine & `d = 4` `2 × 2` DFT `diagMatVec`)**:
1. For `q = 1000`, `k = 3`, `|m| ≤ 1`, `x = m + 3 * 1000`, `scaledSin 1000 x` approximates `m` to
   within `7 * 10⁻⁶`.
2. Combining `r = 2`, `δ₀ = 10⁻⁶`, `ε_c2s = ε_eval = ε_s2c = 10⁻⁴` yields total modular-reduction
   error `≤ 5 * 10⁻³`.
3. For `d = 4` (`d / 2 = 2` slots), `diagMatVec` reproduces the `2 × 2` DFT matrix product
   `![![1, 1], ![1, -1]].mulVec ![2, 3] = ![5, -1]`. -/
theorem witness_ckks_bootstrap_numeric :
    (∀ m : ℝ, |m| ≤ 1 → |scaledSin 1000 (m + (3 : ℤ) * 1000) - m| ≤ 7 * 10 ^ (-6 : ℝ)) ∧
    (∀ (m x_c2s y₀ : ℝ) (out_eval out : ℂ),
      |m| ≤ 1 →
      |x_c2s - (m + (3 : ℤ) * 1000)| ≤ 10 ^ (-4 : ℝ) →
      |y₀ - Real.cos ((2 * Real.pi * x_c2s / 1000 - Real.pi / 2) / 2 ^ 2)| ≤ 10 ^ (-6 : ℝ) →
      ‖out_eval - (((1000 / (2 * Real.pi)) * doubleAngleStep^[2] y₀ : ℝ) : ℂ)‖ ≤ 10 ^ (-4 : ℝ) →
      ‖out - out_eval‖ ≤ 10 ^ (-4 : ℝ) →
      ‖out - (m : ℂ)‖ ≤ 5 * 10 ^ (-3 : ℝ)) ∧
    (let M : Matrix (Fin (4 / 2)) (Fin (4 / 2)) ℂ := Matrix.of ![![1, 1], ![1, -1]]
     let v : Fin (4 / 2) → ℂ := ![2, 3]
     M.mulVec v = diagMatVec M v ∧ diagMatVec M v = ![5, -1]) := by
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_lo : 3 < Real.pi := Real.pi_gt_three
  refine ⟨fun m hm => ?_, fun m x_c2s y₀ out_eval out hm hc2s hy heval hs2c => ?_, ?_⟩
  · have happrox := scaled_sine_mod_approx_le (by norm_num : (0 : ℝ) < 1000) (m + (3 : ℤ) * 1000) 3
    rw [show m + ((3 : ℤ) : ℝ) * 1000 - ((3 : ℤ) : ℝ) * 1000 = m by ring] at happrox
    have hpow : |m| ^ 3 ≤ 1 := by
      calc |m| ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (abs_nonneg m) hm 3
        _ = 1 := by norm_num
    have hpi_sq : Real.pi ^ 2 < 3.15 ^ 2 :=
      pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
    have hcoeff : 2 * Real.pi ^ 2 / (3 * (1000 : ℝ) ^ 2) ≤ 7 * 10 ^ (-6 : ℝ) := by
      norm_num at hpi_sq ⊢
      linarith
    calc |scaledSin 1000 (m + (3 : ℤ) * 1000) - m|
        ≤ (2 * Real.pi ^ 2 / (3 * (1000 : ℝ) ^ 2)) * |m| ^ 3 := happrox
      _ ≤ (2 * Real.pi ^ 2 / (3 * (1000 : ℝ) ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ 7 * 10 ^ (-6 : ℝ) := by linarith
  · have h52 : (5 : ℝ) ^ 2 * 10 ^ (-6 : ℝ) ≤ 1 / 4 := by norm_num
    have hcomb := ckks_bootstrap_modReduce_error_le (q := 1000) (m := m) (ε := 1)
      (x := m + (3 : ℤ) * 1000) (x_c2s := x_c2s) (ε_c2s := 10 ^ (-4 : ℝ))
      (y₀ := y₀) (δ₀ := 10 ^ (-6 : ℝ)) (ε_eval := 10 ^ (-4 : ℝ)) (ε_s2c := 10 ^ (-4 : ℝ))
      (k := 3) (r := 2) (out_eval := out_eval) (out := out)
      (by norm_num) rfl hm hc2s hy h52 heval hs2c
    have hpi_sq : Real.pi ^ 2 < 3.15 ^ 2 :=
      pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
    have hterm1 : (2 * Real.pi ^ 2 / (3 * (1000 : ℝ) ^ 2)) * 1 ^ 3 ≤ 7 * 10 ^ (-6 : ℝ) := by
      norm_num at hpi_sq ⊢; linarith
    have hterm2 : (1000 / (2 * Real.pi)) * ((5 : ℝ) ^ 2 * 10 ^ (-6 : ℝ)) ≤ 1000 / 6 * (25e-6) := by
      have hdiv : 1000 / (2 * Real.pi) ≤ 1000 / 6 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      norm_num at hdiv ⊢; linarith
    have htot : (2 * Real.pi ^ 2 / (3 * (1000 : ℝ) ^ 2)) * 1 ^ 3 +
        (1000 / (2 * Real.pi)) * ((5 : ℝ) ^ 2 * 10 ^ (-6 : ℝ)) +
        10 ^ (-4 : ℝ) + 10 ^ (-4 : ℝ) + 10 ^ (-4 : ℝ) ≤ 5 * 10 ^ (-3 : ℝ) := by
      norm_num at hterm1 hterm2 ⊢; linarith
    exact hcomb.trans htot
  · dsimp only
    refine ⟨diagMatVec_eq_mulVec _ _, ?_⟩
    rw [← diagMatVec_eq_mulVec]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

end PaperLib.InformationTheory.Cryptography.RingLWE
