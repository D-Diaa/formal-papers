module

public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased
public import PaperLib.InformationTheory.Cryptography.IdentityBasedEncryption.BonehBoyen
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# The Boneh–Boyen–Goh (`BBG '05`) constant-size-ciphertext HIBE scheme

This module defines the canonical hierarchical identity-based encryption (`HIBE`) carrier and the
Boneh–Boyen–Goh (`BBG '05`) constant-size-ciphertext HIBE scheme [BonehBoyenGoh2005] (Section 3)
over an asymmetric (Type-3) bilinear pairing `e : G₀ × G₁ → G_T` of prime order `q`
(`Cslib.Crypto.PairingGroupFamily`), achieving **constant 3-element ciphertexts**
`(c₀, c₁, c₂) ∈ G₁ × G₁ × G_T` and **constant 2-pairing decryption** regardless of the maximum
hierarchy depth `ℓ` or the identity depth `k ≤ ℓ`.

The asymmetric Decision `ℓ`-BDHE assumption, selective-ID IND-sID-CPA reduction, asymptotic
corollary, and concrete `ZMod 11` non-vacuity witnesses live in
`PaperLib.InformationTheory.Cryptography.IdentityBasedEncryption.BBGHIBESecurity`.

## Soundness guard on identities

An identity `ID : List (ZMod q)` is valid (`BBGValidID ℓ ID`) iff `ID.length ≤ ℓ` and **every**
component is nonzero (`∀ x ∈ ID, x ≠ 0`). Without `x ≠ 0`, `ID* ++ [0]` is not a prefix of `ID*`
yet has the identical identity hash `bbgIdSum δ h (ID* ++ [0]) = bbgIdSum δ h ID*`, so a secret
key for `ID* ++ [0]` decrypts ciphertexts encrypted to `ID*` (`bbg_zero_component_collision`).

## Main definitions

* `HIBE`, `HIBE.Correct`, `HIBE.delegateChain`, `HIBE.DelegateCorrect`: canonical HIBE syntax and
  zero-error decryption correctness (both fresh and after arbitrary delegation chains).
* `BBGValidID`, `bbgValidIDBool`: the nonzero-component identity validity predicate.
* `BBGMPK`, `BBGMSK`, `BBGSK`, `BBGCT`: master public/secret keys, hierarchical secret keys of
  tail length `ℓ - k` in `G₀`, and constant 3-element ciphertexts in `G₁ × G₁ × G_T`.
* `bbgPadID`, `bbgIdSum`, `bbgHash₀`, `bbgHash₁`, `bbgMPKOf`, `bbgSecretKey`, `bbgDelegateDet`,
  `bbgCiphertext`, `bbgDecrypt`, `bbgTypedHIBE`: deterministic core algorithms and the uniform
  typed `HIBE` scheme.

## Main results

* `bbgDecrypt_ciphertext_allDepths`, `bbg_correct_allDepths`, `bbg_correct_validID`: zero-error
  decryption at all depths `0 ≤ k ≤ ℓ`.
* `bbg_delegateDet_eq_secretKey`: deterministic delegation produces a secret key for
  `ID ++ [idNext]` with rerandomized exponent `r + t`.
* `bbg_delegate_dist_eq_keyGen_of_r`, `bbg_delegate_dist_eq_keyGen`,
  `bbg_delegateChain_dist_eq_keyGen`, `bbg_delegate_correct`, `bbg_delegate_correct_validID`:
  exact `PMF` indistinguishability of delegated keys from fresh `keyGen` keys, and zero-error
  decryption after arbitrary chains of `delegate` calls.
* `bbg_depth1_eq_bb1`: at depth `ℓ = 1` with `h 0 = α`, `BBG '05` coincides with `BonehBoyen`
  (`BB₁`).
* `bbg_zero_component_collision`: a key for `ID ++ [0]` decrypts ciphertexts for `ID`, witnessing
  the necessity of the nonzero-component guard in `BBGValidID`.

## References

* [D. Boneh, X. Boyen, E.-J. Goh, *Hierarchical Identity Based Encryption with Constant Size
  Ciphertext*, EUROCRYPT 2005, LNCS 3494, pp. 440–456][BonehBoyenGoh2005].
* [D. Boneh, X. Boyen, *Efficient Selective-ID Secure Identity-Based Encryption Without Random
  Oracles*, EUROCRYPT 2004, LNCS 3027, pp. 223–238][BonehBoyen2004].
-/

public section

namespace PaperLib.InformationTheory.Cryptography.IdentityBasedEncryption.BBGHIBE

open Cslib Cslib.Crypto Cslib.Probability
open PaperLib.InformationTheory.Cryptography.IdentityBasedEncryption.BonehBoyen
open scoped Cslib.Probability.PMF

/-! ### Layer 1: Canonical `HIBE` carrier -/

/-- A hierarchical identity-based encryption (HIBE) scheme ([BonehBoyenGoh2005], Section 2.1) with
master public keys `MPK`, master secret keys `MSK`, identity components `Id`, hierarchical secret
keys `SK`, messages `M`, and ciphertexts `CT`. Decryption returns `none` for rejection. -/
structure HIBE (MPK MSK Id SK M CT : Type) where
  /-- Maximum supported hierarchy depth `ℓ`. -/
  maxDepth : ℕ
  /-- Setup algorithm: sample a master public/secret key pair. -/
  setup : ProbComp (MPK × MSK)
  /-- Key generation algorithm: derive a secret key for a hierarchical identity from `msk`. -/
  keyGen : MSK → List Id → ProbComp SK
  /-- Delegation algorithm: derive a secret key for `ID ++ [idNext]` from `mpk` and a key for
  `ID`, without using `msk`. -/
  delegate : MPK → List Id → SK → Id → ProbComp SK
  /-- Encryption algorithm: encrypt a message to a hierarchical identity under `mpk`. -/
  encrypt : MPK → List Id → M → ProbComp CT
  /-- Deterministic decryption algorithm, returning `none` on rejection. -/
  decrypt : SK → CT → Option M

namespace HIBE

variable {MPK MSK Id SK M CT : Type}

/-- Zero-error decryption correctness of an HIBE scheme for freshly generated keys on every valid
identity `ID`. -/
@[expose] def Correct (S : HIBE MPK MSK Id SK M CT) (ValidId : List Id → Prop) : Prop :=
  ∀ keys ∈ (ProbComp.eval S.setup).support,
    ∀ ID, ValidId ID → ∀ m,
      ∀ sk ∈ (ProbComp.eval (S.keyGen keys.2 ID)).support,
        ∀ c ∈ (ProbComp.eval (S.encrypt keys.1 ID m)).support,
          S.decrypt sk c = some m

/-- Iterated delegation: extend a secret key for `ID` along a suffix `ext` of identity components
using only `mpk` and repeated calls to `S.delegate`. -/
@[expose] def delegateChain (S : HIBE MPK MSK Id SK M CT) (mpk : MPK) :
    List Id → SK → List Id → ProbComp SK
  | _, sk, [] => pure sk
  | ID, sk, x :: xs => do
    let sk' ← S.delegate mpk ID sk x
    S.delegateChain mpk (ID ++ [x]) sk' xs

/-- Zero-error decryption correctness after an arbitrary chain of `delegate` calls, whenever both
the starting identity `ID` and the extended identity `ID ++ ext` are valid. -/
@[expose] def DelegateCorrect (S : HIBE MPK MSK Id SK M CT) (ValidId : List Id → Prop) : Prop :=
  ∀ keys ∈ (ProbComp.eval S.setup).support,
    ∀ ID ext, ValidId ID → ValidId (ID ++ ext) → ∀ m,
      ∀ sk ∈ (ProbComp.eval (S.keyGen keys.2 ID)).support,
        ∀ sk' ∈ (ProbComp.eval (S.delegateChain keys.1 ID sk ext)).support,
          ∀ c ∈ (ProbComp.eval (S.encrypt keys.1 (ID ++ ext) m)).support,
            S.decrypt sk' c = some m

/-- Delegation correctness specializes (at `ext = []`) to key-generation correctness. -/
theorem DelegateCorrect.correct {S : HIBE MPK MSK Id SK M CT} {ValidId : List Id → Prop}
    (h : S.DelegateCorrect ValidId) : S.Correct ValidId := by
  intro keys hkeys ID hID m sk hsk c hc
  have hID' : ValidId (ID ++ []) := by simpa using hID
  have hsk' : sk ∈ (ProbComp.eval (S.delegateChain keys.1 ID sk [])).support := by
    simp [delegateChain]
  have hc' : c ∈ (ProbComp.eval (S.encrypt keys.1 (ID ++ []) m)).support := by
    simpa using hc
  exact h keys hkeys ID [] hID hID' m sk hsk sk hsk' c hc'

end HIBE

/-! ### Layer 2: BBG '05 scheme over an asymmetric Type-3 pairing group -/

/-- Valid BBG '05 hierarchical identities of depth at most `ℓ`: length `≤ ℓ` and **every**
component is nonzero. Forbidding `0` is essential for soundness (`bbg_zero_component_collision`):
otherwise `ID* ++ [0]` is not a prefix of `ID*` yet shares the exact same `bbgIdSum`. -/
@[expose] def BBGValidID {q : ℕ} (ℓ : ℕ) (ID : List (ZMod q)) : Prop :=
  ID.length ≤ ℓ ∧ ∀ x ∈ ID, x ≠ 0

/-- Boolean decision procedure for `BBGValidID ℓ ID`. -/
@[expose] def bbgValidIDBool {q : ℕ} (ℓ : ℕ) (ID : List (ZMod q)) : Bool :=
  decide (ID.length ≤ ℓ) && ID.all (fun x => decide (x ≠ 0))

/-- `bbgValidIDBool` decides `BBGValidID`. -/
theorem bbgValidIDBool_eq_true_iff {q : ℕ} {ℓ : ℕ} {ID : List (ZMod q)} :
    bbgValidIDBool ℓ ID = true ↔ BBGValidID ℓ ID := by
  simp [bbgValidIDBool, BBGValidID]

/-- Pad a hierarchical identity `ID` with trailing zeros to length `ℓ`. -/
@[expose] def bbgPadID {q : ℕ} (ℓ : ℕ) (ID : List (ZMod q)) (i : Fin ℓ) : ZMod q :=
  ID.getD i.val 0

/-- The linear identity exponent `δ + ∑_{i < ID.length} ID[i] * h_i` (ignoring indices `≥ ℓ`). -/
@[expose] def bbgIdSum {q : ℕ} {ℓ : ℕ} (δ : ZMod q) (h : Fin ℓ → ZMod q)
    (ID : List (ZMod q)) : ZMod q :=
  δ + ∑ i : Fin ID.length, ID[i] * (if hi : i.val < ℓ then h ⟨i.val, hi⟩ else 0)

/-- For identities of depth at most `ℓ`, `bbgIdSum` equals the full `Fin ℓ` sum against the
zero-padded identity `bbgPadID ℓ ID`. -/
theorem bbgIdSum_eq_sum_padID {q ℓ : ℕ} (δ : ZMod q) (h : Fin ℓ → ZMod q)
    (ID : List (ZMod q)) (hID : ID.length ≤ ℓ) :
    bbgIdSum δ h ID = δ + ∑ i : Fin ℓ, bbgPadID ℓ ID i * h i := by
  unfold bbgIdSum bbgPadID
  congr 1
  have hsum : ∑ i : Fin ID.length, ID[i] * (if hi : i.val < ℓ then h ⟨i.val, hi⟩ else 0) =
      ∑ i : Fin ID.length, ID[i] * h ⟨i.val, lt_of_lt_of_le i.isLt hID⟩ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [lt_of_lt_of_le i.isLt hID]
  rw [hsum]
  have hfilt : ∑ i : Fin ℓ, ID.getD i.val 0 * h i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i.val < ID.length),
        ID.getD i.val 0 * h i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rw [hfilt]
  refine Finset.sum_bij (fun (i : Fin ID.length) _ => (⟨i.val, lt_of_lt_of_le i.isLt hID⟩ : Fin ℓ))
    (fun i _ => by simp [i.isLt])
    (fun _ _ _ _ hij => Fin.ext (congrArg (Fin.val (n := ℓ)) hij))
    (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ => by simp [List.getD_eq_getElem?_getD])

/-- Appending one component `x` to an identity `ID` adds `x * h (ID.length)` to `bbgIdSum`. -/
theorem bbgIdSum_append_singleton {q ℓ : ℕ} (δ : ZMod q) (h : Fin ℓ → ZMod q)
    (ID : List (ZMod q)) (x : ZMod q) :
    bbgIdSum δ h (ID ++ [x]) =
      bbgIdSum δ h ID + x * (if hi : ID.length < ℓ then h ⟨ID.length, hi⟩ else 0) := by
  unfold bbgIdSum
  rw [add_assoc]
  congr 1
  let e : Fin (ID ++ [x]).length ≃ Fin (ID.length + 1) := finCongr (by simp)
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [e, List.getElem_append_left i.isLt]
  · simp [e]

/-- Appending `0` does not change `bbgIdSum`. -/
theorem bbgIdSum_append_zero {q ℓ : ℕ} (δ : ZMod q) (h : Fin ℓ → ZMod q)
    (ID : List (ZMod q)) :
    bbgIdSum δ h (ID ++ [0]) = bbgIdSum δ h ID := by
  simp [bbgIdSum_append_singleton]

section Scheme

variable (P : PairingGroupFamily)

/-- Master public key of the asymmetric BBG '05 HIBE scheme of max depth `ℓ`:
`u₁ = α • g₁`, `h₀` and `h₁, …, h_ℓ` in both `G₀` (for delegation) and `G₁` (for encryption),
and `T = (α * β) • g_T`. -/
structure BBGMPK (d : P.G₀.Desc) (ℓ : ℕ) where
  /-- `α • g₁ ∈ G₁`. -/
  u₁ : P.G₁.Carrier d
  /-- `δ • g₀ ∈ G₀` (for delegation). -/
  h₀Zero : P.G₀.Carrier d
  /-- `i ↦ h_i • g₀ ∈ G₀` (for delegation). -/
  hsZero : Fin ℓ → P.G₀.Carrier d
  /-- `δ • g₁ ∈ G₁` (for encryption). -/
  h₀One : P.G₁.Carrier d
  /-- `i ↦ h_i • g₁ ∈ G₁` (for encryption). -/
  hsOne : Fin ℓ → P.G₁.Carrier d
  /-- `(α * β) • g_T ∈ G_T`. -/
  T : P.GT.Carrier d

/-- Master secret key `(α, β, δ, h)` of the BBG '05 HIBE scheme of max depth `ℓ`. -/
structure BBGMSK (d : P.G₀.Desc) (ℓ : ℕ) where
  /-- Master exponent `α`. -/
  α : ZMod (P.G₀.order d)
  /-- Master exponent `β`. -/
  β : ZMod (P.G₀.order d)
  /-- Base hash exponent `δ`. -/
  δ : ZMod (P.G₀.order d)
  /-- Per-level hash exponents `h_0, …, h_{ℓ - 1}`. -/
  h : Fin ℓ → ZMod (P.G₀.order d)

/-- Hierarchical secret key `(a₀, a₁, bs)` in `G₀`. For an identity of depth `k ≤ ℓ`, `bs` has
length `ℓ - k` with `bs[j] = (r * h (k + j)) • g₀`. -/
@[ext]
structure BBGSK (d : P.G₀.Desc) where
  /-- Primary decryption component `(α * β + r * bbgIdSum δ h ID) • g₀`. -/
  a₀ : P.G₀.Carrier d
  /-- Randomness component `r • g₀`. -/
  a₁ : P.G₀.Carrier d
  /-- Delegation tail components `(r * h (k + j)) • g₀` for `0 ≤ j < ℓ - k`. -/
  bs : List (P.G₀.Carrier d)

instance (d : P.G₀.Desc) : DecidableEq (BBGSK P d) := fun x y =>
  decidable_of_iff (x.a₀ = y.a₀ ∧ x.a₁ = y.a₁ ∧ x.bs = y.bs)
    ⟨fun ⟨h₀, h₁, h₂⟩ => BBGSK.ext h₀ h₁ h₂, fun h => h ▸ ⟨rfl, rfl, rfl⟩⟩

/-- Constant-size BBG '05 ciphertext `(c₀, c₁, c₂) ∈ G₁ × G₁ × G_T`: **always 3 group elements**
regardless of the maximum hierarchy depth `ℓ` or identity depth `k`. -/
abbrev BBGCT (d : P.G₀.Desc) : Type :=
  P.G₁.Carrier d × P.G₁.Carrier d × P.GT.Carrier d

/-- The `G₀`-side identity hash `h₀Zero + ∑_{i < ID.length} ID[i] • hsZero i` computed from
`mpk`. -/
@[expose] def bbgHash₀ {d : P.G₀.Desc} {ℓ : ℕ} (mpk : BBGMPK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) : P.G₀.Carrier d :=
  mpk.h₀Zero + ∑ i : Fin ID.length, ID[i] • (if hi : i.val < ℓ then mpk.hsZero ⟨i.val, hi⟩ else 0)

/-- The `G₁`-side identity hash `h₀One + ∑_{i < ID.length} ID[i] • hsOne i` computed from `mpk`. -/
@[expose] def bbgHash₁ {d : P.G₀.Desc} {ℓ : ℕ} (mpk : BBGMPK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) : P.G₁.Carrier d :=
  mpk.h₀One + ∑ i : Fin ID.length, ID[i] • (if hi : i.val < ℓ then mpk.hsOne ⟨i.val, hi⟩ else 0)

/-- Derive the master public key from a master secret key `msk`. -/
@[expose] def bbgMPKOf {d : P.G₀.Desc} {ℓ : ℕ} (msk : BBGMSK P d ℓ) : BBGMPK P d ℓ where
  u₁ := msk.α • P.G₁.generator d
  h₀Zero := msk.δ • P.G₀.generator d
  hsZero i := msk.h i • P.G₀.generator d
  h₀One := msk.δ • P.G₁.generator d
  hsOne i := msk.h i • P.G₁.generator d
  T := (msk.α * msk.β) • P.GT.generator d

/-- Deterministic BBG '05 key generation for `ID` with randomness `r`. -/
@[expose] def bbgSecretKey {d : P.G₀.Desc} {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) (r : ZMod (P.G₀.order d)) : BBGSK P d where
  a₀ := (msk.α * msk.β + r * bbgIdSum msk.δ msk.h ID) • P.G₀.generator d
  a₁ := r • P.G₀.generator d
  bs := (List.range (ℓ - ID.length)).map fun j =>
    if hj : ID.length + j < ℓ then
      (r * msk.h ⟨ID.length + j, hj⟩) • P.G₀.generator d
    else 0

/-- Deterministic BBG '05 delegation from `ID` to `ID ++ [idNext]` with rerandomization `t`,
using **only** `mpk` and `sk` (never `msk`). -/
@[expose] def bbgDelegateDet {d : P.G₀.Desc} {ℓ : ℕ} (mpk : BBGMPK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) (sk : BBGSK P d)
    (idNext t : ZMod (P.G₀.order d)) : BBGSK P d where
  a₀ := sk.a₀ + idNext • sk.bs.headD 0 +
    t • (bbgHash₀ P mpk ID +
      idNext • (if h : ID.length < ℓ then mpk.hsZero ⟨ID.length, h⟩ else 0))
  a₁ := sk.a₁ + t • P.G₀.generator d
  bs := List.zipWith (fun bⱼ hⱼ => bⱼ + t • hⱼ) sk.bs.tail
    ((List.range (ℓ - (ID.length + 1))).map fun j =>
      if hj : ID.length + 1 + j < ℓ then mpk.hsZero ⟨ID.length + 1 + j, hj⟩ else 0)

/-- Constant-size (3-element) BBG '05 encryption of `m ∈ G_T` to `ID` with randomness `s`. -/
@[expose] def bbgCiphertext {d : P.G₀.Desc} {ℓ : ℕ} (mpk : BBGMPK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) (s : ZMod (P.G₀.order d))
    (m : P.GT.Carrier d) : BBGCT P d :=
  (s • P.G₁.generator d, s • bbgHash₁ P mpk ID, s • mpk.T + m)

/-- Constant-time (2-pairing) BBG '05 decryption: `c₂ - (e(a₀, c₀) - e(a₁, c₁))`. -/
@[expose] def bbgDecrypt {d : P.G₀.Desc} (sk : BBGSK P d) (ct : BBGCT P d) : P.GT.Carrier d :=
  ct.2.2 - (P.pair d sk.a₀ ct.1 - P.pair d sk.a₁ ct.2.1)

/-- The typed BBG '05 HIBE scheme over group `d` with maximum depth `ℓ`, using exact uniform
exponent sampling in `ZMod q`. -/
@[expose] noncomputable def bbgTypedHIBE (d : P.G₀.Desc) (ℓ : ℕ) :
    HIBE (BBGMPK P d ℓ) (BBGMSK P d ℓ) (ZMod (P.G₀.order d)) (BBGSK P d)
      (P.GT.Carrier d) (BBGCT P d) where
  maxDepth := ℓ
  setup := do
    let α ← $ᵗ ZMod (P.G₀.order d)
    let β ← $ᵗ ZMod (P.G₀.order d)
    let δ ← $ᵗ ZMod (P.G₀.order d)
    let h ← $ᵗ (Fin ℓ → ZMod (P.G₀.order d))
    let msk : BBGMSK P d ℓ := ⟨α, β, δ, h⟩
    return (bbgMPKOf P msk, msk)
  keyGen msk ID := (fun r => bbgSecretKey P msk ID r) <$> ($ᵗ ZMod (P.G₀.order d))
  delegate mpk ID sk idNext :=
    (fun t => bbgDelegateDet P mpk ID sk idNext t) <$> ($ᵗ ZMod (P.G₀.order d))
  encrypt mpk ID m := (fun s => bbgCiphertext P mpk ID s m) <$> ($ᵗ ZMod (P.G₀.order d))
  decrypt sk ct := some (bbgDecrypt P sk ct)

/-! #### Algebraic identities, correctness, delegation, and depth-1 bridge to `BB₁` -/

/-- `bbgHash₀` under `bbgMPKOf msk` equals `bbgIdSum msk.δ msk.h ID • g₀`. -/
theorem bbgHash₀_mpkOf {d : P.G₀.Desc} {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) :
    bbgHash₀ P (bbgMPKOf P msk) ID = bbgIdSum msk.δ msk.h ID • P.G₀.generator d := by
  unfold bbgHash₀ bbgMPKOf bbgIdSum
  rw [add_smul, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [mul_smul]

/-- `bbgHash₁` under `bbgMPKOf msk` equals `bbgIdSum msk.δ msk.h ID • g₁`. -/
theorem bbgHash₁_mpkOf {d : P.G₀.Desc} {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) :
    bbgHash₁ P (bbgMPKOf P msk) ID = bbgIdSum msk.δ msk.h ID • P.G₁.generator d := by
  unfold bbgHash₁ bbgMPKOf bbgIdSum
  rw [add_smul, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [mul_smul]

/-- **Exact decryption at all depths**: for every `ID` with `ID.length ≤ ℓ` (every depth
`0 ≤ k ≤ ℓ`), decrypting a ciphertext for `ID` with a key for `ID` recovers `m`. -/
theorem bbgDecrypt_ciphertext_allDepths {d : P.G₀.Desc} {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) (_hID : ID.length ≤ ℓ)
    (r s : ZMod (P.G₀.order d)) (m : P.GT.Carrier d) :
    bbgDecrypt P (bbgSecretKey P msk ID r)
      (bbgCiphertext P (bbgMPKOf P msk) ID s m) = m := by
  simp only [bbgDecrypt, bbgSecretKey, bbgCiphertext]
  rw [bbgHash₁_mpkOf]
  simp only [bbgMPKOf, smul_smul]
  rw [P.pair_smul_generator_smul_generator, P.pair_smul_generator_smul_generator]
  have hcancel : (s * (msk.α * msk.β)) • P.GT.generator d -
      (((msk.α * msk.β + r * bbgIdSum msk.δ msk.h ID) * s) • P.GT.generator d -
        (r * (s * bbgIdSum msk.δ msk.h ID)) • P.GT.generator d) = 0 := by
    rw [← sub_smul, ← sub_smul]
    exact (congrArg (· • P.GT.generator d) (by ring)).trans (zero_smul _ _)
  rw [add_sub_right_comm, hcancel, zero_add]

/-- **Why `BBGValidID` forbids `0` components**: a secret key for `ID ++ [0]` (which is **not** a
prefix of `ID`) decrypts any ciphertext encrypted to `ID`. -/
theorem bbg_zero_component_collision {d : P.G₀.Desc} {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) (r s : ZMod (P.G₀.order d)) (m : P.GT.Carrier d) :
    ¬ (ID ++ [0] <+: ID) ∧
      bbgDecrypt P (bbgSecretKey P msk (ID ++ [0]) r)
        (bbgCiphertext P (bbgMPKOf P msk) ID s m) = m := by
  refine ⟨fun hp => by have := hp.length_le; simp at this, ?_⟩
  simp only [bbgDecrypt, bbgSecretKey, bbgIdSum_append_zero, bbgCiphertext]
  rw [bbgHash₁_mpkOf]
  simp only [bbgMPKOf, smul_smul]
  rw [P.pair_smul_generator_smul_generator, P.pair_smul_generator_smul_generator]
  have hcancel : (s * (msk.α * msk.β)) • P.GT.generator d -
      (((msk.α * msk.β + r * bbgIdSum msk.δ msk.h ID) * s) • P.GT.generator d -
        (r * (s * bbgIdSum msk.δ msk.h ID)) • P.GT.generator d) = 0 := by
    rw [← sub_smul, ← sub_smul]
    exact (congrArg (· • P.GT.generator d) (by ring)).trans (zero_smul _ _)
  rw [add_sub_right_comm, hcancel, zero_add]

/-- **All-depths correctness of `bbgTypedHIBE`**: zero-error decryption for every identity of depth
`0 ≤ k ≤ ℓ`. -/
theorem bbg_correct_allDepths (d : P.G₀.Desc) (ℓ : ℕ) :
    (bbgTypedHIBE P d ℓ).Correct (fun ID => ID.length ≤ ℓ) := by
  intro keys hkeys ID hID m sk hsk c hc
  simp only [bbgTypedHIBE, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hkeys
  obtain ⟨α, -, β, -, δ, -, h, -, rfl⟩ := hkeys
  simp only [bbgTypedHIBE, ProbComp.eval_map, PMF.mem_support_map_iff] at hsk hc
  obtain ⟨r, -, rfl⟩ := hsk
  obtain ⟨s, -, rfl⟩ := hc
  exact congrArg some (bbgDecrypt_ciphertext_allDepths P ⟨α, β, δ, h⟩ ID hID r s m)

/-- **Deterministic delegation**: delegating a secret key for `ID` (randomness `r`) to
`ID ++ [idNext]` with rerandomization `t` produces the exact secret key for `ID ++ [idNext]` with
randomness `r + t`. -/
theorem bbg_delegateDet_eq_secretKey {d : P.G₀.Desc} {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) (hID : ID.length < ℓ)
    (r idNext t : ZMod (P.G₀.order d)) :
    bbgDelegateDet P (bbgMPKOf P msk) ID (bbgSecretKey P msk ID r) idNext t =
      bbgSecretKey P msk (ID ++ [idNext]) (r + t) := by
  have hlen : ℓ - ID.length = (ℓ - (ID.length + 1)) + 1 := by omega
  refine BBGSK.ext ?_ ?_ ?_
  · simp only [bbgDelegateDet, bbgSecretKey, bbgIdSum_append_singleton, hID, ↓reduceDIte]
    rw [bbgHash₀_mpkOf]
    have hhead : ((List.range (ℓ - ID.length)).map fun j =>
        if hj : ID.length + j < ℓ then (r * msk.h ⟨ID.length + j, hj⟩) • P.G₀.generator d
        else 0).headD 0 = (r * msk.h ⟨ID.length, hID⟩) • P.G₀.generator d := by
      rw [hlen, List.range_succ_eq_map]
      simp [hID]
    rw [hhead]
    simp only [bbgMPKOf, smul_smul, ← add_smul]
    exact congrArg (· • P.G₀.generator d) (by ring)
  · simp only [bbgDelegateDet, bbgSecretKey, add_smul]
  · simp only [bbgDelegateDet, bbgSecretKey, bbgMPKOf, List.length_append, List.length_singleton]
    rw [hlen, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp only [List.length_zipWith, List.length_map, List.length_range, min_self] at hi₁
    have hik : ID.length + 1 + i < ℓ := by omega
    have hik' : ID.length + (i + 1) < ℓ := by omega
    have hfin : (⟨ID.length + (i + 1), hik'⟩ : Fin ℓ) = ⟨ID.length + 1 + i, hik⟩ :=
      Fin.ext (by dsimp; omega)
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, Function.comp_apply,
      hik, hik', ↓reduceDIte, hfin, smul_smul, ← add_smul]
    exact congrArg (· • P.G₀.generator d) (by ring)

/-- **Delegation rerandomization (fixed parent randomness)**: for any fixed parent randomness `r`,
the output distribution of `delegate` on `bbgSecretKey msk ID r` is **identical** (`PMF` equality)
to fresh `keyGen` on `ID ++ [idNext]`. -/
theorem bbg_delegate_dist_eq_keyGen_of_r (d : P.G₀.Desc) {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) (hID : ID.length < ℓ)
    (r idNext : ZMod (P.G₀.order d)) :
    ProbComp.eval
        ((bbgTypedHIBE P d ℓ).delegate (bbgMPKOf P msk) ID (bbgSecretKey P msk ID r) idNext) =
      ProbComp.eval ((bbgTypedHIBE P d ℓ).keyGen msk (ID ++ [idNext])) := by
  simp only [bbgTypedHIBE, ProbComp.eval_map, ProbComp.eval_uniform]
  have heq : (fun t => bbgDelegateDet P (bbgMPKOf P msk) ID (bbgSecretKey P msk ID r) idNext t) =
      (fun u => bbgSecretKey P msk (ID ++ [idNext]) u) ∘ Equiv.addLeft r := by
    funext t
    exact bbg_delegateDet_eq_secretKey P msk ID hID r idNext t
  rw [heq, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv (Equiv.addLeft r)]

/-- **Delegation rerandomization**: sampling a parent key via `keyGen` and delegating it to
`ID ++ [idNext]` has the exact same `PMF` as fresh `keyGen` for `ID ++ [idNext]`. -/
theorem bbg_delegate_dist_eq_keyGen (d : P.G₀.Desc) {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (ID : List (ZMod (P.G₀.order d))) (hID : ID.length < ℓ)
    (idNext : ZMod (P.G₀.order d)) :
    ProbComp.eval (do
        let sk ← (bbgTypedHIBE P d ℓ).keyGen msk ID
        (bbgTypedHIBE P d ℓ).delegate (bbgMPKOf P msk) ID sk idNext) =
      ProbComp.eval ((bbgTypedHIBE P d ℓ).keyGen msk (ID ++ [idNext])) := by
  rw [ProbComp.eval_bind]
  simp only [bbgTypedHIBE, ProbComp.eval_map, ProbComp.eval_uniform, PMF.bind_map,
    Function.comp_def]
  have hconst : ∀ r : ZMod (P.G₀.order d),
      PMF.map (fun t => bbgDelegateDet P (bbgMPKOf P msk) ID (bbgSecretKey P msk ID r) idNext t)
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))) =
      PMF.map (fun u => bbgSecretKey P msk (ID ++ [idNext]) u)
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))) := fun r => by
    simpa only [bbgTypedHIBE, ProbComp.eval_map, ProbComp.eval_uniform] using
      bbg_delegate_dist_eq_keyGen_of_r P d msk ID hID r idNext
  simp_rw [hconst]
  exact PMF.bind_const _ _

/-- **Iterated delegation rerandomization**: sampling a key via `keyGen` and running any chain of
`delegate` calls yields the exact same `PMF` as fresh `keyGen` on `ID ++ ext`. -/
theorem bbg_delegateChain_dist_eq_keyGen (d : P.G₀.Desc) {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (ID ext : List (ZMod (P.G₀.order d))) (hlen : (ID ++ ext).length ≤ ℓ) :
    ProbComp.eval (do
        let sk ← (bbgTypedHIBE P d ℓ).keyGen msk ID
        (bbgTypedHIBE P d ℓ).delegateChain (bbgMPKOf P msk) ID sk ext) =
      ProbComp.eval ((bbgTypedHIBE P d ℓ).keyGen msk (ID ++ ext)) := by
  induction ext generalizing ID with
  | nil => simp [HIBE.delegateChain]
  | cons x xs ih =>
    have hIDlt : ID.length < ℓ := by simp at hlen; omega
    have hlen' : ((ID ++ [x]) ++ xs).length ≤ ℓ := by simpa [List.append_assoc] using hlen
    calc ProbComp.eval (do
            let sk ← (bbgTypedHIBE P d ℓ).keyGen msk ID
            (bbgTypedHIBE P d ℓ).delegateChain (bbgMPKOf P msk) ID sk (x :: xs))
        = (ProbComp.eval (do
            let sk ← (bbgTypedHIBE P d ℓ).keyGen msk ID
            (bbgTypedHIBE P d ℓ).delegate (bbgMPKOf P msk) ID sk x)).bind (fun sk' =>
            ProbComp.eval ((bbgTypedHIBE P d ℓ).delegateChain (bbgMPKOf P msk)
              (ID ++ [x]) sk' xs)) := by
          simp only [HIBE.delegateChain, ProbComp.eval_bind, PMF.bind_bind]
      _ = ProbComp.eval (do
            let sk' ← (bbgTypedHIBE P d ℓ).keyGen msk (ID ++ [x])
            (bbgTypedHIBE P d ℓ).delegateChain (bbgMPKOf P msk) (ID ++ [x]) sk' xs) := by
          rw [bbg_delegate_dist_eq_keyGen P d msk ID hIDlt x, ProbComp.eval_bind]
      _ = ProbComp.eval ((bbgTypedHIBE P d ℓ).keyGen msk (ID ++ x :: xs)) := by
          simpa [List.append_assoc] using ih (ID ++ [x]) hlen'

/-- Every key produced by a chain of `delegate` calls starting from `bbgSecretKey msk ID r` has the
form `bbgSecretKey msk (ID ++ ext) r'` for some `r'`. -/
theorem mem_support_delegateChain_of_secretKey (d : P.G₀.Desc) {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (ID ext : List (ZMod (P.G₀.order d))) (hlen : (ID ++ ext).length ≤ ℓ)
    (r : ZMod (P.G₀.order d)) {sk' : BBGSK P d}
    (hsk' : sk' ∈ (ProbComp.eval
      ((bbgTypedHIBE P d ℓ).delegateChain (bbgMPKOf P msk) ID
        (bbgSecretKey P msk ID r) ext)).support) :
    ∃ r', sk' = bbgSecretKey P msk (ID ++ ext) r' := by
  induction ext generalizing ID r with
  | nil =>
    simp only [HIBE.delegateChain, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsk'
    exact ⟨r, by simpa using hsk'⟩
  | cons x xs ih =>
    simp only [HIBE.delegateChain, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsk'
    obtain ⟨sk₁, hsk₁, hsk₂⟩ := hsk'
    simp only [bbgTypedHIBE, ProbComp.eval_map, PMF.mem_support_map_iff] at hsk₁
    obtain ⟨t, -, rfl⟩ := hsk₁
    have hIDlt : ID.length < ℓ := by simp at hlen; omega
    rw [bbg_delegateDet_eq_secretKey P msk ID hIDlt r x t] at hsk₂
    have hlen' : ((ID ++ [x]) ++ xs).length ≤ ℓ := by simpa [List.append_assoc] using hlen
    obtain ⟨r', hr'⟩ := ih (ID ++ [x]) hlen' (r + t) hsk₂
    exact ⟨r', by simpa [List.append_assoc] using hr'⟩

/-- **Multi-hop delegation correctness**: decrypting after an arbitrary chain of `delegate` calls
always returns `some m`. -/
theorem bbg_delegate_correct (d : P.G₀.Desc) (ℓ : ℕ) :
    (bbgTypedHIBE P d ℓ).DelegateCorrect (fun ID => ID.length ≤ ℓ) := by
  intro keys hkeys ID ext _hID hlen m sk hsk sk' hsk' c hc
  simp only [bbgTypedHIBE, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hkeys
  obtain ⟨α, -, β, -, δ, -, h, -, rfl⟩ := hkeys
  simp only [bbgTypedHIBE, ProbComp.eval_map, PMF.mem_support_map_iff] at hsk hc
  obtain ⟨r, -, rfl⟩ := hsk
  obtain ⟨s, -, rfl⟩ := hc
  obtain ⟨r', rfl⟩ := mem_support_delegateChain_of_secretKey P d ⟨α, β, δ, h⟩ ID ext hlen r hsk'
  exact congrArg some (bbgDecrypt_ciphertext_allDepths P ⟨α, β, δ, h⟩ (ID ++ ext) hlen r' s m)

/-- Correctness restricted to `BBGValidID ℓ`. -/
theorem bbg_correct_validID (d : P.G₀.Desc) (ℓ : ℕ) :
    (bbgTypedHIBE P d ℓ).Correct (BBGValidID ℓ) :=
  fun keys hkeys ID hID => bbg_correct_allDepths P d ℓ keys hkeys ID hID.1

/-- Delegation correctness restricted to `BBGValidID ℓ`. -/
theorem bbg_delegate_correct_validID (d : P.G₀.Desc) (ℓ : ℕ) :
    (bbgTypedHIBE P d ℓ).DelegateCorrect (BBGValidID ℓ) :=
  fun keys hkeys ID ext hID hExt =>
    bbg_delegate_correct P d ℓ keys hkeys ID ext hID.1 hExt.1

/-- **Depth-1 bridge to `BonehBoyen` (`BB₁`)**: at `ℓ = 1` and `ID = [id]`, setting `h 0 = α`
gives exact equality of `bbgCiphertext`, `(a₀, a₁)` of `bbgSecretKey` (with empty `bs`), and
`bbgDecrypt` with `BonehBoyen.bb1Ciphertext`, `bb1SecretKey`, and `bb1Decrypt`. -/
theorem bbg_depth1_eq_bb1 {d : P.G₀.Desc} (msk : BBGMSK P d 1) (hh : msk.h 0 = msk.α)
    (id r s : ZMod (P.G₀.order d)) (m : P.GT.Carrier d) (sk : BBGSK P d) (ct : BBGCT P d) :
    let msk₁ : BB1MSK P d := (msk.α, msk.β, msk.δ)
    bbgCiphertext P (bbgMPKOf P msk) [id] s m =
        bb1Ciphertext P (bb1MPKOf P msk₁) id s m ∧
      ((bbgSecretKey P msk [id] r).a₀, (bbgSecretKey P msk [id] r).a₁) =
        bb1SecretKey P msk₁ id r ∧
      (bbgSecretKey P msk [id] r).bs = [] ∧
      bbgDecrypt P sk ct = bb1Decrypt P (sk.a₀, sk.a₁) ct := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · simp [bbgCiphertext, bbgHash₁, bbgMPKOf, bb1Ciphertext, bb1MPKOf, hh, add_comm]
  · simp [bbgSecretKey, bbgIdSum, bb1SecretKey, hh, add_comm]
  · simp [bbgSecretKey]

end Scheme

end PaperLib.InformationTheory.Cryptography.IdentityBasedEncryption.BBGHIBE
