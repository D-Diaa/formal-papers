/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Languages.Probabilistic.Forking

/-!
# BDN compact multi-signatures with weighted key aggregation

This module formalizes the BLS multi-signature scheme of Boneh, Drijvers and Neven
([BDN2018], Section 3.1) over an arbitrary (asymmetric, Type-3) bilinear map
`e : G₀ × G₁ → G_T`, written additively as an `F`-bilinear map `e : G₀ →ₗ[F] G₁ →ₗ[F] G_T`.

For a list of public keys `L = [pk₁, …, pkₙ]` and key-aggregation weights
`a : G₁ → List G₁ → F` (in the paper `a(pk, L) = H₁(pk, L)`), the scheme is:

* **Key aggregation**: `apk := ∑ᵢ a(pkᵢ, L) • pkᵢ` (`bdnKeyAgg`).
* **Signing** by `skᵢ` on hash point `h = H₀(m)`: `σᵢ := (a(pkᵢ, L) * skᵢ) • h` (`bdnSign`).
* **Aggregation**: `σ := ∑ᵢ σᵢ` (`bdnAggregate`), or, from plain BLS signatures `skᵢ • h`,
  `σ := ∑ᵢ a(pkᵢ, L) • σᵢ` (`bdnAggregateWeighted`).
* **Verification**: `e(σ, g₁) = e(h, apk)` (`bdnVerify`, `bdnMultiVerify`), two pairings
  independent of `n`.

## Main definitions

* `bdnKeyAgg`, `bdnSign`, `bdnAggregate`, `bdnAggregateWeighted`, `bdnVerify`,
  `bdnMultiVerify`: the algebraic scheme.
* `bdnPairWeights`: the weights of a two-key list `[pk₁, pk₂]` drawn as two scalars.
* `BDN.BDNSpec`, `BDN.BDNForger`, `BDN.BDNForger.CallBounded`, `BDN.bdnRun`, `BDN.Wins`,
  `BDN.bdnEufCmaGame`: the random-oracle EUF-CMA game of [BDN2018], Section 3.2, with signing,
  `H₀ : {0,1}* → G₀` and `H₁` oracles, in which the adversary chooses all co-signer keys (plain
  public-key model, no proofs of possession). `H₁` is a random oracle `List G₁ → (G₁ → ZMod q)`
  with `a(pk, L) = H₁(L)(pk)`, the same random function as the paper's `H₁(pk, L)`.

## Main results

* `bdnMultiVerify_honest`, `bdnMultiVerify_weighted_of_verify`: correctness of honest and of
  weighted aggregation.
* `bdnKeyAgg_perm`, `bdnMultiVerify_perm`, `bdnMultiVerify_unique`: order invariance and unique
  multi-signatures.
* `bdn_unweighted_rogueKey_attack`: without weights the rogue key `pk₂ := β • g₁ - pk₁` makes
  `β • h` a valid multi-signature for `[pk₁, pk₂]` (the attack that weights defeat).
* `bdn_rogueKey_target_prob_eq`: with independent uniform weights, the aggregate key of
  `[pk₁, pk₂]` hits any fixed target with probability exactly `1 / q`.
* `bdnPop_extract`: the zero-loss extraction behind the proof-of-possession / known-secret-key
  unweighted variant: a multi-signature with known co-signer keys yields a plain BLS signature.
* `bdnKeyAgg_sub_of_agree`, `bdn_fork_extract`, `PairingGroupFamily.bdn_fork_extract_coCdh`: the
  extraction step of the forking proof of [BDN2018], Theorem 1: two valid forgeries for the same
  key list whose weights agree except at the challenge key give the co-CDH solution
  `(α * β) • g₀`.

The known-secret-key reduction is in `PaperLib.InformationTheory.Cryptography.AggregateSignature.
BDNSecurity`, and the full probabilistic statement of [BDN2018], Theorem 1, is
`BDN.succProbability_bdnEufCmaGame_le_coCdh` in
`PaperLib.InformationTheory.Cryptography.AggregateSignature.BDNTheorem1`.

## References

* [D. Boneh, M. Drijvers, G. Neven, *Compact Multi-Signatures for Smaller Blockchains*,
  ASIACRYPT 2018][BDN2018], Sections 3.1–3.2 and Theorem 1.
* [D. Boneh, C. Gentry, B. Lynn, H. Shacham, *Aggregate and Verifiably Encrypted Signatures
  from Bilinear Maps*, EUROCRYPT 2003][BGLS2003].
* [A. Boldyreva, *Threshold Signatures, Multisignatures and Blind Signatures Based on the
  Gap-Diffie-Hellman-Group Signature Scheme*, PKC 2003][Bol2003].
-/

public section

namespace PaperLib.InformationTheory.Cryptography.AggregateSignature

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols
open scoped ENNReal

/-! ### The algebraic scheme -/

section Algebraic

variable {F G₀ G₁ GT : Type} [CommRing F] [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
  [Module F G₀] [Module F G₁] [Module F GT]

/-- The BDN aggregate public key `apk := ∑ᵢ a(pkᵢ, L) • pkᵢ` of the key list `L`. -/
@[expose] def bdnKeyAgg (a : G₁ → List G₁ → F) (L : List G₁) : G₁ :=
  (L.map fun pk => a pk L • pk).sum

/-- The BDN signature share `(a(pk, L) * sk) • h` of the signer `(sk, pk)` in `L` on the hash
point `h = H₀(m)`. -/
@[expose] def bdnSign (a : G₁ → List G₁ → F) (sk : F) (pk : G₁) (L : List G₁) (h : G₀) : G₀ :=
  (a pk L * sk) • h

/-- Aggregation of BDN signature shares: their sum. -/
@[expose] def bdnAggregate (sigs : List G₀) : G₀ :=
  sigs.sum

/-- Weighted aggregation of plain BLS signatures `σᵢ = skᵢ • h`: `∑ᵢ a(pkᵢ, L) • σᵢ`. -/
@[expose] def bdnAggregateWeighted (a : G₁ → List G₁ → F) (L : List G₁) (sigs : List G₀) : G₀ :=
  (List.zipWith (fun pk σ => a pk L • σ) L sigs).sum

/-- BLS verification against an (aggregate) public key: `e(σ, g₁) = e(h, apk)`. -/
@[expose] def bdnVerify (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁) (apk : G₁) (h σ : G₀) : Prop :=
  e σ g₁ = e h apk

/-- BDN multi-signature verification for the key list `L`: verification against
`bdnKeyAgg a L`. -/
@[expose] def bdnMultiVerify (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁) (a : G₁ → List G₁ → F)
    (L : List G₁) (h σ : G₀) : Prop :=
  bdnVerify e g₁ (bdnKeyAgg a L) h σ

instance [DecidableEq GT] (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ apk : G₁) (h σ : G₀) :
    Decidable (bdnVerify e g₁ apk h σ) :=
  inferInstanceAs (Decidable (e σ g₁ = e h apk))

instance [DecidableEq GT] (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁) (a : G₁ → List G₁ → F)
    (L : List G₁) (h σ : G₀) : Decidable (bdnMultiVerify e g₁ a L h σ) :=
  inferInstanceAs (Decidable (bdnVerify e g₁ (bdnKeyAgg a L) h σ))

variable (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁)

/-- Honest shares against a fixed key list `L` pair like the corresponding weighted keys. -/
private theorem pair_sum_honest (a : G₁ → List G₁ → F) (L : List G₁) (h : G₀) (sks : List F) :
    e (sks.map fun sk => bdnSign a sk (sk • g₁) L h).sum g₁ =
      e h ((sks.map (· • g₁)).map fun pk => a pk L • pk).sum := by
  induction sks with
  | nil => simp
  | cons sk sks ih =>
    simp only [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply]
    rw [ih]
    simp only [bdnSign, map_smul, LinearMap.smul_apply, mul_smul]

/-- **Correctness** ([BDN2018], Section 3.1): honest signature shares of the signers
`L = sks.map (· • g₁)` aggregate to a valid multi-signature for `L`. -/
theorem bdnMultiVerify_honest (a : G₁ → List G₁ → F) (sks : List F) (h : G₀) :
    bdnMultiVerify e g₁ a (sks.map (· • g₁)) h
      (bdnAggregate (sks.map fun sk => bdnSign a sk (sk • g₁) (sks.map (· • g₁)) h)) :=
  pair_sum_honest e g₁ a _ h sks

/-- Weighted sums of individually valid signatures pair like the weighted keys. -/
private theorem pair_sum_weighted (h : G₀) (w : G₁ → F) :
    ∀ (L : List G₁) (sigs : List G₀), L.length = sigs.length →
      (∀ i (h₁ : i < sigs.length) (h₂ : i < L.length), e sigs[i] g₁ = e h L[i]) →
      e (List.zipWith (fun pk σ => w pk • σ) L sigs).sum g₁ = e h (L.map fun pk => w pk • pk).sum
  | [], _, _, _ => by simp
  | _ :: _, [], hlen, _ => by simp at hlen
  | pk :: L, σ :: sigs, hlen, hv => by
    have h0 := hv 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    have ih := pair_sum_weighted h w L sigs (by simpa using hlen)
      fun i h₁ h₂ => by
        have := hv (i + 1) (by simpa using h₁) (by simpa using h₂)
        simpa only [List.getElem_cons_succ] using this
    simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, map_add,
      LinearMap.add_apply, ih, map_smul, LinearMap.smul_apply, h0]

/-- **Correctness of weighted aggregation** ([BDN2018], Section 3.1): plain BLS signatures that
are individually valid for the keys of `L` combine, with weights `a(pkᵢ, L)`, into a valid
multi-signature for `L`. -/
theorem bdnMultiVerify_weighted_of_verify (a : G₁ → List G₁ → F) (L : List G₁) (h : G₀)
    (sigs : List G₀) (hlen : L.length = sigs.length)
    (hv : ∀ i (h₁ : i < sigs.length) (h₂ : i < L.length), e sigs[i] g₁ = e h L[i]) :
    bdnMultiVerify e g₁ a L h (bdnAggregateWeighted a L sigs) :=
  pair_sum_weighted e g₁ h (fun pk => a pk L) L sigs hlen hv

/-- **Order invariance of key aggregation**: permuting the key list does not change the aggregate
key, provided the weights do not depend on the order. -/
theorem bdnKeyAgg_perm {a : G₁ → List G₁ → F} {L₁ L₂ : List G₁} (hp : L₁.Perm L₂)
    (ha : ∀ pk, a pk L₁ = a pk L₂) : bdnKeyAgg a L₁ = bdnKeyAgg a L₂ := by
  unfold bdnKeyAgg
  simp only [ha]
  exact (hp.map _).sum_eq

/-- **Order invariance of verification**: a multi-signature for `L₁` is one for every permutation
`L₂` of it, provided the weights do not depend on the order. -/
theorem bdnMultiVerify_perm {a : G₁ → List G₁ → F} {L₁ L₂ : List G₁} (hp : L₁.Perm L₂)
    (ha : ∀ pk, a pk L₁ = a pk L₂) (h σ : G₀) :
    bdnMultiVerify e g₁ a L₁ h σ ↔ bdnMultiVerify e g₁ a L₂ h σ := by
  unfold bdnMultiVerify
  rw [bdnKeyAgg_perm hp ha]

/-- **Unique multi-signatures**: when `σ ↦ e(σ, g₁)` is injective, a key list and hash point have
at most one valid multi-signature. -/
theorem bdnMultiVerify_unique (hinj : Function.Injective fun σ : G₀ => e σ g₁)
    {a : G₁ → List G₁ → F} {L : List G₁} {h σ₁ σ₂ : G₀} (h₁ : bdnMultiVerify e g₁ a L h σ₁)
    (h₂ : bdnMultiVerify e g₁ a L h σ₂) : σ₁ = σ₂ :=
  hinj (h₁.trans h₂.symm)

/-! ### Rogue keys -/

/-- **The rogue-key attack on unweighted aggregation**: with all weights `1`, for any honest key
`pk₁` and hash point `h`, the rogue key `pk₂ := β • g₁ - pk₁` lets an adversary knowing only `β`
produce the valid multi-signature `β • h` for `[pk₁, pk₂]`. -/
theorem bdn_unweighted_rogueKey_attack (pk₁ : G₁) (h : G₀) (β : F) :
    bdnMultiVerify e g₁ (fun _ _ => 1) [pk₁, β • g₁ - pk₁] h (β • h) := by
  simp [bdnMultiVerify, bdnVerify, bdnKeyAgg, map_smul]

/-- With all weights `1`, the rogue key `-pk₁` cancels `pk₁`: the aggregate key is `0`. -/
theorem bdnKeyAgg_unweighted_neg (pk₁ : G₁) :
    bdnKeyAgg (fun _ _ => (1 : F)) [pk₁, -pk₁] = 0 := by
  simp [bdnKeyAgg]

/-- The weights of a two-key list drawn as two scalars: `a₁` for `pk₁` and `a₂` otherwise. -/
@[expose] def bdnPairWeights [DecidableEq G₁] (pk₁ : G₁) (a₁ a₂ : F) : G₁ → List G₁ → F :=
  fun pk _ => if pk = pk₁ then a₁ else a₂

theorem bdnKeyAgg_bdnPairWeights [DecidableEq G₁] {pk₁ pk₂ : G₁} (hne : pk₂ ≠ pk₁) (a₁ a₂ : F) :
    bdnKeyAgg (bdnPairWeights pk₁ a₁ a₂) [pk₁, pk₂] = a₁ • pk₁ + a₂ • pk₂ := by
  simp [bdnKeyAgg, bdnPairWeights, hne]

/-! ### Extraction lemmas -/

/-- Weighted sums with weights agreeing on the list are equal. -/
private theorem sum_map_smul_congr (w₁ w₂ : G₁ → F) (l : List G₁)
    (hw : ∀ pk ∈ l, w₁ pk = w₂ pk) :
    (l.map fun pk => w₁ pk • pk).sum = (l.map fun pk => w₂ pk • pk).sum := by
  rw [List.map_congr_left fun pk hpk => by rw [hw pk hpk]]

/-- Weighted sums over a duplicate-free list whose weights agree except at `pk` differ by the
difference of the weights at `pk`. -/
private theorem sum_map_smul_sub_of_agree (w₁ w₂ : G₁ → F) (pk : G₁) :
    ∀ l : List G₁, l.Nodup → pk ∈ l → (∀ x ∈ l, x ≠ pk → w₁ x = w₂ x) →
      (l.map fun x => w₁ x • x).sum - (l.map fun x => w₂ x • x).sum = (w₁ pk - w₂ pk) • pk
  | [], _, hmem, _ => absurd hmem (List.not_mem_nil)
  | x :: l, hnd, hmem, hw => by
    obtain ⟨hx, hnd⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hxp : x = pk
    · subst hxp
      rw [sum_map_smul_congr w₁ w₂ l fun y hy => hw y (List.mem_cons_of_mem _ hy)
        fun h => hx (h ▸ hy), sub_smul]
      abel
    · have hpl : pk ∈ l := (List.mem_cons.mp hmem).resolve_left (Ne.symm hxp)
      have ih := sum_map_smul_sub_of_agree w₁ w₂ pk l hnd hpl
        fun y hy => hw y (List.mem_cons_of_mem _ hy)
      rw [hw x List.mem_cons_self hxp, ← ih]
      abel

/-- Two aggregate keys of the same duplicate-free list `L ∋ pk` whose weights agree on every key
other than `pk` differ by `(a₁(pk, L) - a₂(pk, L)) • pk`: the common part
`X = ∑_{pk' ≠ pk} a(pk', L) • pk'` cancels. -/
theorem bdnKeyAgg_sub_of_agree {a₁ a₂ : G₁ → List G₁ → F} {L : List G₁} {pk : G₁}
    (hnd : L.Nodup) (hmem : pk ∈ L) (hagree : ∀ x ∈ L, x ≠ pk → a₁ x L = a₂ x L) :
    bdnKeyAgg a₁ L - bdnKeyAgg a₂ L = (a₁ pk L - a₂ pk L) • pk :=
  sum_map_smul_sub_of_agree (fun x => a₁ x L) (fun x => a₂ x L) pk L hnd hmem hagree

end Algebraic

section FieldExtraction

variable {F G₀ G₁ GT : Type} [Field F] [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
  [Module F G₀] [Module F G₁] [Module F GT] (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁)

/-- **Zero-loss extraction for unweighted multi-signatures with known co-signer keys** (the
proof-of-possession / known-secret-key variant, [BDN2018], Section 3.3 and [Bol2003]): if the key
list `L` is, up to order, `c` copies of the challenge key `pk` together with keys `sk • g₁` whose
secret keys `sks` are known, and `c` is invertible, then a valid unweighted multi-signature `σ`
yields the plain BLS signature `c⁻¹ • (σ - ∑ sk • h)` on `h` under `pk`. -/
theorem bdnPop_extract {L : List G₁} {pk : G₁} {c : ℕ} {sks : List F}
    (hL : L.Perm (List.replicate c pk ++ sks.map (· • g₁))) (hc : (c : F) ≠ 0) {h σ : G₀}
    (hσ : bdnMultiVerify e g₁ (fun _ _ => 1) L h σ) :
    e ((c : F)⁻¹ • (σ - (sks.map (· • h)).sum)) g₁ = e h pk := by
  have hagg : bdnKeyAgg (fun _ _ => (1 : F)) L = (c : F) • pk + (sks.map (· • g₁)).sum := by
    simp only [bdnKeyAgg, one_smul, List.map_id']
    rw [hL.sum_eq, List.sum_append, List.sum_replicate, Nat.cast_smul_eq_nsmul]
  have hpair : ∀ l : List F, e (l.map (· • h)).sum g₁ = e h (l.map (· • g₁)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply, ih, map_smul,
        LinearMap.smul_apply]
  have hσ' : e σ g₁ = e h ((c : F) • pk + (sks.map (· • g₁)).sum) := hagg ▸ hσ
  rw [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, hσ', hpair, map_add,
    add_sub_cancel_right, map_smul, inv_smul_smul₀ hc]

/-- **Forking extraction** ([BDN2018], proof of Theorem 1): two valid multi-signatures `σ₁, σ₂`
for the same duplicate-free key list `L ∋ pk` with `pk = α • g₁`, on hash points `r₁ • v` and
`r₂ • v`, under weights that agree on `L` except at `pk` and differ at `pk`, determine `α • v`. -/
theorem bdn_fork_extract (hinj : Function.Injective fun σ : G₀ => e σ g₁)
    {a₁ a₂ : G₁ → List G₁ → F} {L : List G₁} {α : F} {v σ₁ σ₂ : G₀} {r₁ r₂ : F}
    (hnd : L.Nodup) (hmem : α • g₁ ∈ L)
    (hagree : ∀ x ∈ L, x ≠ α • g₁ → a₁ x L = a₂ x L) (hdiff : a₁ (α • g₁) L ≠ a₂ (α • g₁) L)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (h₁ : bdnMultiVerify e g₁ a₁ L (r₁ • v) σ₁)
    (h₂ : bdnMultiVerify e g₁ a₂ L (r₂ • v) σ₂) :
    (a₁ (α • g₁) L - a₂ (α • g₁) L)⁻¹ • (r₁⁻¹ • σ₁ - r₂⁻¹ • σ₂) = α • v := by
  have hsub := bdnKeyAgg_sub_of_agree hnd hmem hagree
  have hδ : a₁ (α • g₁) L - a₂ (α • g₁) L ≠ 0 := sub_ne_zero.mpr hdiff
  apply hinj
  simp only [bdnMultiVerify, bdnVerify] at h₁ h₂
  have key : e (r₁⁻¹ • σ₁ - r₂⁻¹ • σ₂) g₁ = e v (bdnKeyAgg a₁ L - bdnKeyAgg a₂ L) := by
    rw [map_sub, LinearMap.sub_apply, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, h₁, h₂, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, inv_smul_smul₀ hr₁, inv_smul_smul₀ hr₂, map_sub]
  change e (_ • _) g₁ = e (α • v) g₁
  rw [map_smul, LinearMap.smul_apply, key, hsub, map_smul, map_smul, smul_smul,
    inv_mul_cancel₀ hδ, one_smul, map_smul, LinearMap.smul_apply]

end FieldExtraction

/-! ### The random-oracle game -/

namespace BDN

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- The scalars `ZMod q` of the pairing group with parameters `d`. -/
abbrev Scalar : Type := ZMod (P.G₀.order d)

/-- The calls of a BDN forger: signing `Sign(m)`, the message hash `H₀(m)`, and the
key-aggregation hash `H₁(L)`. -/
abbrev BDNQuery : Type := List Bool ⊕ (List Bool ⊕ List (P.G₁.Carrier d))

/-- Answers to the forger's calls: `Sign(m), H₀(m) ∈ G₀`, and `H₁(L) : G₁ → ZMod q`, the weight
function of the key list `L`, so that `a(pk, L) = H₁(L)(pk)`. A random oracle `List G₁ → (G₁ →
ZMod q)` is the same random function as the paper's `H₁ : G₁ × List G₁ → ZMod q`. -/
abbrev BDNSpec : OracleSpec (BDNQuery P d) :=
  (fun _ : List Bool => P.G₀.Carrier d) ⊕ₒ
    ((fun _ : List Bool => P.G₀.Carrier d) ⊕ₒ
      (fun _ : List (P.G₁.Carrier d) => P.G₁.Carrier d → Scalar P d))

/-- A BDN forger with explicit coins: given the challenge key `pk*`, it calls the signer (for
`pk*`, inside co-signer lists it chooses itself) and both random oracles, and outputs a key list
`L`, a message `m*` and a candidate multi-signature `σ`. -/
structure BDNForger where
  /-- The forger's coins. -/
  Coins : Type
  /-- Draw the forger's coins. -/
  coins : PMF Coins
  /-- Forge, calling `Sign`, `H₀`, `H₁`. -/
  forge : P.G₁.Carrier d → Coins →
    OracleComp (BDNSpec P d) (List (P.G₁.Carrier d) × List Bool × P.G₀.Carrier d)

variable {P d}

/-- Cost of a signing call. -/
@[expose] def signCost : BDNQuery P d → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- Cost of an `H₀` call. -/
@[expose] def hash₀Cost : BDNQuery P d → ℕ
  | .inr (.inl _) => 1
  | _ => 0

/-- Cost of an `H₁` call. -/
@[expose] def hash₁Cost : BDNQuery P d → ℕ
  | .inr (.inr _) => 1
  | _ => 0

/-- The forger makes at most `Qs` signing, `Q₀` `H₀` and `Q₁` `H₁` calls on every path. -/
@[expose] def BDNForger.CallBounded (A : BDNForger P d) (Qs Q₀ Q₁ : ℕ) : Prop :=
  ∀ pk coins, OracleComp.IsCostBounded signCost (A.forge pk coins) Qs ∧
    OracleComp.IsCostBounded hash₀Cost (A.forge pk coins) Q₀ ∧
    OracleComp.IsCostBounded hash₁Cost (A.forge pk coins) Q₁

/-- The output of a forger run followed by the verifier's hash calls: the forgery `(L, m*, σ)`,
`H₀(m*)` and `H₁(L)`. -/
abbrev RunOutput (P : PairingGroupFamily) (d : P.G₀.Desc) : Type :=
  (List (P.G₁.Carrier d) × List Bool × P.G₀.Carrier d) × P.G₀.Carrier d ×
    (P.G₁.Carrier d → Scalar P d)

/-- Run the forger, then make the verifier's calls `H₀(m*)` and `H₁(L)`. -/
@[expose] def bdnRun (A : BDNForger P d) (pk : P.G₁.Carrier d) (s : A.Coins) :
    OracleComp (BDNSpec P d) (RunOutput P d) := do
  let out ← A.forge pk s
  let h ← OracleComp.query (spec := BDNSpec P d) (.inr (.inl out.2.1))
  let w ← OracleComp.query (spec := BDNSpec P d) (.inr (.inr out.1))
  return (out, h, w)

/-- The winning condition for challenge key `pk` and signed messages `signed`: the key list has
no repeats and contains `pk`, `m*` was never signed, and `σ` is a valid multi-signature on
`H₀(m*)` under the weights `H₁(L)`. -/
@[expose] def Wins (pk : P.G₁.Carrier d) (out : RunOutput P d) (signed : List (List Bool)) :
    Prop :=
  out.1.1.Nodup ∧ pk ∈ out.1.1 ∧ out.1.2.1 ∉ signed ∧
    bdnMultiVerify (P.pair d) (P.G₁.generator d) (fun pk' _ => out.2.2 pk') out.1.1 out.2.1
      out.1.2.2

instance (pk : P.G₁.Carrier d) (out : RunOutput P d) (signed : List (List Bool)) :
    Decidable (Wins pk out signed) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Game state: the `H₀` table, the `H₁` table, and the signed messages. -/
abbrev GameState (P : PairingGroupFamily) (d : P.G₀.Desc) : Type :=
  List (List Bool × P.G₀.Carrier d) ×
    List (List (P.G₁.Carrier d) × (P.G₁.Carrier d → Scalar P d)) × List (List Bool)

variable [Fintype (P.G₀.Carrier d)] [Fintype (P.G₁.Carrier d)]

/-- Answer the forger's calls under the secret key `α`: `H₀` and `H₁` are lazy uniform random
oracles; `Sign(m)` returns `α • H₀(m)` and logs `m`. -/
@[expose] noncomputable def gameHandler (α : Scalar P d) :
    (q : BDNQuery P d) → StateT (GameState P d) PMF (BDNSpec P d q)
  | .inl m => fun s => do
    let h ← (ROMSignature.oracle (P.G₀.Carrier d) m).run s.1
    return (α • h.1, (h.2, s.2.1, m :: s.2.2))
  | .inr (.inl m) => fun s => do
    let h ← (ROMSignature.oracle (P.G₀.Carrier d) m).run s.1
    return (h.1, (h.2, s.2))
  | .inr (.inr L) => fun s => do
    let w ← (ROMSignature.oracle (P.G₁.Carrier d → Scalar P d) L).run s.2.1
    return (w.1, (s.1, w.2, s.2.2))

variable (P d) in
/-- **The BDN EUF-CMA game** ([BDN2018], Section 3.2): draw `α`, give `pk* = α • g₁` to the
forger, answer its calls with `gameHandler α`, then evaluate `H₀(m*)` and `H₁(L)` on the shared
tables. The forger wins when `L` has no repeats, contains `pk*`, `m*` was never signed, and `σ` is
a valid multi-signature (`Wins`). No proof of possession of co-signer keys is required. -/
@[expose] noncomputable def bdnEufCmaGame (A : BDNForger P d) : PMF Bool := do
  let α ← PMF.uniformOfFintype (Scalar P d)
  let s ← A.coins
  let res ← (OracleComp.interpret (gameHandler α) (bdnRun A (α • P.G₁.generator d) s)).run
    ([], [], [])
  return decide (Wins (α • P.G₁.generator d) res.1 res.2.2.2)

end BDN

namespace PairingGroupFamily

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- **Forking extraction in a pairing group** ([BDN2018], proof of Theorem 1): from two valid BDN
multi-signatures on hash points `r₁ • (β • g₀)`, `r₂ • (β • g₀)` for the same duplicate-free key
list containing `pk* = α • g₁`, with weights agreeing on `L` except at `pk*` and differing at
`pk*`, the co-CDH solution `(α * β) • g₀` is computed without knowing `α` or `β`. -/
theorem bdn_fork_extract_coCdh {a₁ a₂ : P.G₁.Carrier d → List (P.G₁.Carrier d) →
      ZMod (P.G₀.order d)} {L : List (P.G₁.Carrier d)} {α β r₁ r₂ : ZMod (P.G₀.order d)}
    {σ₁ σ₂ : P.G₀.Carrier d} (hnd : L.Nodup) (hmem : α • P.G₁.generator d ∈ L)
    (hagree : ∀ x ∈ L, x ≠ α • P.G₁.generator d → a₁ x L = a₂ x L)
    (hdiff : a₁ (α • P.G₁.generator d) L ≠ a₂ (α • P.G₁.generator d) L)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h₁ : bdnMultiVerify (P.pair d) (P.G₁.generator d) a₁ L (r₁ • β • P.G₀.generator d) σ₁)
    (h₂ : bdnMultiVerify (P.pair d) (P.G₁.generator d) a₂ L (r₂ • β • P.G₀.generator d) σ₂) :
    (a₁ (α • P.G₁.generator d) L - a₂ (α • P.G₁.generator d) L)⁻¹ • (r₁⁻¹ • σ₁ - r₂⁻¹ • σ₂) =
      (α * β) • P.G₀.generator d := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  rw [bdn_fork_extract (P.pair d) (P.G₁.generator d) (P.pair_right_generator_injective d) hnd hmem
    hagree hdiff hr₁ hr₂ h₁ h₂, mul_smul]

end PairingGroupFamily

/-! ### The weighted aggregate key of a rogue pair is uniform -/

section RogueKeyProbability

variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]

/-- A uniform scalar times a nonzero element of a group of prime order `q` hits any fixed point
with probability `1 / q`. -/
private theorem uniform_smul_hit (hcard : Nat.card G = q) {pk : G} (hpk : pk ≠ 0) (y : G) :
    ((PMF.uniformOfFintype (ZMod q)).map fun a => decide (a • pk = y)) true = (q : ℝ≥0∞)⁻¹ := by
  have hfin : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact (Fact.out : q.Prime).ne_zero)
  have hbij : Function.Bijective fun a : ZMod q => a • pk :=
    (smul_left_injective (ZMod q) hpk).bijective_of_nat_card_le (by rw [hcard, Nat.card_zmod])
  obtain ⟨a₀, ha₀⟩ := hbij.2 y
  rw [PMF.map_apply, tsum_eq_single a₀]
  · simp [ha₀, PMF.uniformOfFintype_apply, ZMod.card]
  · intro a ha
    have : a • pk ≠ y := fun h => ha (hbij.1 (h.trans ha₀.symm))
    simp [this]

/-- **Rogue-key resistance of weighted key aggregation** ([BDN2018], Section 3.1): in a group of
prime order `q`, for an honest key `pk₁ ≠ 0`, any other key `pk₂ ≠ pk₁` and any target (for
example `β • g₁` or `0`), the aggregate key `a₁ • pk₁ + a₂ • pk₂` of `[pk₁, pk₂]` under independent
uniform weights `a₁, a₂` equals the target with probability exactly `1 / q`. Without weights the
rogue key `pk₂ = target - pk₁` hits it with probability `1` (`bdn_unweighted_rogueKey_attack`). -/
theorem bdn_rogueKey_target_prob_eq (hcard : Nat.card G = q) {pk₁ pk₂ : G} (hpk₁ : pk₁ ≠ 0)
    (hne : pk₂ ≠ pk₁) (target : G) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun a₂ => (PMF.uniformOfFintype (ZMod q)).map fun a₁ =>
      decide (bdnKeyAgg (bdnPairWeights pk₁ a₁ a₂) [pk₁, pk₂] = target)) true =
      (q : ℝ≥0∞)⁻¹ := by
  simp only [bdnKeyAgg_bdnPairWeights hne]
  have hstep : ∀ a₂ : ZMod q, ((PMF.uniformOfFintype (ZMod q)).map fun a₁ =>
      decide (a₁ • pk₁ + a₂ • pk₂ = target)) true = (q : ℝ≥0∞)⁻¹ := by
    intro a₂
    simpa only [eq_sub_iff_add_eq] using uniform_smul_hit hcard hpk₁ (target - a₂ • pk₂)
  rw [PMF.bind_apply]
  simp only [hstep, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end RogueKeyProbability

/-! ### Non-vacuity -/

section NonVacuity

/-- The self-pairing `e(x, y) = x * y` on `ZMod 11`. -/
private abbrev e11 : ZMod 11 →ₗ[ZMod 11] ZMod 11 →ₗ[ZMod 11] ZMod 11 :=
  LinearMap.mul (ZMod 11) (ZMod 11)

/-- Honest 3-signer BDN aggregation over `ZMod 11` with nontrivial weights verifies, and so does
weighted aggregation of the plain BLS signatures; the aggregate key is nonzero. -/
example :
    let a : ZMod 11 → List (ZMod 11) → ZMod 11 := fun pk _ => pk + 2
    let sks : List (ZMod 11) := [3, 5, 7]
    let L := sks.map (· • (1 : ZMod 11))
    bdnMultiVerify e11 1 a L 4 (bdnAggregate (sks.map fun sk => bdnSign a sk (sk • 1) L 4)) ∧
      bdnMultiVerify e11 1 a L 4 (bdnAggregateWeighted a L (sks.map (· • (4 : ZMod 11)))) ∧
      bdnKeyAgg a L ≠ 0 := by
  intro a sks L
  refine ⟨bdnMultiVerify_honest e11 1 a sks 4, ?_, by decide⟩
  exact bdnMultiVerify_weighted_of_verify e11 1 a L 4 _ (by decide) (by decide)

/-- The non-degenerate unweighted rogue-key forgery over `ZMod 11`: `pk₁ = 3`, `β = 5`,
`pk₂ = 2 ≠ pk₁`, `h = 4`, `σ = 9`; whereas the weighted aggregate key of `[3, 2]` hits the target
`5` with probability exactly `1 / 11`. -/
example :
    bdnMultiVerify e11 1 (fun _ _ => 1) [3, 2] 4 9 ∧
      ((PMF.uniformOfFintype (ZMod 11)).bind fun a₂ =>
        (PMF.uniformOfFintype (ZMod 11)).map fun a₁ =>
          decide (bdnKeyAgg (bdnPairWeights (3 : ZMod 11) a₁ a₂) [3, 2] = 5)) true =
        ((11 : ℕ) : ℝ≥0∞)⁻¹ := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine ⟨by decide, ?_⟩
  exact bdn_rogueKey_target_prob_eq (by simp) (by decide) (by decide) 5

/-- Forking extraction over `ZMod 11` with `α = 3`, `β = 5`, a co-signer `7`, and two weight
choices for `pk* = 3` differing (`2` vs `9`): the extracted value is `α * β = 15 = 4`. -/
example :
    let a₁ : ZMod 11 → List (ZMod 11) → ZMod 11 := fun pk _ => if pk = 3 then 2 else 6
    let a₂ : ZMod 11 → List (ZMod 11) → ZMod 11 := fun pk _ => if pk = 3 then 9 else 6
    let L : List (ZMod 11) := [3, 7]
    let σ₁ : ZMod 11 := 1 * 5 * bdnKeyAgg a₁ L
    let σ₂ : ZMod 11 := 2 * 5 * bdnKeyAgg a₂ L
    (a₁ 3 L - a₂ 3 L)⁻¹ • ((1 : ZMod 11)⁻¹ • σ₁ - (2 : ZMod 11)⁻¹ • σ₂) = (3 : ZMod 11) • 5 := by
  intro a₁ a₂ L σ₁ σ₂
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine bdn_fork_extract e11 1 (fun x y h => by simpa using h) (α := 3) (v := 5)
    (by decide +revert) (by decide +revert) (by decide +revert) (by decide +revert)
    (by decide +revert) (by decide +revert) ?_ ?_
  · simp [bdnMultiVerify, bdnVerify, σ₁, mul_comm]
  · simp [bdnMultiVerify, bdnVerify, σ₂, mul_comm]

end NonVacuity

end PaperLib.InformationTheory.Cryptography.AggregateSignature
