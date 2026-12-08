/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cslib.Crypto.Protocols.SecretSharing.Defs
public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation
public import CslibFrontier.Crypto.Computational.PedersenCommitment
public import CslibFrontier.Crypto.Game.Experiment

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Pedersen Verifiable Secret Sharing

This module formalizes Pedersen's non-interactive, information-theoretically private verifiable
secret sharing (VSS) scheme over an arbitrary field `F` and `F`-module `G`, together with its
computational discrete-logarithm binding reduction over a `PrimeOrderGroupFamily`.

Given Shamir parameters `params : Shamir.Params F Party` of threshold `t` and two group elements
`g, h : G`, the dealer shares a secret `s : F` by sampling a random degree-`≤ t` polynomial
`f(X) = s + ∑_{j=1}^t a_j X^j` together with an independent blinding polynomial
`r(X) = r_0 + ∑_{j=1}^t b_j X^j`, publishing the vector of Pedersen commitments
`C_j = f_j • g + r_j • h` for `0 ≤ j ≤ t`, and sending party `i` the share pair
`(f(x_i), r(x_i))`. Party `i` verifies its share non-interactively via the identity
`s_i • g + r_i • h = ∑_{j=0}^t x_i^j • C_j`.

## Main definitions

* `PaperLib.InformationTheory.Cryptography.SecretSharing.Pedersen.Randomness`,
  `fullCoeffs`, `commit`, `share`, `verifyShare`: dealer randomness, commitment vector,
  share pair, and non-interactive verification predicate.
* `PaperLib.InformationTheory.Cryptography.SecretSharing.Pedersen.viewDist`,
  `vssScheme`, `hidingGame`: adversary coalition view distribution, `SecretSharing.Scheme`
  instantiation, and prime-order group hiding game.
* `PaperLib.InformationTheory.Cryptography.SecretSharing.Pedersen.interpPoly`: Lagrange
  interpolating polynomial for a coalition's share vector.
* `PaperLib.InformationTheory.Cryptography.SecretSharing.Pedersen.BindingCollision`,
  `isBindingCollision`, `toPedersenCollision`, `bindingExperiment`, `vssToDL`,
  `lagrangeReconstructNat`, `WordBindingCollision`, `encWordBindingCollision`,
  `WordIsBindingCollision`, `bindingGame`, `vssToDLWord`: data-only binding collision records,
  decision predicates, bridge to Pedersen commitment collisions, computable Lagrange
  reconstruction, and discrete-logarithm reductions.

## Main results

* `verifyShare_honest`, `reconstruct_honest`: completeness and honest reconstruction.
* `viewDist_eq_of_eq_smul`, `vssScheme_perfectlyPrivate`, `viewDist_eq_of_ne_zero`,
  `advantage_hiding_le_inv_order`: unconditional information-theoretic secrecy (Pedersen 1991,
  Theorem 4.2) and `1 / q` hiding bound under uniform key generation `h = α • g`.
* `reconstruct_pedersen_eq_commit_zero`, `extractDL_of_reconstruct_ne`,
  `commit_eq_interpPoly_of_verifyShare`, `extractDL_of_inconsistent_share`,
  `extractDL_of_commit_eq`: algebraic discrete-logarithm extraction from inconsistent openings
  (Pedersen 1991, Theorem 4.1).
* `succProbability_bindingExperiment_le_dlAdvantage`,
  `computableInPolyTime_lagrangeReconstructNat`, `wordIsBindingCollision_of_isBindingCollision`,
  `isPPTOn_vssToDLWord`, `succProbability_bindingGame_le_discreteLogGame`,
  `negligible_bindingGame_of_discreteLog`: tight fixed-group and uniform strict-PPT asymptotic
  computational binding reductions to the discrete-logarithm assumption.

## Scope and modeling boundaries

* **Non-interactive core only**: this module formalizes the dealer's sharing, commitment, and
  non-interactive share-verification layer (`commit`, `share`, `verifyShare`), its perfect
  hiding, and its computational binding. The interactive complaint phase of Pedersen's protocol
  — where a party whose share fails verification broadcasts an accusation, the dealer
  must publicly reveal that share, and the dealer is disqualified on too many complaints or an
  invalid reveal — is **not** modeled; no statement here concerns dealer disqualification or
  agreement among honest parties on whether the dealing succeeded.
* **Binding is stated on reconstruction**: `isBindingCollision` / `WordIsBindingCollision`
  capture two authorized sets of verified shares reconstructing different secrets against one
  commitment vector, which is exactly what the complaint phase would have to rule out.

## References

* T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret Sharing*,
  Advances in Cryptology — CRYPTO '91, LNCS 576 (1992), pp. 129–140,
  doi:10.1007/3-540-46766-1_9.
* B. Chor, S. Goldwasser, S. Micali, and B. Awerbuch, *Verifiable Secret Sharing and Achieving
  Simultaneity in the Presence of Faults*, 26th IEEE FOCS (1985), pp. 383–395,
  doi:10.1109/sfcs.1985.64.
* A. Shamir, *How to Share a Secret*, Communications of the ACM 22(11) (1979), pp. 612–613,
  doi:10.1145/359168.359176.
* R. Cramer, I. B. Damgård, and J. B. Nielsen, *Secure Multiparty Computation and Secret
  Sharing*, Cambridge University Press (2015), doi:10.1017/cbo9781107337756.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.SecretSharing.Pedersen

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped NNReal ENNReal

/-! ### Layer A: Core Definitions & Algebraic Completeness -/

section Algebraic

variable {F Party G : Type*} [Field F] [Fintype Party] [AddCommGroup G] [Module F G]

/-- Dealer randomness for Pedersen VSS: the secret polynomial's tail coefficients `f_tail`,
the blinding polynomial's constant term `r₀`, and the blinding polynomial's tail coefficients
`r_tail`. -/
abbrev Randomness (params : Shamir.Params F Party) :=
  Shamir.Randomness params × F × Shamir.Randomness params

/-- The full vector of `t + 1` polynomial coefficients `(c₀, tail 0, ..., tail (t - 1))`. -/
@[expose] def fullCoeffs (params : Shamir.Params F Party) (c₀ : F)
    (tail : Shamir.Randomness params) : Fin (params.threshold + 1) → F :=
  Fin.cons c₀ tail

@[simp] theorem fullCoeffs_zero (params : Shamir.Params F Party) (c₀ : F)
    (tail : Shamir.Randomness params) :
    fullCoeffs params c₀ tail 0 = c₀ := rfl

@[simp] theorem fullCoeffs_succ (params : Shamir.Params F Party) (c₀ : F)
    (tail : Shamir.Randomness params) (j : Fin params.threshold) :
    fullCoeffs params c₀ tail j.succ = tail j := rfl

/-- The dealer's public commitment vector `C_j = f_j • g + r_j • h` for `0 ≤ j ≤ t`. -/
@[expose] def commit (params : Shamir.Params F Party) (g h : G) (s : F)
    (rand : Randomness params) : Fin (params.threshold + 1) → G :=
  fun j => fullCoeffs params s rand.1 j • g + fullCoeffs params rand.2.1 rand.2.2 j • h

/-- The share pair `(f(x_i), r(x_i))` sent privately to party `i`. -/
@[expose] noncomputable def share (params : Shamir.Params F Party)
    (rand : Randomness params) (s : F) (i : Party) : F × F :=
  (Shamir.share params rand.1 s i, Shamir.share params rand.2.2 rand.2.1 i)

/-- Non-interactive verification predicate for party `i`'s share pair `sh = (s_i, r_i)` against
the public commitment vector `C`: `s_i • g + r_i • h = ∑_{j=0}^t x_i^j • C_j`. -/
@[expose] def verifyShare (params : Shamir.Params F Party) (g h : G)
    (C : Fin (params.threshold + 1) → G) (i : Party) (sh : F × F) : Prop :=
  sh.1 • g + sh.2 • h =
    ∑ j : Fin (params.threshold + 1), (params.point i) ^ (j : ℕ) • C j

/-- A Shamir share equals the evaluation of the full coefficient vector at `params.point i`. -/
theorem share_eq_sum_fullCoeffs (params : Shamir.Params F Party) (c₀ : F)
    (tail : Shamir.Randomness params) (i : Party) :
    Shamir.share params tail c₀ i =
      ∑ j : Fin (params.threshold + 1),
        (params.point i) ^ (j : ℕ) * fullCoeffs params c₀ tail j := by
  have hdeg :
      (Shamir.Polynomial.sharingPolynomial c₀
        (Shamir.Polynomial.tailPolynomial params.threshold tail)).natDegree <
      params.threshold + 1 :=
    Nat.lt_succ_of_le (Shamir.Polynomial.natDegree_sharingPolynomial_le c₀ _
      (Shamir.Polynomial.tailPolynomial_degree_lt params.threshold tail))
  unfold Shamir.share
  rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  congr 1
  cases j using Fin.cases with
  | zero =>
    simp [fullCoeffs, Shamir.Polynomial.coeff_zero_sharingPolynomial]
  | succ k =>
    simp [fullCoeffs, Shamir.Polynomial.sharingPolynomial, Polynomial.coeff_X_mul]

/-- Honest shares always pass non-interactive verification against the dealer's commitment
vector (`Pedersen 1991`, Section 4). -/
theorem verifyShare_honest (params : Shamir.Params F Party) (g h : G) (s : F)
    (rand : Randomness params) (i : Party) :
    verifyShare params g h (commit params g h s rand) i (share params rand s i) := by
  unfold verifyShare commit share
  rw [share_eq_sum_fullCoeffs params s rand.1 i,
    share_eq_sum_fullCoeffs params rand.2.1 rand.2.2 i,
    Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_add, smul_smul, smul_smul]

/-- Any authorized coalition reconstructs the secret from honest Pedersen VSS shares. -/
theorem reconstruct_honest (params : Shamir.Params F Party) (rand : Randomness params) (s : F)
    {S : Finset Party} (hS : Shamir.authorized params S) :
    Shamir.reconstruct params S (fun i : S => (share params rand s i).1) = s :=
  Shamir.reconstruct_share_eq_secret params rand.1 s hS

/-- Any authorized coalition reconstructs the constant blinding term `r₀` from honest blinding
shares. -/
theorem reconstruct_blinding_honest (params : Shamir.Params F Party) (rand : Randomness params)
    (s : F) {S : Finset Party} (hS : Shamir.authorized params S) :
    Shamir.reconstruct params S (fun i : S => (share params rand s i).2) = rand.2.1 :=
  Shamir.reconstruct_share_eq_secret params rand.2.2 rand.2.1 hS

end Algebraic

/-! ### Alignment with `PrimeOrderGroupFamily.pedersenCommit` -/

section PedersenCommitBridge

variable {Party : Type*} [Fintype Party]

/-- Each entry of Pedersen VSS's commitment vector is a `PrimeOrderGroupFamily.pedersenCommit`
of the corresponding secret and blinding polynomial coefficients. -/
theorem commit_eq_pedersenCommit (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : Shamir.Params (ZMod (F.order d)) Party) (h : F.Carrier d)
    (s : ZMod (F.order d)) (rand : Randomness params) (j : Fin (params.threshold + 1)) :
    commit params (F.generator d) h s rand j =
      F.pedersenCommit d h (fullCoeffs params s rand.1 j)
        (fullCoeffs params rand.2.1 rand.2.2 j) :=
  rfl

/-- Share verification in a prime-order group checks that the Pedersen commitment to the share
pair matches the evaluated commitment polynomial. -/
theorem verifyShare_iff_pedersenCommit (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : Shamir.Params (ZMod (F.order d)) Party) (h : F.Carrier d)
    (C : Fin (params.threshold + 1) → F.Carrier d) (i : Party)
    (sh : ZMod (F.order d) × ZMod (F.order d)) :
    verifyShare params (F.generator d) h C i sh ↔
      F.pedersenCommit d h sh.1 sh.2 =
        ∑ j : Fin (params.threshold + 1), (params.point i) ^ (j : ℕ) • C j :=
  Iff.rfl

end PedersenCommitBridge

/-! ### Unconditional Information-Theoretic Perfect Hiding (Pedersen 1991, Theorem 4.2) -/

section PerfectHiding

variable {F Party G : Type*} [Field F] [Fintype F] [Fintype Party]
  [AddCommGroup G] [Module F G]

/-- The joint distribution of the public commitment vector and the shares observed by coalition
`I` under uniformly random dealer coins. -/
noncomputable def viewDist (params : Shamir.Params F Party) (g h : G)
    (I : Finset Party) (s : F) :
    PMF ((Fin (params.threshold + 1) → G) × (I → F × F)) :=
  (PMF.uniformOfFintype (Randomness params)).map fun rand =>
    (commit params g h s rand, fun i : I => share params rand s i)

/-- **Unconditional information-theoretic secrecy** (`Pedersen 1991`, Theorem 4.2): whenever `g`
lies in the cyclic subgroup generated by `h` (`g = β • h`) and `|I| ≤ t`, the joint distribution
of the public commitments and coalition `I`'s shares is strictly independent of the secret. -/
theorem viewDist_eq_of_eq_smul (params : Shamir.Params F Party) (g h : G)
    {I : Finset Party} (hI : I.card ≤ params.threshold)
    (hgh : ∃ β : F, g = β • h) (s₀ s₁ : F) :
    viewDist params g h I s₀ = viewDist params g h I s₁ := by
  obtain ⟨β, hβ⟩ := hgh
  let δ : Shamir.Randomness params := Shamir.interpCoeffs params I hI (s₁ - s₀) 0
  let shift : Randomness params := (δ, (-β) * (s₁ - s₀), (-β) • δ)
  let e : Randomness params ≃ Randomness params := Equiv.addRight shift
  have hshift_eq : ∀ rand : Randomness params,
      (commit params g h s₁ (e rand), fun i : I => share params (e rand) s₁ i) =
        (commit params g h s₀ rand, fun i : I => share params rand s₀ i) := by
    intro ⟨f_tail, r₀, r_tail⟩
    have he : e (f_tail, r₀, r_tail) =
        (f_tail + δ, r₀ + (-β) * (s₁ - s₀), r_tail + (-β) • δ) := rfl
    rw [he]
    apply Prod.ext
    · funext j
      simp only [commit]
      cases j using Fin.cases with
      | zero =>
        simp only [fullCoeffs_zero, hβ, smul_smul]
        rw [← add_smul, ← add_smul]
        congr 1
        ring
      | succ k =>
        simp only [fullCoeffs_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hβ, smul_smul]
        rw [← add_smul, ← add_smul]
        congr 1
        ring
    · funext i
      have hδi : Shamir.share params δ (s₁ - s₀) i = 0 :=
        Shamir.share_interpCoeffs params I hI (s₁ - s₀) 0 i
      apply Prod.ext
      · simp only [share]
        have hs : s₁ = s₀ + (s₁ - s₀) := by ring
        rw [hs, Shamir.share_add, hδi, add_zero]
      · simp only [share]
        rw [Shamir.share_add, Shamir.share_smul, hδi, mul_zero, add_zero]
  unfold viewDist
  calc
    (PMF.uniformOfFintype (Randomness params)).map
        (fun rand => (commit params g h s₀ rand, fun i : I => share params rand s₀ i))
      = (PMF.uniformOfFintype (Randomness params)).map
          ((fun rand =>
              (commit params g h s₁ rand, fun i : I => share params rand s₁ i)) ∘ e) := by
          congr 1
          funext rand
          exact (hshift_eq rand).symm
    _ = ((PMF.uniformOfFintype (Randomness params)).map e).map
          (fun rand => (commit params g h s₁ rand, fun i : I => share params rand s₁ i)) := by
          rw [PMF.map_comp]
    _ = (PMF.uniformOfFintype (Randomness params)).map
          (fun rand => (commit params g h s₁ rand, fun i : I => share params rand s₁ i)) := by
          rw [PMF.uniformOfFintype_map_equiv e]

/-- Pedersen VSS packaged as a `Cslib.Crypto.Protocols.SecretSharing.Scheme`, where each party
observes both the public commitment vector and its private share pair. -/
noncomputable def vssScheme (params : Shamir.Params F Party) (g h : G)
    (hgh : ∃ β : F, g = β • h) :
    Cslib.Crypto.Protocols.SecretSharing.Scheme F (Randomness params) Party
      ((Fin (params.threshold + 1) → G) × F × F) where
  gen := PMF.uniformOfFintype (Randomness params)
  share rand s i := (commit params g h s rand, share params rand s i)
  reconstruct S v := Shamir.reconstruct params S (fun i => (v i).2.1)
  authorized := Shamir.authorized params
  authorized_mono := fun _ _ hsu hs => le_trans hs (Finset.card_le_card hsu)
  correct rand s S hS := reconstruct_honest params rand s hS
  view_indist I hI s₀ s₁ := by
    have hcard : I.card ≤ params.threshold := Nat.lt_succ_iff.mp (not_le.mp hI)
    have hmap : ∀ s : F,
        viewDistOf (PMF.uniformOfFintype (Randomness params))
          (fun rand s i => (commit params g h s rand, share params rand s i)) I s =
        (viewDist params g h I s).map (fun p (i : I) => (p.1, p.2 i)) := by
      intro s
      simp [viewDistOf, viewDist, PMF.map_comp, Function.comp_def]
    rw [hmap s₀, hmap s₁, viewDist_eq_of_eq_smul params g h hcard hgh s₀ s₁]

/-- **Posterior perfect privacy** (`Pedersen 1991`, Theorem 4.2): conditioning any prior secret
distribution on an unauthorized coalition's view (commitments and shares) leaves the prior
unchanged. -/
theorem vssScheme_perfectlyPrivate (params : Shamir.Params F Party) (g h : G)
    (hgh : ∃ β : F, g = β • h) :
    (vssScheme params g h hgh).PerfectlyPrivate :=
  (vssScheme params g h hgh).perfectlyPrivate

end PerfectHiding

section PrimeOrderHiding

variable {Party : Type*} [Fintype Party]

/-- In a prime-order group, every non-identity second generator `h ≠ 0` yields unconditionally
identical views for all secrets and every unauthorized coalition `|I| ≤ t`. -/
theorem viewDist_eq_of_ne_zero (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : Shamir.Params (ZMod (F.order d)) Party) {h : F.Carrier d} (hh : h ≠ 0)
    {I : Finset Party} (hI : I.card ≤ params.threshold)
    (s₀ s₁ : ZMod (F.order d)) :
    viewDist params (F.generator d) h I s₀ = viewDist params (F.generator d) h I s₁ := by
  obtain ⟨α, hα⟩ := F.smul_generator_surjective d h
  dsimp only at hα
  have hα0 : α ≠ 0 := by
    intro h0
    apply hh
    rw [← hα, h0, zero_smul]
  refine viewDist_eq_of_eq_smul params (F.generator d) h hI ⟨α⁻¹, ?_⟩ s₀ s₁
  rw [← hα, smul_smul, inv_mul_cancel₀ hα0, one_smul]

/-- The hiding game for Pedersen VSS in `F.Carrier d`: sample uniform `α ← ZMod q`, publish
`h = α • g`, sample the view of coalition `I` for secret `s`, and run an unbounded distinguisher
`D` on `(h, view)`. -/
noncomputable def hidingGame (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : Shamir.Params (ZMod (F.order d)) Party) (I : Finset Party)
    (D : F.Carrier d →
      ((Fin (params.threshold + 1) → F.Carrier d) ×
        (I → ZMod (F.order d) × ZMod (F.order d))) → Game)
    (s : ZMod (F.order d)) : Game :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
    (viewDist params (F.generator d) (α • F.generator d) I s).bind fun v =>
      D (α • F.generator d) v

/-- **Statistical hiding under uniform key generation**: when `h = α • g` is sampled with
uniform `α ← ZMod q`, every (even computationally unbounded) distinguisher on `(h, view)` has
distinguishing advantage at most `1 / q` between any two secrets `s₀, s₁`, because every `α ≠ 0`
gives `h ≠ 0` and exact view equality. -/
theorem advantage_hiding_le_inv_order (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : Shamir.Params (ZMod (F.order d)) Party)
    {I : Finset Party} (hI : I.card ≤ params.threshold)
    (D : F.Carrier d →
      ((Fin (params.threshold + 1) → F.Carrier d) ×
        (I → ZMod (F.order d) × ZMod (F.order d))) → Game)
    (s₀ s₁ : ZMod (F.order d)) :
    Game.advantage (hidingGame F d params I D s₀) (hidingGame F d params I D s₁) ≤
      (F.order d : ℝ≥0)⁻¹ := by
  unfold hidingGame
  have hbound :
      Game.advantage
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (viewDist params (F.generator d) (α • F.generator d) I s₀).bind fun v =>
            D (α • F.generator d) v)
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (viewDist params (F.generator d) (α • F.generator d) I s₁).bind fun v =>
            D (α • F.generator d) v) ≤
      Game.succProbability
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          PMF.pure (decide (α = 0))) := by
    refine Game.advantage_bind_le_succProbability_bind _ _ _ _ fun α => ?_
    by_cases hα : α = 0
    · simp only [hα, decide_true, PMF.pure_apply, ↓reduceIte]
      exact ⟨le_add_of_le_right (PMF.coe_le_one _ _),
        le_add_of_le_right (PMF.coe_le_one _ _)⟩
    · have hh : α • F.generator d ≠ 0 := fun h0 =>
        hα (F.smul_generator_injective d (by simpa only [zero_smul] using h0))
      rw [viewDist_eq_of_ne_zero F d params hh hI s₀ s₁]
      exact ⟨le_self_add, le_self_add⟩
  refine hbound.trans_eq ?_
  have hsingle :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        PMF.pure (decide (α = 0))) true = (F.order d : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_apply, tsum_fintype]
    simp [PMF.uniformOfFintype_apply, PMF.pure_apply, eq_comm (a := true), ZMod.card]
  simp [Game.succProbability, hsingle]

/-- **Family-level negligible statistical hiding**: over any setup law whose group orders satisfy
`(F.order d)⁻¹ ≤ qmin n` on the support of `setup n` for a negligible `qmin`, every (even
computationally unbounded) family of distinguishers on `(h, view)` has negligible advantage
between any two secret families, for every family of unauthorized coalitions. -/
theorem negligible_advantage_hidingFamily (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {Party : ℕ → Type*} [∀ n, Fintype (Party n)]
    (params : ∀ n (d : F.Desc), Shamir.Params (ZMod (F.order d)) (Party n))
    (I : ∀ n (_ : F.Desc), Finset (Party n))
    (hI : ∀ n d, d ∈ (setup n).support → (I n d).card ≤ (params n d).threshold)
    (D : ∀ n (d : F.Desc), F.Carrier d →
      ((Fin ((params n d).threshold + 1) → F.Carrier d) ×
        (I n d → ZMod (F.order d) × ZMod (F.order d))) → Game)
    (s₀ s₁ : ∀ (_ : ℕ) (d : F.Desc), ZMod (F.order d))
    {qmin : ℕ → ℝ≥0}
    (hq : ∀ n, ∀ d ∈ (setup n).support, (F.order d : ℝ≥0)⁻¹ ≤ qmin n)
    (hneg : Negligible qmin) :
    Negligible fun n =>
      Game.advantage
        ((setup n).bind fun d => hidingGame F d (params n d) (I n d) (D n d) (s₀ n d))
        ((setup n).bind fun d => hidingGame F d (params n d) (I n d) (D n d) (s₁ n d)) :=
  negligible_of_le hneg fun n =>
    Game.advantage_bind_le_of_support _ _ _ fun d hd =>
      (advantage_hiding_le_inv_order F d (params n d) (hI n d hd) (D n d) (s₀ n d)
        (s₁ n d)).trans (hq n d hd)

end PrimeOrderHiding

/-! ### Algebraic Discrete-Logarithm Extraction (Pedersen 1991, Theorem 4.1) -/

section AlgebraicExtraction

variable {F Party G : Type*} [Field F] [Fintype Party] [AddCommGroup G] [Module F G]

private theorem extractDL_of_pedersen_eq {g : G} (hg : g ≠ 0) {α m₁ r₁ m₂ r₂ : F}
    (hne : (m₁, r₁) ≠ (m₂, r₂))
    (heq : m₁ • g + r₁ • (α • g) = m₂ • g + r₂ • (α • g)) :
    r₂ ≠ r₁ ∧ (r₂ - r₁)⁻¹ * (m₁ - m₂) = α := by
  have hlin : m₁ + r₁ * α = m₂ + r₂ * α := by
    apply smul_left_injective F hg
    simpa only [add_smul, smul_smul] using heq
  have hmul : (r₂ - r₁) * α = m₁ - m₂ := by linear_combination -hlin
  have hr : r₂ ≠ r₁ := by
    intro hreq
    rw [hreq, sub_self, zero_mul] at hmul
    exact hne (Prod.ext (sub_eq_zero.mp hmul.symm) hreq.symm)
  refine ⟨hr, ?_⟩
  rw [← hmul, inv_mul_cancel_left₀ (sub_ne_zero.mpr hr)]

/-- **Key reconstruction identity**: for any commitment vector `C`, any authorized coalition `S`,
and any verified share pairs `σ : S → F × F`, the Pedersen commitment to the reconstructed
secret and blinding value equals `C 0`. -/
theorem reconstruct_pedersen_eq_commit_zero (params : Shamir.Params F Party) (g h : G)
    (C : Fin (params.threshold + 1) → G) {S : Finset Party} (hS : Shamir.authorized params S)
    (σ : S → F × F) (hσ : ∀ i : S, verifyShare params g h C i (σ i)) :
    (Shamir.reconstruct params S (fun i => (σ i).1)) • g +
      (Shamir.reconstruct params S (fun i => (σ i).2)) • h = C 0 := by
  let x : S → F := fun i => params.point i
  let w : S → F := Shamir.Polynomial.lagrangeWeightAtZero x
  have hx : Function.Injective x := fun a b hab => Subtype.ext (params.point_injective hab)
  calc
    (Shamir.reconstruct params S (fun i => (σ i).1)) • g +
        (Shamir.reconstruct params S (fun i => (σ i).2)) • h
      = (∑ i : S, (σ i).1 * w i) • g + (∑ i : S, (σ i).2 * w i) • h := by
          simp only [Shamir.reconstruct, Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero,
            x, w]
    _ = ∑ i : S, w i • ((σ i).1 • g + (σ i).2 • h) := by
          rw [Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_add, smul_smul, smul_smul, mul_comm (w i), mul_comm (w i)]
    _ = ∑ i : S, w i • ∑ j : Fin (params.threshold + 1), (x i) ^ (j : ℕ) • C j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hσ i]
    _ = ∑ j : Fin (params.threshold + 1), (∑ i : S, (x i) ^ (j : ℕ) * w i) • C j := by
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm]
    _ = ∑ j : Fin (params.threshold + 1), (if (j : ℕ) = 0 then (1 : F) else 0) • C j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hdeg : ((Polynomial.X : Polynomial F) ^ (j : ℕ)).degree < Fintype.card S := by
            rw [Polynomial.degree_X_pow]
            have hlt : (j : ℕ) < S.card := lt_of_lt_of_le j.isLt hS
            simpa [Fintype.card_coe] using (WithBot.coe_lt_coe.mpr hlt)
          have hrec :
              ∑ i : S, (x i) ^ (j : ℕ) * w i =
                ((Polynomial.X : Polynomial F) ^ (j : ℕ)).constantCoeff := by
            have h1 := Shamir.Polynomial.reconstruct_eq_constantCoeff_of_eval_eq hx hdeg
            rw [Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero] at h1
            simpa [Polynomial.eval_pow, Polynomial.eval_X, w] using h1
          rw [hrec, Polynomial.constantCoeff_apply, Polynomial.coeff_X_pow]
          simp [eq_comm]
    _ = C 0 := by
          rw [Finset.sum_eq_single (0 : Fin (params.threshold + 1))]
          · simp
          · intro j _ hj
            have hj0 : (j : ℕ) ≠ 0 := fun h0 => hj (Fin.ext h0)
            simp [hj0]
          · intro h0
            exact absurd (Finset.mem_univ _) h0

/-- **Algebraic DL extraction from dual authorized coalitions** (`Pedersen 1991`, Theorem 4.1):
if two authorized coalitions `S₁, S₂` present verified shares against the same commitment vector
`C` (with `h = α • g`, `g ≠ 0`) that reconstruct distinct secrets `s₁ ≠ s₂`, then their
reconstructed blinding values differ and `(r₂ - r₁)⁻¹ * (s₁ - s₂) = α`. -/
theorem extractDL_of_reconstruct_ne (params : Shamir.Params F Party) {g : G} (hg : g ≠ 0)
    (α : F) (C : Fin (params.threshold + 1) → G)
    {S₁ S₂ : Finset Party} (hS₁ : Shamir.authorized params S₁) (hS₂ : Shamir.authorized params S₂)
    (σ₁ : S₁ → F × F) (σ₂ : S₂ → F × F)
    (hσ₁ : ∀ i : S₁, verifyShare params g (α • g) C i (σ₁ i))
    (hσ₂ : ∀ i : S₂, verifyShare params g (α • g) C i (σ₂ i))
    (hne : Shamir.reconstruct params S₁ (fun i => (σ₁ i).1) ≠
      Shamir.reconstruct params S₂ (fun i => (σ₂ i).1)) :
    let s₁ := Shamir.reconstruct params S₁ (fun i => (σ₁ i).1)
    let r₁ := Shamir.reconstruct params S₁ (fun i => (σ₁ i).2)
    let s₂ := Shamir.reconstruct params S₂ (fun i => (σ₂ i).1)
    let r₂ := Shamir.reconstruct params S₂ (fun i => (σ₂ i).2)
    r₂ ≠ r₁ ∧ (r₂ - r₁)⁻¹ * (s₁ - s₂) = α ∧ ((r₂ - r₁)⁻¹ * (s₁ - s₂)) • g = α • g := by
  have heq₁ := reconstruct_pedersen_eq_commit_zero params g (α • g) C hS₁ σ₁ hσ₁
  have heq₂ := reconstruct_pedersen_eq_commit_zero params g (α • g) C hS₂ σ₂ hσ₂
  obtain ⟨hr, hα⟩ := extractDL_of_pedersen_eq hg
    (fun h => hne (Prod.mk.inj h).1) (heq₁.trans heq₂.symm)
  exact ⟨hr, hα, by rw [hα]⟩

/-- The Lagrange polynomial of degree `< T.card` interpolating a coalition's values `v : T → F`
at the public evaluation points `params.point`. -/
noncomputable def interpPoly (params : Shamir.Params F Party) (T : Finset Party)
    (v : T → F) : Polynomial F :=
  open scoped Classical in
  Lagrange.interpolate T.attach (fun i : T => params.point i) v

/-- **Lagrange inversion for commitment vectors**: any `t + 1` verified share pairs uniquely
express every commitment entry `C j` as the Pedersen commitment to the `j`-th coefficients of
the interpolated polynomials `(interpPoly σ.1, interpPoly σ.2)`. -/
theorem commit_eq_interpPoly_of_verifyShare (params : Shamir.Params F Party) (g h : G)
    (C : Fin (params.threshold + 1) → G) {T : Finset Party} (hT : T.card = params.threshold + 1)
    (σ : T → F × F) (hσ : ∀ i : T, verifyShare params g h C i (σ i))
    (j : Fin (params.threshold + 1)) :
    C j = (interpPoly params T (fun i => (σ i).1)).coeff j • g +
      (interpPoly params T (fun i => (σ i).2)).coeff j • h := by
  classical
  let x : T → F := fun i => params.point i
  let L : T → Polynomial F := fun i => Lagrange.basis T.attach x i
  have hx : Set.InjOn x (T.attach : Finset T) := fun a _ b _ hab =>
    Subtype.ext (params.point_injective hab)
  have hcoeff : ∀ (v : T → F),
      (interpPoly params T v).coeff j = ∑ i ∈ T.attach, v i * (L i).coeff j := by
    intro v
    have hsum := map_sum (Polynomial.lcoeff F (j : ℕ))
      (fun i => Polynomial.C (v i) * L i) T.attach
    simpa only [interpPoly, Lagrange.interpolate_apply, Polynomial.lcoeff_apply,
      Polynomial.coeff_C_mul, L, x] using hsum
  have hdelta : ∀ k : Fin (params.threshold + 1),
      ∑ i ∈ T.attach, (x i) ^ (k : ℕ) * (L i).coeff j = if k = j then (1 : F) else 0 := by
    intro k
    have hdeg : ((Polynomial.X : Polynomial F) ^ (k : ℕ)).degree < (T.attach).card := by
      rw [Polynomial.degree_X_pow, Finset.card_attach, hT]
      exact WithBot.coe_lt_coe.mpr k.isLt
    have hpoly := Lagrange.eq_interpolate hx hdeg
    have hc := congrArg (fun p : Polynomial F => p.coeff (j : ℕ)) hpoly
    have hcoeff_k := hcoeff (fun i => (x i) ^ (k : ℕ))
    simp only [interpPoly, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow, x]
      at hc hcoeff_k
    rw [← hcoeff_k, ← hc]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : (j : ℕ) ≠ (k : ℕ) := fun h0 => hkj (Fin.ext h0.symm)
      simp [hkj, hne]
  symm
  calc
    (interpPoly params T (fun i => (σ i).1)).coeff j • g +
        (interpPoly params T (fun i => (σ i).2)).coeff j • h
      = (∑ i ∈ T.attach, (σ i).1 * (L i).coeff j) • g +
          (∑ i ∈ T.attach, (σ i).2 * (L i).coeff j) • h := by
            rw [hcoeff, hcoeff]
    _ = ∑ i ∈ T.attach, (L i).coeff j • ((σ i).1 • g + (σ i).2 • h) := by
          rw [Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_add, smul_smul, smul_smul, mul_comm ((L i).coeff j), mul_comm ((L i).coeff j)]
    _ = ∑ i ∈ T.attach,
          (L i).coeff j • ∑ k : Fin (params.threshold + 1), (x i) ^ (k : ℕ) • C k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hσ i]
    _ = ∑ k : Fin (params.threshold + 1),
          (∑ i ∈ T.attach, (x i) ^ (k : ℕ) * (L i).coeff j) • C k := by
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm]
    _ = ∑ k : Fin (params.threshold + 1), (if k = j then (1 : F) else 0) • C k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hdelta k]
    _ = C j := by
          simp

/-- **Algebraic DL extraction from an inconsistent verified share** (`Pedersen 1991`, Theorem
4.1): given `t + 1` verified shares `σ : T → F × F` defining `(f, r)` via Lagrange
interpolation, any party `i` holding a verified share `sh ≠ (f(x_i), r(x_i))` reveals the
discrete logarithm `α` of `h = α • g`. -/
theorem extractDL_of_inconsistent_share (params : Shamir.Params F Party) {g : G} (hg : g ≠ 0)
    (α : F) (C : Fin (params.threshold + 1) → G)
    {T : Finset Party} (hT : T.card = params.threshold + 1)
    (σ : T → F × F) (hσ : ∀ k : T, verifyShare params g (α • g) C k (σ k))
    (i : Party) (sh : F × F) (hsh : verifyShare params g (α • g) C i sh)
    (hne : sh ≠ ((interpPoly params T (fun k => (σ k).1)).eval (params.point i),
      (interpPoly params T (fun k => (σ k).2)).eval (params.point i))) :
    let f_i := (interpPoly params T (fun k => (σ k).1)).eval (params.point i)
    let r_i := (interpPoly params T (fun k => (σ k).2)).eval (params.point i)
    r_i ≠ sh.2 ∧ (r_i - sh.2)⁻¹ * (sh.1 - f_i) = α := by
  classical
  have hx : Set.InjOn (fun k : T => params.point k) (T.attach : Finset T) := fun a _ b _ hab =>
    Subtype.ext (params.point_injective hab)
  have heval : ∀ v : T → F,
      (interpPoly params T v).eval (params.point i) =
        ∑ j : Fin (params.threshold + 1),
          (params.point i) ^ (j : ℕ) * (interpPoly params T v).coeff j := by
    intro v
    have hdeg : (interpPoly params T v).degree < (params.threshold + 1 : WithBot ℕ) := by
      have hcard : (T.attach.card : WithBot ℕ) = (params.threshold + 1 : WithBot ℕ) := by
        rw [Finset.card_attach, hT]
        rfl
      rw [← hcard]
      exact Lagrange.degree_interpolate_lt _ hx
    have hnat : (interpPoly params T v).natDegree < params.threshold + 1 := by
      by_cases hp : interpPoly params T v = 0
      · simp [hp]
      · exact (Polynomial.natDegree_lt_iff_degree_lt hp).mpr hdeg
    rw [Polynomial.eval_eq_sum_range' hnat, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hCeval :
      ∑ j : Fin (params.threshold + 1), (params.point i) ^ (j : ℕ) • C j =
        (interpPoly params T (fun k => (σ k).1)).eval (params.point i) • g +
        (interpPoly params T (fun k => (σ k).2)).eval (params.point i) • (α • g) := by
    rw [heval, heval, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [commit_eq_interpPoly_of_verifyShare params g (α • g) C hT σ hσ j,
      smul_add, smul_smul, smul_smul]
  have heq :
      sh.1 • g + sh.2 • (α • g) =
        (interpPoly params T (fun k => (σ k).1)).eval (params.point i) • g +
        (interpPoly params T (fun k => (σ k).2)).eval (params.point i) • (α • g) :=
    hsh.trans hCeval
  exact extractDL_of_pedersen_eq hg hne heq

/-- **Algebraic DL extraction from a dual polynomial opening**: if two distinct dealer inputs
`(s₁, rand₁) ≠ (s₂, rand₂)` produce the same commitment vector under `h = α • g` (`g ≠ 0`),
then some coefficient index `j : Fin (t + 1)` reveals `α`. -/
theorem extractDL_of_commit_eq (params : Shamir.Params F Party) {g : G} (hg : g ≠ 0) (α : F)
    (s₁ s₂ : F) (rand₁ rand₂ : Randomness params) (hne : (s₁, rand₁) ≠ (s₂, rand₂))
    (heq : commit params g (α • g) s₁ rand₁ = commit params g (α • g) s₂ rand₂) :
    ∃ j : Fin (params.threshold + 1),
      fullCoeffs params rand₂.2.1 rand₂.2.2 j ≠ fullCoeffs params rand₁.2.1 rand₁.2.2 j ∧
      (fullCoeffs params rand₂.2.1 rand₂.2.2 j - fullCoeffs params rand₁.2.1 rand₁.2.2 j)⁻¹ *
        (fullCoeffs params s₁ rand₁.1 j - fullCoeffs params s₂ rand₂.1 j) = α := by
  have hex : ∃ j : Fin (params.threshold + 1),
      (fullCoeffs params s₁ rand₁.1 j, fullCoeffs params rand₁.2.1 rand₁.2.2 j) ≠
        (fullCoeffs params s₂ rand₂.1 j, fullCoeffs params rand₂.2.1 rand₂.2.2 j) := by
    by_contra hall
    push Not at hall
    apply hne
    have h0 := hall 0
    have hs : s₁ = s₂ := (Prod.mk.inj h0).1
    have hr0 : rand₁.2.1 = rand₂.2.1 := (Prod.mk.inj h0).2
    have hf : rand₁.1 = rand₂.1 := funext fun k => (Prod.mk.inj (hall k.succ)).1
    have hr : rand₁.2.2 = rand₂.2.2 := funext fun k => (Prod.mk.inj (hall k.succ)).2
    exact Prod.ext hs (Prod.ext hf (Prod.ext hr0 hr))
  obtain ⟨j, hj⟩ := hex
  exact ⟨j, extractDL_of_pedersen_eq hg hj (congrFun heq j)⟩

end AlgebraicExtraction

/-! ### Layer B: Computational Binding Reduction to Discrete Logarithm -/

section ComputationalBinding

/-- Pure data for an attempted Pedersen VSS binding collision: a commitment vector together
with two coalitions and their claimed share pairs. Validity is checked by
`isBindingCollision`. -/
structure BindingCollision (F : Type*) (Party : Type*) (G : Type*) (t : ℕ) where
  /-- The dealer's commitment vector. -/
  commitments : Fin (t + 1) → G
  /-- The first reconstructing coalition. -/
  set₁ : Finset Party
  /-- The second reconstructing coalition. -/
  set₂ : Finset Party
  /-- The share pairs presented by the first coalition. -/
  shares₁ : set₁ → F × F
  /-- The share pairs presented by the second coalition. -/
  shares₂ : set₂ → F × F

/-- Decidable Boolean test checking whether `out` is a valid Pedersen VSS binding collision:
both coalitions are authorized, all shares verify against `out.commitments`, and their
reconstructed secrets differ. -/
@[expose] noncomputable def isBindingCollision {F Party G : Type*}
    [Field F] [Fintype Party] [AddCommGroup G] [Module F G]
    (params : Shamir.Params F Party) (g h : G)
    (out : BindingCollision F Party G params.threshold) : Bool :=
  open scoped Classical in
  decide (Shamir.authorized params out.set₁) &&
    decide (Shamir.authorized params out.set₂) &&
    decide (∀ i : out.set₁, verifyShare params g h out.commitments i (out.shares₁ i)) &&
    decide (∀ i : out.set₂, verifyShare params g h out.commitments i (out.shares₂ i)) &&
    decide (Shamir.reconstruct params out.set₁ (fun i => (out.shares₁ i).1) ≠
      Shamir.reconstruct params out.set₂ (fun i => (out.shares₂ i).1))

/-- Unfolded propositional characterization of `isBindingCollision`. -/
theorem isBindingCollision_eq_true {F Party G : Type*}
    [Field F] [Fintype Party] [AddCommGroup G] [Module F G]
    (params : Shamir.Params F Party) (g h : G)
    (out : BindingCollision F Party G params.threshold) :
    isBindingCollision params g h out = true ↔
      Shamir.authorized params out.set₁ ∧
      Shamir.authorized params out.set₂ ∧
      (∀ i : out.set₁, verifyShare params g h out.commitments i (out.shares₁ i)) ∧
      (∀ i : out.set₂, verifyShare params g h out.commitments i (out.shares₂ i)) ∧
      Shamir.reconstruct params out.set₁ (fun i => (out.shares₁ i).1) ≠
        Shamir.reconstruct params out.set₂ (fun i => (out.shares₂ i).1) := by
  classical
  simp [isBindingCollision, Bool.and_eq_true, and_assoc]

/-- Map a Pedersen VSS binding collision to a `Commitment.BindingCollision` on the constant-term
commitment `out.commitments 0` via Lagrange reconstruction of both coalitions. -/
@[expose] noncomputable def toPedersenCollision (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type} [Fintype Party]
    (params : Shamir.Params (ZMod (F.order d)) Party)
    (out : BindingCollision (ZMod (F.order d)) Party (F.Carrier d) params.threshold) :
    Commitment.BindingCollision (ZMod (F.order d)) (F.Carrier d) (ZMod (F.order d)) where
  commitment := out.commitments 0
  msg₀ := Shamir.reconstruct params out.set₁ (fun i => (out.shares₁ i).1)
  opening₀ := Shamir.reconstruct params out.set₁ (fun i => (out.shares₁ i).2)
  msg₁ := Shamir.reconstruct params out.set₂ (fun i => (out.shares₂ i).1)
  opening₁ := Shamir.reconstruct params out.set₂ (fun i => (out.shares₂ i).2)

/-- Every valid Pedersen VSS binding collision maps to a valid binding collision for
`F.pedersen d`. -/
theorem isBindingCollision_toPedersenCollision (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type} [Fintype Party]
    (params : Shamir.Params (ZMod (F.order d)) Party) (h : F.Carrier d)
    (out : BindingCollision (ZMod (F.order d)) Party (F.Carrier d) params.threshold)
    (hcoll : isBindingCollision params (F.generator d) h out = true) :
    (F.pedersen d).isBindingCollision h (toPedersenCollision F d params out) = true := by
  obtain ⟨hS₁, hS₂, hσ₁, hσ₂, hne⟩ := (isBindingCollision_eq_true params _ h out).mp hcoll
  have hv₁ := reconstruct_pedersen_eq_commit_zero params (F.generator d) h out.commitments hS₁
    out.shares₁ hσ₁
  have hv₂ := reconstruct_pedersen_eq_commit_zero params (F.generator d) h out.commitments hS₂
    out.shares₂ hσ₂
  simp [Commitment.Scheme.isBindingCollision, PrimeOrderGroupFamily.pedersen_verify,
    toPedersenCollision, PrimeOrderGroupFamily.pedersenCommit, hne, hv₁, hv₂]

/-- The binding experiment for Pedersen VSS at a fixed prime-order group `d`: draw `h = α • g`
via `(F.pedersen d).keyGen`, run `A h`, and accept when `A` outputs a valid binding collision. -/
@[expose] noncomputable def bindingExperiment (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type} [Fintype Party]
    (params : Shamir.Params (ZMod (F.order d)) Party)
    (A : F.Carrier d →
      ProbComp (BindingCollision (ZMod (F.order d)) Party (F.Carrier d) params.threshold)) :
    Experiment := do
  let h ← (F.pedersen d).keyGen
  let out ← A h
  return isBindingCollision params (F.generator d) h out

/-- The discrete-logarithm adversary constructed from a Pedersen VSS binding adversary `A`:
convert `A`'s output to a Pedersen commitment collision on `C 0` and apply `F.pedersenToDL`. -/
@[expose] noncomputable def vssToDL (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type} [Fintype Party]
    (params : Shamir.Params (ZMod (F.order d)) Party)
    (A : F.Carrier d →
      ProbComp (BindingCollision (ZMod (F.order d)) Party (F.Carrier d) params.threshold)) :
    F.Carrier d → ProbComp (ZMod (F.order d)) :=
  F.pedersenToDL fun h => toPedersenCollision F d params <$> A h

/-- **Tight computational binding reduction** (`Pedersen 1991`, Theorem 4.1): for any fixed
prime-order group `d` and any adversary `A`, the probability that `A` breaks Pedersen VSS
binding is at most the discrete-logarithm advantage of `vssToDL F d params A`. -/
theorem succProbability_bindingExperiment_le_dlAdvantage (F : PrimeOrderGroupFamily)
    (d : F.Desc) {Party : Type} [Fintype Party]
    (params : Shamir.Params (ZMod (F.order d)) Party)
    (A : F.Carrier d →
      ProbComp (BindingCollision (ZMod (F.order d)) Party (F.Carrier d) params.threshold)) :
    Experiment.succProbability (bindingExperiment F d params A) ≤
      dlAdvantage (F.order d) (F.generator d) (vssToDL F d params A) := by
  refine le_trans ?_
    (F.succProbability_pedersen_bindingExperiment_le
      (fun h => toPedersenCollision F d params <$> A h))
  refine Game.succProbability_mono ?_
  simp only [bindingExperiment, Commitment.Scheme.bindingExperiment, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ true fun h _ => ?_
  refine PMF.bind_apply_mono_on_support _ true fun out _ => ?_
  cases hcoll : isBindingCollision params (F.generator d) h out
  · simp
  · simp [isBindingCollision_toPedersenCollision F d params h out hcoll]

/-! ### Computable Word-Level Asymptotic Binding Reduction -/

/-- Lagrange reconstruction of a polynomial's constant term (`x = 0`) modulo `q` from a list of
`(node, value)` pairs, computed directly on natural numbers using `lagrangeWeightNat`. -/
@[expose] def lagrangeReconstructNat (q : ℕ) (pts : List (ℕ × ℕ)) : ℕ :=
  let nodes := pts.map Prod.fst
  pts.foldl (fun acc p =>
    (acc + PrimeOrderGroupFamily.lagrangeWeightNat q nodes p.1 0 * (p.2 % q)) % q) 0

private theorem foldl_lagrangeReconstruct_cast {q : ℕ} [Fact q.Prime]
    (nodes : List ℕ) (pts : List (ℕ × ℕ)) (acc : ℕ) :
    ((pts.foldl (fun a p =>
        (a + PrimeOrderGroupFamily.lagrangeWeightNat q nodes p.1 0 * (p.2 % q)) % q)
        acc : ℕ) : ZMod q) =
      acc + (pts.map fun p =>
        (PrimeOrderGroupFamily.lagrangeWeightNat q nodes p.1 0 : ZMod q) *
          (p.2 : ZMod q)).sum := by
  induction pts generalizing acc with
  | nil => simp
  | cons p tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    rw [ZMod.natCast_mod]
    push_cast
    rw [ZMod.natCast_mod]
    ring

/-- Modulo a prime `q`, `lagrangeReconstructNat` equals the Lagrange linear combination at `0`. -/
theorem lagrangeReconstructNat_cast {q : ℕ} [Fact q.Prime] (pts : List (ℕ × ℕ)) :
    (lagrangeReconstructNat q pts : ZMod q) =
      (pts.map fun p =>
        (PrimeOrderGroupFamily.lagrangeWeightNat q (pts.map Prod.fst) p.1 0 : ZMod q) *
          (p.2 : ZMod q)).sum := by
  rw [lagrangeReconstructNat, foldl_lagrangeReconstruct_cast, Nat.cast_zero, zero_add]

/-- `lagrangeReconstructNat` modulo a prime-order group's order is computable in polynomial time
from the group description and the list of `(node, value)` pairs. -/
@[fun_prop]
theorem computableInPolyTime_lagrangeReconstructNat (F : PrimeOrderGroupFamily)
    {α : Type} {input : α ↪ List Bool}
    {d : α → F.Desc} {pts : α → List (ℕ × ℕ)}
    (hd : Turing.MultiTapeTM.ComputableInPolyTime d input F.encDesc)
    (hpts : Turing.MultiTapeTM.ComputableInPolyTime pts input
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => lagrangeReconstructNat (F.order (d a)) (pts a))
      input Turing.MultiTapeTM.encNat := by
  open Turing.MultiTapeTM in
  have hq : ComputableInPolyTime (fun a => F.order (d a)) input encNat :=
    F.computableInPolyTime_order.comp hd
  have hnodes : ComputableInPolyTime (fun a => (pts a).map Prod.fst) input (encList encNat) := by
    fun_prop
  unfold lagrangeReconstructNat
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encPair encNat encNat) (encL := encList (encPair encNat encNat)) (encB := encNat)
    (encP := encPair F.encDesc (encList encNat))
    (par := fun a => (d a, (pts a).map Prod.fst)) (list := pts) (init := fun _ => 0)
    (step := fun p acc entry =>
      (acc + PrimeOrderGroupFamily.lagrangeWeightNat (F.order p.1) p.2 entry.1 0 *
        (entry.2 % F.order p.1)) % F.order p.1)
    (hd.prod hnodes) hpts (.const 0) ?_
    (growth := fun a => (encNat (F.order (d a))).length)
    hq.polyBounded_length ?_
  · let E := encPair (encPair (encPair F.encDesc (encList encNat)) encNat) (encPair encNat encNat)
    have hd' : ComputableInPolyTime
        (fun p : ((F.Desc × List ℕ) × ℕ) × ℕ × ℕ => p.1.1.1) E F.encDesc := by fun_prop
    have hnodes' : ComputableInPolyTime
        (fun p : ((F.Desc × List ℕ) × ℕ) × ℕ × ℕ => p.1.1.2) E (encList encNat) := by fun_prop
    have hacc : ComputableInPolyTime
        (fun p : ((F.Desc × List ℕ) × ℕ) × ℕ × ℕ => p.1.2) E encNat := by fun_prop
    have hx' : ComputableInPolyTime
        (fun p : ((F.Desc × List ℕ) × ℕ) × ℕ × ℕ => p.2.1) E encNat := by fun_prop
    have hy' : ComputableInPolyTime
        (fun p : ((F.Desc × List ℕ) × ℕ) × ℕ × ℕ => p.2.2) E encNat := by fun_prop
    have hq' := F.computableInPolyTime_order.comp hd'
    have hw := PrimeOrderGroupFamily.computableInPolyTime_lagrangeWeightNat
      hd' hnodes' hx' (.const 0)
    exact (hacc.binary_add' (hw.binary_mul' (hy'.binary_mod' hq'))).binary_mod' hq'
  · intro a state entry _
    have hlt := Nat.mod_lt
      (state + PrimeOrderGroupFamily.lagrangeWeightNat (F.order (d a))
        ((pts a).map Prod.fst) entry.1 0 * (entry.2 % F.order (d a)))
      (F.prime_order (d a)).pos
    simp only [encNat_apply, Nat.size_eq_bits_len] at *
    exact (Nat.size_le_size hlt.le).trans (Nat.le_add_left _ _)

/-- Constant-term Pedersen commitment identity for `lagrangeReconstructNat`: if at least `t + 1`
verified shares at distinct nodes mod `F.order d` satisfy the Pedersen VSS verification equation
against `C`, then their reconstructed secret and blinding values open `C 0`. -/
theorem lagrangeReconstructNat_pedersen_eq_commit_zero (F : PrimeOrderGroupFamily) (d : F.Desc)
    (t : ℕ) (h : F.Carrier d) (C : Fin (t + 1) → F.Carrier d) (shares : List (ℕ × ℕ × ℕ))
    (hlen : t + 1 ≤ shares.length)
    (hnodup : (shares.map fun p => (p.1 : ZMod (F.order d))).Nodup)
    (hver : ∀ p ∈ shares,
      (p.2.1 : ZMod (F.order d)) • F.generator d + (p.2.2 : ZMod (F.order d)) • h =
        ∑ j : Fin (t + 1), (p.1 : ZMod (F.order d)) ^ (j : ℕ) • C j) :
    (lagrangeReconstructNat (F.order d) (shares.map fun p => (p.1, p.2.1)) : ZMod (F.order d)) •
        F.generator d +
      (lagrangeReconstructNat (F.order d) (shares.map fun p => (p.1, p.2.2)) : ZMod (F.order d)) •
        h = C 0 := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let nodes : List ℕ := shares.map Prod.fst
  have hnodes_s : (shares.map fun p => (p.1, p.2.1)).map Prod.fst = nodes := by
    simp [nodes, List.map_map, Function.comp_def]
  have hnodes_r : (shares.map fun p => (p.1, p.2.2)).map Prod.fst = nodes := by
    simp [nodes, List.map_map, Function.comp_def]
  have hsum_smul : ∀ (l : List (ZMod q)) (x : F.Carrier d), l.sum • x = (l.map (· • x)).sum := by
    intro l x
    induction l with
    | nil => simp
    | cons a tl ih => simp [add_smul, ih]
  have hsum_add : ∀ (l : List (ℕ × ℕ × ℕ)) (f₁ f₂ : ℕ × ℕ × ℕ → F.Carrier d),
      (l.map f₁).sum + (l.map f₂).sum = (l.map fun a => f₁ a + f₂ a).sum := by
    intro l f₁ f₂
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, ← ih]
      abel
  have hsum_finset : ∀ (l : List (ℕ × ℕ × ℕ)) (f : ℕ × ℕ × ℕ → Fin (t + 1) → F.Carrier d),
      (l.map fun a => ∑ j : Fin (t + 1), f a j).sum =
        ∑ j : Fin (t + 1), (l.map fun a => f a j).sum := by
    intro l f
    induction l with
    | nil => simp
    | cons a tl ih => simp [ih, Finset.sum_add_distrib]
  rw [lagrangeReconstructNat_cast, lagrangeReconstructNat_cast, hnodes_s, hnodes_r,
    hsum_smul, hsum_smul, List.map_map, List.map_map, List.map_map, List.map_map,
    hsum_add shares]
  have hstep :
      (shares.map fun p =>
        ((PrimeOrderGroupFamily.lagrangeWeightNat q nodes p.1 0 : ZMod q) *
            (p.2.1 : ZMod q)) • F.generator d +
          ((PrimeOrderGroupFamily.lagrangeWeightNat q nodes p.1 0 : ZMod q) *
            (p.2.2 : ZMod q)) • h).sum =
      (shares.map fun p =>
        ∑ j : Fin (t + 1),
          ((PrimeOrderGroupFamily.lagrangeWeightNat q nodes p.1 0 : ZMod q) *
            (p.1 : ZMod q) ^ (j : ℕ)) • C j).sum := by
    congr 1
    refine List.map_congr_left fun p hp => ?_
    rw [mul_smul, mul_smul, ← smul_add, hver p hp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]
  simp only [Function.comp_apply]
  rw [hstep, hsum_finset]
  have hcoeff : ∀ j : Fin (t + 1),
      (shares.map fun p =>
        ((PrimeOrderGroupFamily.lagrangeWeightNat q nodes p.1 0 : ZMod q) *
          (p.1 : ZMod q) ^ (j : ℕ)) • C j).sum =
      if j = 0 then C 0 else 0 := by
    intro j
    have hmap :
        (shares.map fun p =>
          ((PrimeOrderGroupFamily.lagrangeWeightNat q nodes p.1 0 : ZMod q) *
            (p.1 : ZMod q) ^ (j : ℕ)) • C j) =
        (nodes.map fun x =>
          (PrimeOrderGroupFamily.lagrangeWeightNat q nodes x 0 : ZMod q) *
            (x : ZMod q) ^ (j : ℕ)).map (· • C j) := by
      simp [nodes, List.map_map, Function.comp_def]
    rw [hmap, ← hsum_smul]
    have hnodes_nodup : (nodes.map (Nat.cast : ℕ → ZMod q)).Nodup := by
      simpa [nodes, List.map_map, Function.comp_def] using hnodup
    have hdeg : ((Polynomial.X : Polynomial (ZMod q)) ^ (j : ℕ)).degree < nodes.length := by
      rw [Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (lt_of_lt_of_le j.isLt (by simpa [nodes] using hlen))
    have heval := PrimeOrderGroupFamily.eval_eq_sum_lagrangeWeightNat_mul_eval
      hnodes_nodup hdeg 0
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_zero] at heval
    rw [← heval]
    by_cases hj : j = 0
    · subst hj
      simp
    · have hjpos : (j : ℕ) ≠ 0 := fun h0 => hj (Fin.ext h0)
      simp [hj, zero_pow hjpos]
  simp [hcoeff]

/-- Wire representation of a Pedersen VSS binding collision: the encoded commitment vector
`[C_0, ..., C_t]` together with two coalitions' lists of labeled share triples `(x_i, s_i, r_i)`. -/
abbrev WordBindingCollision :=
  List (List Bool) × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ)

/-- Canonical MultiTapeTM binary encoding of `WordBindingCollision`. -/
abbrev encWordBindingCollision : WordBindingCollision ↪ List Bool :=
  Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
    (Turing.MultiTapeTM.encPair
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
          (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)))
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
          (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))))

/-- Propositional validity of a word-level threshold-`t` Pedersen VSS binding collision at
`(d, h)`: the commitment words encode a vector `C : Fin (t + 1) → F.Carrier d`, both coalitions
contain at least `t + 1` shares at distinct nonzero evaluation points mod `F.order d` satisfying
the Pedersen VSS verification equation against `C`, and their Lagrange-reconstructed secrets at `0`
differ in `ZMod (F.order d)`. -/
@[expose] def WordIsBindingCollision (F : PrimeOrderGroupFamily) (d : F.Desc) (t : ℕ)
    (h : F.Carrier d) (out : WordBindingCollision) : Prop :=
  (∃ C : Fin (t + 1) → F.Carrier d,
    out.1 = List.ofFn (fun j => F.encode d (C j)) ∧
    t + 1 ≤ out.2.1.length ∧
    t + 1 ≤ out.2.2.length ∧
    (out.2.1.map fun p => (p.1 : ZMod (F.order d))).Nodup ∧
    (out.2.2.map fun p => (p.1 : ZMod (F.order d))).Nodup ∧
    (∀ p ∈ out.2.1, (p.1 : ZMod (F.order d)) ≠ 0) ∧
    (∀ p ∈ out.2.2, (p.1 : ZMod (F.order d)) ≠ 0) ∧
    (∀ p ∈ out.2.1,
      (p.2.1 : ZMod (F.order d)) • F.generator d + (p.2.2 : ZMod (F.order d)) • h =
        ∑ j : Fin (t + 1), (p.1 : ZMod (F.order d)) ^ (j : ℕ) • C j) ∧
    (∀ p ∈ out.2.2,
      (p.2.1 : ZMod (F.order d)) • F.generator d + (p.2.2 : ZMod (F.order d)) • h =
        ∑ j : Fin (t + 1), (p.1 : ZMod (F.order d)) ^ (j : ℕ) • C j)) ∧
  (lagrangeReconstructNat (F.order d) (out.2.1.map fun p => (p.1, p.2.1)) : ZMod (F.order d)) ≠
    (lagrangeReconstructNat (F.order d) (out.2.2.map fun p => (p.1, p.2.1)) : ZMod (F.order d))

/-- Encode a typed `BindingCollision` under `params` as a `WordBindingCollision`. -/
noncomputable def encodeBindingCollision (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type*} [Fintype Party]
    (params : Shamir.Params (ZMod (F.order d)) Party)
    (out : BindingCollision (ZMod (F.order d)) Party (F.Carrier d) params.threshold) :
    WordBindingCollision :=
  (List.ofFn (fun j => F.encode d (out.commitments j)),
    out.set₁.attach.toList.map fun (i : out.set₁) =>
      ((params.point i.1).val, (out.shares₁ i).1.val, (out.shares₁ i).2.val),
    out.set₂.attach.toList.map fun (i : out.set₂) =>
      ((params.point i.1).val, (out.shares₂ i).1.val, (out.shares₂ i).2.val))

private theorem lagrangeReconstructNat_encodeShares_eq_reconstruct (F : PrimeOrderGroupFamily)
    (d : F.Desc) {Party : Type*} [Fintype Party]
    (params : Shamir.Params (ZMod (F.order d)) Party)
    (S : Finset Party) (σ : S → ZMod (F.order d) × ZMod (F.order d)) :
    (lagrangeReconstructNat (F.order d)
        ((S.attach.toList.map fun (i : S) =>
          ((params.point i.1).val, (σ i).1.val, (σ i).2.val)).map fun p => (p.1, p.2.1)) :
        ZMod (F.order d)) =
      Shamir.reconstruct params S (fun i => (σ i).1) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let q := F.order d
  let l : List S := S.attach.toList
  let nodes : List ℕ := l.map fun i => (params.point i.1).val
  have hpts_fst :
      ((l.map fun i => ((params.point i.1).val, (σ i).1.val, (σ i).2.val)).map
        fun p => (p.1, p.2.1)).map Prod.fst = nodes := by
    simp [nodes, List.map_map, Function.comp_def]
  have hnodes_nodup : (nodes.map (Nat.cast : ℕ → ZMod q)).Nodup := by
    have hmap : nodes.map (Nat.cast : ℕ → ZMod q) = l.map fun i => params.point i.1 := by
      simp [nodes, List.map_map, Function.comp_def]
    rw [hmap]
    exact (Finset.nodup_toList S.attach).map fun a b hab =>
      Subtype.ext (params.point_injective hab)
  rw [lagrangeReconstructNat_cast, hpts_fst, List.map_map, List.map_map]
  have hsum_eq :
      (l.map fun i =>
        (PrimeOrderGroupFamily.lagrangeWeightNat q nodes (params.point i.1).val 0 : ZMod q) *
          ((σ i).1.val : ZMod q)).sum =
      ∑ i : S,
        (PrimeOrderGroupFamily.lagrangeWeightNat q nodes (params.point i.1).val 0 : ZMod q) *
          (σ i).1 := by
    simp only [ZMod.natCast_zmod_val, l]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList, ← Finset.univ_eq_attach]
    rfl
  simp only [Function.comp_def]
  rw [hsum_eq, Shamir.reconstruct, Shamir.Polynomial.reconstruct, Polynomial.constantCoeff_apply,
    Polynomial.coeff_zero_eq_eval_zero,
    @Lagrange.interpolate_apply _ _ _ (Classical.decEq S)]
  change _ = (Polynomial.evalRingHom (0 : ZMod q)) _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ =
    (Polynomial.C (σ i).1 *
      @Lagrange.basis _ _ _ (Classical.decEq S) Finset.univ
        (fun j : S => params.point j.1) i).eval 0
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  congr 1
  have hi_mem : (params.point i.1).val ∈ nodes :=
    List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
  rw [PrimeOrderGroupFamily.lagrangeWeightNat_cast_eq_eval_basis hnodes_nodup hi_mem 0]
  simp only [Nat.cast_zero, Lagrange.eval_basis,
    @Lagrange.eval_basis _ _ _ (Classical.decEq S)]
  have htoFinset :
      nodes.toFinset = (Finset.univ : Finset S).image (fun j => (params.point j.1).val) := by
    ext x
    simp [nodes, l]
  rw [htoFinset]
  symm
  refine Finset.prod_bij (fun (j : S) _ => (params.point j.1).val) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true] at hj ⊢
    exact ⟨fun hval => hj (Subtype.ext (params.point_injective
      (by simpa [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod q) hval))),
      ⟨j, rfl⟩⟩
  · intro j₁ _ j₂ _ hval
    exact Subtype.ext (params.point_injective
      (by simpa [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod q) hval))
  · intro x hx
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨hne, j, rfl⟩
    refine ⟨j, (@Finset.mem_erase _ (Classical.decEq S)).mpr
      ⟨fun hji => hne (congrArg (fun k : S => (params.point k.1).val) hji),
        Finset.mem_univ _⟩, rfl⟩
  · intro j _
    simp

/-- Every valid typed `BindingCollision` encodes to a valid `WordIsBindingCollision`. -/
theorem wordIsBindingCollision_of_isBindingCollision (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type*} [Fintype Party]
    (params : Shamir.Params (ZMod (F.order d)) Party) (h : F.Carrier d)
    (out : BindingCollision (ZMod (F.order d)) Party (F.Carrier d) params.threshold)
    (hcoll : isBindingCollision params (F.generator d) h out = true) :
    WordIsBindingCollision F d params.threshold h (encodeBindingCollision F d params out) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  obtain ⟨hS₁, hS₂, hσ₁, hσ₂, hne⟩ := (isBindingCollision_eq_true params _ h out).mp hcoll
  refine ⟨⟨out.commitments, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [encodeBindingCollision, Finset.length_toList, Shamir.authorized] using hS₁
  · simpa [encodeBindingCollision, Finset.length_toList, Shamir.authorized] using hS₂
  · simp only [encodeBindingCollision, List.map_map, Function.comp_def, ZMod.natCast_zmod_val]
    exact (Finset.nodup_toList out.set₁.attach).map fun a b hab =>
      Subtype.ext (params.point_injective hab)
  · simp only [encodeBindingCollision, List.map_map, Function.comp_def, ZMod.natCast_zmod_val]
    exact (Finset.nodup_toList out.set₂.attach).map fun a b hab =>
      Subtype.ext (params.point_injective hab)
  · intro p hp
    rcases List.mem_map.mp hp with ⟨i, -, rfl⟩
    simpa [ZMod.natCast_zmod_val] using params.point_nonzero i.1
  · intro p hp
    rcases List.mem_map.mp hp with ⟨i, -, rfl⟩
    simpa [ZMod.natCast_zmod_val] using params.point_nonzero i.1
  · intro p hp
    rcases List.mem_map.mp hp with ⟨i, -, rfl⟩
    simpa [verifyShare, ZMod.natCast_zmod_val] using hσ₁ i
  · intro p hp
    rcases List.mem_map.mp hp with ⟨i, -, rfl⟩
    simpa [verifyShare, ZMod.natCast_zmod_val] using hσ₂ i
  · simp only [encodeBindingCollision, lagrangeReconstructNat_encodeShares_eq_reconstruct]
    exact hne

/-- Word-level family Pedersen VSS binding game: draw group parameters `d ← setup n` and a uniform
key exponent `α ← ZMod (F.order d)`, give the adversary `(d, F.encode d (α • g))`, and accept when
it outputs a valid threshold-`threshold d` Pedersen VSS binding collision. -/
noncomputable def bindingGame (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (threshold : F.Desc → ℕ)
    (A : ℕ → F.Desc × List Bool → ProbComp WordBindingCollision) (n : ℕ) : Game :=
  open scoped Classical in do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let h := α • F.generator d
  let out ← ProbComp.eval (A n (d, F.encode d h))
  return decide (WordIsBindingCollision F d (threshold d) h out)

/-- Computable word-level discrete-logarithm adversary built from a word-level Pedersen VSS binding
adversary `A`: forward `(d, hWord)` directly to `A`, reconstruct both coalitions' constant-term
secret and blinding values via `lagrangeReconstructNat`, and output the binary word of
`extractNat (F.order d) r₂ s₁ r₁ s₂`. -/
def vssToDLWord (F : PrimeOrderGroupFamily)
    (A : ℕ → F.Desc × List Bool → ProbComp WordBindingCollision)
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let out ← A n input
  let q := F.order input.1
  let s₁ := lagrangeReconstructNat q (out.2.1.map fun p => (p.1, p.2.1))
  let r₁ := lagrangeReconstructNat q (out.2.1.map fun p => (p.1, p.2.2))
  let s₂ := lagrangeReconstructNat q (out.2.2.map fun p => (p.1, p.2.1))
  let r₂ := lagrangeReconstructNat q (out.2.2.map fun p => (p.1, p.2.2))
  return (PrimeOrderGroupFamily.extractNat q r₂ s₁ r₁ s₂).bits

/-- `vssToDLWord F A` is uniform strict PPT whenever the word-level Pedersen VSS binding adversary
`A` is uniform strict PPT. -/
theorem isPPTOn_vssToDLWord (F : PrimeOrderGroupFamily)
    {A : ℕ → F.Desc × List Bool → ProbComp WordBindingCollision}
    (hA : IsPPTOn
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encPair F.encDesc Turing.MultiTapeTM.encBits))
      encWordBindingCollision
      (fun input => A input.1 input.2)) :
    IsPPTOn
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encPair F.encDesc Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBits
      (fun input => vssToDLWord F A input.1 input.2) := by
  open Turing.MultiTapeTM in
  unfold vssToDLWord
  refine hA.bind_with ?_
  let E := encPair (encPair encUnary (encPair F.encDesc encBits)) encWordBindingCollision
  have hd : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × List Bool) × WordBindingCollision => p.1.2.1) E F.encDesc := by
    fun_prop
  have hsh₁ : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × List Bool) × WordBindingCollision => p.2.2.1) E
      (encList (encPair encNat (encPair encNat encNat))) := by fun_prop
  have hsh₂ : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × List Bool) × WordBindingCollision => p.2.2.2) E
      (encList (encPair encNat (encPair encNat encNat))) := by fun_prop
  have hproj₁ : ComputableInPolyTime
      (fun x : ℕ × ℕ × ℕ => (x.1, x.2.1))
      (encPair encNat (encPair encNat encNat)) (encPair encNat encNat) := by fun_prop
  have hproj₂ : ComputableInPolyTime
      (fun x : ℕ × ℕ × ℕ => (x.1, x.2.2))
      (encPair encNat (encPair encNat encNat)) (encPair encNat encNat) := by fun_prop
  have hs₁_pts := (ComputableInPolyTime.map hproj₁).comp hsh₁
  have hr₁_pts := (ComputableInPolyTime.map hproj₂).comp hsh₁
  have hs₂_pts := (ComputableInPolyTime.map hproj₁).comp hsh₂
  have hr₂_pts := (ComputableInPolyTime.map hproj₂).comp hsh₂
  have hs₁ := computableInPolyTime_lagrangeReconstructNat F hd hs₁_pts
  have hr₁ := computableInPolyTime_lagrangeReconstructNat F hd hr₁_pts
  have hs₂ := computableInPolyTime_lagrangeReconstructNat F hd hs₂_pts
  have hr₂ := computableInPolyTime_lagrangeReconstructNat F hd hr₂_pts
  have hextract := PrimeOrderGroupFamily.computableInPolyTime_extractNat hd hr₂ hs₁ hr₁ hs₂
  exact (by fun_prop : ComputableInPolyTime
    (fun p : (ℕ × F.Desc × List Bool) × WordBindingCollision =>
      (PrimeOrderGroupFamily.extractNat (F.order p.1.2.1)
        (lagrangeReconstructNat (F.order p.1.2.1) (p.2.2.2.map fun x => (x.1, x.2.2)))
        (lagrangeReconstructNat (F.order p.1.2.1) (p.2.2.1.map fun x => (x.1, x.2.1)))
        (lagrangeReconstructNat (F.order p.1.2.1) (p.2.2.1.map fun x => (x.1, x.2.2)))
        (lagrangeReconstructNat (F.order p.1.2.1) (p.2.2.2.map fun x => (x.1, x.2.1)))).bits)
    E encBits).isPPTOn

/-- **Tight family-level binding reduction** (`Pedersen 1991`, Theorem 4.1): at every security
parameter `n`, the binding success probability of `A` in `bindingGame` is bounded above by the
discrete-logarithm success probability of `vssToDLWord F A`. -/
theorem succProbability_bindingGame_le_discreteLogGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (threshold : F.Desc → ℕ)
    (A : ℕ → F.Desc × List Bool → ProbComp WordBindingCollision) (n : ℕ) :
    Game.succProbability (bindingGame F setup threshold A n) ≤
      Game.succProbability (F.discreteLogGame setup (vssToDLWord F A) n) := by
  refine Game.succProbability_mono ?_
  unfold bindingGame PrimeOrderGroupFamily.discreteLogGame vssToDLWord
  refine PMF.bind_apply_mono_on_support (setup n) true fun d _ => ?_
  refine PMF.bind_apply_mono_on_support _ true fun α _ => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  rw [show (do
      let guess ← (ProbComp.eval (A n (d, F.encode d (α • F.generator d)))).bind fun out =>
        PMF.pure (PrimeOrderGroupFamily.extractNat (F.order d)
          (lagrangeReconstructNat (F.order d) (out.2.2.map fun p => (p.1, p.2.2)))
          (lagrangeReconstructNat (F.order d) (out.2.1.map fun p => (p.1, p.2.1)))
          (lagrangeReconstructNat (F.order d) (out.2.1.map fun p => (p.1, p.2.2)))
          (lagrangeReconstructNat (F.order d) (out.2.2.map fun p => (p.1, p.2.1)))).bits
      pure (decide ((Turing.MultiTapeTM.ofBits guess : ZMod (F.order d)) = α))) =
      (ProbComp.eval (A n (d, F.encode d (α • F.generator d)))).bind fun out =>
        PMF.pure (decide ((Turing.MultiTapeTM.ofBits
          (PrimeOrderGroupFamily.extractNat (F.order d)
            (lagrangeReconstructNat (F.order d) (out.2.2.map fun p => (p.1, p.2.2)))
            (lagrangeReconstructNat (F.order d) (out.2.1.map fun p => (p.1, p.2.1)))
            (lagrangeReconstructNat (F.order d) (out.2.1.map fun p => (p.1, p.2.2)))
            (lagrangeReconstructNat (F.order d) (out.2.2.map fun p => (p.1, p.2.1)))).bits :
          ZMod (F.order d)) = α)) by
    simp [Bind.bind, Pure.pure]]
  refine PMF.bind_apply_mono_on_support _ true fun out _ => ?_
  classical
  by_cases hcoll : WordIsBindingCollision F d (threshold d) (α • F.generator d) out
  · obtain ⟨⟨C, -, hlen₁, hlen₂, hnodup₁, hnodup₂, -, -, hver₁, hver₂⟩, hne⟩ := hcoll
    have hc₁ := lagrangeReconstructNat_pedersen_eq_commit_zero F d (threshold d)
      (α • F.generator d) C out.2.1 hlen₁ hnodup₁ hver₁
    have hc₂ := lagrangeReconstructNat_pedersen_eq_commit_zero F d (threshold d)
      (α • F.generator d) C out.2.2 hlen₂ hnodup₂ hver₂
    have hped :
        F.pedersenCommit d (α • F.generator d)
          (lagrangeReconstructNat (F.order d) (out.2.1.map fun p => (p.1, p.2.1)))
          (lagrangeReconstructNat (F.order d) (out.2.1.map fun p => (p.1, p.2.2))) =
        F.pedersenCommit d (α • F.generator d)
          (lagrangeReconstructNat (F.order d) (out.2.2.map fun p => (p.1, p.2.1)))
          (lagrangeReconstructNat (F.order d) (out.2.2.map fun p => (p.1, p.2.2))) := by
      simp only [PrimeOrderGroupFamily.pedersenCommit]
      exact hc₁.trans hc₂.symm
    have hpair_ne :
        ((lagrangeReconstructNat (F.order d) (out.2.1.map fun p => (p.1, p.2.1)) :
            ZMod (F.order d)),
          (lagrangeReconstructNat (F.order d) (out.2.1.map fun p => (p.1, p.2.2)) :
            ZMod (F.order d))) ≠
        ((lagrangeReconstructNat (F.order d) (out.2.2.map fun p => (p.1, p.2.1)) :
            ZMod (F.order d)),
          (lagrangeReconstructNat (F.order d) (out.2.2.map fun p => (p.1, p.2.2)) :
            ZMod (F.order d))) :=
      fun heq => hne (congrArg Prod.fst heq)
    have hextract := F.extractNat_eq_of_pedersenCommit_eq d α hpair_ne hped
    simp only [Turing.MultiTapeTM.ofBits_bits, hextract, decide_true, PMF.pure_apply_self]
    exact PMF.coe_le_one _ _
  · simp [hcoll]

/-- **Asymptotic computational binding under `PrimeOrderGroupFamily.DiscreteLog`**
(`Pedersen 1991`, Theorem 4.1): if the discrete-logarithm assumption holds for `(F, setup)`, then
every uniform strict-PPT Pedersen VSS binding adversary `A` breaks binding with negligible
probability. -/
theorem negligible_bindingGame_of_discreteLog (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (hDL : F.DiscreteLog setup)
    (threshold : F.Desc → ℕ)
    (A : ℕ → F.Desc × List Bool → ProbComp WordBindingCollision)
    (hA : IsPPTOn
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encPair F.encDesc Turing.MultiTapeTM.encBits))
      encWordBindingCollision
      (fun input => A input.1 input.2)) :
    Negligible fun n => Game.succProbability (bindingGame F setup threshold A n) :=
  negligible_of_le (hDL (vssToDLWord F A) (isPPTOn_vssToDLWord F hA))
    (succProbability_bindingGame_le_discreteLogGame F setup threshold A)

end ComputationalBinding

end PaperLib.InformationTheory.Cryptography.SecretSharing.Pedersen

end

/-! ### Unconditional Non-Vacuity Witness on `Cslib.Crypto.schnorrGroups` -/

section NonVacuity

open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing
open PaperLib.InformationTheory.Cryptography.SecretSharing.Pedersen

-- Concrete witness on the order-11 Schnorr subgroup of `(ZMod 23)ˣ` generated by `2`:
-- 5 parties, threshold `t = 2`, second generator `h = 3 • g`, verifying honest completeness,
-- dual-coalition reconstruction, unconditional perfect hiding (`viewDist ... 7 = viewDist ... 2`),
-- valid typed and word-level binding collisions, and explicit DL extraction of `α = 3`.
example :
    ∃ (d : schnorrGroups.Desc) (params : Shamir.Params (ZMod (schnorrGroups.order d)) (Fin 5))
      (h : schnorrGroups.Carrier d) (rand : Randomness params)
      (coll : BindingCollision (ZMod (schnorrGroups.order d)) (Fin 5)
        (schnorrGroups.Carrier d) params.threshold),
      h = (3 : ZMod (schnorrGroups.order d)) • schnorrGroups.generator d ∧
      (∀ i : Fin 5,
        verifyShare params (schnorrGroups.generator d) h
          (commit params (schnorrGroups.generator d) h 7 rand) i
          (share params rand 7 i)) ∧
      Shamir.reconstruct params ({0, 1, 2} : Finset (Fin 5))
        (fun i => (share params rand 7 i).1) = 7 ∧
      Shamir.reconstruct params ({2, 3, 4} : Finset (Fin 5))
        (fun i => (share params rand 7 i).1) = 7 ∧
      viewDist params (schnorrGroups.generator d) h ({0, 1} : Finset (Fin 5)) 7 =
        viewDist params (schnorrGroups.generator d) h ({0, 1} : Finset (Fin 5)) 2 ∧
      isBindingCollision params (schnorrGroups.generator d) h coll = true ∧
      WordIsBindingCollision schnorrGroups d params.threshold h
        (encodeBindingCollision schnorrGroups d params coll) ∧
      ((Shamir.reconstruct params coll.set₂ (fun i => (coll.shares₂ i).2) -
          Shamir.reconstruct params coll.set₁ (fun i => (coll.shares₁ i).2))⁻¹ *
        (Shamir.reconstruct params coll.set₁ (fun i => (coll.shares₁ i).1) -
          Shamir.reconstruct params coll.set₂ (fun i => (coll.shares₂ i).1)) =
        (3 : ZMod (schnorrGroups.order d))) := by
  let d : schnorrGroups.Desc := ⟨(23, 11, 2), {
    prime_modulus := by decide
    prime_order := by decide
    one_lt_generator := by decide
    generator_lt := by decide
    generator_pow := by decide
  }⟩
  let params11 : Shamir.Params (ZMod 11) (Fin 5) := {
    threshold := 2
    threshold_lt_card := by decide
    point := fun i => ((i.val + 1 : ℕ) : ZMod 11)
    point_injective := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hij (by decide)
    point_nonzero := by
      intro i
      fin_cases i <;> decide
  }
  let params : Shamir.Params (ZMod (schnorrGroups.order d)) (Fin 5) := params11
  let g := schnorrGroups.generator d
  let h : schnorrGroups.Carrier d := (3 : ZMod (schnorrGroups.order d)) • g
  let f_tail : Shamir.Randomness params := ![4, 5]
  let r_tail : Shamir.Randomness params := ![6, 8]
  let rand₁ : Randomness params := (f_tail, 1, r_tail)
  let rand₂ : Randomness params := (f_tail, 10, r_tail)
  have hS₁ : Shamir.authorized params ({0, 1, 2} : Finset (Fin 5)) := by
    change 2 + 1 ≤ ({0, 1, 2} : Finset (Fin 5)).card
    decide
  have hS₂ : Shamir.authorized params ({2, 3, 4} : Finset (Fin 5)) := by
    change 2 + 1 ≤ ({2, 3, 4} : Finset (Fin 5)).card
    decide
  have hI : ({0, 1} : Finset (Fin 5)).card ≤ params.threshold := by
    change ({0, 1} : Finset (Fin 5)).card ≤ 2
    decide
  have hh_ne : h ≠ 0 := by
    intro h0
    have h3 : (3 : ZMod (schnorrGroups.order d)) = 0 :=
      schnorrGroups.smul_generator_injective d
        (by simpa only [h, g, zero_smul] using h0)
    change (3 : ZMod 11) = 0 at h3
    exact absurd h3 (by decide)
  have hC_eq : commit params g h 7 rand₁ = commit params g h 2 rand₂ := by
    funext j
    cases j using Fin.cases with
    | zero =>
      simp only [commit, fullCoeffs_zero, rand₁, rand₂, h, smul_smul, ← add_smul]
      congr 1
    | succ k =>
      simp [commit, fullCoeffs_succ, rand₁, rand₂]
  let coll : BindingCollision (ZMod (schnorrGroups.order d)) (Fin 5)
      (schnorrGroups.Carrier d) params.threshold := {
    commitments := commit params g h 7 rand₁
    set₁ := {0, 1, 2}
    set₂ := {2, 3, 4}
    shares₁ := fun i => share params rand₁ 7 i
    shares₂ := fun i => share params rand₂ 2 i
  }
  have hσ₁ : ∀ i : coll.set₁, verifyShare params g h coll.commitments i (coll.shares₁ i) :=
    fun i => verifyShare_honest params g h 7 rand₁ i
  have hσ₂ : ∀ i : coll.set₂, verifyShare params g h coll.commitments i (coll.shares₂ i) := by
    intro i
    change verifyShare params g h (commit params g h 7 rand₁) i (share params rand₂ 2 i)
    rw [hC_eq]
    exact verifyShare_honest params g h 2 rand₂ i
  have hrec₁ : Shamir.reconstruct params coll.set₁ (fun i => (coll.shares₁ i).1) = 7 :=
    reconstruct_honest params rand₁ 7 hS₁
  have hrec₂ : Shamir.reconstruct params coll.set₂ (fun i => (coll.shares₂ i).1) = 2 :=
    reconstruct_honest params rand₂ 2 hS₂
  have hne : Shamir.reconstruct params coll.set₁ (fun i => (coll.shares₁ i).1) ≠
      Shamir.reconstruct params coll.set₂ (fun i => (coll.shares₂ i).1) := by
    rw [hrec₁, hrec₂]
    change (7 : ZMod 11) ≠ (2 : ZMod 11)
    decide
  have hcoll : isBindingCollision params g h coll = true :=
    (isBindingCollision_eq_true params g h coll).mpr ⟨hS₁, hS₂, hσ₁, hσ₂, hne⟩
  have hextract := extractDL_of_reconstruct_ne params
    (schnorrGroups.generator_ne_zero d)
    (3 : ZMod (schnorrGroups.order d))
    coll.commitments hS₁ hS₂ coll.shares₁ coll.shares₂ hσ₁ hσ₂ hne
  refine ⟨d, params, h, rand₁, coll, rfl,
    fun i => verifyShare_honest params g h 7 rand₁ i,
    reconstruct_honest params rand₁ 7 hS₁,
    reconstruct_honest params rand₁ 7 hS₂,
    viewDist_eq_of_ne_zero schnorrGroups d params hh_ne hI 7 2,
    hcoll, wordIsBindingCollision_of_isBindingCollision schnorrGroups d params h coll hcoll,
    hextract.2.1⟩

end NonVacuity
