/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.PerfectSecrecy
public import PaperLib.InformationTheory.Cryptography.RandomnessExtractor.LeftoverHash

import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Shannon Perfect Secrecy, Shamir Secret Sharing, and the Leftover Hash Lemma

This module formalizes three foundational pillars of information-theoretic cryptography over finite
alphabets and finite fields:

1. **Shannon Perfect Secrecy**: wrapping `InformationTheory.HasPerfectSecrecy`, its equivalence
   with vanishing mutual information, Bayes posterior invariance, and likelihood constancy,
   post-processing invariance and injectivity transport, Shannon's key-space cardinality and
   key-entropy lower bounds (`Fintype.card M ≤ Fintype.card K` and `H(M) ≤ H(K)` without any
   full-support assumption), one-time pad secrecy over arbitrary finite groups and additive groups,
   and Shannon's tight-key-length equivalence (`pK` uniform and encryption key-bijective).
2. **Shamir $(t, n)$ Threshold Secret Sharing**: existence of $n$ distinct nonzero evaluation
   points in any finite field $\mathbb{F}_q$ with $q > n$, polynomial share evaluation
   `shamirShare` with additive homomorphism, scalar linearity, and share refreshing, exact
   Lagrange reconstruction `shamirReconstruct_eq` from any $t$ or more shares via polynomial
   interpolation, uniform marginals and perfect secrecy for any coalition of fewer than $t$
   participants, and impossibility of perfect secrecy for coalitions of size at least $t$.
3. **2-Universal Hashing and the Impagliazzo–Levin–Luby Leftover Hash Lemma**: directly extending
   canonical `PaperLib.InformationTheory.IsUniversalHashFamily` with finite-field affine and
   inner-product constructions, defining base-2 Rényi-2 entropy `renyiTwoEntropyBits`, and
   proving the Leftover Hash Lemma in explicit $L^1$-sum, Rényi-2, and min-entropy
   `Computability.statisticalDistance` forms.

## Main definitions

- `PaperLib.InformationTheory.Cryptography.HasPerfectSecrecy`: Shannon perfect secrecy predicate
  for a deterministic-key encryption map `enc : K → M → C`.
- `PaperLib.InformationTheory.Cryptography.shamirShare`: Shamir $(t, n)$ polynomial share evaluation
  map at participant `i : Fin n`.
- `PaperLib.InformationTheory.Cryptography.shamirLagrangeCoeff`: Lagrange interpolation coefficient
  at `0` for participant `i` within coalition `S`.
- `PaperLib.InformationTheory.Cryptography.shamirReconstruct`: secret reconstruction from coalition
  `S` via Lagrange interpolation at `0`.
- `PaperLib.InformationTheory.Cryptography.renyiTwoEntropyBits`: base-2 Rényi entropy of order `2`
  (in bits), $H_2(p) = -\log_2(\sum_u p(u)^2)$.

## Main results

- **Shannon Perfect Secrecy & One-Time Pad**:
  `PaperLib.InformationTheory.Cryptography.hasPerfectSecrecy_iff`,
  `PaperLib.InformationTheory.Cryptography.hasPerfectSecrecy_iff_mutualInfo_eq_zero`,
  `PaperLib.InformationTheory.Cryptography.hasPerfectSecrecy_iff_posterior_eq_prior`,
  `PaperLib.InformationTheory.Cryptography.hasPerfectSecrecy_iff_likelihood_const`,
  `PaperLib.InformationTheory.Cryptography.hasPerfectSecrecy_postprocess`,
  `PaperLib.InformationTheory.Cryptography.hasPerfectSecrecy_postprocess_iff_of_injective`,
  `PaperLib.InformationTheory.Cryptography.shannonPerfectSecrecy_keyCard_ge_msgCard`,
  `PaperLib.InformationTheory.Cryptography.shannonPerfectSecrecy_keyEntropy_ge_msgEntropy`,
  `PaperLib.InformationTheory.Cryptography.hasPerfectSecrecy_groupOTP`,
  `PaperLib.InformationTheory.Cryptography.hasPerfectSecrecy_addGroupOTP`,
  `PaperLib.InformationTheory.Cryptography.hasPerfectSecrecy_iff_uniformKey_bijective_of_card_eq`.
- **Shamir $(t, n)$ Threshold Secret Sharing**:
  `PaperLib.InformationTheory.Cryptography.exists_shamirEvalPoints`,
  `PaperLib.InformationTheory.Cryptography.shamirShare_add`,
  `PaperLib.InformationTheory.Cryptography.shamirShare_smul`,
  `PaperLib.InformationTheory.Cryptography.shamirShare_refresh`,
  `PaperLib.InformationTheory.Cryptography.shamirReconstruct_congr`,
  `PaperLib.InformationTheory.Cryptography.shamirReconstruct_eq`,
  `PaperLib.InformationTheory.Cryptography.shamirShare_restrict_uniform`,
  `PaperLib.InformationTheory.Cryptography.shamirShare_hasPerfectSecrecy`,
  `PaperLib.InformationTheory.Cryptography.shamirShare_not_hasPerfectSecrecy_of_card_ge`,
  `PaperLib.InformationTheory.Cryptography.shamirThresholdScheme_perfectPrivacy_reconstruct`.
- **2-Universal Hashing & Leftover Hash Lemma**:
  `PaperLib.InformationTheory.Cryptography.isUniversalHashFamily_affineField`,
  `PaperLib.InformationTheory.Cryptography.isUniversalHashFamily_innerProd`,
  `PaperLib.InformationTheory.Cryptography.pmfCollisionProb_pos`,
  `PaperLib.InformationTheory.Cryptography.renyiTwoEntropyBits_nonneg`,
  `PaperLib.InformationTheory.Cryptography.renyiTwoEntropyBits_eq_pmfRenyiEntropy_two`,
  `PaperLib.InformationTheory.Cryptography.pmfCollisionProb_eq_two_rpow_neg_renyiTwoBits`,
  `PaperLib.InformationTheory.Cryptography.pmfMinEntropyBits_le_renyiTwoEntropyBits`,
  `PaperLib.InformationTheory.Cryptography.renyiTwoEntropyBits_uniformFintype`,
  `PaperLib.InformationTheory.Cryptography.renyiTwoEntropyBits_le_logb_card`,
  `PaperLib.InformationTheory.Cryptography.leftoverHashLemma_collision_l1Security`,
  `PaperLib.InformationTheory.Cryptography.leftoverHashLemma_minEntropy_l1Security`.

## Implementation notes

`shamirShare`, `shamirLagrangeCoeff`, and `shamirReconstruct` are defined via explicit
polynomial-free finite sums and standard Lagrange interpolation coefficients evaluated at `0`,
keeping `Mathlib.LinearAlgebra.Lagrange` a private implementation import so that the public
interface depends only on `Entropy.PerfectSecrecy` and
`Cryptography.RandomnessExtractor.LeftoverHash`.

## References

- [C. E. Shannon, *Communication Theory of Secrecy Systems*][shannon_1949] (1949), *The Bell System
  Technical Journal* 28(4), 656–715, doi:10.1002/j.1538-7305.1949.tb00928.x.
- [A. Shamir, *How to Share a Secret*][shamir_1979] (1979), *Communications of the ACM* 22(11),
  612–613, doi:10.1145/359168.359176.
- [J. L. Carter and M. N. Wegman, *Universal Classes of Hash Functions*][carter_wegman_1979]
  (1979), *Journal of Computer and System Sciences* 18(2), 143–154,
  doi:10.1016/0022-0000(79)90044-8.
- [R. Impagliazzo, L. A. Levin, and M. Luby, *Pseudo-random generation from one-way
  functions*][impagliazzo_levin_luby_1989] (1989), *STOC '89*, 12–24, doi:10.1145/73007.73009.
- [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][cover_thomas_2006] (2006),
  2nd ed., Wiley-Interscience, Hoboken, NJ, Ch. 2 and Ch. 17, doi:10.1002/047174882X,
  ISBN 978-0-471-24195-9.

## Tags

perfect secrecy, one-time pad, Shamir secret sharing, universal hashing, Renyi entropy,
leftover hash lemma
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open _root_.InformationTheory hiding HasPerfectSecrecy hasPerfectSecrecy_def
  hasPerfectSecrecy_iff hasPerfectSecrecy_iff_mutualInfo_eq_zero
  hasPerfectSecrecy_iff_posterior_eq_prior hasPerfectSecrecy_iff_likelihood_const
open PaperLib.InformationTheory

namespace PaperLib.InformationTheory.Cryptography

/-! ### Shannon Perfect Secrecy, Key-Space Bounds, and One-Time Pad -/

section PerfectSecrecy

/-- Shannon's perfect secrecy predicate for a deterministic-key encryption map `enc : K → M → C`
with message prior `pM` and independent key distribution `pK`. -/
def HasPerfectSecrecy {M K C : Type*} (pM : PMF M) (pK : PMF K) (enc : K → M → C) : Prop :=
  _root_.InformationTheory.HasPerfectSecrecy pM pK enc

/-- Definitional unfolding of `HasPerfectSecrecy`. -/
lemma hasPerfectSecrecy_def {M K C : Type*} (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc = _root_.InformationTheory.HasPerfectSecrecy pM pK enc := by
  rw [HasPerfectSecrecy]

/-- Pointwise factorization characterization of `HasPerfectSecrecy`. -/
theorem hasPerfectSecrecy_iff {M K C : Type*} (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc ↔
      ∀ m : M, pM m ≠ 0 → ∀ c : C,
        cipherJointPMF pM pK enc (m, c) = pM m * cipherPMF pM pK enc c := by
  rw [hasPerfectSecrecy_def, _root_.InformationTheory.hasPerfectSecrecy_iff]

/-- Equivalence between `HasPerfectSecrecy` and vanishing plaintext-ciphertext mutual
information. -/
theorem hasPerfectSecrecy_iff_mutualInfo_eq_zero {M K C : Type*}
    [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc ↔
      mutualInfo (cipherJointPMF pM pK enc).toMeasure = 0 := by
  rw [hasPerfectSecrecy_def, _root_.InformationTheory.hasPerfectSecrecy_iff_mutualInfo_eq_zero]

/-- Bayes posterior invariance characterization of `HasPerfectSecrecy`. -/
theorem hasPerfectSecrecy_iff_posterior_eq_prior {M K C : Type*}
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc ↔
      ∀ c : C, cipherPMF pM pK enc c ≠ 0 → ∀ m : M,
        cipherJointPMF pM pK enc (m, c) / cipherPMF pM pK enc c = pM m := by
  rw [hasPerfectSecrecy_def, _root_.InformationTheory.hasPerfectSecrecy_iff_posterior_eq_prior]

/-- Shannon's likelihood-constancy criterion for `HasPerfectSecrecy`. -/
theorem hasPerfectSecrecy_iff_likelihood_const {M K C : Type*}
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc ↔
      ∀ m₁ m₂ : M, pM m₁ ≠ 0 → pM m₂ ≠ 0 →
        pK.map (fun k ↦ enc k m₁) = pK.map (fun k ↦ enc k m₂) := by
  rw [hasPerfectSecrecy_def, _root_.InformationTheory.hasPerfectSecrecy_iff_likelihood_const]

/-- Post-processing invariance of `HasPerfectSecrecy`: applying any deterministic function `f`
to ciphertexts preserves perfect secrecy. -/
theorem hasPerfectSecrecy_postprocess {M K C C' : Type*}
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) (f : C → C')
    (hsec : HasPerfectSecrecy pM pK enc) :
    HasPerfectSecrecy pM pK (fun k m ↦ f (enc k m)) := by
  rw [hasPerfectSecrecy_iff_likelihood_const] at hsec ⊢
  intro m₁ m₂ hm₁ hm₂
  have hcomp : ∀ m : M, pK.map (fun k ↦ f (enc k m)) = (pK.map (fun k ↦ enc k m)).map f :=
    fun m ↦ by rw [PMF.map_comp]; rfl
  rw [hcomp m₁, hcomp m₂, hsec m₁ m₂ hm₁ hm₂]

private lemma pmf_map_injective {A B : Type*} {f : A → B} (hf : Function.Injective f) :
    Function.Injective (fun p : PMF A ↦ p.map f) := by
  classical
  intro p q hpq
  ext a
  have hval := congrArg (fun r : PMF B ↦ r (f a)) hpq
  have hmap : ∀ r : PMF A, (r.map f) (f a) = r a := fun r ↦ by
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro a' ha'
      simp [(hf.ne ha').symm]
  simpa only [hmap] using hval

/-- Post-processing along an injective ciphertext map `f : C → C'` is an exact equivalence for
`HasPerfectSecrecy`. -/
theorem hasPerfectSecrecy_postprocess_iff_of_injective {M K C C' : Type*}
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) {f : C → C'} (hf : Function.Injective f) :
    HasPerfectSecrecy pM pK (fun k m ↦ f (enc k m)) ↔ HasPerfectSecrecy pM pK enc := by
  refine ⟨fun hsec ↦ ?_, hasPerfectSecrecy_postprocess pM pK enc f⟩
  rw [hasPerfectSecrecy_iff_likelihood_const] at hsec ⊢
  intro m₁ m₂ hm₁ hm₂
  apply pmf_map_injective hf
  dsimp only
  have hcomp : ∀ m : M, (pK.map (fun k ↦ enc k m)).map f = pK.map (fun k ↦ f (enc k m)) :=
    fun m ↦ by rw [PMF.map_comp]; rfl
  rw [hcomp m₁, hcomp m₂]
  exact hsec m₁ m₂ hm₁ hm₂

/-- Shannon's key-space and ciphertext-space cardinality bounds for any decryptable cipher with
full-support message prior achieving perfect secrecy. -/
theorem shannonPerfectSecrecy_keyCard_ge_msgCard {M K C : Type*}
    [Fintype M] [Fintype K] [Fintype C]
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) (dec : K → C → M)
    (hsupp : ∀ m : M, pM m ≠ 0)
    (hdec : ∀ k : K, ∀ m : M, dec k (enc k m) = m)
    (hsec : HasPerfectSecrecy pM pK enc) :
    Fintype.card M ≤ Fintype.card K ∧ Fintype.card M ≤ Fintype.card C := by
  have hinj : ∀ k : K, Function.Injective (enc k) := fun k m₁ m₂ hm ↦ by
    have := congrArg (dec k) hm
    rwa [hdec k m₁, hdec k m₂] at this
  exact (card_le_card_of_hasPerfectSecrecy pM pK enc hsupp
    ((hasPerfectSecrecy_def pM pK enc).mp hsec) hinj).symm

/-- Shannon's key-entropy lower bound (`H(M) ≤ H(K)`) for any decryptable cipher with perfect
secrecy, without any full-support assumption on `pM`. -/
theorem shannonPerfectSecrecy_keyEntropy_ge_msgEntropy {M K C : Type*}
    [Fintype M] [Fintype K] [Finite C]
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) (dec : K → C → M)
    (hdec : ∀ k : K, ∀ m : M, dec k (enc k m) = m)
    (hsec : HasPerfectSecrecy pM pK enc) :
    pmfShannonEntropyReal pM ≤ pmfShannonEntropyReal pK := by
  let _ : Fintype C := Fintype.ofFinite C
  let _ : MeasurableSpace M := ⊤
  have _ : MeasurableSingletonClass M := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace K := ⊤
  have _ : MeasurableSingletonClass K := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace C := ⊤
  have _ : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
  let P : Measure (M × K) := (pM.prod pK).toMeasure
  let rM : M × K → M := Prod.fst
  let rK : M × K → K := Prod.snd
  let rC : M × K → C := fun ω ↦ enc ω.2 ω.1
  have hrM : Measurable rM := measurable_of_finite rM
  have hrK : Measurable rK := measurable_of_finite rK
  have hrC : Measurable rC := measurable_of_finite rC
  have hJoint : P.map (fun ω ↦ (rM ω, rC ω)) = (cipherJointPMF pM pK enc).toMeasure := by
    dsimp only [P, rM, rC]
    rw [cipherJointPMF_def]
    exact PMF.toMeasure_map (fun mk : M × K ↦ (mk.1, enc mk.2 mk.1)) (pM.prod pK)
      (measurable_of_finite _)
  have hCondEq : condEntropyRVReal rM rC P = pmfShannonEntropyReal pM := by
    rw [condEntropyRVReal_def, hJoint]
    exact (_root_.InformationTheory.hasPerfectSecrecy_iff_condEntropyReal_eq pM pK enc).mp
      ((hasPerfectSecrecy_def pM pK enc).mp hsec)
  have hMapK : (pM.prod pK).map rK = pK := by
    ext k
    dsimp only [rK]
    rw [PMF.map_snd_apply]
    simp_rw [PMF.prod_apply, ENNReal.tsum_mul_right, pM.tsum_coe, one_mul]
  have hEntK : shannonEntropyRVReal rK P = pmfShannonEntropyReal pK := by
    rw [shannonEntropyRVReal_def]
    dsimp only [P]
    rw [PMF.toMeasure_map rK (pM.prod pK) hrK, hMapK, shannonEntropyReal_toMeasure]
  have hZeroCond : condEntropyRVReal rM (fun ω ↦ (rK ω, rC ω)) P = 0 := by
    have hcomp : rM = (fun kc : K × C ↦ dec kc.1 kc.2) ∘ (fun ω ↦ (rK ω, rC ω)) := by
      ext ω
      exact (hdec ω.2 ω.1).symm
    rw [hcomp]
    exact condEntropyRVReal_comp_self (measurable_of_finite _)
      (hrK.aemeasurable.prodMk hrC.aemeasurable)
  have hProdLeft := condEntropyRVReal_prod_left hrM.aemeasurable hrK.aemeasurable
    hrC.aemeasurable (P := P)
  have hProdRight := condEntropyRVReal_prod_left hrK.aemeasurable hrM.aemeasurable
    hrC.aemeasurable (P := P)
  have hSwap : condEntropyRVReal (fun ω ↦ (rM ω, rK ω)) rC P =
      condEntropyRVReal (fun ω ↦ (rK ω, rM ω)) rC P := by
    have hfun : (fun ω ↦ (rM ω, rK ω)) =
        (MeasurableEquiv.prodComm : K × M ≃ᵐ M × K) ∘ (fun ω ↦ (rK ω, rM ω)) := rfl
    rw [hfun]
    exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm
      (hrK.aemeasurable.prodMk hrM.aemeasurable) hrC.aemeasurable
  have hNonneg : 0 ≤ condEntropyRVReal rK (fun ω ↦ (rM ω, rC ω)) P :=
    condEntropyRVReal_nonneg rK (fun ω ↦ (rM ω, rC ω)) P
  have hLeK : condEntropyRVReal rK rC P ≤ shannonEntropyRVReal rK P :=
    condEntropyRVReal_le_shannonEntropyRVReal hrK.aemeasurable hrC.aemeasurable
  linarith

/-- One-time pad over any finite group `G`: both left-multiplication and right-multiplication
with a uniform key in `G` achieve perfect secrecy for every plaintext distribution `pM`. -/
theorem hasPerfectSecrecy_groupOTP {G : Type*} [Group G] [Fintype G] (pM : PMF G) :
    HasPerfectSecrecy pM (PMF.uniformFintype G) (fun k m ↦ k * m) ∧
      HasPerfectSecrecy pM (PMF.uniformFintype G) (fun k m ↦ m * k) := by
  refine ⟨?_, ?_⟩ <;> rw [hasPerfectSecrecy_def]
  · exact hasPerfectSecrecy_of_uniformFintype_bijective pM (fun k m ↦ k * m) fun m _ ↦
      (Equiv.mulRight m).bijective
  · exact hasPerfectSecrecy_of_uniformFintype_bijective pM (fun k m ↦ m * k) fun m _ ↦
      (Equiv.mulLeft m).bijective

/-- One-time pad over any finite additive group `G`: both left-addition and right-addition with a
uniform key in `G` achieve perfect secrecy for every plaintext distribution `pM`. -/
theorem hasPerfectSecrecy_addGroupOTP {G : Type*} [AddGroup G] [Fintype G] (pM : PMF G) :
    HasPerfectSecrecy pM (PMF.uniformFintype G) (fun k m ↦ k + m) ∧
      HasPerfectSecrecy pM (PMF.uniformFintype G) (fun k m ↦ m + k) := by
  refine ⟨?_, ?_⟩ <;> rw [hasPerfectSecrecy_def]
  · exact hasPerfectSecrecy_of_uniformFintype_bijective pM (fun k m ↦ k + m) fun m _ ↦
      (Equiv.addRight m).bijective
  · exact hasPerfectSecrecy_of_uniformFintype_bijective pM (fun k m ↦ m + k) fun m _ ↦
      (Equiv.addLeft m).bijective

/-- Shannon's tight-key-length characterization: when `|M| = |K| = |C|`, `pM` has full support,
and `(enc, dec)` is decryptable, perfect secrecy holds if and only if `pK` is uniform on `K` and
for every message `m`, the key-to-ciphertext map `k ↦ enc k m` is bijective. -/
theorem hasPerfectSecrecy_iff_uniformKey_bijective_of_card_eq {M K C : Type*}
    [Fintype M] [Fintype K] [Nonempty K] [Fintype C]
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) (dec : K → C → M)
    (hMK : Fintype.card M = Fintype.card K) (hKC : Fintype.card K = Fintype.card C)
    (hsupp : ∀ m : M, pM m ≠ 0)
    (hdec : ∀ k : K, ∀ m : M, dec k (enc k m) = m) :
    HasPerfectSecrecy pM pK enc ↔
      pK = PMF.uniformFintype K ∧ ∀ m : M, Function.Bijective (fun k ↦ enc k m) := by
  classical
  refine ⟨fun hsec ↦ ?_, fun ⟨hk, hbij⟩ ↦ ?_⟩
  · -- Step 1: Decryptability makes each `enc k` bijective, giving full ciphertext support.
    have hMC : Fintype.card M = Fintype.card C := hMK.trans hKC
    have hEncM_bij : ∀ k : K, Function.Bijective (enc k) := fun k ↦
      (Fintype.bijective_iff_injective_and_card (enc k)).mpr
        ⟨fun m₁ m₂ hm ↦ by
          have := congrArg (dec k) hm
          rwa [hdec k m₁, hdec k m₂] at this, hMC⟩
    obtain ⟨k₀, hk₀⟩ := pK.support_nonempty
    have hk₀_ne : pK k₀ ≠ 0 := (pK.mem_support_iff k₀).mp hk₀
    have hc_pos : ∀ c : C, cipherPMF pM pK enc c ≠ 0 := fun c ↦ by
      obtain ⟨m₀, hm₀⟩ := (hEncM_bij k₀).surjective c
      have hle_j : pM m₀ * pK k₀ ≤ cipherJointPMF pM pK enc (m₀, c) := by
        rw [cipherJointPMF_apply]
        refine mul_le_mul_right ?_ (pM m₀)
        exact le_trans (by simp [hm₀])
          (le_tsum (fun k ↦ if enc k m₀ = c then pK k else 0) k₀)
      have hle_c : cipherJointPMF pM pK enc (m₀, c) ≤ cipherPMF pM pK enc c := by
        rw [cipherPMF_eq_tsum_cipherJointPMF]
        exact le_tsum (fun m ↦ cipherJointPMF pM pK enc (m, c)) m₀
      intro hc0
      exact mul_ne_zero (hsupp m₀) hk₀_ne (le_antisymm ((hle_j.trans hle_c).trans_eq hc0) zero_le)
    -- Step 2: Perfect secrecy and `|K| = |C|` force each key map `k ↦ enc k m` to be bijective.
    have hbij : ∀ m : M, Function.Bijective (fun k ↦ enc k m) := fun m ↦ by
      refine (Fintype.bijective_iff_surjective_and_card (fun k ↦ enc k m)).mpr ⟨fun c ↦ ?_, hKC⟩
      have hj : cipherJointPMF pM pK enc (m, c) ≠ 0 := by
        rw [(hasPerfectSecrecy_iff pM pK enc).mp hsec m (hsupp m) c]
        exact mul_ne_zero (hsupp m) (hc_pos c)
      rw [cipherJointPMF_apply, mul_ne_zero_iff] at hj
      by_contra hnone
      push Not at hnone
      apply hj.2
      refine tsum_eq_zero_iff.mpr fun k ↦ ?_
      simp [hnone k]
    -- Step 3: Latin-square bijectivity forces `pK` to be constant and hence uniform on `K`.
    have hpK_eq_cipher : ∀ k : K, ∀ m : M, pK k = cipherPMF pM pK enc (enc k m) := by
      intro k m
      have hmap := (hasPerfectSecrecy_def pM pK enc).mp hsec |>
        (_root_.InformationTheory.hasPerfectSecrecy_iff_map_eq pM pK enc).mp
      have hm_map := hmap m (hsupp m)
      have hsingle : (pK.map fun k' ↦ enc k' m) (enc k m) = pK k := by
        rw [PMF.map_apply, tsum_eq_single k]
        · simp
        · intro k' hk'
          simp [((hbij m).injective.ne hk').symm]
      rw [← hsingle, hm_map]
    obtain ⟨m₁, _⟩ := pM.support_nonempty
    have hpK_const : ∀ k₁ k₂ : K, pK k₁ = pK k₂ := fun k₁ k₂ ↦ by
      obtain ⟨m₂, hm₂⟩ := (hEncM_bij k₂).surjective (enc k₁ m₁)
      rw [hpK_eq_cipher k₁ m₁, hpK_eq_cipher k₂ m₂, hm₂]
    refine ⟨?_, hbij⟩
    obtain ⟨k_ref⟩ := ‹Nonempty K›
    have hsum : (Fintype.card K : ℝ≥0∞) * pK k_ref = 1 := by
      have hts := pK.tsum_coe
      rw [tsum_fintype] at hts
      have hconst_sum : ∑ k : K, pK k = ∑ _k : K, pK k_ref :=
        Finset.sum_congr rfl fun k _ ↦ hpK_const k k_ref
      rw [hconst_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hts
      exact hts
    have hval : pK k_ref = (Fintype.card K : ℝ≥0∞)⁻¹ := by
      have hK0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hKt : (Fintype.card K : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
      have := congrArg ((Fintype.card K : ℝ≥0∞)⁻¹ * ·) hsum
      rwa [← mul_assoc, ENNReal.inv_mul_cancel hK0 hKt, one_mul, mul_one] at this
    ext k
    rw [hpK_const k k_ref, hval, PMF.uniformFintype_apply]
  · rw [hk, hasPerfectSecrecy_def]
    exact hasPerfectSecrecy_of_uniformFintype_bijective pM enc fun m _ ↦ hbij m

end PerfectSecrecy

/-! ### Shamir `(t, n)` Threshold Secret Sharing -/

section ShamirSecretSharing

/-- In any finite field `F` with `n < Fintype.card F`, there exist `n` pairwise distinct nonzero
evaluation points `α : Fin n → F`. -/
theorem exists_shamirEvalPoints {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : n < Fintype.card F) :
    ∃ α : Fin n → F, Function.Injective α ∧ ∀ i, α i ≠ 0 := by
  classical
  have hcard : n ≤ (Finset.univ.erase (0 : F)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    omega
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq (by simp [hs_card])).symm
  refine ⟨fun i ↦ (e i).1, fun i j hij ↦ e.injective (Subtype.ext hij), fun i ↦ ?_⟩
  have hmem := hs_sub (e i).2
  exact (Finset.mem_erase.mp hmem).1

/-- Shamir's `(t, n)` share evaluation at participant `i : Fin n` for secret `s : F`, evaluation
points `α : Fin n → F`, and random polynomial coefficients `r : Fin (t - 1) → F`. -/
def shamirShare {F : Type*} [Semiring F] {n t : ℕ}
    (α : Fin n → F) (s : F) (r : Fin (t - 1) → F) (i : Fin n) : F :=
  s + ∑ j : Fin (t - 1), r j * (α i) ^ (j.1 + 1)

/-- Unapplied definitional unfolding of `shamirShare`. -/
lemma shamirShare_def {F : Type*} [Semiring F] {n t : ℕ}
    (α : Fin n → F) (s : F) (r : Fin (t - 1) → F) :
    shamirShare α s r = fun i ↦ s + ∑ j : Fin (t - 1), r j * (α i) ^ (j.1 + 1) := by
  ext i
  rw [shamirShare]

/-- Pointwise evaluation formula for `shamirShare`. -/
theorem shamirShare_apply {F : Type*} [Semiring F] {n t : ℕ}
    (α : Fin n → F) (s : F) (r : Fin (t - 1) → F) (i : Fin n) :
    shamirShare α s r i = s + ∑ j : Fin (t - 1), r j * (α i) ^ (j.1 + 1) := by
  rw [shamirShare]

/-- Additive homomorphism property of Shamir shares. -/
theorem shamirShare_add {F : Type*} [Semiring F] {n t : ℕ}
    (α : Fin n → F) (s₁ s₂ : F) (r₁ r₂ : Fin (t - 1) → F) :
    shamirShare α (s₁ + s₂) (r₁ + r₂) = shamirShare α s₁ r₁ + shamirShare α s₂ r₂ := by
  ext i
  simp only [shamirShare_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  abel

/-- Scalar linearity of Shamir shares. -/
theorem shamirShare_smul {F : Type*} [Semiring F] {n t : ℕ}
    (α : Fin n → F) (c s : F) (r : Fin (t - 1) → F) :
    shamirShare α (c * s) (c • r) = c • shamirShare α s r := by
  ext i
  simp only [shamirShare_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]

/-- Proactive share refreshing: adding a share of `0` with fresh randomness `r'` updates the
randomness polynomial from `r` to `r + r'` without altering the underlying secret `s`. -/
theorem shamirShare_refresh {F : Type*} [Semiring F] {n t : ℕ}
    (α : Fin n → F) (s : F) (r r' : Fin (t - 1) → F) :
    shamirShare α s r + shamirShare α 0 r' = shamirShare α s (r + r') := by
  rw [← shamirShare_add, add_zero]

/-- Lagrange interpolation coefficient at `0` for participant `i` within coalition `S`. -/
def shamirLagrangeCoeff {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (S : Finset (Fin n)) (i : Fin n) : F :=
  ∏ j ∈ S.erase i, (-α j) / (α i - α j)

/-- Definitional unfolding of `shamirLagrangeCoeff`. -/
lemma shamirLagrangeCoeff_def {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (S : Finset (Fin n)) (i : Fin n) :
    shamirLagrangeCoeff α S i = ∏ j ∈ S.erase i, (-α j) / (α i - α j) := by
  rw [shamirLagrangeCoeff]

/-- Secret reconstruction from coalition `S` via Lagrange interpolation at `0`. -/
def shamirReconstruct {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (S : Finset (Fin n)) (shares : Fin n → F) : F :=
  ∑ i ∈ S, shares i * shamirLagrangeCoeff α S i

/-- Definitional unfolding of `shamirReconstruct`. -/
lemma shamirReconstruct_def {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (S : Finset (Fin n)) (shares : Fin n → F) :
    shamirReconstruct α S shares = ∑ i ∈ S, shares i * shamirLagrangeCoeff α S i := by
  rw [shamirReconstruct]

/-- Reconstruction depends only on the shares belonging to coalition `S`. -/
theorem shamirReconstruct_congr {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (S : Finset (Fin n)) {shares₁ shares₂ : Fin n → F}
    (h : ∀ i ∈ S, shares₁ i = shares₂ i) :
    shamirReconstruct α S shares₁ = shamirReconstruct α S shares₂ := by
  rw [shamirReconstruct_def, shamirReconstruct_def]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h i hi]

private noncomputable def shamirPoly {F : Type*} [Semiring F] {t : ℕ}
    (s : F) (r : Fin (t - 1) → F) : Polynomial F :=
  Polynomial.C s + ∑ j : Fin (t - 1), Polynomial.C (r j) * Polynomial.X ^ (j.1 + 1)

private lemma shamirPoly_eval_eq_share {F : Type*} [Semiring F] {n t : ℕ}
    (α : Fin n → F) (s : F) (r : Fin (t - 1) → F) (i : Fin n) :
    (shamirPoly s r).eval (α i) = shamirShare α s r i := by
  simp [shamirPoly, shamirShare_apply, Polynomial.eval_finsetSum]

private lemma shamirPoly_eval_zero {F : Type*} [Semiring F] {t : ℕ}
    (s : F) (r : Fin (t - 1) → F) :
    (shamirPoly s r).eval 0 = s := by
  simp [shamirPoly, Polynomial.eval_finsetSum]

private lemma shamirPoly_degree_lt {F : Type*} [Semiring F] {t : ℕ} (ht : 1 ≤ t)
    (s : F) (r : Fin (t - 1) → F) :
    (shamirPoly s r).degree < (t : WithBot ℕ) := by
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr ht)
  · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe t)).mpr fun j _ ↦ ?_
    have hdeg_le : (Polynomial.C (r j) * Polynomial.X ^ (j.1 + 1)).degree ≤
        ((j.1 + 1 : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_mul_le _ _).trans ?_
      refine add_le_of_nonpos_of_le Polynomial.degree_C_le ?_
      exact Polynomial.degree_X_pow_le _
    refine lt_of_le_of_lt hdeg_le (WithBot.coe_lt_coe.mpr ?_)
    exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ j.2) (Nat.sub_add_cancel ht).le

private lemma eval_zero_lagrange_interpolate {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (S : Finset (Fin n)) (shares : Fin n → F) :
    (Lagrange.interpolate S α shares).eval 0 = shamirReconstruct α S shares := by
  rw [Lagrange.interpolate_eq_sum, Polynomial.eval_finsetSum, shamirReconstruct_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hprod : (∏ j ∈ S.erase i, (Polynomial.X - Polynomial.C (α j)).eval 0) =
      ∏ j ∈ S.erase i, (-α j) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp
  rw [hprod, shamirLagrangeCoeff_def, Finset.prod_div_distrib, div_mul_eq_mul_div, mul_div_assoc']

/-- Exact Shamir reconstruction: for `1 ≤ t`, injective evaluation points `α`, and any coalition
`S` of cardinality at least `t`, Lagrange interpolation at `0` recovers the secret `s` from the
shares on `S`. -/
theorem shamirReconstruct_eq {F : Type*} [Field F] {n t : ℕ} {α : Fin n → F}
    (ht : 1 ≤ t) (hα : Function.Injective α) {S : Finset (Fin n)} (hS : t ≤ S.card)
    (s : F) (r : Fin (t - 1) → F) :
    shamirReconstruct α S (shamirShare α s r) = s := by
  have hdeg : (shamirPoly s r).degree < (S.card : WithBot ℕ) :=
    (shamirPoly_degree_lt ht s r).trans_le (WithBot.coe_le_coe.mpr hS)
  have heq : shamirPoly s r = Lagrange.interpolate S α (shamirShare α s r) := by
    rw [Lagrange.eq_interpolate (s := S) (v := α) (f := shamirPoly s r) hα.injOn hdeg]
    exact Lagrange.interpolate_eq_of_values_eq_on _ _ fun i _ ↦ shamirPoly_eval_eq_share α s r i
  rw [← eval_zero_lagrange_interpolate, ← heq, shamirPoly_eval_zero]

private lemma map_uniformFintype_add_addMonoidHom_of_surjective {A B : Type*}
    [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]
    (c : B) {L : A →+ B} (hL : Function.Surjective L) :
    (PMF.uniformFintype A).map (fun a ↦ c + L a) = PMF.uniformFintype B := by
  classical
  -- Step 1: Split `A ≃ L.ker × B` via a right inverse `σ` of `L` to relate cardinalities.
  have hker_pos : 0 < Fintype.card L.ker :=
    Fintype.card_pos_iff.mpr ⟨⟨0, AddMonoidHom.mem_ker.mpr L.map_zero⟩⟩
  have hker_ne : (Fintype.card L.ker : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hker_pos.ne'
  have hker_top : (Fintype.card L.ker : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  let σ : B → A := Function.surjInv hL
  have hσ : ∀ b : B, L (σ b) = b := Function.surjInv_eq hL
  let eAB : L.ker × B ≃ A :=
    { toFun := fun p ↦ p.1.1 + σ p.2
      invFun := fun a ↦ (⟨a - σ (L a), by rw [AddMonoidHom.mem_ker, map_sub, hσ, sub_self]⟩, L a)
      left_inv := fun ⟨⟨z, hz⟩, b⟩ ↦ by
        have hz0 : L z = 0 := AddMonoidHom.mem_ker.mp hz
        ext
        · simp [map_add, hz0, hσ]
        · simp [map_add, hz0, hσ]
      right_inv := fun a ↦ sub_add_cancel a (σ (L a)) }
  have hcardA : Fintype.card A = Fintype.card L.ker * Fintype.card B := by
    rw [← Fintype.card_prod]
    exact (Fintype.card_congr eAB).symm
  -- Step 2: Show each affine fiber `{a | c + L a = y}` has cardinality `|L.ker|`.
  ext y
  have hfib_card : (Finset.univ.filter fun a : A ↦ y = c + L a).card = Fintype.card L.ker := by
    let a₀ : A := σ (y - c)
    have ha₀ : c + L a₀ = y := by simp [a₀, hσ]
    symm
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun z _ ↦ z.1 + a₀)
      (fun ⟨z, hz⟩ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hz0 : L z = 0 := AddMonoidHom.mem_ker.mp hz
        rw [map_add, hz0, zero_add, ha₀]⟩)
      (fun z₁ _ z₂ _ hEq ↦ Subtype.ext (add_right_cancel hEq))
      (fun a ha ↦ ?_)
    have ha_eq : c + L a = y := (Finset.mem_filter.mp ha).2.symm
    have hL_eq : L (a - a₀) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact add_left_cancel (ha_eq.trans ha₀.symm)
    exact ⟨⟨a - a₀, AddMonoidHom.mem_ker.mpr hL_eq⟩, Finset.mem_univ _, sub_add_cancel a a₀⟩
  rw [PMF.map_apply, tsum_fintype, ← Finset.sum_filter]
  have hsum : ∑ _a ∈ Finset.univ.filter (fun a : A ↦ y = c + L a),
      PMF.uniformFintype A _a =
      (Fintype.card L.ker : ℝ≥0∞) * (Fintype.card A : ℝ≥0∞)⁻¹ := by
    simp_rw [PMF.uniformFintype_apply]
    rw [Finset.sum_const, hfib_card, nsmul_eq_mul]
  rw [hsum, hcardA, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl hker_ne) (Or.inl hker_top), ← mul_assoc,
    ENNReal.mul_inv_cancel hker_ne hker_top, one_mul, PMF.uniformFintype_apply]

private lemma shamir_eval_map_surjective {F : Type*} [Field F] {n t : ℕ}
    {α : Fin n → F} (hα_inj : Function.Injective α) (hα_nz : ∀ i, α i ≠ 0)
    (U : Finset (Fin n)) (hU : U.card < t) (y : U → F) :
    ∃ r : Fin (t - 1) → F, ∀ i : U, ∑ j : Fin (t - 1), r j * (α i.1) ^ (j.1 + 1) = y i := by
  classical
  -- Step 1: Interpolate through `(0, 0)` and `(α i, y i)` on `Option U`.
  let nodes : Option U → F := fun o ↦ match o with
    | none => 0
    | some i => α i.1
  have hnodes : Function.Injective nodes := by
    intro o₁ o₂ ho
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some j => exact absurd ho.symm (hα_nz j.1)
    | some i =>
      cases o₂ with
      | none => exact absurd ho (hα_nz i.1)
      | some j =>
        congr 1
        exact Subtype.ext (hα_inj ho)
  let vals : Option U → F := fun o ↦ match o with
    | none => 0
    | some i => y i
  let P : Polynomial F := Lagrange.interpolate (Finset.univ : Finset (Option U)) nodes vals
  have hdeg : P.degree < (t : WithBot ℕ) := by
    have hlt := Lagrange.degree_interpolate_lt
      (s := (Finset.univ : Finset (Option U))) (v := nodes) (r := vals) hnodes.injOn
    have hcard : (Finset.univ : Finset (Option U)).card ≤ t := by
      simp only [Finset.card_univ, Fintype.card_option, Fintype.card_coe]
      omega
    exact lt_of_lt_of_le hlt (WithBot.coe_le_coe.mpr hcard)
  have hnatDeg : P.natDegree < t := by
    by_cases hP : P = 0
    · simp [hP]
      omega
    · exact (Polynomial.natDegree_lt_iff_degree_lt hP).mpr hdeg
  have hcoeff0 : P.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have h0 := Lagrange.eval_interpolate_at_node (s := Finset.univ) (v := nodes)
      (r := vals) hnodes.injOn (Finset.mem_univ none)
    simpa [P, nodes, vals] using h0
  -- Step 2: Read off the higher coefficients `r j = P.coeff (j + 1)` and match `y`.
  let r : Fin (t - 1) → F := fun j ↦ P.coeff (j.1 + 1)
  refine ⟨r, fun i ↦ ?_⟩
  have hP_sum : P = ∑ k ∈ Finset.range t, Polynomial.monomial k (P.coeff k) :=
    Polynomial.as_sum_range' P t hnatDeg
  have ht_pos : 0 < t := by omega
  have hP_split : P = ∑ j : Fin (t - 1), Polynomial.C (r j) * Polynomial.X ^ (j.1 + 1) := by
    rw [hP_sum, ← Finset.sum_range_add_sum_Ico _ ht_pos]
    have h0term : ∑ k ∈ Finset.range 1, Polynomial.monomial k (P.coeff k) = 0 := by
      simp [hcoeff0]
    rw [h0term, zero_add]
    have hbij : Finset.Ico 1 t = (Finset.univ : Finset (Fin (t - 1))).image (fun j ↦ j.1 + 1) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hk1, hkt⟩ ↦ ⟨⟨k - 1, Nat.sub_lt_sub_right hk1 hkt⟩, Nat.sub_add_cancel hk1⟩,
        fun ⟨j, hj⟩ ↦ ⟨hj ▸ Nat.le_add_left 1 j.1,
          hj ▸ (Nat.succ_lt_succ j.2).trans_le (Nat.sub_add_cancel ht_pos).le⟩⟩
    rw [hbij, Finset.sum_image]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.C_mul_X_pow_eq_monomial]
    · intro j₁ _ j₂ _ hEq
      exact Fin.ext (Nat.succ.inj hEq)
  have heval := Lagrange.eval_interpolate_at_node (s := Finset.univ) (v := nodes)
    (r := vals) hnodes.injOn (Finset.mem_univ (some i))
  change P.eval (α i.1) = y i at heval
  rw [← heval]
  conv_rhs => rw [hP_split, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Uniform `< t`-share marginals: for any coalition `U` with `U.card < t` and any fixed secret
`s : F`, pushing the uniform randomness `Fin (t - 1) → F` forward along the restricted Shamir
share map yields the uniform distribution on `U → F`. -/
theorem shamirShare_restrict_uniform {F : Type*} [Field F] [Fintype F] {n t : ℕ}
    {α : Fin n → F} (hα_inj : Function.Injective α) (hα_nz : ∀ i, α i ≠ 0)
    (U : Finset (Fin n)) (hU : U.card < t) (s : F) :
    (PMF.uniformFintype (Fin (t - 1) → F)).map (fun r (i : U) ↦ shamirShare α s r i) =
      PMF.uniformFintype (U → F) := by
  let L : (Fin (t - 1) → F) →+ (U → F) :=
    { toFun := fun r i ↦ ∑ j : Fin (t - 1), r j * (α i.1) ^ (j.1 + 1)
      map_zero' := by ext i; simp
      map_add' := fun r₁ r₂ ↦ by
        ext i
        simp [add_mul, Finset.sum_add_distrib] }
  have hL : Function.Surjective L := fun y ↦ by
    obtain ⟨r, hr⟩ := shamir_eval_map_surjective hα_inj hα_nz U hU y
    exact ⟨r, funext hr⟩
  have hfun : (fun r (i : U) ↦ shamirShare α s r i) = fun r ↦ (fun _ : U ↦ s) + L r := by
    ext r i
    simp [L, shamirShare_apply]
  rw [hfun]
  exact map_uniformFintype_add_addMonoidHom_of_surjective (fun _ : U ↦ s) hL

/-- Perfect `< t`-coalition secrecy of Shamir secret sharing: for any coalition `U` of size
`< t` and any prior secret distribution `pS : PMF F`, the coalition's shares satisfy
`HasPerfectSecrecy`. -/
theorem shamirShare_hasPerfectSecrecy {F : Type*} [Field F] [Fintype F] {n t : ℕ}
    {α : Fin n → F} (hα_inj : Function.Injective α) (hα_nz : ∀ i, α i ≠ 0)
    (U : Finset (Fin n)) (hU : U.card < t) (pS : PMF F) :
    HasPerfectSecrecy pS (PMF.uniformFintype (Fin (t - 1) → F))
      (fun r s (i : U) ↦ shamirShare α s r i) := by
  rw [hasPerfectSecrecy_iff_likelihood_const]
  intro s₁ s₂ _ _
  rw [shamirShare_restrict_uniform hα_inj hα_nz U hU s₁,
    shamirShare_restrict_uniform hα_inj hα_nz U hU s₂]

/-- Impossibility of perfect secrecy for any coalition `S` of size at least `t`, whenever `pS`
supports at least two distinct secrets. -/
theorem shamirShare_not_hasPerfectSecrecy_of_card_ge {F : Type*} [Field F] {n t : ℕ}
    {α : Fin n → F} (ht : 1 ≤ t) (hα_inj : Function.Injective α)
    (S : Finset (Fin n)) (hS : t ≤ S.card)
    {pS : PMF F} (hs : ∃ s₁ s₂ : F, s₁ ≠ s₂ ∧ pS s₁ ≠ 0 ∧ pS s₂ ≠ 0)
    (pR : PMF (Fin (t - 1) → F)) :
    ¬ HasPerfectSecrecy pS pR (fun r s (i : S) ↦ shamirShare α s r i) := by
  classical
  intro hsec
  obtain ⟨s₁, s₂, hs_ne, hs₁, hs₂⟩ := hs
  obtain ⟨r₀, hr₀⟩ := pR.support_nonempty
  have hr₀_ne : pR r₀ ≠ 0 := (pR.mem_support_iff r₀).mp hr₀
  let enc : (Fin (t - 1) → F) → F → (S → F) := fun r s i ↦ shamirShare α s r i
  let c : S → F := enc r₀ s₁
  have hmap : pR.map (fun r ↦ enc r s₁) = pR.map (fun r ↦ enc r s₂) :=
    (hasPerfectSecrecy_iff_likelihood_const pS pR enc).mp hsec s₁ s₂ hs₁ hs₂
  have hc₁ : (pR.map (fun r ↦ enc r s₁)) c ≠ 0 := by
    intro h0
    have hle : pR r₀ ≤ (pR.map (fun r ↦ enc r s₁)) c := by
      rw [PMF.map_apply]
      exact (le_tsum _ r₀).trans' (by simp [c])
    exact hr₀_ne (le_antisymm (hle.trans_eq h0) zero_le)
  have hc₂ : (pR.map (fun r ↦ enc r s₂)) c ≠ 0 := by rwa [← hmap]
  rw [PMF.map_apply] at hc₂
  have hex : ∃ r₁ : Fin (t - 1) → F, c = enc r₁ s₂ := by
    by_contra hnone
    push Not at hnone
    apply hc₂
    refine tsum_eq_zero_iff.mpr fun r ↦ ?_
    simp [hnone r]
  obtain ⟨r₁, hr₁⟩ := hex
  have hcongr : ∀ i ∈ S, shamirShare α s₁ r₀ i = shamirShare α s₂ r₁ i := fun i hi ↦ by
    have := congrFun hr₁ ⟨i, hi⟩
    simpa [c, enc] using this
  have hrec := shamirReconstruct_congr α S hcongr
  rw [shamirReconstruct_eq ht hα_inj hS s₁ r₀,
    shamirReconstruct_eq ht hα_inj hS s₂ r₁] at hrec
  exact hs_ne hrec

/-- Complete threshold theorem for Shamir `(t, n)` secret sharing over any finite field `F` with
`q > n`: there exist injective nonzero evaluation points `α : Fin n → F` admitting exact
`t`-reconstruction, uniform `< t`-share marginals, and perfect `< t`-privacy for all `pS`. -/
theorem shamirThresholdScheme_perfectPrivacy_reconstruct {F : Type*} [Field F] [Fintype F]
    {t n : ℕ} (ht : 1 ≤ t) (_htn : t ≤ n) (hnF : n < Fintype.card F) :
    ∃ α : Fin n → F, Function.Injective α ∧ (∀ i, α i ≠ 0) ∧
      (∀ (S : Finset (Fin n)), t ≤ S.card → ∀ (s : F) (r : Fin (t - 1) → F),
        shamirReconstruct α S (shamirShare α s r) = s) ∧
      (∀ (U : Finset (Fin n)), U.card < t → ∀ (s : F),
        (PMF.uniformFintype (Fin (t - 1) → F)).map (fun r (i : U) ↦ shamirShare α s r i) =
          PMF.uniformFintype (U → F)) ∧
      (∀ (U : Finset (Fin n)), U.card < t → ∀ (pS : PMF F),
        HasPerfectSecrecy pS (PMF.uniformFintype (Fin (t - 1) → F))
          (fun r s (i : U) ↦ shamirShare α s r i)) := by
  obtain ⟨α, hα_inj, hα_nz⟩ := exists_shamirEvalPoints hnF
  exact ⟨α, hα_inj, hα_nz,
    fun S hS s r ↦ shamirReconstruct_eq ht hα_inj hS s r,
    fun U hU s ↦ shamirShare_restrict_uniform hα_inj hα_nz U hU s,
    fun U hU pS ↦ shamirShare_hasPerfectSecrecy hα_inj hα_nz U hU pS⟩

end ShamirSecretSharing

/-! ### 2-Universal Hash Families and the Leftover Hash Lemma -/

section UniversalHashAndLeftoverHash

/-- Carter–Wegman affine hash family `(a, b) ↦ (x ↦ a * x + b)` over any finite field `F`
is 2-universal (`PaperLib.InformationTheory.IsUniversalHashFamily`). -/
theorem isUniversalHashFamily_affineField {F : Type*} [Field F] [Fintype F] :
    IsUniversalHashFamily (fun (ab : F × F) (x : F) ↦ ab.1 * x + ab.2) := by
  have hfun : (fun (ab : F × F) (x : F) ↦ ab.1 * x + ab.2) =
      addHomAffineHash (AddMonoidHom.id F) := by
    ext ab x
    simp [addHomAffineHash_apply]
  rw [hfun]
  exact isUniversalHashFamily_addHomAffineHash (π := AddMonoidHom.id F) Function.surjective_id

/-- Affine inner-product hash family `(a, b) ↦ (x ↦ (∑ i, a i * x i) + b)` from `F ^ d` to `F`
over any finite field `F` is 2-universal (`PaperLib.InformationTheory.IsUniversalHashFamily`). -/
theorem isUniversalHashFamily_innerProd {F : Type*} [Field F] [Fintype F] (d : ℕ) :
    IsUniversalHashFamily
      (fun (ab : (Fin d → F) × F) (x : Fin d → F) ↦ (∑ i : Fin d, ab.1 i * x i) + ab.2) := by
  classical
  rw [isUniversalHashFamily_iff]
  intro x y hxy
  -- Step 1: Pick a coordinate `i₀` where `x` and `y` differ, and inject colliding seeds into `F^d`.
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
  have hdiff_ne : x i₀ - y i₀ ≠ 0 := sub_ne_zero.mpr hi₀
  let coll : Finset ((Fin d → F) × F) :=
    Finset.univ.filter fun ab ↦
      (∑ i : Fin d, ab.1 i * x i) + ab.2 = (∑ i : Fin d, ab.1 i * y i) + ab.2
  let proj : ((Fin d → F) × F) → (Fin d → F) := fun ab ↦ Function.update ab.1 i₀ ab.2
  -- Step 2: On colliding seeds, `a i₀` is uniquely determined by the remaining coordinates.
  have hinj : Set.InjOn proj (coll : Set ((Fin d → F) × F)) := by
    intro ab₁ hab₁ ab₂ hab₂ hEq
    have h1 : (∑ i : Fin d, ab₁.1 i * x i) + ab₁.2 =
        (∑ i : Fin d, ab₁.1 i * y i) + ab₁.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hab₁)).2
    have h2 : (∑ i : Fin d, ab₂.1 i * x i) + ab₂.2 =
        (∑ i : Fin d, ab₂.1 i * y i) + ab₂.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hab₂)).2
    have hb : ab₁.2 = ab₂.2 := by
      have := congrFun hEq i₀
      simpa [proj] using this
    have ha_ne : ∀ i : Fin d, i ≠ i₀ → ab₁.1 i = ab₂.1 i := fun i hi ↦ by
      have := congrFun hEq i
      simpa [proj, Function.update_of_ne hi] using this
    have hzero : ∀ ab : (Fin d → F) × F,
        (∑ i : Fin d, ab.1 i * x i) + ab.2 = (∑ i : Fin d, ab.1 i * y i) + ab.2 →
        ab.1 i₀ * (x i₀ - y i₀) +
          ∑ i ∈ Finset.univ.erase i₀, ab.1 i * (x i - y i) = 0 := fun ab hab ↦ by
      have hsub : ∑ i : Fin d, ab.1 i * (x i - y i) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
        exact add_right_cancel hab
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ab.1 i * (x i - y i))
        (Finset.mem_univ i₀)] at hsub
      exact hsub
    have hsum1 := hzero ab₁ h1
    have hsum2 := hzero ab₂ h2
    have htail : ∑ i ∈ Finset.univ.erase i₀, ab₁.1 i * (x i - y i) =
        ∑ i ∈ Finset.univ.erase i₀, ab₂.1 i * (x i - y i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [ha_ne i (Finset.mem_erase.mp hi).1]
    have ha_i0 : ab₁.1 i₀ = ab₂.1 i₀ := by
      apply mul_right_cancel₀ hdiff_ne
      calc
        ab₁.1 i₀ * (x i₀ - y i₀)
            = -(∑ i ∈ Finset.univ.erase i₀, ab₁.1 i * (x i - y i)) :=
              eq_neg_of_add_eq_zero_left hsum1
        _ = -(∑ i ∈ Finset.univ.erase i₀, ab₂.1 i * (x i - y i)) := by rw [htail]
        _ = ab₂.1 i₀ * (x i₀ - y i₀) := (eq_neg_of_add_eq_zero_left hsum2).symm
    ext i
    · by_cases hi : i = i₀
      · subst hi; exact ha_i0
      · exact ha_ne i hi
    · exact hb
  -- Step 3: Conclude `coll.card * |F| ≤ |F^d × F|`.
  have hcard_le : coll.card ≤ (Finset.univ : Finset (Fin d → F)).card :=
    Finset.card_le_card_of_injOn proj (fun _ _ ↦ Finset.mem_univ _) hinj
  rw [Finset.card_univ] at hcard_le
  change coll.card * Fintype.card F ≤ Fintype.card ((Fin d → F) × F)
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul_right (Fintype.card F) hcard_le

/-- Base-2 Rényi entropy of order `2` (in bits): $H_2(p) = -\log_2(\sum_u p(u)^2)$. -/
def renyiTwoEntropyBits {U : Type*} [Fintype U] (p : PMF U) : ℝ :=
  -Real.log (pmfCollisionProb p) / Real.log 2

/-- Definitional unfolding of `renyiTwoEntropyBits`. -/
lemma renyiTwoEntropyBits_def {U : Type*} [Fintype U] (p : PMF U) :
    renyiTwoEntropyBits p = -Real.log (pmfCollisionProb p) / Real.log 2 := by
  rw [renyiTwoEntropyBits]

/-- Collision probability of any probability mass function on a finite type is strictly positive. -/
theorem pmfCollisionProb_pos {U : Type*} [Fintype U] (p : PMF U) :
    0 < pmfCollisionProb p := by
  obtain ⟨u, hu⟩ := p.support_nonempty
  have hpu : 0 < (p u).toReal := ENNReal.toReal_pos ((p.mem_support_iff u).mp hu) (p.apply_ne_top u)
  rw [pmfCollisionProb_def]
  exact (sq_pos_of_pos hpu).trans_le
    (Finset.single_le_sum (f := fun x ↦ (p x).toReal ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ u))

/-- Base-2 Rényi-2 entropy of any probability mass function on a finite type is nonnegative. -/
theorem renyiTwoEntropyBits_nonneg {U : Type*} [Fintype U] (p : PMF U) :
    0 ≤ renyiTwoEntropyBits p := by
  rw [renyiTwoEntropyBits_def, div_nonneg_iff]
  left
  refine ⟨neg_nonneg.mpr (Real.log_nonpos (pmfCollisionProb_pos p).le (pmfCollisionProb_le_one p)),
    (Real.log_pos (by norm_num)).le⟩

/-- Bridge between `renyiTwoEntropyBits` (in bits) and `InformationTheory.pmfRenyiEntropy 2`
(in nats). -/
theorem renyiTwoEntropyBits_eq_pmfRenyiEntropy_two {U : Type*} [Fintype U] (p : PMF U) :
    ENNReal.ofReal (Real.log 2 * renyiTwoEntropyBits p) =
      pmfRenyiEntropy 2 p := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [renyiTwoEntropyBits_def, mul_div_cancel₀ _ hlog2]
  rw [pmfRenyiEntropy_fintype (by norm_num) (by norm_num) (by norm_num)]
  congr 1
  simp only [ENNReal.toReal_ofNat, pmfCollisionProb_def]
  have hpow : ∑ x : U, (p x).toReal ^ (2 : ℝ) = ∑ x : U, (p x).toReal ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    norm_cast
  rw [hpow]
  ring

/-- Exponential identity expressing collision probability in terms of `renyiTwoEntropyBits`:
`pmfCollisionProb p = 2 ^ (-renyiTwoEntropyBits p)`. -/
theorem pmfCollisionProb_eq_two_rpow_neg_renyiTwoBits {U : Type*} [Fintype U] (p : PMF U) :
    pmfCollisionProb p = (2 : ℝ) ^ (-renyiTwoEntropyBits p) := by
  have hneg : -renyiTwoEntropyBits p = Real.logb 2 (pmfCollisionProb p) := by
    rw [renyiTwoEntropyBits_def, ← Real.log_div_log]
    ring
  rw [hneg, Real.rpow_logb (by norm_num) (by norm_num) (pmfCollisionProb_pos p)]

/-- Min-entropy never exceeds Rényi-2 entropy: `pmfMinEntropyBits p ≤ renyiTwoEntropyBits p`. -/
theorem pmfMinEntropyBits_le_renyiTwoEntropyBits {U : Type*} [Fintype U] [Nonempty U]
    (p : PMF U) :
    pmfMinEntropyBits p ≤ renyiTwoEntropyBits p := by
  have hle : (2 : ℝ) ^ (-renyiTwoEntropyBits p) ≤ (2 : ℝ) ^ (-pmfMinEntropyBits p) := by
    rw [← pmfCollisionProb_eq_two_rpow_neg_renyiTwoBits p]
    exact pmfCollisionProb_le_two_rpow_neg_minEntropy p
  have hneg : -renyiTwoEntropyBits p ≤ -pmfMinEntropyBits p :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hle
  linarith

/-- Rényi-2 entropy of `PMF.uniformFintype U` equals `Real.logb 2 (Fintype.card U)`. -/
@[simp, grind =]
theorem renyiTwoEntropyBits_uniformFintype {U : Type*} [Fintype U] [Nonempty U] :
    renyiTwoEntropyBits (PMF.uniformFintype U) = Real.logb 2 (Fintype.card U) := by
  rw [renyiTwoEntropyBits_def, pmfCollisionProb_uniformFintype, ← Real.log_div_log,
    Real.log_inv, neg_neg]

/-- Rényi-2 entropy on `U` is at most `Real.logb 2 (Fintype.card U)`. -/
theorem renyiTwoEntropyBits_le_logb_card {U : Type*} [Fintype U] [Nonempty U] (p : PMF U) :
    renyiTwoEntropyBits p ≤ Real.logb 2 (Fintype.card U) := by
  have hpos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (Fintype.card U : ℝ)⁻¹ ≤ Real.log (pmfCollisionProb p) :=
    Real.log_le_log (inv_pos.mpr hpos) (inv_card_le_pmfCollisionProb p)
  rw [renyiTwoEntropyBits_def, ← Real.log_div_log]
  rw [Real.log_inv] at hlog
  exact div_le_div_of_nonneg_right (by linarith) hlog2.le

private lemma uniformFintype_prod_eq_uniform {V S : Type*} [Fintype V] [Nonempty V]
    [Fintype S] [Nonempty S] :
    (PMF.uniformFintype V).prod (PMF.uniformFintype S) = PMF.uniformFintype (V × S) := by
  ext ⟨v, s⟩
  simp only [PMF.prod_apply, PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm]

/-- **Leftover Hash Lemma (collision probability and Rényi-2 entropy $L^1$/TV forms)**: for any
2-universal hash family `H : S → U → V` and source `p : PMF U`, the joint output-seed law
`(H_S(X), S)` satisfies both the sharp $L^1$ bound `√((|V| - 1) * ∑ p(u)²)` and the Rényi-2
statistical-distance bound `(1 / 2) * √(|V| * 2 ^ (-H₂(p)))`. -/
theorem leftoverHashLemma_collision_l1Security {U S V : Type*}
    [Fintype U] [Fintype S] [Nonempty S] [Fintype V] [Nonempty V]
    {H : S → U → V} (hH : IsUniversalHashFamily H) (p : PMF U) :
    (∑ z : V × S,
        |(extractorJointPMF (hashExtractor H) p z).toReal -
          (((PMF.uniformFintype V).prod (PMF.uniformFintype S)) z).toReal|) ≤
      Real.sqrt (((Fintype.card V : ℝ) - 1) * pmfCollisionProb p) ∧
    Computability.statisticalDistance (extractorJointPMF (hashExtractor H) p)
        ((PMF.uniformFintype V).prod (PMF.uniformFintype S)) ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card V : ℝ) * (2 : ℝ) ^ (-renyiTwoEntropyBits p)) := by
  have hS_ne : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hV_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcoll := pmfCollisionProb_extractorJointPMF_hashExtractor_le hH p
  have hSV_nonneg : (0 : ℝ) ≤ (Fintype.card (V × S) : ℝ) := Nat.cast_nonneg _
  have hinside : (Fintype.card (V × S) : ℝ) *
      pmfCollisionProb (extractorJointPMF (hashExtractor H) p) - 1 ≤
      ((Fintype.card V : ℝ) - 1) * pmfCollisionProb p := by
    calc
      (Fintype.card (V × S) : ℝ) *
          pmfCollisionProb (extractorJointPMF (hashExtractor H) p) - 1
          ≤ (Fintype.card (V × S) : ℝ) *
              ((1 + ((Fintype.card V : ℝ) - 1) * pmfCollisionProb p) /
                ((Fintype.card S : ℝ) * (Fintype.card V : ℝ))) - 1 := by
            linarith [mul_le_mul_of_nonneg_left hcoll hSV_nonneg]
      _ = ((Fintype.card V : ℝ) - 1) * pmfCollisionProb p := by
            rw [Fintype.card_prod, Nat.cast_mul]
            field_simp
            ring
  have hstat_coll :
      Computability.statisticalDistance (extractorJointPMF (hashExtractor H) p)
          ((PMF.uniformFintype V).prod (PMF.uniformFintype S)) ≤
        (1 / 2 : ℝ) * Real.sqrt (((Fintype.card V : ℝ) - 1) * pmfCollisionProb p) := by
    rw [uniformFintype_prod_eq_uniform]
    refine (statisticalDistance_uniformFintype_le_half_sqrt _).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinside) (by norm_num)
  refine ⟨?_, ?_⟩
  · have hl1 : (∑ z : V × S,
        |(extractorJointPMF (hashExtractor H) p z).toReal -
          (((PMF.uniformFintype V).prod (PMF.uniformFintype S)) z).toReal|) =
        2 * Computability.statisticalDistance (extractorJointPMF (hashExtractor H) p)
          ((PMF.uniformFintype V).prod (PMF.uniformFintype S)) := by
      rw [Computability.statisticalDistance_def]; ring
    linarith
  · refine hstat_coll.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
    rw [← pmfCollisionProb_eq_two_rpow_neg_renyiTwoBits p]
    nlinarith [pmfCollisionProb_nonneg p]

/-- **Leftover Hash Lemma (min-entropy form)**: for any 2-universal hash family `H : S → U → V`
and source `p : PMF U`, the statistical distance from `(H_S(X), S)` to uniform on `V × S` is at
most `(1 / 2) * √(|V| * 2 ^ (-pmfMinEntropyBits p))`. -/
theorem leftoverHashLemma_minEntropy_l1Security {U S V : Type*}
    [Fintype U] [Nonempty U] [Fintype S] [Nonempty S] [Fintype V] [Nonempty V]
    {H : S → U → V} (hH : IsUniversalHashFamily H) (p : PMF U) :
    Computability.statisticalDistance (extractorJointPMF (hashExtractor H) p)
        ((PMF.uniformFintype V).prod (PMF.uniformFintype S)) ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card V : ℝ) * (2 : ℝ) ^ (-pmfMinEntropyBits p)) :=
  hH.statisticalDistance_hashExtractor_le p

end UniversalHashAndLeftoverHash

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

-- Concrete non-vacuity and sharpness witnesses for Shannon perfect secrecy, Shamir threshold
-- secret sharing, and 2-universal hashing over `ZMod 3`, `ZMod 5`, `Fin 2`, `Fin 3`, and `Unit`.
example :
    (∀ pM : PMF (ZMod 3),
      HasPerfectSecrecy pM (PMF.uniformFintype (ZMod 3)) (fun k m ↦ k + m)) ∧
    (∀ (pK : PMF (Fin 2)) (enc : Fin 2 → Fin 3 → Fin 3) (dec : Fin 2 → Fin 3 → Fin 3),
      (∀ k m, dec k (enc k m) = m) →
        ¬ HasPerfectSecrecy (PMF.uniformFintype (Fin 3)) pK enc) ∧
    (let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
     let α : Fin 3 → ZMod 5 := ![1, 2, 3]
     (∀ (s : ZMod 5) (r : Fin (2 - 1) → ZMod 5),
       shamirReconstruct α ({0, 1} : Finset (Fin 3)) (shamirShare α s r) = s) ∧
     (∀ pS : PMF (ZMod 5),
       HasPerfectSecrecy pS (PMF.uniformFintype (Fin (2 - 1) → ZMod 5))
         (fun r s (i : ({0} : Finset (Fin 3))) ↦ shamirShare α s r i)) ∧
     ¬ HasPerfectSecrecy (PMF.uniformFintype (ZMod 5))
         (PMF.uniformFintype (Fin (2 - 1) → ZMod 5))
         (fun r s (i : ({0, 1} : Finset (Fin 3))) ↦ shamirShare α s r i)) ∧
    (let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
     IsUniversalHashFamily
       (fun (ab : ZMod 5 × ZMod 5) (x : ZMod 5) ↦ ab.1 * x + ab.2)) ∧
    ¬ IsUniversalHashFamily (fun (_ : Unit) (_ : Fin 2) ↦ (0 : Fin 2)) := by
  refine ⟨fun pM ↦ (hasPerfectSecrecy_addGroupOTP pM).1, ?_, ?_, ?_, ?_⟩
  · intro pK enc dec hdec hsec
    have hcard := (shannonPerfectSecrecy_keyCard_ge_msgCard (PMF.uniformFintype (Fin 3)) pK enc dec
      (fun m ↦ by simp [PMF.uniformFintype_apply]) hdec hsec).1
    simp at hcard
  · let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let α : Fin 3 → ZMod 5 := ![1, 2, 3]
    have hα_inj : Function.Injective α := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hij (by dsimp only [α]; decide)
    have hα_nz : ∀ i : Fin 3, α i ≠ 0 := by
      intro i
      fin_cases i <;> decide
    have hcard01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have hcard0 : ({0} : Finset (Fin 3)).card = 1 := by decide
    refine ⟨fun s r ↦ shamirReconstruct_eq (by decide) hα_inj (by omega) s r,
      fun pS ↦ shamirShare_hasPerfectSecrecy hα_inj hα_nz ({0} : Finset (Fin 3)) (by omega) pS,
      ?_⟩
    refine shamirShare_not_hasPerfectSecrecy_of_card_ge (by decide) hα_inj ({0, 1} : Finset (Fin 3))
      (by omega) ?_ (PMF.uniformFintype (Fin (2 - 1) → ZMod 5))
    exact ⟨0, 1, by decide,
      by simp [PMF.uniformFintype_apply], by simp [PMF.uniformFintype_apply]⟩
  · let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact isUniversalHashFamily_affineField (F := ZMod 5)
  · rw [isUniversalHashFamily_iff]
    intro hH
    have h := hH 0 1 (by decide)
    simp at h

end Witnesses

end PaperLib.InformationTheory.Cryptography

end
