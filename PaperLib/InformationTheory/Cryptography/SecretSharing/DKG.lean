/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Crypto.Protocols.MPC.Broadcast
public import PaperLib.InformationTheory.Cryptography.SecretSharing.Feldman
public import PaperLib.InformationTheory.Cryptography.SecretSharing.Pedersen

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform

/-!
# Distributed Key Generation: Joint-Feldman Bias and the GJKR `New-DKG` Protocol

This module formalizes discrete-logarithm distributed key generation (DKG) for `n` parties with
threshold `t`, over an arbitrary field `F` and `F`-module `G` (a cyclic group written additively,
so `a • g` stands for `g^a`), following Gennaro, Jarecki, Krawczyk and Rabin (GJKR).

**Part 1 (Joint-Feldman, GJKR §3).** In Pedersen's Joint-Feldman DKG every dealer `i` publishes
`A_{i,0} = z_i • g` and the key is `y = ∑_{i ∈ QUAL} A_{i,0}`. A *rushing* corrupted dealer that
sees the honest sum `Y` before deciding whether to get itself disqualified obtains the key
`rushingKey g P Y z`. For every predicate `P` of density `p` on `G`, it forces `P` with probability
exactly `2p - p²`, a bias of `p (1 - p) > 0` for every non-trivial `P`; the key is not uniform.

**Part 2 (`New-DKG`, GJKR §4).** Phase 1 runs `n` parallel Pedersen VSS dealings, fixing `QUAL`
over the broadcast channel; Phase 2 extracts `y` through Feldman commitments
`A_{i,k} = a_{i,k} • g`, with an honest-majority (`2t < n`) public reconstruction of any cheating
qualified dealer's polynomial. We prove correctness, cheat-recovery uniqueness, exact uniformity of
the joint secret and public key against every rushing Phase-1 adversary, and zero-error
simulatability of the adversary's view from the public key alone.

## Main definitions

* `jointPublicKey`, `rushingKey`, `rushingBiasKeyDist`, `density`: Joint-Feldman key and the
  rushing-adversary key distribution.
* `honestSet`, `qualOfComplaints`: honest parties and the qualified set computed from broadcast
  complaint vectors.
* `jointSecret`, `jointShare`, `aggCommit`, `newDKGPublicKey`: aggregated secret, shares,
  Feldman commitments and public key of `New-DKG`.
* `recoveryPoly`, `recoveredCommit`: Phase-2 public reconstruction of a cheating dealer.
* `dealerView`, `Coins`, `Phase1Outcome`, `Phase1View`, `Adversary`, `phase1View`,
  `dealerSecret`, `dealerTail`, `phase2Commit`, `KeepsHonest`, `jointSecretDist`,
  `publicKeyDist`: probabilistic model of `New-DKG` against a rushing Phase-1 adversary.
* `AdvView`, `realViewKeyDist`, `simPhase2Commit`, `simViewDist`: the real (view, key) law and
  the GJKR simulator.

## Main results

* `honestSum_uniform`, `rushingBias_prob_eq`, `rushingBias_sub_uniform`,
  `rushingBias_gt_uniform`, `rushingBiasKeyDist_ne_uniform`, `rushingBias_balanced`,
  `rushingBias_balanced_odd`: the exact Joint-Feldman rushing bias.
* `qual_authorized`, `honest_mem_qualOfComplaints`, `broadcast_qual_agree`: `QUAL` contains every
  honest dealer, is authorized under `2t < n`, and is agreed upon by all parties.
* `newDKG_verifyShare_honest`, `newDKG_reconstruct_eq_jointSecret`,
  `newDKG_publicKey_eq_jointSecret_smul`: correctness of `New-DKG`.
* `newDKG_phase2_recovery_unique`, `newDKG_phase2_recovery_verifiable`: Phase-2 cheat recovery.
* `newDKG_jointSecret_uniform`, `newDKG_publicKey_uniform`,
  `newDKG_publicKey_uniform_of_ne_zero`: the joint secret and public key are exactly uniform
  against every (randomized, unbounded, rushing) Phase-1 adversary.
* `newDKG_realViewKeyDist_eq_simulated`, `realViewKeyDist_map_snd`,
  `newDKG_viewDist_eq_simDist`: the real (view, key) law equals "draw `y ← U(G)`, run the GJKR
  simulator on `y`", with zero statistical error.

## Scope and modeling boundaries

* **Rushing attack (Part 1)**: the disqualification mechanism is abstracted: the corrupted dealer
  either stays in `QUAL` (key `Y + z • g`) or leaves it (key `Y`), after seeing the honest sum
  `Y ← U(G)` (the exact law of an honest sum, `honestSum_uniform`); its own contribution `z` is
  committed before `Y` is seen.
* **Phase-1 adversary (Part 2)**: a `New-DKG` adversary is a randomized map from the entire
  honest Phase-1 view (all honest Pedersen commitments and the shares sent to `I`) to
  `Phase1Outcome`: `QUAL` and the corrupted dealers' polynomials. Complaint resolution is
  abstracted by `KeepsHonest` (justified by `honest_mem_qualOfComplaints`), and the corrupted
  dealers' Phase-2 commitments are the ones forced by honest-majority recovery
  (`newDKG_phase2_recovery_unique`); adversarial Phase-2 messages and the later use of the key are
  not modeled. The uniformity and simulation theorems need only `|I| ≤ t` (not `2t < n`).
* **Explicit dealings**: `Pedersen.viewDist` and `Pedersen.interpPoly` are opaque outside their
  module, so `uniform_map_dealerView_eq` restates Pedersen's hiding theorem for the explicit map
  `dealerView`, and `recoveryPoly` restates the Lagrange interpolant (agreeing with
  `Pedersen.interpPoly` on `t + 1` points).

## References

* R. Gennaro, S. Jarecki, H. Krawczyk, and T. Rabin, *Secure Distributed Key Generation for
  Discrete-Log Based Cryptosystems*, EUROCRYPT '99, LNCS 1592 (1999), pp. 295–310,
  doi:10.1007/3-540-48910-X_21; full version J. Cryptology 20(1) (2007), pp. 51–83,
  doi:10.1007/s00145-006-0347-3.
* T. P. Pedersen, *A Threshold Cryptosystem without a Trusted Party*, EUROCRYPT '91, LNCS 547
  (1991), pp. 522–526, doi:10.1007/3-540-46416-6_47.
* T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret Sharing*,
  CRYPTO '91, LNCS 576 (1992), pp. 129–140, doi:10.1007/3-540-46766-1_9.
* P. Feldman, *A Practical Scheme for Non-interactive Verifiable Secret Sharing*, 28th IEEE FOCS
  (1987), pp. 427–438, doi:10.1109/sfcs.1987.4.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.SecretSharing.DKG

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal ENNReal

/-! ### Part 1: Joint-Feldman DKG and the rushing-adversary bias attack -/

section JointFeldman

variable {F G : Type*}

/-- Joint public key of Pedersen's Joint-Feldman DKG: the sum of the published constant-term
commitments `A_{i,0} = z_i • g` of all dealers in the qualified set `QUAL`. -/
def jointPublicKey {Party : Type*} [AddCommMonoid G] (A0 : Party → G) (QUAL : Finset Party) :
    G :=
  ∑ i ∈ QUAL, A0 i

variable [Ring F] [AddCommGroup G] [Module F G]

/-- Outcome of the rushing attack: after seeing the honest sum `Y`, the corrupted dealer with
committed contribution `z` stays in `QUAL` iff the resulting key `Y + z • g` satisfies `P`, and
disqualifies itself otherwise (leaving key `Y`). -/
def rushingKey (g : G) (P : G → Bool) (Y : G) (z : F) : G :=
  if P (Y + z • g) = true then Y + z • g else Y

/-- The rushing key is the Joint-Feldman public key for the qualified set the attacker induces. -/
theorem rushingKey_eq_jointPublicKey {Party : Type*} [Fintype Party] [DecidableEq Party]
    (g : G) (P : G → Bool) (A0 : Party → G) (iStar : Party) (z : F) (hz : A0 iStar = z • g) :
    rushingKey g P (jointPublicKey A0 (Finset.univ.erase iStar)) z =
      jointPublicKey A0
        (if P (jointPublicKey A0 (Finset.univ.erase iStar) + z • g) = true then Finset.univ
          else Finset.univ.erase iStar) := by
  have huniv : jointPublicKey A0 Finset.univ =
      jointPublicKey A0 (Finset.univ.erase iStar) + z • g := by
    rw [jointPublicKey, jointPublicKey, ← Finset.add_sum_erase _ _ (Finset.mem_univ iStar), hz,
      add_comm]
  unfold rushingKey
  split_ifs <;> simp_all

/-- The rushing-adversary key distribution: the honest sum `Y ← U(G)` and the corrupted dealer's
committed contribution `z ← U(F)` are independent, and the key is `rushingKey g P Y z`. -/
noncomputable def rushingBiasKeyDist (F : Type*) [Ring F] [Fintype F] [Nonempty F] [Module F G]
    [Fintype G] (g : G) (P : G → Bool) : PMF G :=
  (PMF.uniformOfFintype (G × F)).map fun yz => rushingKey g P yz.1 yz.2

/-- The density `p = |{y | P y}| / |G|` of a predicate on a finite type. -/
noncomputable def density [Fintype G] (P : G → Bool) : ℝ :=
  ((Finset.univ.filter fun y => P y = true).card : ℝ) / Fintype.card G

/-- **Honest sum is uniform**: for a nonempty honest set `H` and uniform contributions, the honest
partial key `∑_{i ∈ H} z_i • g` is uniform whenever `α ↦ α • g` is bijective. -/
theorem honestSum_uniform {Party : Type*} [DecidableEq Party] [Fintype F] [Fintype G] (g : G)
    (hg : Function.Bijective fun a : F => a • g) {H : Finset Party} (hH : H.Nonempty) :
    (PMF.uniformOfFintype (H → F)).map (fun z => ∑ i : H, z i • g) =
      PMF.uniformOfFintype G := by
  classical
  obtain ⟨i₀, hi₀⟩ := hH
  let f : (H → F) →+ G :=
    { toFun := fun z => ∑ i : H, z i • g
      map_zero' := by simp
      map_add' := fun z w => by simp [add_smul, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨a, rfl⟩ := hg.2 y
    refine ⟨Pi.single ⟨i₀, hi₀⟩ a, ?_⟩
    simp [f, Pi.single_apply, ite_smul]
  exact Cslib.Probability.PMF.uniformOfFintype_map_addHom f hf

private theorem card_filter_rushing [Fintype F] [Fintype G] (g : G)
    (hg : Function.Bijective fun a : F => a • g) (P : G → Bool) :
    ((Finset.univ.filter fun yz : G × F => P (rushingKey g P yz.1 yz.2) = true).card : ℝ) =
      (Fintype.card G : ℝ) ^ 2 -
        ((Finset.univ.filter fun y : G => P y = false).card : ℝ) ^ 2 := by
  classical
  let e : G × F ≃ G × G :=
    { toFun := fun yz => (yz.1, yz.1 + yz.2 • g)
      invFun := fun ab => (ab.1, (Equiv.ofBijective _ hg).symm (ab.2 - ab.1))
      left_inv := fun yz => by
        have := (Equiv.ofBijective _ hg).symm_apply_apply yz.2
        simp only [Equiv.ofBijective_apply] at this
        simp [this]
      right_inv := fun ab => by
        have := (Equiv.ofBijective _ hg).apply_symm_apply (ab.2 - ab.1)
        simp only [Equiv.ofBijective_apply] at this
        simp [this] }
  have hpred : ∀ yz : G × F, P (rushingKey g P yz.1 yz.2) = true ↔
      ¬ ((e yz).1 ∈ Finset.univ.filter (fun y : G => P y = false) ∧
        (e yz).2 ∈ Finset.univ.filter (fun y : G => P y = false)) := by
    intro yz
    simp only [rushingKey, e, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h <;> simp_all
  have hcard : (Finset.univ.filter fun yz : G × F => P (rushingKey g P yz.1 yz.2) = true).card =
      (Finset.univ.filter fun ab : G × G =>
        ¬ (ab.1 ∈ Finset.univ.filter (fun y : G => P y = false) ∧
          ab.2 ∈ Finset.univ.filter (fun y : G => P y = false))).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.subtypeEquiv fun yz => hpred yz)
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (G × G)))
    (fun ab : G × G => ab.1 ∈ Finset.univ.filter (fun y : G => P y = false) ∧
      ab.2 ∈ Finset.univ.filter (fun y : G => P y = false))
  have hprod : (Finset.univ.filter fun ab : G × G =>
      ab.1 ∈ Finset.univ.filter (fun y : G => P y = false) ∧
        ab.2 ∈ Finset.univ.filter (fun y : G => P y = false)) =
      Finset.univ.filter (fun y : G => P y = false) ×ˢ
        Finset.univ.filter (fun y : G => P y = false) := by
    ext ab; simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_prod] at hcompl
  rw [hcard]
  have : ((Finset.univ.filter fun ab : G × G =>
      ¬ (ab.1 ∈ Finset.univ.filter (fun y : G => P y = false) ∧
        ab.2 ∈ Finset.univ.filter (fun y : G => P y = false))).card : ℝ) =
      (Fintype.card G : ℝ) * Fintype.card G -
        ((Finset.univ.filter fun y : G => P y = false).card : ℝ) *
          (Finset.univ.filter fun y : G => P y = false).card := by
    rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast hcompl
  rw [this]; ring

/-- **Exact rushing bias** (Gennaro–Jarecki–Krawczyk–Rabin, §3): for every predicate `P` of density
`p`, the rushing adversary forces `P` on the Joint-Feldman key with probability exactly
`2p - p² = p + p (1 - p)`. -/
theorem rushingBias_prob_eq [Fintype F] [Nonempty F] [Fintype G] (g : G)
    (hg : Function.Bijective fun a : F => a • g) (P : G → Bool) :
    ((rushingBiasKeyDist F g P).toOuterMeasure {y | P y = true}).toReal =
      2 * density P - density P ^ 2 := by
  classical
  have hFG : Fintype.card F = Fintype.card G := Fintype.card_of_bijective hg
  have hN : (0 : ℝ) < Fintype.card G := by
    have : Nonempty G := ⟨(0 : G)⟩
    exact_mod_cast Fintype.card_pos
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset G)) (fun y : G => P y = true)
  have hneg : (Finset.univ.filter fun y : G => ¬ P y = true) =
      Finset.univ.filter fun y : G => P y = false := by
    ext y; simp
  rw [hneg, Finset.card_univ] at hsplit
  have hsplitR : ((Finset.univ.filter fun y : G => P y = false).card : ℝ) =
      Fintype.card G - (Finset.univ.filter fun y : G => P y = true).card := by
    rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast hsplit
  rw [rushingBiasKeyDist, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hpre : (Finset.univ.filter fun yz : G × F =>
      yz ∈ (fun yz : G × F => rushingKey g P yz.1 yz.2) ⁻¹' {y | P y = true}) =
      Finset.univ.filter fun yz : G × F => P (rushingKey g P yz.1 yz.2) = true := by
    ext yz; simp
  rw [hpre, card_filter_rushing g hg P, hsplitR, Fintype.card_prod, hFG, density]
  field_simp
  push_cast
  ring

/-- The uniform key satisfies `P` with probability exactly `p`. -/
theorem uniform_prob_eq [Fintype G] (P : G → Bool) :
    ((PMF.uniformOfFintype G).toOuterMeasure {y | P y = true}).toReal = density P := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal, density]
  congr 2

/-- The rushing bias over the uniform key is exactly `p (1 - p)`. -/
theorem rushingBias_sub_uniform [Fintype F] [Nonempty F] [Fintype G] (g : G)
    (hg : Function.Bijective fun a : F => a • g) (P : G → Bool) :
    ((rushingBiasKeyDist F g P).toOuterMeasure {y | P y = true}).toReal -
        ((PMF.uniformOfFintype G).toOuterMeasure {y | P y = true}).toReal =
      density P * (1 - density P) := by
  rw [rushingBias_prob_eq g hg P, uniform_prob_eq P]; ring

/-- **Strict rushing bias**: for every non-trivial predicate (`0 < |{y | P y}| < |G|`), the rushing
adversary strictly increases the probability of `P` by `p (1 - p) > 0`. -/
theorem rushingBias_gt_uniform [Fintype F] [Nonempty F] [Fintype G] (g : G)
    (hg : Function.Bijective fun a : F => a • g) (P : G → Bool)
    (hpos : 0 < (Finset.univ.filter fun y => P y = true).card)
    (hlt : (Finset.univ.filter fun y => P y = true).card < Fintype.card G) :
    0 < density P * (1 - density P) ∧
      ((PMF.uniformOfFintype G).toOuterMeasure {y | P y = true}).toReal <
        ((rushingBiasKeyDist F g P).toOuterMeasure {y | P y = true}).toReal := by
  have hN : (0 : ℝ) < Fintype.card G := by
    have : Nonempty G := ⟨(0 : G)⟩
    exact_mod_cast Fintype.card_pos
  have hp0 : 0 < density P := div_pos (by exact_mod_cast hpos) hN
  have hp1 : density P < 1 := (div_lt_one hN).2 (by exact_mod_cast hlt)
  have hb : 0 < density P * (1 - density P) := mul_pos hp0 (by linarith)
  refine ⟨hb, ?_⟩
  have := rushingBias_sub_uniform g hg P
  linarith

/-- For every non-trivial predicate, the rushing key distribution is not uniform. -/
theorem rushingBiasKeyDist_ne_uniform [Fintype F] [Nonempty F] [Fintype G] (g : G)
    (hg : Function.Bijective fun a : F => a • g) (P : G → Bool)
    (hpos : 0 < (Finset.univ.filter fun y => P y = true).card)
    (hlt : (Finset.univ.filter fun y => P y = true).card < Fintype.card G) :
    rushingBiasKeyDist F g P ≠ PMF.uniformOfFintype G := by
  intro heq
  have := (rushingBias_gt_uniform g hg P hpos hlt).2
  rw [heq] at this
  exact lt_irrefl _ this

/-- **Balanced predicates**: when `2 |{y | P y}| = |G|`, the rushing adversary forces `P` with
probability `3/4` instead of `1/2`. -/
theorem rushingBias_balanced [Fintype F] [Nonempty F] [Fintype G] (g : G)
    (hg : Function.Bijective fun a : F => a • g) (P : G → Bool)
    (hbal : 2 * (Finset.univ.filter fun y => P y = true).card = Fintype.card G) :
    ((rushingBiasKeyDist F g P).toOuterMeasure {y | P y = true}).toReal = 3 / 4 ∧
      ((PMF.uniformOfFintype G).toOuterMeasure {y | P y = true}).toReal = 1 / 2 := by
  have hN : (0 : ℝ) < Fintype.card G := by
    have : Nonempty G := ⟨(0 : G)⟩
    exact_mod_cast Fintype.card_pos
  have hp : density P = 1 / 2 := by
    rw [density, div_eq_iff hN.ne']
    have : (2 : ℝ) * (Finset.univ.filter fun y => P y = true).card = Fintype.card G := by
      exact_mod_cast hbal
    linarith
  rw [rushingBias_prob_eq g hg P, uniform_prob_eq P, hp]
  norm_num

/-- **Odd-order near-balanced predicates**: when `|G| = q` and `|{y | P y}| = (q - 1) / 2`, the
rushing adversary forces `P` with probability `(q - 1)(3q + 1) / (4q²)` instead of
`(q - 1) / (2q)`. -/
theorem rushingBias_balanced_odd [Fintype F] [Nonempty F] [Fintype G] (g : G)
    (hg : Function.Bijective fun a : F => a • g) (P : G → Bool)
    (hbal : 2 * (Finset.univ.filter fun y => P y = true).card + 1 = Fintype.card G) :
    ((rushingBiasKeyDist F g P).toOuterMeasure {y | P y = true}).toReal =
        ((Fintype.card G : ℝ) - 1) * (3 * Fintype.card G + 1) / (4 * (Fintype.card G : ℝ) ^ 2) ∧
      ((PMF.uniformOfFintype G).toOuterMeasure {y | P y = true}).toReal =
        ((Fintype.card G : ℝ) - 1) / (2 * Fintype.card G) := by
  have hN : (0 : ℝ) < Fintype.card G := by
    have : Nonempty G := ⟨(0 : G)⟩
    exact_mod_cast Fintype.card_pos
  have hk : ((Finset.univ.filter fun y => P y = true).card : ℝ) =
      ((Fintype.card G : ℝ) - 1) / 2 := by
    have : (2 : ℝ) * (Finset.univ.filter fun y => P y = true).card + 1 = Fintype.card G := by
      exact_mod_cast hbal
    linarith
  rw [rushingBias_prob_eq g hg P, uniform_prob_eq P, density, hk]
  constructor
  · field_simp; ring
  · field_simp

end JointFeldman

/-! ### Part 2: the GJKR `New-DKG` protocol -/

/-! #### Qualified set and broadcast agreement -/

section QualifiedSet

variable {Party : Type*} [Fintype Party] [DecidableEq Party]

/-- The honest parties: the complement of the corrupted coalition `I`. -/
def honestSet (I : Finset Party) : Finset Party :=
  Finset.univ \ I

theorem mem_honestSet {I : Finset Party} {i : Party} : i ∈ honestSet I ↔ i ∉ I := by
  simp [honestSet]

theorem card_honestSet (I : Finset Party) :
    (honestSet I).card = Fintype.card Party - I.card := by
  rw [honestSet, Finset.card_univ_sdiff]

/-- With at most `t < n` corruptions, some party is honest. -/
theorem honestSet_nonempty {F : Type*} [Zero F] (params : Shamir.Params F Party)
    {I : Finset Party} (hI : I.card ≤ params.threshold) : (honestSet I).Nonempty := by
  rw [← Finset.card_pos, card_honestSet]
  have := params.threshold_lt_card
  omega

/-- Under `2t < n`, the honest parties alone form an authorized set (`n - t ≥ t + 1`). -/
theorem honestSet_authorized {F : Type*} [Field F] (params : Shamir.Params F Party)
    {I : Finset Party} (hI : I.card ≤ params.threshold)
    (h2t : 2 * params.threshold < Fintype.card Party) :
    Shamir.authorized params (honestSet I) := by
  rw [Shamir.authorized, card_honestSet]
  omega

/-- **`QUAL` is authorized** (GJKR, §4): if at most `t` parties are corrupted, `2t < n`, and no
honest dealer is disqualified, then `QUAL` is authorized and contains an honest dealer. -/
theorem qual_authorized {F : Type*} [Field F] (params : Shamir.Params F Party)
    {I QUAL : Finset Party} (hI : I.card ≤ params.threshold)
    (h2t : 2 * params.threshold < Fintype.card Party) (hHQ : honestSet I ⊆ QUAL) :
    Shamir.authorized params QUAL ∧ (honestSet I).Nonempty :=
  ⟨le_trans (honestSet_authorized params hI h2t) (Finset.card_le_card hHQ),
    honestSet_nonempty params hI⟩

end QualifiedSet

section Broadcast

open Cslib.Crypto.Protocols.MPC

/-- The qualified set computed from broadcast complaint vectors: `complaints j i` counts the
complaints broadcast by party `j` against dealer `i`, and `QUAL` consists of the dealers with at
most `t` complaints. -/
def qualOfComplaints {m : ℕ} (t : ℕ) (complaints : Fin m → Fin m → ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => ∑ j, complaints j i ≤ t

/-- An honest dealer, against whom only the (at most `t`) corrupted parties complain, each at most
once, is never disqualified. -/
theorem honest_mem_qualOfComplaints {m t : ℕ} (complaints : Fin m → Fin m → ℕ)
    (I : Finset (Fin m)) (hI : I.card ≤ t) (i : Fin m) (hle : ∀ j, complaints j i ≤ 1)
    (hhon : ∀ j ∉ I, complaints j i = 0) : i ∈ qualOfComplaints t complaints := by
  simp only [qualOfComplaints, Finset.mem_filter, Finset.mem_univ, true_and]
  calc ∑ j, complaints j i = ∑ j ∈ I, complaints j i :=
        (Finset.sum_subset (Finset.subset_univ I) fun j _ hj => hhon j hj).symm
    _ ≤ ∑ _j ∈ I, 1 := Finset.sum_le_sum fun j _ => hle j
    _ = I.card := by simp
    _ ≤ t := hI

/-- **Agreement on `QUAL`**: when complaints are exchanged over the synchronous broadcast
channel, every party computes the same qualified set from the common broadcast transcript. -/
theorem broadcast_qual_agree {m : ℕ} {spec : MultiOracleSpec} {State : Fin m → Type} (t : ℕ)
    (payload : (i : Fin m) → State i → (Fin m → ℕ)) (msgs : Fin m → Fin m → ℕ) (i j : Fin m)
    (st_i : State i) (st_j : State j) :
    (broadcastSteps m (spec := spec) (Out := fun _ => Finset (Fin m)) payload
        (fun _ _ msgs => qualOfComplaints t msgs)).outputAt i st_i
        (receivedScheduleOfInbox i msgs (allPairs m)) =
      (broadcastSteps m (spec := spec) (Out := fun _ => Finset (Fin m)) payload
        (fun _ _ msgs => qualOfComplaints t msgs)).outputAt j st_j
        (receivedScheduleOfInbox j msgs (allPairs m)) := by
  rw [outputAt_broadcastSteps, outputAt_broadcastSteps]

end Broadcast

/-! #### Correctness of the aggregated sharing -/

section Correctness

variable {F Party G : Type*} [Field F] [Fintype Party] [AddCommGroup G] [Module F G]

/-- The joint secret `x = ∑_{i ∈ QUAL} z_i`. -/
def jointSecret (QUAL : Finset Party) (z : Party → F) : F :=
  ∑ i ∈ QUAL, z i

/-- Party `j`'s aggregate secret share `x_j = ∑_{i ∈ QUAL} s_{ij}` of the Phase-1 Pedersen VSS
shares it received from the qualified dealers. -/
noncomputable def jointShare (params : Shamir.Params F Party) (QUAL : Finset Party)
    (z : Party → F) (rand : Party → Pedersen.Randomness params) (j : Party) : F :=
  ∑ i ∈ QUAL, (Pedersen.share params (rand i) (z i) j).1

/-- Aggregated Phase-2 Feldman commitments `A_k = ∑_{i ∈ QUAL} A_{i,k}`. -/
def aggCommit {t : ℕ} (QUAL : Finset Party) (A : Party → Fin (t + 1) → G) : Fin (t + 1) → G :=
  fun k => ∑ i ∈ QUAL, A i k

/-- The `New-DKG` public key `y = A_0 = ∑_{i ∈ QUAL} A_{i,0}`. -/
def newDKGPublicKey {t : ℕ} (QUAL : Finset Party) (A : Party → Fin (t + 1) → G) : G :=
  aggCommit QUAL A 0

/-- The aggregate share is the Shamir share of the joint secret under the summed tails. -/
theorem jointShare_eq_share (params : Shamir.Params F Party) (QUAL : Finset Party)
    (z : Party → F) (rand : Party → Pedersen.Randomness params) (j : Party) :
    jointShare params QUAL z rand j =
      Shamir.share params (∑ i ∈ QUAL, (rand i).1) (jointSecret QUAL z) j := by
  simp only [jointShare, jointSecret, Pedersen.share]
  exact (Shamir.share_sum QUAL params (fun i => (rand i).1) z j).symm

/-- Aggregating Feldman commitment vectors yields the Feldman commitment to the summed
polynomial. -/
theorem aggCommit_eq_commit (params : Shamir.Params F Party) (g : G) (QUAL : Finset Party)
    (z : Party → F) (tail : Party → Shamir.Randomness params)
    (A : Party → Fin (params.threshold + 1) → G)
    (hA : ∀ i ∈ QUAL, A i = Feldman.commit params g (z i) (tail i)) :
    aggCommit QUAL A = Feldman.commit params g (jointSecret QUAL z) (∑ i ∈ QUAL, tail i) := by
  funext k
  simp only [aggCommit]
  rw [Finset.sum_congr rfl fun i hi => congrFun (hA i hi) k]
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [jointSecret, Finset.sum_smul]
  · simp [Finset.sum_smul, Finset.sum_apply]

/-- **Share verification** (GJKR, §4): every party's aggregate share passes Feldman verification
against the aggregated Phase-2 commitments. -/
theorem newDKG_verifyShare_honest (params : Shamir.Params F Party) (g : G)
    (QUAL : Finset Party) (z : Party → F) (rand : Party → Pedersen.Randomness params)
    (A : Party → Fin (params.threshold + 1) → G)
    (hA : ∀ i ∈ QUAL, A i = Feldman.commit params g (z i) (rand i).1) (j : Party) :
    Feldman.verifyShare params g (aggCommit QUAL A) j (jointShare params QUAL z rand j) := by
  rw [aggCommit_eq_commit params g QUAL z (fun i => (rand i).1) A hA, jointShare_eq_share]
  exact Feldman.verifyShare_honest params g _ _ j

/-- **Reconstruction**: every authorized set reconstructs the joint secret from aggregate
shares. -/
theorem newDKG_reconstruct_eq_jointSecret (params : Shamir.Params F Party)
    (QUAL : Finset Party) (z : Party → F) (rand : Party → Pedersen.Randomness params)
    {S : Finset Party} (hS : Shamir.authorized params S) :
    Shamir.reconstruct params S (fun j : S => jointShare params QUAL z rand j) =
      jointSecret QUAL z := by
  simp only [jointShare_eq_share]
  exact Feldman.reconstruct_honest params _ _ hS

/-- **Public key**: the `New-DKG` public key is `x • g` for the joint secret `x`. -/
theorem newDKG_publicKey_eq_jointSecret_smul (params : Shamir.Params F Party) (g : G)
    (QUAL : Finset Party) (z : Party → F) (tail : Party → Shamir.Randomness params)
    (A : Party → Fin (params.threshold + 1) → G)
    (hA : ∀ i ∈ QUAL, A i = Feldman.commit params g (z i) (tail i)) :
    newDKGPublicKey QUAL A = jointSecret QUAL z • g := by
  rw [newDKGPublicKey, aggCommit_eq_commit params g QUAL z tail A hA, Feldman.commit_zero]

end Correctness

/-! #### Phase-2 cheat recovery -/

section Recovery

variable {F Party G : Type*} [Field F] [Fintype Party] [AddCommGroup G] [Module F G]

/-- The Lagrange polynomial of degree `< T.card` interpolating the values `σ : T → F` held by a set
`T` of parties at their evaluation points (the same interpolant as `Pedersen.interpPoly`). -/
noncomputable def recoveryPoly (params : Shamir.Params F Party) (T : Finset Party) (σ : T → F) :
    Polynomial F :=
  open scoped Classical in
  Lagrange.interpolate T.attach (fun i : T => params.point i) σ

/-- Phase-2 commitments publicly recovered for a cheating dealer from the shares `σ` held by a set
`T` of honest parties: `A_{i,k} = (coefficient k of the interpolating polynomial) • g`. -/
noncomputable def recoveredCommit (params : Shamir.Params F Party) (g : G) (T : Finset Party)
    (σ : T → F) : Fin (params.threshold + 1) → G :=
  fun k => (recoveryPoly params T σ).coeff k • g

private theorem points_injOn (params : Shamir.Params F Party) (T : Finset Party) :
    Set.InjOn (fun i : T => params.point i) (T.attach : Set T) := by
  intro a _ b _ hab
  exact Subtype.ext (params.point_injective hab)

private theorem recoveryPoly_share (params : Shamir.Params F Party) {T : Finset Party}
    (hT : Shamir.authorized params T) (s : F) (tail : Shamir.Randomness params) :
    recoveryPoly params T (fun j => Shamir.share params tail s j) =
      Shamir.Polynomial.sharingPolynomial s
        (Shamir.Polynomial.tailPolynomial params.threshold tail) := by
  classical
  unfold recoveryPoly
  symm
  apply Lagrange.eq_interpolate_of_eval_eq _ (points_injOn params T)
  · rw [Finset.card_attach]
    exact lt_of_lt_of_le
      (Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ s _ tail)
      (by exact_mod_cast hT)
  · intro i _
    rfl

private theorem recoveryPoly_degree_lt (params : Shamir.Params F Party) {T : Finset Party}
    (hT : T.card = params.threshold + 1) (σ : T → F) :
    (recoveryPoly params T σ).degree < (params.threshold + 1 : WithBot ℕ) := by
  classical
  unfold recoveryPoly
  have := Lagrange.degree_interpolate_lt σ (points_injOn params T)
  rwa [Finset.card_attach, hT] at this

private theorem recoveryPoly_eval (params : Shamir.Params F Party) (T : Finset Party)
    (σ : T → F) (i : T) : (recoveryPoly params T σ).eval (params.point i) = σ i := by
  classical
  unfold recoveryPoly
  exact Lagrange.eval_interpolate_at_node _ (points_injOn params T) (Finset.mem_attach T i)

/-- **Phase-2 cheat-recovery uniqueness** (GJKR, §4): if a dealer's Phase-1 shares held by an
authorized set `T` of honest parties come from a degree-`≤ t` polynomial `s + X · tail`, the
publicly recovered commitments are exactly the honest Feldman commitments `Feldman.commit g s tail`,
so `A_{i,0} = s • g` is fixed at the end of Phase 1. -/
theorem newDKG_phase2_recovery_unique (params : Shamir.Params F Party) (g : G)
    {T : Finset Party} (hT : Shamir.authorized params T) (s : F)
    (tail : Shamir.Randomness params) :
    recoveredCommit params g T (fun j => Shamir.share params tail s j) =
      Feldman.commit params g s tail := by
  funext k
  simp only [recoveredCommit, Feldman.commit]
  rw [recoveryPoly_share params hT, Feldman.sharingPolynomial_coeff_eq_fullCoeffs]

private theorem verifyShare_coeff_smul {G' : Type*} [AddCommGroup G'] [Module F G']
    (params : Shamir.Params F Party) (g : G')
    {P : Polynomial F} (hP : P.degree < (params.threshold + 1 : WithBot ℕ)) (j : Party) :
    Feldman.verifyShare params g (fun k => P.coeff k • g) j (P.eval (params.point j)) := by
  have hn : P.natDegree < params.threshold + 1 := by
    by_cases hp : P = 0
    · simp [hp]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hp).2 (by exact_mod_cast hP)
  unfold Feldman.verifyShare
  rw [Polynomial.eval_eq_sum_range' hn, Finset.sum_smul,
    ← Fin.sum_univ_eq_sum_range (fun k => (P.coeff k * params.point j ^ k) • g)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, mul_comm]

/-- On `t + 1` points, `recoveryPoly` and `Pedersen.interpPoly` have the same low coefficients
(extracted from `Pedersen.commit_eq_interpPoly_of_verifyShare` in the module `F × F`). -/
private theorem recoveryPoly_coeff_eq_interpPoly (params : Shamir.Params F Party)
    {T : Finset Party} (hT : T.card = params.threshold + 1) (v : T → F)
    (k : Fin (params.threshold + 1)) :
    (recoveryPoly params T v).coeff k = (Pedersen.interpPoly params T v).coeff k := by
  have hver : ∀ i : T, Pedersen.verifyShare params ((1, 0) : F × F) (0, 1)
      (fun k => (recoveryPoly params T v).coeff k • ((1, 0) : F × F)) i (v i, 0) := by
    intro i
    have := verifyShare_coeff_smul params ((1, 0) : F × F)
      (recoveryPoly_degree_lt params hT v) i
    rw [recoveryPoly_eval] at this
    simpa [Pedersen.verifyShare, Feldman.verifyShare] using this
  have := congrArg Prod.fst (Pedersen.commit_eq_interpPoly_of_verifyShare params
    ((1, 0) : F × F) (0, 1) _ hT (fun i => (v i, 0)) hver k)
  simpa using this

/-- **Recovery under Pedersen verification**: from `t + 1` share pairs verified against any
Phase-1 Pedersen commitment vector `C`, the recovered Feldman commitments are consistent with `C`
(`C_k = A_{i,k} + b_k • h`) and pass Feldman verification for every share they were recovered
from. -/
theorem newDKG_phase2_recovery_verifiable (params : Shamir.Params F Party) (g h : G)
    (C : Fin (params.threshold + 1) → G) {T : Finset Party}
    (hT : T.card = params.threshold + 1) (σ : T → F × F)
    (hσ : ∀ i : T, Pedersen.verifyShare params g h C i (σ i)) :
    (∀ k, recoveredCommit params g T (fun i => (σ i).1) k +
        (Pedersen.interpPoly params T (fun i => (σ i).2)).coeff k • h = C k) ∧
      ∀ i : T, Feldman.verifyShare params g (recoveredCommit params g T (fun i => (σ i).1)) i
        (σ i).1 := by
  refine ⟨fun k => ?_, fun i => ?_⟩
  · rw [recoveredCommit, recoveryPoly_coeff_eq_interpPoly params hT]
    exact (Pedersen.commit_eq_interpPoly_of_verifyShare params g h C hT σ hσ k).symm
  · have := verifyShare_coeff_smul params g (recoveryPoly_degree_lt params hT (fun i => (σ i).1)) i
    rwa [recoveryPoly_eval] at this

end Recovery

/-! #### Probabilistic model of `New-DKG` against rushing Phase-1 adversaries -/

section Experiment

variable {F Party G : Type*} [Field F] [Fintype F] [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G]

/-- The view of a coalition `K` of one Pedersen VSS dealing with secret `s` and coins `ρ`: the
public commitment vector and the share pairs sent to the members of `K`. -/
noncomputable def dealerView (params : Shamir.Params F Party) (g h : G) (K : Finset Party) (s : F)
    (ρ : Pedersen.Randomness params) : (Fin (params.threshold + 1) → G) × (K → F × F) :=
  (Pedersen.commit params g h s ρ, fun j : K => Pedersen.share params ρ s j)

omit [DecidableEq Party] in
/-- **Pedersen hiding for an explicit dealing** (Pedersen 1991, Theorem 4.2): for `|K| ≤ t` and
`g = β • h`, the law of `dealerView` under uniform coins does not depend on the secret. (This
restates `Pedersen.viewDist_eq_of_eq_smul` for the explicit map `dealerView`.) -/
theorem uniform_map_dealerView_eq (params : Shamir.Params F Party) (g h : G)
    {K : Finset Party} (hK : K.card ≤ params.threshold) (hgh : ∃ β : F, g = β • h)
    (s₀ s₁ : F) :
    (PMF.uniformOfFintype (Pedersen.Randomness params)).map (dealerView params g h K s₀) =
      (PMF.uniformOfFintype (Pedersen.Randomness params)).map (dealerView params g h K s₁) := by
  obtain ⟨β, hβ⟩ := hgh
  let δ : Shamir.Randomness params := Shamir.interpCoeffs params K hK (s₁ - s₀) 0
  let shift : Pedersen.Randomness params := (δ, (-β) * (s₁ - s₀), (-β) • δ)
  let e : Pedersen.Randomness params ≃ Pedersen.Randomness params := Equiv.addRight shift
  have hshift : ∀ ρ, dealerView params g h K s₁ (e ρ) = dealerView params g h K s₀ ρ := by
    intro ⟨f_tail, r₀, r_tail⟩
    have he : e (f_tail, r₀, r_tail) =
        (f_tail + δ, r₀ + (-β) * (s₁ - s₀), r_tail + (-β) • δ) := rfl
    rw [he]
    apply Prod.ext
    · funext j
      simp only [dealerView, Pedersen.commit]
      cases j using Fin.cases with
      | zero =>
        simp only [Pedersen.fullCoeffs_zero, hβ, smul_smul]
        rw [← add_smul, ← add_smul]
        congr 1
        ring
      | succ k =>
        simp only [Pedersen.fullCoeffs_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hβ,
          smul_smul]
        rw [← add_smul, ← add_smul]
        congr 1
        ring
    · funext i
      have hδi : Shamir.share params δ (s₁ - s₀) i = 0 :=
        Shamir.share_interpCoeffs params K hK (s₁ - s₀) 0 i
      apply Prod.ext
      · simp only [dealerView, Pedersen.share]
        have hs : s₁ = s₀ + (s₁ - s₀) := by ring
        rw [hs, Shamir.share_add, hδi, add_zero]
      · simp only [dealerView, Pedersen.share]
        rw [Shamir.share_add, Shamir.share_smul, hδi, mul_zero, add_zero]
  calc (PMF.uniformOfFintype (Pedersen.Randomness params)).map (dealerView params g h K s₀)
      = (PMF.uniformOfFintype (Pedersen.Randomness params)).map
          (dealerView params g h K s₁ ∘ e) := by
        congr 1
        funext ρ
        exact (hshift ρ).symm
    _ = _ := by rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv e]

/-- A dealer's private coins: its secret `z_i` and its Pedersen VSS randomness. -/
abbrev Coins (params : Shamir.Params F Party) : Type _ :=
  F × Pedersen.Randomness params

/-- The decisions of a rushing adversary at the end of Phase 1. -/
structure Phase1Outcome (F Party : Type*) (t : ℕ) where
  /-- The qualified set `QUAL`. -/
  qual : Finset Party
  /-- The constant terms `z_i` of the corrupted dealers' sharing polynomials. -/
  secret : Party → F
  /-- The tail coefficients of the corrupted dealers' sharing polynomials. -/
  tail : Party → Fin t → F

/-- The adversary's Phase-1 view: every honest dealer's Pedersen commitments and the share pairs
it sent to the corrupted coalition `I`. -/
abbrev Phase1View (params : Shamir.Params F Party) (G : Type*) (I : Finset Party) : Type _ :=
  honestSet I → (Fin (params.threshold + 1) → G) × (I → F × F)

/-- A rushing Phase-1 adversary: a (randomized, computationally unbounded) map from the entire
Phase-1 view to the Phase-1 decisions. -/
abbrev Adversary (params : Shamir.Params F Party) (G : Type*) (I : Finset Party) : Type _ :=
  Phase1View params G I → PMF (Phase1Outcome F Party params.threshold)

/-- The Phase-1 view generated by the honest dealers' coins `ω`. -/
noncomputable def phase1View (params : Shamir.Params F Party) (g h : G) (I : Finset Party)
    (ω : Party → Coins params) : Phase1View params G I :=
  fun i => dealerView params g h I (ω i).1 (ω i).2

/-- Dealer `i`'s secret: chosen by the adversary for `i ∈ I`, from the coins otherwise. -/
def dealerSecret (params : Shamir.Params F Party) (I : Finset Party) (ω : Party → Coins params)
    (out : Phase1Outcome F Party params.threshold) (i : Party) : F :=
  if i ∈ I then out.secret i else (ω i).1

/-- Dealer `i`'s tail coefficients: chosen by the adversary for `i ∈ I`, from the coins
otherwise. -/
def dealerTail (params : Shamir.Params F Party) (I : Finset Party) (ω : Party → Coins params)
    (out : Phase1Outcome F Party params.threshold) (i : Party) : Shamir.Randomness params :=
  if i ∈ I then out.tail i else (ω i).2.1

/-- The Phase-2 Feldman commitments of every dealer (for corrupted dealers in `QUAL`, the
commitments forced by honest-majority recovery, `newDKG_phase2_recovery_unique`). -/
def phase2Commit (params : Shamir.Params F Party) (g : G) (I : Finset Party)
    (ω : Party → Coins params) (out : Phase1Outcome F Party params.threshold) :
    Party → Fin (params.threshold + 1) → G :=
  fun i => Feldman.commit params g (dealerSecret params I ω out i) (dealerTail params I ω out i)

/-- The adversary never disqualifies an honest dealer (cf. `honest_mem_qualOfComplaints`). -/
def KeepsHonest {params : Shamir.Params F Party} {I : Finset Party}
    (adv : Adversary params G I) : Prop :=
  ∀ v, ∀ out ∈ (adv v).support, honestSet I ⊆ out.qual

/-- The law of the `New-DKG` joint secret `∑_{i ∈ QUAL} z_i` against `adv`. -/
noncomputable def jointSecretDist (params : Shamir.Params F Party) (g h : G) (I : Finset Party)
    (adv : Adversary params G I) : PMF F :=
  (PMF.uniformOfFintype (Party → Coins params)).bind fun ω =>
    (adv (phase1View params g h I ω)).map fun out =>
      jointSecret out.qual (dealerSecret params I ω out)

/-- The law of the `New-DKG` public key `∑_{i ∈ QUAL} A_{i,0}` against `adv`. -/
noncomputable def publicKeyDist (params : Shamir.Params F Party) (g h : G) (I : Finset Party)
    (adv : Adversary params G I) : PMF G :=
  (PMF.uniformOfFintype (Party → Coins params)).bind fun ω =>
    (adv (phase1View params g h I ω)).map fun out =>
      newDKGPublicKey out.qual (phase2Commit params g I ω out)

private theorem map_congr_support {α β : Type*} (p : PMF α) {f₁ f₂ : α → β}
    (hf : ∀ a ∈ p.support, f₁ a = f₂ a) : p.map f₁ = p.map f₂ := by
  ext b
  simp only [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [hf a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

private theorem uniform_bind_map_add (M : PMF F) :
    (PMF.uniformOfFintype F).bind (fun s => M.map (s + ·)) = PMF.uniformOfFintype F := by
  calc (PMF.uniformOfFintype F).bind (fun s => M.map (s + ·))
      = M.bind fun w => (PMF.uniformOfFintype F).bind fun s => PMF.pure (s + w) := by
        simp only [← PMF.bind_pure_comp]
        exact PMF.bind_comm _ _ _
    _ = M.bind fun _ => PMF.uniformOfFintype F := by
        congr 1
        funext w
        rw [show (fun s => PMF.pure (s + w)) = PMF.pure ∘ (· + w) from rfl, PMF.bind_pure_comp]
        exact Cslib.Probability.PMF.uniformOfFintype_map_add_right w
    _ = _ := PMF.bind_const _ _

/-- The adversary's Phase-1 view when dealer `i₀`'s view is replaced by `v`. -/
private noncomputable def viewWith (params : Shamir.Params F Party) (g h : G) (I : Finset Party)
    (ω : Party → Coins params) (i₀ : Party) (v : (Fin (params.threshold + 1) → G) × (I → F × F)) :
    Phase1View params G I :=
  fun i => if i.1 = i₀ then v else dealerView params g h I (ω i).1 (ω i).2

omit [Fintype F] in
private theorem phase1View_update (params : Shamir.Params F Party) (g h : G) (I : Finset Party)
    (ω : Party → Coins params) (i₀ : Party) (x : Coins params) :
    phase1View params g h I (Function.update ω i₀ x) =
      viewWith params g h I ω i₀ (dealerView params g h I x.1 x.2) := by
  funext i
  by_cases hi : i.1 = i₀
  · simp [phase1View, viewWith, hi]
  · simp [phase1View, viewWith, hi]

omit [Fintype F] in
private theorem phase2Commit_update_of_ne (params : Shamir.Params F Party) (g : G)
    (I : Finset Party) (ω : Party → Coins params) (out : Phase1Outcome F Party params.threshold)
    {i₀ k : Party} (x : Coins params) (hk : k ≠ i₀) :
    phase2Commit params g I (Function.update ω i₀ x) out k = phase2Commit params g I ω out k := by
  simp [phase2Commit, dealerSecret, dealerTail, Function.update_of_ne hk]

omit [Fintype F] in
private theorem phase2Commit_update_self (params : Shamir.Params F Party) (g : G)
    {I : Finset Party} (ω : Party → Coins params) (out : Phase1Outcome F Party params.threshold)
    {i₀ : Party} (hi₀ : i₀ ∉ I) (x : Coins params) :
    phase2Commit params g I (Function.update ω i₀ x) out i₀ =
      Feldman.commit params g x.1 x.2.1 := by
  simp [phase2Commit, dealerSecret, dealerTail, hi₀]

omit [Fintype F] in
private theorem jointSecret_update (params : Shamir.Params F Party) {I : Finset Party}
    (ω : Party → Coins params) (out : Phase1Outcome F Party params.threshold) {i₀ : Party}
    (hi₀ : i₀ ∉ I) (hq : i₀ ∈ out.qual) (x : Coins params) :
    jointSecret out.qual (dealerSecret params I (Function.update ω i₀ x) out) =
      x.1 + jointSecret (out.qual.erase i₀) (dealerSecret params I ω out) := by
  rw [jointSecret, ← Finset.add_sum_erase _ _ hq, jointSecret]
  congr 1
  · simp [dealerSecret, hi₀]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp [dealerSecret, Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- **Unbiased uniform joint secret against rushing adversaries** (GJKR, §4): for every
coalition `|I| ≤ t`, every `g = β • h`, and every (randomized, computationally unbounded, rushing)
adversary that sees the entire honest Phase-1 view and keeps the honest dealers in `QUAL`, the
`New-DKG` joint secret is exactly uniform. -/
theorem newDKG_jointSecret_uniform (params : Shamir.Params F Party) (g h : G)
    {I : Finset Party} (hI : I.card ≤ params.threshold) (hgh : ∃ β : F, g = β • h)
    (adv : Adversary params G I) (hadv : KeepsHonest adv) :
    jointSecretDist params g h I adv = PMF.uniformOfFintype F := by
  obtain ⟨i₀, hi₀⟩ := honestSet_nonempty params hI
  have hi₀I : i₀ ∉ I := mem_honestSet.1 hi₀
  rw [jointSecretDist, ← Cslib.Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
    (fun _ => i₀) (fun _ _ => rfl)]
  have hinner : ∀ ω : Party → Coins params,
      ((PMF.uniformOfFintype (Coins params)).bind fun x =>
        (adv (phase1View params g h I (Function.update ω i₀ x))).map fun out =>
          jointSecret out.qual (dealerSecret params I (Function.update ω i₀ x) out)) =
        PMF.uniformOfFintype F := by
    intro ω
    let K : (Fin (params.threshold + 1) → G) × (I → F × F) → PMF F := fun v =>
      (adv (viewWith params g h I ω i₀ v)).map fun out =>
        jointSecret (out.qual.erase i₀) (dealerSecret params I ω out)
    have hx : ∀ x : Coins params,
        ((adv (phase1View params g h I (Function.update ω i₀ x))).map fun out =>
          jointSecret out.qual (dealerSecret params I (Function.update ω i₀ x) out)) =
          (K (dealerView params g h I x.1 x.2)).map (x.1 + ·) := by
      intro x
      rw [phase1View_update, PMF.map_comp]
      exact map_congr_support _ fun out hout =>
        jointSecret_update params ω out hi₀I (hadv _ out hout hi₀) x
    simp_rw [hx]
    rw [← Cslib.Probability.PMF.uniformOfFintype_prod F (Pedersen.Randomness params),
      PMF.bind_bind]
    simp_rw [PMF.bind_map]
    have hs : ∀ s : F,
        ((PMF.uniformOfFintype (Pedersen.Randomness params)).bind fun ρ =>
          (K (dealerView params g h I s ρ)).map (s + ·)) =
          (((PMF.uniformOfFintype (Pedersen.Randomness params)).map
            (dealerView params g h I 0)).bind K).map (s + ·) := by
      intro s
      rw [uniform_map_dealerView_eq params g h hI hgh 0 s, PMF.bind_map, PMF.map_bind]
      rfl
    simp_rw [Function.comp_def, hs]
    exact uniform_bind_map_add _
  simp_rw [hinner]
  exact PMF.bind_const _ _

/-- The public key law is the image of the joint secret law under `x ↦ x • g`. -/
theorem publicKeyDist_eq_map (params : Shamir.Params F Party) (g h : G) (I : Finset Party)
    (adv : Adversary params G I) :
    publicKeyDist params g h I adv = (jointSecretDist params g h I adv).map (· • g) := by
  rw [publicKeyDist, jointSecretDist, PMF.map_bind]
  congr 1
  funext ω
  rw [PMF.map_comp]
  congr 1
  funext out
  exact newDKG_publicKey_eq_jointSecret_smul params g out.qual _ _ _ fun _ _ => rfl

/-- **Unbiased uniform public key** (GJKR, §4): whenever `α ↦ α • g` is bijective, the
`New-DKG` public key is exactly uniform against every rushing Phase-1 adversary. -/
theorem newDKG_publicKey_uniform [Fintype G] (params : Shamir.Params F Party) (g h : G)
    (hg : Function.Bijective fun a : F => a • g)
    {I : Finset Party} (hI : I.card ≤ params.threshold) (hgh : ∃ β : F, g = β • h)
    (adv : Adversary params G I) (hadv : KeepsHonest adv) :
    publicKeyDist params g h I adv = PMF.uniformOfFintype G := by
  rw [publicKeyDist_eq_map, newDKG_jointSecret_uniform params g h hI hgh adv hadv]
  exact PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hg)

end Experiment

/-- **Prime-order instantiation**: over any `PrimeOrderGroupFamily` with a second generator `h ≠ 0`,
the `New-DKG` public key is exactly uniform against every rushing Phase-1 adversary. -/
theorem newDKG_publicKey_uniform_of_ne_zero (Fam : PrimeOrderGroupFamily) (d : Fam.Desc)
    [Fintype (Fam.Carrier d)] {Party : Type*} [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod (Fam.order d)) Party) {h : Fam.Carrier d} (hh : h ≠ 0)
    {I : Finset Party} (hI : I.card ≤ params.threshold)
    (adv : Adversary params (Fam.Carrier d) I) (hadv : KeepsHonest adv) :
    publicKeyDist params (Fam.generator d) h I adv = PMF.uniformOfFintype (Fam.Carrier d) := by
  obtain ⟨α, hα⟩ := Fam.smul_generator_surjective d h
  dsimp only at hα
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact hh (by rw [← hα, zero_smul])
  refine newDKG_publicKey_uniform params (Fam.generator d) h (Fam.smul_generator_bijective d) hI
    ⟨α⁻¹, ?_⟩ adv hadv
  rw [← hα, smul_smul, inv_mul_cancel₀ hα0, one_smul]

/-! #### Zero-error simulation of the adversary's view from the public key -/

section Simulation

variable {F Party G : Type*} [Field F] [Fintype F] [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G]

/-- The adversary's complete view of `New-DKG`: the Phase-1 view, its own Phase-1 decisions, and
the honest dealers' Phase-2 Feldman commitments. -/
abbrev AdvView (params : Shamir.Params F Party) (G : Type*) (I : Finset Party) : Type _ :=
  Phase1View params G I × Phase1Outcome F Party params.threshold ×
    (honestSet I → Fin (params.threshold + 1) → G)

/-- Joint law of the adversary's view and the public key in a real `New-DKG` execution. -/
noncomputable def realViewKeyDist (params : Shamir.Params F Party) (g h : G) (I : Finset Party)
    (adv : Adversary params G I) : PMF (AdvView params G I × G) :=
  (PMF.uniformOfFintype (Party → Coins params)).bind fun ω =>
    (adv (phase1View params g h I ω)).map fun out =>
      ((phase1View params g h I ω, out, fun i : honestSet I => phase2Commit params g I ω out i),
        newDKGPublicKey out.qual (phase2Commit params g I ω out))

/-- The GJKR simulator's Phase-2 broadcasts on target key `y`: every honest dealer other than the
designated `i₀` commits honestly, while `i₀`'s Feldman commitments are interpolated in the
exponent (`Feldman.simCommitFull`) from `A_{i₀,0} = y - ∑_{i ∈ QUAL \ {i₀}} A_{i,0}` and `i₀`'s
own Phase-1 shares on a set `J ⊇ I` of `t` parties. -/
noncomputable def simPhase2Commit (params : Shamir.Params F Party) (g : G) (I J : Finset Party)
    (i₀ : Party) (ω : Party → Coins params) (out : Phase1Outcome F Party params.threshold)
    (y : G) : honestSet I → Fin (params.threshold + 1) → G :=
  fun i => if i.1 = i₀ then
      Feldman.simCommitFull params g J
        (y - ∑ k ∈ out.qual.erase i₀, phase2Commit params g I ω out k 0)
        (fun l : J => Shamir.share params (ω i₀).2.1 (ω i₀).1 l)
    else phase2Commit params g I ω out i

/-- The GJKR simulator on target key `y`: run Phase 1 honestly for all honest dealers, then
simulate the Phase-2 broadcasts with `simPhase2Commit`. -/
noncomputable def simViewDist (params : Shamir.Params F Party) (g h : G) (I J : Finset Party)
    (i₀ : Party) (adv : Adversary params G I) (y : G) : PMF (AdvView params G I) :=
  (PMF.uniformOfFintype (Party → Coins params)).bind fun ω =>
    (adv (phase1View params g h I ω)).map fun out =>
      (phase1View params g h I ω, out, simPhase2Commit params g I J i₀ ω out y)

private noncomputable def honestCommitsWith (params : Shamir.Params F Party) (g : G)
    (I : Finset Party) (ω : Party → Coins params) (i₀ : Party)
    (out : Phase1Outcome F Party params.threshold) (a : Fin (params.threshold + 1) → G) :
    honestSet I → Fin (params.threshold + 1) → G :=
  fun i => if i.1 = i₀ then a else phase2Commit params g I ω out i

private def restKey (params : Shamir.Params F Party) (g : G) (I : Finset Party)
    (ω : Party → Coins params) (i₀ : Party) (out : Phase1Outcome F Party params.threshold) : G :=
  ∑ k ∈ out.qual.erase i₀, phase2Commit params g I ω out k 0

private def projView {params : Shamir.Params F Party} {I J : Finset Party} (hIJ : I ⊆ J)
    (w : (Fin (params.threshold + 1) → G) × (J → F × F)) :
    (Fin (params.threshold + 1) → G) × (I → F × F) :=
  (w.1, fun j => w.2 ⟨j.1, hIJ j.2⟩)

private noncomputable def simBody (params : Shamir.Params F Party) (g h : G)
    {I J : Finset Party} (hIJ : I ⊆ J) (i₀ : Party) (adv : Adversary params G I)
    (ω : Party → Coins params) (w : (Fin (params.threshold + 1) → G) × (J → F × F)) (y : G) :
    PMF (AdvView params G I × G) :=
  (adv (viewWith params g h I ω i₀ (projView hIJ w))).map fun out =>
    ((viewWith params g h I ω i₀ (projView hIJ w), out,
      honestCommitsWith params g I ω i₀ out
        (Feldman.simCommitFull params g J (y - restKey params g I ω i₀ out)
          (fun l => (w.2 l).1))), y)

omit [Fintype F] in
private theorem realBody_eq (params : Shamir.Params F Party) (g h : G) {I J : Finset Party}
    (hIJ : I ⊆ J) (hJ : J.card = params.threshold) {i₀ : Party} (hi₀ : i₀ ∈ honestSet I)
    (adv : Adversary params G I) (hadv : KeepsHonest adv) (ω : Party → Coins params)
    (x : Coins params) :
    ((adv (phase1View params g h I (Function.update ω i₀ x))).map fun out =>
      ((phase1View params g h I (Function.update ω i₀ x), out,
        fun i : honestSet I => phase2Commit params g I (Function.update ω i₀ x) out i),
        newDKGPublicKey out.qual (phase2Commit params g I (Function.update ω i₀ x) out))) =
      (adv (viewWith params g h I ω i₀ (projView hIJ (dealerView params g h J x.1 x.2)))).map
        fun out =>
          ((viewWith params g h I ω i₀ (projView hIJ (dealerView params g h J x.1 x.2)), out,
            honestCommitsWith params g I ω i₀ out
              (Feldman.simCommitFull params g J (x.1 • g)
                (fun l => ((dealerView params g h J x.1 x.2).2 l).1))),
            x.1 • g + restKey params g I ω i₀ out) := by
  have hi₀I : i₀ ∉ I := mem_honestSet.1 hi₀
  have hproj : dealerView params g h I x.1 x.2 =
      projView hIJ (dealerView params g h J x.1 x.2) := rfl
  have hsim : Feldman.simCommitFull params g J (x.1 • g)
      (fun l => ((dealerView params g h J x.1 x.2).2 l).1) = Feldman.commit params g x.1 x.2.1 :=
    Feldman.simCommitFull_eq_commit params g hJ.ge x.1 x.2.1
  rw [phase1View_update, hproj, hsim]
  refine map_congr_support _ fun out hout => ?_
  have hq : i₀ ∈ out.qual := hadv _ out hout hi₀
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) ?_
  · funext i
    by_cases hi : i.1 = i₀
    · simp only [honestCommitsWith, hi, ↓reduceIte]
      exact phase2Commit_update_self params g ω out hi₀I x
    · simp only [honestCommitsWith, hi, ↓reduceIte]
      exact phase2Commit_update_of_ne params g I ω out x hi
  · simp only [newDKGPublicKey, aggCommit, restKey]
    rw [← Finset.add_sum_erase _ _ hq, phase2Commit_update_self params g ω out hi₀I x,
      Feldman.commit_zero]
    congr 1
    exact Finset.sum_congr rfl fun k hk =>
      congrFun (phase2Commit_update_of_ne params g I ω out x (Finset.ne_of_mem_erase hk)) 0

omit [Fintype F] in
private theorem simBody_eq (params : Shamir.Params F Party) (g h : G) {I J : Finset Party}
    (hIJ : I ⊆ J) (i₀ : Party) (adv : Adversary params G I) (ω : Party → Coins params)
    (x : Coins params) (y : G) :
    ((adv (phase1View params g h I (Function.update ω i₀ x))).map fun out =>
      (phase1View params g h I (Function.update ω i₀ x), out,
        simPhase2Commit params g I J i₀ (Function.update ω i₀ x) out y)).map (·, y) =
      simBody params g h hIJ i₀ adv ω (dealerView params g h J x.1 x.2) y := by
  have hproj : dealerView params g h I x.1 x.2 =
      projView hIJ (dealerView params g h J x.1 x.2) := rfl
  rw [PMF.map_comp, phase1View_update, hproj, simBody]
  congr 1
  funext out
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
  funext i
  by_cases hi : i.1 = i₀
  · have hrest : ∑ k ∈ out.qual.erase i₀,
        phase2Commit params g I (Function.update ω i₀ x) out k 0 =
        restKey params g I ω i₀ out :=
      Finset.sum_congr rfl fun k hk =>
        congrFun (phase2Commit_update_of_ne params g I ω out x (Finset.ne_of_mem_erase hk)) 0
    simp only [Function.comp_apply, simPhase2Commit, honestCommitsWith, hi, ↓reduceIte, hrest,
      Function.update_self]
    rfl
  · simp only [Function.comp_apply, simPhase2Commit, honestCommitsWith, hi, ↓reduceIte]
    exact phase2Commit_update_of_ne params g I ω out x hi

omit [DecidableEq Party] in
private theorem uniform_coins_bind {β : Type*} (params : Shamir.Params F Party) (g h : G)
    {J : Finset Party} (hJ : J.card ≤ params.threshold) (hgh : ∃ β : F, g = β • h)
    (k : F → (Fin (params.threshold + 1) → G) × (J → F × F) → PMF β) :
    ((PMF.uniformOfFintype (Coins params)).bind fun x => k x.1 (dealerView params g h J x.1 x.2)) =
      (PMF.uniformOfFintype F).bind fun s =>
        ((PMF.uniformOfFintype (Pedersen.Randomness params)).map
          (dealerView params g h J 0)).bind (k s) := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_prod F (Pedersen.Randomness params),
    PMF.bind_bind]
  congr 1
  funext s
  rw [PMF.bind_map, uniform_map_dealerView_eq params g h hJ hgh 0 s, PMF.bind_map]
  rfl

private theorem uniform_smul_shift {β γ : Type*} [Fintype G] (g : G)
    (hg : Function.Bijective fun a : F => a • g) (M : PMF β) (R : β → G) (f : β → G → γ) :
    ((PMF.uniformOfFintype F).bind fun s => M.map fun b => f b (s • g + R b)) =
      (PMF.uniformOfFintype G).bind fun y => M.map fun b => f b y := by
  have hunif : ∀ b, (PMF.uniformOfFintype F).map (fun s => s • g + R b) =
      PMF.uniformOfFintype G := by
    intro b
    have h1 : (PMF.uniformOfFintype F).map (fun s : F => s • g) = PMF.uniformOfFintype G :=
      PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hg)
    rw [show (fun s : F => s • g + R b) = (· + R b) ∘ (fun s : F => s • g) from rfl,
      ← PMF.map_comp, h1]
    exact Cslib.Probability.PMF.uniformOfFintype_map_add_right (R b)
  calc ((PMF.uniformOfFintype F).bind fun s => M.map fun b => f b (s • g + R b))
      = M.bind fun b => (PMF.uniformOfFintype F).map fun s => f b (s • g + R b) := by
        simp only [← PMF.bind_pure_comp]
        exact PMF.bind_comm _ _ _
    _ = M.bind fun b => (PMF.uniformOfFintype G).map (f b) := by
        congr 1
        funext b
        rw [show (fun s : F => f b (s • g + R b)) = f b ∘ (fun s : F => s • g + R b) from rfl,
          ← PMF.map_comp, hunif]
    _ = _ := by
        simp only [← PMF.bind_pure_comp]
        exact PMF.bind_comm _ _ _

/-- **Zero-error simulatability from the public key** (GJKR, §4, secrecy): for every
coalition `I ⊆ J` with `|J| = t`, every `g = β • h` with `α ↦ α • g` bijective, every designated
honest dealer `i₀`, and every rushing adversary keeping the honest dealers in `QUAL`, the joint law
of (adversary view, public key) in a real `New-DKG` execution equals: draw `y ← U(G)`, then run the
GJKR simulator on `y`. Hence the public key is uniform and, conditioned on `y`, the real view is
exactly the simulated view, with zero statistical error. -/
theorem newDKG_realViewKeyDist_eq_simulated [Fintype G] (params : Shamir.Params F Party)
    (g h : G) (hg : Function.Bijective fun a : F => a • g) (hgh : ∃ β : F, g = β • h)
    {I J : Finset Party} (hIJ : I ⊆ J) (hJ : J.card = params.threshold) {i₀ : Party}
    (hi₀ : i₀ ∈ honestSet I) (adv : Adversary params G I) (hadv : KeepsHonest adv) :
    realViewKeyDist params g h I adv =
      (PMF.uniformOfFintype G).bind fun y =>
        (simViewDist params g h I J i₀ adv y).map (·, y) := by
  set D0 := (PMF.uniformOfFintype (Pedersen.Randomness params)).map
    (dealerView params g h J 0) with hD0
  -- the real side, coordinate `i₀` resampled
  have hreal : ∀ ω : Party → Coins params,
      ((PMF.uniformOfFintype (Coins params)).bind fun x =>
        (adv (phase1View params g h I (Function.update ω i₀ x))).map fun out =>
          ((phase1View params g h I (Function.update ω i₀ x), out,
            fun i : honestSet I => phase2Commit params g I (Function.update ω i₀ x) out i),
            newDKGPublicKey out.qual (phase2Commit params g I (Function.update ω i₀ x) out))) =
        D0.bind fun w => (PMF.uniformOfFintype G).bind fun y =>
          simBody params g h hIJ i₀ adv ω w y := by
    intro ω
    simp_rw [realBody_eq params g h hIJ hJ hi₀ adv hadv ω]
    rw [uniform_coins_bind params g h hJ.le hgh (fun s w =>
      (adv (viewWith params g h I ω i₀ (projView hIJ w))).map fun out =>
        ((viewWith params g h I ω i₀ (projView hIJ w), out,
          honestCommitsWith params g I ω i₀ out
            (Feldman.simCommitFull params g J (s • g) (fun l => (w.2 l).1))),
          s • g + restKey params g I ω i₀ out)), PMF.bind_comm]
    congr 1
    funext w
    have := uniform_smul_shift g hg (adv (viewWith params g h I ω i₀ (projView hIJ w)))
      (restKey params g I ω i₀) (fun out Y =>
        ((viewWith params g h I ω i₀ (projView hIJ w), out,
          honestCommitsWith params g I ω i₀ out
            (Feldman.simCommitFull params g J (Y - restKey params g I ω i₀ out)
              (fun l => (w.2 l).1))), Y))
    simp only [add_sub_cancel_right] at this
    exact this
  -- the simulated side, coordinate `i₀` resampled
  have hsim : ∀ ω : Party → Coins params, ∀ y : G,
      ((PMF.uniformOfFintype (Coins params)).bind fun x =>
        ((adv (phase1View params g h I (Function.update ω i₀ x))).map fun out =>
          (phase1View params g h I (Function.update ω i₀ x), out,
            simPhase2Commit params g I J i₀ (Function.update ω i₀ x) out y)).map (·, y)) =
        D0.bind fun w => simBody params g h hIJ i₀ adv ω w y := by
    intro ω y
    simp_rw [simBody_eq params g h hIJ i₀ adv ω _ y]
    rw [uniform_coins_bind params g h hJ.le hgh (fun _ w => simBody params g h hIJ i₀ adv ω w y),
      PMF.bind_const]
  have hsimDist : ∀ y : G, simViewDist params g h I J i₀ adv y =
      (PMF.uniformOfFintype (Party → Coins params)).bind fun ω =>
        (PMF.uniformOfFintype (Coins params)).bind fun x =>
          (adv (phase1View params g h I (Function.update ω i₀ x))).map fun out =>
            (phase1View params g h I (Function.update ω i₀ x), out,
              simPhase2Commit params g I J i₀ (Function.update ω i₀ x) out y) := by
    intro y
    rw [simViewDist, ← Cslib.Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
      (fun _ => i₀) (fun _ _ => rfl)]
  rw [realViewKeyDist, ← Cslib.Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
    (fun _ => i₀) (fun _ _ => rfl)]
  simp_rw [hreal]
  simp_rw [hsimDist, PMF.map_bind, hsim]
  conv_rhs => rw [PMF.bind_comm]
  congr 1
  funext ω
  exact PMF.bind_comm _ _ _

/-- **Uniform public key, from the simulation**: in the joint real law, the public key marginal is
exactly uniform. -/
theorem realViewKeyDist_map_snd [Fintype G] (params : Shamir.Params F Party)
    (g h : G) (hg : Function.Bijective fun a : F => a • g) (hgh : ∃ β : F, g = β • h)
    {I J : Finset Party} (hIJ : I ⊆ J) (hJ : J.card = params.threshold) {i₀ : Party}
    (hi₀ : i₀ ∈ honestSet I) (adv : Adversary params G I) (hadv : KeepsHonest adv) :
    (realViewKeyDist params g h I adv).map Prod.snd = PMF.uniformOfFintype G := by
  rw [newDKG_realViewKeyDist_eq_simulated params g h hg hgh hIJ hJ hi₀ adv hadv, PMF.map_bind]
  simp_rw [PMF.map_comp]
  simp only [Function.comp_def]
  simp_rw [show ∀ (y : G) (p : PMF (AdvView params G I)), p.map (fun _ => y) = PMF.pure y from
    fun y p => PMF.map_const p y]
  exact PMF.bind_pure _

/-- **Zero-error conditional simulation** (GJKR, §4): for every adversary view `v` and
public key `y`, `Pr_real[view = v ∧ key = y] = |G|⁻¹ · Pr_sim(y)[view = v]`; i.e. the real view
conditioned on the public key `y` is exactly the GJKR simulator's output on `y`. -/
theorem newDKG_viewDist_eq_simDist [Fintype G] (params : Shamir.Params F Party)
    (g h : G) (hg : Function.Bijective fun a : F => a • g) (hgh : ∃ β : F, g = β • h)
    {I J : Finset Party} (hIJ : I ⊆ J) (hJ : J.card = params.threshold) {i₀ : Party}
    (hi₀ : i₀ ∈ honestSet I) (adv : Adversary params G I) (hadv : KeepsHonest adv)
    (v : AdvView params G I) (y : G) :
    realViewKeyDist params g h I adv (v, y) =
      (Fintype.card G : ℝ≥0∞)⁻¹ * simViewDist params g h I J i₀ adv y v := by
  rw [newDKG_realViewKeyDist_eq_simulated params g h hg hgh hIJ hJ hi₀ adv hadv,
    PMF.bind_apply, tsum_eq_single y]
  · rw [PMF.uniformOfFintype_apply, PMF.map_apply, tsum_eq_single v]
    · simp
    · intro v' hv'
      simp [Ne.symm hv']
  · intro y' hy'
    simp [PMF.map_apply, Ne.symm hy']

end Simulation

/-! ### Concrete non-vacuity witnesses -/

section NonVacuity

/-- The Schnorr group of order `q = 11` in `(ZMod 23)ˣ` generated by `2`. -/
private noncomputable def desc11 : schnorrGroups.Desc :=
  ⟨(23, 11, 2),
    { prime_modulus := by decide
      prime_order := by decide
      one_lt_generator := by decide
      generator_lt := by decide
      generator_pow := by decide }⟩

@[instance_reducible]
private noncomputable def fintypeCarrier11 : Fintype (schnorrGroups.Carrier desc11) :=
  Fintype.ofBijective _ (schnorrGroups.smul_generator_bijective desc11)

attribute [local instance] fintypeCarrier11

private theorem card_carrier11 : Fintype.card (schnorrGroups.Carrier desc11) = 11 := by
  rw [Fintype.card_eq_nat_card]
  exact schnorrGroups.card_carrier desc11

/-- The predicate `a • g ↦ decide (a.val < 5)` of density `5 / 11`. -/
private noncomputable def lowDLog (y : schnorrGroups.Carrier desc11) : Bool :=
  decide (((Equiv.ofBijective _ (schnorrGroups.smul_generator_bijective desc11)).symm y).val < 5)

private theorem card_lowDLog : (Finset.univ.filter fun y => lowDLog y = true).card = 5 := by
  classical
  rw [← Fintype.card_subtype]
  let e := Equiv.ofBijective _ (schnorrGroups.smul_generator_bijective desc11)
  have hcard : Fintype.card {y // lowDLog y = true} =
      Fintype.card {a : ZMod (schnorrGroups.order desc11) // a.val < 5} :=
    Fintype.card_congr (e.symm.subtypeEquiv fun y => by simp [lowDLog, e])
  rw [hcard, Fintype.card_subtype]
  change (Finset.univ.filter fun a : ZMod 11 => a.val < 5).card = 5
  decide

/-- **Joint-Feldman rushing-bias witness** on the Schnorr group `p = 23, q = 11, g = 2`: for the
predicate `P (a • g) = decide (a.val < 5)` (density `5 / 11`), the rushing adversary forces `P`
with probability `85 / 121 > 55 / 121`, so the key is not uniform. -/
example :
    ((rushingBiasKeyDist (ZMod (schnorrGroups.order desc11)) (schnorrGroups.generator desc11)
        lowDLog).toOuterMeasure {y | lowDLog y = true}).toReal = 85 / 121 ∧
      ((PMF.uniformOfFintype (schnorrGroups.Carrier desc11)).toOuterMeasure
        {y | lowDLog y = true}).toReal = 55 / 121 ∧
      rushingBiasKeyDist (ZMod (schnorrGroups.order desc11)) (schnorrGroups.generator desc11)
        lowDLog ≠ PMF.uniformOfFintype _ := by
  have hd : density lowDLog = 5 / 11 := by
    rw [density, card_lowDLog, card_carrier11]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [rushingBias_prob_eq _ (schnorrGroups.smul_generator_bijective desc11), hd]
    norm_num
  · rw [uniform_prob_eq, hd]
    norm_num
  · exact rushingBiasKeyDist_ne_uniform _ (schnorrGroups.smul_generator_bijective desc11) _
      (by rw [card_lowDLog]; norm_num) (by rw [card_lowDLog, card_carrier11]; norm_num)

private def paramsZ11 : Shamir.Params (ZMod 11) (Fin 3) :=
  { threshold := 1
    threshold_lt_card := by decide
    point := fun i => ((i.val + 1 : ℕ) : ZMod 11)
    point_injective := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
    point_nonzero := by
      intro i
      fin_cases i <;> decide }

/-- Shamir parameters `n = 3`, `t = 1`, `x_i = i + 1` over `ZMod 11`. -/
private noncomputable def params11 : Shamir.Params (ZMod (schnorrGroups.order desc11)) (Fin 3) :=
  paramsZ11

/-- **GJKR `New-DKG` witness** on the Schnorr group `p = 23, q = 11, g = 2` with `h = 3 • g`,
`n = 3`, `t = 1` (`2t < n`), corrupted coalition `I = {0}`, `QUAL = univ`, and designated honest
dealer `i₀ = 1`: `QUAL` is authorized, aggregate shares verify and reconstruct the joint secret,
an honest-keeping adversary exists, and against every honest-keeping rushing adversary the public
key is exactly uniform and the real view is the GJKR simulation on a uniform key. -/
example :
    let g := schnorrGroups.generator desc11
    let h : schnorrGroups.Carrier desc11 := (3 : ZMod (schnorrGroups.order desc11)) • g
    let I : Finset (Fin 3) := {0}
    let z : Fin 3 → ZMod (schnorrGroups.order desc11) := ![7, 2, 5]
    let rand : Fin 3 → Pedersen.Randomness params11 := fun _ => (![3], 4, ![6])
    let A := fun i => Feldman.commit params11 g (z i) (rand i).1
    (Shamir.authorized params11 Finset.univ ∧ (honestSet I).Nonempty) ∧
      (∀ j, Feldman.verifyShare params11 g (aggCommit Finset.univ A) j
        (jointShare params11 Finset.univ z rand j)) ∧
      Shamir.reconstruct params11 Finset.univ
        (fun j : (Finset.univ : Finset (Fin 3)) => jointShare params11 Finset.univ z rand j) =
        jointSecret Finset.univ z ∧
      (∃ adv : Adversary params11 (schnorrGroups.Carrier desc11) I, KeepsHonest adv) ∧
      (∀ adv : Adversary params11 (schnorrGroups.Carrier desc11) I, KeepsHonest adv →
        publicKeyDist params11 g h I adv = PMF.uniformOfFintype _) ∧
      (∀ adv : Adversary params11 (schnorrGroups.Carrier desc11) I, KeepsHonest adv →
        realViewKeyDist params11 g h I adv =
          (PMF.uniformOfFintype _).bind fun y =>
            (simViewDist params11 g h I I 1 adv y).map (·, y)) := by
  intro g h I z rand A
  have hI : I.card ≤ params11.threshold := by decide
  have h2t : 2 * params11.threshold < Fintype.card (Fin 3) := by decide
  have hgh : ∃ β : ZMod (schnorrGroups.order desc11), g = β • h := by
    refine ⟨4, ?_⟩
    have h43 : (4 : ZMod (schnorrGroups.order desc11)) * 3 = 1 := by
      change (4 : ZMod 11) * 3 = 1
      decide
    simp only [h, smul_smul, h43, one_smul]
  have hbij := schnorrGroups.smul_generator_bijective desc11
  have hi₀ : (1 : Fin 3) ∈ honestSet I := mem_honestSet.2 (by decide)
  refine ⟨qual_authorized params11 hI h2t (Finset.subset_univ _),
    newDKG_verifyShare_honest params11 g Finset.univ z rand A (fun _ _ => rfl),
    newDKG_reconstruct_eq_jointSecret params11 Finset.univ z rand
      (Shamir.authorized_univ params11),
    ⟨fun _ => PMF.pure ⟨Finset.univ, 0, 0⟩, fun _ out hout => ?_⟩,
    fun adv hadv => newDKG_publicKey_uniform params11 g h hbij hI hgh adv hadv,
    fun adv hadv => newDKG_realViewKeyDist_eq_simulated params11 g h hbij hgh
      (Finset.Subset.refl I) (by decide) hi₀ adv hadv⟩
  rw [PMF.mem_support_pure_iff] at hout
  subst hout
  exact Finset.subset_univ _

end NonVacuity

end PaperLib.InformationTheory.Cryptography.SecretSharing.DKG
