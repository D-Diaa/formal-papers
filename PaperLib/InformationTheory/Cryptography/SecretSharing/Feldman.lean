/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Game.Experiment

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Probability.PMF.Uniform

/-!
# Feldman Non-Interactive Verifiable Secret Sharing

This module formalizes Paul Feldman's non-interactive verifiable secret sharing (VSS) scheme
(FOCS 1987) over Shamir secret sharing (`Cslib.Crypto.Protocols.SecretSharing.Shamir`) in an
arbitrary additive module $G$ over a field $F$ (representing a cyclic group written additively,
so $c \cdot g$ corresponds to $g^c$), together with its exact discrete-logarithm reduction over
a `PrimeOrderGroupFamily`, proved under standard Lean axioms.

## Protocol overview

Given Shamir parameters `params : Shamir.Params F Party` of threshold $t$ (so any coalition of
size at least $t + 1$ is authorized), a base element $g \in G$, a secret $s \in F$, and tail
coefficients $r \in F^t$:
- The sharing polynomial is $f(X) = s + \sum_{j=1}^t r_{j-1} X^j$ with full coefficient vector
  `fullCoeffs params s r = Fin.cons s r`.
- The dealer broadcasts commitments $C_j = c_j \cdot g$ for $j \in \{0, \dots, t\}$ (`commit`)
  and sends each party $i$ its Shamir share $s_i = f(x_i)$.
- Party $i$ accepts share $v \in F$ iff $v \cdot g = \sum_{j=0}^t x_i^j \cdot C_j$
  (`verifyShare`).

## Main definitions

- `PaperLib.InformationTheory.Cryptography.SecretSharing.Feldman.fullCoeffs`: full degree-$\le t$
  coefficient vector `Fin.cons s r`.
- `PaperLib.InformationTheory.Cryptography.SecretSharing.Feldman.commit`: Feldman commitment
  vector $j \mapsto c_j \cdot g$.
- `PaperLib.InformationTheory.Cryptography.SecretSharing.Feldman.verifyShare`: non-interactive
  share verification equation.
- `PaperLib.InformationTheory.Cryptography.SecretSharing.Feldman.viewDist`, `simCommitFull`,
  `simDist`: real and simulated unauthorized-coalition view distributions.
- `PaperLib.InformationTheory.Cryptography.SecretSharing.Feldman.viewProgram`, `simProgram`:
  `ProbComp` realizations of `viewDist` and `simDist`.
- `PaperLib.InformationTheory.Cryptography.SecretSharing.Feldman.secretRecoveryExperiment`,
  `recoveryToDL`: secret-recovery security experiment and exact discrete-logarithm reduction over
  a `PrimeOrderGroupFamily`.

## Main results

- `verifyShare_honest`, `reconstruct_honest`: completeness of honest dealer shares.
- `reconstruct_smul_eq_commit_zero`, `reconstruct_eq_of_verifyShare`,
  `reconstruct_eq_secret_of_verifyShare`: unconditional algebraic binding of reconstructed
  secrets across arbitrary authorized coalitions (requiring only $g \ne 0$).
- `exists_unique_poly_of_verifyShare`: full polynomial extraction via Lagrange inversion—any
  authorized set of verified shares determines a unique polynomial $P$ of degree $< t + 1$ whose
  coefficients commit to $C$ and whose evaluations characterize `verifyShare` for every party.
- `simCommitFull_zero`, `verifyShare_simCommitFull`, `simCommitFull_eq_commit`: algebraic
  properties of Lagrange-interpolated simulated commitments.
- `viewDist_eq_simDist`, `viewDist_eq_of_smul_eq`, `advantage_viewDist_eq_simDist`,
  `distAdvantage_viewProgram_simProgram`, `distAdvantage_viewProgram_eq_simProgram`: zero-error
  simulation of unauthorized views from $s \cdot g$ alone.
- `eval_secretRecoveryExperiment_eq_eval_dlExperiment`,
  `succProbability_secretRecoveryExperiment_eq_dlAdvantage`: exact reduction from secret recovery
  in Feldman VSS over a `PrimeOrderGroupFamily` to discrete logarithm (`dlAdvantage`).

## Scope and modeling boundaries

- **Non-interactive cryptographic core**: this module formalizes the non-interactive sharing,
  commitment, verification, algebraic binding, polynomial extraction, and view-simulation layer
  (`commit`, `verifyShare`, `viewDist`, `simDist`). The 1-round broadcast complaint and dealer
  disqualification wrapper used under honest majority ($2t < n$) against an active malicious dealer
  is outside scope.
- **Concrete fixed-group ideal-uniform DL reduction**: `secretRecoveryExperiment` and
  `recoveryToDL` establish an exact fixed-group equality against `dlAdvantage` using ideal uniform
  sampling (`$ᵗ`) at a fixed `d : F.Desc`, rather than a fair-coin word-level `IsPPTOn` wrapper
  connecting to asymptotic `PrimeOrderGroupFamily.DiscreteLog setup`.

## References

- P. Feldman, *A Practical Scheme for Non-interactive Verifiable Secret Sharing*,
  28th Annual Symposium on Foundations of Computer Science (SFCS 1987), IEEE, pp. 427–438,
  doi:10.1109/sfcs.1987.4.
- B. Chor, S. Goldwasser, S. Micali, and B. Awerbuch, *Verifiable Secret Sharing and Achieving
  Simultaneity in the Presence of Faults*, 26th Annual Symposium on Foundations of Computer
  Science (SFCS 1985), IEEE, pp. 383–395, doi:10.1109/sfcs.1985.64.
- A. Shamir, *How to Share a Secret*, Communications of the ACM 22(11) (1979), pp. 612–613,
  doi:10.1145/359168.359176.
- R. Cramer, I. B. Damgård, and J. B. Nielsen, *Secure Multiparty Computation and Secret
  Sharing*, Cambridge University Press (2015), doi:10.1017/cbo9781107337756.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.SecretSharing.Feldman

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal

/-! ### Layer A: General Algebraic Layer -/

section Algebraic

variable {F Party G : Type*} [Field F] [Fintype Party] [AddCommGroup G] [Module F G]

/-- Full coefficient vector `(s, r₀, …, r_{t-1})` of the degree-`≤ threshold` Shamir sharing
polynomial. -/
@[expose] def fullCoeffs (params : Shamir.Params F Party) (s : F)
    (r : Shamir.Randomness params) : Fin (params.threshold + 1) → F :=
  Fin.cons s r

@[simp] theorem fullCoeffs_zero (params : Shamir.Params F Party) (s : F)
    (r : Shamir.Randomness params) :
    fullCoeffs params s r 0 = s := by
  simp [fullCoeffs]

@[simp] theorem fullCoeffs_succ (params : Shamir.Params F Party) (s : F)
    (r : Shamir.Randomness params) (j : Fin params.threshold) :
    fullCoeffs params s r j.succ = r j := by
  simp [fullCoeffs]

/-- The `j`-th coefficient of the Shamir sharing polynomial equals `fullCoeffs params s r j`. -/
theorem sharingPolynomial_coeff_eq_fullCoeffs (params : Shamir.Params F Party) (s : F)
    (r : Shamir.Randomness params) (j : Fin (params.threshold + 1)) :
    (Shamir.Polynomial.sharingPolynomial s
      (Shamir.Polynomial.tailPolynomial params.threshold r)).coeff j =
      fullCoeffs params s r j := by
  refine Fin.cases ?_ ?_ j
  · simp [fullCoeffs, Shamir.Polynomial.coeff_zero_sharingPolynomial]
  · intro k
    simp [fullCoeffs, Shamir.Polynomial.sharingPolynomial, Polynomial.coeff_X_mul,
      Shamir.Polynomial.tailPolynomial_coeff]

/-- Party `i`'s Shamir share equals the explicit polynomial expansion in `fullCoeffs`. -/
theorem sharingPoly_eval_eq_sum_fullCoeffs (params : Shamir.Params F Party) (s : F)
    (r : Shamir.Randomness params) (i : Party) :
    Shamir.share params r s i =
      ∑ j : Fin (params.threshold + 1),
        (params.point i) ^ (j : ℕ) * fullCoeffs params s r j := by
  let P := Shamir.Polynomial.sharingPolynomial s
    (Shamir.Polynomial.tailPolynomial params.threshold r)
  have hdeg : P.natDegree < params.threshold + 1 :=
    Nat.lt_succ_of_le (Shamir.Polynomial.natDegree_sharingPolynomial_le s _
      (Shamir.Polynomial.tailPolynomial_degree_lt params.threshold r))
  change P.eval (params.point i) = _
  rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sharingPolynomial_coeff_eq_fullCoeffs, mul_comm]

/-- Feldman's public commitment vector `C_j = c_j • g` for `j : Fin (params.threshold + 1)`. -/
@[expose] def commit (params : Shamir.Params F Party) (g : G) (s : F)
    (r : Shamir.Randomness params) : Fin (params.threshold + 1) → G :=
  fun j => fullCoeffs params s r j • g

@[simp] theorem commit_zero (params : Shamir.Params F Party) (g : G) (s : F)
    (r : Shamir.Randomness params) :
    commit params g s r 0 = s • g := by
  simp [commit]

@[simp] theorem commit_succ (params : Shamir.Params F Party) (g : G) (s : F)
    (r : Shamir.Randomness params) (j : Fin params.threshold) :
    commit params g s r j.succ = r j • g := by
  simp [commit]

/-- Feldman's non-interactive share verification equation: party `i` accepts `shareVal` against
commitments `C` iff `shareVal • g = ∑ j, x_i^j • C_j`. -/
@[expose] def verifyShare (params : Shamir.Params F Party) (g : G)
    (C : Fin (params.threshold + 1) → G) (i : Party) (shareVal : F) : Prop :=
  shareVal • g =
    ∑ j : Fin (params.threshold + 1), (params.point i) ^ (j : ℕ) • C j

/-! #### Completeness -/

/-- **Completeness** (Feldman 1987): every share generated honestly by the dealer passes
`verifyShare` against the dealer's commitment vector. -/
theorem verifyShare_honest (params : Shamir.Params F Party) (g : G) (s : F)
    (r : Shamir.Randomness params) (i : Party) :
    verifyShare params g (commit params g s r) i (Shamir.share params r s i) := by
  rw [verifyShare, sharingPoly_eval_eq_sum_fullCoeffs, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [commit, mul_smul]

/-- Every authorized coalition reconstructs the dealer's secret `s` from honest shares. -/
theorem reconstruct_honest (params : Shamir.Params F Party) (s : F)
    (r : Shamir.Randomness params) {S : Finset Party} (hS : Shamir.authorized params S) :
    Shamir.reconstruct params S (fun i : S => Shamir.share params r s i) = s :=
  Shamir.reconstruct_share_eq_secret params r s hS

/-! #### Unconditional Algebraic Binding and Polynomial Extraction -/

/-- **Commitment-zero binding identity**: for any commitment vector `C`, any authorized coalition
`S`, and any share vector `σ` passing `verifyShare` against `C`, the reconstructed scalar
satisfies `(reconstruct params S σ) • g = C 0`. -/
theorem reconstruct_smul_eq_commit_zero (params : Shamir.Params F Party) (g : G)
    (C : Fin (params.threshold + 1) → G) {S : Finset Party} (hS : Shamir.authorized params S)
    (σ : S → F) (hver : ∀ i : S, verifyShare params g C i (σ i)) :
    (Shamir.reconstruct params S σ) • g = C 0 := by
  let x : S → F := fun i => params.point i
  let w : S → F := Shamir.Polynomial.lagrangeWeightAtZero x
  have hrec : Shamir.reconstruct params S σ = ∑ i : S, σ i * w i :=
    Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero x σ
  have hstep :
      (Shamir.reconstruct params S σ) • g =
        ∑ j : Fin (params.threshold + 1),
          (∑ i : S, (x i) ^ (j : ℕ) * w i) • C j := by
    rw [hrec, Finset.sum_smul]
    calc
      ∑ i : S, (σ i * w i) • g
          = ∑ i : S, w i • (σ i • g) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_comm, mul_smul]
      _ = ∑ i : S, w i • ∑ j : Fin (params.threshold + 1), (x i) ^ (j : ℕ) • C j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hver i]
      _ = ∑ i : S, ∑ j : Fin (params.threshold + 1), ((x i) ^ (j : ℕ) * w i) • C j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_comm, mul_smul]
      _ = ∑ j : Fin (params.threshold + 1), ∑ i : S, ((x i) ^ (j : ℕ) * w i) • C j :=
            Finset.sum_comm
      _ = ∑ j : Fin (params.threshold + 1), (∑ i : S, (x i) ^ (j : ℕ) * w i) • C j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_smul]
  rw [hstep]
  have hx_inj : Function.Injective x := params.point_injective.comp Subtype.val_injective
  have hcoeff : ∀ j : Fin (params.threshold + 1),
      ∑ i : S, (x i) ^ (j : ℕ) * w i = if j = 0 then 1 else 0 := by
    intro j
    have hdeg : ((Polynomial.X : Polynomial F) ^ (j : ℕ)).degree < Fintype.card S := by
      rw [Polynomial.degree_X_pow, Fintype.card_coe]
      exact_mod_cast lt_of_lt_of_le j.isLt hS
    have hre := Shamir.Polynomial.reconstruct_eq_constantCoeff_of_eval_eq hx_inj hdeg
    rw [Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero] at hre
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at hre
    rw [hre, Polynomial.constantCoeff_apply, Polynomial.coeff_X_pow]
    by_cases hj : j = 0
    · subst hj
      simp
    · have hjne : (0 : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      simp only [hjne, hj, ↓reduceIte]
  calc
    ∑ j : Fin (params.threshold + 1), (∑ i : S, (x i) ^ (j : ℕ) * w i) • C j
        = ∑ j : Fin (params.threshold + 1), (if j = 0 then (1 : F) else 0) • C j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hcoeff j]
    _ = C 0 := by simp

/-- **Unconditional cross-coalition binding** (Feldman 1987): when `g ≠ 0`, any two authorized
coalitions whose shares pass `verifyShare` against the same commitment vector `C` reconstruct
the exact same secret. -/
theorem reconstruct_eq_of_verifyShare (params : Shamir.Params F Party) {g : G} (hg : g ≠ 0)
    (C : Fin (params.threshold + 1) → G)
    {S₁ S₂ : Finset Party} (hS₁ : Shamir.authorized params S₁) (hS₂ : Shamir.authorized params S₂)
    (σ₁ : S₁ → F) (σ₂ : S₂ → F)
    (hver₁ : ∀ i : S₁, verifyShare params g C i (σ₁ i))
    (hver₂ : ∀ i : S₂, verifyShare params g C i (σ₂ i)) :
    Shamir.reconstruct params S₁ σ₁ = Shamir.reconstruct params S₂ σ₂ := by
  apply smul_left_injective F hg
  dsimp only
  rw [reconstruct_smul_eq_commit_zero params g C hS₁ σ₁ hver₁,
    reconstruct_smul_eq_commit_zero params g C hS₂ σ₂ hver₂]

/-- When `g ≠ 0` and `C 0 = s • g` (in particular for `C = commit params g s r`), any authorized
coalition with verified shares reconstructs `s`. -/
theorem reconstruct_eq_secret_of_verifyShare (params : Shamir.Params F Party) {g : G} (hg : g ≠ 0)
    (C : Fin (params.threshold + 1) → G) {s : F} (hC0 : C 0 = s • g)
    {S : Finset Party} (hS : Shamir.authorized params S)
    (σ : S → F) (hver : ∀ i : S, verifyShare params g C i (σ i)) :
    Shamir.reconstruct params S σ = s := by
  apply smul_left_injective F hg
  dsimp only
  rw [reconstruct_smul_eq_commit_zero params g C hS σ hver, hC0]

private theorem interpolate_coeff_smul_eq_commit [DecidableEq Party]
    (params : Shamir.Params F Party) (g : G) (C : Fin (params.threshold + 1) → G)
    {T : Finset Party} (hT : T.card = params.threshold + 1)
    (σ : T → F) (hver : ∀ i : T, verifyShare params g C i (σ i))
    (j : Fin (params.threshold + 1)) :
    (Lagrange.interpolate (Finset.univ : Finset T) (fun i : T => params.point i) σ).coeff j • g =
      C j := by
  let x : T → F := fun i => params.point i
  have hx_inj : Set.InjOn x (Finset.univ : Finset T) :=
    (params.point_injective.comp Subtype.val_injective).injOn
  have hPcoeff :
      (Lagrange.interpolate (Finset.univ : Finset T) x σ).coeff j =
        ∑ i : T, σ i * (Lagrange.basis (Finset.univ : Finset T) x i).coeff j := by
    simp [Lagrange.interpolate, Polynomial.coeff_C_mul]
  rw [hPcoeff, Finset.sum_smul]
  have hswap :
      ∑ i : T, (σ i * (Lagrange.basis (Finset.univ : Finset T) x i).coeff j) • g =
        ∑ k : Fin (params.threshold + 1),
          (∑ i : T,
            (x i) ^ (k : ℕ) * (Lagrange.basis (Finset.univ : Finset T) x i).coeff j) • C k := by
    calc
      ∑ i : T, (σ i * (Lagrange.basis (Finset.univ : Finset T) x i).coeff j) • g
          = ∑ i : T, (Lagrange.basis (Finset.univ : Finset T) x i).coeff j • (σ i • g) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_comm, mul_smul]
      _ = ∑ i : T, (Lagrange.basis (Finset.univ : Finset T) x i).coeff j •
            ∑ k : Fin (params.threshold + 1), (x i) ^ (k : ℕ) • C k := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hver i]
      _ = ∑ i : T, ∑ k : Fin (params.threshold + 1),
            ((x i) ^ (k : ℕ) * (Lagrange.basis (Finset.univ : Finset T) x i).coeff j) • C k := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_comm, mul_smul]
      _ = ∑ k : Fin (params.threshold + 1), ∑ i : T,
            ((x i) ^ (k : ℕ) * (Lagrange.basis (Finset.univ : Finset T) x i).coeff j) • C k :=
            Finset.sum_comm
      _ = ∑ k : Fin (params.threshold + 1),
            (∑ i : T, (x i) ^ (k : ℕ) *
              (Lagrange.basis (Finset.univ : Finset T) x i).coeff j) • C k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_smul]
  rw [hswap]
  have hdelta : ∀ k : Fin (params.threshold + 1),
      ∑ i : T, (x i) ^ (k : ℕ) * (Lagrange.basis (Finset.univ : Finset T) x i).coeff j =
        if k = j then 1 else 0 := by
    intro k
    have hdeg :
        ((Polynomial.X : Polynomial F) ^ (k : ℕ)).degree < (Finset.univ : Finset T).card := by
      rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_coe, hT]
      exact_mod_cast k.isLt
    have hinterp := Lagrange.eq_interpolate hx_inj hdeg
    have hcoeff_eq := congrArg (fun p : Polynomial F => p.coeff j) hinterp
    have hlhs :
        (Lagrange.interpolate (Finset.univ : Finset T) x
          (fun i : T => ((Polynomial.X : Polynomial F) ^ (k : ℕ)).eval (x i))).coeff j =
          ∑ i : T, (x i) ^ (k : ℕ) * (Lagrange.basis (Finset.univ : Finset T) x i).coeff j := by
      simp [Lagrange.interpolate, -map_pow, Polynomial.coeff_C_mul]
    rw [← hlhs, ← hcoeff_eq, Polynomial.coeff_X_pow]
    by_cases hkj : k = j
    · subst hkj
      simp
    · have hne : (j : ℕ) ≠ (k : ℕ) := fun h => hkj (Fin.ext h.symm)
      simp [hkj, hne]
  calc
    ∑ k : Fin (params.threshold + 1),
        (∑ i : T, (x i) ^ (k : ℕ) * (Lagrange.basis (Finset.univ : Finset T) x i).coeff j) • C k
        = ∑ k : Fin (params.threshold + 1), (if k = j then (1 : F) else 0) • C k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hdelta k]
    _ = C j := by simp

/-- **Full polynomial extraction via Lagrange inversion** (Feldman 1987): when `g ≠ 0`, any
authorized coalition `S` with verified shares against `C` uniquely determines a polynomial `P`
of degree `< params.threshold + 1` whose coefficients commit to `C` (`C j = P.coeff j • g`) and
whose evaluations completely characterize `verifyShare` for every party `i : Party`. -/
theorem exists_unique_poly_of_verifyShare (params : Shamir.Params F Party) {g : G} (hg : g ≠ 0)
    (C : Fin (params.threshold + 1) → G) {S : Finset Party} (hS : Shamir.authorized params S)
    (σ : S → F) (hver : ∀ i : S, verifyShare params g C i (σ i)) :
    ∃! P : Polynomial F,
      P.degree < (params.threshold + 1 : WithBot ℕ) ∧
      (∀ j : Fin (params.threshold + 1), C j = P.coeff j • g) ∧
      (∀ (i : Party) (v : F), verifyShare params g C i v ↔ v = P.eval (params.point i)) := by
  classical
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
  let σT : T → F := fun i => σ ⟨i.1, hTS i.2⟩
  have hverT : ∀ i : T, verifyShare params g C i (σT i) := fun i => hver ⟨i.1, hTS i.2⟩
  let x : T → F := fun i => params.point i
  have hx_inj : Set.InjOn x (Finset.univ : Finset T) :=
    (params.point_injective.comp Subtype.val_injective).injOn
  let P : Polynomial F := Lagrange.interpolate (Finset.univ : Finset T) x σT
  have hPdeg : P.degree < (params.threshold + 1 : WithBot ℕ) := by
    have hlt := Lagrange.degree_interpolate_lt σT hx_inj
    rwa [Finset.card_univ, Fintype.card_coe, hTcard] at hlt
  have hC : ∀ j : Fin (params.threshold + 1), C j = P.coeff j • g := fun j =>
    (interpolate_coeff_smul_eq_commit params g C hTcard σT hverT j).symm
  have hchar : ∀ (i : Party) (v : F),
      verifyShare params g C i v ↔ v = P.eval (params.point i) := by
    intro i v
    have hPnat : P.natDegree < params.threshold + 1 := by
      by_cases hP0 : P = 0
      · simp [hP0]
      · rw [Polynomial.degree_eq_natDegree hP0] at hPdeg
        exact_mod_cast hPdeg
    have hrhs :
        ∑ j : Fin (params.threshold + 1), (params.point i) ^ (j : ℕ) • C j =
          P.eval (params.point i) • g := by
      rw [Polynomial.eval_eq_sum_range' hPnat, Finset.sum_range, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hC j, mul_comm, mul_smul]
    rw [verifyShare, hrhs, (smul_left_injective F hg).eq_iff]
  refine ⟨P, ⟨hPdeg, hC, hchar⟩, ?_⟩
  rintro Q ⟨hQdeg, hQC, -⟩
  ext n
  by_cases hn : n < params.threshold + 1
  · let j : Fin (params.threshold + 1) := ⟨n, hn⟩
    apply smul_left_injective F hg
    dsimp only
    rw [← hQC j, hC j]
  · have hPzero : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_degree_lt <|
      lt_of_lt_of_le hPdeg (by exact_mod_cast le_of_not_gt hn)
    have hQzero : Q.coeff n = 0 := Polynomial.coeff_eq_zero_of_degree_lt <|
      lt_of_lt_of_le hQdeg (by exact_mod_cast le_of_not_gt hn)
    rw [hPzero, hQzero]

/-! #### Zero-Error View Simulation and Discrete-Logarithm Privacy -/

/-- Real view distribution of a coalition `I` in Feldman VSS for secret `s`: the public commitment
vector together with the Shamir shares of parties in `I` under uniform tail randomness. -/
noncomputable def viewDist [Fintype F] (params : Shamir.Params F Party) (g : G)
    (I : Finset Party) (s : F) :
    PMF ((Fin (params.threshold + 1) → G) × (I → F)) :=
  (PMF.uniformOfFintype (Shamir.Randomness params)).map fun r =>
    (commit params g s r, fun i : I => Shamir.share params r s i)

/-- Simulated Feldman commitment vector reconstructed in the exponent from the secret commitment
`S : G` and simulated shares `σ : J → F` on a set `J` of parties via Lagrange interpolation on
`J ∪ {0}`. -/
noncomputable def simCommitFull [DecidableEq Party] (params : Shamir.Params F Party) (g : G)
    (J : Finset Party) (S : G) (σ : J → F) : Fin (params.threshold + 1) → G :=
  fun j =>
    ((Lagrange.basis (Finset.insertNone J) params.pointOrZero none).coeff j) • S +
      ∑ l : J,
        (((Lagrange.basis (Finset.insertNone J) params.pointOrZero (some l.1)).coeff j) *
          σ l) • g

/-- The `0`-th simulated commitment always equals `S`. -/
@[simp] theorem simCommitFull_zero [DecidableEq Party] (params : Shamir.Params F Party) (g : G)
    (J : Finset Party) (S : G) (σ : J → F) :
    simCommitFull params g J S σ 0 = S := by
  have hnone :
      (Lagrange.basis (Finset.insertNone J) params.pointOrZero none).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, ← params.pointOrZero_none]
    exact Lagrange.eval_basis_self params.pointOrZero_injective.injOn
      (Finset.mem_insertNone.mpr (by simp))
  have hsome : ∀ l : J,
      (Lagrange.basis (Finset.insertNone J) params.pointOrZero (some l.1)).coeff 0 = 0 := by
    intro l
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hmem : (none : Option Party) ∈ Finset.insertNone J :=
      Finset.mem_insertNone.mpr (by simp)
    simpa only [Shamir.Params.pointOrZero_none] using
      Lagrange.eval_basis_of_ne (v := params.pointOrZero) (Option.some_ne_none l.1) hmem
  simp [simCommitFull, hnone, hsome]

/-- For `|J| ≤ params.threshold`, every simulated share `σ l` passes `verifyShare` against the
simulated commitment vector `simCommitFull params g J S σ` for any `S : G`. -/
theorem verifyShare_simCommitFull [DecidableEq Party] (params : Shamir.Params F Party) (g : G)
    {J : Finset Party} (hJ : J.card ≤ params.threshold) (S : G) (σ : J → F) (l : J) :
    verifyShare params g (simCommitFull params g J S σ) l (σ l) := by
  have hdeg_basis : ∀ o ∈ Finset.insertNone J,
      (Lagrange.basis (Finset.insertNone J) params.pointOrZero o).natDegree <
        params.threshold + 1 := by
    intro o ho
    have hd := Lagrange.degree_basis params.pointOrZero_injective.injOn ho
    rw [Finset.card_insertNone, Nat.add_sub_cancel] at hd
    have hnat : (Lagrange.basis (Finset.insertNone J) params.pointOrZero o).natDegree = J.card :=
      Polynomial.natDegree_eq_of_degree_eq_some hd
    omega
  have heval_sum : ∀ o ∈ Finset.insertNone J,
      ∑ j : Fin (params.threshold + 1),
          (params.point l) ^ (j : ℕ) *
            (Lagrange.basis (Finset.insertNone J) params.pointOrZero o).coeff j =
        (Lagrange.basis (Finset.insertNone J) params.pointOrZero o).eval (params.point l) := by
    intro o ho
    rw [Polynomial.eval_eq_sum_range' (hdeg_basis o ho), Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hnone_mem : (none : Option Party) ∈ Finset.insertNone J :=
    Finset.mem_insertNone.mpr (by simp)
  have hsome_mem : ∀ m : J, (some m.1 : Option Party) ∈ Finset.insertNone J := fun m =>
    Finset.mem_insertNone.mpr (by simp)
  have hnone_eval :
      (Lagrange.basis (Finset.insertNone J) params.pointOrZero none).eval (params.point l) = 0 := by
    rw [← params.pointOrZero_some l.1]
    exact Lagrange.eval_basis_of_ne (v := params.pointOrZero)
      (Option.some_ne_none l.1).symm (hsome_mem l)
  have hsome_eval : ∀ m : J,
      (Lagrange.basis (Finset.insertNone J) params.pointOrZero (some m.1)).eval
          (params.point l) = if m = l then 1 else 0 := by
    intro m
    rw [← params.pointOrZero_some l.1]
    by_cases hml : m = l
    · subst hml
      simp only [↓reduceIte]
      exact Lagrange.eval_basis_self params.pointOrZero_injective.injOn (hsome_mem m)
    · have hne : (some m.1 : Option Party) ≠ some l.1 :=
        fun h => hml (Subtype.ext (Option.some.inj h))
      simp only [hml, ↓reduceIte]
      exact Lagrange.eval_basis_of_ne (v := params.pointOrZero) hne (hsome_mem l)
  rw [verifyShare]
  symm
  calc
    ∑ j : Fin (params.threshold + 1), (params.point l) ^ (j : ℕ) • simCommitFull params g J S σ j
        = (∑ j : Fin (params.threshold + 1),
            ((params.point l) ^ (j : ℕ) *
              (Lagrange.basis (Finset.insertNone J) params.pointOrZero none).coeff j) • S) +
          ∑ j : Fin (params.threshold + 1), ∑ m : J,
            (((params.point l) ^ (j : ℕ) *
              (Lagrange.basis (Finset.insertNone J) params.pointOrZero (some m.1)).coeff j) *
              σ m) • g := by
          simp only [simCommitFull, smul_add, Finset.sum_add_distrib, Finset.smul_sum, mul_smul,
            mul_assoc]
    _ = ((∑ j : Fin (params.threshold + 1),
            (params.point l) ^ (j : ℕ) *
              (Lagrange.basis (Finset.insertNone J) params.pointOrZero none).coeff j) • S) +
          ∑ m : J,
            ((∑ j : Fin (params.threshold + 1),
              (params.point l) ^ (j : ℕ) *
                (Lagrange.basis (Finset.insertNone J) params.pointOrZero (some m.1)).coeff j) *
              σ m) • g := by
          rw [← Finset.sum_smul, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.sum_smul, Finset.sum_mul]
    _ = (0 : F) • S + ∑ m : J, ((if m = l then (1 : F) else 0) * σ m) • g := by
          rw [heval_sum none hnone_mem, hnone_eval]
          refine congrArg ((0 : F) • S + ·) ?_
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [heval_sum (some m.1) (hsome_mem m), hsome_eval m]
    _ = σ l • g := by simp

/-- On any set `J` with `params.threshold ≤ J.card`, `simCommitFull` applied to `s • g` and the
honest shares on `J` reproduces the exact real commitment vector `commit params g s r`. -/
theorem simCommitFull_eq_commit [DecidableEq Party] (params : Shamir.Params F Party) (g : G)
    {J : Finset Party} (hJ : params.threshold ≤ J.card) (s : F) (r : Shamir.Randomness params) :
    simCommitFull params g J (s • g) (fun l : J => Shamir.share params r s l) =
      commit params g s r := by
  let P := Shamir.Polynomial.sharingPolynomial s
    (Shamir.Polynomial.tailPolynomial params.threshold r)
  have hPdeg : P.degree < (Finset.insertNone J).card := by
    rw [Finset.card_insertNone]
    have hlt := Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ s
      params.threshold r
    exact lt_of_lt_of_le hlt (by exact_mod_cast Nat.succ_le_succ hJ)
  have hinterp :
      Lagrange.interpolate (Finset.insertNone J) params.pointOrZero
          (fun o => P.eval (params.pointOrZero o)) = P :=
    (Lagrange.eq_interpolate params.pointOrZero_injective.injOn hPdeg).symm
  funext j
  have hcoeff := congrArg (fun p : Polynomial F => p.coeff j) hinterp
  have hlhs :
      (Lagrange.interpolate (Finset.insertNone J) params.pointOrZero
          (fun o => P.eval (params.pointOrZero o))).coeff j =
        (Lagrange.basis (Finset.insertNone J) params.pointOrZero none).coeff j * s +
          ∑ l : J,
            (Lagrange.basis (Finset.insertNone J) params.pointOrZero (some l.1)).coeff j *
              Shamir.share params r s l := by
    have hP0 : P.eval 0 = s := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Shamir.Polynomial.coeff_zero_sharingPolynomial]
    simp only [Lagrange.interpolate, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_insertNone,
      Shamir.Params.pointOrZero_none, Shamir.Params.pointOrZero_some, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, hP0, mul_comm s]
    rw [add_right_inj, ← Finset.sum_attach J, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, mul_comm]
    rfl
  rw [hlhs, sharingPolynomial_coeff_eq_fullCoeffs] at hcoeff
  rw [commit, ← hcoeff, add_smul, mul_smul, Finset.sum_smul]
  rfl

private noncomputable def extendCoalition (params : Shamir.Params F Party)
    (I : Finset Party) (hI : I.card ≤ params.threshold) : Finset Party :=
  Classical.choose
    (Finset.exists_superset_card_eq hI (le_of_lt params.threshold_lt_card))

private theorem subset_extendCoalition (params : Shamir.Params F Party)
    (I : Finset Party) (hI : I.card ≤ params.threshold) :
    I ⊆ extendCoalition params I hI :=
  (Classical.choose_spec
    (Finset.exists_superset_card_eq hI (le_of_lt params.threshold_lt_card))).1

private theorem card_extendCoalition (params : Shamir.Params F Party)
    (I : Finset Party) (hI : I.card ≤ params.threshold) :
    (extendCoalition params I hI).card = params.threshold :=
  (Classical.choose_spec
    (Finset.exists_superset_card_eq hI (le_of_lt params.threshold_lt_card))).2

/-- Simulator distribution for an unauthorized coalition `I` (`|I| ≤ params.threshold`) given only
the group element `S : G` (without knowledge of the discrete logarithm `s`): extend `I` to a set
`J` of size `params.threshold`, sample uniform shares `σ : J → F`, output the interpolated
commitments `simCommitFull params g J S σ` together with `σ|_I`. -/
noncomputable def simDist [Fintype F] [DecidableEq Party] (params : Shamir.Params F Party) (g : G)
    (I : Finset Party) (hI : I.card ≤ params.threshold) (S : G) :
    PMF ((Fin (params.threshold + 1) → G) × (I → F)) :=
  (PMF.uniformOfFintype (extendCoalition params I hI → F)).map fun σ =>
    (simCommitFull params g (extendCoalition params I hI) S σ,
      fun i : I => σ ⟨i.1, subset_extendCoalition params I hI i.2⟩)

private theorem share_restrict_bijective [Finite F] (params : Shamir.Params F Party)
    {J : Finset Party} (hJ : J.card = params.threshold) (s : F) :
    Function.Bijective (fun (r : Shamir.Randomness params) (l : J) =>
      Shamir.share params r s l) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hsurj : Function.Surjective (fun (r : Shamir.Randomness params) (l : J) =>
      Shamir.share params r s l) := fun σ =>
    ⟨Shamir.interpCoeffs params J hJ.le s σ,
      funext (Shamir.share_interpCoeffs params J hJ.le s σ)⟩
  have hcard : Fintype.card (Shamir.Randomness params) = Fintype.card (J → F) := by
    simp [Shamir.Randomness, hJ]
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩

/-- **Zero-error view simulation** (Feldman 1987): for every unauthorized coalition `I`
(`I.card ≤ params.threshold`) and every secret `s : F`, the real Feldman view distribution
`viewDist params g I s` is identically equal to the simulated distribution
`simDist params g I hI (s • g)`, which depends on `s` solely through `s • g`. -/
theorem viewDist_eq_simDist [Fintype F] [DecidableEq Party] (params : Shamir.Params F Party)
    (g : G) (I : Finset Party) (hI : I.card ≤ params.threshold) (s : F) :
    viewDist params g I s = simDist params g I hI (s • g) := by
  let J := extendCoalition params I hI
  have hIJ : I ⊆ J := subset_extendCoalition params I hI
  have hJcard : J.card = params.threshold := card_extendCoalition params I hI
  have hbij := share_restrict_bijective params hJcard s
  change (PMF.uniformOfFintype (Shamir.Randomness params)).bind
      (fun r => PMF.pure (commit params g s r, fun i : I => Shamir.share params r s i)) =
    (PMF.uniformOfFintype (J → F)).bind
      (fun σ => PMF.pure (simCommitFull params g J (s • g) σ, fun i : I => σ ⟨i.1, hIJ i.2⟩))
  refine PMF.uniformOfFintype_bind_bijective hbij fun r => ?_
  congr 1
  exact Prod.ext (simCommitFull_eq_commit params g hJcard.ge s r).symm rfl

/-- Any two secrets with equal commitment `s₀ • g = s₁ • g` induce identically distributed
Feldman views on every unauthorized coalition `I`. -/
theorem viewDist_eq_of_smul_eq [Fintype F] (params : Shamir.Params F Party)
    (g : G) (I : Finset Party) (hI : I.card ≤ params.threshold) {s₀ s₁ : F}
    (hs : s₀ • g = s₁ • g) :
    viewDist params g I s₀ = viewDist params g I s₁ := by
  classical
  rw [viewDist_eq_simDist params g I hI s₀, viewDist_eq_simDist params g I hI s₁, hs]

/-- For any distinguisher `D` (at the `PMF` / `Game` level), the distinguishing advantage between
real Feldman views for `s₀` and `s₁` equals the advantage between simulated views driven solely by
`s₀ • g` and `s₁ • g`. -/
theorem advantage_viewDist_eq_simDist [Fintype F] [DecidableEq Party]
    (params : Shamir.Params F Party) (g : G) (I : Finset Party) (hI : I.card ≤ params.threshold)
    (s₀ s₁ : F) (D : (Fin (params.threshold + 1) → G) × (I → F) → Game) :
    Game.advantage ((viewDist params g I s₀).bind D) ((viewDist params g I s₁).bind D) =
      Game.advantage ((simDist params g I hI (s₀ • g)).bind D)
        ((simDist params g I hI (s₁ • g)).bind D) := by
  rw [viewDist_eq_simDist params g I hI s₀, viewDist_eq_simDist params g I hI s₁]

end Algebraic

/-! #### `ProbComp` View Programs and Distinguishing Advantage -/

section Programs

variable {F Party G : Type} [Field F] [Fintype F] [Fintype Party] [AddCommGroup G] [Module F G]

/-- Probabilistic program sampling a real Feldman view `(commit, shares|_I)` for secret `s`. -/
noncomputable def viewProgram (params : Shamir.Params F Party) (g : G)
    (I : Finset Party) (s : F) :
    ProbComp ((Fin (params.threshold + 1) → G) × (I → F)) := do
  let r ← $ᵗ Shamir.Randomness params
  return (commit params g s r, fun i : I => Shamir.share params r s i)

@[simp] theorem eval_viewProgram (params : Shamir.Params F Party) (g : G)
    (I : Finset Party) (s : F) :
    ProbComp.eval (viewProgram params g I s) = viewDist params g I s := by
  simp [viewProgram, viewDist, PMF.map]

/-- Probabilistic program simulating an unauthorized coalition `I`'s Feldman view given only
`S : G`. -/
noncomputable def simProgram [DecidableEq Party] (params : Shamir.Params F Party) (g : G)
    (I : Finset Party) (hI : I.card ≤ params.threshold) (S : G) :
    ProbComp ((Fin (params.threshold + 1) → G) × (I → F)) := do
  let σ ← $ᵗ (extendCoalition params I hI → F)
  return (simCommitFull params g (extendCoalition params I hI) S σ,
    fun i : I => σ ⟨i.1, subset_extendCoalition params I hI i.2⟩)

@[simp] theorem eval_simProgram [DecidableEq Party] (params : Shamir.Params F Party) (g : G)
    (I : Finset Party) (hI : I.card ≤ params.threshold) (S : G) :
    ProbComp.eval (simProgram params g I hI S) = simDist params g I hI S := by
  simp [simProgram, simDist, PMF.map]

/-- Every distinguisher has zero advantage distinguishing the real Feldman view program from the
simulator program supplied with `s • g`. -/
theorem distAdvantage_viewProgram_simProgram [DecidableEq Party] (params : Shamir.Params F Party)
    (g : G) (I : Finset Party) (hI : I.card ≤ params.threshold) (s : F)
    (D : (Fin (params.threshold + 1) → G) × (I → F) → Experiment) :
    distAdvantage (viewProgram params g I s) (simProgram params g I hI (s • g)) D = 0 :=
  distAdvantage_eq_zero_of_eval_eq
    (by rw [eval_viewProgram, eval_simProgram, viewDist_eq_simDist]) D

/-- Any distinguisher's advantage between real Feldman views for `s₀` and `s₁` equals its advantage
between the simulator views driven solely by `s₀ • g` and `s₁ • g`. -/
theorem distAdvantage_viewProgram_eq_simProgram [DecidableEq Party]
    (params : Shamir.Params F Party) (g : G) (I : Finset Party) (hI : I.card ≤ params.threshold)
    (s₀ s₁ : F) (D : (Fin (params.threshold + 1) → G) × (I → F) → Experiment) :
    distAdvantage (viewProgram params g I s₀) (viewProgram params g I s₁) D =
      distAdvantage (simProgram params g I hI (s₀ • g))
        (simProgram params g I hI (s₁ • g)) D := by
  simp only [distAdvantage, Experiment.advantage, ProbComp.eval_bind, eval_viewProgram,
    eval_simProgram, viewDist_eq_simDist params g I hI]

end Programs

/-! ### Layer B: `PrimeOrderGroupFamily` Discrete-Logarithm Secret-Recovery Reduction -/

section DiscreteLogReduction

/-- Secret-recovery security experiment for Feldman VSS over a prime-order group `F.Carrier d`:
sample a uniform secret `s ← ZMod (F.order d)`, generate the real Feldman view for coalition `I`,
and accept iff adversary `A` outputs `s`. -/
noncomputable def secretRecoveryExperiment (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type} [Fintype Party]
    (params : Shamir.Params (ZMod (F.order d)) Party) (I : Finset Party)
    (A : (Fin (params.threshold + 1) → F.Carrier d) × (I → ZMod (F.order d)) →
      ProbComp (ZMod (F.order d))) : Experiment := do
  let s ← $ᵗ ZMod (F.order d)
  let view ← viewProgram params (F.generator d) I s
  let guess ← A view
  return guess = s

/-- Exact discrete-logarithm reduction from a Feldman VSS secret-recovery adversary `A` for an
unauthorized coalition `I`: on DL challenge `S = s • g`, simulate `I`'s Feldman view via
`simProgram` and forward it to `A`. -/
noncomputable def recoveryToDL (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type} [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod (F.order d)) Party)
    (I : Finset Party) (hI : I.card ≤ params.threshold)
    (A : (Fin (params.threshold + 1) → F.Carrier d) × (I → ZMod (F.order d)) →
      ProbComp (ZMod (F.order d)))
    (S : F.Carrier d) : ProbComp (ZMod (F.order d)) := do
  let view ← simProgram params (F.generator d) I hI S
  A view

/-- The output distribution of `secretRecoveryExperiment` coincides identically with the output
distribution of `dlExperiment` for `recoveryToDL`. -/
theorem eval_secretRecoveryExperiment_eq_eval_dlExperiment (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type} [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod (F.order d)) Party)
    (I : Finset Party) (hI : I.card ≤ params.threshold)
    (A : (Fin (params.threshold + 1) → F.Carrier d) × (I → ZMod (F.order d)) →
      ProbComp (ZMod (F.order d))) :
    ProbComp.eval (secretRecoveryExperiment F d params I A) =
      ProbComp.eval (dlExperiment (F.order d) (F.generator d)
        (recoveryToDL F d params I hI A)) := by
  simp only [secretRecoveryExperiment, dlExperiment, recoveryToDL, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind]
  refine congrArg (PMF.uniformOfFintype (ZMod (F.order d))).bind (funext fun s => ?_)
  rw [eval_viewProgram, eval_simProgram, viewDist_eq_simDist params (F.generator d) I hI s]

/-- **Exact DL secret-recovery reduction** (Feldman 1987): for any unauthorized coalition `I` and
any adversary `A`, `A`'s secret-recovery probability in Feldman VSS over `F.Carrier d` equals the
discrete-logarithm advantage of `recoveryToDL F d params I hI A`. -/
theorem succProbability_secretRecoveryExperiment_eq_dlAdvantage (F : PrimeOrderGroupFamily)
    (d : F.Desc) {Party : Type} [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod (F.order d)) Party)
    (I : Finset Party) (hI : I.card ≤ params.threshold)
    (A : (Fin (params.threshold + 1) → F.Carrier d) × (I → ZMod (F.order d)) →
      ProbComp (ZMod (F.order d))) :
    Experiment.succProbability (secretRecoveryExperiment F d params I A) =
      dlAdvantage (F.order d) (F.generator d) (recoveryToDL F d params I hI A) := by
  simp only [Experiment.succProbability, dlAdvantage]
  rw [eval_secretRecoveryExperiment_eq_eval_dlExperiment F d params I hI A]

end DiscreteLogReduction

/-! ### Unconditional Non-Vacuity Witness -/

/-- Concrete instantiation on `Cslib.Crypto.schnorrGroups` with `p = 23`, `q = 11`, `g = 2`,
`Party = Fin 5`, `threshold = 2`, and `point i = i + 1` in `ZMod 11`, jointly witnessing
completeness, cross-coalition binding (`S₁ = {0, 1, 2}`, `S₂ = {2, 3, 4}`), full polynomial
extraction, exact view simulation (`I = {0, 1}`), and the exact DL reduction. -/
example :
    ∃ (d : schnorrGroups.Desc)
      (params : Shamir.Params (ZMod (schnorrGroups.order d)) (Fin 5))
      (s : ZMod (schnorrGroups.order d))
      (r : Shamir.Randomness params)
      (S₁ S₂ I : Finset (Fin 5))
      (hI : I.card ≤ params.threshold),
      (∀ i : Fin 5,
        verifyShare params (schnorrGroups.generator d)
          (commit params (schnorrGroups.generator d) s r) i (Shamir.share params r s i)) ∧
      Shamir.reconstruct params S₁ (fun i : S₁ => Shamir.share params r s i) =
        Shamir.reconstruct params S₂ (fun i : S₂ => Shamir.share params r s i) ∧
      (∃! P : Polynomial (ZMod (schnorrGroups.order d)),
        P.degree < (params.threshold + 1 : WithBot ℕ) ∧
        (∀ j : Fin (params.threshold + 1),
          commit params (schnorrGroups.generator d) s r j =
            P.coeff j • schnorrGroups.generator d) ∧
        (∀ (i : Fin 5) (v : ZMod (schnorrGroups.order d)),
          verifyShare params (schnorrGroups.generator d)
            (commit params (schnorrGroups.generator d) s r) i v ↔
            v = P.eval (params.point i))) ∧
      viewDist params (schnorrGroups.generator d) I s =
        simDist params (schnorrGroups.generator d) I hI (s • schnorrGroups.generator d) ∧
      (∀ A,
        Experiment.succProbability (secretRecoveryExperiment schnorrGroups d params I A) =
          dlAdvantage (schnorrGroups.order d) (schnorrGroups.generator d)
            (recoveryToDL schnorrGroups d params I hI A)) := by
  let d : schnorrGroups.Desc :=
    ⟨(23, 11, 2),
      { prime_modulus := by decide
        prime_order := by decide
        one_lt_generator := by decide
        generator_lt := by decide
        generator_pow := by decide }⟩
  let params : Shamir.Params (ZMod (schnorrGroups.order d)) (Fin 5) :=
    { threshold := 2
      threshold_lt_card := by decide
      point := fun i => (i.val + 1 : ZMod 11)
      point_injective := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | cases hij
      point_nonzero := by
        intro i
        change (i.val + 1 : ZMod 11) ≠ 0
        fin_cases i <;> decide }
  let s : ZMod (schnorrGroups.order d) := (7 : ZMod 11)
  let r : Shamir.Randomness params := ![(3 : ZMod 11), (5 : ZMod 11)]
  let S₁ : Finset (Fin 5) := {0, 1, 2}
  let S₂ : Finset (Fin 5) := {2, 3, 4}
  let I : Finset (Fin 5) := {0, 1}
  have hS₁ : Shamir.authorized params S₁ := by rw [Shamir.authorized]; decide
  have hS₂ : Shamir.authorized params S₂ := by rw [Shamir.authorized]; decide
  have hI : I.card ≤ params.threshold := by decide
  have hhonest : ∀ i : Fin 5,
      verifyShare params (schnorrGroups.generator d)
        (commit params (schnorrGroups.generator d) s r) i (Shamir.share params r s i) :=
    verifyShare_honest params (schnorrGroups.generator d) s r
  refine ⟨d, params, s, r, S₁, S₂, I, hI, hhonest, ?_, ?_, ?_, ?_⟩
  · exact reconstruct_eq_of_verifyShare params (schnorrGroups.generator_ne_zero d)
      (commit params (schnorrGroups.generator d) s r) hS₁ hS₂
      (fun i : S₁ => Shamir.share params r s i) (fun i : S₂ => Shamir.share params r s i)
      (fun i => hhonest i.1) (fun i => hhonest i.1)
  · exact exists_unique_poly_of_verifyShare params (schnorrGroups.generator_ne_zero d)
      (commit params (schnorrGroups.generator d) s r) hS₁
      (fun i : S₁ => Shamir.share params r s i) (fun i => hhonest i.1)
  · exact viewDist_eq_simDist params (schnorrGroups.generator d) I hI s
  · intro A
    exact succProbability_secretRecoveryExperiment_eq_dlAdvantage schnorrGroups d params I hI A

end PaperLib.InformationTheory.Cryptography.SecretSharing.Feldman
