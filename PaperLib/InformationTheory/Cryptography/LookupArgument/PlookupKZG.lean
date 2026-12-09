module

public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Negligible
public import PaperLib.InformationTheory.Cryptography.LookupArgument.Plookup
public import PaperLib.InformationTheory.Cryptography.PolynomialCommitment.KZG
public import PaperLib.InformationTheory.Cryptography.PolynomialCommitment.KZGAsymptotic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.ZMod

/-!
# KZG Compilation and `t`-SDH Security Reduction for Plookup

This module compiles the multiplicative-subgroup Plookup Polynomial IOP from
`PaperLib.InformationTheory.Cryptography.LookupArgument.Plookup` (Gabizon–Williamson, IACR ePrint
2020/315) with the KZG polynomial commitment scheme from
`PaperLib.InformationTheory.Cryptography.PolynomialCommitment.KZG` (Kate–Zaverucha–Goldberg,
ASIACRYPT 2010), and lifts evaluation binding to the asymptotic `t`-Strong Diffie–Hellman (`TSDH`)
assumption from `PaperLib.InformationTheory.Cryptography.PolynomialCommitment.KZGAsymptotic`.

## Main definitions

- `PlookupCommitments`, `PlookupEvaluations`, `PlookupOpenings`: structured commitment,
  evaluation, and KZG opening tuples for `(f, t, h₁, h₂, Z, Q)` at `(ζ, ω * ζ)`.
- `plookupCheckEq`, `plookupKZGVerify`: Plookup algebraic check equation and KZG-compiled verifier.
- `plookupKZGCommit`, `plookupKZGEvals`, `plookupKZGOpen`: honest KZG-compiled Plookup prover.
- `plookupKZGTranscriptBindGame`, `plookupTranscriptToSDHWord`: word-level Plookup KZG
  transcript evaluation-binding game and computable strict-PPT reduction to `KZG.tSDHGame`.

## Main results

- `plookupKZG_complete`: zero-error completeness of the KZG-compiled Plookup verifier via
  `KZG.kzgScheme_evalComplete` and `plookupIOP_complete`.
- `plookupKZG_extractSDH_of_forgedEval`, `plookupKZG_extractSDH_of_forgedEval_exact`: exact
  `KZG.IsPairingSDHSolution` and `KZG.IsSDHSolution` extraction from any forged KZG opening
  against a committed polynomial via `KZG.kzgExtractSDH`.
- `plookupKZG_soundness_dichotomy`: any accepting KZG-compiled Plookup proof on committed
  degree-`≤ tSrs` polynomials either satisfies the exact subgroup check equation at `ζ` or yields
  a pairing-level `t`-SDH witness.
- `isPPTOn_plookupTranscriptToSDHWord`, `succProbability_plookupKZGTranscriptBindGame_le_tSDHGame`,
  `negligible_plookupKZGTranscriptBindGame_of_tSDH`: uniform strict-PPT zero-loss reduction from
  Plookup KZG transcript binding to `KZG.TSDH`.

## References

- A. Gabizon and Z. J. Williamson, *plookup: A simplified polynomial protocol for lookup tables*,
  IACR Cryptology ePrint Archive 2020/315 (2020), OpenAlex:W3013936684.
- A. Kate, G. M. Zaverucha, and I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*, ASIACRYPT 2010, LNCS 6477, pp. 177–194, doi:10.1007/978-3-642-17373-8_11.
- D. Boneh and X. Boyen, *Short Signatures Without Random Oracles*, EUROCRYPT 2004, LNCS 3027,
  pp. 56–73, doi:10.1007/978-3-540-24676-3_4; *Journal of Cryptology* 21(2), 149–177 (2008),
  doi:10.1007/s00145-007-9005-7.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.LookupArgument

open Polynomial Finset Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open PaperLib.InformationTheory.Cryptography.PolynomialCommitment
open scoped BigOperators ENNReal NNReal

/-! ## Layer 3a: KZG-Compiled Plookup Verifier, Completeness, and Algebraic Extraction -/

section AlgebraicKZG

/-- KZG commitments to the six Plookup polynomials `(f, t, h₁, h₂, Z, Q)`. -/
structure PlookupCommitments (G₁ : Type*) where
  /-- Commitment to witness polynomial `f`. -/
  commF : G₁
  /-- Commitment to lookup table polynomial `t`. -/
  commT : G₁
  /-- Commitment to first overlapping half `h₁` of the merged vector `s`. -/
  commH₁ : G₁
  /-- Commitment to second overlapping half `h₂` of the merged vector `s`. -/
  commH₂ : G₁
  /-- Commitment to grand-product accumulator polynomial `Z`. -/
  commZ : G₁
  /-- Commitment to subgroup quotient polynomial `Q`. -/
  commQ : G₁

/-- Claimed evaluations of the six Plookup polynomials at `ζ` and shifted point `ω * ζ`. -/
structure PlookupEvaluations (F : Type*) where
  /-- Claimed value `f(ζ)`. -/
  evalF : F
  /-- Claimed value `t(ζ)`. -/
  evalT : F
  /-- Claimed value `t(ω * ζ)`. -/
  evalTShift : F
  /-- Claimed value `h₁(ζ)`. -/
  evalH₁ : F
  /-- Claimed value `h₁(ω * ζ)`. -/
  evalH₁Shift : F
  /-- Claimed value `h₂(ζ)`. -/
  evalH₂ : F
  /-- Claimed value `h₂(ω * ζ)`. -/
  evalH₂Shift : F
  /-- Claimed value `Z(ζ)`. -/
  evalZ : F
  /-- Claimed value `Z(ω * ζ)`. -/
  evalZShift : F
  /-- Claimed value `Q(ζ)`. -/
  evalQ : F

/-- KZG opening proofs for the ten Plookup evaluations at `ζ` and `ω * ζ`. -/
structure PlookupOpenings (G₁ : Type*) where
  /-- Opening proof for `f(ζ)`. -/
  proofF : G₁
  /-- Opening proof for `t(ζ)`. -/
  proofT : G₁
  /-- Opening proof for `t(ω * ζ)`. -/
  proofTShift : G₁
  /-- Opening proof for `h₁(ζ)`. -/
  proofH₁ : G₁
  /-- Opening proof for `h₁(ω * ζ)`. -/
  proofH₁Shift : G₁
  /-- Opening proof for `h₂(ζ)`. -/
  proofH₂ : G₁
  /-- Opening proof for `h₂(ω * ζ)`. -/
  proofH₂Shift : G₁
  /-- Opening proof for `Z(ζ)`. -/
  proofZ : G₁
  /-- Opening proof for `Z(ω * ζ)`. -/
  proofZShift : G₁
  /-- Opening proof for `Q(ζ)`. -/
  proofQ : G₁

/-- Left-hand side of the Plookup algebraic check equation at challenge point `ζ`. -/
noncomputable def plookupCheckLHS {F : Type*} [Field F] (d : ℕ) (ω β γ v ζ : F)
    (e : PlookupEvaluations F) : F :=
  let l0 : F := (Lagrange.basis Finset.univ (plookupNodes d ω) 0).eval ζ
  let lLast : F := (Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1))).eval ζ
  let p1 : F := l0 * (e.evalZ - 1)
  let p2 : F := (ζ - ω ^ (d + 1)) *
    (e.evalZ * (1 + β) * (γ + e.evalF) * (γ * (1 + β) + e.evalT + β * e.evalTShift) -
      e.evalZShift * (γ * (1 + β) + e.evalH₁ + β * e.evalH₁Shift) *
        (γ * (1 + β) + e.evalH₂ + β * e.evalH₂Shift))
  let p3 : F := lLast * (e.evalH₁ - e.evalH₂Shift)
  let p4 : F := lLast * (e.evalZ - 1)
  p1 + v * p2 + v ^ 2 * p3 + v ^ 3 * p4

/-- The Plookup algebraic check equation at challenge point `ζ` given claimed evaluations `e`. -/
noncomputable abbrev plookupCheckEq {F : Type*} [Field F] (d : ℕ) (ω β γ v ζ : F)
    (e : PlookupEvaluations F) : Prop :=
  plookupCheckLHS d ω β γ v ζ e = e.evalQ * (ζ ^ (d + 2) - 1)

/-- Honest KZG commitment tuple for six Plookup polynomials `(f, t, h₁, h₂, Z, Q)`. -/
def plookupKZGCommit {F G₁ G₂ : Type*} [Field F] [AddCommGroup G₁] [Module F G₁] {tSrs : ℕ}
    (srs : KZG.SRS G₁ G₂ tSrs) (fPoly tPoly h₁Poly h₂Poly zPoly qPoly : Polynomial F) :
    PlookupCommitments G₁ where
  commF := KZG.commitPoly srs fPoly
  commT := KZG.commitPoly srs tPoly
  commH₁ := KZG.commitPoly srs h₁Poly
  commH₂ := KZG.commitPoly srs h₂Poly
  commZ := KZG.commitPoly srs zPoly
  commQ := KZG.commitPoly srs qPoly

/-- Honest evaluation tuple of six Plookup polynomials at `ζ` and `ω * ζ`. -/
def plookupKZGEvals {F : Type*} [Field F] (ω ζ : F)
    (fPoly tPoly h₁Poly h₂Poly zPoly qPoly : Polynomial F) : PlookupEvaluations F where
  evalF := fPoly.eval ζ
  evalT := tPoly.eval ζ
  evalTShift := tPoly.eval (ω * ζ)
  evalH₁ := h₁Poly.eval ζ
  evalH₁Shift := h₁Poly.eval (ω * ζ)
  evalH₂ := h₂Poly.eval ζ
  evalH₂Shift := h₂Poly.eval (ω * ζ)
  evalZ := zPoly.eval ζ
  evalZShift := zPoly.eval (ω * ζ)
  evalQ := qPoly.eval ζ

/-- `plookupCheckEq` on honest evaluations `plookupKZGEvals` is equivalent to the aggregated
subgroup polynomial identity at `ζ`. -/
theorem plookupCheckEq_honest {F : Type*} [Field F] (d : ℕ) (ω β γ v ζ : F)
    (fPoly tPoly h₁Poly h₂Poly zPoly qPoly : Polynomial F) :
    plookupCheckEq d ω β γ v ζ (plookupKZGEvals ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly) ↔
      (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).eval ζ =
        qPoly.eval ζ * (ζ ^ (d + 2) - 1) := by
  rw [eval_plookupAggPoly]
  rfl

variable {F G₁ : Type} {G₂ Gₜ : Type*}
variable [Field F]
variable [AddCommGroup G₁] [Module F G₁]
variable [AddCommGroup G₂] [Module F G₂]
variable [AddCommGroup Gₜ] [Module F Gₜ]

/-- Honest KZG opening proofs for six Plookup polynomials at `ζ` and `ω * ζ`. -/
noncomputable def plookupKZGOpen [DecidableEq Gₜ] {tSrs : ℕ} (srs : KZG.SRS G₁ G₂ tSrs)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (ω ζ : F)
    (fPoly tPoly h₁Poly h₂Poly zPoly qPoly : Polynomial F) : PlookupOpenings G₁ :=
  let sch := KZG.kzgScheme srs pair
  { proofF := (sch.openEval fPoly () ζ).proof
    proofT := (sch.openEval tPoly () ζ).proof
    proofTShift := (sch.openEval tPoly () (ω * ζ)).proof
    proofH₁ := (sch.openEval h₁Poly () ζ).proof
    proofH₁Shift := (sch.openEval h₁Poly () (ω * ζ)).proof
    proofH₂ := (sch.openEval h₂Poly () ζ).proof
    proofH₂Shift := (sch.openEval h₂Poly () (ω * ζ)).proof
    proofZ := (sch.openEval zPoly () ζ).proof
    proofZShift := (sch.openEval zPoly () (ω * ζ)).proof
    proofQ := (sch.openEval qPoly () ζ).proof }

/-- The KZG-compiled Plookup verifier: checks all ten KZG openings under `KZG.kzgScheme srs pair`
at `ζ` and `ω * ζ`, together with the Plookup algebraic check equation `plookupCheckEq`. -/
noncomputable def plookupKZGVerify [DecidableEq F] [DecidableEq Gₜ] {tSrs : ℕ}
    (srs : KZG.SRS G₁ G₂ tSrs) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (d : ℕ) (ω β γ v ζ : F)
    (comms : PlookupCommitments G₁) (evals : PlookupEvaluations F)
    (opens : PlookupOpenings G₁) : Bool :=
  let sch := KZG.kzgScheme srs pair
  sch.verifyEval comms.commF ζ evals.evalF opens.proofF &&
  sch.verifyEval comms.commT ζ evals.evalT opens.proofT &&
  sch.verifyEval comms.commT (ω * ζ) evals.evalTShift opens.proofTShift &&
  sch.verifyEval comms.commH₁ ζ evals.evalH₁ opens.proofH₁ &&
  sch.verifyEval comms.commH₁ (ω * ζ) evals.evalH₁Shift opens.proofH₁Shift &&
  sch.verifyEval comms.commH₂ ζ evals.evalH₂ opens.proofH₂ &&
  sch.verifyEval comms.commH₂ (ω * ζ) evals.evalH₂Shift opens.proofH₂Shift &&
  sch.verifyEval comms.commZ ζ evals.evalZ opens.proofZ &&
  sch.verifyEval comms.commZ (ω * ζ) evals.evalZShift opens.proofZShift &&
  sch.verifyEval comms.commQ ζ evals.evalQ opens.proofQ &&
  decide (plookupCheckEq d ω β γ v ζ evals)

/-- Completeness of `plookupKZGVerify` for any six degree-`≤ tSrs` polynomials satisfying
`PlookupSubgroupCheck` with honest quotient `qPoly = plookupQuotPoly ...`. -/
theorem plookupKZG_complete_of_subgroupCheck [DecidableEq F] [DecidableEq Gₜ]
    (g₁ : G₁) (g₂ : G₂) {tSrs d : ℕ} (α : F) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (ω β γ v ζ : F) {fPoly tPoly h₁Poly h₂Poly zPoly : Polynomial F}
    (hf : fPoly.natDegree ≤ tSrs) (ht : tPoly.natDegree ≤ tSrs)
    (hh₁ : h₁Poly.natDegree ≤ tSrs) (hh₂ : h₂Poly.natDegree ≤ tSrs)
    (hz : zPoly.natDegree ≤ tSrs)
    (hq : (plookupQuotPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).natDegree ≤ tSrs)
    (hchk : PlookupSubgroupCheck d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly) :
    let srs := KZG.honestSRS g₁ g₂ tSrs α
    let qPoly := plookupQuotPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly
    plookupKZGVerify srs pair d ω β γ v ζ
      (plookupKZGCommit srs fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
      (plookupKZGEvals ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
      (plookupKZGOpen srs pair ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly) = true := by
  intro srs qPoly
  have hcomp := KZG.kzgScheme_evalComplete g₁ g₂ tSrs α pair
  have heq : plookupCheckEq d ω β γ v ζ
      (plookupKZGEvals ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly) := by
    rw [plookupCheckEq_honest]
    have hmul := congrArg (Polynomial.eval ζ) (plookupQuotPoly_mul_vanishing (v := v) hchk)
    simpa [qPoly, eval_mul, eval_sub, eval_pow, eval_X, eval_one] using hmul.symm
  unfold plookupKZGVerify plookupKZGCommit plookupKZGEvals plookupKZGOpen
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hv : ∀ p : Polynomial F, p.natDegree ≤ tSrs → ∀ z : F,
      (KZG.kzgScheme srs pair).verifyEval (KZG.commitPoly srs p) z (p.eval z)
        ((KZG.kzgScheme srs pair).openEval p () z).proof = true := fun p hp z => by
    have h := hcomp p () z ((KZG.kzgScheme_validPoly srs pair p).mpr hp)
    simpa only [KZG.kzgScheme_commit, KZG.kzgScheme_eval] using h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, heq⟩
  · exact hv fPoly hf ζ
  · exact hv tPoly ht ζ
  · exact hv tPoly ht (ω * ζ)
  · exact hv h₁Poly hh₁ ζ
  · exact hv h₁Poly hh₁ (ω * ζ)
  · exact hv h₂Poly hh₂ ζ
  · exact hv h₂Poly hh₂ (ω * ζ)
  · exact hv zPoly hz ζ
  · exact hv zPoly hz (ω * ζ)
  · exact hv qPoly hq ζ

/-- **Headline Theorem 3a (KZG-Compiled Plookup Completeness)**: whenever every entry of
`f : Fin (d + 1) → F` lies in `Set.range t` (for `t : Fin (d + 2) → F`), `ω` is a primitive
`(d + 2)`-th root of unity, and `2 * d + 2 ≤ tSrs`, there exists a merged vector `s` whose honest
KZG commitments, evaluations, and openings verify under `plookupKZGVerify` with zero error for all
challenges `(β, γ, v, ζ)` with nonzero grand-product denominators. -/
theorem plookupKZG_complete [DecidableEq F] [DecidableEq Gₜ]
    (g₁ : G₁) (g₂ : G₂) {tSrs d : ℕ} (α : F) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    {ω : F} (hω : IsPrimitiveRoot ω (d + 2)) (htSrs : 2 * d + 2 ≤ tSrs)
    {f : Fin (d + 1) → F} {t : Fin (d + 2) → F} (hf : ∀ i : Fin (d + 1), f i ∈ Set.range t) :
    ∃ s : Fin ((d + 1) + d + 2) → F,
      ∀ (β γ v ζ : F),
        (∀ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k ≠ 0) →
        let srs := KZG.honestSRS g₁ g₂ tSrs α
        let fPoly := plookupInterp d ω (Fin.snoc f 0)
        let tPoly := plookupInterp d ω t
        let h₁Poly := plookupInterp d ω (plookupSplitH₁ s)
        let h₂Poly := plookupInterp d ω (plookupSplitH₂ s)
        let zPoly := plookupInterp d ω
          (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ)
        let qPoly := plookupQuotPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly
        plookupKZGVerify srs pair d ω β γ v ζ
          (plookupKZGCommit srs fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
          (plookupKZGEvals ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
          (plookupKZGOpen srs pair ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly) = true := by
  obtain ⟨s, hs⟩ := plookupIOP_complete hω hf
  refine ⟨s, fun β γ v ζ hden => ?_⟩
  intro srs fPoly tPoly h₁Poly h₂Poly zPoly qPoly
  have hd1 : d + 1 ≤ tSrs := by omega
  have hfD : fPoly.natDegree ≤ d + 1 := natDegree_plookupInterp_le hω _
  have htD : tPoly.natDegree ≤ d + 1 := natDegree_plookupInterp_le hω _
  have hh₁D : h₁Poly.natDegree ≤ d + 1 := natDegree_plookupInterp_le hω _
  have hh₂D : h₂Poly.natDegree ≤ d + 1 := natDegree_plookupInterp_le hω _
  have hzD : zPoly.natDegree ≤ d + 1 := natDegree_plookupInterp_le hω _
  have hqD : qPoly.natDegree ≤ tSrs :=
    (natDegree_plookupQuotPoly_le hω β γ v hfD htD hh₁D hh₂D hzD).trans htSrs
  exact plookupKZG_complete_of_subgroupCheck g₁ g₂ α pair ω β γ v ζ
    (hfD.trans hd1) (htD.trans hd1) (hh₁D.trans hd1) (hh₂D.trans hd1) (hzD.trans hd1) hqD
    (hs β γ v hden).1

/-- **Headline Theorem 3b (Forged-Evaluation `t`-SDH Extraction)**: if a prover supplies a
verifying KZG opening `(z, y', π')` with `y' ≠ p.eval z` for any committed degree-`≤ tSrs`
polynomial `C = KZG.commitPoly srs p`, then `KZG.kzgExtractSDH` extracts an exact pairing-level
`t`-SDH solution (`KZG.IsPairingSDHSolution g₁ g₂ pair α`). -/
theorem plookupKZG_extractSDH_of_forgedEval [DecidableEq Gₜ]
    (g₁ : G₁) (g₂ : G₂) {tSrs : ℕ} (α : F) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (hpair : pair g₁ g₂ ≠ 0) {p : Polynomial F} (hp : p.natDegree ≤ tSrs)
    {z y' : F} {π' : G₁} (hne : y' ≠ p.eval z)
    (hver : (KZG.kzgScheme (KZG.honestSRS g₁ g₂ tSrs α) pair).verifyEval
      (KZG.commitPoly (KZG.honestSRS g₁ g₂ tSrs α) p) z y' π' = true) :
    KZG.IsPairingSDHSolution g₁ g₂ pair α
      (KZG.kzgExtractSDH (KZG.commitPoly (KZG.honestSRS g₁ g₂ tSrs α) p) z y' π'
        (p.eval z)
        ((KZG.kzgScheme (KZG.honestSRS g₁ g₂ tSrs α) pair).openEval p () z).proof) := by
  have hcomp := KZG.kzgScheme_evalComplete g₁ g₂ tSrs α pair p () z
    ((KZG.kzgScheme_validPoly _ pair p).mpr hp)
  simp only [KZG.kzgScheme_commit, KZG.kzgScheme_eval] at hcomp
  exact KZG.kzgScheme_evaluationBindingExtract_pair g₁ g₂ tSrs α pair hpair
    (KZG.commitPoly (KZG.honestSRS g₁ g₂ tSrs α) p) z y' π' (p.eval z)
    ((KZG.kzgScheme (KZG.honestSRS g₁ g₂ tSrs α) pair).openEval p () z).proof
    hne hver hcomp

/-- Exact `G₁` `t`-SDH extraction (`KZG.IsSDHSolution`) from a forged Plookup KZG opening under
left non-degeneracy of `pair · g₂`. -/
theorem plookupKZG_extractSDH_of_forgedEval_exact [DecidableEq Gₜ]
    (g₁ : G₁) (g₂ : G₂) {tSrs : ℕ} (α : F) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (hpair : pair g₁ g₂ ≠ 0) (hleft : ∀ u : G₁, pair u g₂ = 0 → u = 0)
    {p : Polynomial F} (hp : p.natDegree ≤ tSrs)
    {z y' : F} {π' : G₁} (hne : y' ≠ p.eval z)
    (hver : (KZG.kzgScheme (KZG.honestSRS g₁ g₂ tSrs α) pair).verifyEval
      (KZG.commitPoly (KZG.honestSRS g₁ g₂ tSrs α) p) z y' π' = true) :
    KZG.IsSDHSolution g₁ α
      (KZG.kzgExtractSDH (KZG.commitPoly (KZG.honestSRS g₁ g₂ tSrs α) p) z y' π'
        (p.eval z)
        ((KZG.kzgScheme (KZG.honestSRS g₁ g₂ tSrs α) pair).openEval p () z).proof) := by
  have hcomp := KZG.kzgScheme_evalComplete g₁ g₂ tSrs α pair p () z
    ((KZG.kzgScheme_validPoly _ pair p).mpr hp)
  simp only [KZG.kzgScheme_commit, KZG.kzgScheme_eval] at hcomp
  exact KZG.kzgScheme_evaluationBindingExtract g₁ g₂ tSrs α pair hpair hleft
    (KZG.commitPoly (KZG.honestSRS g₁ g₂ tSrs α) p) z y' π' (p.eval z)
    ((KZG.kzgScheme (KZG.honestSRS g₁ g₂ tSrs α) pair).openEval p () z).proof
    hne hver hcomp

/-- **KZG-Compiled Plookup Soundness Dichotomy**: whenever `plookupKZGVerify` accepts a proof
`(evals, opens)` against honest commitments to degree-`≤ tSrs` polynomials
`(fPoly, tPoly, h₁Poly, h₂Poly, zPoly, qPoly)`, either the true polynomials satisfy the aggregated
subgroup quotient check at `ζ` (`plookupAggPoly(ζ) = qPoly(ζ) * (ζ ^ (d + 2) - 1)`), or at least
one of the ten opened evaluations is forged and yields an explicit `KZG.IsPairingSDHSolution`. -/
theorem plookupKZG_soundness_dichotomy [DecidableEq F] [DecidableEq Gₜ]
    (g₁ : G₁) (g₂ : G₂) {tSrs d : ℕ} (α : F) (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (hpair : pair g₁ g₂ ≠ 0) (ω β γ v ζ : F)
    {fPoly tPoly h₁Poly h₂Poly zPoly qPoly : Polynomial F}
    (hf : fPoly.natDegree ≤ tSrs) (ht : tPoly.natDegree ≤ tSrs)
    (hh₁ : h₁Poly.natDegree ≤ tSrs) (hh₂ : h₂Poly.natDegree ≤ tSrs)
    (hz : zPoly.natDegree ≤ tSrs) (hq : qPoly.natDegree ≤ tSrs)
    {evals : PlookupEvaluations F} {opens : PlookupOpenings G₁}
    (hver : plookupKZGVerify (KZG.honestSRS g₁ g₂ tSrs α) pair d ω β γ v ζ
      (plookupKZGCommit (KZG.honestSRS g₁ g₂ tSrs α) fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
      evals opens = true) :
    (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).eval ζ =
        qPoly.eval ζ * (ζ ^ (d + 2) - 1) ∨
      ∃ sol : F × G₁, KZG.IsPairingSDHSolution g₁ g₂ pair α sol := by
  unfold plookupKZGVerify plookupKZGCommit at hver
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hver
  rcases hver with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvF, hvT⟩, hvTs⟩, hvH₁⟩, hvH₁s⟩, hvH₂⟩, hvH₂s⟩, hvZ⟩, hvZs⟩, hvQ⟩, hchk⟩
  by_cases h1 : evals.evalF = fPoly.eval ζ
  · by_cases h2 : evals.evalT = tPoly.eval ζ
    · by_cases h3 : evals.evalTShift = tPoly.eval (ω * ζ)
      · by_cases h4 : evals.evalH₁ = h₁Poly.eval ζ
        · by_cases h5 : evals.evalH₁Shift = h₁Poly.eval (ω * ζ)
          · by_cases h6 : evals.evalH₂ = h₂Poly.eval ζ
            · by_cases h7 : evals.evalH₂Shift = h₂Poly.eval (ω * ζ)
              · by_cases h8 : evals.evalZ = zPoly.eval ζ
                · by_cases h9 : evals.evalZShift = zPoly.eval (ω * ζ)
                  · by_cases h10 : evals.evalQ = qPoly.eval ζ
                    · left
                      have heq : evals =
                          plookupKZGEvals ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly := by
                        cases evals
                        simp only [plookupKZGEvals, PlookupEvaluations.mk.injEq]
                        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
                      rw [heq] at hchk
                      exact (plookupCheckEq_honest d ω β γ v ζ fPoly tPoly h₁Poly h₂Poly zPoly
                        qPoly).mp hchk
                    · exact Or.inr ⟨_, plookupKZG_extractSDH_of_forgedEval g₁ g₂ α pair hpair
                        hq h10 hvQ⟩
                  · exact Or.inr ⟨_, plookupKZG_extractSDH_of_forgedEval g₁ g₂ α pair hpair
                      hz h9 hvZs⟩
                · exact Or.inr ⟨_, plookupKZG_extractSDH_of_forgedEval g₁ g₂ α pair hpair
                    hz h8 hvZ⟩
              · exact Or.inr ⟨_, plookupKZG_extractSDH_of_forgedEval g₁ g₂ α pair hpair
                  hh₂ h7 hvH₂s⟩
            · exact Or.inr ⟨_, plookupKZG_extractSDH_of_forgedEval g₁ g₂ α pair hpair
                hh₂ h6 hvH₂⟩
          · exact Or.inr ⟨_, plookupKZG_extractSDH_of_forgedEval g₁ g₂ α pair hpair
              hh₁ h5 hvH₁s⟩
        · exact Or.inr ⟨_, plookupKZG_extractSDH_of_forgedEval g₁ g₂ α pair hpair
            hh₁ h4 hvH₁⟩
      · exact Or.inr ⟨_, plookupKZG_extractSDH_of_forgedEval g₁ g₂ α pair hpair
          ht h3 hvTs⟩
    · exact Or.inr ⟨_, plookupKZG_extractSDH_of_forgedEval g₁ g₂ α pair hpair
        ht h2 hvT⟩
  · exact Or.inr ⟨_, plookupKZG_extractSDH_of_forgedEval g₁ g₂ α pair hpair hf h1 hvF⟩

end AlgebraicKZG

/-! ## Layer 3b: Asymptotic Strict-PPT Reduction to `KZG.TSDH` -/

section AsymptoticTSDH

/-- Word-level encoding of six Plookup commitment group elements
`(C_f, C_t, C_h₁, C_h₂, C_Z, C_Q)`. -/
abbrev PlookupCommWords : Type :=
  List Bool × List Bool × List Bool × List Bool × List Bool × List Bool

/-- Word-level encoding of one `(evaluation, proofWord)` opening slot. -/
abbrev PlookupSlotWord : Type := ℕ × List Bool

/-- Word-level encoding of the ten Plookup opening slots at `ζ` and `ω * ζ`. -/
abbrev PlookupOpenWords : Type :=
  PlookupSlotWord × PlookupSlotWord × PlookupSlotWord × PlookupSlotWord × PlookupSlotWord ×
    PlookupSlotWord × PlookupSlotWord × PlookupSlotWord × PlookupSlotWord × PlookupSlotWord

/-- Word-level output of a Plookup KZG transcript-binding adversary:
`(comms, ω, ζ, transcript₁, transcript₂)`. -/
abbrev PlookupTranscriptBreakOut : Type :=
  PlookupCommWords × ℕ × ℕ × PlookupOpenWords × PlookupOpenWords

/-- Binary/bit-string encoding of `PlookupCommWords`. -/
abbrev encPlookupCommWords : PlookupCommWords ↪ List Bool :=
  encPair encBits (encPair encBits (encPair encBits (encPair encBits (encPair encBits encBits))))

/-- Binary/bit-string encoding of one opening slot. -/
abbrev encPlookupSlotWord : PlookupSlotWord ↪ List Bool :=
  encPair encNat encBits

/-- Binary/bit-string encoding of ten opening slots. -/
abbrev encPlookupOpenWords : PlookupOpenWords ↪ List Bool :=
  encPair encPlookupSlotWord (encPair encPlookupSlotWord (encPair encPlookupSlotWord
    (encPair encPlookupSlotWord (encPair encPlookupSlotWord (encPair encPlookupSlotWord
      (encPair encPlookupSlotWord (encPair encPlookupSlotWord
        (encPair encPlookupSlotWord encPlookupSlotWord))))))))

/-- Binary/bit-string encoding of `PlookupTranscriptBreakOut`. -/
abbrev encPlookupTranscriptBreakOut : PlookupTranscriptBreakOut ↪ List Bool :=
  encPair encPlookupCommWords
    (encPair encNat (encPair encNat (encPair encPlookupOpenWords encPlookupOpenWords)))

/-- A word-level Plookup KZG transcript evaluation-binding adversary over
`P : PairingGroupFamily`. -/
abbrev PlookupKZGTranscriptBindAdversary (P : PairingGroupFamily) : Type :=
  ℕ → P.G₀.Desc × List (List Bool) × List (List Bool) → ProbComp PlookupTranscriptBreakOut

/-- Verification of a single word-level KZG opening slot `(CWord, z, (y, πWord))`. -/
def IsValidEncodedKZGSlot (P : PairingGroupFamily) (d : P.G₀.Desc) (t : ℕ)
    (α : ZMod (P.G₀.order d)) (CWord : List Bool) (z : ZMod (P.G₀.order d))
    (slot : PlookupSlotWord) : Prop :=
  let srs := KZG.honestSRS (P.G₀.generator d) (P.G₁.generator d) t α
  ∃ C π : P.G₀.Carrier d,
    CWord = P.G₀.encode d C ∧
      slot.2 = P.G₀.encode d π ∧
      (KZG.kzgScheme srs (P.pair d)).verifyEval C z (slot.1 : ZMod (P.G₀.order d)) π = true

/-- All ten KZG opening slots of a word-level Plookup transcript verify at `ζ` and `ω * ζ`. -/
def IsValidEncodedPlookupOpenings (P : PairingGroupFamily) (d : P.G₀.Desc) (t : ℕ)
    (α : ZMod (P.G₀.order d)) (comms : PlookupCommWords) (ω ζ : ℕ)
    (opens : PlookupOpenWords) : Prop :=
  let q := P.G₀.order d
  let z : ZMod q := (ζ : ZMod q)
  let zs : ZMod q := ((ω * ζ : ℕ) : ZMod q)
  let (cF, cT, cH₁, cH₂, cZ, cQ) := comms
  let (sF, sT, sTs, sH₁, sH₁s, sH₂, sH₂s, sZ, sZs, sQ) := opens
  IsValidEncodedKZGSlot P d t α cF z sF ∧
    IsValidEncodedKZGSlot P d t α cT z sT ∧
    IsValidEncodedKZGSlot P d t α cT zs sTs ∧
    IsValidEncodedKZGSlot P d t α cH₁ z sH₁ ∧
    IsValidEncodedKZGSlot P d t α cH₁ zs sH₁s ∧
    IsValidEncodedKZGSlot P d t α cH₂ z sH₂ ∧
    IsValidEncodedKZGSlot P d t α cH₂ zs sH₂s ∧
    IsValidEncodedKZGSlot P d t α cZ z sZ ∧
    IsValidEncodedKZGSlot P d t α cZ zs sZs ∧
    IsValidEncodedKZGSlot P d t α cQ z sQ

/-- Two word-level Plookup opening transcripts disagree modulo `q` on at least one of the ten
evaluation slots. -/
def PlookupOpeningsDisagree (q : ℕ) (o₁ o₂ : PlookupOpenWords) : Prop :=
  let (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10) := o₁
  let (b1, b2, b3, b4, b5, b6, b7, b8, b9, b10) := o₂
  (a1.1 : ZMod q) ≠ (b1.1 : ZMod q) ∨ (a2.1 : ZMod q) ≠ (b2.1 : ZMod q) ∨
    (a3.1 : ZMod q) ≠ (b3.1 : ZMod q) ∨ (a4.1 : ZMod q) ≠ (b4.1 : ZMod q) ∨
    (a5.1 : ZMod q) ≠ (b5.1 : ZMod q) ∨ (a6.1 : ZMod q) ≠ (b6.1 : ZMod q) ∨
    (a7.1 : ZMod q) ≠ (b7.1 : ZMod q) ∨ (a8.1 : ZMod q) ≠ (b8.1 : ZMod q) ∨
    (a9.1 : ZMod q) ≠ (b9.1 : ZMod q) ∨ (a10.1 : ZMod q) ≠ (b10.1 : ZMod q)

/-- Winning condition for Plookup KZG transcript binding: both transcripts verify all ten KZG
openings against the same commitments at `(ζ, ω * ζ)`, and they disagree modulo `q` on at least
one evaluation slot. -/
def IsEncodedPlookupKZGTranscriptBreak (P : PairingGroupFamily) (d : P.G₀.Desc) (t : ℕ)
    (α : ZMod (P.G₀.order d)) (out : PlookupTranscriptBreakOut) : Prop :=
  let (comms, ω, ζ, o₁, o₂) := out
  IsValidEncodedPlookupOpenings P d t α comms ω ζ o₁ ∧
    IsValidEncodedPlookupOpenings P d t α comms ω ζ o₂ ∧
    PlookupOpeningsDisagree (P.G₀.order d) o₁ o₂

/-- The Plookup KZG transcript evaluation-binding security game over `(P, setup, t)`. -/
noncomputable def plookupKZGTranscriptBindGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (t : P.G₀.Desc → ℕ)
    (adversary : PlookupKZGTranscriptBindAdversary P) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let out ← ProbComp.eval (adversary n (d, KZG.honestSRSWords P d (t d) α))
  letI := Classical.propDecidable
  return decide (IsEncodedPlookupKZGTranscriptBreak P d (t d) α out)

/-- Deterministic slot-selection combinator: if `a.1 % q ≠ b.1 % q`, emit the conflicting KZG
opening tuple `(c, z, a.1, a.2, b.1, b.2)`; otherwise keep `fallback`. -/
def pickMismatchSlot (q z : ℕ) (c : List Bool) (a b : PlookupSlotWord)
    (fallback : List Bool × ℕ × ℕ × List Bool × ℕ × List Bool) :
    List Bool × ℕ × ℕ × List Bool × ℕ × List Bool :=
  if decide (a.1 % q < b.1 % q) then (c, z, a.1, a.2, b.1, b.2)
  else if decide (b.1 % q < a.1 % q) then (c, z, a.1, a.2, b.1, b.2)
  else fallback

/-- Deterministic word-level extractor selecting a conflicting KZG opening slot from a Plookup
transcript-binding break. -/
def plookupTranscriptExtractWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (out : PlookupTranscriptBreakOut) : List Bool × ℕ × ℕ × List Bool × ℕ × List Bool :=
  let q := P.G₀.order d
  let ((cF, cT, cH₁, cH₂, cZ, cQ), ω, ζ, o₁, o₂) := out
  let (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10) := o₁
  let (b1, b2, b3, b4, b5, b6, b7, b8, b9, b10) := o₂
  let zs := ω * ζ
  let r10 := (cQ, ζ, a10.1, a10.2, b10.1, b10.2)
  let r9 := pickMismatchSlot q zs cZ a9 b9 r10
  let r8 := pickMismatchSlot q ζ cZ a8 b8 r9
  let r7 := pickMismatchSlot q zs cH₂ a7 b7 r8
  let r6 := pickMismatchSlot q ζ cH₂ a6 b6 r7
  let r5 := pickMismatchSlot q zs cH₁ a5 b5 r6
  let r4 := pickMismatchSlot q ζ cH₁ a4 b4 r5
  let r3 := pickMismatchSlot q zs cT a3 b3 r4
  let r2 := pickMismatchSlot q ζ cT a2 b2 r3
  pickMismatchSlot q ζ cF a1 b1 r2

/-- Deterministic word-level extractor mapping a Plookup KZG transcript-binding break directly to
a candidate `t`-SDH solution `(c, WWord)` via `KZG.evalBindExtractWord`. -/
def plookupTranscriptExtractSDHWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (out : PlookupTranscriptBreakOut) : ℕ × List Bool :=
  let q := P.G₀.order d
  let (_, z, y₁, π₁Word, y₂, π₂Word) := plookupTranscriptExtractWord P d out
  let c := (q - z % q) % q
  let invDiff := PrimeOrderGroupFamily.extractNat q y₂ 1 y₁ 0
  let diffProof := P.G₀.add (d, π₁Word, P.G₀.smul (d, q - 1, π₂Word))
  (c, P.G₀.smul (d, invDiff, diffProof))

/-- Reduction mapping any Plookup KZG transcript-binding adversary directly into a
`KZG.TSDHAdversary` with exact zero loss. -/
def plookupTranscriptToSDHWord (P : PairingGroupFamily)
    (adversary : PlookupKZGTranscriptBindAdversary P) : KZG.TSDHAdversary P :=
  fun n input => plookupTranscriptExtractSDHWord P input.1 <$> adversary n input

private def IsRawKZGBreak (P : PairingGroupFamily) (d : P.G₀.Desc) (t : ℕ)
    (α : ZMod (P.G₀.order d))
    (out : List Bool × ℕ × ℕ × List Bool × ℕ × List Bool) : Prop :=
  let (CWord, z, y₁, π₁Word, y₂, π₂Word) := out
  let srs := KZG.honestSRS (P.G₀.generator d) (P.G₁.generator d) t α
  ∃ C π₁ π₂ : P.G₀.Carrier d,
    CWord = P.G₀.encode d C ∧ π₁Word = P.G₀.encode d π₁ ∧ π₂Word = P.G₀.encode d π₂ ∧
      (y₁ : ZMod (P.G₀.order d)) ≠ (y₂ : ZMod (P.G₀.order d)) ∧
      (KZG.kzgScheme srs (P.pair d)).verifyEval C (z : ZMod (P.G₀.order d))
        (y₁ : ZMod (P.G₀.order d)) π₁ = true ∧
      (KZG.kzgScheme srs (P.pair d)).verifyEval C (z : ZMod (P.G₀.order d))
        (y₂ : ZMod (P.G₀.order d)) π₂ = true

private theorem isRawKZGBreak_of_validSlots (P : PairingGroupFamily) (d : P.G₀.Desc)
    (t : ℕ) (α : ZMod (P.G₀.order d)) {c : List Bool} {z : ℕ} {a b : PlookupSlotWord}
    (ha : IsValidEncodedKZGSlot P d t α c (z : ZMod (P.G₀.order d)) a)
    (hb : IsValidEncodedKZGSlot P d t α c (z : ZMod (P.G₀.order d)) b)
    (hne : (a.1 : ZMod (P.G₀.order d)) ≠ (b.1 : ZMod (P.G₀.order d))) :
    IsRawKZGBreak P d t α (c, z, a.1, a.2, b.1, b.2) := by
  obtain ⟨C₁, π₁, hc₁, hπ₁, hv₁⟩ := ha
  obtain ⟨C₂, π₂, hc₂, hπ₂, hv₂⟩ := hb
  have hC : C₁ = C₂ := P.G₀.encode_injective d (hc₁.symm.trans hc₂)
  subst hC
  exact ⟨C₁, π₁, π₂, hc₁, hπ₁, hπ₂, hne, hv₁, hv₂⟩

private theorem pickMismatchSlot_sound (P : PairingGroupFamily) (d : P.G₀.Desc) (t : ℕ)
    (α : ZMod (P.G₀.order d)) {c : List Bool} {z : ℕ} {a b : PlookupSlotWord}
    {fb : List Bool × ℕ × ℕ × List Bool × ℕ × List Bool}
    (ha : IsValidEncodedKZGSlot P d t α c (z : ZMod (P.G₀.order d)) a)
    (hb : IsValidEncodedKZGSlot P d t α c (z : ZMod (P.G₀.order d)) b)
    (hfb : (a.1 : ZMod (P.G₀.order d)) = (b.1 : ZMod (P.G₀.order d)) →
      IsRawKZGBreak P d t α fb) :
    IsRawKZGBreak P d t α (pickMismatchSlot (P.G₀.order d) z c a b fb) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  unfold pickMismatchSlot
  split_ifs with h1 h2
  · have hlt : a.1 % P.G₀.order d < b.1 % P.G₀.order d := of_decide_eq_true h1
    have hne : (a.1 : ZMod (P.G₀.order d)) ≠ (b.1 : ZMod (P.G₀.order d)) := by
      rw [ne_eq, ZMod.natCast_eq_natCast_iff']; omega
    exact isRawKZGBreak_of_validSlots P d t α ha hb hne
  · have hgt : b.1 % P.G₀.order d < a.1 % P.G₀.order d := of_decide_eq_true h2
    have hne : (a.1 : ZMod (P.G₀.order d)) ≠ (b.1 : ZMod (P.G₀.order d)) := by
      rw [ne_eq, ZMod.natCast_eq_natCast_iff']; omega
    exact isRawKZGBreak_of_validSlots P d t α ha hb hne
  · have hn1 : ¬ a.1 % P.G₀.order d < b.1 % P.G₀.order d := by
      intro hl; exact h1 (decide_eq_true hl)
    have hn2 : ¬ b.1 % P.G₀.order d < a.1 % P.G₀.order d := by
      intro hl; exact h2 (decide_eq_true hl)
    have heq : (a.1 : ZMod (P.G₀.order d)) = (b.1 : ZMod (P.G₀.order d)) := by
      rw [ZMod.natCast_eq_natCast_iff']; omega
    exact hfb heq

private theorem computableInPolyTime_pickMismatchSlot {α : Type} {inp : α ↪ List Bool}
    {q z : α → ℕ} {c : α → List Bool} {a b : α → PlookupSlotWord}
    {fb : α → List Bool × ℕ × ℕ × List Bool × ℕ × List Bool}
    (hq : ComputableInPolyTime q inp encNat) (hz : ComputableInPolyTime z inp encNat)
    (hc : ComputableInPolyTime c inp encBits)
    (ha : ComputableInPolyTime a inp encPlookupSlotWord)
    (hb : ComputableInPolyTime b inp encPlookupSlotWord)
    (hfb : ComputableInPolyTime fb inp KZG.encKZGEvalBindOutput) :
    ComputableInPolyTime (fun x => pickMismatchSlot (q x) (z x) (c x) (a x) (b x) (fb x))
      inp KZG.encKZGEvalBindOutput := by
  unfold pickMismatchSlot
  have ha1 : ComputableInPolyTime (fun x => (a x).1) inp encNat := ha.fst'
  have ha2 : ComputableInPolyTime (fun x => (a x).2) inp encBits := ha.snd'
  have hb1 : ComputableInPolyTime (fun x => (b x).1) inp encNat := hb.fst'
  have hb2 : ComputableInPolyTime (fun x => (b x).2) inp encBits := hb.snd'
  have hmA : ComputableInPolyTime (fun x => (a x).1 % q x) inp encNat := .binary_mod' ha1 hq
  have hmB : ComputableInPolyTime (fun x => (b x).1 % q x) inp encNat := .binary_mod' hb1 hq
  have hc1 : ComputableInPolyTime (fun x => decide ((a x).1 % q x < (b x).1 % q x)) inp encBool :=
    .binary_lt' hmA hmB
  have hc2 : ComputableInPolyTime (fun x => decide ((b x).1 % q x < (a x).1 % q x)) inp encBool :=
    .binary_lt' hmB hmA
  have hthen : ComputableInPolyTime
      (fun x => (c x, z x, (a x).1, (a x).2, (b x).1, (b x).2)) inp KZG.encKZGEvalBindOutput :=
    hc.prod (hz.prod (ha1.prod (ha2.prod (hb1.prod hb2))))
  exact ComputableInPolyTime.ite' hc1 hthen (ComputableInPolyTime.ite' hc2 hthen hfb)

/-- Deterministic polynomial-time certificate for `plookupTranscriptExtractWord`. -/
theorem computableInPolyTime_plookupTranscriptExtractWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) ×
          PlookupTranscriptBreakOut =>
        plookupTranscriptExtractWord P p.1.2.1 p.2)
      (encPair (KZG.encSRSInput P) encPlookupTranscriptBreakOut) KZG.encKZGEvalBindOutput := by
  let encIn := encPair (KZG.encSRSInput P) encPlookupTranscriptBreakOut
  unfold plookupTranscriptExtractWord
  have hq : ComputableInPolyTime (fun p => P.G₀.order p.1.2.1) encIn encNat := by fun_prop
  have hω : ComputableInPolyTime (fun p => p.2.2.1) encIn encNat := by fun_prop
  have hζ : ComputableInPolyTime (fun p => p.2.2.2.1) encIn encNat := by fun_prop
  have hzs : ComputableInPolyTime (fun p => p.2.2.1 * p.2.2.2.1) encIn encNat :=
    .binary_mul' hω hζ
  have hcF : ComputableInPolyTime (fun p => p.2.1.1) encIn encBits := by fun_prop
  have hcT : ComputableInPolyTime (fun p => p.2.1.2.1) encIn encBits := by fun_prop
  have hcH₁ : ComputableInPolyTime (fun p => p.2.1.2.2.1) encIn encBits := by fun_prop
  have hcH₂ : ComputableInPolyTime (fun p => p.2.1.2.2.2.1) encIn encBits := by fun_prop
  have hcZ : ComputableInPolyTime (fun p => p.2.1.2.2.2.2.1) encIn encBits := by fun_prop
  have hcQ : ComputableInPolyTime (fun p => p.2.1.2.2.2.2.2) encIn encBits := by fun_prop
  have ho₁ : ComputableInPolyTime (fun p => p.2.2.2.2.1) encIn encPlookupOpenWords := by fun_prop
  have ho₂ : ComputableInPolyTime (fun p => p.2.2.2.2.2) encIn encPlookupOpenWords := by fun_prop
  have ha1 := ho₁.fst'; have ht1 := ho₁.snd'
  have ha2 := ht1.fst'; have ht2 := ht1.snd'
  have ha3 := ht2.fst'; have ht3 := ht2.snd'
  have ha4 := ht3.fst'; have ht4 := ht3.snd'
  have ha5 := ht4.fst'; have ht5 := ht4.snd'
  have ha6 := ht5.fst'; have ht6 := ht5.snd'
  have ha7 := ht6.fst'; have ht7 := ht6.snd'
  have ha8 := ht7.fst'; have ht8 := ht7.snd'
  have ha9 := ht8.fst'; have ha10 := ht8.snd'
  have hb1 := ho₂.fst'; have hu1 := ho₂.snd'
  have hb2 := hu1.fst'; have hu2 := hu1.snd'
  have hb3 := hu2.fst'; have hu3 := hu2.snd'
  have hb4 := hu3.fst'; have hu4 := hu3.snd'
  have hb5 := hu4.fst'; have hu5 := hu4.snd'
  have hb6 := hu5.fst'; have hu6 := hu5.snd'
  have hb7 := hu6.fst'; have hu7 := hu6.snd'
  have hb8 := hu7.fst'; have hu8 := hu7.snd'
  have hb9 := hu8.fst'; have hb10 := hu8.snd'
  have hr10 : ComputableInPolyTime
      (fun p => (p.2.1.2.2.2.2.2, p.2.2.2.1,
        (p.2.2.2.2.1.2.2.2.2.2.2.2.2.2).1, (p.2.2.2.2.1.2.2.2.2.2.2.2.2.2).2,
        (p.2.2.2.2.2.2.2.2.2.2.2.2.2.2).1, (p.2.2.2.2.2.2.2.2.2.2.2.2.2.2).2))
      encIn KZG.encKZGEvalBindOutput :=
    hcQ.prod (hζ.prod (ha10.fst'.prod (ha10.snd'.prod (hb10.fst'.prod hb10.snd'))))
  have hr9 := computableInPolyTime_pickMismatchSlot hq hzs hcZ ha9 hb9 hr10
  have hr8 := computableInPolyTime_pickMismatchSlot hq hζ hcZ ha8 hb8 hr9
  have hr7 := computableInPolyTime_pickMismatchSlot hq hzs hcH₂ ha7 hb7 hr8
  have hr6 := computableInPolyTime_pickMismatchSlot hq hζ hcH₂ ha6 hb6 hr7
  have hr5 := computableInPolyTime_pickMismatchSlot hq hzs hcH₁ ha5 hb5 hr6
  have hr4 := computableInPolyTime_pickMismatchSlot hq hζ hcH₁ ha4 hb4 hr5
  have hr3 := computableInPolyTime_pickMismatchSlot hq hzs hcT ha3 hb3 hr4
  have hr2 := computableInPolyTime_pickMismatchSlot hq hζ hcT ha2 hb2 hr3
  exact computableInPolyTime_pickMismatchSlot hq hζ hcF ha1 hb1 hr2

/-- Deterministic polynomial-time certificate for `plookupTranscriptExtractSDHWord`. -/
theorem computableInPolyTime_plookupTranscriptExtractSDHWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) ×
          PlookupTranscriptBreakOut =>
        plookupTranscriptExtractSDHWord P p.1.2.1 p.2)
      (encPair (KZG.encSRSInput P) encPlookupTranscriptBreakOut) KZG.encTSDHOutput := by
  let encIn := encPair (KZG.encSRSInput P) encPlookupTranscriptBreakOut
  unfold plookupTranscriptExtractSDHWord
  have hd : ComputableInPolyTime (fun p => p.1.2.1) encIn P.G₀.encDesc := by fun_prop
  have hq : ComputableInPolyTime (fun p => P.G₀.order p.1.2.1) encIn encNat := by fun_prop
  have hext := computableInPolyTime_plookupTranscriptExtractWord P
  have hr1 := hext.snd'
  have hz := hr1.fst'; have hr2 := hr1.snd'
  have hy₁ := hr2.fst'; have hr3 := hr2.snd'
  have hπ₁ := hr3.fst'; have hr4 := hr3.snd'
  have hy₂ := hr4.fst'; have hπ₂ := hr4.snd'
  have hc : ComputableInPolyTime
      (fun p => (P.G₀.order p.1.2.1 - (plookupTranscriptExtractWord P p.1.2.1 p.2).2.1 %
        P.G₀.order p.1.2.1) % P.G₀.order p.1.2.1) encIn encNat :=
    .binary_mod' (.binary_sub' hq (.binary_mod' hz hq)) hq
  have hinv :=
    PrimeOrderGroupFamily.computableInPolyTime_extractNat hd hy₂ (.const 1) hy₁ (.const 0)
  have hneg := PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd
    (.binary_sub' hq (.const 1)) hπ₂
  have hdiff := PrimeOrderGroupFamily.computableInPolyTime_add_comp hd hπ₁ hneg
  have hW := PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd hinv hdiff
  exact hc.prod hW

/-- **Uniform strict-PPT preservation**: `plookupTranscriptToSDHWord P adversary` is uniform strict
PPT whenever `adversary` is. -/
theorem isPPTOn_plookupTranscriptToSDHWord (P : PairingGroupFamily)
    {adversary : PlookupKZGTranscriptBindAdversary P}
    (hA : IsPPTOn (KZG.encSRSInput P) encPlookupTranscriptBreakOut (fun x => adversary x.1 x.2)) :
    IsPPTOn (KZG.encSRSInput P) KZG.encTSDHOutput
      (fun x => plookupTranscriptToSDHWord P adversary x.1 x.2) :=
  hA.map_with (computableInPolyTime_plookupTranscriptExtractSDHWord P)

/-- Pointwise soundness of `plookupTranscriptExtractSDHWord`: every winning Plookup KZG
transcript-binding output extracts a valid `KZG.IsEncodedSDHSolution`. -/
theorem isEncodedSDHSolution_plookupTranscriptExtractSDHWord (P : PairingGroupFamily)
    (d : P.G₀.Desc) (t : ℕ) (α : ZMod (P.G₀.order d)) {out : PlookupTranscriptBreakOut}
    (hwin : IsEncodedPlookupKZGTranscriptBreak P d t α out) :
    KZG.IsEncodedSDHSolution P d α (plookupTranscriptExtractSDHWord P d out) := by
  have hraw : IsRawKZGBreak P d t α (plookupTranscriptExtractWord P d out) := by
    rcases out with ⟨⟨cF, cT, cH₁, cH₂, cZ, cQ⟩, ω, ζ,
      ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩,
      ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩⟩
    rcases hwin with ⟨⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10⟩,
      ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10⟩, hdis⟩
    unfold plookupTranscriptExtractWord
    refine pickMismatchSlot_sound P d t α ha1 hb1 fun h1 => ?_
    refine pickMismatchSlot_sound P d t α ha2 hb2 fun h2 => ?_
    refine pickMismatchSlot_sound P d t α ha3 hb3 fun h3 => ?_
    refine pickMismatchSlot_sound P d t α ha4 hb4 fun h4 => ?_
    refine pickMismatchSlot_sound P d t α ha5 hb5 fun h5 => ?_
    refine pickMismatchSlot_sound P d t α ha6 hb6 fun h6 => ?_
    refine pickMismatchSlot_sound P d t α ha7 hb7 fun h7 => ?_
    refine pickMismatchSlot_sound P d t α ha8 hb8 fun h8 => ?_
    refine pickMismatchSlot_sound P d t α ha9 hb9 fun h9 => ?_
    have h10 : (a10.1 : ZMod (P.G₀.order d)) ≠ (b10.1 : ZMod (P.G₀.order d)) := by
      rcases hdis with h | h | h | h | h | h | h | h | h | h
      · exact (h h1).elim
      · exact (h h2).elim
      · exact (h h3).elim
      · exact (h h4).elim
      · exact (h h5).elim
      · exact (h h6).elim
      · exact (h h7).elim
      · exact (h h8).elim
      · exact (h h9).elim
      · exact h
    exact isRawKZGBreak_of_validSlots P d t α ha10 hb10 h10
  rcases hext : plookupTranscriptExtractWord P d out with ⟨CWord, z, y₁, π₁Word, y₂, π₂Word⟩
  rw [hext] at hraw
  obtain ⟨C, π₁, π₂, _, rfl, rfl, hne, hv₁, hv₂⟩ := hraw
  have hqpos : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have hleft : ∀ u : P.G₀.Carrier d, P.pair d u (P.G₁.generator d) = 0 → u = 0 :=
    KZG.pair_left_nondeg_of_surj (P.G₀.smul_generator_surjective d) P.pair_generator_ne_zero
  obtain ⟨hαz, hW⟩ :=
    KZG.kzgScheme_evaluationBindingExtract (P.G₀.generator d) (P.G₁.generator d) t α
      (P.pair d) P.pair_generator_ne_zero hleft C
      (z : ZMod (P.G₀.order d)) (y₁ : ZMod (P.G₀.order d)) π₁
      (y₂ : ZMod (P.G₀.order d)) π₂ hne hv₁ hv₂
  simp only [KZG.kzgExtractSDH_apply] at hαz hW
  have hc_cast :
      (((P.G₀.order d - z % P.G₀.order d) % P.G₀.order d : ℕ) : ZMod (P.G₀.order d)) =
        -(z : ZMod (P.G₀.order d)) := by
    rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt (Nat.mod_lt z hqpos)),
      ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
  have hneg1 : (((P.G₀.order d - 1 : ℕ) : ZMod (P.G₀.order d))) = (-1 : ZMod (P.G₀.order d)) := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hqpos), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hinv_cast :
      (PrimeOrderGroupFamily.extractNat (P.G₀.order d) y₂ 1 y₁ 0 : ZMod (P.G₀.order d)) =
        ((y₂ : ZMod (P.G₀.order d)) - (y₁ : ZMod (P.G₀.order d)))⁻¹ := by
    rw [PrimeOrderGroupFamily.extractNat_cast hne.symm]
    simp
  refine ⟨((y₂ : ZMod (P.G₀.order d)) - (y₁ : ZMod (P.G₀.order d)))⁻¹ • (π₁ - π₂), ?_, ?_, ?_⟩
  · simp only [plookupTranscriptExtractSDHWord, hext]
    rw [P.G₀.smul_encode, hneg1, neg_one_smul, P.G₀.add_encode, ← sub_eq_add_neg,
      P.G₀.smul_encode, hinv_cast]
  · simpa only [plookupTranscriptExtractSDHWord, hext, hc_cast] using hαz
  · simpa only [plookupTranscriptExtractSDHWord, hext, hc_cast] using hW

private theorem bind_apply_true_le {α : Type*} (μ : PMF α) {f g : α → Game}
    (h : ∀ a, f a true ≤ g a true) : (μ.bind f) true ≤ (μ.bind g) true :=
  PMF.bind_apply_mono_on_support μ true fun a _ => h a

/-- **Exact zero-loss reduction** from Plookup KZG transcript binding to `KZG.tSDHGame`. -/
theorem succProbability_plookupKZGTranscriptBindGame_le_tSDHGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (t : P.G₀.Desc → ℕ)
    (adversary : PlookupKZGTranscriptBindAdversary P) (n : ℕ) :
    Game.succProbability (plookupKZGTranscriptBindGame P setup t adversary n) ≤
      Game.succProbability
        (KZG.tSDHGame P setup t (plookupTranscriptToSDHWord P adversary) n) := by
  refine Game.succProbability_mono ?_
  unfold plookupKZGTranscriptBindGame KZG.tSDHGame plookupTranscriptToSDHWord
  refine bind_apply_true_le (setup n) fun d => ?_
  refine bind_apply_true_le (PMF.uniformOfFintype (ZMod (P.G₀.order d))) fun α => ?_
  have hmap : (do
        let out ← (plookupTranscriptExtractSDHWord P d <$>
          adversary n (d, KZG.honestSRSWords P d (t d) α)).eval
        letI := Classical.propDecidable
        pure (decide (KZG.IsEncodedSDHSolution P d α out))) =
      (do
        let out ← (adversary n (d, KZG.honestSRSWords P d (t d) α)).eval
        letI := Classical.propDecidable
        pure (decide (KZG.IsEncodedSDHSolution P d α
          (plookupTranscriptExtractSDHWord P d out)))) := by
    rw [ProbComp.eval_map]
    exact PMF.bind_map _ _ _
  rw [hmap]
  refine bind_apply_true_le (ProbComp.eval (adversary n (d, KZG.honestSRSWords P d (t d) α)))
    fun out => ?_
  classical
  change (PMF.pure (decide (IsEncodedPlookupKZGTranscriptBreak P d (t d) α out))) true ≤
    (PMF.pure (decide (KZG.IsEncodedSDHSolution P d α
      (plookupTranscriptExtractSDHWord P d out)))) true
  simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq]
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact (h₂ (isEncodedSDHSolution_plookupTranscriptExtractSDHWord P d (t d) α h₁)).elim
  · exact zero_le
  · exact le_rfl

/-- **Asymptotic Plookup KZG transcript binding under `KZG.TSDH`**: if `KZG.TSDH P setup t` holds,
every uniform strict-PPT adversary breaks Plookup KZG transcript evaluation binding with
negligible probability. -/
theorem negligible_plookupKZGTranscriptBindGame_of_tSDH (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (t : P.G₀.Desc → ℕ)
    (hTSDH : KZG.TSDH P setup t) {adversary : PlookupKZGTranscriptBindAdversary P}
    (hA : IsPPTOn (KZG.encSRSInput P) encPlookupTranscriptBreakOut (fun x => adversary x.1 x.2)) :
    Negligible fun n =>
      Game.succProbability (plookupKZGTranscriptBindGame P setup t adversary n) :=
  negligible_of_le
    (hTSDH (plookupTranscriptToSDHWord P adversary) (isPPTOn_plookupTranscriptToSDHWord P hA))
    (succProbability_plookupKZGTranscriptBindGame_le_tSDHGame P setup t adversary)

end AsymptoticTSDH

/-! ## Concrete Non-Vacuity Witnesses (Layer 3 over `ZMod 7`) -/

section ConcreteKZGWitness

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def encUnitEmptyPlookup : Unit ↪ List Bool :=
  ⟨fun _ => [], fun _ _ _ => rfl⟩

private def zmod7GroupFamily : PrimeOrderGroupFamily where
  Desc := Unit
  encDesc := encUnitEmptyPlookup
  order _ := 7
  prime_order _ := by decide
  Carrier _ := ZMod 7
  generator _ := 1
  card_carrier _ := by simp
  generator_ne_zero _ := by decide
  encode _ x := x.val.bits
  encode_injective _ x y h := ZMod.val_injective 7 (encNat.injective h)
  add p := ((ofBits p.2.1 + ofBits p.2.2) % 7).bits
  add_encode _ x y := by simp only [ofBits_bits, ZMod.val_add]
  smul p := ((p.2.1 * ofBits p.2.2) % 7).bits
  smul_encode _ a x := by
    simp only [ofBits_bits, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  computableInPolyTime_order := .const 7
  computableInPolyTime_generator := .const (1 : ZMod 7).val.bits
  computableInPolyTime_add := by
    have hx : ComputableInPolyTime (fun p : Unit × List Bool × List Bool => ofBits p.2.1)
        (encDescBitsPair encUnitEmptyPlookup) encNat :=
      ComputableInPolyTime.bitsToNat.comp (by fun_prop)
    have hy : ComputableInPolyTime (fun p : Unit × List Bool × List Bool => ofBits p.2.2)
        (encDescBitsPair encUnitEmptyPlookup) encNat :=
      ComputableInPolyTime.bitsToNat.comp (by fun_prop)
    exact ComputableInPolyTime.binary_mod' (.binary_add' hx hy) (.const 7)
  computableInPolyTime_smul := by
    have ha : ComputableInPolyTime (fun p : Unit × ℕ × List Bool => p.2.1)
        (encPair encUnitEmptyPlookup (encPair encNat encBits)) encNat := by fun_prop
    have hx : ComputableInPolyTime (fun p : Unit × ℕ × List Bool => ofBits p.2.2)
        (encPair encUnitEmptyPlookup (encPair encNat encBits)) encNat :=
      ComputableInPolyTime.bitsToNat.comp (by fun_prop)
    exact ComputableInPolyTime.binary_mod' (.binary_mul' ha hx) (.const 7)

private noncomputable def zmod7PairingFamily : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator zmod7GroupFamily zmod7GroupFamily.self
    zmod7GroupFamily.self
    (fun _ (x y : ZMod 7) => x * y)
    (fun _ (α β : ZMod 7) => by change (α * 1) * (β * 1) = (α * β) * 1; ring)
    (fun p => ((ofBits p.2.1 * ofBits p.2.2) % 7).bits)
    (fun _ (x y : ZMod 7) => by
      dsimp only [zmod7GroupFamily, PrimeOrderGroupFamily.self]
      rw [ofBits_bits, ofBits_bits, ZMod.val_mul])
    (by
      have hx : ComputableInPolyTime (fun p : Unit × List Bool × List Bool => ofBits p.2.1)
          (encDescBitsPair encUnitEmptyPlookup) encNat :=
        ComputableInPolyTime.bitsToNat.comp (by fun_prop)
      have hy : ComputableInPolyTime (fun p : Unit × List Bool × List Bool => ofBits p.2.2)
          (encDescBitsPair encUnitEmptyPlookup) encNat :=
        ComputableInPolyTime.bitsToNat.comp (by fun_prop)
      exact ComputableInPolyTime.binary_mod' (.binary_mul' hx hy) (.const 7))

/-- Concrete Layer 3 non-vacuity witness over `ZMod 7` (`d = 1`, `ω = 2` primitive 3rd root of
unity, `t = ![1, 3, 5]`, `f = ![3, 1]`, SRS degree `tSrs = 4`, trapdoor `α = 3`, self-pairing
`LinearMap.mul (ZMod 7) (ZMod 7)`): jointly exercises `plookupKZG_complete`,
`plookupKZG_extractSDH_of_forgedEval` (concrete forged opening on `p = 0` at `z = 0`),
`isPPTOn_plookupTranscriptToSDHWord`, and
`succProbability_plookupKZGTranscriptBindGame_le_tSDHGame`. -/
example :
    let pair := LinearMap.mul (ZMod 7) (ZMod 7)
    let srs := KZG.honestSRS (1 : ZMod 7) (1 : ZMod 7) 4 (3 : ZMod 7)
    let t : Fin 3 → ZMod 7 := ![1, 3, 5]
    let f : Fin 2 → ZMod 7 := ![3, 1]
    let P := zmod7PairingFamily
    let setup : ℕ → PMF P.G₀.Desc := fun _ => PMF.pure ()
    let deg : P.G₀.Desc → ℕ := fun _ => 4
    let slot0 : PlookupSlotWord := (0, [])
    let opens0 : PlookupOpenWords :=
      (slot0, slot0, slot0, slot0, slot0, slot0, slot0, slot0, slot0, slot0)
    let A : PlookupKZGTranscriptBindAdversary P :=
      fun _ _ => pure (([], [], [], [], [], []), 2, 0, opens0, opens0)
    (∃ s : Fin 5 → ZMod 7,
      ∀ β γ v ζ : ZMod 7,
        (∀ k : Fin 2, plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k ≠ 0) →
        let fPoly := plookupInterp 1 (2 : ZMod 7) (Fin.snoc f 0)
        let tPoly := plookupInterp 1 (2 : ZMod 7) t
        let h₁Poly := plookupInterp 1 (2 : ZMod 7) (plookupSplitH₁ s)
        let h₂Poly := plookupInterp 1 (2 : ZMod 7) (plookupSplitH₂ s)
        let zPoly := plookupInterp 1 (2 : ZMod 7)
          (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ)
        let qPoly := plookupQuotPoly 1 (2 : ZMod 7) β γ v fPoly tPoly h₁Poly h₂Poly zPoly
        plookupKZGVerify srs pair 1 2 β γ v ζ
          (plookupKZGCommit srs fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
          (plookupKZGEvals (2 : ZMod 7) ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
          (plookupKZGOpen srs pair 2 ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly) = true) ∧
      KZG.IsPairingSDHSolution (1 : ZMod 7) (1 : ZMod 7) pair (3 : ZMod 7)
        (KZG.kzgExtractSDH (KZG.commitPoly srs (0 : Polynomial (ZMod 7))) (0 : ZMod 7)
          (1 : ZMod 7) (-(3 : ZMod 7)⁻¹) ((0 : Polynomial (ZMod 7)).eval 0)
          ((KZG.kzgScheme srs pair).openEval (0 : Polynomial (ZMod 7)) () 0).proof) ∧
      IsPPTOn (KZG.encSRSInput P) KZG.encTSDHOutput
        (fun x => plookupTranscriptToSDHWord P A x.1 x.2) ∧
      ∀ n, Game.succProbability (plookupKZGTranscriptBindGame P setup deg A n) ≤
        Game.succProbability
          (KZG.tSDHGame P setup deg (plookupTranscriptToSDHWord P A) n) := by
  intro pair srs t f P setup deg slot0 opens0 A
  have hω : IsPrimitiveRoot (2 : ZMod 7) 3 :=
    IsPrimitiveRoot.mk_of_lt (2 : ZMod 7) (by decide) (by decide) fun l hl1 hl2 => by
      interval_cases l <;> decide
  have hf : ∀ i : Fin 2, f i ∈ Set.range t := fun i => by
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  have hpair : pair 1 1 ≠ 0 := by decide
  have hforge : (KZG.kzgScheme srs pair).verifyEval
      (KZG.commitPoly srs (0 : Polynomial (ZMod 7))) (0 : ZMod 7) (1 : ZMod 7)
      (-(3 : ZMod 7)⁻¹) = true := by
    simp only [KZG.kzgScheme_verifyEval, KZG.commitPoly_zero, srs, KZG.honestSRS_powersG₁,
      KZG.honestSRS_powersG₂, Fin.val_zero, pow_zero, one_smul, zero_sub, decide_eq_true_eq]
    have hfin1 : ((1 : Fin 6) : ℕ) = 1 := rfl
    rw [hfin1]
    simp only [pair, LinearMap.mul_apply', pow_one, smul_eq_mul, sub_zero, mul_one,
      neg_mul, inv_mul_cancel₀ (show (3 : ZMod 7) ≠ 0 by decide)]
  have hA : IsPPTOn (KZG.encSRSInput P) encPlookupTranscriptBreakOut (fun x => A x.1 x.2) :=
    (ComputableInPolyTime.const (([], [], [], [], [], []), 2, 0, opens0, opens0)).isPPTOn
  exact ⟨plookupKZG_complete (1 : ZMod 7) (1 : ZMod 7) (3 : ZMod 7) pair hω (by omega) hf,
    plookupKZG_extractSDH_of_forgedEval (1 : ZMod 7) (1 : ZMod 7) (3 : ZMod 7) pair hpair
      (by simp) (by simp) hforge,
    isPPTOn_plookupTranscriptToSDHWord P hA,
    succProbability_plookupKZGTranscriptBindGame_le_tSDHGame P setup deg A⟩

private theorem plookupTranscriptBreak_of_trapdoor (P : PairingGroupFamily) (d : P.G₀.Desc)
    (t : ℕ) {α : ZMod (P.G₀.order d)} (hα : α ≠ 0) :
    let c0 : List Bool := P.G₀.encode d 0
    let s0 : PlookupSlotWord := (0, c0)
    let s1 : PlookupSlotWord := (1, P.G₀.encode d ((-α⁻¹) • P.G₀.generator d))
    let o1 : PlookupOpenWords := (s0, s0, s0, s0, s0, s0, s0, s0, s0, s0)
    let o2 : PlookupOpenWords := (s1, s0, s0, s0, s0, s0, s0, s0, s0, s0)
    let out : PlookupTranscriptBreakOut := ((c0, c0, c0, c0, c0, c0), 2, 0, o1, o2)
    IsEncodedPlookupKZGTranscriptBreak P d t α out ∧
      KZG.IsEncodedSDHSolution P d α (plookupTranscriptExtractSDHWord P d out) := by
  intro c0 s0 s1 o1 o2 out
  have hslot0 : ∀ z : ZMod (P.G₀.order d), IsValidEncodedKZGSlot P d t α c0 z s0 := fun z =>
    ⟨0, 0, rfl, rfl, by simp [KZG.kzgScheme_verifyEval, s0]⟩
  have hslot1 : IsValidEncodedKZGSlot P d t α c0 ((0 : ℕ) : ZMod (P.G₀.order d)) s1 := by
    refine ⟨0, (-α⁻¹) • P.G₀.generator d, rfl, rfl, ?_⟩
    simp only [KZG.kzgScheme_verifyEval, KZG.honestSRS_powersG₁, KZG.honestSRS_powersG₂,
      Fin.val_zero, pow_zero, one_smul, Nat.cast_zero, s1, Nat.cast_one, zero_smul, sub_zero,
      zero_sub, decide_eq_true_eq]
    have hfin1 : ((1 : Fin (t + 2)) : ℕ) = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    rw [hfin1, pow_one, map_neg, LinearMap.neg_apply, P.pair_generator,
      P.pair_smul_generator_smul_generator, neg_mul, inv_mul_cancel₀ hα, neg_one_smul]
  have h01 : ((0 : ℕ) : ZMod (P.G₀.order d)) ≠ ((1 : ℕ) : ZMod (P.G₀.order d)) := by simp
  have hbreak : IsEncodedPlookupKZGTranscriptBreak P d t α out :=
    ⟨⟨hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _,
        hslot0 _⟩,
      ⟨hslot1, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _,
        hslot0 _⟩,
      Or.inl h01⟩
  exact ⟨hbreak, isEncodedSDHSolution_plookupTranscriptExtractSDHWord P d t α hbreak⟩

/-- Nontrivial concrete winning Plookup KZG transcript-binding witness in `zmod7PairingFamily` at
trapdoor `α = 3`: two verifying Plookup opening transcripts for zero commitments disagree on slot 1
(`y₁ = 0`, `y₂ = 1`), and `plookupTranscriptExtractSDHWord` extracts a verified encoded `t`-SDH
solution `(0, 3⁻¹ • g₀)`. -/
example :
    ∃ out : PlookupTranscriptBreakOut,
      IsEncodedPlookupKZGTranscriptBreak zmod7PairingFamily () 4 (3 : ZMod 7) out ∧
        KZG.IsEncodedSDHSolution zmod7PairingFamily () (3 : ZMod 7)
          (plookupTranscriptExtractSDHWord zmod7PairingFamily () out) :=
  ⟨_, plookupTranscriptBreak_of_trapdoor zmod7PairingFamily () 4 (α := (3 : ZMod 7))
    (show (3 : ZMod 7) ≠ 0 by decide)⟩

/-- Concrete witness over `ZMod 7` (`d = 1`, `ω = 2` primitive 3rd root of unity) exercising
`plookup_aggCheck_sound`, `plookup_quotientCheck_sound`, and `plookupKZG_soundness_dichotomy`
on a concrete invalid `Z = 0` polynomial (failing `Z(1) = 1`). -/
example :
    let pair := LinearMap.mul (ZMod 7) (ZMod 7)
    let srs := KZG.honestSRS (1 : ZMod 7) (1 : ZMod 7) 4 (3 : ZMod 7)
    ((PMF.uniformOfFintype (ZMod 7)).toOuterMeasure
        {v : ZMod 7 | Polynomial.X ^ 3 - 1 ∣
          plookupAggPoly 1 (2 : ZMod 7) 0 0 v 0 0 0 0 0}).toReal ≤
      (3 : ℝ) / Fintype.card (ZMod 7) ∧
    ((PMF.uniformOfFintype (ZMod 7)).toOuterMeasure
        {ζ : ZMod 7 | (plookupAggPoly 1 (2 : ZMod 7) 0 0 0 0 0 0 0 0).eval ζ =
          (0 : Polynomial (ZMod 7)).eval ζ * (ζ ^ 3 - 1)}).toReal ≤
      (7 : ℝ) / Fintype.card (ZMod 7) ∧
    (∀ evals opens,
      plookupKZGVerify srs pair 1 2 0 0 0 4
        (plookupKZGCommit srs (0 : Polynomial (ZMod 7)) 0 0 0 0 0) evals opens = true →
      (plookupAggPoly 1 (2 : ZMod 7) 0 0 0 0 0 0 0 0).eval 4 =
          (0 : Polynomial (ZMod 7)).eval 4 * ((4 : ZMod 7) ^ 3 - 1) ∨
        ∃ sol : ZMod 7 × ZMod 7, KZG.IsPairingSDHSolution 1 1 pair 3 sol) := by
  intro pair srs
  have hω : IsPrimitiveRoot (2 : ZMod 7) 3 :=
    IsPrimitiveRoot.mk_of_lt (2 : ZMod 7) (by decide) (by decide) fun l hl1 hl2 => by
      interval_cases l <;> decide
  have hl0 : (Lagrange.basis Finset.univ (plookupNodes 1 (2 : ZMod 7)) 0).eval (1 : ZMod 7) =
      1 := by
    simpa [plookupNodes_apply] using Lagrange.eval_basis_self
      (plookupNodes_injective hω).injOn (Finset.mem_univ (0 : Fin 3))
  have hagg1 : (plookupAggPoly 1 (2 : ZMod 7) 0 0 0 0 0 0 0 0).eval 1 = -1 := by
    rw [eval_plookupAggPoly]
    simp [hl0]
  have hbadChk : ¬ PlookupSubgroupCheck 1 (2 : ZMod 7) 0 0 0 0 0 0 0 := by
    intro hchk
    have hev :=
      congrArg (Polynomial.eval (1 : ZMod 7)) (plookupQuotPoly_mul_vanishing (v := 0) hchk)
    simp [hagg1] at hev
  have hagg_ne : plookupAggPoly 1 (2 : ZMod 7) 0 0 0 0 0 0 0 0 ≠
      0 * (Polynomial.X ^ 3 - 1) := by
    intro h0
    have hev := congrArg (Polynomial.eval (1 : ZMod 7)) h0
    simp [hagg1] at hev
  have hdegL : (plookupAggPoly 1 (2 : ZMod 7) 0 0 0 0 0 0 0 0).natDegree ≤ 7 :=
    natDegree_plookupAggPoly_le hω 0 0 0 (by simp) (by simp) (by simp) (by simp) (by simp)
  have hpair : pair 1 1 ≠ 0 := by decide
  exact ⟨plookup_aggCheck_sound hω hbadChk,
    by simpa using plookup_quotientCheck_sound (d := 1) (maxDeg := 7) hagg_ne hdegL (by simp),
    fun evals opens hv => plookupKZG_soundness_dichotomy 1 1 3 pair hpair 2 0 0 0 4
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) hv⟩

end ConcreteKZGWitness

end PaperLib.InformationTheory.Cryptography.LookupArgument
