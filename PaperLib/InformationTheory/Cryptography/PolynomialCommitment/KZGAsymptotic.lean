module

public import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
public import CslibFrontier.Crypto.Computational.Pairing
public import PaperLib.InformationTheory.Cryptography.PolynomialCommitment.KZG

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Asymptotic Strict-PPT `t`-SDH Reduction for KZG Polynomial Commitments

This module builds Layer B on top of
`PaperLib.InformationTheory.Cryptography.PolynomialCommitment.KZG`: over any
`Cslib.Crypto.PairingGroupFamily`, it defines the word-level `t`-Strong Diffie–Hellman (`t`-SDH)
security game and assumption (Boneh–Boyen 2004/2008), the KZG evaluation-binding security game
(Kate–Zaverucha–Goldberg, ASIACRYPT 2010), and the computable word-level extractor
`evalBindToSDHWord` using `PrimeOrderGroupFamily.extractNat` (Fermat inversion modulo the prime
group order `q`).

## Main definitions

- `encSRSInput`, `encTSDHOutput`, `encKZGEvalBindOutput`: binary/unary/list bit-string encodings.
- `TSDHAdversary`, `KZGEvalBindAdversary`, `honestSRSWords`: adversary types and encoded SRS lists.
- `IsEncodedSDHSolution`, `IsEncodedKZGEvalBreak`: word-level winning predicates.
- `tSDHGame`, `TSDH`, `kzgEvalBindGame`: security games and asymptotic `t`-SDH hypothesis.
- `evalBindExtractWord`, `evalBindToSDHWord`: computable zero-loss word-level reduction.

## Main results

- `computableInPolyTime_evalBindExtractWord`: polynomial-time certificate for postprocessing.
- `isPPTOn_evalBindToSDHWord`: uniform strict-PPT preservation (requiring no computability
  assumption on `t : P.G₀.Desc → ℕ`, since SRS power lists are forwarded untouched).
- `isEncodedSDHSolution_evalBindExtractWord`: pointwise soundness of word-level extraction.
- `succProbability_kzgEvalBindGame_le_tSDHGame`: **exact zero-loss** reduction bound `≤`.
- `negligible_kzgEvalBindGame_of_tSDH`: asymptotic KZG evaluation binding under `TSDH`.

## References

- A. Kate, G. M. Zaverucha, and I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*, ASIACRYPT 2010, LNCS 6477, pp. 177–194, doi:10.1007/978-3-642-17373-8_11.
- D. Boneh and X. Boyen, *Short Signatures Without Random Oracles*, EUROCRYPT 2004, LNCS 3027,
  pp. 56–73, doi:10.1007/978-3-540-24676-3_4; *Journal of Cryptology* 21(2), 149–177 (2008),
  doi:10.1007/s00145-007-9005-7.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.PolynomialCommitment.KZG

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ## Word-Level Encodings and Games -/

/-- Encoding of the common SRS input `(n, d, powersG₀Words, powersG₁Words)` shared by the `t`-SDH
and KZG evaluation-binding games (`n` in unary, `d` via `P.G₀.encDesc`, and both power lists as
framed lists of bit-string group words). -/
abbrev encSRSInput (P : PairingGroupFamily) :
    (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) ↪ List Bool :=
  encPair encUnary (encPair P.G₀.encDesc (encPair (encList encBits) (encList encBits)))

/-- Encoding of a `t`-SDH adversary output `(c, WWord)` (`c` in binary, `WWord` as bits). -/
abbrev encTSDHOutput : (ℕ × List Bool) ↪ List Bool :=
  encPair encNat encBits

/-- Encoding of a KZG evaluation-binding adversary output
`(CWord, z, y₁, π₁Word, y₂, π₂Word)`. -/
abbrev encKZGEvalBindOutput :
    (List Bool × ℕ × ℕ × List Bool × ℕ × List Bool) ↪ List Bool :=
  encPair encBits
    (encPair encNat (encPair encNat (encPair encBits (encPair encNat encBits))))

/-- A word-level `t`-SDH adversary over `P : PairingGroupFamily`. -/
abbrev TSDHAdversary (P : PairingGroupFamily) : Type :=
  ℕ → P.G₀.Desc × List (List Bool) × List (List Bool) → ProbComp (ℕ × List Bool)

/-- A word-level KZG evaluation-binding adversary over `P : PairingGroupFamily`, outputting
`(CWord, z, y₁, π₁Word, y₂, π₂Word)`. -/
abbrev KZGEvalBindAdversary (P : PairingGroupFamily) : Type :=
  ℕ → P.G₀.Desc × List (List Bool) × List (List Bool) →
    ProbComp (List Bool × ℕ × ℕ × List Bool × ℕ × List Bool)

/-- The encoded honest SRS power lists `(powersG₀Words, powersG₁Words)` of degree bound `t` for
trapdoor `α : ZMod (P.G₀.order d)`. -/
@[expose] def honestSRSWords (P : PairingGroupFamily) (d : P.G₀.Desc) (t : ℕ)
    (α : ZMod (P.G₀.order d)) : List (List Bool) × List (List Bool) :=
  ((List.range (t + 1)).map fun j => P.G₀.encode d (α ^ j • P.G₀.generator d),
    (List.range (t + 2)).map fun j => P.G₁.encode d (α ^ j • P.G₁.generator d))

/-- Winning condition for a word-level `t`-SDH output `(c, WWord)` at parameters `d` and trapdoor
`α`: `WWord` encodes `W = (α + c)⁻¹ • g₀` with `α + c ≠ 0` in `ZMod (P.G₀.order d)`. -/
@[expose] def IsEncodedSDHSolution (P : PairingGroupFamily) (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) (out : ℕ × List Bool) : Prop :=
  ∃ W : P.G₀.Carrier d,
    out.2 = P.G₀.encode d W ∧
      IsSDHSolution (P.G₀.generator d) α ((out.1 : ZMod (P.G₀.order d)), W)

/-- Winning condition for a word-level KZG evaluation-binding output
`(CWord, z, y₁, π₁Word, y₂, π₂Word)` at parameters `d`, degree bound `t`, and trapdoor `α`:
the group words decode to `C, π₁, π₂ ∈ G₀`, `y₁ ≠ y₂ (mod q)`, and both openings verify under the
honest SRS pairing equation. -/
def IsEncodedKZGEvalBreak (P : PairingGroupFamily) (d : P.G₀.Desc) (t : ℕ)
    (α : ZMod (P.G₀.order d))
    (out : List Bool × ℕ × ℕ × List Bool × ℕ × List Bool) : Prop :=
  let (CWord, z, y₁, π₁Word, y₂, π₂Word) := out
  let srs := honestSRS (P.G₀.generator d) (P.G₁.generator d) t α
  ∃ C π₁ π₂ : P.G₀.Carrier d,
    CWord = P.G₀.encode d C ∧
      π₁Word = P.G₀.encode d π₁ ∧
      π₂Word = P.G₀.encode d π₂ ∧
      (y₁ : ZMod (P.G₀.order d)) ≠ (y₂ : ZMod (P.G₀.order d)) ∧
      (kzgScheme srs (P.pair d)).verifyEval C (z : ZMod (P.G₀.order d))
        (y₁ : ZMod (P.G₀.order d)) π₁ = true ∧
      (kzgScheme srs (P.pair d)).verifyEval C (z : ZMod (P.G₀.order d))
        (y₂ : ZMod (P.G₀.order d)) π₂ = true

/-- The `t`-Strong Diffie–Hellman (`t`-SDH) security game (Boneh–Boyen 2004/2008) over a
`PairingGroupFamily` `P`, arbitrary setup distribution `setup`, and degree bound
`t : P.G₀.Desc → ℕ`. Draws `d ← setup n` and uniform `α ← ZMod (P.G₀.order d)`, passes
`(n, d, powersG₀, powersG₁)` to `adversary`, and accepts iff its output `(c, WWord)` encodes
`(α + c)⁻¹ • g₀` with `α + c ≠ 0`. -/
@[expose] noncomputable def tSDHGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (t : P.G₀.Desc → ℕ) (adversary : TSDHAdversary P) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let out ← ProbComp.eval (adversary n (d, honestSRSWords P d (t d) α))
  letI := Classical.propDecidable
  return decide (IsEncodedSDHSolution P d α out)

/-- The asymptotic `t`-Strong Diffie–Hellman (`t`-SDH) hardness assumption for `(P, setup, t)`:
every uniform strict-PPT adversary wins `tSDHGame` with negligible probability. This is an explicit
hardness hypothesis, not an axiom. -/
@[expose]
def TSDH (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) (t : P.G₀.Desc → ℕ) : Prop :=
  ∀ adversary : TSDHAdversary P,
    IsPPTOn (encSRSInput P) encTSDHOutput (fun x => adversary x.1 x.2) →
    Negligible fun n => Game.succProbability (tSDHGame P setup t adversary n)

/-- The KZG evaluation-binding game over `(P, setup, t)`: draws `d ← setup n` and uniform
`α ← ZMod (P.G₀.order d)`, gives `adversary` the encoded honest SRS, and accepts iff it outputs a
commitment word and two distinct valid opening words at a common point `z`. -/
noncomputable def kzgEvalBindGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (t : P.G₀.Desc → ℕ) (adversary : KZGEvalBindAdversary P) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let out ← ProbComp.eval (adversary n (d, honestSRSWords P d (t d) α))
  letI := Classical.propDecidable
  return decide (IsEncodedKZGEvalBreak P d (t d) α out)

/-! ## Computable Word-Level Reduction and Exact Bound -/

/-- Deterministic word-level postprocessor converting a KZG evaluation-binding output
`(CWord, z, y₁, π₁Word, y₂, π₂Word)` into a candidate `t`-SDH solution `(c, WWord)` using
`PrimeOrderGroupFamily.extractNat` (Fermat inversion `(y₂ - y₁)^(q - 2) mod q`). -/
def evalBindExtractWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (out : List Bool × ℕ × ℕ × List Bool × ℕ × List Bool) : ℕ × List Bool :=
  let q := P.G₀.order d
  let (_, z, y₁, π₁Word, y₂, π₂Word) := out
  let c := (q - z % q) % q
  let invDiff := PrimeOrderGroupFamily.extractNat q y₂ 1 y₁ 0
  let diffProof := P.G₀.add (d, π₁Word, P.G₀.smul (d, q - 1, π₂Word))
  (c, P.G₀.smul (d, invDiff, diffProof))

/-- Reduction turning any KZG evaluation-binding adversary into a `t`-SDH adversary with exact
zero-loss success probability. -/
def evalBindToSDHWord (P : PairingGroupFamily) (adversary : KZGEvalBindAdversary P) :
    TSDHAdversary P :=
  fun n input => evalBindExtractWord P input.1 <$> adversary n input

/-- Deterministic polynomial-time certificate for `evalBindExtractWord`. -/
theorem computableInPolyTime_evalBindExtractWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) ×
          (List Bool × ℕ × ℕ × List Bool × ℕ × List Bool) =>
        evalBindExtractWord P p.1.2.1 p.2)
      (encPair (encSRSInput P) encKZGEvalBindOutput) encTSDHOutput := by
  unfold evalBindExtractWord
  have hd : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) ×
          (List Bool × ℕ × ℕ × List Bool × ℕ × List Bool) => p.1.2.1)
      (encPair (encSRSInput P) encKZGEvalBindOutput) P.G₀.encDesc := by fun_prop
  have hq : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) ×
          (List Bool × ℕ × ℕ × List Bool × ℕ × List Bool) => P.G₀.order p.1.2.1)
      (encPair (encSRSInput P) encKZGEvalBindOutput) encNat := by fun_prop
  have hz : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) ×
          (List Bool × ℕ × ℕ × List Bool × ℕ × List Bool) => p.2.2.1)
      (encPair (encSRSInput P) encKZGEvalBindOutput) encNat := by fun_prop
  have hy₁ : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) ×
          (List Bool × ℕ × ℕ × List Bool × ℕ × List Bool) => p.2.2.2.1)
      (encPair (encSRSInput P) encKZGEvalBindOutput) encNat := by fun_prop
  have hπ₁ : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) ×
          (List Bool × ℕ × ℕ × List Bool × ℕ × List Bool) => p.2.2.2.2.1)
      (encPair (encSRSInput P) encKZGEvalBindOutput) encBits := by fun_prop
  have hy₂ : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) ×
          (List Bool × ℕ × ℕ × List Bool × ℕ × List Bool) => p.2.2.2.2.2.1)
      (encPair (encSRSInput P) encKZGEvalBindOutput) encNat := by fun_prop
  have hπ₂ : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) ×
          (List Bool × ℕ × ℕ × List Bool × ℕ × List Bool) => p.2.2.2.2.2.2)
      (encPair (encSRSInput P) encKZGEvalBindOutput) encBits := by fun_prop
  have hc : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) ×
          (List Bool × ℕ × ℕ × List Bool × ℕ × List Bool) =>
        (P.G₀.order p.1.2.1 - p.2.2.1 % P.G₀.order p.1.2.1) % P.G₀.order p.1.2.1)
      (encPair (encSRSInput P) encKZGEvalBindOutput) encNat :=
    .binary_mod' (.binary_sub' hq (.binary_mod' hz hq)) hq
  have hinv : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) ×
          (List Bool × ℕ × ℕ × List Bool × ℕ × List Bool) =>
        PrimeOrderGroupFamily.extractNat (P.G₀.order p.1.2.1)
          p.2.2.2.2.2.1 1 p.2.2.2.1 0)
      (encPair (encSRSInput P) encKZGEvalBindOutput) encNat :=
    PrimeOrderGroupFamily.computableInPolyTime_extractNat hd hy₂ (.const 1) hy₁ (.const 0)
  have hneg : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) ×
          (List Bool × ℕ × ℕ × List Bool × ℕ × List Bool) =>
        P.G₀.smul (p.1.2.1, P.G₀.order p.1.2.1 - 1, p.2.2.2.2.2.2))
      (encPair (encSRSInput P) encKZGEvalBindOutput) encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd (.binary_sub' hq (.const 1)) hπ₂
  have hdiff : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) ×
          (List Bool × ℕ × ℕ × List Bool × ℕ × List Bool) =>
        P.G₀.add (p.1.2.1, p.2.2.2.2.1,
          P.G₀.smul (p.1.2.1, P.G₀.order p.1.2.1 - 1, p.2.2.2.2.2.2)))
      (encPair (encSRSInput P) encKZGEvalBindOutput) encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_add_comp hd hπ₁ hneg
  have hW : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List (List Bool) × List (List Bool)) ×
          (List Bool × ℕ × ℕ × List Bool × ℕ × List Bool) =>
        P.G₀.smul (p.1.2.1,
          PrimeOrderGroupFamily.extractNat (P.G₀.order p.1.2.1)
            p.2.2.2.2.2.1 1 p.2.2.2.1 0,
          P.G₀.add (p.1.2.1, p.2.2.2.2.1,
            P.G₀.smul (p.1.2.1, P.G₀.order p.1.2.1 - 1, p.2.2.2.2.2.2))))
      (encPair (encSRSInput P) encKZGEvalBindOutput) encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd hinv hdiff
  exact hc.prod hW

/-- **Uniform strict-PPT preservation**: `evalBindToSDHWord P adversary` is uniform strict PPT
whenever `adversary` is. Because the SRS power lists are forwarded untouched, no computability
assumption on the degree function `t` is needed. -/
theorem isPPTOn_evalBindToSDHWord (P : PairingGroupFamily)
    {adversary : KZGEvalBindAdversary P}
    (hA : IsPPTOn (encSRSInput P) encKZGEvalBindOutput (fun x => adversary x.1 x.2)) :
    IsPPTOn (encSRSInput P) encTSDHOutput
      (fun x => evalBindToSDHWord P adversary x.1 x.2) :=
  hA.map_with (computableInPolyTime_evalBindExtractWord P)

/-- Pointwise soundness of `evalBindExtractWord`: every winning KZG evaluation-binding transcript
maps to a valid encoded `t`-SDH solution. -/
theorem isEncodedSDHSolution_evalBindExtractWord (P : PairingGroupFamily)
    (d : P.G₀.Desc) (t : ℕ) (α : ZMod (P.G₀.order d))
    {out : List Bool × ℕ × ℕ × List Bool × ℕ × List Bool}
    (hwin : IsEncodedKZGEvalBreak P d t α out) :
    IsEncodedSDHSolution P d α (evalBindExtractWord P d out) := by
  rcases out with ⟨CWord, z, y₁, π₁Word, y₂, π₂Word⟩
  obtain ⟨C, π₁, π₂, _, rfl, rfl, hne, hv₁, hv₂⟩ := hwin
  have hqpos : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have hleft : ∀ u : P.G₀.Carrier d, P.pair d u (P.G₁.generator d) = 0 → u = 0 :=
    pair_left_nondeg_of_surj (P.G₀.smul_generator_surjective d) P.pair_generator_ne_zero
  obtain ⟨hαz, hW⟩ :=
    kzgScheme_evaluationBindingExtract (P.G₀.generator d) (P.G₁.generator d) t α
      (P.pair d) P.pair_generator_ne_zero hleft C
      (z : ZMod (P.G₀.order d)) (y₁ : ZMod (P.G₀.order d)) π₁
      (y₂ : ZMod (P.G₀.order d)) π₂ hne hv₁ hv₂
  simp only [kzgExtractSDH_apply] at hαz hW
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
  · simp only [evalBindExtractWord]
    rw [P.G₀.smul_encode, hneg1, neg_one_smul, P.G₀.add_encode, ← sub_eq_add_neg,
      P.G₀.smul_encode, hinv_cast]
  · simpa only [evalBindExtractWord, hc_cast] using hαz
  · simpa only [evalBindExtractWord, hc_cast] using hW

private theorem bind_apply_true_le {α : Type*} (μ : PMF α) {f g : α → Game}
    (h : ∀ a, f a true ≤ g a true) : (μ.bind f) true ≤ (μ.bind g) true :=
  PMF.bind_apply_mono_on_support μ true fun a _ => h a

/-- **Exact zero-loss reduction** from KZG evaluation binding to `t`-SDH: for every security
parameter `n` and every (even unbounded) adversary `A`, `A`'s probability of breaking KZG
evaluation binding is at most `evalBindToSDHWord P A`'s probability of solving `t`-SDH. -/
theorem succProbability_kzgEvalBindGame_le_tSDHGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (t : P.G₀.Desc → ℕ)
    (adversary : KZGEvalBindAdversary P) (n : ℕ) :
    Game.succProbability (kzgEvalBindGame P setup t adversary n) ≤
      Game.succProbability (tSDHGame P setup t (evalBindToSDHWord P adversary) n) := by
  refine Game.succProbability_mono ?_
  unfold kzgEvalBindGame tSDHGame evalBindToSDHWord
  refine bind_apply_true_le (setup n) fun d => ?_
  refine bind_apply_true_le (PMF.uniformOfFintype (ZMod (P.G₀.order d))) fun α => ?_
  have hmap : (do
        let out ← (evalBindExtractWord P d <$> adversary n (d, honestSRSWords P d (t d) α)).eval
        letI := Classical.propDecidable
        pure (decide (IsEncodedSDHSolution P d α out))) =
      (do
        let out ← (adversary n (d, honestSRSWords P d (t d) α)).eval
        letI := Classical.propDecidable
        pure (decide (IsEncodedSDHSolution P d α (evalBindExtractWord P d out)))) := by
    rw [ProbComp.eval_map]
    exact PMF.bind_map _ _ _
  rw [hmap]
  refine bind_apply_true_le (ProbComp.eval (adversary n (d, honestSRSWords P d (t d) α)))
    fun out => ?_
  classical
  change (PMF.pure (decide (IsEncodedKZGEvalBreak P d (t d) α out))) true ≤
    (PMF.pure (decide (IsEncodedSDHSolution P d α (evalBindExtractWord P d out)))) true
  simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq]
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact (h₂ (isEncodedSDHSolution_evalBindExtractWord P d (t d) α h₁)).elim
  · exact zero_le
  · exact le_rfl

/-- **Asymptotic KZG evaluation binding under `t`-SDH**: if `TSDH P setup t` holds, then every
uniform strict-PPT adversary breaks KZG evaluation binding with negligible probability. -/
theorem negligible_kzgEvalBindGame_of_tSDH (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (t : P.G₀.Desc → ℕ)
    (hTSDH : TSDH P setup t) {adversary : KZGEvalBindAdversary P}
    (hA : IsPPTOn (encSRSInput P) encKZGEvalBindOutput (fun x => adversary x.1 x.2)) :
    Negligible fun n => Game.succProbability (kzgEvalBindGame P setup t adversary n) :=
  negligible_of_le (hTSDH (evalBindToSDHWord P adversary) (isPPTOn_evalBindToSDHWord P hA))
    (succProbability_kzgEvalBindGame_le_tSDHGame P setup t adversary)

/-! ## Concrete `PairingGroupFamily` Non-Vacuity Witness -/

section ConcretePairingWitness

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def encUnitEmpty : Unit ↪ List Bool :=
  ⟨fun _ => [], fun _ _ _ => rfl⟩

private theorem computableInPolyTime_bits_of_nat {α : Type} {inp : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f inp encNat) :
    ComputableInPolyTime (fun a => (f a).bits) inp encBits :=
  hf

private def zmod11GroupFamily : PrimeOrderGroupFamily where
  Desc := Unit
  encDesc := encUnitEmpty
  order _ := 11
  prime_order _ := by decide
  Carrier _ := ZMod 11
  generator _ := 1
  card_carrier _ := by simp
  generator_ne_zero _ := by decide
  encode _ x := x.val.bits
  encode_injective _ x y h := ZMod.val_injective 11 (encNat.injective h)
  add p := ((ofBits p.2.1 + ofBits p.2.2) % 11).bits
  add_encode _ x y := by
    simp only [ofBits_bits, ZMod.val_add]
  smul p := ((p.2.1 * ofBits p.2.2) % 11).bits
  smul_encode _ a x := by
    simp only [ofBits_bits, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  computableInPolyTime_order := .const 11
  computableInPolyTime_generator := .const (1 : ZMod 11).val.bits
  computableInPolyTime_add := by
    have hx : ComputableInPolyTime
        (fun p : Unit × List Bool × List Bool => ofBits p.2.1)
        (encDescBitsPair encUnitEmpty) encNat :=
      ComputableInPolyTime.bitsToNat.comp (by fun_prop)
    have hy : ComputableInPolyTime
        (fun p : Unit × List Bool × List Bool => ofBits p.2.2)
        (encDescBitsPair encUnitEmpty) encNat :=
      ComputableInPolyTime.bitsToNat.comp (by fun_prop)
    exact computableInPolyTime_bits_of_nat (.binary_mod' (.binary_add' hx hy) (.const 11))
  computableInPolyTime_smul := by
    have ha : ComputableInPolyTime
        (fun p : Unit × ℕ × List Bool => p.2.1)
        (encPair encUnitEmpty (encPair encNat encBits)) encNat := by fun_prop
    have hx : ComputableInPolyTime
        (fun p : Unit × ℕ × List Bool => ofBits p.2.2)
        (encPair encUnitEmpty (encPair encNat encBits)) encNat :=
      ComputableInPolyTime.bitsToNat.comp (by fun_prop)
    exact computableInPolyTime_bits_of_nat (.binary_mod' (.binary_mul' ha hx) (.const 11))

private noncomputable def zmod11PairingFamily : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator zmod11GroupFamily zmod11GroupFamily.self
    zmod11GroupFamily.self
    (fun _ (x y : ZMod 11) => x * y)
    (fun _ (α β : ZMod 11) => by
      change (α * 1) * (β * 1) = (α * β) * 1
      ring)
    (fun p => ((ofBits p.2.1 * ofBits p.2.2) % 11).bits)
    (fun _ (x y : ZMod 11) => by
      dsimp only [zmod11GroupFamily, PrimeOrderGroupFamily.self]
      rw [ofBits_bits, ofBits_bits, ZMod.val_mul])
    (by
      have hx : ComputableInPolyTime
          (fun p : Unit × List Bool × List Bool => ofBits p.2.1)
          (encDescBitsPair encUnitEmpty) encNat :=
        ComputableInPolyTime.bitsToNat.comp (by fun_prop)
      have hy : ComputableInPolyTime
          (fun p : Unit × List Bool × List Bool => ofBits p.2.2)
          (encDescBitsPair encUnitEmpty) encNat :=
        ComputableInPolyTime.bitsToNat.comp (by fun_prop)
      exact computableInPolyTime_bits_of_nat (.binary_mod' (.binary_mul' hx hy) (.const 11)))

/-- Concrete `PairingGroupFamily` non-vacuity witness (additive `ZMod 11` self-pairing family with
constant setup and a concrete uniform strict-PPT adversary): jointly witnesses
`isPPTOn_evalBindToSDHWord` and `succProbability_kzgEvalBindGame_le_tSDHGame`. -/
example :
    let P := zmod11PairingFamily
    let setup : ℕ → PMF P.G₀.Desc := fun _ => PMF.pure ()
    let t : P.G₀.Desc → ℕ := fun _ => 3
    let A : KZGEvalBindAdversary P := fun _ _ => pure ([], 0, 0, [], 1, [])
    IsPPTOn (encSRSInput P) encTSDHOutput (fun x => evalBindToSDHWord P A x.1 x.2) ∧
      ∀ n, Game.succProbability (kzgEvalBindGame P setup t A n) ≤
        Game.succProbability (tSDHGame P setup t (evalBindToSDHWord P A) n) := by
  intro P setup t A
  have hA : IsPPTOn (encSRSInput P) encKZGEvalBindOutput (fun x => A x.1 x.2) :=
    (ComputableInPolyTime.const ([], 0, 0, [], 1, [])).isPPTOn
  exact ⟨isPPTOn_evalBindToSDHWord P hA,
    succProbability_kzgEvalBindGame_le_tSDHGame P setup t A⟩

private theorem kzgEvalBreak_of_trapdoor (P : PairingGroupFamily) (d : P.G₀.Desc) (t : ℕ)
    {α : ZMod (P.G₀.order d)} (hα : α ≠ 0) :
    let out : List Bool × ℕ × ℕ × List Bool × ℕ × List Bool :=
      (P.G₀.encode d 0, 0, 0, P.G₀.encode d 0, 1,
        P.G₀.encode d ((-α⁻¹) • P.G₀.generator d))
    IsEncodedKZGEvalBreak P d t α out ∧
      IsEncodedSDHSolution P d α (evalBindExtractWord P d out) := by
  intro out
  have h01 : ((0 : ℕ) : ZMod (P.G₀.order d)) ≠ ((1 : ℕ) : ZMod (P.G₀.order d)) := by
    simp
  have hbreak : IsEncodedKZGEvalBreak P d t α out := by
    refine ⟨0, 0, (-α⁻¹) • P.G₀.generator d, rfl, rfl, rfl, h01, ?_, ?_⟩
    · simp [kzgScheme_verifyEval]
    · simp only [kzgScheme_verifyEval, honestSRS_powersG₁, honestSRS_powersG₂, Fin.val_zero,
        pow_zero, one_smul, Nat.cast_zero, Nat.cast_one, zero_smul, sub_zero, zero_sub,
        decide_eq_true_eq]
      have hfin1 : ((1 : Fin (t + 2)) : ℕ) = 1 := by
        rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      rw [hfin1, pow_one, map_neg, LinearMap.neg_apply, P.pair_generator,
        P.pair_smul_generator_smul_generator, neg_mul, inv_mul_cancel₀ hα, neg_one_smul]
  exact ⟨hbreak, isEncodedSDHSolution_evalBindExtractWord P d t α hbreak⟩

/-- Nontrivial concrete winning transcript in `zmod11PairingFamily` at `α = 5`: `C = 0` opens at
`z = 0` to both `(y₁ = 0, π₁ = 0)` and `(y₂ = 1, π₂ = (-5⁻¹) • g₀ = 2)`, and `evalBindExtractWord`
extracts a verified encoded `t`-SDH solution `(0, 5⁻¹ • g₀ = 9)`. -/
example :
    ∃ out : List Bool × ℕ × ℕ × List Bool × ℕ × List Bool,
      IsEncodedKZGEvalBreak zmod11PairingFamily () 3 (5 : ZMod 11) out ∧
        IsEncodedSDHSolution zmod11PairingFamily () (5 : ZMod 11)
          (evalBindExtractWord zmod11PairingFamily () out) :=
  ⟨_, kzgEvalBreak_of_trapdoor zmod11PairingFamily () 3 (α := (5 : ZMod 11))
    (show (5 : ZMod 11) ≠ 0 by decide)⟩

end ConcretePairingWitness

end PaperLib.InformationTheory.Cryptography.PolynomialCommitment.KZG
