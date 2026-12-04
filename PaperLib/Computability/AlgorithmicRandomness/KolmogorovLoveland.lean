/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.AlgorithmicRandomness.UniversalTest
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding

import TauCeti.Computability.RE

/-!
# Kolmogorov–Loveland Randomness

This module develops nonmonotonic Kolmogorov–Loveland betting strategies on binary Cantor space
`ℕ → Bool`, Kolmogorov–Loveland randomness (`Computability.IsKolmogorovLovelandRandom`), the
inclusion of Martin-Löf random sequences inside Kolmogorov–Loveland random sequences, and the
non-randomness of computable sequences, proved unconditionally under standard Lean axioms:

- Sequence join and parity splitting (`Computability.seqJoin`, `Computability.seqEven`,
  `Computability.seqOdd`) with equational and injectivity API.
- Nonmonotonic read-once partial recursive betting strategies (`Computability.KLBettingStrategy`),
  step-by-step execution state (`Computability.KLBettingStrategy.state`), unbounded capital success
  (`Computability.KLBettingStrategy.SucceedsOn`), and Kolmogorov–Loveland randomness
  (`Computability.IsKolmogorovLovelandRandom`).
- Inclusion `IsMartinLofRandom X → IsKolmogorovLovelandRandom X` via finite-fuel execution trees
  and discrete cylinder conservation, together with existence and computable non-randomness
  witnesses.

## Main definitions

* `Computability.seqJoin`, `Computability.seqEven`, `Computability.seqOdd`: binary Cantor-space
  parity interleaving and even/odd projections.
* `Computability.KLBettingStrategy`, `Computability.KLBettingStrategy.state`,
  `Computability.KLBettingStrategy.SucceedsOn`, `Computability.IsKolmogorovLovelandRandom`:
  nonmonotonic read-once betting strategies, execution state, capital success, and
  Kolmogorov–Loveland randomness.

## Main results

* `Computability.seqJoin_seqEven_seqOdd`, `Computability.seqJoin_injective`: recovery of a
  sequence from its even and odd halves and injectivity of parity interleaving.
* `Computability.KLBettingStrategy.succeedsOn_iff_forall_real`,
  `Computability.KLBettingStrategy.succeedsOn_iff_forall_two_pow`,
  `Computability.not_isKolmogorovLovelandRandom_iff`: real and dyadic-power characterizations of
  betting strategy success and failure of Kolmogorov–Loveland randomness.
* `Computability.IsMartinLofRandom.isKolmogorovLovelandRandom`: every Martin-Löf random sequence
  is Kolmogorov–Loveland random.
* `Computability.exists_isKolmogorovLovelandRandom`,
  `Computability.not_isKolmogorovLovelandRandom_of_computable`,
  `Computability.exists_not_isKolmogorovLovelandRandom`: existence of Kolmogorov–Loveland random
  sequences and non-randomness of computable sequences.

## References

* R. G. Downey and D. R. Hirschfeldt, *Algorithmic Randomness and Complexity*, Theory and
  Applications of Computability, Springer, New York, 2010, ISBN 978-0-387-95567-4.
* D. W. Loveland, *A New Interpretation of the von Mises' Concept of Random Sequence*,
  Z. Math. Logik Grundlagen Math. **12** (1966), 279–294, `doi:10.1002/malq.19660120124`.
* W. Merkle, J. S. Miller, A. Nies, J. Reimann, and F. Stephan, *Kolmogorov–Loveland randomness
  and stochasticity*, Ann. Pure Appl. Logic **138** (2006), no. 1–3, 183–210,
  `doi:10.1016/j.apal.2005.06.011`.
* A. Nies, *Computability and Randomness*, Oxford Logic Guides **51**, Oxford University Press,
  Oxford, 2009, ISBN 978-0-19-923076-1, `doi:10.1093/acprof:oso/9780199230761.001.0001`.
-/

public section

namespace Computability

open scoped ENNReal

section SequenceJoin

/-- Parity interleaving of two binary sequences `A₀, A₁ : ℕ → Bool` on even and odd indices. -/
@[expose] def seqJoin (A₀ A₁ : ℕ → Bool) : ℕ → Bool :=
  fun n ↦ if n % 2 = 0 then A₀ (n / 2) else A₁ (n / 2)

/-- Even-coordinate projection `n ↦ A (2 * n)` of a binary sequence `A : ℕ → Bool`. -/
@[expose] def seqEven (A : ℕ → Bool) : ℕ → Bool := fun n ↦ A (2 * n)

/-- Odd-coordinate projection `n ↦ A (2 * n + 1)` of a binary sequence `A : ℕ → Bool`. -/
@[expose] def seqOdd (A : ℕ → Bool) : ℕ → Bool := fun n ↦ A (2 * n + 1)

/-- Definitional characterization of `Computability.seqJoin`. -/
lemma seqJoin_def (A₀ A₁ : ℕ → Bool) :
    seqJoin A₀ A₁ = fun n ↦ if n % 2 = 0 then A₀ (n / 2) else A₁ (n / 2) := rfl

/-- Definitional characterization of `Computability.seqEven`. -/
lemma seqEven_def (A : ℕ → Bool) : seqEven A = fun n ↦ A (2 * n) := rfl

/-- Definitional characterization of `Computability.seqOdd`. -/
lemma seqOdd_def (A : ℕ → Bool) : seqOdd A = fun n ↦ A (2 * n + 1) := rfl

/-- Evaluating `seqEven A` at `n` yields `A (2 * n)`. -/
@[simp, grind =] lemma seqEven_apply (A : ℕ → Bool) (n : ℕ) : seqEven A n = A (2 * n) := rfl

/-- Evaluating `seqOdd A` at `n` yields `A (2 * n + 1)`. -/
@[simp, grind =] lemma seqOdd_apply (A : ℕ → Bool) (n : ℕ) : seqOdd A n = A (2 * n + 1) := rfl

/-- Evaluating `seqJoin A₀ A₁` at an even index `2 * n` yields `A₀ n`. -/
@[simp, grind =] lemma seqJoin_two_mul (A₀ A₁ : ℕ → Bool) (n : ℕ) :
    seqJoin A₀ A₁ (2 * n) = A₀ n := by simp [seqJoin]

/-- Evaluating `seqJoin A₀ A₁` at an odd index `2 * n + 1` yields `A₁ n`. -/
@[simp, grind =] lemma seqJoin_two_mul_add_one (A₀ A₁ : ℕ → Bool) (n : ℕ) :
    seqJoin A₀ A₁ (2 * n + 1) = A₁ n := by
  have hm : (2 * n + 1) % 2 = 1 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  simp [seqJoin, hm, hd]

/-- Extracting the even coordinates of `seqJoin A₀ A₁` recovers `A₀`. -/
@[simp, grind =] lemma seqEven_seqJoin (A₀ A₁ : ℕ → Bool) :
    seqEven (seqJoin A₀ A₁) = A₀ := by funext n; simp [seqEven]

/-- Extracting the odd coordinates of `seqJoin A₀ A₁` recovers `A₁`. -/
@[simp, grind =] lemma seqOdd_seqJoin (A₀ A₁ : ℕ → Bool) :
    seqOdd (seqJoin A₀ A₁) = A₁ := by funext n; simp [seqOdd]

/-- Re-interleaving the even and odd halves of `A : ℕ → Bool` recovers `A`. -/
@[simp, grind =] lemma seqJoin_seqEven_seqOdd (A : ℕ → Bool) :
    seqJoin (seqEven A) (seqOdd A) = A := by
  funext n; rcases Nat.mod_two_eq_zero_or_one n with h | h
  · simp [seqJoin, seqEven, h, congrArg A (by omega : 2 * (n / 2) = n)]
  · simp [seqJoin, seqOdd, h, congrArg A (by omega : 2 * (n / 2) + 1 = n)]

/-- Injectivity of `seqJoin` as a pair map `(A₀, A₁) ↦ seqJoin A₀ A₁`. -/
lemma seqJoin_injective :
    Function.Injective (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ seqJoin p.1 p.2) := by
  rintro ⟨A₀, A₁⟩ ⟨B₀, B₁⟩ h
  exact Prod.ext (by simpa using congr_arg seqEven h) (by simpa using congr_arg seqOdd h)

/-- Two parity joins `seqJoin A₀ A₁` and `seqJoin B₀ B₁` agree iff `A₀ = B₀` and `A₁ = B₁`. -/
@[simp, grind =] lemma seqJoin_inj {A₀ A₁ B₀ B₁ : ℕ → Bool} :
    seqJoin A₀ A₁ = seqJoin B₀ B₁ ↔ A₀ = B₀ ∧ A₁ = B₁ :=
  ⟨fun h ↦ Prod.mk.inj (seqJoin_injective h), fun ⟨h₀, h₁⟩ ↦ by rw [h₀, h₁]⟩

end SequenceJoin

section KLStrategies

/-- A nonmonotonic (Kolmogorov–Loveland) betting strategy over `ℕ → Bool`, given by partial
recursive functions choosing the next unvisited position `nextPos`, predicted bit `betBit`, and
stake fraction `betFrac ∈ [0, 1]` from history `h : List (ℕ × Bool)`. -/
@[ext]
structure KLBettingStrategy where
  /-- Partial recursive function choosing the next coordinate to query from history `h`. -/
  nextPos : List (ℕ × Bool) →. ℕ
  /-- Partial recursive function predicting the bit value at the chosen coordinate. -/
  betBit : List (ℕ × Bool) →. Bool
  /-- Partial recursive function choosing the rational betting fraction in `[0, 1]`. -/
  betFrac : List (ℕ × Bool) →. ℚ
  /-- Partial recursiveness of `nextPos`. -/
  partrec_nextPos : Partrec nextPos
  /-- Partial recursiveness of `betBit`. -/
  partrec_betBit : Partrec betBit
  /-- Partial recursiveness of `betFrac`. -/
  partrec_betFrac : Partrec betFrac
  /-- Read-once guarantee: any queried position `p ∈ nextPos h` has not appeared in `h`. -/
  notMem_nextPos : ∀ h p, p ∈ nextPos h → p ∉ h.map Prod.fst
  /-- Valid stake guarantee: any stake fraction `q ∈ betFrac h` lies in `[0, 1]`. -/
  betFrac_mem_Icc : ∀ h q, q ∈ betFrac h → 0 ≤ q ∧ q ≤ 1

/-- Step-`k` execution state `(history, capital)` of a Kolmogorov–Loveland betting strategy `S` on
infinite binary sequence `X : ℕ → Bool`, starting from `([], 1)` at step `0`. -/
@[expose] def KLBettingStrategy.state (S : KLBettingStrategy) (X : ℕ → Bool) :
    ℕ → Part (List (ℕ × Bool) × ℚ)
  | 0 => Part.some ([], 1)
  | k + 1 =>
    (S.state X k).bind fun hc ↦ (S.nextPos hc.1).bind fun p ↦ (S.betBit hc.1).bind fun b ↦
      (S.betFrac hc.1).map fun q ↦
        (hc.1 ++ [(p, X p)], if X p = b then (1 + q) * hc.2 else (1 - q) * hc.2)

/-- Base case of `KLBettingStrategy.state` at step `0`. -/
@[simp, grind =] lemma KLBettingStrategy.state_zero (S : KLBettingStrategy) (X : ℕ → Bool) :
    S.state X 0 = Part.some ([], 1) := rfl

/-- Step equation of `KLBettingStrategy.state` at `k + 1`. -/
lemma KLBettingStrategy.state_succ (S : KLBettingStrategy) (X : ℕ → Bool) (k : ℕ) :
    S.state X (k + 1) = (S.state X k).bind fun hc ↦ (S.nextPos hc.1).bind fun p ↦
      (S.betBit hc.1).bind fun b ↦ (S.betFrac hc.1).map fun q ↦
        (hc.1 ++ [(p, X p)], if X p = b then (1 + q) * hc.2 else (1 - q) * hc.2) := rfl

/-- Membership characterization for `KLBettingStrategy.state S X (k + 1)`. -/
lemma KLBettingStrategy.mem_state_succ_iff {S : KLBettingStrategy} {X : ℕ → Bool} {k : ℕ}
    {h' : List (ℕ × Bool)} {c' : ℚ} :
    (h', c') ∈ S.state X (k + 1) ↔
      ∃ h c p b q, (h, c) ∈ S.state X k ∧ p ∈ S.nextPos h ∧ b ∈ S.betBit h ∧
        q ∈ S.betFrac h ∧ h' = h ++ [(p, X p)] ∧
        c' = if X p = b then (1 + q) * c else (1 - q) * c := by
  rw [KLBettingStrategy.state_succ]
  simp only [Part.mem_bind_iff, Part.mem_map_iff, Prod.exists]
  constructor
  · rintro ⟨h, c, hhc, p, hp, b, hb, q, hq, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨h, c, p, b, q, hhc, hp, hb, hq, rfl, rfl⟩
  · rintro ⟨h, c, p, b, q, hhc, hp, hb, hq, rfl, rfl⟩; exact ⟨h, c, hhc, p, hp, b, hb, q, hq, rfl⟩

/-- Every `(p, b)` recorded in a reachable history of `S.state X k` agrees with `X p = b`. -/
lemma KLBettingStrategy.state_consistent {S : KLBettingStrategy} {X : ℕ → Bool} {k : ℕ}
    {h : List (ℕ × Bool)} {c : ℚ} (hs : (h, c) ∈ S.state X k) : ∀ pb ∈ h, X pb.1 = pb.2 := by
  induction k generalizing h c with
  | zero => simp only [state_zero, Part.mem_some_iff, Prod.mk.injEq] at hs; simp [hs.1]
  | succ k ih =>
    obtain ⟨h₀, c₀, p, -, -, hs₀, -, -, -, rfl, -⟩ := mem_state_succ_iff.mp hs
    intro pb hpb
    rcases List.mem_append.mp hpb with hmem | hmem
    · exact ih hs₀ pb hmem
    · rw [List.mem_singleton] at hmem; subst hmem; rfl

/-- A Kolmogorov–Loveland betting strategy `S` succeeds on `X : ℕ → Bool` if its capital achieves
arbitrarily high rational values along its execution on `X`. -/
@[expose] def KLBettingStrategy.SucceedsOn (S : KLBettingStrategy) (X : ℕ → Bool) : Prop :=
  ∀ B : ℚ, ∃ k : ℕ, ∃ h c, (h, c) ∈ S.state X k ∧ B ≤ c

/-- Definitional unfolding of `KLBettingStrategy.SucceedsOn`. -/
lemma KLBettingStrategy.succeedsOn_def (S : KLBettingStrategy) (X : ℕ → Bool) :
    S.SucceedsOn X = (∀ B : ℚ, ∃ k : ℕ, ∃ h c, (h, c) ∈ S.state X k ∧ B ≤ c) := rfl

/-- Logical characterization of `KLBettingStrategy.SucceedsOn`. -/
@[simp, grind =] lemma KLBettingStrategy.succeedsOn_iff {S : KLBettingStrategy} {X : ℕ → Bool} :
    S.SucceedsOn X ↔ ∀ B : ℚ, ∃ k : ℕ, ∃ h c, (h, c) ∈ S.state X k ∧ B ≤ c := Iff.rfl

/-- Real-threshold characterization of `KLBettingStrategy.SucceedsOn`. -/
theorem KLBettingStrategy.succeedsOn_iff_forall_real {S : KLBettingStrategy} {X : ℕ → Bool} :
    S.SucceedsOn X ↔ ∀ B : ℝ, ∃ k : ℕ, ∃ h c, (h, c) ∈ S.state X k ∧ B ≤ (c : ℝ) := by
  rw [succeedsOn_iff]
  refine ⟨fun h B ↦ ?_, fun h B ↦ ?_⟩
  · obtain ⟨k, hist, c, hmem, hle⟩ := h (⌈max B 0⌉₊ : ℚ)
    have hB : B ≤ ((⌈max B 0⌉₊ : ℚ) : ℝ) := by
      exact_mod_cast (le_max_left B 0).trans (Nat.le_ceil (max B 0))
    exact ⟨k, hist, c, hmem, hB.trans (Rat.cast_le.mpr hle)⟩
  · obtain ⟨k, hist, c, hmem, hle⟩ := h (B : ℝ)
    exact ⟨k, hist, c, hmem, Rat.cast_le.mp hle⟩

/-- Dyadic-power characterization of `KLBettingStrategy.SucceedsOn`. -/
theorem KLBettingStrategy.succeedsOn_iff_forall_two_pow {S : KLBettingStrategy} {X : ℕ → Bool} :
    S.SucceedsOn X ↔ ∀ m : ℕ, ∃ k : ℕ, ∃ h c, (h, c) ∈ S.state X k ∧ (2 : ℚ) ^ m ≤ c := by
  rw [succeedsOn_iff]; refine ⟨fun h m ↦ h ((2 : ℚ) ^ m), fun h B ↦ ?_⟩
  let m : ℕ := ⌈max (B : ℝ) 0⌉₊
  obtain ⟨k, hist, c, hmem, hle⟩ := h m
  have hB_le_m : B ≤ (m : ℚ) := by
    rw [← Rat.cast_le (K := ℝ)]; exact (le_max_left (B : ℝ) 0).trans (Nat.le_ceil _)
  exact ⟨k, hist, c, hmem, (hB_le_m.trans (by exact_mod_cast m.lt_two_pow_self.le)).trans hle⟩

/-- An infinite binary sequence `X : ℕ → Bool` is Kolmogorov–Loveland random if no Kolmogorov–
Loveland betting strategy succeeds on `X`. -/
@[expose] def IsKolmogorovLovelandRandom (X : ℕ → Bool) : Prop :=
  ∀ S : KLBettingStrategy, ¬ S.SucceedsOn X

/-- Definitional unfolding of `Computability.IsKolmogorovLovelandRandom`. -/
lemma isKolmogorovLovelandRandom_def (X : ℕ → Bool) :
    IsKolmogorovLovelandRandom X = (∀ S : KLBettingStrategy, ¬ S.SucceedsOn X) := rfl

/-- Logical characterization of `Computability.IsKolmogorovLovelandRandom`. -/
@[simp, grind =] lemma isKolmogorovLovelandRandom_iff {X : ℕ → Bool} :
    IsKolmogorovLovelandRandom X ↔ ∀ S : KLBettingStrategy, ¬ S.SucceedsOn X := Iff.rfl

/-- `X` fails to be Kolmogorov–Loveland random iff some `KLBettingStrategy` succeeds on `X`. -/
theorem not_isKolmogorovLovelandRandom_iff {X : ℕ → Bool} :
    ¬ IsKolmogorovLovelandRandom X ↔ ∃ S : KLBettingStrategy, S.SucceedsOn X := by
  rw [isKolmogorovLovelandRandom_iff]; push Not; rfl

end KLStrategies

section InclusionAndSeparation

private lemma exists_code_of_partrec {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α →. β} (hf : Partrec f) :
    ∃ c : Nat.Partrec.Code,
      ∀ a : α, c.eval (@Encodable.encode α Primcodable.toEncodable a) =
        (f a).map (@Encodable.encode β Primcodable.toEncodable) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.bind_decode₂_iff.mp hf)
  exact ⟨c, fun a ↦ by
    simpa [@Encodable.decode₂_encode α Primcodable.toEncodable] using
      congr_fun hc (@Encodable.encode α Primcodable.toEncodable a)⟩

private def evalPartFuel {α β : Type*} [Primcodable α] [Primcodable β]
    (c : Nat.Partrec.Code) (t : ℕ) (a : α) : Option β :=
  (c.evaln t (@Encodable.encode α Primcodable.toEncodable a)).bind
    (@Encodable.decode β Primcodable.toEncodable)

private lemma primrec₂_evalPartFuel {α β : Type*} [Primcodable α] [Primcodable β]
    (c : Nat.Partrec.Code) : Primrec₂ (evalPartFuel (α := α) (β := β) c) :=
  (Primrec.option_bind (Nat.Partrec.Code.primrec_evaln.comp
    ((Primrec.fst.pair (Primrec.const c)).pair (Primrec.encode.comp Primrec.snd)))
    (Primrec.decode.comp Primrec.snd).to₂).to₂

private lemma evalPartFuel_mono {α β : Type*} [Primcodable α] [Primcodable β]
    (c : Nat.Partrec.Code) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) {a : α} {b : β}
    (hb : evalPartFuel c t₁ a = some b) : evalPartFuel c t₂ a = some b := by
  simp only [evalPartFuel, Option.bind_eq_some_iff] at hb ⊢
  obtain ⟨m, hm, hdec⟩ := hb
  exact ⟨m, Option.mem_def.mp (Nat.Partrec.Code.evaln_mono hle (Option.mem_def.mpr hm)), hdec⟩

private lemma evalPartFuel_sound {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α →. β} {c : Nat.Partrec.Code}
    (hc : ∀ a : α, c.eval (@Encodable.encode α Primcodable.toEncodable a) =
      (f a).map (@Encodable.encode β Primcodable.toEncodable))
    {t : ℕ} {a : α} {b : β} (hb : evalPartFuel c t a = some b) : b ∈ f a := by
  simp only [evalPartFuel, Option.bind_eq_some_iff] at hb
  obtain ⟨m, hm, hdec⟩ := hb
  have hev := Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr hm)
  rw [hc a, Part.mem_map_iff] at hev; obtain ⟨b', hb', rfl⟩ := hev
  rw [@Encodable.encodek β Primcodable.toEncodable] at hdec; cases hdec; exact hb'

private lemma evalPartFuel_complete {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α →. β} {c : Nat.Partrec.Code}
    (hc : ∀ a : α, c.eval (@Encodable.encode α Primcodable.toEncodable a) =
      (f a).map (@Encodable.encode β Primcodable.toEncodable))
    {a : α} {b : β} (hb : b ∈ f a) : ∃ t₀ : ℕ, ∀ t ≥ t₀, evalPartFuel c t a = some b := by
  have hev : @Encodable.encode β Primcodable.toEncodable b ∈
      c.eval (@Encodable.encode α Primcodable.toEncodable a) := hc a ▸ Part.mem_map _ hb
  obtain ⟨t₀, ht₀⟩ := Nat.Partrec.Code.evaln_complete.mp hev
  exact ⟨t₀, fun t ht ↦ by
    simp only [evalPartFuel, Option.bind_eq_some_iff]
    exact ⟨@Encodable.encode β Primcodable.toEncodable b,
      Option.mem_def.mp (Nat.Partrec.Code.evaln_mono ht ht₀),
      @Encodable.encodek β Primcodable.toEncodable b⟩⟩

private def stateFuel (c₁ c₂ c₃ : Nat.Partrec.Code) (t : ℕ) (X : ℕ → Bool) :
    ℕ → Option (List (ℕ × Bool) × ℚ)
  | 0 => some ([], 1)
  | k + 1 =>
    (stateFuel c₁ c₂ c₃ t X k).bind fun hc ↦ (evalPartFuel (β := ℕ) c₁ t hc.1).bind fun p ↦
      (evalPartFuel (β := Bool) c₂ t hc.1).bind fun b ↦
        (evalPartFuel (β := ℚ) c₃ t hc.1).map fun q ↦
          (hc.1 ++ [(p, X p)], if X p = b then (1 + q) * hc.2 else (1 - q) * hc.2)

private def betCap (c q : ℚ) (xp b : Bool) : ℚ :=
  if xp = b then (1 + q) * c else (1 - q) * c

private def betUpdate (hc : List (ℕ × Bool) × ℚ) (p : ℕ) (xp b : Bool) (q : ℚ) :
    List (ℕ × Bool) × ℚ :=
  (hc.1 ++ [(p, xp)], betCap hc.2 q xp b)

private def stateWordStep₁ (c₁ : Nat.Partrec.Code) (t : ℕ) (σ : List Bool)
    (h : List (ℕ × Bool)) : Option (ℕ × Bool) :=
  (evalPartFuel (β := ℕ) c₁ t h).bind fun p ↦ (σ[p]?).map fun xp ↦ (p, xp)

private def stateWordStep₂ (c₂ c₃ : Nat.Partrec.Code) (t : ℕ)
    (h : List (ℕ × Bool)) : Option (Bool × ℚ) :=
  (evalPartFuel (β := Bool) c₂ t h).bind fun b ↦
    (evalPartFuel (β := ℚ) c₃ t h).map fun q ↦ (b, q)

private def stateWordStep (c₁ c₂ c₃ : Nat.Partrec.Code) (t : ℕ) (σ : List Bool)
    (hc : List (ℕ × Bool) × ℚ) : Option (List (ℕ × Bool) × ℚ) :=
  (stateWordStep₁ c₁ t σ hc.1).bind fun px ↦
    (stateWordStep₂ c₂ c₃ t hc.1).map fun bq ↦ betUpdate hc px.1 px.2 bq.1 bq.2

private def stateWordFuel (c₁ c₂ c₃ : Nat.Partrec.Code) (t : ℕ) (σ : List Bool) :
    ℕ → Option (List (ℕ × Bool) × ℚ)
  | 0 => some ([], 1)
  | k + 1 => (stateWordFuel c₁ c₂ c₃ t σ k).bind (stateWordStep c₁ c₂ c₃ t σ)

private lemma computable_betCap :
    Computable (fun z : (ℚ × ℚ) × (Bool × Bool) ↦ betCap z.1.1 z.1.2 z.2.1 z.2.2) := by
  let Z := (ℚ × ℚ) × (Bool × Bool)
  have hfst : Computable (fun z : Z ↦ z.1) := Computable.fst
  have hsnd : Computable (fun z : Z ↦ z.2) := Computable.snd
  have hcond : Computable (fun z : Z ↦ z.2.1 == z.2.2) :=
    Primrec.beq.to_comp.comp (Computable.fst.comp hsnd) (Computable.snd.comp hsnd)
  have h1 := computable_rat_mul.comp
    (computable_rat_add.comp (Computable.const 1) (Computable.snd.comp hfst))
    (Computable.fst.comp hfst)
  have h2 := computable_rat_mul.comp
    (computable_rat_sub.comp (Computable.const 1) (Computable.snd.comp hfst))
    (Computable.fst.comp hfst)
  refine (Computable.cond hcond h1 h2).of_eq fun ⟨⟨c, q⟩, ⟨xp, b⟩⟩ ↦ ?_
  cases xp <;> cases b <;> simp [betCap]

private lemma computable_betUpdate :
    Computable (fun z : (List (ℕ × Bool) × ℚ) × ((ℕ × Bool) × (Bool × ℚ)) ↦
      betUpdate z.1 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2) := by
  let S := (List (ℕ × Bool) × ℚ) × ((ℕ × Bool) × (Bool × ℚ))
  have hsnd : Computable (fun z : S ↦ z.2) := Computable.snd
  have hhist := Primrec.list_append.to_comp.comp (Computable.fst.comp Computable.fst)
    (Computable.list_concat.comp (Computable.const ([] : List (ℕ × Bool)))
      (Computable.fst.comp hsnd))
  have hcap := computable_betCap.comp
    (((Computable.snd.comp Computable.fst).pair
        (Computable.snd.comp (Computable.snd.comp hsnd))).pair
      ((Computable.snd.comp (Computable.fst.comp hsnd)).pair
        (Computable.fst.comp (Computable.snd.comp hsnd))))
  exact (hhist.pair hcap).of_eq fun _ ↦ rfl

private lemma computable_stateWordStep₁ (c₁ : Nat.Partrec.Code) :
    Computable (fun x : (ℕ × List Bool) × List (ℕ × Bool) ↦
      stateWordStep₁ c₁ x.1.1 x.1.2 x.2) := by
  let A := (ℕ × List Bool) × List (ℕ × Bool)
  have hp : Computable (fun x : A ↦ evalPartFuel (β := ℕ) c₁ x.1.1 x.2) :=
    (primrec₂_evalPartFuel (β := ℕ) c₁).to_comp.comp
      (Computable.fst.comp Computable.fst) Computable.snd
  have hget : Computable (fun y : A × ℕ ↦ y.1.1.2[y.2]?) :=
    (Primrec.list_getElem? (α := Bool)).to_comp.comp
      (Computable.snd.comp (Computable.fst.comp Computable.fst)) Computable.snd
  have hpair := ((Computable.snd.comp Computable.fst).pair
    (Computable.snd : Computable fun p : (A × ℕ) × Bool ↦ p.2)).to₂
  exact (Computable.option_bind hp (Computable.option_map hget hpair).to₂).of_eq fun _ ↦ rfl

private lemma computable_stateWordStep₂ (c₂ c₃ : Nat.Partrec.Code) :
    Computable (fun x : ℕ × List (ℕ × Bool) ↦ stateWordStep₂ c₂ c₃ x.1 x.2) := by
  let A := ℕ × List (ℕ × Bool)
  have hb : Computable (fun x : A ↦ evalPartFuel (β := Bool) c₂ x.1 x.2) :=
    (primrec₂_evalPartFuel (β := Bool) c₂).to_comp
  have hf : Computable (fun y : A × Bool ↦ y.1.1) := Computable.fst.comp Computable.fst
  have hs : Computable (fun y : A × Bool ↦ y.1.2) := Computable.snd.comp Computable.fst
  have hq : Computable (fun y : A × Bool ↦ evalPartFuel (β := ℚ) c₃ y.1.1 y.1.2) :=
    (primrec₂_evalPartFuel (β := ℚ) c₃).to_comp.comp hf hs
  have hpair := ((Computable.snd.comp Computable.fst).pair
    (Computable.snd : Computable fun p : (A × Bool) × ℚ ↦ p.2)).to₂
  exact (Computable.option_bind hb (Computable.option_map hq hpair).to₂).of_eq fun _ ↦ rfl

private lemma computable_stateWordStep (c₁ c₂ c₃ : Nat.Partrec.Code) :
    Computable (fun x : (ℕ × List Bool) × (List (ℕ × Bool) × ℚ) ↦
      stateWordStep c₁ c₂ c₃ x.1.1 x.1.2 x.2) := by
  let X₁ := (ℕ × List Bool) × (List (ℕ × Bool) × ℚ)
  let X₂ := X₁ × (ℕ × Bool)
  have h₁ := (computable_stateWordStep₁ c₁).comp
    (Computable.fst.pair (Computable.fst.comp (Computable.snd : Computable fun x : X₁ ↦ x.2)))
  have hy₁ : Computable (fun y : X₂ ↦ y.1) := Computable.fst
  have h₂ := (computable_stateWordStep₂ c₂ c₃).comp
    ((Computable.fst.comp (Computable.fst.comp hy₁)).pair
      (Computable.fst.comp (Computable.snd.comp hy₁)))
  have hz₁ : Computable (fun z : X₂ × (Bool × ℚ) ↦ z.1) := Computable.fst
  have hupd := (computable_betUpdate.comp
    ((Computable.snd.comp (Computable.fst.comp hz₁)).pair
      ((Computable.snd.comp hz₁).pair Computable.snd))).to₂
  exact (Computable.option_bind h₁ (Computable.option_map h₂ hupd).to₂).of_eq fun _ ↦ rfl

private lemma computable_stateWordFuel (c₁ c₂ c₃ : Nat.Partrec.Code) :
    Computable (fun a : (ℕ × List Bool) × ℕ ↦ stateWordFuel c₁ c₂ c₃ a.1.1 a.1.2 a.2) := by
  let A := (ℕ × List Bool) × ℕ
  let Q := A × (ℕ × Option (List (ℕ × Bool) × ℚ))
  have hacc : Computable (fun q : Q ↦ q.2.2) := Computable.snd.comp Computable.snd
  have hg : Computable (fun z : Q × (List (ℕ × Bool) × ℚ) ↦ (z.1.1.1, z.2)) :=
    (Computable.fst.comp (Computable.fst.comp Computable.fst)).pair Computable.snd
  have hstep := (Computable.option_bind hacc ((computable_stateWordStep c₁ c₂ c₃).comp hg).to₂).to₂
  have hrec := Computable.nat_rec (Computable.snd : Computable fun a : A ↦ a.2)
    (Computable.const (some (([] : List (ℕ × Bool)), (1 : ℚ)))) hstep
  refine hrec.of_eq fun ⟨a, k⟩ ↦ ?_
  induction k with | zero => rfl | succ k ih => dsimp only at ih ⊢; rw [ih]; rfl

private lemma stateFuel_mono (c₁ c₂ c₃ : Nat.Partrec.Code) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (X : ℕ → Bool) (k : ℕ) {hc : List (ℕ × Bool) × ℚ}
    (hs : stateFuel c₁ c₂ c₃ t₁ X k = some hc) : stateFuel c₁ c₂ c₃ t₂ X k = some hc := by
  induction k generalizing hc with
  | zero => simpa [stateFuel] using hs
  | succ k ih =>
    simp only [stateFuel, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs ⊢
    obtain ⟨hc₀, hs₀, p, hp, b, hb, q, hq, rfl⟩ := hs
    exact ⟨hc₀, ih hs₀, p, evalPartFuel_mono c₁ hle hp, b, evalPartFuel_mono c₂ hle hb,
      q, evalPartFuel_mono c₃ hle hq, rfl⟩

private def HasCodes (S : KLBettingStrategy) (c₁ c₂ c₃ : Nat.Partrec.Code) : Prop :=
  (∀ h, c₁.eval (@Encodable.encode (List (ℕ × Bool)) Primcodable.toEncodable h) =
    (S.nextPos h).map (@Encodable.encode ℕ Primcodable.toEncodable)) ∧
  (∀ h, c₂.eval (@Encodable.encode (List (ℕ × Bool)) Primcodable.toEncodable h) =
    (S.betBit h).map (@Encodable.encode Bool Primcodable.toEncodable)) ∧
  (∀ h, c₃.eval (@Encodable.encode (List (ℕ × Bool)) Primcodable.toEncodable h) =
    (S.betFrac h).map (@Encodable.encode ℚ Primcodable.toEncodable))

private lemma stateFuel_sound {S : KLBettingStrategy} {c₁ c₂ c₃ : Nat.Partrec.Code}
    (hcod : HasCodes S c₁ c₂ c₃) {t : ℕ} {X : ℕ → Bool} {k : ℕ} {h : List (ℕ × Bool)} {c : ℚ}
    (hs : stateFuel c₁ c₂ c₃ t X k = some (h, c)) : (h, c) ∈ S.state X k := by
  induction k generalizing h c with
  | zero =>
    simp only [stateFuel, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩; simp
  | succ k ih =>
    simp only [stateFuel, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
    obtain ⟨⟨h₀, c₀⟩, hs₀, p, hp, b, hb, q, hq, heq⟩ := hs
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact S.mem_state_succ_iff.mpr ⟨h₀, c₀, p, b, q, ih hs₀,
      evalPartFuel_sound hcod.1 hp, evalPartFuel_sound hcod.2.1 hb,
      evalPartFuel_sound hcod.2.2 hq, rfl, rfl⟩

private lemma stateFuel_complete {S : KLBettingStrategy} {c₁ c₂ c₃ : Nat.Partrec.Code}
    (hcod : HasCodes S c₁ c₂ c₃) {X : ℕ → Bool} {k : ℕ} {h : List (ℕ × Bool)} {c : ℚ}
    (hs : (h, c) ∈ S.state X k) : ∃ t : ℕ, stateFuel c₁ c₂ c₃ t X k = some (h, c) := by
  induction k generalizing h c with
  | zero =>
    simp only [KLBettingStrategy.state_zero, Part.mem_some_iff, Prod.mk.injEq] at hs
    exact ⟨0, by simp [stateFuel, hs.1, hs.2]⟩
  | succ k ih =>
    obtain ⟨h₀, c₀, p, b, q, hs₀, hp, hb, hq, rfl, rfl⟩ := S.mem_state_succ_iff.mp hs
    obtain ⟨t₀, ht₀⟩ := ih hs₀; obtain ⟨t₁, ht₁⟩ := evalPartFuel_complete hcod.1 hp
    obtain ⟨t₂, ht₂⟩ := evalPartFuel_complete hcod.2.1 hb
    obtain ⟨t₃, ht₃⟩ := evalPartFuel_complete hcod.2.2 hq
    refine ⟨max (max t₀ t₁) (max t₂ t₃), ?_⟩
    simp only [stateFuel, Option.bind_eq_some_iff, Option.map_eq_some_iff]
    exact ⟨(h₀, c₀), stateFuel_mono c₁ c₂ c₃ (le_trans (le_max_left _ _) (le_max_left _ _)) _ _ ht₀,
      p, ht₁ _ (le_trans (le_max_right _ _) (le_max_left _ _)),
      b, ht₂ _ (le_trans (le_max_left _ _) (le_max_right _ _)),
      q, ht₃ _ (le_trans (le_max_right _ _) (le_max_right _ _)), rfl⟩

private lemma stateWordStep_eq_some_iff {c₁ c₂ c₃ : Nat.Partrec.Code} {t : ℕ} {σ : List Bool}
    {hc₀ hc : List (ℕ × Bool) × ℚ} :
    stateWordStep c₁ c₂ c₃ t σ hc₀ = some hc ↔
      ∃ p xp b q, evalPartFuel (β := ℕ) c₁ t hc₀.1 = some p ∧ σ[p]? = some xp ∧
        evalPartFuel (β := Bool) c₂ t hc₀.1 = some b ∧
        evalPartFuel (β := ℚ) c₃ t hc₀.1 = some q ∧ betUpdate hc₀ p xp b q = hc := by
  simp only [stateWordStep, stateWordStep₁, stateWordStep₂, Option.bind_eq_some_iff,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨p, xp⟩, ⟨p', hp, xp', hxp, hpe⟩, ⟨b, q⟩, ⟨b', hb, q', hq, hbe⟩, rfl⟩
    rcases Prod.mk.inj hpe with ⟨rfl, rfl⟩; rcases Prod.mk.inj hbe with ⟨rfl, rfl⟩
    exact ⟨p', xp', b', q', hp, hxp, hb, hq, rfl⟩
  · rintro ⟨p, xp, b, q, hp, hxp, hb, hq, rfl⟩
    exact ⟨(p, xp), ⟨p, hp, xp, hxp, rfl⟩, (b, q), ⟨b, hb, q, hq, rfl⟩, rfl⟩

private lemma stateFuel_eq_of_stateWordFuel {c₁ c₂ c₃ : Nat.Partrec.Code} {t : ℕ} {σ : List Bool}
    {k : ℕ} {hc : List (ℕ × Bool) × ℚ} {X : ℕ → Bool} (hX : X ∈ PiNat.wordCylinder σ)
    (hw : stateWordFuel c₁ c₂ c₃ t σ k = some hc) : stateFuel c₁ c₂ c₃ t X k = some hc := by
  induction k generalizing hc with
  | zero => simpa [stateWordFuel, stateFuel] using hw
  | succ k ih =>
    simp only [stateWordFuel, Option.bind_eq_some_iff, stateWordStep_eq_some_iff] at hw
    obtain ⟨hc₀, hw₀, p, xp, b, q, hp, hxp, hb, hq, heq⟩ := hw
    obtain ⟨hp_lt, hxp_eq⟩ := List.getElem?_eq_some_iff.mp hxp
    have hXp : X p = xp := by rw [PiNat.mem_wordCylinder_iff.mp hX p hp_lt, hxp_eq]
    simp only [stateFuel, Option.bind_eq_some_iff, Option.map_eq_some_iff]
    exact ⟨hc₀, ih hw₀, p, hp, b, hb, q, hq, by simpa [betUpdate, betCap, hXp] using heq⟩

private lemma stateWordFuel_of_stateFuel {c₁ c₂ c₃ : Nat.Partrec.Code} {t : ℕ} {X : ℕ → Bool}
    {k : ℕ} {h : List (ℕ × Bool)} {c : ℚ} (hs : stateFuel c₁ c₂ c₃ t X k = some (h, c))
    {N : ℕ} (hN : ∀ pb ∈ h, pb.1 < N) :
    stateWordFuel c₁ c₂ c₃ t (prefixWord X N) k = some (h, c) := by
  induction k generalizing h c with
  | zero => simpa [stateFuel, stateWordFuel] using hs
  | succ k ih =>
    simp only [stateFuel, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
    obtain ⟨⟨h₀, c₀⟩, hs₀, p, hp, b, hb, q, hq, heq⟩ := hs
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hpN : p < N := hN (p, X p) (List.mem_append_right _ (List.mem_singleton_self _))
    have hget : (prefixWord X N)[p]? = some (X p) := by
      rw [List.getElem?_eq_getElem (by rw [length_prefixWord]; exact hpN), getElem_prefixWord]
    simp only [stateWordFuel, Option.bind_eq_some_iff, stateWordStep_eq_some_iff]
    exact ⟨(h₀, c₀), ih hs₀ fun pb hpb ↦ hN pb (List.mem_append_left _ hpb),
      p, X p, b, q, hp, hget, hb, hq, rfl⟩

private def assignCyl (h : List (ℕ × Bool)) : Set (ℕ → Bool) :=
  {X : ℕ → Bool | ∀ pb ∈ h, X pb.1 = pb.2}

private lemma fairCoinMeasure_assignCyl {h : List (ℕ × Bool)} (hnodup : (h.map Prod.fst).Nodup) :
    fairCoinMeasure (assignCyl h) = (2 : ℝ≥0∞)⁻¹ ^ h.length := by
  have hsnd : ∀ {pb₁ pb₂ : ℕ × Bool}, pb₁ ∈ h → pb₂ ∈ h → pb₁.1 = pb₂.1 → pb₁.2 = pb₂.2 := by
    intro pb₁ pb₂ h₁ h₂ hfst; induction h with
    | nil => simp at h₁
    | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
      rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
      · rfl
      · exact False.elim (hnodup.1 ⟨pb₂, h₂', hfst.symm⟩)
      · exact False.elim (hnodup.1 ⟨pb₁, h₁', hfst⟩)
      · exact ih hnodup.2 h₁' h₂'
  let I : Finset ℕ := (h.map Prod.fst).toFinset
  let t : ℕ → Set Bool := fun i ↦ {b : Bool | ∀ pb ∈ h, pb.1 = i → b = pb.2}
  have hpi : assignCyl h = Set.pi (I : Set ℕ) t := by
    ext X; simp only [assignCyl, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, I, t,
      List.mem_toFinset, List.mem_map]
    exact ⟨fun hX i _ pb hpb hfst ↦ hfst ▸ hX pb hpb,
      fun hX pb hpb ↦ hX pb.1 ⟨pb, hpb, rfl⟩ pb hpb rfl⟩
  rw [fairCoinMeasure_def, hpi, MeasureTheory.Measure.infinitePi_pi _
    (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hprod : (∏ i ∈ I, fairCoinBitMeasure (t i)) = ∏ _i ∈ I, (2 : ℝ≥0∞)⁻¹ := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    obtain ⟨pb, hpb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    have hti : t pb.1 = {pb.2} := by
      ext b; simp only [t, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hb ↦ hb pb hpb rfl, fun hb pb' hpb' hfst ↦ hb.trans (hsnd hpb hpb' hfst.symm)⟩
    rw [hti, fairCoinBitMeasure_singleton]
  rw [hprod, Finset.prod_const, List.toFinset_card_of_nodup hnodup, List.length_map]

private def hitSet (c₁ c₂ c₃ : Nat.Partrec.Code) (m t : ℕ) :
    ℕ → List (ℕ × Bool) × ℚ → Set (ℕ → Bool)
  | 0, hc => if (2 : ℚ) ^ m ≤ hc.2 then assignCyl hc.1 else ∅
  | r + 1, hc =>
    if (2 : ℚ) ^ m ≤ hc.2 then assignCyl hc.1
    else
      match evalPartFuel (β := ℕ) c₁ t hc.1, evalPartFuel (β := Bool) c₂ t hc.1,
          evalPartFuel (β := ℚ) c₃ t hc.1 with
      | some p, some b, some q =>
        hitSet c₁ c₂ c₃ m t r
            (hc.1 ++ [(p, false)], if b = false then (1 + q) * hc.2 else (1 - q) * hc.2) ∪
          hitSet c₁ c₂ c₃ m t r
            (hc.1 ++ [(p, true)], if b = true then (1 + q) * hc.2 else (1 - q) * hc.2)
      | _, _, _ => ∅

private lemma fairCoinMeasure_hitSet_le {S : KLBettingStrategy} {c₁ c₂ c₃ : Nat.Partrec.Code}
    (hcod : HasCodes S c₁ c₂ c₃) (m t : ℕ) :
    ∀ (r : ℕ) (hc : List (ℕ × Bool) × ℚ),
      (hc.1.map Prod.fst).Nodup → 0 ≤ hc.2 →
      fairCoinMeasure (hitSet c₁ c₂ c₃ m t r hc) ≤
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ hc.1.length * ((hc.2 : ℝ) / (2 : ℝ) ^ m)) := by
  have hbase (h : List (ℕ × Bool)) (hnodup : (h.map Prod.fst).Nodup) {c : ℚ}
      (hcap : (2 : ℚ) ^ m ≤ c) :
      fairCoinMeasure (assignCyl h) ≤
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ h.length * ((c : ℝ) / (2 : ℝ) ^ m)) := by
    have hcapR : (2 : ℝ) ^ m ≤ (c : ℝ) := by simpa using Rat.cast_le.mpr hcap
    rw [fairCoinMeasure_assignCyl hnodup]
    calc (2 : ℝ≥0∞)⁻¹ ^ h.length
        = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ h.length) := by
          rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
            ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ h.length * ((c : ℝ) / (2 : ℝ) ^ m)) :=
          ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (by positivity)
            ((one_le_div (by positivity)).mpr hcapR))
  intro r; induction r with
  | zero =>
    intro hc hnodup _; dsimp only [hitSet]
    split_ifs with hcap
    · exact hbase hc.1 hnodup hcap
    · simp
  | succ r ih =>
    intro hc hnodup hnonneg; dsimp only [hitSet]
    split_ifs with hcap
    · exact hbase hc.1 hnodup hcap
    · cases hp : evalPartFuel (β := ℕ) c₁ t hc.1 <;>
        cases hb : evalPartFuel (β := Bool) c₂ t hc.1 <;>
        cases hq : evalPartFuel (β := ℚ) c₃ t hc.1
      all_goals try (simp; done)
      rename_i p b q
      have hnotMem := S.notMem_nextPos hc.1 p (evalPartFuel_sound hcod.1 hp)
      have hqIcc := S.betFrac_mem_Icc hc.1 q (evalPartFuel_sound hcod.2.2 hq)
      have hnodup_app (x : Bool) : ((hc.1 ++ [(p, x)]).map Prod.fst).Nodup := by
        rw [List.map_append, List.map_singleton, List.nodup_append]
        exact ⟨hnodup, List.nodup_singleton p, fun u hu v hv huv ↦ by
          rw [List.mem_singleton] at hv; rw [huv, hv] at hu; exact hnotMem hu⟩
      let c₀ : ℚ := if b = false then (1 + q) * hc.2 else (1 - q) * hc.2
      let c₁' : ℚ := if b = true then (1 + q) * hc.2 else (1 - q) * hc.2
      have hc0 : 0 ≤ c₀ := by dsimp only [c₀]; split_ifs <;> nlinarith
      have hc1 : 0 ≤ c₁' := by dsimp only [c₁']; split_ifs <;> nlinarith
      have hsum : (c₀ : ℝ) + (c₁' : ℝ) = 2 * (hc.2 : ℝ) := by
        exact_mod_cast (by dsimp only [c₀, c₁']; cases b <;> simp <;> ring : c₀ + c₁' = 2 * hc.2)
      have ih₀ := ih (hc.1 ++ [(p, false)], c₀) (hnodup_app false) hc0
      have ih₁ := ih (hc.1 ++ [(p, true)], c₁') (hnodup_app true) hc1
      have hnn₀ : 0 ≤ (2 : ℝ)⁻¹ ^ (hc.1.length + 1) * ((c₀ : ℝ) / (2 : ℝ) ^ m) :=
        mul_nonneg (by positivity) (div_nonneg (Rat.cast_nonneg.mpr hc0) (by positivity))
      have hnn₁ : 0 ≤ (2 : ℝ)⁻¹ ^ (hc.1.length + 1) * ((c₁' : ℝ) / (2 : ℝ) ^ m) :=
        mul_nonneg (by positivity) (div_nonneg (Rat.cast_nonneg.mpr hc1) (by positivity))
      calc fairCoinMeasure (hitSet c₁ c₂ c₃ m t r (hc.1 ++ [(p, false)], c₀) ∪
            hitSet c₁ c₂ c₃ m t r (hc.1 ++ [(p, true)], c₁'))
          ≤ fairCoinMeasure (hitSet c₁ c₂ c₃ m t r (hc.1 ++ [(p, false)], c₀)) +
            fairCoinMeasure (hitSet c₁ c₂ c₃ m t r (hc.1 ++ [(p, true)], c₁')) :=
            MeasureTheory.measure_union_le _ _
        _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (hc.1.length + 1) * ((c₀ : ℝ) / (2 : ℝ) ^ m)) +
            ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (hc.1.length + 1) * ((c₁' : ℝ) / (2 : ℝ) ^ m)) := by
            simpa [List.length_append] using add_le_add ih₀ ih₁
        _ = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ hc.1.length * ((hc.2 : ℝ) / (2 : ℝ) ^ m)) := by
            rw [← ENNReal.ofReal_add hnn₀ hnn₁]; congr 1; rw [pow_succ]
            linear_combination (2 : ℝ)⁻¹ ^ hc.1.length * (2 : ℝ)⁻¹ * hsum / (2 : ℝ) ^ m

private lemma hitSet_covers_stateFuel {S : KLBettingStrategy} {c₁ c₂ c₃ : Nat.Partrec.Code}
    (hcod : HasCodes S c₁ c₂ c₃) (m t : ℕ) (X : ℕ → Bool) :
    ∀ (r s j : ℕ) (hc₀ hc : List (ℕ × Bool) × ℚ),
      j ≤ r → stateFuel c₁ c₂ c₃ t X s = some hc₀ →
      stateFuel c₁ c₂ c₃ t X (s + j) = some hc → (2 : ℚ) ^ m ≤ hc.2 →
      X ∈ hitSet c₁ c₂ c₃ m t r hc₀
  | 0, s, j, hc₀, hc, hj, hs₀, hs, hcap => by
    obtain rfl : j = 0 := by omega
    rw [Nat.add_zero, hs₀, Option.some.injEq] at hs; subst hs
    simp only [hitSet, hcap, ↓reduceIte]; exact S.state_consistent (stateFuel_sound hcod hs₀)
  | r + 1, s, j, hc₀, hc, hj, hs₀, hs, hcap => by
    dsimp only [hitSet]; split_ifs with hcap₀
    · exact S.state_consistent (stateFuel_sound hcod hs₀)
    · cases j with
      | zero => rw [Nat.add_zero, hs₀, Option.some.injEq] at hs; subst hs; exact (hcap₀ hcap).elim
      | succ j' =>
        have hstep : ∃ hc₁', stateFuel c₁ c₂ c₃ t X (s + 1) = some hc₁' := by
          cases hnext : stateFuel c₁ c₂ c₃ t X (s + 1) with
          | none =>
            exfalso
            have hnone : ∀ u, stateFuel c₁ c₂ c₃ t X (s + 1 + u) = none := fun u ↦ by
              induction u with | zero => exact hnext | succ u ih => simp [stateFuel, ih]
            have hnone' : stateFuel c₁ c₂ c₃ t X (s + (j' + 1)) = none := by
              rw [show s + (j' + 1) = s + 1 + j' by omega]; exact hnone j'
            rw [hnone'] at hs; cases hs
          | some hc₁' => exact ⟨hc₁', rfl⟩
        obtain ⟨hc₁', hs₁⟩ := hstep
        have hs₁' := hs₁
        simp only [stateFuel, hs₀, Option.bind_some, Option.bind_eq_some_iff,
          Option.map_eq_some_iff] at hs₁'
        obtain ⟨p, hp, b, hb, q, hq, heq₁⟩ := hs₁'
        rw [hp, hb, hq]
        have hrec := hitSet_covers_stateFuel hcod m t X r (s + 1) j' hc₁' hc
          (by omega) hs₁ (by rw [show s + 1 + j' = s + (j' + 1) by omega]; exact hs) hcap
        cases hXp : X p
        · exact Or.inl (by rwa [show hc₁' = (hc₀.1 ++ [(p, false)],
            if b = false then (1 + q) * hc₀.2 else (1 - q) * hc₀.2) by
              rw [← heq₁]; simp [hXp, eq_comm]] at hrec)
        · exact Or.inr (by rwa [show hc₁' = (hc₀.1 ++ [(p, true)],
            if b = true then (1 + q) * hc₀.2 else (1 - q) * hc₀.2) by
              rw [← heq₁]; simp [hXp, eq_comm]] at hrec)

private lemma fairCoinMeasure_stage_le {S : KLBettingStrategy} {c₁ c₂ c₃ : Nat.Partrec.Code}
    (hcod : HasCodes S c₁ c₂ c₃) (m k t : ℕ) :
    fairCoinMeasure
        {X : ℕ → Bool | ∃ j ≤ k, ∃ h c, stateFuel c₁ c₂ c₃ t X j = some (h, c) ∧ (2 : ℚ) ^ m ≤ c} ≤
      (2 : ℝ≥0∞)⁻¹ ^ m := by
  have hsub : {X : ℕ → Bool |
      ∃ j ≤ k, ∃ h c, stateFuel c₁ c₂ c₃ t X j = some (h, c) ∧ (2 : ℚ) ^ m ≤ c} ⊆
      hitSet c₁ c₂ c₃ m t k ([], 1) := fun X ⟨j, hj, h, c, hs, hcap⟩ ↦
    hitSet_covers_stateFuel hcod m t X k 0 j ([], 1) (h, c) hj rfl (by simpa using hs) hcap
  have hle := fairCoinMeasure_hitSet_le hcod m t k ([], 1) (by simp) zero_le_one
  simp only [List.length_nil, pow_zero, one_mul, Rat.cast_one, one_div, ← inv_pow] at hle
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat] at hle
  exact (MeasureTheory.measure_mono hsub).trans hle

private lemma lt_foldr_max_succ (l : List (ℕ × Bool)) :
    ∀ pb ∈ l, pb.1 < l.foldr (fun pb acc ↦ max (pb.1 + 1) acc) 0 := by
  induction l with
  | nil => intro _ hpb; simp at hpb
  | cons hd tl ih =>
    intro pb hpb; rcases List.mem_cons.mp hpb with rfl | htl
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · exact lt_of_lt_of_le (ih pb htl) (le_max_right _ _)

private lemma computablePred_hitStage (c₁ c₂ c₃ : Nat.Partrec.Code) :
    ComputablePred (fun x : (ℕ × List Bool) × ℕ ↦
      ∃ hc, stateWordFuel c₁ c₂ c₃ x.2.unpair.2 x.1.2 x.2.unpair.1 = some hc ∧
        (2 : ℚ) ^ x.1.1 ≤ hc.2) := by
  have hsw : Computable (fun x : (ℕ × List Bool) × ℕ ↦
      stateWordFuel c₁ c₂ c₃ x.2.unpair.2 x.1.2 x.2.unpair.1) :=
    (computable_stateWordFuel c₁ c₂ c₃).comp
      (((Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.snd).pair
        (Computable.snd.comp Computable.fst) |>.pair
        ((Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.snd))
  obtain ⟨fle, hfle, hfle_eq⟩ := ComputablePred.computable_iff.mp computablePred_rat_le
  have hpow := computable_rat_pow.comp (Computable.const (2 : ℚ))
    (Computable.fst.comp (Computable.fst : Computable fun x : (ℕ × List Bool) × ℕ ↦ x.1))
  have hq : ComputablePred (fun z : ((ℕ × List Bool) × ℕ) × (List (ℕ × Bool) × ℚ) ↦
      (2 : ℚ) ^ z.1.1.1 ≤ z.2.2) :=
    ComputablePred.computable_iff.mpr
      ⟨fun z ↦ fle ((2 : ℚ) ^ z.1.1.1, z.2.2),
        hfle.comp ((hpow.comp Computable.fst).pair (Computable.snd.comp Computable.snd)),
        funext fun z ↦ congr_fun hfle_eq ((2 : ℚ) ^ z.1.1.1, z.2.2)⟩
  exact ComputablePred.exists_eq_some_and hsw hq

private lemma isUniformCEOpenSeq_klExceeds {S : KLBettingStrategy} {c₁ c₂ c₃ : Nat.Partrec.Code}
    (hcod : HasCodes S c₁ c₂ c₃) :
    IsUniformCEOpenSeq (fun m : ℕ ↦
      {Y : ℕ → Bool | ∃ k h c, (h, c) ∈ S.state Y k ∧ (2 : ℚ) ^ m ≤ c}) := by
  let P (mσ : ℕ × List Bool) (n : ℕ) : Prop :=
    ∃ hc, stateWordFuel c₁ c₂ c₃ n.unpair.2 mσ.2 n.unpair.1 = some hc ∧ (2 : ℚ) ^ mσ.1 ≤ hc.2
  refine isUniformCEOpenSeq_iff.mpr
    ⟨_, ComputablePred.rePred_exists (p := P) (computablePred_hitStage c₁ c₂ c₃), fun m ↦ ?_⟩
  ext Y; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, P]
  constructor
  · rintro ⟨k, h, c, hmem, hcap⟩
    obtain ⟨t, ht⟩ := stateFuel_complete hcod hmem
    let N := h.foldr (fun pb acc ↦ max (pb.1 + 1) acc) 0
    refine ⟨prefixWord Y N, ⟨Nat.pair k t, (h, c), ?_, hcap⟩,
      prefixWord_self_mem_wordCylinder Y N⟩
    rw [Nat.unpair_pair]; exact stateWordFuel_of_stateFuel ht (lt_foldr_max_succ h)
  · rintro ⟨σ, ⟨n, hc, hw, hcap⟩, hYσ⟩
    exact ⟨n.unpair.1, hc.1, hc.2, stateFuel_sound hcod (stateFuel_eq_of_stateWordFuel hYσ hw),
      hcap⟩

private lemma fairCoinMeasure_klExceeds_le {S : KLBettingStrategy} {c₁ c₂ c₃ : Nat.Partrec.Code}
    (hcod : HasCodes S c₁ c₂ c₃) (m : ℕ) :
    fairCoinMeasure {Y : ℕ → Bool | ∃ k h c, (h, c) ∈ S.state Y k ∧ (2 : ℚ) ^ m ≤ c} ≤
      (2 : ℝ≥0∞)⁻¹ ^ m := by
  let W (s : ℕ) : Set (ℕ → Bool) :=
    {Y : ℕ → Bool | ∃ j ≤ s, ∃ h c, stateFuel c₁ c₂ c₃ s Y j = some (h, c) ∧ (2 : ℚ) ^ m ≤ c}
  have hmono : Monotone W := fun _ _ hle _ ⟨j, hj, h, c, hs, hcap⟩ ↦
    ⟨j, hj.trans hle, h, c, stateFuel_mono c₁ c₂ c₃ hle _ j hs, hcap⟩
  have hUW : {Y : ℕ → Bool | ∃ k h c, (h, c) ∈ S.state Y k ∧ (2 : ℚ) ^ m ≤ c} =
      ⋃ s : ℕ, W s := by
    ext Y; simp only [W, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨k, h, c, hmem, hcap⟩
      obtain ⟨t, ht⟩ := stateFuel_complete hcod hmem
      exact ⟨max k t, k, le_max_left _ _, h, c,
        stateFuel_mono c₁ c₂ c₃ (le_max_right _ _) Y k ht, hcap⟩
    · rintro ⟨s, j, -, h, c, hs, hcap⟩; exact ⟨j, h, c, stateFuel_sound hcod hs, hcap⟩
  rw [hUW, hmono.measure_iUnion]; exact iSup_le fun s ↦ fairCoinMeasure_stage_le hcod m s s

/-- **MLR implies KLR**: every Martin-Löf random sequence `X : ℕ → Bool` is Kolmogorov–Loveland
random. -/
theorem IsMartinLofRandom.isKolmogorovLovelandRandom {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    IsKolmogorovLovelandRandom X := by
  rw [isKolmogorovLovelandRandom_iff]; intro S hS
  obtain ⟨c₁, hc₁⟩ := exists_code_of_partrec S.partrec_nextPos
  obtain ⟨c₂, hc₂⟩ := exists_code_of_partrec S.partrec_betBit
  obtain ⟨c₃, hc₃⟩ := exists_code_of_partrec S.partrec_betFrac
  have hcod : HasCodes S c₁ c₂ c₃ := ⟨hc₁, hc₂, hc₃⟩
  let U : ℕ → Set (ℕ → Bool) := fun m ↦
    {Y : ℕ → Bool | ∃ k h c, (h, c) ∈ S.state Y k ∧ (2 : ℚ) ^ m ≤ c}
  exact isMartinLofRandom_iff.mp hX U
    (isMartinLofTest_iff.mpr ⟨isUniformCEOpenSeq_klExceeds hcod, fairCoinMeasure_klExceeds_le hcod⟩)
    (Set.mem_iInter.mpr fun m ↦ (KLBettingStrategy.succeedsOn_iff_forall_two_pow.mp hS) m)

/-- Existence witness: there exists a Kolmogorov–Loveland random sequence `X : ℕ → Bool`. -/
theorem exists_isKolmogorovLovelandRandom : ∃ X : ℕ → Bool, IsKolmogorovLovelandRandom X :=
  let ⟨X, hX⟩ := exists_isMartinLofRandom; ⟨X, hX.isKolmogorovLovelandRandom⟩

/-- No computable binary sequence `X : ℕ → Bool` is Kolmogorov–Loveland random. -/
theorem not_isKolmogorovLovelandRandom_of_computable {X : ℕ → Bool} (hX : Computable X) :
    ¬ IsKolmogorovLovelandRandom X := by
  rw [not_isKolmogorovLovelandRandom_iff]
  let valid (h : List (ℕ × Bool)) : Bool := decide (h.map Prod.fst = List.range h.length)
  have hvalid : Primrec valid :=
    (Primrec.eq.comp (Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂)
      (Primrec.list_range.comp Primrec.list_length)).decide
  let nextPos (h : List (ℕ × Bool)) : Part ℕ :=
    Part.ofOption (if valid h then some h.length else none)
  let S : KLBettingStrategy :=
    { nextPos := nextPos
      betBit := fun h ↦ Part.some (X h.length)
      betFrac := fun _ ↦ Part.some 1
      partrec_nextPos := (Primrec.ite (Primrec.eq.comp hvalid (Primrec.const true))
        (Primrec.option_some.comp Primrec.list_length) (Primrec.const none)).to_comp.ofOption
      partrec_betBit := (hX.comp Primrec.list_length.to_comp).partrec
      partrec_betFrac := (Computable.const (1 : ℚ)).partrec
      notMem_nextPos := fun h p hp ↦ by
        simp only [nextPos, valid, Part.mem_ofOption] at hp
        split_ifs at hp with hv
        · simp only [Option.mem_def, Option.some.injEq] at hp
          rw [← hp, of_decide_eq_true hv, List.mem_range]; exact Nat.lt_irrefl _
        · simp at hp
      betFrac_mem_Icc := fun _ q hq ↦ by
        simp only [Part.mem_some_iff] at hq; subst hq; norm_num }
  refine ⟨S, KLBettingStrategy.succeedsOn_iff_forall_two_pow.mpr fun m ↦ ?_⟩
  have hrun : ∀ k : ℕ, (List.ofFn (fun i : Fin k ↦ ((i : ℕ), X i)), (2 : ℚ) ^ k) ∈ S.state X k := by
    intro k; induction k with
    | zero => simp [S]
    | succ k ih =>
      let hk := List.ofFn (fun i : Fin k ↦ ((i : ℕ), X i))
      have hfst : hk.map Prod.fst = List.range k :=
        List.ext_getElem (by simp [hk]) fun i _ _ ↦ by simp [hk]
      refine KLBettingStrategy.mem_state_succ_iff.mpr ⟨hk, (2 : ℚ) ^ k, k, X k, 1, ih,
        by simp [S, nextPos, valid, hfst, hk], by simp [S, hk], by simp [S],
        by rw [List.ofFn_succ']; simp [hk], by simp [pow_succ']; ring⟩
  exact ⟨m, _, _, hrun m, le_rfl⟩

/-- Non-tautology witness: there exists a sequence `X : ℕ → Bool` that is not
Kolmogorov–Loveland random. -/
theorem exists_not_isKolmogorovLovelandRandom : ∃ X : ℕ → Bool, ¬ IsKolmogorovLovelandRandom X :=
  ⟨fun _ ↦ false, not_isKolmogorovLovelandRandom_of_computable (Computable.const false)⟩

end InclusionAndSeparation

end Computability
