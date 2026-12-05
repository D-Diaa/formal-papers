module

public import PaperLib.Computability.Complexity.NotAllEqualSAT.Defs
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Canonical 2-MIN-SAT and Symmetric 2-MIN-SAT: Carriers, Encoding, and $\mathrm{NP}$ Membership

Canonical `Fin`-indexed 2-MIN-SAT (`PaperLib.Computability.TwoMinSATInstance`,
`PaperLib.Computability.twoMinSATLanguage`) and symmetric 2-MIN-SAT
(`PaperLib.Computability.symmTwoMinSATLanguage`), prefix-free unary bit-string encoding
(`PaperLib.Computability.encodeTwoMinSAT`), polynomial-time token and clause-field extractors, and
unconditional $\mathrm{NP}$-membership (`PaperLib.Computability.twoMinSATLanguage_inNP`,
`PaperLib.Computability.symmTwoMinSATLanguage_inNP`) strictly under standard Lean axioms.

## Main definitions

- `PaperLib.Computability.MinSATLiteral`, `PaperLib.Computability.TwoMinSATClause`,
  `PaperLib.Computability.TwoMinSATClause.Satisfies`,
  `PaperLib.Computability.TwoMinSATClause.HasLit`: literals, clauses of width at most two, and
  satisfaction semantics.
- `PaperLib.Computability.TwoMinSATInstance`,
  `PaperLib.Computability.TwoMinSATInstance.numUnsatisfied`,
  `PaperLib.Computability.TwoMinSATInstance.IsFeasible`,
  `PaperLib.Computability.twoMinSATLanguage`, `PaperLib.Computability.symmTwoMinSATLanguage`:
  2-MIN-SAT and symmetric 2-MIN-SAT instances and decision languages.
- `PaperLib.Computability.clauseTokens`, `PaperLib.Computability.twoMinSATTokens`,
  `PaperLib.Computability.encodeTwoMinSAT`: fixed-width clause token stream and prefix-free unary
  bit-string encoding.
- `PaperLib.Computability.TwoMinSATInstance.clauseIsBinary`,
  `PaperLib.Computability.TwoMinSATInstance.clauseLit1Var`,
  `PaperLib.Computability.TwoMinSATInstance.clauseLit1Pol`,
  `PaperLib.Computability.TwoMinSATInstance.clauseLit2Var`,
  `PaperLib.Computability.TwoMinSATInstance.clauseLit2Pol`: clause-field extractors.

## Main results

- `PaperLib.Computability.TwoMinSATClause.satisfies_iff_exists_hasLit`,
  `PaperLib.Computability.TwoMinSATInstance.numUnsatisfied_eq_countP`,
  `PaperLib.Computability.TwoMinSATInstance.numUnsatisfied_le_length`,
  `PaperLib.Computability.symmTwoMinSATLanguage_subset_twoMinSATLanguage`: structural properties
  and non-vacuity (`PaperLib.Computability.exists_mem_and_not_mem_twoMinSATLanguage`,
  `PaperLib.Computability.exists_mem_and_not_mem_symmTwoMinSATLanguage`).
- `PaperLib.Computability.encodeTwoMinSAT_injective`,
  `PaperLib.Computability.numVars_le_length_encodeTwoMinSAT`,
  `PaperLib.Computability.target_le_length_encodeTwoMinSAT`,
  `PaperLib.Computability.two_add_five_mul_clauses_le_length_encodeTwoMinSAT`: injectivity and
  size bounds of the canonical unary encoding.
- `PaperLib.Computability.computableInPolyTime_numVars_twoMinSAT`,
  `PaperLib.Computability.computableInPolyTime_target_twoMinSAT`,
  `PaperLib.Computability.computableInPolyTime_numClauses_twoMinSAT`,
  `PaperLib.Computability.computableInPolyTime_clauseIsBinary_twoMinSAT`,
  `PaperLib.Computability.computableInPolyTime_clauseLit1Var_twoMinSAT`,
  `PaperLib.Computability.computableInPolyTime_clauseLit1Pol_twoMinSAT`,
  `PaperLib.Computability.computableInPolyTime_clauseLit2Var_twoMinSAT`,
  `PaperLib.Computability.computableInPolyTime_clauseLit2Pol_twoMinSAT`: polynomial-time
  field extractors.
- `PaperLib.Computability.twoMinSATLanguage_inNP`,
  `PaperLib.Computability.symmTwoMinSATLanguage_inNP`: unconditional $\mathrm{NP}$ membership.

## References

- R. Kohli, R. Krishnamurti, and P. Mirchandani, "The Minimum Satisfiability Problem,"
  *SIAM J. Discrete Math.* **7** (1994), 275–283, DOI `10.1137/s0895480191220836`.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, ISBN `978-0-521-42426-4`.
-/

public section

namespace PaperLib.Computability

open _root_.Computability

/-! ### Section 1: Literals, Clauses, and Semantics -/

/-- A literal `(v, pol)` over `n` Boolean variables indexed by `Fin n`. -/
abbrev MinSATLiteral (n : ℕ) : Type := Fin n × Bool

/-- A disjunctive clause of width at most two over `n` Boolean variables indexed by `Fin n`. -/
inductive TwoMinSATClause (n : ℕ) : Type
  /-- A unit literal clause `l`. -/
  | unit (l : MinSATLiteral n)
  /-- A binary disjunctive clause `l₁ ∨ l₂`. -/
  | binary (l₁ l₂ : MinSATLiteral n)
  deriving DecidableEq

namespace TwoMinSATClause

/-- Satisfaction of a 2-MIN-SAT clause `c` under truth assignment `τ : Fin n → Bool`. -/
def Satisfies {n : ℕ} (c : TwoMinSATClause n) (τ : Fin n → Bool) : Prop :=
  match c with
  | .unit l => τ l.1 = l.2
  | .binary l₁ l₂ => τ l₁.1 = l₁.2 ∨ τ l₂.1 = l₂.2

/-- Definitional unfolding of `TwoMinSATClause.Satisfies`. -/
lemma satisfies_def {n : ℕ} (c : TwoMinSATClause n) (τ : Fin n → Bool) :
    c.Satisfies τ =
      (match c with
      | .unit l => τ l.1 = l.2
      | .binary l₁ l₂ => τ l₁.1 = l₁.2 ∨ τ l₂.1 = l₂.2) := by rfl

/-- A unit clause `(l)` is satisfied by `τ` if and only if `τ l.1 = l.2`. -/
@[simp, grind =] lemma satisfies_unit {n : ℕ} (l : MinSATLiteral n) (τ : Fin n → Bool) :
    (TwoMinSATClause.unit l).Satisfies τ ↔ τ l.1 = l.2 := by rfl

/-- A binary clause `(l₁ ∨ l₂)` is satisfied by `τ` if and only if
`τ l₁.1 = l₁.2 ∨ τ l₂.1 = l₂.2`. -/
@[simp, grind =] lemma satisfies_binary {n : ℕ} (l₁ l₂ : MinSATLiteral n) (τ : Fin n → Bool) :
    (TwoMinSATClause.binary l₁ l₂).Satisfies τ ↔ τ l₁.1 = l₁.2 ∨ τ l₂.1 = l₂.2 := by rfl

/-- Decidability of `TwoMinSATClause.Satisfies`. -/
instance instDecidableSatisfies {n : ℕ} (c : TwoMinSATClause n) (τ : Fin n → Bool) :
    Decidable (c.Satisfies τ) :=
  match c with
  | .unit l => decidable_of_iff (τ l.1 = l.2) (satisfies_unit l τ).symm
  | .binary l₁ l₂ => decidable_of_iff (τ l₁.1 = l₁.2 ∨ τ l₂.1 = l₂.2)
      (satisfies_binary l₁ l₂ τ).symm

/-- Predicate asserting that literal `l` occurs in clause `c`. -/
def HasLit {n : ℕ} (c : TwoMinSATClause n) (l : MinSATLiteral n) : Prop :=
  match c with
  | .unit l₀ => l = l₀
  | .binary l₁ l₂ => l = l₁ ∨ l = l₂

/-- Definitional unfolding of `TwoMinSATClause.HasLit`. -/
lemma hasLit_def {n : ℕ} (c : TwoMinSATClause n) (l : MinSATLiteral n) :
    c.HasLit l = (match c with | .unit l₀ => l = l₀ | .binary l₁ l₂ => l = l₁ ∨ l = l₂) := by rfl

/-- A literal `l` occurs in a unit clause `(.unit l₀)` if and only if `l = l₀`. -/
@[simp, grind =] lemma hasLit_unit {n : ℕ} (l₀ l : MinSATLiteral n) :
    (TwoMinSATClause.unit l₀).HasLit l ↔ l = l₀ := by rfl

/-- A literal `l` occurs in a binary clause `(.binary l₁ l₂)` if and only if
`l = l₁ ∨ l = l₂`. -/
@[simp, grind =] lemma hasLit_binary {n : ℕ} (l₁ l₂ l : MinSATLiteral n) :
    (TwoMinSATClause.binary l₁ l₂).HasLit l ↔ l = l₁ ∨ l = l₂ := by rfl

/-- Decidability of `TwoMinSATClause.HasLit`. -/
instance instDecidableHasLit {n : ℕ} (c : TwoMinSATClause n) (l : MinSATLiteral n) :
    Decidable (c.HasLit l) :=
  match c with
  | .unit l₀ => decidable_of_iff (l = l₀) (hasLit_unit l₀ l).symm
  | .binary l₁ l₂ => decidable_of_iff (l = l₁ ∨ l = l₂) (hasLit_binary l₁ l₂ l).symm

/-- A clause `c` is satisfied by `τ` if and only if some literal occurring in `c` holds
under `τ`. -/
theorem satisfies_iff_exists_hasLit {n : ℕ} (c : TwoMinSATClause n) (τ : Fin n → Bool) :
    c.Satisfies τ ↔ ∃ l : MinSATLiteral n, c.HasLit l ∧ τ l.1 = l.2 := by
  cases c with
  | unit l₀ => simp
  | binary l₁ l₂ =>
    simp only [satisfies_binary, hasLit_binary]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨l₁, Or.inl rfl, h1⟩) (fun h2 ↦ ⟨l₂, Or.inr rfl, h2⟩),
      fun ⟨_, hl, hτ⟩ ↦ hl.elim (fun h1 ↦ Or.inl (h1 ▸ hτ)) (fun h2 ↦ Or.inr (h2 ▸ hτ))⟩

end TwoMinSATClause

/-! ### Section 2: `TwoMinSATInstance`, Languages, and Witnesses -/

/-- Canonical instance of the 2-MIN-SAT decision problem: a variable count `numVars`, a list of
unit or binary clauses over `Fin numVars`, and a lower-bound `target` on the number of unsatisfied
clauses. -/
structure TwoMinSATInstance where
  /-- The number of Boolean variables in the instance. -/
  numVars : ℕ
  /-- The list of unit or binary clauses over `Fin numVars`. -/
  clauses : List (TwoMinSATClause numVars)
  /-- The required minimum number of unsatisfied clauses. -/
  target : ℕ
  deriving DecidableEq

/-- Extensionality for `TwoMinSATInstance`. -/
@[ext] theorem TwoMinSATInstance.ext {Φ₁ Φ₂ : TwoMinSATInstance}
    (hn : Φ₁.numVars = Φ₂.numVars) (hc : HEq Φ₁.clauses Φ₂.clauses)
    (ht : Φ₁.target = Φ₂.target) : Φ₁ = Φ₂ := by
  cases Φ₁; cases Φ₂; simp only at hn hc ht; subst hn ht; cases hc; rfl

namespace TwoMinSATInstance

/-- Number of clauses in `Φ` left unsatisfied by truth assignment `τ`. -/
def numUnsatisfied (Φ : TwoMinSATInstance) (τ : Fin Φ.numVars → Bool) : ℕ :=
  (Φ.clauses.filter fun c ↦ !decide (c.Satisfies τ)).length

/-- Definitional unfolding of `TwoMinSATInstance.numUnsatisfied`. -/
lemma numUnsatisfied_def (Φ : TwoMinSATInstance) (τ : Fin Φ.numVars → Bool) :
    Φ.numUnsatisfied τ = (Φ.clauses.filter fun c ↦ !decide (c.Satisfies τ)).length := by rfl

/-- Equivalence of `TwoMinSATInstance.numUnsatisfied` with `List.countP`. -/
theorem numUnsatisfied_eq_countP (Φ : TwoMinSATInstance) (τ : Fin Φ.numVars → Bool) :
    Φ.numUnsatisfied τ = Φ.clauses.countP (fun c ↦ !decide (c.Satisfies τ)) := by
  rw [numUnsatisfied_def, List.countP_eq_length_filter]

/-- `TwoMinSATInstance.numUnsatisfied` is bounded above by `Φ.clauses.length`. -/
theorem numUnsatisfied_le_length (Φ : TwoMinSATInstance) (τ : Fin Φ.numVars → Bool) :
    Φ.numUnsatisfied τ ≤ Φ.clauses.length := by
  rw [numUnsatisfied_def]
  exact List.length_filter_le _ _

/-- Feasibility of a `TwoMinSATInstance`: existence of a truth assignment leaving at least
`Φ.target` clauses unsatisfied. -/
def IsFeasible (Φ : TwoMinSATInstance) : Prop :=
  ∃ τ : Fin Φ.numVars → Bool, Φ.target ≤ Φ.numUnsatisfied τ

/-- Definitional unfolding of `TwoMinSATInstance.IsFeasible`. -/
lemma isFeasible_def (Φ : TwoMinSATInstance) :
    Φ.IsFeasible = (∃ τ : Fin Φ.numVars → Bool, Φ.target ≤ Φ.numUnsatisfied τ) := by rfl

/-- Equivalence characterization of `TwoMinSATInstance.IsFeasible`. -/
lemma isFeasible_iff {Φ : TwoMinSATInstance} :
    Φ.IsFeasible ↔ ∃ τ : Fin Φ.numVars → Bool, Φ.target ≤ Φ.numUnsatisfied τ := by rfl

/-- Decidability of `TwoMinSATInstance.IsFeasible`. -/
instance instDecidableIsFeasible (Φ : TwoMinSATInstance) : Decidable Φ.IsFeasible :=
  decidable_of_iff (∃ τ : Fin Φ.numVars → Bool, Φ.target ≤ Φ.numUnsatisfied τ) isFeasible_iff.symm

end TwoMinSATInstance

/-- The canonical 2-MIN-SAT decision language over `TwoMinSATInstance`. -/
def twoMinSATLanguage : Set TwoMinSATInstance := {Φ | Φ.IsFeasible}

/-- Definitional unfolding of `twoMinSATLanguage`. -/
lemma twoMinSATLanguage_def :
    twoMinSATLanguage = {Φ : TwoMinSATInstance | Φ.IsFeasible} := by rfl

/-- Membership characterization for `twoMinSATLanguage`. -/
@[simp, grind =] lemma mem_twoMinSATLanguage_iff {Φ : TwoMinSATInstance} :
    Φ ∈ twoMinSATLanguage ↔ Φ.IsFeasible := by rfl

/-- The symmetric 2-MIN-SAT decision language: 2-MIN-SAT instances with positive `target` and
clause count `2 * target`. -/
def symmTwoMinSATLanguage : Set TwoMinSATInstance :=
  {Φ | 0 < Φ.target ∧ 2 * Φ.target = Φ.clauses.length ∧ Φ.IsFeasible}

/-- Definitional unfolding of `symmTwoMinSATLanguage`. -/
lemma symmTwoMinSATLanguage_def :
    symmTwoMinSATLanguage =
      {Φ : TwoMinSATInstance | 0 < Φ.target ∧ 2 * Φ.target = Φ.clauses.length ∧ Φ.IsFeasible} := by
  rfl

/-- Membership characterization for `symmTwoMinSATLanguage`. -/
lemma mem_symmTwoMinSATLanguage_iff {Φ : TwoMinSATInstance} :
    Φ ∈ symmTwoMinSATLanguage ↔
      0 < Φ.target ∧ 2 * Φ.target = Φ.clauses.length ∧ Φ.IsFeasible := by rfl

/-- Inclusion of `symmTwoMinSATLanguage` into `twoMinSATLanguage`. -/
theorem symmTwoMinSATLanguage_subset_twoMinSATLanguage :
    symmTwoMinSATLanguage ⊆ twoMinSATLanguage := by
  intro Φ h
  exact mem_twoMinSATLanguage_iff.mpr (mem_symmTwoMinSATLanguage_iff.mp h).2.2

/-- Concrete feasible symmetric 2-MIN-SAT witness: unit clauses `(x₀)` and `(¬x₀)` with target
`1`. -/
def yesWitnessTwoMinSAT : TwoMinSATInstance :=
  ⟨1, [.unit (⟨0, by omega⟩, true), .unit (⟨0, by omega⟩, false)], 1⟩

/-- Concrete infeasible 2-MIN-SAT witness: unit clauses `(x₀)` and `(¬x₀)` with target `2`. -/
def noWitnessTwoMinSAT : TwoMinSATInstance :=
  ⟨1, [.unit (⟨0, by omega⟩, true), .unit (⟨0, by omega⟩, false)], 2⟩

/-- Concrete infeasible symmetric 2-MIN-SAT witness satisfying `0 < target` and
`2 * target = clauses.length`: two copies of `(x₀ ∨ ¬x₀)` with target `1`. -/
def noWitnessSymmTwoMinSAT : TwoMinSATInstance :=
  ⟨1, [.binary (⟨0, by omega⟩, true) (⟨0, by omega⟩, false),
       .binary (⟨0, by omega⟩, true) (⟨0, by omega⟩, false)], 1⟩

/-- `yesWitnessTwoMinSAT` belongs to `symmTwoMinSATLanguage`. -/
theorem yesWitnessTwoMinSAT_mem_symm : yesWitnessTwoMinSAT ∈ symmTwoMinSATLanguage := by
  refine ⟨by decide, by decide, ⟨fun _ ↦ true, ?_⟩⟩
  simp [yesWitnessTwoMinSAT, TwoMinSATInstance.numUnsatisfied]

/-- `yesWitnessTwoMinSAT` belongs to `twoMinSATLanguage`. -/
theorem yesWitnessTwoMinSAT_mem : yesWitnessTwoMinSAT ∈ twoMinSATLanguage :=
  symmTwoMinSATLanguage_subset_twoMinSATLanguage yesWitnessTwoMinSAT_mem_symm

/-- `noWitnessTwoMinSAT` does not belong to `twoMinSATLanguage`. -/
theorem noWitnessTwoMinSAT_not_mem : noWitnessTwoMinSAT ∉ twoMinSATLanguage := by
  rintro ⟨τ, hτ⟩
  dsimp only [noWitnessTwoMinSAT] at τ
  cases h0 : τ 0 <;>
    simp [noWitnessTwoMinSAT, TwoMinSATInstance.numUnsatisfied, h0] at hτ

/-- `noWitnessTwoMinSAT` does not belong to `symmTwoMinSATLanguage`. -/
theorem noWitnessTwoMinSAT_not_mem_symm : noWitnessTwoMinSAT ∉ symmTwoMinSATLanguage :=
  fun h ↦ noWitnessTwoMinSAT_not_mem (symmTwoMinSATLanguage_subset_twoMinSATLanguage h)

/-- `noWitnessSymmTwoMinSAT` does not belong to `symmTwoMinSATLanguage`. -/
theorem noWitnessSymmTwoMinSAT_not_mem_symm : noWitnessSymmTwoMinSAT ∉ symmTwoMinSATLanguage := by
  rintro ⟨_, _, τ, hτ⟩
  dsimp only [noWitnessSymmTwoMinSAT] at τ
  cases h0 : τ 0 <;>
    simp [noWitnessSymmTwoMinSAT, TwoMinSATInstance.numUnsatisfied, h0] at hτ

/-- Non-vacuity: `twoMinSATLanguage` contains both feasible and infeasible instances. -/
theorem exists_mem_and_not_mem_twoMinSATLanguage :
    ∃ Φ₁ Φ₂ : TwoMinSATInstance, Φ₁ ∈ twoMinSATLanguage ∧ Φ₂ ∉ twoMinSATLanguage :=
  ⟨yesWitnessTwoMinSAT, noWitnessTwoMinSAT, yesWitnessTwoMinSAT_mem, noWitnessTwoMinSAT_not_mem⟩

/-- Non-vacuity: `symmTwoMinSATLanguage` contains both feasible and infeasible symmetric
instances. -/
theorem exists_mem_and_not_mem_symmTwoMinSATLanguage :
    ∃ Φ₁ Φ₂ : TwoMinSATInstance, Φ₁ ∈ symmTwoMinSATLanguage ∧ Φ₂ ∉ symmTwoMinSATLanguage :=
  ⟨yesWitnessTwoMinSAT, noWitnessTwoMinSAT,
    yesWitnessTwoMinSAT_mem_symm, noWitnessTwoMinSAT_not_mem_symm⟩

/-! ### Section 3: Prefix-Free Unary Encoding and Injectivity -/

/-- Fixed-length 5-token encoding of `c : TwoMinSATClause n` as natural numbers:
`[0, v, p, 0, 0]` for `.unit (v, p)` and `[1, v₁, p₁, v₂, p₂]` for `.binary (v₁, p₁) (v₂, p₂)`,
with Boolean polarity encoded as `cond b 1 0`. -/
def clauseTokens {n : ℕ} : TwoMinSATClause n → List ℕ
  | .unit l => [0, l.1.1, cond l.2 1 0, 0, 0]
  | .binary l₁ l₂ => [1, l₁.1.1, cond l₁.2 1 0, l₂.1.1, cond l₂.2 1 0]

/-- `clauseTokens` on a unit clause. -/
@[simp, grind =] lemma clauseTokens_unit {n : ℕ} (l : MinSATLiteral n) :
    clauseTokens (TwoMinSATClause.unit l) = [0, l.1.1, cond l.2 1 0, 0, 0] := by rfl

/-- `clauseTokens` on a binary clause. -/
@[simp, grind =] lemma clauseTokens_binary {n : ℕ} (l₁ l₂ : MinSATLiteral n) :
    clauseTokens (TwoMinSATClause.binary l₁ l₂) =
      [1, l₁.1.1, cond l₁.2 1 0, l₂.1.1, cond l₂.2 1 0] := by rfl

/-- Every `clauseTokens c` has length `5`. -/
@[simp, grind =] lemma length_clauseTokens {n : ℕ} (c : TwoMinSATClause n) :
    (clauseTokens c).length = 5 := by cases c <;> rfl

/-- Full unary token stream for `Φ : TwoMinSATInstance`: `numVars`, `target`, followed by five
tokens per clause. -/
def twoMinSATTokens (Φ : TwoMinSATInstance) : List ℕ :=
  Φ.numVars :: Φ.target :: Φ.clauses.flatMap clauseTokens

/-- Definitional unfolding of `twoMinSATTokens`. -/
lemma twoMinSATTokens_def (Φ : TwoMinSATInstance) :
    twoMinSATTokens Φ = Φ.numVars :: Φ.target :: Φ.clauses.flatMap clauseTokens := by rfl

/-- Length of `twoMinSATTokens Φ`. -/
@[simp, grind =] lemma length_twoMinSATTokens (Φ : TwoMinSATInstance) :
    (twoMinSATTokens Φ).length = 2 + 5 * Φ.clauses.length := by
  simp only [twoMinSATTokens, List.length_cons, List.length_flatMap, length_clauseTokens,
    List.map_const', List.sum_replicate, smul_eq_mul]
  omega

/-- Canonical prefix-free unary bit-string encoding of `Φ : TwoMinSATInstance`: `numVars` and
`target` followed by five unary tokens (`1^k 0`) per clause. -/
def encodeTwoMinSAT (Φ : TwoMinSATInstance) : List Bool :=
  (twoMinSATTokens Φ).flatMap encodeUnaryNat

/-- Definitional unfolding of `encodeTwoMinSAT`. -/
lemma encodeTwoMinSAT_def (Φ : TwoMinSATInstance) :
    encodeTwoMinSAT Φ = (twoMinSATTokens Φ).flatMap encodeUnaryNat := by rfl

/-- `Φ.numVars` is bounded above by the bit-length of `encodeTwoMinSAT Φ`. -/
theorem numVars_le_length_encodeTwoMinSAT (Φ : TwoMinSATInstance) :
    Φ.numVars ≤ (encodeTwoMinSAT Φ).length := by
  simp [encodeTwoMinSAT, twoMinSATTokens]; omega

/-- `Φ.target` is bounded above by the bit-length of `encodeTwoMinSAT Φ`. -/
theorem target_le_length_encodeTwoMinSAT (Φ : TwoMinSATInstance) :
    Φ.target ≤ (encodeTwoMinSAT Φ).length := by
  simp [encodeTwoMinSAT, twoMinSATTokens]; omega

private lemma filterMap_false_flatMap_encodeUnaryNat (ts : List ℕ) :
    (ts.flatMap encodeUnaryNat).filterMap (fun b ↦ if b then none else some ()) =
      unaryUnit ts.length := by
  induction ts with
  | nil => simp [unaryUnit_zero]
  | cons k ts ih =>
    have hrep : (List.replicate k true).filterMap (fun b ↦ if b then none else some ()) = [] := by
      induction k with | zero => rfl | succ k ihk => simp [List.replicate_succ, ihk]
    rw [List.flatMap_cons, List.filterMap_append, encodeUnaryNat_def, List.filterMap_append, hrep,
      ih, List.length_cons, unaryUnit_succ]; rfl

private lemma filterMap_false_encodeTwoMinSAT (Φ : TwoMinSATInstance) :
    (encodeTwoMinSAT Φ).filterMap (fun b ↦ if b then none else some ()) =
      unaryUnit (2 + 5 * Φ.clauses.length) := by
  rw [encodeTwoMinSAT_def, filterMap_false_flatMap_encodeUnaryNat, length_twoMinSATTokens]

/-- The bit-length of `encodeTwoMinSAT Φ` is at least `2 + 5 * Φ.clauses.length`. -/
theorem two_add_five_mul_clauses_le_length_encodeTwoMinSAT (Φ : TwoMinSATInstance) :
    2 + 5 * Φ.clauses.length ≤ (encodeTwoMinSAT Φ).length := by
  have h := congrArg List.length (filterMap_false_encodeTwoMinSAT Φ)
  rw [length_unaryUnit] at h
  exact h ▸ List.length_filterMap_le _ _

private lemma flatMap_five_getD {α : Type*} (f : α → List ℕ) (hf : ∀ a, (f a).length = 5)
    (L : List α) (j r : ℕ) (hr : r < 5) :
    (L.flatMap f).getD (5 * j + r) 0 = (L[j]?.map fun a ↦ (f a).getD r 0).getD 0 := by
  induction L generalizing j with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD]
    cases j with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [hf]; omega)]
      simp [List.getD_eq_getElem?_getD]
    | succ j' =>
      rw [List.getElem?_append_right (by rw [hf]; omega),
        show 5 * (j' + 1) + r - (f a).length = 5 * j' + r by rw [hf]; omega,
        ← List.getD_eq_getElem?_getD, ih j']; rfl

private lemma nthUnaryToken_encodeTwoMinSAT (Φ : TwoMinSATInstance) (r : ℕ) :
    nthUnaryToken (encodeTwoMinSAT Φ) r = (twoMinSATTokens Φ).getD r 0 := by
  rw [encodeTwoMinSAT_def, nthUnaryToken_flatMap_encodeUnaryNat]

private lemma decide_cond_one_zero (b : Bool) : decide ((cond b 1 0 : ℕ) = 1) = b := by
  cases b <;> rfl

private lemma clauseToken_eq_map_getD (Φ : TwoMinSATInstance) (j r : ℕ) (hr : r < 5) :
    nthUnaryToken (encodeTwoMinSAT Φ) (5 * j + (r + 2)) =
      (Φ.clauses[j]?.map fun c ↦ (clauseTokens c).getD r 0).getD 0 := by
  rw [show 5 * j + (r + 2) = (5 * j + r) + 2 by omega, nthUnaryToken_encodeTwoMinSAT,
    twoMinSATTokens, List.getD_cons_succ, List.getD_cons_succ,
    flatMap_five_getD _ length_clauseTokens Φ.clauses j r hr]

/-- `encodeTwoMinSAT` is injective on `TwoMinSATInstance`. -/
theorem encodeTwoMinSAT_injective : Function.Injective encodeTwoMinSAT := by
  intro ⟨n₁, cs₁, t₁⟩ ⟨n₂, cs₂, t₂⟩ heq
  have hn : n₁ = n₂ := by
    simpa [nthUnaryToken_encodeTwoMinSAT, twoMinSATTokens] using
      congrArg (fun s ↦ nthUnaryToken s 0) heq
  have ht : t₁ = t₂ := by
    simpa [nthUnaryToken_encodeTwoMinSAT, twoMinSATTokens] using
      congrArg (fun s ↦ nthUnaryToken s 1) heq
  subst hn; subst ht; congr 1
  have hlen : cs₁.length = cs₂.length := by
    have h := congrArg
      (fun s ↦ (s.filterMap fun b ↦ if b then none else some ()).length) heq
    rw [filterMap_false_encodeTwoMinSAT, filterMap_false_encodeTwoMinSAT,
      length_unaryUnit, length_unaryUnit] at h
    dsimp only at h; omega
  refine List.ext_getElem hlen fun j hj1 hj2 ↦ ?_
  have hrow (r : ℕ) (hr : r < 5) :
      (clauseTokens (cs₁[j]'hj1)).getD r 0 = (clauseTokens (cs₂[j]'hj2)).getD r 0 := by
    simpa [clauseToken_eq_map_getD _ j r hr, List.getElem?_eq_getElem hj1,
      List.getElem?_eq_getElem hj2] using
      congrArg (fun s ↦ nthUnaryToken s (5 * j + (r + 2))) heq
  have hp (b₁ b₂ : Bool) (h : (cond b₁ 1 0 : ℕ) = cond b₂ 1 0) : b₁ = b₂ := by
    simpa [decide_cond_one_zero] using congrArg (fun x ↦ decide (x = 1)) h
  cases hc1 : cs₁[j]'hj1 with
  | unit l₁ =>
    cases hc2 : cs₂[j]'hj2 with
    | unit l₂ =>
      have h1 := hrow 1 (by omega); have h2 := hrow 2 (by omega)
      simp only [hc1, hc2, clauseTokens_unit, List.getD_cons_succ, List.getD_cons_zero] at h1 h2
      rw [Prod.ext (Fin.ext h1) (hp _ _ h2)]
    | binary l₂₁ l₂₂ =>
      have h0 := hrow 0 (by omega)
      simp only [hc1, hc2, clauseTokens_unit, clauseTokens_binary, List.getD_cons_zero] at h0
      omega
  | binary l₁₁ l₁₂ =>
    cases hc2 : cs₂[j]'hj2 with
    | unit l₂ =>
      have h0 := hrow 0 (by omega)
      simp only [hc1, hc2, clauseTokens_unit, clauseTokens_binary, List.getD_cons_zero] at h0
      omega
    | binary l₂₁ l₂₂ =>
      have h1 := hrow 1 (by omega); have h2 := hrow 2 (by omega)
      have h3 := hrow 3 (by omega); have h4 := hrow 4 (by omega)
      simp only [hc1, hc2, clauseTokens_binary, List.getD_cons_succ, List.getD_cons_zero]
        at h1 h2 h3 h4
      rw [Prod.ext (Fin.ext h1) (hp _ _ h2), Prod.ext (Fin.ext h3) (hp _ _ h4)]

/-! ### Section 4: Polynomial-Time Token Extractors and $\mathrm{NP}$ Membership -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

/-- Viewing `encodeTwoMinSAT Φ` directly as a bit-string is computable in polynomial time. -/
theorem twoMinSAT_encode_id :
    ComputableInPolyTime encodeTwoMinSAT (id : List Bool → List Bool) encodeTwoMinSAT :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Extracting `Φ.numVars` (in unary) from `encodeTwoMinSAT Φ` is computable in polynomial
time. -/
theorem computableInPolyTime_numVars_twoMinSAT :
    ComputableInPolyTime encodeTwoMinSAT unaryUnit (fun Φ ↦ Φ.numVars) :=
  ((twoMinSAT_encode_id.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq
    fun Φ ↦ nthUnaryToken_encodeTwoMinSAT Φ 0

/-- Extracting `Φ.target` (in unary) from `encodeTwoMinSAT Φ` is computable in polynomial
time. -/
theorem computableInPolyTime_target_twoMinSAT :
    ComputableInPolyTime encodeTwoMinSAT unaryUnit (fun Φ ↦ Φ.target) :=
  ((twoMinSAT_encode_id.prodMk (pconst 1)).comp computableInPolyTime_nthUnaryToken).of_eq
    fun Φ ↦ nthUnaryToken_encodeTwoMinSAT Φ 1

/-- Extracting `Φ.clauses.length` (in unary) from `encodeTwoMinSAT Φ` is computable in
polynomial time. -/
theorem computableInPolyTime_numClauses_twoMinSAT :
    ComputableInPolyTime encodeTwoMinSAT unaryUnit (fun Φ ↦ Φ.clauses.length) := by
  have htok :
      ComputableInPolyTime encodeTwoMinSAT unaryUnit (fun Φ ↦ 2 + 5 * Φ.clauses.length) :=
    (computableInPolyTime_filterMap (fun b : Bool ↦ if b then none else some ())).reencode
      fun Φ ↦ (filterMap_false_encodeTwoMinSAT Φ).symm
  exact (pdiv (psub htok (pconst 2)) (pconst 5)).of_eq fun _ ↦ by omega

private lemma computableInPolyTime_clauseToken_twoMinSAT (off : ℕ) :
    ComputableInPolyTime (encodeProdList encodeTwoMinSAT unaryUnit) unaryUnit
      (fun p ↦ nthUnaryToken (encodeTwoMinSAT p.1) (5 * p.2 + off)) :=
  ((pfst.comp twoMinSAT_encode_id).prodMk
    (padd (pmul (pconst 5) psnd) (pconst off))).comp computableInPolyTime_nthUnaryToken

namespace TwoMinSATInstance

/-- Whether clause `j` of `Φ` is a binary clause (`false` if unit or out of bounds). -/
def clauseIsBinary (Φ : TwoMinSATInstance) (j : ℕ) : Bool :=
  (Φ.clauses[j]?.map fun c ↦ match c with | .unit _ => false | .binary _ _ => true).getD false

/-- Variable index of the first literal of clause `j` in `Φ` (`0` if out of bounds). -/
def clauseLit1Var (Φ : TwoMinSATInstance) (j : ℕ) : ℕ :=
  (Φ.clauses[j]?.map fun c ↦ match c with | .unit l => l.1.1 | .binary l₁ _ => l₁.1.1).getD 0

/-- Polarity bit of the first literal of clause `j` in `Φ` (`false` if out of bounds). -/
def clauseLit1Pol (Φ : TwoMinSATInstance) (j : ℕ) : Bool :=
  (Φ.clauses[j]?.map fun c ↦ match c with | .unit l => l.2 | .binary l₁ _ => l₁.2).getD false

/-- Variable index of the second literal of clause `j` in `Φ` (`0` if unit or out of bounds). -/
def clauseLit2Var (Φ : TwoMinSATInstance) (j : ℕ) : ℕ :=
  (Φ.clauses[j]?.map fun c ↦ match c with | .unit _ => 0 | .binary _ l₂ => l₂.1.1).getD 0

/-- Polarity bit of the second literal of clause `j` in `Φ` (`false` if unit or out of
bounds). -/
def clauseLit2Pol (Φ : TwoMinSATInstance) (j : ℕ) : Bool :=
  (Φ.clauses[j]?.map fun c ↦ match c with | .unit _ => false | .binary _ l₂ => l₂.2).getD false

/-- Definitional unfolding of `TwoMinSATInstance.clauseIsBinary`. -/
lemma clauseIsBinary_def (Φ : TwoMinSATInstance) (j : ℕ) :
    Φ.clauseIsBinary j =
      (Φ.clauses[j]?.map fun c ↦
        match c with | .unit _ => false | .binary _ _ => true).getD false := by rfl

/-- Definitional unfolding of `TwoMinSATInstance.clauseLit1Var`. -/
lemma clauseLit1Var_def (Φ : TwoMinSATInstance) (j : ℕ) :
    Φ.clauseLit1Var j =
      (Φ.clauses[j]?.map fun c ↦
        match c with | .unit l => l.1.val | .binary l₁ _ => l₁.1.val).getD 0 := by rfl

/-- Definitional unfolding of `TwoMinSATInstance.clauseLit1Pol`. -/
lemma clauseLit1Pol_def (Φ : TwoMinSATInstance) (j : ℕ) :
    Φ.clauseLit1Pol j =
      (Φ.clauses[j]?.map fun c ↦
        match c with | .unit l => l.2 | .binary l₁ _ => l₁.2).getD false := by rfl

/-- Definitional unfolding of `TwoMinSATInstance.clauseLit2Var`. -/
lemma clauseLit2Var_def (Φ : TwoMinSATInstance) (j : ℕ) :
    Φ.clauseLit2Var j =
      (Φ.clauses[j]?.map fun c ↦
        match c with | .unit _ => 0 | .binary _ l₂ => l₂.1.val).getD 0 := by rfl

/-- Definitional unfolding of `TwoMinSATInstance.clauseLit2Pol`. -/
lemma clauseLit2Pol_def (Φ : TwoMinSATInstance) (j : ℕ) :
    Φ.clauseLit2Pol j =
      (Φ.clauses[j]?.map fun c ↦
        match c with | .unit _ => false | .binary _ l₂ => l₂.2).getD false := by rfl

/-- Simplification of `clauseIsBinary` at an in-bounds index `j < Φ.clauses.length`. -/
@[simp, grind =] lemma clauseIsBinary_of_lt {Φ : TwoMinSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) :
    Φ.clauseIsBinary j =
      match Φ.clauses[j]'hj with | .unit _ => false | .binary _ _ => true := by
  simp only [clauseIsBinary, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  cases Φ.clauses[j]'hj <;> rfl

/-- Simplification of `clauseLit1Var` at an in-bounds index `j < Φ.clauses.length`. -/
@[simp, grind =] lemma clauseLit1Var_of_lt {Φ : TwoMinSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) :
    Φ.clauseLit1Var j =
      match Φ.clauses[j]'hj with | .unit l => l.1.val | .binary l₁ _ => l₁.1.val := by
  simp only [clauseLit1Var, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  cases Φ.clauses[j]'hj <;> rfl

/-- Simplification of `clauseLit1Pol` at an in-bounds index `j < Φ.clauses.length`. -/
@[simp, grind =] lemma clauseLit1Pol_of_lt {Φ : TwoMinSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) :
    Φ.clauseLit1Pol j =
      match Φ.clauses[j]'hj with | .unit l => l.2 | .binary l₁ _ => l₁.2 := by
  simp only [clauseLit1Pol, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  cases Φ.clauses[j]'hj <;> rfl

/-- Simplification of `clauseLit2Var` at an in-bounds index `j < Φ.clauses.length`. -/
@[simp, grind =] lemma clauseLit2Var_of_lt {Φ : TwoMinSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) :
    Φ.clauseLit2Var j =
      match Φ.clauses[j]'hj with | .unit _ => 0 | .binary _ l₂ => l₂.1.val := by
  simp only [clauseLit2Var, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  cases Φ.clauses[j]'hj <;> rfl

/-- Simplification of `clauseLit2Pol` at an in-bounds index `j < Φ.clauses.length`. -/
@[simp, grind =] lemma clauseLit2Pol_of_lt {Φ : TwoMinSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) :
    Φ.clauseLit2Pol j =
      match Φ.clauses[j]'hj with | .unit _ => false | .binary _ l₂ => l₂.2 := by
  simp only [clauseLit2Pol, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  cases Φ.clauses[j]'hj <;> rfl

end TwoMinSATInstance

private lemma poly_clauseNat (r : ℕ) (hr : r < 5) (f : TwoMinSATInstance → ℕ → ℕ)
    (hf : ∀ Φ j, f Φ j = (Φ.clauses[j]?.map fun c ↦ (clauseTokens c).getD r 0).getD 0) :
    ComputableInPolyTime (encodeProdList encodeTwoMinSAT unaryUnit) unaryUnit
      (fun p ↦ f p.1 p.2) :=
  (computableInPolyTime_clauseToken_twoMinSAT (r + 2)).of_eq fun ⟨Φ, j⟩ ↦ by
    rw [hf, clauseToken_eq_map_getD Φ j r hr]

private lemma poly_clauseBool (r : ℕ) (hr : r < 5) (f : TwoMinSATInstance → ℕ → Bool)
    (hf : ∀ Φ j,
      f Φ j = decide ((Φ.clauses[j]?.map fun c ↦ (clauseTokens c).getD r 0).getD 0 = 1)) :
    ComputableInPolyTime (encodeProdList encodeTwoMinSAT unaryUnit) encodeBool
      (fun p ↦ f p.1 p.2) :=
  (peq (computableInPolyTime_clauseToken_twoMinSAT (r + 2)) (pconst 1)).of_eq fun ⟨Φ, j⟩ ↦ by
    dsimp only; rw [hf, clauseToken_eq_map_getD Φ j r hr]

/-- Extracting `TwoMinSATInstance.clauseIsBinary` is computable in polynomial time. -/
theorem computableInPolyTime_clauseIsBinary_twoMinSAT :
    ComputableInPolyTime (encodeProdList encodeTwoMinSAT unaryUnit) encodeBool
      (fun p ↦ p.1.clauseIsBinary p.2) :=
  poly_clauseBool 0 (by omega) TwoMinSATInstance.clauseIsBinary fun Φ j ↦ by
    rw [TwoMinSATInstance.clauseIsBinary_def]
    cases Φ.clauses[j]? with
    | none => rfl
    | some c => cases c <;> rfl

/-- Extracting `TwoMinSATInstance.clauseLit1Var` is computable in polynomial time. -/
theorem computableInPolyTime_clauseLit1Var_twoMinSAT :
    ComputableInPolyTime (encodeProdList encodeTwoMinSAT unaryUnit) unaryUnit
      (fun p ↦ p.1.clauseLit1Var p.2) :=
  poly_clauseNat 1 (by omega) TwoMinSATInstance.clauseLit1Var fun Φ j ↦ by
    rw [TwoMinSATInstance.clauseLit1Var_def]
    cases Φ.clauses[j]? with
    | none => rfl
    | some c => cases c <;> rfl

/-- Extracting `TwoMinSATInstance.clauseLit1Pol` is computable in polynomial time. -/
theorem computableInPolyTime_clauseLit1Pol_twoMinSAT :
    ComputableInPolyTime (encodeProdList encodeTwoMinSAT unaryUnit) encodeBool
      (fun p ↦ p.1.clauseLit1Pol p.2) :=
  poly_clauseBool 2 (by omega) TwoMinSATInstance.clauseLit1Pol fun Φ j ↦ by
    rw [TwoMinSATInstance.clauseLit1Pol_def]
    cases Φ.clauses[j]? with
    | none => rfl
    | some c => cases c <;> exact (decide_cond_one_zero _).symm

/-- Extracting `TwoMinSATInstance.clauseLit2Var` is computable in polynomial time. -/
theorem computableInPolyTime_clauseLit2Var_twoMinSAT :
    ComputableInPolyTime (encodeProdList encodeTwoMinSAT unaryUnit) unaryUnit
      (fun p ↦ p.1.clauseLit2Var p.2) :=
  poly_clauseNat 3 (by omega) TwoMinSATInstance.clauseLit2Var fun Φ j ↦ by
    rw [TwoMinSATInstance.clauseLit2Var_def]
    cases Φ.clauses[j]? with
    | none => rfl
    | some c => cases c <;> rfl

/-- Extracting `TwoMinSATInstance.clauseLit2Pol` is computable in polynomial time. -/
theorem computableInPolyTime_clauseLit2Pol_twoMinSAT :
    ComputableInPolyTime (encodeProdList encodeTwoMinSAT unaryUnit) encodeBool
      (fun p ↦ p.1.clauseLit2Pol p.2) :=
  poly_clauseBool 4 (by omega) TwoMinSATInstance.clauseLit2Pol fun Φ j ↦ by
    rw [TwoMinSATInstance.clauseLit2Pol_def]
    cases Φ.clauses[j]? with
    | none => rfl
    | some c =>
      cases c with
      | unit _ => rfl
      | binary _ _ => exact (decide_cond_one_zero _).symm

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma length_filter_eq_count_range {α : Type*} (L : List α) (p : α → Bool) :
    (L.filter p).length =
      ((List.range L.length).filter fun j ↦ (L[j]?.map p).getD false).length := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    have hr : List.range (xs.length + 1) = 0 :: (List.range xs.length).map (1 + ·) := by
      rw [Nat.add_comm]; simpa using list_range_add 1 xs.length
    rw [List.length_cons, hr, List.filter_cons, List.filter_cons]
    simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.filter_map]
    have hcongr : (List.range xs.length).filter (fun j ↦ ((a :: xs)[1 + j]?.map p).getD false) =
        (List.range xs.length).filter (fun j ↦ (xs[j]?.map p).getD false) :=
      List.filter_congr fun j _ ↦ by
        rw [show 1 + j = j + 1 by omega, List.getElem?_cons_succ]
    cases hp : p a <;> simp [Function.comp_def, hcongr, ih]

private lemma clause_unsat_extractor_eq (Φ : TwoMinSATInstance) (w : List Bool) {j : ℕ}
    (hj : j < Φ.clauses.length) :
    (!((w.getD (Φ.clauseLit1Var j) false == Φ.clauseLit1Pol j) ||
      (Φ.clauseIsBinary j && (w.getD (Φ.clauseLit2Var j) false == Φ.clauseLit2Pol j)))) =
      !decide ((Φ.clauses[j]'hj).Satisfies fun v ↦ w.getD v.1 false) := by
  simp only [TwoMinSATInstance.clauseLit1Var_of_lt hj, TwoMinSATInstance.clauseLit1Pol_of_lt hj,
    TwoMinSATInstance.clauseIsBinary_of_lt hj, TwoMinSATInstance.clauseLit2Var_of_lt hj,
    TwoMinSATInstance.clauseLit2Pol_of_lt hj]
  cases Φ.clauses[j]'hj with
  | unit l =>
    apply congrArg Bool.not
    simp only [TwoMinSATClause.satisfies_unit, Bool.false_and, Bool.or_false]
    cases w.getD l.1.val false <;> cases l.2 <;> rfl
  | binary l₁ l₂ =>
    apply congrArg Bool.not
    simp only [TwoMinSATClause.satisfies_binary, Bool.true_and]
    cases w.getD l₁.1.val false <;> cases l₁.2 <;>
      cases w.getD l₂.1.val false <;> cases l₂.2 <;> rfl

/-- `twoMinSATLanguage` belongs to `InNP encodeTwoMinSAT`. -/
theorem twoMinSATLanguage_inNP : InNP encodeTwoMinSAT twoMinSATLanguage := by
  let enc := encodeProdList encodeTwoMinSAT (id : List Bool → List Bool)
  let encJ := encodeProdList enc unaryUnit
  have hΦj : ComputableInPolyTime encJ (encodeProdList encodeTwoMinSAT unaryUnit)
      (fun q : (TwoMinSATInstance × List Bool) × ℕ ↦ (q.1.1, q.2)) :=
    (pfst.comp pfst).prodMk psnd
  have hw : ComputableInPolyTime encJ (id : List Bool → List Bool)
      (fun q : (TwoMinSATInstance × List Bool) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hisBin := hΦj.comp computableInPolyTime_clauseIsBinary_twoMinSAT
  have hlit1 := (pgetD hw (hΦj.comp computableInPolyTime_clauseLit1Var_twoMinSAT)).beq_bool
    (hΦj.comp computableInPolyTime_clauseLit1Pol_twoMinSAT)
  have hlit2 := (pgetD hw (hΦj.comp computableInPolyTime_clauseLit2Var_twoMinSAT)).beq_bool
    (hΦj.comp computableInPolyTime_clauseLit2Pol_twoMinSAT)
  have hunsatClause := (hlit1.or (hisBin.and hlit2)).not
  have hnumClauses : ComputableInPolyTime enc unaryUnit
      (fun p : TwoMinSATInstance × List Bool ↦ p.1.clauses.length) :=
    pfst.comp computableInPolyTime_numClauses_twoMinSAT
  have hcount := hnumClauses.count_lt hunsatClause
  have hV := ple (pfst.comp computableInPolyTime_target_twoMinSAT) hcount
  refine inNP_iff.mpr ⟨Polynomial.X, _, hV, fun Φ ↦ ?_⟩
  simp only [mem_twoMinSATLanguage_iff, TwoMinSATInstance.isFeasible_iff, Polynomial.eval_X,
    decide_eq_true_eq, Function.comp_apply]
  have hfilter_eq (w : List Bool) (τ : Fin Φ.numVars → Bool)
      (hτ : ∀ v : Fin Φ.numVars, w.getD v.1 false = τ v) :
      ((List.range Φ.clauses.length).filter fun j ↦
        !((w.getD (Φ.clauseLit1Var j) false == Φ.clauseLit1Pol j) ||
          (Φ.clauseIsBinary j && (w.getD (Φ.clauseLit2Var j) false == Φ.clauseLit2Pol j)))
      ).length = Φ.numUnsatisfied τ := by
    have hcongr :
        (List.range Φ.clauses.length).filter (fun j ↦
          !((w.getD (Φ.clauseLit1Var j) false == Φ.clauseLit1Pol j) ||
            (Φ.clauseIsBinary j && (w.getD (Φ.clauseLit2Var j) false == Φ.clauseLit2Pol j)))) =
        (List.range Φ.clauses.length).filter (fun j ↦
          (Φ.clauses[j]?.map fun c ↦ !decide (c.Satisfies τ)).getD false) := by
      refine List.filter_congr fun j hj ↦ ?_
      have hjlt : j < Φ.clauses.length := List.mem_range.mp hj
      rw [clause_unsat_extractor_eq Φ w hjlt, List.getElem?_eq_getElem hjlt]
      simp only [Option.map_some, Option.getD_some]
      congr 2; exact propext (by cases Φ.clauses[j]'hjlt with
        | unit l => simp only [TwoMinSATClause.satisfies_unit, hτ l.1]
        | binary l₁ l₂ => simp only [TwoMinSATClause.satisfies_binary, hτ l₁.1, hτ l₂.1])
    rw [hcongr, ← length_filter_eq_count_range, TwoMinSATInstance.numUnsatisfied_def]
  constructor
  · rintro ⟨τ, hτ⟩
    let w : List Bool := (List.finRange Φ.numVars).map τ
    have hget (v : Fin Φ.numVars) : w.getD v.1 false = τ v := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]; simp
    have hwlen : w.length = Φ.numVars := by simp only [w, List.length_map, List.length_finRange]
    refine ⟨w, hwlen ▸ numVars_le_length_encodeTwoMinSAT Φ, ?_⟩
    rwa [hfilter_eq w τ hget]
  · rintro ⟨w, _, hw⟩
    refine ⟨fun v ↦ w.getD v.1 false, ?_⟩
    rwa [← hfilter_eq w (fun v ↦ w.getD v.1 false) fun _ ↦ rfl]

/-- `symmTwoMinSATLanguage` belongs to `InNP encodeTwoMinSAT`. -/
theorem symmTwoMinSATLanguage_inNP : InNP encodeTwoMinSAT symmTwoMinSATLanguage := by
  have hP : InP encodeTwoMinSAT
      {Φ : TwoMinSATInstance | 0 < Φ.target ∧ 2 * Φ.target = Φ.clauses.length} := by
    have hdec : ComputableInPolyTime encodeTwoMinSAT encodeBool
        (fun Φ ↦ decide (0 < Φ.target) && decide (2 * Φ.target = Φ.clauses.length)) :=
      (plt (pconst 0) computableInPolyTime_target_twoMinSAT).and
        (peq (pmul (pconst 2) computableInPolyTime_target_twoMinSAT)
          computableInPolyTime_numClauses_twoMinSAT)
    have := InP.of_bool_computableInPolyTime _ hdec
    convert this using 1; ext Φ; simp
  have hinter := twoMinSATLanguage_inNP.inter_inP hP
  convert hinter using 1; ext Φ
  simp only [Set.mem_inter_iff, mem_symmTwoMinSATLanguage_iff, mem_twoMinSATLanguage_iff,
    Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨h.2.2, h.1, h.2.1⟩, fun h ↦ ⟨h.2.1, h.2.2, h.1⟩⟩

end PaperLib.Computability
