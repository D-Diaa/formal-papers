module

public import PaperLib.Computability.TuringDegree.Basic
public import TauCeti.Computability.Approximation.Modulus
public import TauCeti.Computability.Simple.Basic

import TauCeti.Computability.Approximation.CEDegree
import TauCeti.Computability.Approximation.CEOracle
import TauCeti.Computability.SacksSplitting.Basic
import TauCeti.Computability.Simple.ConeAvoiding
import TauCeti.Computability.Simple.Lowness
import TauCeti.Computability.Split

/-!
# Computably Enumerable Degrees, Lowness, Highness, and Sacks Splitting

This module develops the structure of computably enumerable (c.e.) Turing degrees in the interval
`[⊥, TuringDegree.halting]`, Soare's modulus characterization of c.e. degrees, the iterated
`Lowₙ` and `Highₙ` jump hierarchies on sets and degrees, and degree-theoretic Sacks splitting and
cone avoidance:

- **C.e. completeness, the halting degree, and subsemilattice closure**: Turing, many-one, and
  one-one c.e. completeness predicates on `Set ℕ` (`Set.IsCETuringComplete`,
  `Set.IsCEManyOneComplete`, `Set.IsCEOneOneComplete`); the halting degree `TuringDegree.halting`
  and c.e. degree predicate `TuringDegree.IsCE`; closure under binary joins, bounding in
  `[⊥, halting]`, and separation from non-c.e. total degrees (`ofSet (∅ : Set ℕ).jump.jump`).
- **Soare's modulus characterization**: a Turing degree `d` is c.e. iff `d = ofFun g` for some
  total `g : ℕ → ℕ` admitting a uniformly computable stage approximation with a `g`-computable
  modulus (`TuringDegree.isCE_iff_exists_isModulus`), and every total representative `g` of a c.e.
  degree admits such an approximation (`TuringDegree.IsCE.exists_isModulus_of_ofFun_eq`).
- **The `Lowₙ` and `Highₙ` hierarchies**: set-level (`Set.IsLow`, `Set.IsHigh`) and degree-level
  (`TuringDegree.IsLow`, `TuringDegree.IsHigh`) jump hierarchies below `(∅ : Set ℕ).jump`,
  level-zero and level-one characterizations (`Set.isLow_zero_iff`, `Set.isLow_one_iff_low`),
  upward monotonicity, pairwise disjointness across all levels `n, m : ℕ`, and existence of a
  `Low₁` simple c.e. set strictly in `(⊥, halting)` (`TuringDegree.exists_simple_isLow_one`).
- **Sacks splitting, incomparable splitting, and simple cone avoidance**: cone-avoiding c.e.
  splitting (`TuringDegree.exists_isCE_sup_eq_and_not_le`), incomparable c.e. splitting
  (`TuringDegree.exists_isCE_incomparable_sup_eq`), absence of minimal nonzero c.e. degrees
  (`TuringDegree.exists_isCE_Ioo`), and simple cone avoidance
  (`TuringDegree.exists_simple_not_le_of_isCE`).

## Main declarations

- `Set.rePred_join`, `Set.IsCETuringComplete`, `Set.IsCEManyOneComplete`,
  `Set.IsCEOneOneComplete`: c.e. parity-join closure (with `Set.rePred_turingJoin` re-exported
  from `TuringDegree.Basic`) and c.e. completeness predicates on `Set ℕ`.
- `TuringDegree.halting`, `TuringDegree.IsCE`, `TuringDegree.isCE_bot`,
  `TuringDegree.isCE_halting`, `TuringDegree.IsCE.le_halting`, `TuringDegree.IsCE.sup`,
  `TuringDegree.not_isCE_ofSet_jump_jump_empty`: the halting degree and subsemilattice of c.e.
  Turing degrees.
- `TuringDegree.IsCE.exists_isModulus_of_ofFun_eq`, `TuringDegree.isCE_ofFun_iff_exists_isModulus`,
  `TuringDegree.isCE_iff_exists_isModulus`, `TuringDegree.isCE_iff_exists_computable_modulus`:
  Soare's modulus characterization of c.e. degrees.
- `Set.IsLow`, `Set.IsHigh`, `Set.isLow_zero_iff`, `Set.isLow_one_iff_low`,
  `Set.disjoint_setOf_isLow_setOf_isHigh`, `TuringDegree.IsLow`, `TuringDegree.IsHigh`,
  `TuringDegree.disjoint_setOf_isLow_setOf_isHigh`, `TuringDegree.exists_simple_isLow_one`,
  `TuringDegree.exists_isCE_isLow_one_Ioo`: `Lowₙ` and `Highₙ` hierarchies, disjointness, and
  intermediate `Low₁` simple witness.
- `TuringDegree.exists_isCE_sup_eq_and_not_le`, `TuringDegree.exists_isCE_incomparable_sup_eq`,
  `TuringDegree.exists_isCE_Ioo`, `TuringDegree.exists_simple_not_le_of_isCE`: degree-theoretic
  Sacks splitting, non-minimality of nonzero c.e. degrees, and simple cone avoidance.
-/

public section

open scoped Computability

/-! ### Parity joins of c.e. sets and c.e. completeness -/

namespace Set

section Completeness

variable {W W₁ W₂ V U : Set ℕ}

/-- The parity join `U.join V` of two computably enumerable sets is computably enumerable. -/
theorem rePred_join (hU : REPred (· ∈ U)) (hV : REPred (· ∈ V)) : REPred (· ∈ U.join V) :=
  turingJoin_eq_join U V ▸ rePred_turingJoin hU hV

/-- A set `W : Set ℕ` is **c.e. Turing-complete** if `W` is computably enumerable and every
computably enumerable set `V : Set ℕ` is Turing reducible to `W`. -/
def IsCETuringComplete (W : Set ℕ) : Prop :=
  REPred (· ∈ W) ∧ ∀ V : Set ℕ, REPred (· ∈ V) → V.oracle ≤ᵀ W.oracle

/-- Definitional unfolding of `Set.IsCETuringComplete`. -/
theorem isCETuringComplete_def (W : Set ℕ) :
    W.IsCETuringComplete = (REPred (· ∈ W) ∧ ∀ V : Set ℕ, REPred (· ∈ V) → V.oracle ≤ᵀ W.oracle) :=
  (rfl)

/-- A set `W` is c.e. Turing-complete iff `W` is c.e. and every c.e. set is Turing reducible to `W`.
-/
@[simp, grind =]
theorem isCETuringComplete_iff :
    W.IsCETuringComplete ↔ REPred (· ∈ W) ∧ ∀ V : Set ℕ, REPred (· ∈ V) → V.oracle ≤ᵀ W.oracle :=
  Iff.rfl

/-- Every c.e. Turing-complete set is computably enumerable. -/
theorem IsCETuringComplete.rePred (hW : W.IsCETuringComplete) : REPred (· ∈ W) := hW.1

/-- Every c.e. set is Turing reducible to any c.e. Turing-complete set. -/
theorem IsCETuringComplete.turingReducible (hW : W.IsCETuringComplete) (hV : REPred (· ∈ V)) :
    V.oracle ≤ᵀ W.oracle := hW.2 V hV

/-- A set `W` is c.e. Turing-complete iff `W` is c.e. and `(∅ : Set ℕ).jump` is Turing reducible
to `W`. -/
theorem isCETuringComplete_iff_jump_empty_turingReducible :
    W.IsCETuringComplete ↔ REPred (· ∈ W) ∧ (∅ : Set ℕ).jump.oracle ≤ᵀ W.oracle :=
  ⟨fun hW ↦ ⟨hW.1, hW.2 (∅ : Set ℕ).jump rePred_jump_empty⟩,
    fun ⟨hW, hJ⟩ ↦ ⟨hW, fun _ hV ↦ ((∅ : Set ℕ).turingReducible_jump_of_rePred hV).trans hJ⟩⟩

/-- A set `W` is c.e. Turing-complete iff `W` is c.e. and Turing equivalent to `(∅ : Set ℕ).jump`.
-/
theorem isCETuringComplete_iff_turingEquivalent_jump_empty :
    W.IsCETuringComplete ↔ REPred (· ∈ W) ∧ W.oracle ≡ᵀ (∅ : Set ℕ).jump.oracle :=
  isCETuringComplete_iff_jump_empty_turingReducible.trans
    ⟨fun ⟨hW, hJ⟩ ↦ ⟨hW, (∅ : Set ℕ).turingReducible_jump_of_rePred hW, hJ⟩,
      fun ⟨hW, hWJ⟩ ↦ ⟨hW, hWJ.2⟩⟩

/-- No c.e. Turing-complete set is computable. -/
theorem IsCETuringComplete.not_computablePred (hW : W.IsCETuringComplete) :
    ¬ ComputablePred (· ∈ W) := fun hc ↦
  not_computablePred_jump_empty <| (turingReducible_empty_iff (∅ : Set ℕ).jump).mp <|
    (hW.turingReducible rePred_jump_empty).trans ((turingReducible_empty_iff W).mpr hc)

/-- A set `W : Set ℕ` is **c.e. many-one complete** if `W` is computably enumerable and every
computably enumerable set `V : Set ℕ` is many-one reducible to `W`. -/
def IsCEManyOneComplete (W : Set ℕ) : Prop :=
  REPred (· ∈ W) ∧ ∀ V : Set ℕ, REPred (· ∈ V) → (· ∈ V) ≤₀ (· ∈ W)

/-- Definitional unfolding of `Set.IsCEManyOneComplete`. -/
theorem isCEManyOneComplete_def (W : Set ℕ) :
    W.IsCEManyOneComplete = (REPred (· ∈ W) ∧ ∀ V : Set ℕ, REPred (· ∈ V) → (· ∈ V) ≤₀ (· ∈ W)) :=
  (rfl)

/-- A set `W` is c.e. many-one complete iff `W` is c.e. and every c.e. set reduces many-one to `W`.
-/
@[simp, grind =]
theorem isCEManyOneComplete_iff :
    W.IsCEManyOneComplete ↔ REPred (· ∈ W) ∧ ∀ V : Set ℕ, REPred (· ∈ V) → (· ∈ V) ≤₀ (· ∈ W) :=
  Iff.rfl

/-- Every c.e. many-one complete set is computably enumerable. -/
theorem IsCEManyOneComplete.rePred (hW : W.IsCEManyOneComplete) : REPred (· ∈ W) := hW.1

/-- Every c.e. set is many-one reducible to any c.e. many-one complete set. -/
theorem IsCEManyOneComplete.manyOneReducible (hW : W.IsCEManyOneComplete) (hV : REPred (· ∈ V)) :
    (· ∈ V) ≤₀ (· ∈ W) := hW.2 V hV

/-- A set `W` is c.e. many-one complete iff `W` is c.e. and `(∅ : Set ℕ).jump` is many-one
reducible to `W`. -/
theorem isCEManyOneComplete_iff_jump_empty_manyOneReducible :
    W.IsCEManyOneComplete ↔ REPred (· ∈ W) ∧ (· ∈ (∅ : Set ℕ).jump) ≤₀ (· ∈ W) :=
  ⟨fun hW ↦ ⟨hW.1, hW.2 (∅ : Set ℕ).jump rePred_jump_empty⟩, fun ⟨hW, hJ⟩ ↦
    ⟨hW, fun _ hV ↦ ((∅ : Set ℕ).oneOneReducible_jump_of_rePred hV).to_many_one.trans hJ⟩⟩

/-- A set `W` is c.e. many-one complete iff `W` is c.e. and many-one equivalent to
`(∅ : Set ℕ).jump`. -/
theorem isCEManyOneComplete_iff_manyOneEquiv_jump_empty :
    W.IsCEManyOneComplete ↔ REPred (· ∈ W) ∧ ManyOneEquiv (· ∈ W) (· ∈ (∅ : Set ℕ).jump) :=
  isCEManyOneComplete_iff_jump_empty_manyOneReducible.trans
    ⟨fun ⟨hW, hJ⟩ ↦ ⟨hW, ((∅ : Set ℕ).oneOneReducible_jump_of_rePred hW).to_many_one, hJ⟩,
      fun ⟨hW, hWJ⟩ ↦ ⟨hW, hWJ.2⟩⟩

/-- Many-one equivalence preserves c.e. many-one completeness. -/
theorem isCEManyOneComplete_congr (h : ManyOneEquiv (· ∈ W₁) (· ∈ W₂)) :
    W₁.IsCEManyOneComplete ↔ W₂.IsCEManyOneComplete :=
  ⟨fun ⟨hre, hall⟩ ↦ ⟨hre.of_manyOneReducible h.2, fun V hV ↦ (hall V hV).trans h.1⟩,
    fun ⟨hre, hall⟩ ↦ ⟨hre.of_manyOneReducible h.1, fun V hV ↦ (hall V hV).trans h.2⟩⟩

/-- A set `W : Set ℕ` is **c.e. one-one complete** if `W` is computably enumerable and every
computably enumerable set `V : Set ℕ` is one-one reducible to `W`. -/
def IsCEOneOneComplete (W : Set ℕ) : Prop :=
  REPred (· ∈ W) ∧ ∀ V : Set ℕ, REPred (· ∈ V) → (· ∈ V) ≤₁ (· ∈ W)

/-- Definitional unfolding of `Set.IsCEOneOneComplete`. -/
theorem isCEOneOneComplete_def (W : Set ℕ) :
    W.IsCEOneOneComplete = (REPred (· ∈ W) ∧ ∀ V : Set ℕ, REPred (· ∈ V) → (· ∈ V) ≤₁ (· ∈ W)) :=
  (rfl)

/-- A set `W` is c.e. one-one complete iff `W` is c.e. and every c.e. set reduces one-one to `W`. -/
@[simp, grind =]
theorem isCEOneOneComplete_iff :
    W.IsCEOneOneComplete ↔ REPred (· ∈ W) ∧ ∀ V : Set ℕ, REPred (· ∈ V) → (· ∈ V) ≤₁ (· ∈ W) :=
  Iff.rfl

/-- Every c.e. one-one complete set is computably enumerable. -/
theorem IsCEOneOneComplete.rePred (hW : W.IsCEOneOneComplete) : REPred (· ∈ W) := hW.1

/-- Every c.e. set is one-one reducible to any c.e. one-one complete set. -/
theorem IsCEOneOneComplete.oneOneReducible (hW : W.IsCEOneOneComplete) (hV : REPred (· ∈ V)) :
    (· ∈ V) ≤₁ (· ∈ W) := hW.2 V hV

/-- A set `W` is c.e. one-one complete iff `W` is c.e. and `(∅ : Set ℕ).jump` is one-one reducible
to `W`. -/
theorem isCEOneOneComplete_iff_jump_empty_oneOneReducible :
    W.IsCEOneOneComplete ↔ REPred (· ∈ W) ∧ (· ∈ (∅ : Set ℕ).jump) ≤₁ (· ∈ W) :=
  ⟨fun hW ↦ ⟨hW.1, hW.2 (∅ : Set ℕ).jump rePred_jump_empty⟩,
    fun ⟨hW, hJ⟩ ↦ ⟨hW, fun _ hV ↦ ((∅ : Set ℕ).oneOneReducible_jump_of_rePred hV).trans hJ⟩⟩

/-- A set `W` is c.e. one-one complete iff `W` is c.e. and one-one equivalent to
`(∅ : Set ℕ).jump`. -/
theorem isCEOneOneComplete_iff_oneOneEquiv_jump_empty :
    W.IsCEOneOneComplete ↔ REPred (· ∈ W) ∧ OneOneEquiv (· ∈ W) (· ∈ (∅ : Set ℕ).jump) :=
  isCEOneOneComplete_iff_jump_empty_oneOneReducible.trans
    ⟨fun ⟨hW, hJ⟩ ↦ ⟨hW, (∅ : Set ℕ).oneOneReducible_jump_of_rePred hW, hJ⟩,
      fun ⟨hW, hWJ⟩ ↦ ⟨hW, hWJ.2⟩⟩

/-- One-one equivalence preserves c.e. one-one completeness. -/
theorem isCEOneOneComplete_congr (h : OneOneEquiv (· ∈ W₁) (· ∈ W₂)) :
    W₁.IsCEOneOneComplete ↔ W₂.IsCEOneOneComplete :=
  ⟨fun ⟨hre, hall⟩ ↦ ⟨hre.of_manyOneReducible h.2.to_many_one, fun V hV ↦ (hall V hV).trans h.1⟩,
    fun ⟨hre, hall⟩ ↦ ⟨hre.of_manyOneReducible h.1.to_many_one, fun V hV ↦ (hall V hV).trans h.2⟩⟩

/-- Every c.e. one-one complete set is c.e. many-one complete. -/
theorem IsCEOneOneComplete.isCEManyOneComplete (hW : W.IsCEOneOneComplete) :
    W.IsCEManyOneComplete := ⟨hW.1, fun V hV ↦ (hW.2 V hV).to_many_one⟩

/-- Every c.e. many-one complete set is c.e. Turing-complete. -/
theorem IsCEManyOneComplete.isCETuringComplete (hW : W.IsCEManyOneComplete) :
    W.IsCETuringComplete := ⟨hW.1, fun V hV ↦ (hW.2 V hV).turingReducible_oracle⟩

/-- Every c.e. one-one complete set is c.e. Turing-complete. -/
theorem IsCEOneOneComplete.isCETuringComplete (hW : W.IsCEOneOneComplete) :
    W.IsCETuringComplete := hW.isCEManyOneComplete.isCETuringComplete

/-- The diagonal halting set `(∅ : Set ℕ).jump` is c.e. one-one complete. -/
theorem isCEOneOneComplete_jump_empty : (∅ : Set ℕ).jump.IsCEOneOneComplete :=
  isCEOneOneComplete_iff_jump_empty_oneOneReducible.mpr
    ⟨rePred_jump_empty, oneOneReducible_refl (· ∈ (∅ : Set ℕ).jump)⟩

/-- The diagonal halting set `(∅ : Set ℕ).jump` is c.e. many-one complete. -/
theorem isCEManyOneComplete_jump_empty : (∅ : Set ℕ).jump.IsCEManyOneComplete :=
  isCEOneOneComplete_jump_empty.isCEManyOneComplete

/-- The diagonal halting set `(∅ : Set ℕ).jump` is c.e. Turing-complete. -/
theorem isCETuringComplete_jump_empty : (∅ : Set ℕ).jump.IsCETuringComplete :=
  isCEOneOneComplete_jump_empty.isCETuringComplete

/-- The empty set is not c.e. Turing-complete. -/
theorem not_isCETuringComplete_empty : ¬ (∅ : Set ℕ).IsCETuringComplete := fun h ↦
  h.not_computablePred (computablePred_of_finite finite_empty)

/-- The empty set is not c.e. many-one complete. -/
theorem not_isCEManyOneComplete_empty : ¬ (∅ : Set ℕ).IsCEManyOneComplete := fun h ↦
  not_isCETuringComplete_empty h.isCETuringComplete

/-- The empty set is not c.e. one-one complete. -/
theorem not_isCEOneOneComplete_empty : ¬ (∅ : Set ℕ).IsCEOneOneComplete := fun h ↦
  not_isCETuringComplete_empty h.isCETuringComplete

end Completeness

end Set

/-! ### The halting degree and computably enumerable Turing degrees -/

namespace TuringDegree

/-- The **halting Turing degree** `0'`, defined as the Turing degree of `(∅ : Set ℕ).jump`. -/
noncomputable def halting : TuringDegree := ofSet (∅ : Set ℕ).jump

/-- Definitional unfolding of `TuringDegree.halting`. -/
theorem halting_def : halting = ofSet (∅ : Set ℕ).jump := (rfl)

/-- Compatibility equation rewriting `ofSet (∅ : Set ℕ).jump` as `TuringDegree.halting`. -/
theorem ofSet_jump_empty : ofSet (∅ : Set ℕ).jump = halting := (rfl)

/-- The halting degree `halting` lies strictly above the computable bottom degree `⊥`. -/
theorem bot_lt_halting : ⊥ < halting := bot_lt_ofSet_jump ∅

/-- The halting degree `halting` is distinct from `⊥`. -/
theorem halting_ne_bot : halting ≠ ⊥ := bot_lt_halting.ne'

/-- The halting degree `halting` is a total Turing degree. -/
theorem isTotal_halting : halting.IsTotal := isTotal_ofSet (∅ : Set ℕ).jump

/-- The Turing jump of the computable bottom degree `⊥` is `halting`. -/
theorem isTotal_bot_jump : isTotal_bot.jump = halting :=
  isTotal_bot.jump_eq_ofSet_jump ofSet_empty

/-- The halting degree lies at or below the jump of every total Turing degree. -/
theorem halting_le_jump {d : TuringDegree} (hd : d.IsTotal) : halting ≤ hd.jump :=
  ofSet_jump_empty_le_jump hd

/-- A set `W : Set ℕ` is c.e. Turing-complete iff `W` is c.e. and has degree `halting`. -/
theorem _root_.Set.isCETuringComplete_iff_ofSet_eq_halting {W : Set ℕ} :
    W.IsCETuringComplete ↔ REPred (· ∈ W) ∧ ofSet W = halting :=
  Set.isCETuringComplete_iff_turingEquivalent_jump_empty.trans
    (and_congr_right' ofSet_eq_ofSet_iff.symm)

/-- A Turing degree `d` is **computably enumerable (c.e.)** if `d = ofSet W` for some computably
enumerable set `W : Set ℕ`. -/
def IsCE (d : TuringDegree) : Prop := ∃ W : Set ℕ, REPred (· ∈ W) ∧ ofSet W = d

/-- Definitional unfolding of `TuringDegree.IsCE`. -/
theorem isCE_def (d : TuringDegree) : d.IsCE = ∃ W : Set ℕ, REPred (· ∈ W) ∧ ofSet W = d := (rfl)

/-- A Turing degree `d` is c.e. iff `d = ofSet W` for some computably enumerable set `W`. -/
@[simp, grind =]
theorem isCE_iff {d : TuringDegree} : d.IsCE ↔ ∃ W : Set ℕ, REPred (· ∈ W) ∧ ofSet W = d := Iff.rfl

/-- Every computably enumerable set `W : Set ℕ` has computably enumerable Turing degree. -/
theorem isCE_ofSet_of_rePred {W : Set ℕ} (hW : REPred (· ∈ W)) : (ofSet W).IsCE := ⟨W, hW, rfl⟩

/-- Every computably enumerable Turing degree is a total Turing degree. -/
theorem IsCE.isTotal {d : TuringDegree} (hd : d.IsCE) : d.IsTotal :=
  let ⟨W, _, hW⟩ := hd; hW ▸ isTotal_ofSet W

/-- The computable bottom degree `⊥` is computably enumerable. -/
theorem isCE_bot : (⊥ : TuringDegree).IsCE :=
  ⟨∅, (Set.computablePred_of_finite Set.finite_empty).to_re, ofSet_empty⟩

/-- The halting degree `halting` is computably enumerable. -/
theorem isCE_halting : halting.IsCE := ⟨(∅ : Set ℕ).jump, Set.rePred_jump_empty, rfl⟩

/-- Every computably enumerable Turing degree is bounded above by `halting`. -/
theorem IsCE.le_halting {d : TuringDegree} (hd : d.IsCE) : d ≤ halting := by
  obtain ⟨W, hW, rfl⟩ := hd
  exact ofSet_le_ofSet_iff.mpr ((∅ : Set ℕ).turingReducible_jump_of_rePred hW)

/-- Every computably enumerable Turing degree lies in the closed interval `Set.Icc ⊥ halting`. -/
theorem IsCE.mem_Icc_bot_halting {d : TuringDegree} (hd : d.IsCE) : d ∈ Set.Icc ⊥ halting :=
  ⟨bot_le, hd.le_halting⟩

/-- Computably enumerable Turing degrees are closed under binary supremum. -/
theorem IsCE.sup {d₁ d₂ : TuringDegree} (h₁ : d₁.IsCE) (h₂ : d₂.IsCE) : (d₁ ⊔ d₂).IsCE := by
  obtain ⟨U, hU, rfl⟩ := h₁
  obtain ⟨V, hV, rfl⟩ := h₂
  exact ⟨U.turingJoin V, Set.rePred_turingJoin hU hV, (ofSet_sup_ofSet U V).symm⟩

/-- No degree outside the principal ideal below `halting` is computably enumerable. -/
theorem not_isCE_of_not_le_halting {d : TuringDegree} (h : ¬ d ≤ halting) : ¬ d.IsCE :=
  mt IsCE.le_halting h

/-- The second jump degree `ofSet (∅ : Set ℕ).jump.jump` is a total degree that is not c.e. -/
theorem not_isCE_ofSet_jump_jump_empty : ¬ (ofSet (∅ : Set ℕ).jump.jump).IsCE :=
  not_isCE_of_not_le_halting (ofSet_lt_ofSet_jump (∅ : Set ℕ).jump).not_ge

/-- Positive witness: there exists a computably enumerable Turing degree. -/
theorem exists_isCE : ∃ d : TuringDegree, d.IsCE := ⟨halting, isCE_halting⟩

/-- Negative witness: there exists a Turing degree that is not computably enumerable. -/
theorem exists_not_isCE : ∃ d : TuringDegree, ¬ d.IsCE :=
  ⟨ofSet (∅ : Set ℕ).jump.jump, not_isCE_ofSet_jump_jump_empty⟩

/-- Total negative witness: there exists a total Turing degree that is not computably enumerable. -/
theorem exists_isTotal_and_not_isCE : ∃ d : TuringDegree, d.IsTotal ∧ ¬ d.IsCE :=
  ⟨ofSet (∅ : Set ℕ).jump.jump, isTotal_ofSet (∅ : Set ℕ).jump.jump,
    not_isCE_ofSet_jump_jump_empty⟩

/-! ### Soare's modulus characterization of c.e. degrees -/

/-- **Universal form of Soare's Modulus Characterization**: if `d` is a c.e. degree, then *every*
total function `g : ℕ → ℕ` of degree `d` admits a uniformly computable sequence `f : ℕ → ℕ → ℕ` and
a `g`-computable modulus `m : ℕ → ℕ` satisfying `TauCeti.Approximation.IsModulus f g m`. -/
theorem IsCE.exists_isModulus_of_ofFun_eq {d : TuringDegree} (hd : d.IsCE) {g : ℕ → ℕ}
    (hg : ofFun g = d) :
    ∃ (f : ℕ → ℕ → ℕ) (m : ℕ → ℕ), Computable₂ f ∧ ComputableIn {(g : ℕ →. ℕ)} m ∧
      TauCeti.Approximation.IsModulus f g m := by
  obtain ⟨W, hW, rfl⟩ := hd
  have hEq : (g : ℕ →. ℕ) ≡ᵀ W.oracle :=
    ofPFun_eq_ofPFun_iff.mp
      ((ofFun_eq_ofPFun_coe g).symm.trans (hg.trans (ofSet_eq_ofPFun_oracle W)))
  obtain ⟨f, m, hf, hmW, hmod⟩ :=
    (TauCeti.Approximation.computableIn_iff_exists_isModulus_of_rePred hW).mp
      (ofFun_le_ofSet_iff.mp hg.le)
  exact ⟨f, m, hf, hmW.mono_oracle hEq.2, hmod⟩

/-- The Turing degree of a total function `g : ℕ → ℕ` is computably enumerable iff `g` admits a
uniformly computable approximation `f : ℕ → ℕ → ℕ` with a `g`-computable modulus `m`. -/
theorem isCE_ofFun_iff_exists_isModulus {g : ℕ → ℕ} :
    (ofFun g).IsCE ↔ ∃ (f : ℕ → ℕ → ℕ) (m : ℕ → ℕ),
      Computable₂ f ∧ ComputableIn {(g : ℕ →. ℕ)} m ∧ TauCeti.Approximation.IsModulus f g m := by
  refine ⟨fun h ↦ h.exists_isModulus_of_ofFun_eq rfl, fun ⟨f, m, hf, hm, hmod⟩ ↦ ?_⟩
  obtain ⟨U, hU, hUg⟩ := hmod.exists_rePred_turingEquivalent hf hm
  exact ⟨U, hU, (ofSet_eq_ofPFun_oracle U).trans
    ((ofPFun_eq_ofPFun_iff.mpr hUg.symm).trans (ofFun_eq_ofPFun_coe g).symm)⟩

/-- **Soare's Modulus Characterization**: a Turing degree `d` is computably enumerable iff
`d = ofFun g` for some total `g : ℕ → ℕ` admitting a uniformly computable stage approximation
`f : ℕ → ℕ → ℕ` with a `g`-computable modulus `m : ℕ → ℕ`. -/
theorem isCE_iff_exists_isModulus {d : TuringDegree} :
    d.IsCE ↔ ∃ g : ℕ → ℕ, ofFun g = d ∧ ∃ (f : ℕ → ℕ → ℕ) (m : ℕ → ℕ),
      Computable₂ f ∧ ComputableIn {(g : ℕ →. ℕ)} m ∧ TauCeti.Approximation.IsModulus f g m := by
  refine ⟨fun hd ↦ ?_, fun ⟨g, hg, h⟩ ↦ hg ▸ isCE_ofFun_iff_exists_isModulus.mpr h⟩
  obtain ⟨g, rfl⟩ := isTotal_iff_exists_ofFun.mp hd.isTotal
  exact ⟨g, rfl, hd.exists_isModulus_of_ofFun_eq rfl⟩

/-- Explicit stage-stabilization form of Soare's Modulus Characterization (`∀ x, ∀ s ≥ m x,
f s x = g x`). -/
theorem isCE_iff_exists_computable_modulus {d : TuringDegree} :
    d.IsCE ↔ ∃ g : ℕ → ℕ, ofFun g = d ∧ ∃ (f : ℕ → ℕ → ℕ) (m : ℕ → ℕ),
      Computable₂ f ∧ ComputableIn {(g : ℕ →. ℕ)} m ∧ ∀ x s, m x ≤ s → f s x = g x := by
  simp_rw [isCE_iff_exists_isModulus, TauCeti.Approximation.isModulus_iff]

end TuringDegree

/-! ### The `Lowₙ` and `Highₙ` jump hierarchies on sets and degrees -/

namespace Set

section LowHigh

variable {A B : Set ℕ} {n m : ℕ}

/-- A set `A : Set ℕ` is **`Lowₙ`** (`Set.IsLow n A`) if `A` is Turing reducible to
`(∅ : Set ℕ).jump` and `Set.jump^[n] A` is Turing equivalent to `Set.jump^[n] ∅`. -/
def IsLow (n : ℕ) (A : Set ℕ) : Prop :=
  A.oracle ≤ᵀ (∅ : Set ℕ).jump.oracle ∧
    (Set.jump^[n] A).oracle ≡ᵀ (Set.jump^[n] (∅ : Set ℕ)).oracle

/-- Definitional unfolding of `Set.IsLow`. -/
theorem isLow_def (n : ℕ) (A : Set ℕ) :
    Set.IsLow n A = (A.oracle ≤ᵀ (∅ : Set ℕ).jump.oracle ∧
      (Set.jump^[n] A).oracle ≡ᵀ (Set.jump^[n] (∅ : Set ℕ)).oracle) := (rfl)

/-- A set `A` is `Lowₙ` iff `A ≤ᵀ ∅'` and `Set.jump^[n] A ≡ᵀ Set.jump^[n] ∅`. -/
@[simp, grind =]
theorem isLow_iff :
    Set.IsLow n A ↔ A.oracle ≤ᵀ (∅ : Set ℕ).jump.oracle ∧
      (Set.jump^[n] A).oracle ≡ᵀ (Set.jump^[n] (∅ : Set ℕ)).oracle := Iff.rfl

/-- A set `A : Set ℕ` is **`Highₙ`** (`Set.IsHigh n A`) if `A` is Turing reducible to
`(∅ : Set ℕ).jump` and `Set.jump^[n + 1] ∅` is Turing reducible to `Set.jump^[n] A`. -/
def IsHigh (n : ℕ) (A : Set ℕ) : Prop :=
  A.oracle ≤ᵀ (∅ : Set ℕ).jump.oracle ∧
    (Set.jump^[n + 1] (∅ : Set ℕ)).oracle ≤ᵀ (Set.jump^[n] A).oracle

/-- Definitional unfolding of `Set.IsHigh`. -/
theorem isHigh_def (n : ℕ) (A : Set ℕ) :
    Set.IsHigh n A = (A.oracle ≤ᵀ (∅ : Set ℕ).jump.oracle ∧
      (Set.jump^[n + 1] (∅ : Set ℕ)).oracle ≤ᵀ (Set.jump^[n] A).oracle) := (rfl)

/-- A set `A` is `Highₙ` iff `A ≤ᵀ ∅'` and `Set.jump^[n + 1] ∅ ≤ᵀ Set.jump^[n] A`. -/
@[simp, grind =]
theorem isHigh_iff :
    Set.IsHigh n A ↔ A.oracle ≤ᵀ (∅ : Set ℕ).jump.oracle ∧
      (Set.jump^[n + 1] (∅ : Set ℕ)).oracle ≤ᵀ (Set.jump^[n] A).oracle := Iff.rfl

/-- Equivalent symmetric characterization of `Set.IsHigh`: `A` is `Highₙ` iff `A ≤ᵀ ∅'` and
`Set.jump^[n] A ≡ᵀ Set.jump^[n + 1] ∅`. -/
theorem isHigh_iff_turingEquivalent :
    Set.IsHigh n A ↔ A.oracle ≤ᵀ (∅ : Set ℕ).jump.oracle ∧
      (Set.jump^[n] A).oracle ≡ᵀ (Set.jump^[n + 1] (∅ : Set ℕ)).oracle := by
  refine ⟨fun ⟨hA, hge⟩ ↦ ⟨hA, ⟨?_, hge⟩⟩, fun ⟨hA, heq⟩ ↦ ⟨hA, heq.2⟩⟩
  rw [Function.iterate_succ_apply]
  exact turingReducible_iterate_jump_iterate_jump hA n

/-- Turing equivalent sets belong to `Set.IsLow n` together. -/
theorem isLow_congr (h : A.oracle ≡ᵀ B.oracle) : Set.IsLow n A ↔ Set.IsLow n B := by
  have hj : (Set.jump^[n] A).oracle ≡ᵀ (Set.jump^[n] B).oracle :=
    turingEquivalent_iterate_jump_iterate_jump h n
  exact ⟨fun ⟨hA, heq⟩ ↦ ⟨h.2.trans hA, hj.2.trans heq.1, heq.2.trans hj.1⟩,
    fun ⟨hB, heq⟩ ↦ ⟨h.1.trans hB, hj.1.trans heq.1, heq.2.trans hj.2⟩⟩

/-- Turing equivalent sets belong to `Set.IsHigh n` together. -/
theorem isHigh_congr (h : A.oracle ≡ᵀ B.oracle) : Set.IsHigh n A ↔ Set.IsHigh n B := by
  have hj : (Set.jump^[n] A).oracle ≡ᵀ (Set.jump^[n] B).oracle :=
    turingEquivalent_iterate_jump_iterate_jump h n
  exact ⟨fun ⟨hA, hge⟩ ↦ ⟨h.2.trans hA, hge.trans hj.1⟩,
    fun ⟨hB, hge⟩ ↦ ⟨h.1.trans hB, hge.trans hj.2⟩⟩

/-- At level `0`, `Set.IsLow 0 A` holds if and only if `A` is computable. -/
theorem isLow_zero_iff : Set.IsLow 0 A ↔ ComputablePred (· ∈ A) := by
  rw [isLow_iff, Function.iterate_zero_apply, Function.iterate_zero_apply]
  refine ⟨fun hL ↦ (turingReducible_empty_iff A).mp hL.2.1, fun hc ↦ ?_⟩
  have h0 : A.oracle ≤ᵀ (∅ : Set ℕ).oracle := (turingReducible_empty_iff A).mpr hc
  exact ⟨h0.trans (empty_turingReducible (∅ : Set ℕ).jump.oracle), h0,
    empty_turingReducible A.oracle⟩

/-- At level `1`, `Set.IsLow 1 A` coincides with `Set.Low A` (`A.jump ≡ᵀ ∅.jump`), since
`A.jump ≤ᵀ ∅.jump` already implies `A ≤ᵀ ∅.jump`. -/
theorem isLow_one_iff_low : Set.IsLow 1 A ↔ A.Low := by
  rw [isLow_iff, Function.iterate_one, low_def]
  exact ⟨fun hL ↦ hL.2, fun h ↦ ⟨((low_def A).mpr h).turingReducible_jump_empty, h⟩⟩

/-- At level `0`, `Set.IsHigh 0 A` holds iff `A` is Turing equivalent to `(∅ : Set ℕ).jump`. -/
theorem isHigh_zero_iff : Set.IsHigh 0 A ↔ A.oracle ≡ᵀ (∅ : Set ℕ).jump.oracle := by
  rw [isHigh_iff_turingEquivalent, Function.iterate_zero_apply, Function.iterate_one]
  exact ⟨fun hH ↦ hH.2, fun h ↦ ⟨h.1, h⟩⟩

/-- The `Lowₙ` hierarchy is cumulative: `Set.IsLow n A` implies `Set.IsLow (n + 1) A`. -/
theorem IsLow.succ (h : Set.IsLow n A) : Set.IsLow (n + 1) A := by
  refine ⟨h.1, ?_⟩
  rw [Function.iterate_succ_apply' Set.jump n A, Function.iterate_succ_apply' Set.jump n ∅]
  exact turingEquivalent_jump_jump h.2

/-- Monotonicity of `Set.IsLow` in the jump index: `n ≤ m → Set.IsLow n A → Set.IsLow m A`. -/
theorem IsLow.mono (hnm : n ≤ m) (h : Set.IsLow n A) : Set.IsLow m A := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- The `Highₙ` hierarchy is cumulative: `Set.IsHigh n A` implies `Set.IsHigh (n + 1) A`. -/
theorem IsHigh.succ (h : Set.IsHigh n A) : Set.IsHigh (n + 1) A := by
  refine ⟨h.1, ?_⟩
  rw [Function.iterate_succ_apply' Set.jump (n + 1) ∅, Function.iterate_succ_apply' Set.jump n A]
  exact turingReducible_jump_jump h.2

/-- Monotonicity of `Set.IsHigh` in the jump index: `n ≤ m → Set.IsHigh n A → Set.IsHigh m A`. -/
theorem IsHigh.mono (hnm : n ≤ m) (h : Set.IsHigh n A) : Set.IsHigh m A := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- No `Lowₙ` set is `Highₘ` for any `n, m : ℕ`. -/
theorem IsLow.not_isHigh (hL : Set.IsLow n A) : ¬ Set.IsHigh m A := fun hH ↦
  not_iterate_jump_turingReducible_of_lt (∅ : Set ℕ) (Nat.lt_succ_self (max n m))
    ((hH.mono (le_max_right n m)).2.trans (hL.mono (le_max_left n m)).2.1)

/-- For all `n, m : ℕ`, the classes `Lowₙ` and `Highₘ` of sets of natural numbers are disjoint. -/
theorem disjoint_setOf_isLow_setOf_isHigh (n m : ℕ) :
    {A : Set ℕ | Set.IsLow n A} ∩ {A : Set ℕ | Set.IsHigh m A} = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ ⟨hL, hH⟩ ↦ hL.not_isHigh hH

/-- The empty set is `Low₀`. -/
theorem isLow_zero_empty : Set.IsLow 0 (∅ : Set ℕ) :=
  isLow_zero_iff.mpr (computablePred_of_finite finite_empty)

/-- The empty set belongs to `Lowₙ` for every `n : ℕ`. -/
theorem isLow_empty (n : ℕ) : Set.IsLow n (∅ : Set ℕ) := isLow_zero_empty.mono (Nat.zero_le n)

/-- The halting set `(∅ : Set ℕ).jump` is `High₀`. -/
theorem isHigh_zero_jump_empty : Set.IsHigh 0 (∅ : Set ℕ).jump :=
  isHigh_zero_iff.mpr (TuringEquivalent.refl (∅ : Set ℕ).jump.oracle)

/-- The halting set `(∅ : Set ℕ).jump` belongs to `Highₙ` for every `n : ℕ`. -/
theorem isHigh_jump_empty (n : ℕ) : Set.IsHigh n (∅ : Set ℕ).jump :=
  isHigh_zero_jump_empty.mono (Nat.zero_le n)

end LowHigh

end Set

namespace TuringDegree

section LowHigh

variable {d : TuringDegree} {A : Set ℕ} {n m : ℕ}

/-- A Turing degree `d` is **`Lowₙ`** (`d.IsLow n`) if `d = ofSet A` for some `Lowₙ` set `A`. -/
def IsLow (n : ℕ) (d : TuringDegree) : Prop := ∃ A : Set ℕ, ofSet A = d ∧ Set.IsLow n A

/-- Definitional unfolding of `TuringDegree.IsLow`. -/
theorem isLow_def (n : ℕ) (d : TuringDegree) :
    d.IsLow n = ∃ A : Set ℕ, ofSet A = d ∧ Set.IsLow n A := (rfl)

/-- A Turing degree `d` is `Lowₙ` iff `d = ofSet A` for some `Lowₙ` set `A`. -/
theorem isLow_iff : d.IsLow n ↔ ∃ A : Set ℕ, ofSet A = d ∧ Set.IsLow n A := Iff.rfl

/-- The degree `ofSet A` is `Lowₙ` if and only if the set `A` is `Lowₙ`. -/
@[simp, grind =]
theorem isLow_ofSet_iff : (ofSet A).IsLow n ↔ Set.IsLow n A :=
  ⟨fun ⟨B, hBA, hB⟩ ↦ (Set.isLow_congr (A := B) (ofSet_eq_ofSet_iff.mp hBA)).mp hB,
    fun hA ↦ ⟨A, rfl, hA⟩⟩

/-- A Turing degree `d` is **`Highₙ`** (`d.IsHigh n`) if `d = ofSet A` for some `Highₙ` set `A`. -/
def IsHigh (n : ℕ) (d : TuringDegree) : Prop := ∃ A : Set ℕ, ofSet A = d ∧ Set.IsHigh n A

/-- Definitional unfolding of `TuringDegree.IsHigh`. -/
theorem isHigh_def (n : ℕ) (d : TuringDegree) :
    d.IsHigh n = ∃ A : Set ℕ, ofSet A = d ∧ Set.IsHigh n A := (rfl)

/-- A Turing degree `d` is `Highₙ` iff `d = ofSet A` for some `Highₙ` set `A`. -/
theorem isHigh_iff : d.IsHigh n ↔ ∃ A : Set ℕ, ofSet A = d ∧ Set.IsHigh n A := Iff.rfl

/-- The degree `ofSet A` is `Highₙ` if and only if the set `A` is `Highₙ`. -/
@[simp, grind =]
theorem isHigh_ofSet_iff : (ofSet A).IsHigh n ↔ Set.IsHigh n A :=
  ⟨fun ⟨B, hBA, hB⟩ ↦ (Set.isHigh_congr (A := B) (ofSet_eq_ofSet_iff.mp hBA)).mp hB,
    fun hA ↦ ⟨A, rfl, hA⟩⟩

/-- Every `Lowₙ` Turing degree is a total degree. -/
theorem IsLow.isTotal (hd : d.IsLow n) : d.IsTotal := by
  obtain ⟨A, rfl, -⟩ := hd
  exact isTotal_ofSet A

/-- Every `Lowₙ` Turing degree lies at or below `halting`. -/
theorem IsLow.le_halting (hd : d.IsLow n) : d ≤ halting := by
  obtain ⟨A, rfl, hA, -⟩ := hd
  exact ofSet_le_ofSet_iff.mpr hA

/-- Every `Highₙ` Turing degree is a total degree. -/
theorem IsHigh.isTotal (hd : d.IsHigh n) : d.IsTotal := by
  obtain ⟨A, rfl, -⟩ := hd
  exact isTotal_ofSet A

/-- Every `Highₙ` Turing degree lies at or below `halting`. -/
theorem IsHigh.le_halting (hd : d.IsHigh n) : d ≤ halting := by
  obtain ⟨A, rfl, hA, -⟩ := hd
  exact ofSet_le_ofSet_iff.mpr hA

/-- A Turing degree is `Low₀` if and only if it equals `⊥`. -/
theorem isLow_zero_iff : d.IsLow 0 ↔ d = ⊥ :=
  ⟨fun ⟨_, hAd, hA⟩ ↦ hAd.symm.trans (ofSet_eq_bot_iff.mpr (Set.isLow_zero_iff.mp hA)),
    fun h ↦ h ▸ ⟨∅, ofSet_empty, Set.isLow_zero_empty⟩⟩

/-- A Turing degree is `High₀` if and only if it equals `halting`. -/
theorem isHigh_zero_iff : d.IsHigh 0 ↔ d = halting :=
  ⟨fun ⟨_, hAd, hA⟩ ↦ hAd.symm.trans (ofSet_eq_ofSet_iff.mpr (Set.isHigh_zero_iff.mp hA)),
    fun h ↦ h ▸ ⟨(∅ : Set ℕ).jump, rfl, Set.isHigh_zero_jump_empty⟩⟩

/-- The `Lowₙ` degree hierarchy is cumulative: `d.IsLow n` implies `d.IsLow (n + 1)`. -/
theorem IsLow.succ (hd : d.IsLow n) : d.IsLow (n + 1) :=
  let ⟨A, hAd, hA⟩ := hd; ⟨A, hAd, hA.succ⟩

/-- Monotonicity of `TuringDegree.IsLow` in `n`. -/
theorem IsLow.mono (hnm : n ≤ m) (hd : d.IsLow n) : d.IsLow m :=
  let ⟨A, hAd, hA⟩ := hd; ⟨A, hAd, hA.mono hnm⟩

/-- The `Highₙ` degree hierarchy is cumulative: `d.IsHigh n` implies `d.IsHigh (n + 1)`. -/
theorem IsHigh.succ (hd : d.IsHigh n) : d.IsHigh (n + 1) :=
  let ⟨A, hAd, hA⟩ := hd; ⟨A, hAd, hA.succ⟩

/-- Monotonicity of `TuringDegree.IsHigh` in `n`. -/
theorem IsHigh.mono (hnm : n ≤ m) (hd : d.IsHigh n) : d.IsHigh m :=
  let ⟨A, hAd, hA⟩ := hd; ⟨A, hAd, hA.mono hnm⟩

/-- No `Lowₙ` Turing degree is `Highₘ` for any `n, m : ℕ`. -/
theorem IsLow.not_isHigh (hL : d.IsLow n) : ¬ d.IsHigh m := fun hH ↦ by
  obtain ⟨A, rfl, hA⟩ := hL
  exact hA.not_isHigh (isHigh_ofSet_iff.mp hH)

/-- For all `n, m : ℕ`, the `Lowₙ` and `Highₘ` classes of Turing degrees have empty intersection. -/
theorem disjoint_setOf_isLow_setOf_isHigh (n m : ℕ) :
    {d : TuringDegree | d.IsLow n} ∩ {d : TuringDegree | d.IsHigh m} = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hL, hH⟩ ↦ hL.not_isHigh hH

/-- The computable bottom degree `⊥` is `Low₀`. -/
theorem isLow_zero_bot : (⊥ : TuringDegree).IsLow 0 := isLow_zero_iff.mpr rfl

/-- The computable bottom degree `⊥` belongs to `Lowₙ` for every `n : ℕ`. -/
theorem isLow_bot (n : ℕ) : (⊥ : TuringDegree).IsLow n := isLow_zero_bot.mono (Nat.zero_le n)

/-- The halting degree `halting` is `High₀`. -/
theorem isHigh_zero_halting : halting.IsHigh 0 := isHigh_zero_iff.mpr rfl

/-- The halting degree `halting` belongs to `Highₙ` for every `n : ℕ`. -/
theorem isHigh_halting (n : ℕ) : halting.IsHigh n := isHigh_zero_halting.mono (Nat.zero_le n)

/-- Positive witness for `TuringDegree.IsLow`: `⊥` belongs to `Lowₙ` for every `n : ℕ`. -/
theorem exists_isLow (n : ℕ) : ∃ d : TuringDegree, d.IsLow n := ⟨⊥, isLow_bot n⟩

/-- Negative witness for `TuringDegree.IsLow`: `halting` does not belong to `Lowₙ` for any `n`. -/
theorem exists_not_isLow (n : ℕ) : ∃ d : TuringDegree, ¬ d.IsLow n :=
  ⟨halting, fun hL ↦ hL.not_isHigh isHigh_zero_halting⟩

/-- Positive witness for `TuringDegree.IsHigh`: `halting` belongs to `Highₙ` for every `n : ℕ`. -/
theorem exists_isHigh (n : ℕ) : ∃ d : TuringDegree, d.IsHigh n := ⟨halting, isHigh_halting n⟩

/-- Negative witness for `TuringDegree.IsHigh`: `⊥` does not belong to `Highₙ` for any `n`. -/
theorem exists_not_isHigh (n : ℕ) : ∃ d : TuringDegree, ¬ d.IsHigh n :=
  ⟨⊥, fun hH ↦ isLow_zero_bot.not_isHigh hH⟩

/-- **Soare's Low Simple Set Theorem**: there exists a simple c.e. set `A : Set ℕ` that is `Low₁`
and whose Turing degree lies strictly between `⊥` and `halting`. -/
theorem exists_simple_isLow_one :
    ∃ A : Set ℕ, A.Simple ∧ Set.IsLow 1 A ∧ ⊥ < ofSet A ∧ ofSet A < halting := by
  have hL : (ofSet TauCeti.lowSimpleSet).IsLow 1 :=
    isLow_ofSet_iff.mpr (Set.isLow_one_iff_low.mpr TauCeti.low_lowSimpleSet)
  exact ⟨TauCeti.lowSimpleSet, TauCeti.simple_lowSimpleSet, isLow_ofSet_iff.mp hL,
    bot_lt_iff_ne_bot.mpr (mt ofSet_eq_bot_iff.mp TauCeti.simple_lowSimpleSet.not_computablePred),
    lt_of_le_of_ne hL.le_halting fun heq ↦ hL.not_isHigh (heq ▸ isHigh_zero_halting)⟩

/-- Degree-level witness of an intermediate `Low₁` computably enumerable degree strictly between
`⊥` and `halting`. -/
theorem exists_isCE_isLow_one_Ioo :
    ∃ d : TuringDegree, d.IsCE ∧ d.IsLow 1 ∧ ⊥ < d ∧ d < halting := by
  obtain ⟨A, hAs, hAl, h0, h1⟩ := exists_simple_isLow_one
  exact ⟨ofSet A, isCE_ofSet_of_rePred hAs.rePred, isLow_ofSet_iff.mpr hAl, h0, h1⟩

end LowHigh

/-! ### Degree-theoretic Sacks splitting, cone avoidance, and absence of minimal c.e. degrees -/

/-- **Cone-Avoiding Sacks Splitting**: for any c.e. degree `b` and any nonzero c.e. degree `c > ⊥`,
there exist c.e. degrees `a₀, a₁ ≤ b` with `a₀ ⊔ a₁ = b`, `¬ c ≤ a₀`, and `¬ c ≤ a₁`. -/
theorem exists_isCE_sup_eq_and_not_le {b c : TuringDegree} (hb : b.IsCE) (hc : c.IsCE)
    (hc_pos : ⊥ < c) :
    ∃ a₀ a₁ : TuringDegree,
      a₀.IsCE ∧ a₁.IsCE ∧ a₀ ≤ b ∧ a₁ ≤ b ∧ a₀ ⊔ a₁ = b ∧ ¬ c ≤ a₀ ∧ ¬ c ≤ a₁ := by
  obtain ⟨B, hB, rfl⟩ := hb
  obtain ⟨C, hC, rfl⟩ := hc
  obtain ⟨A₀, A₁, hA₀, hA₁, hdisj, hunion, hCA₀, hCA₁⟩ :=
    TauCeti.SacksSplitting.exists_split_not_turingReducible hB hC
      (mt ofSet_eq_bot_iff.mpr hc_pos.ne')
  have hsup : ofSet A₀ ⊔ ofSet A₁ = ofSet B := by
    rw [ofSet_sup_ofSet_eq_ofSet_join, ← hunion, ofSet_eq_ofSet_iff]
    exact (hdisj.turingEquivalent_union_join hA₀ hA₁).symm
  exact ⟨ofSet A₀, ofSet A₁, isCE_ofSet_of_rePred hA₀, isCE_ofSet_of_rePred hA₁,
    le_sup_left.trans_eq hsup, le_sup_right.trans_eq hsup, hsup,
    mt ofSet_le_ofSet_iff.mp hCA₀, mt ofSet_le_ofSet_iff.mp hCA₁⟩

/-- **Incomparable Sacks Splitting**: every nonzero c.e. degree `b > ⊥` splits as the supremum
`a₀ ⊔ a₁ = b` of two Turing-incomparable c.e. degrees `a₀, a₁` satisfying `⊥ < a₀ < b` and
`⊥ < a₁ < b`. -/
theorem exists_isCE_incomparable_sup_eq {b : TuringDegree} (hb : b.IsCE) (hb_pos : ⊥ < b) :
    ∃ a₀ a₁ : TuringDegree, a₀.IsCE ∧ a₁.IsCE ∧ ¬ a₀ ≤ a₁ ∧ ¬ a₁ ≤ a₀ ∧
      ⊥ < a₀ ∧ a₀ < b ∧ ⊥ < a₁ ∧ a₁ < b ∧ a₀ ⊔ a₁ = b := by
  obtain ⟨a₀, a₁, ha₀, ha₁, ha₀b, ha₁b, hsup, hnba₀, hnba₁⟩ :=
    exists_isCE_sup_eq_and_not_le hb hb hb_pos
  have ha₀₁ : ¬ a₀ ≤ a₁ := fun h ↦ hnba₁ (hsup.symm.trans (sup_eq_right.mpr h)).le
  have ha₁₀ : ¬ a₁ ≤ a₀ := fun h ↦ hnba₀ (hsup.symm.trans (sup_eq_left.mpr h)).le
  exact ⟨a₀, a₁, ha₀, ha₁, ha₀₁, ha₁₀,
    bot_lt_iff_ne_bot.mpr fun h0 ↦ ha₀₁ (h0.symm ▸ bot_le), lt_iff_le_not_ge.mpr ⟨ha₀b, hnba₀⟩,
    bot_lt_iff_ne_bot.mpr fun h0 ↦ ha₁₀ (h0.symm ▸ bot_le), lt_iff_le_not_ge.mpr ⟨ha₁b, hnba₁⟩,
    hsup⟩

/-- **Absence of Minimal Nonzero C.E. Degrees**: below every nonzero c.e. degree `b > ⊥`, there
exists a c.e. degree `a` satisfying `⊥ < a < b`. -/
theorem exists_isCE_Ioo {b : TuringDegree} (hb : b.IsCE) (hb_pos : ⊥ < b) :
    ∃ a : TuringDegree, a.IsCE ∧ ⊥ < a ∧ a < b := by
  obtain ⟨a₀, -, ha₀, -, -, -, h0a₀, ha₀b, -⟩ := exists_isCE_incomparable_sup_eq hb hb_pos
  exact ⟨a₀, ha₀, h0a₀, ha₀b⟩

/-- **Simple Cone Avoidance**: for every nonzero c.e. degree `c > ⊥`, there exists a simple c.e.
set `A : Set ℕ` whose degree satisfies `⊥ < ofSet A < halting` and `¬ c ≤ ofSet A`. -/
theorem exists_simple_not_le_of_isCE {c : TuringDegree} (hc : c.IsCE) (hc_pos : ⊥ < c) :
    ∃ A : Set ℕ, A.Simple ∧ ⊥ < ofSet A ∧ ofSet A < halting ∧ ¬ c ≤ ofSet A := by
  obtain ⟨C, hC, rfl⟩ := hc
  obtain ⟨A, hAs, hCA⟩ := TauCeti.exists_simple_not_turingReducible hC
    (mt ofSet_eq_bot_iff.mpr hc_pos.ne')
  have hnotle : ¬ ofSet C ≤ ofSet A := mt ofSet_le_ofSet_iff.mp hCA
  exact ⟨A, hAs, bot_lt_iff_ne_bot.mpr (mt ofSet_eq_bot_iff.mp hAs.not_computablePred),
    lt_iff_le_not_ge.mpr ⟨(isCE_ofSet_of_rePred hAs.rePred).le_halting,
      fun h ↦ hnotle ((isCE_ofSet_of_rePred hC).le_halting.trans h)⟩, hnotle⟩

end TuringDegree
