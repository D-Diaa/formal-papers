module

public import PaperLib.Computability.Halting.CreativeProductive
public import TauCeti.Computability.Simple.Lowness
public import TauCeti.Computability.SacksSplitting.Basic

import PaperLib.Computability.Simple.EffectiveSimple
import PaperLib.Computability.TuringDegree.CEDegree
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import TauCeti.Computability.FriedbergMuchnik.Basic
import TauCeti.Computability.Join
import TauCeti.Computability.Priority.Injury.Causes
import TauCeti.Computability.Priority.Preservation
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.Simple.ConeAvoiding
import TauCeti.Computability.Split

/-!
# Post's Simple Sets, Low Simple Sets, Finite-Injury Stabilization, and Sacks Splitting

This module bridges simple and immune sets (`Set.Immune`, `Set.Simple`, `TauCeti.postSimpleSet`,
`TauCeti.lowSimpleSet`), lowness (`Set.Low`), abstract finite-injury priority stabilization
(`TauCeti.Priority.injuriesAt`, `TauCeti.Priority.injurySet`, `TauCeti.Priority.injuryStages`),
and Sacks's splitting theorem (`TauCeti.SacksSplitting.stage`, `TauCeti.SacksSplitting.halfStage`,
`TauCeti.SacksSplitting.splitHalf`, `TauCeti.SacksSplitting.restraint`) under standard Lean axioms.

## Main declarations

* `PaperLib.Computability.TuringDegree.postSimple_notComputable_notMComplete`: every simple set
  over a denumerable type is c.e., noncomputable, has non-productive complement, is non-creative,
  and is neither many-one nor one-one complete.
* `PaperLib.Computability.TuringDegree.postSimpleSet_turingComplete_yet_notMComplete`: Post's
  canonical simple set `TauCeti.postSimpleSet` is Turing equivalent to `(∅ : Set ℕ).jump` yet not
  many-one complete.
* `PaperLib.Computability.TuringDegree.HasEventuallyBoundedRestraint`,
  `PaperLib.Computability.TuringDegree.HasStableRestraint`,
  `PaperLib.Computability.TuringDegree.finiteInjury_restraint_eventuallyStabilizes`: abstract
  limsup restraint boundedness and stabilization API for finite-injury priority constructions,
  specialized to Soare's low simple set `TauCeti.lowSimpleSet`.
* `PaperLib.Computability.TuringDegree.lowSimpleSet_isSimple_incomparableWitness`: Soare's low
  simple set `TauCeti.lowSimpleSet` is simple, low, fails to compute `(∅ : Set ℕ).jump`, and is
  Turing incomparable with a c.e. witness obtained via Sacks splitting.
* `PaperLib.Computability.TuringDegree.sacksSplitting_stage_invariants`,
  `PaperLib.Computability.TuringDegree.sacksSplitting_restraints_eventuallyStabilize`,
  `PaperLib.Computability.TuringDegree.sacksSplitting_disjointCeDecomposition`: Sacks splitting
  stage invariants, restraint stabilization, and disjoint c.e. cone-avoiding decomposition with
  join equivalence.
* Concrete positive and negative non-vacuity and sharpness witnesses for bounded vs. stable
  restraints and Sacks splitting of `(∅ : Set ℕ).jump`.
-/

public section

namespace PaperLib.Computability.TuringDegree

open Filter TauCeti.Enumeration TauCeti.Priority

/-! ### Section 1: Post's Simple-Set Non-Completeness Bridge -/

section PostSimpleBridge

/-- An immune set over a primcodable type cannot be productive, since every productive set
contains an infinite c.e. subset. -/
theorem immune_not_isProductive_bridge {α : Type*} [Primcodable α] {X : Set α}
    (hX : X.Immune) : ¬ X.IsProductive :=
  fun hP ↦ hP.not_immune hX

/-- The complement of a simple set is immune and therefore neither c.e. nor productive. -/
theorem simple_compl_immune_not_rePred {α : Type*} [Primcodable α] {A : Set α}
    (hA : A.Simple) : Aᶜ.Immune ∧ ¬ REPred (· ∈ Aᶜ) ∧ ¬ Aᶜ.IsProductive :=
  ⟨hA.immune_compl, hA.immune_compl.not_rePred, hA.not_isProductive_compl⟩

/-- **Post's Simple-Set Non-Completeness Bridge**: every simple set `A` over a denumerable type
is computably enumerable and noncomputable, has non-productive complement, is not creative, and is
neither many-one complete nor one-one complete among c.e. predicates. -/
theorem postSimple_notComputable_notMComplete {α : Type*} [Denumerable α] {A : Set α}
    (hA : A.Simple) :
    REPred (· ∈ A) ∧ ¬ ComputablePred (· ∈ A) ∧ ¬ Aᶜ.IsProductive ∧
      ¬ A.IsCreative ∧ ¬ REPred.IsManyOneComplete (· ∈ A) ∧
      ¬ REPred.IsOneOneComplete (· ∈ A) :=
  ⟨hA.rePred, hA.not_computablePred, hA.not_isProductive_compl, hA.not_isCreative,
    hA.not_isManyOneComplete, hA.not_isOneOneComplete⟩

/-- Transport of simplicity backward along a computable bijection between primcodable carriers. -/
theorem simple_preimage_of_computable_equiv {α β : Type*} [Primcodable α] [Primcodable β]
    (e : α ≃ β) (he : e.Computable) {B : Set β} (hB : B.Simple) : (e ⁻¹' B).Simple := by
  have hre : REPred (· ∈ e ⁻¹' B) := by
    have hred : (· ∈ e ⁻¹' B) ≤₀ (· ∈ B) := ⟨e, he.1, fun _ ↦ Iff.rfl⟩
    exact REPred.of_manyOneReducible hred hB.rePred
  have hcinf : (e ⁻¹' B)ᶜ.Infinite := by
    rw [← Set.preimage_compl]
    exact hB.infinite_compl.preimage (by rw [e.range_eq_univ]; exact Set.subset_univ _)
  have himm : (e ⁻¹' B)ᶜ.Immune := by
    rw [← Set.preimage_compl]
    refine ⟨hcinf, fun W hW hWinf hsub ↦ ?_⟩
    have him : (e '' W).Infinite := hWinf.image e.injective.injOn
    have himre : REPred (· ∈ e '' W) := by
      have hiff : ∀ b : β, b ∈ e '' W ↔ e.symm b ∈ W := fun b ↦
        ⟨fun ⟨a, ha, hab⟩ ↦ by simpa [← hab] using ha, fun hb ↦ ⟨e.symm b, hb, by simp⟩⟩
      have hred : (· ∈ e '' W) ≤₀ (· ∈ W) := ⟨e.symm, he.2, hiff⟩
      exact REPred.of_manyOneReducible hred hW
    have himsub : e '' W ⊆ Bᶜ := by
      rintro b ⟨a, ha, rfl⟩
      exact hsub ha
    exact hB.immune_compl.not_subset (e '' W) himre him himsub
  exact ⟨hre, himm⟩

/-- Specialization of `postSimple_notComputable_notMComplete` to `TauCeti.postSimpleSet`. -/
theorem postSimpleSet_notComputable_notMComplete :
    REPred (· ∈ TauCeti.postSimpleSet) ∧
      ¬ ComputablePred (· ∈ TauCeti.postSimpleSet) ∧
      ¬ TauCeti.postSimpleSetᶜ.IsProductive ∧
      ¬ TauCeti.postSimpleSet.IsCreative ∧
      ¬ REPred.IsManyOneComplete (· ∈ TauCeti.postSimpleSet) ∧
      ¬ REPred.IsOneOneComplete (· ∈ TauCeti.postSimpleSet) :=
  postSimple_notComputable_notMComplete TauCeti.simple_postSimpleSet

/-- **Turing-complete yet not `m`-complete**: `TauCeti.postSimpleSet` is simple, Turing equivalent
to `(∅ : Set ℕ).jump` (so every c.e. set is Turing reducible to `TauCeti.postSimpleSet`), yet
neither many-one complete nor one-one complete (and strictly below
`Nat.Partrec.diagonalHaltingSet` in `ManyOneDegree`). -/
theorem postSimpleSet_turingComplete_yet_notMComplete :
    TauCeti.postSimpleSet.Simple ∧
      TuringEquivalent TauCeti.postSimpleSet.oracle (∅ : Set ℕ).jump.oracle ∧
      (∀ V : Set ℕ, REPred (· ∈ V) → TuringReducible V.oracle TauCeti.postSimpleSet.oracle) ∧
      ¬ REPred.IsManyOneComplete (· ∈ TauCeti.postSimpleSet) ∧
      ¬ REPred.IsOneOneComplete (· ∈ TauCeti.postSimpleSet) ∧
      ManyOneDegree.of TauCeti.postSimpleSet <
        ManyOneDegree.of Nat.Partrec.diagonalHaltingSet := by
  have heff : TauCeti.postSimpleSet.EffectivelySimple := TauCeti.effectivelySimple_postSimpleSet
  have hte : TuringEquivalent TauCeti.postSimpleSet.oracle (∅ : Set ℕ).jump.oracle :=
    heff.turingEquivalent_jump_empty
  have hce : ∀ V : Set ℕ, REPred (· ∈ V) →
      TuringReducible V.oracle TauCeti.postSimpleSet.oracle := fun V hV ↦
    ((∅ : Set ℕ).turingReducible_jump_of_rePred hV).trans hte.2
  exact ⟨TauCeti.simple_postSimpleSet, hte, hce,
    TauCeti.simple_postSimpleSet.not_isManyOneComplete,
    TauCeti.simple_postSimpleSet.not_isOneOneComplete,
    TauCeti.manyOneDegree_postSimpleSet_lt_diagonalHaltingSet⟩

end PostSimpleBridge

/-! ### Section 2: Uniform Finite-Injury Stabilization and Limsup-Restraint Finiteness -/

section FiniteInjuryStabilization

/-- A priority restraint function `r : ℕ → ℕ → Option ℕ` has **eventually bounded restraint** at
requirement `e` if there exists `R : ℕ` such that at all sufficiently large stages, every active
restraint `r e s = some b` satisfies `b ≤ R`. -/
@[expose]
def HasEventuallyBoundedRestraint (r : ℕ → ℕ → Option ℕ) (e : ℕ) : Prop :=
  ∃ R : ℕ, ∀ᶠ s in atTop, ∀ b, r e s = some b → b ≤ R

/-- Definitional unfolding of `HasEventuallyBoundedRestraint`. -/
theorem hasEventuallyBoundedRestraint_def (r : ℕ → ℕ → Option ℕ) (e : ℕ) :
    HasEventuallyBoundedRestraint r e =
      (∃ R : ℕ, ∀ᶠ s in atTop, ∀ b, r e s = some b → b ≤ R) :=
  rfl

/-- Characterization of `HasEventuallyBoundedRestraint`. -/
@[grind =]
theorem hasEventuallyBoundedRestraint_iff {r : ℕ → ℕ → Option ℕ} {e : ℕ} :
    HasEventuallyBoundedRestraint r e ↔
      ∃ R : ℕ, ∀ᶠ s in atTop, ∀ b, r e s = some b → b ≤ R :=
  Iff.rfl

/-- Explicit stage-threshold form of `HasEventuallyBoundedRestraint`. -/
theorem hasEventuallyBoundedRestraint_iff_exists_stage {r : ℕ → ℕ → Option ℕ} {e : ℕ} :
    HasEventuallyBoundedRestraint r e ↔
      ∃ R s₀ : ℕ, ∀ s ≥ s₀, ∀ b, r e s = some b → b ≤ R := by
  simp [hasEventuallyBoundedRestraint_iff, eventually_atTop]

/-- A priority restraint function `r : ℕ → ℕ → Option ℕ` has **stable restraint** at requirement
`e` if `r e s` is eventually constant as `s → ∞`. -/
@[expose]
def HasStableRestraint (r : ℕ → ℕ → Option ℕ) (e : ℕ) : Prop :=
  ∃ o : Option ℕ, ∀ᶠ s in atTop, r e s = o

/-- Definitional unfolding of `HasStableRestraint`. -/
theorem hasStableRestraint_def (r : ℕ → ℕ → Option ℕ) (e : ℕ) :
    HasStableRestraint r e = (∃ o : Option ℕ, ∀ᶠ s in atTop, r e s = o) :=
  rfl

/-- Characterization of `HasStableRestraint`. -/
@[grind =]
theorem hasStableRestraint_iff {r : ℕ → ℕ → Option ℕ} {e : ℕ} :
    HasStableRestraint r e ↔ ∃ o : Option ℕ, ∀ᶠ s in atTop, r e s = o :=
  Iff.rfl

/-- Explicit stage-threshold form of `HasStableRestraint`. -/
theorem hasStableRestraint_iff_exists_stage {r : ℕ → ℕ → Option ℕ} {e : ℕ} :
    HasStableRestraint r e ↔ ∃ (o : Option ℕ) (s₀ : ℕ), ∀ s ≥ s₀, r e s = o := by
  simp [hasStableRestraint_iff, eventually_atTop]

/-- Every eventually stable restraint is eventually bounded. -/
theorem HasStableRestraint.hasEventuallyBoundedRestraint {r : ℕ → ℕ → Option ℕ} {e : ℕ}
    (h : HasStableRestraint r e) : HasEventuallyBoundedRestraint r e := by
  obtain ⟨o, ho⟩ := h
  refine ⟨o.getD 0, ho.mono fun s hs b hb ↦ ?_⟩
  rw [hs] at hb
  cases hb
  simp

/-- Monotonicity of `HasEventuallyBoundedRestraint`: a pointwise smaller restraint inherits
eventual boundedness. -/
theorem HasEventuallyBoundedRestraint.mono_restraint {r r' : ℕ → ℕ → Option ℕ} {e : ℕ}
    (hr : HasEventuallyBoundedRestraint r e)
    (hle : ∀ᶠ s in atTop, ∀ c, r' e s = some c → ∃ b, r e s = some b ∧ c ≤ b) :
    HasEventuallyBoundedRestraint r' e := by
  obtain ⟨R, hR⟩ := hr
  refine ⟨R, ?_⟩
  filter_upwards [hR, hle] with s hsR hsle c hc
  obtain ⟨b, hb, hcb⟩ := hsle c hc
  exact hcb.trans (hsR b hb)

/-- Eventual congruence preserves `HasEventuallyBoundedRestraint`. -/
theorem hasEventuallyBoundedRestraint_congr {r r' : ℕ → ℕ → Option ℕ} {e : ℕ}
    (heq : ∀ᶠ s in atTop, r e s = r' e s) :
    HasEventuallyBoundedRestraint r e ↔ HasEventuallyBoundedRestraint r' e := by
  constructor
  · intro h
    exact h.mono_restraint (heq.mono fun s hs c hc ↦ ⟨c, by simpa [hs] using hc, le_rfl⟩)
  · intro h
    exact h.mono_restraint (heq.mono fun s hs c hc ↦ ⟨c, by simpa [← hs] using hc, le_rfl⟩)

/-- Eventual congruence preserves `HasStableRestraint`. -/
theorem hasStableRestraint_congr {r r' : ℕ → ℕ → Option ℕ} {e : ℕ}
    (heq : ∀ᶠ s in atTop, r e s = r' e s) :
    HasStableRestraint r e ↔ HasStableRestraint r' e := by
  constructor <;> rintro ⟨o, ho⟩ <;> exact ⟨o, by filter_upwards [heq, ho] with s hs1 hs2; simp_all⟩

/-- Uniform bound over any finite prefix `e < N` of eventually bounded restraints. -/
theorem uniform_eventuallyBoundedRestraint {r : ℕ → ℕ → Option ℕ} (N : ℕ)
    (h : ∀ e < N, HasEventuallyBoundedRestraint r e) :
    ∃ R s₀ : ℕ, ∀ e < N, ∀ s ≥ s₀, ∀ b, r e s = some b → b ≤ R := by
  classical
  have hstep : ∀ e ∈ Finset.range N, ∃ p : ℕ × ℕ, ∀ s ≥ p.2, ∀ b, r e s = some b → b ≤ p.1 := by
    intro e he
    obtain ⟨R, s₀, hs₀⟩ :=
      hasEventuallyBoundedRestraint_iff_exists_stage.mp (h e (Finset.mem_range.1 he))
    exact ⟨⟨R, s₀⟩, hs₀⟩
  choose p hp using hstep
  let R := (Finset.range N).sup fun e ↦ if he : e ∈ Finset.range N then (p e he).1 else 0
  let s₀ := (Finset.range N).sup fun e ↦ if he : e ∈ Finset.range N then (p e he).2 else 0
  refine ⟨R, s₀, fun e he s hs b hb ↦ ?_⟩
  have he' : e ∈ Finset.range N := Finset.mem_range.2 he
  have h1 : s ≥ (p e he').2 := le_trans (by simpa [s₀, he'] using Finset.le_sup (f := fun e ↦
    if he : e ∈ Finset.range N then (p e he).2 else 0) he') hs
  have h2 : b ≤ (p e he').1 := hp e he' s h1 b hb
  have h3 : (p e he').1 ≤ R := by
    simpa [R, he'] using Finset.le_sup (f := fun e ↦
      if he : e ∈ Finset.range N then (p e he).1 else 0) he'
  exact h2.trans h3

/-- If requirement `e` has eventually bounded restraint, then its injury set `injurySet A r e` is
finite (without assuming monotonicity of `A`). -/
theorem finite_injurySet_of_hasEventuallyBoundedRestraint (A : ℕ → Finset ℕ)
    (r : ℕ → ℕ → Option ℕ) {e : ℕ} (h : HasEventuallyBoundedRestraint r e) :
    (injurySet A r e).Finite := by
  obtain ⟨R, s₀, hs₀⟩ := hasEventuallyBoundedRestraint_iff_exists_stage.mp h
  exact finite_injurySet_of_eventually_bounded hs₀

/-- Under monotone stages `A`, eventually bounded restraint implies finitely many injury stages
`injuryStages A r e` and an injury-free tail. -/
theorem finite_injuryStages_of_hasEventuallyBoundedRestraint {A : ℕ → Finset ℕ} (hA : Monotone A)
    (r : ℕ → ℕ → Option ℕ) {e : ℕ} (h : HasEventuallyBoundedRestraint r e) :
    (injuryStages A r e).Finite ∧ ∃ s₀ : ℕ, ∀ s ≥ s₀, injuriesAt A r e s = ∅ := by
  have hfin : (injurySet A r e).Finite := finite_injurySet_of_hasEventuallyBoundedRestraint A r h
  refine ⟨(finite_injurySet_iff_finite_injuryStages hA).1 hfin, ?_⟩
  exact (finite_injurySet_iff_eventually_eq_empty hA).1 hfin

/-- **Stage-limit prefix preservation under zero injuries and covering restraint**: if `A` is
monotone, `injuriesAt A r e t = ∅` for all `t ≥ s`, and the restraint `r e t` covers `x` for all
`t ≥ s`, then membership of `x` at stage `s` agrees with membership in `stageLimit A`. -/
theorem mem_iff_mem_stageLimit_of_injuriesAt_eq_empty {A : ℕ → Finset ℕ} (hA : Monotone A)
    {r : ℕ → ℕ → Option ℕ} {e s x : ℕ}
    (hr : ∀ t ≥ s, ∃ b, r e t = some b ∧ x ≤ b)
    (hI : ∀ t ≥ s, injuriesAt A r e t = ∅) :
    x ∈ A s ↔ x ∈ stageLimit A := by
  constructor
  · intro hx
    exact subset_stageLimit A s hx
  · intro hx
    obtain ⟨t, ht⟩ := mem_stageLimit.1 hx
    rcases le_or_gt t s with hts | hst
    · exact hA hts ht
    · have hrec : ∀ u ≥ s, x ∈ A u → x ∈ A s := by
        intro u
        induction u with
        | zero =>
          intro hsu hxu
          have : s = 0 := Nat.eq_zero_of_le_zero hsu
          subst this
          exact hxu
        | succ u ih =>
          intro hsu hxu
          rcases eq_or_lt_of_le hsu with rfl | hlt
          · exact hxu
          · have hsu' : s ≤ u := Nat.le_of_lt_succ hlt
            obtain ⟨b, hb, hxb⟩ := hr u hsu'
            have hiff := mem_iff_mem_succ_of_injuriesAt_eq_empty (hA (Nat.le_succ u)) hb
              (hI u hsu') hxb
            exact ih hsu' (hiff.2 hxu)
      exact hrec t (Nat.le_of_lt hst) ht

/-- **Uniform Finite-Injury Stabilization Theorem**: for a monotone stage enumeration
`A : ℕ → Finset ℕ`, restraint function `r : ℕ → ℕ → Option ℕ`, and finite prefix `N : ℕ`, if
every requirement `e < N` has eventually bounded restraint, then:
1. every `e < N` has both finite injury set and finite injury stages;
2. there is a uniform stabilization stage `s₀` beyond which all `injuriesAt A r e s = ∅` for
   `e < N` and every covered point `x` preserves its stage-limit membership from `s ≥ s₀`. -/
theorem finiteInjury_restraint_eventuallyStabilizes {A : ℕ → Finset ℕ} (hA : Monotone A)
    (r : ℕ → ℕ → Option ℕ) (N : ℕ) (h : ∀ e < N, HasEventuallyBoundedRestraint r e) :
    (∀ e < N, (injurySet A r e).Finite ∧ (injuryStages A r e).Finite) ∧
      ∃ s₀ : ℕ, (∀ e < N, ∀ s ≥ s₀, injuriesAt A r e s = ∅) ∧
        (∀ e < N, ∀ s ≥ s₀, ∀ x : ℕ,
          (∀ t ≥ s, ∃ b, r e t = some b ∧ x ≤ b) → (x ∈ A s ↔ x ∈ stageLimit A)) := by
  have hfin : ∀ e < N, (injurySet A r e).Finite ∧ (injuryStages A r e).Finite := fun e he ↦
    ⟨finite_injurySet_of_hasEventuallyBoundedRestraint A r (h e he),
      (finite_injuryStages_of_hasEventuallyBoundedRestraint hA r (h e he)).1⟩
  have htail : ∀ e ∈ Finset.range N, ∃ s₁ : ℕ, ∀ s ≥ s₁, injuriesAt A r e s = ∅ := fun e he ↦
    (finite_injuryStages_of_hasEventuallyBoundedRestraint hA r (h e (Finset.mem_range.1 he))).2
  classical
  choose s₁ hs₁ using htail
  let s₀ := (Finset.range N).sup fun e ↦ if he : e ∈ Finset.range N then s₁ e he else 0
  have hinj_unif : ∀ e < N, ∀ s ≥ s₀, injuriesAt A r e s = ∅ := by
    intro e he s hs
    have he' : e ∈ Finset.range N := Finset.mem_range.2 he
    have hle : s₁ e he' ≤ s := le_trans (by
      simpa [s₀, he'] using Finset.le_sup (f := fun e ↦
        if he : e ∈ Finset.range N then s₁ e he else 0) he') hs
    exact hs₁ e he' s hle
  refine ⟨hfin, s₀, hinj_unif, fun e he s hs x hr ↦ ?_⟩
  exact mem_iff_mem_stageLimit_of_injuriesAt_eq_empty hA hr fun t ht ↦
    hinj_unif e he t (hs.trans ht)

/-- **Uniform Stable-Restraint Stabilization**: if every requirement `e < N` has stable restraint
`HasStableRestraint r e`, then there exist a uniform stage `s₀` and limiting restraints
`o : ℕ → Option ℕ` such that for all `e < N` and `s ≥ s₀`, `r e s = o e`, `injuriesAt A r e s = ∅`,
and every element covered by `o e` agrees between `A s` and `stageLimit A`. -/
theorem finiteInjury_stableRestraint_uniformStabilization {A : ℕ → Finset ℕ} (hA : Monotone A)
    (r : ℕ → ℕ → Option ℕ) (N : ℕ) (h : ∀ e < N, HasStableRestraint r e) :
    ∃ (s₀ : ℕ) (o : ℕ → Option ℕ),
      (∀ e < N, ∀ s ≥ s₀, r e s = o e ∧ injuriesAt A r e s = ∅) ∧
      (∀ e < N, ∀ s ≥ s₀, ∀ b, o e = some b → ∀ x ≤ b, x ∈ A s ↔ x ∈ stageLimit A) := by
  have hbdd : ∀ e < N, HasEventuallyBoundedRestraint r e :=
    fun e he ↦ (h e he).hasEventuallyBoundedRestraint
  obtain ⟨_, s₁, hs₁, hpres⟩ := finiteInjury_restraint_eventuallyStabilizes hA r N hbdd
  have hst : ∀ e ∈ Finset.range N, ∃ p : Option ℕ × ℕ, ∀ s ≥ p.2, r e s = p.1 := by
    intro e he
    obtain ⟨o, s₂, hs₂⟩ := hasStableRestraint_iff_exists_stage.mp (h e (Finset.mem_range.1 he))
    exact ⟨⟨o, s₂⟩, hs₂⟩
  classical
  choose p hp using hst
  let s₂ := (Finset.range N).sup fun e ↦ if he : e ∈ Finset.range N then (p e he).2 else 0
  let s₀ := max s₁ s₂
  let o : ℕ → Option ℕ := fun e ↦ if he : e ∈ Finset.range N then (p e he).1 else none
  refine ⟨s₀, o, fun e he s hs ↦ ?_, fun e he s hs b hb x hx ↦ ?_⟩
  · have he' : e ∈ Finset.range N := Finset.mem_range.2 he
    have hs1 : s₁ ≤ s := le_trans (le_max_left s₁ s₂) hs
    have hs2 : (p e he').2 ≤ s := le_trans (by
      have hsup : (p e he').2 ≤ s₂ := by
        simpa [s₂, he'] using Finset.le_sup (f := fun e ↦
          if he : e ∈ Finset.range N then (p e he).2 else 0) he'
      exact hsup.trans (le_max_right s₁ s₂)) hs
    refine ⟨?_, hs₁ e he s hs1⟩
    simp only [o, he', ↓reduceDIte]
    exact hp e he' s hs2
  · refine hpres e he s (le_trans (le_max_left s₁ s₂) hs) x fun t ht ↦ ?_
    have he' : e ∈ Finset.range N := Finset.mem_range.2 he
    have ht2 : (p e he').2 ≤ t := le_trans (by
      have hsup : (p e he').2 ≤ s₂ := by
        simpa [s₂, he'] using Finset.le_sup (f := fun e ↦
          if he : e ∈ Finset.range N then (p e he).2 else 0) he'
      exact (hsup.trans (le_max_right s₁ s₂)).trans hs) ht
    have hrt : r e t = o e := by
      simp only [o, he', ↓reduceDIte]
      exact hp e he' t ht2
    exact ⟨b, hrt.trans hb, hx⟩

/-- Specialization to Soare's low simple set construction `TauCeti.LowSimple.diagUse`: every
requirement has stable (hence eventually bounded) restraint, injury budget at most `e`, and
uniform stabilization of diagonal runs, restraints, and low simple set prefixes. -/
theorem lowSimple_restraint_stabilizes_and_injuryBudget (N : ℕ) :
    (∀ e < N, HasStableRestraint (TauCeti.RestrainedSimple.restraint TauCeti.LowSimple.diagUse) e ∧
      (injurySet (TauCeti.RestrainedSimple.stage TauCeti.LowSimple.diagUse)
        (TauCeti.RestrainedSimple.restraint TauCeti.LowSimple.diagUse) e).Finite ∧
      (injurySet (TauCeti.RestrainedSimple.stage TauCeti.LowSimple.diagUse)
        (TauCeti.RestrainedSimple.restraint TauCeti.LowSimple.diagUse) e).ncard ≤ e) ∧
      ∃ (s₀ : ℕ) (o : ℕ → Option ℕ),
        (∀ e < N, ∀ s ≥ s₀,
          TauCeti.RestrainedSimple.restraint TauCeti.LowSimple.diagUse e s = o e ∧
          injuriesAt (TauCeti.RestrainedSimple.stage TauCeti.LowSimple.diagUse)
            (TauCeti.RestrainedSimple.restraint TauCeti.LowSimple.diagUse) e s = ∅) ∧
        (∀ e < N, ∀ s ≥ s₀, ∀ b, o e = some b →
          ∀ x ≤ b, x ∈ TauCeti.RestrainedSimple.stage TauCeti.LowSimple.diagUse s ↔
            x ∈ TauCeti.lowSimpleSet) := by
  have hst : ∀ e < N,
      HasStableRestraint (TauCeti.RestrainedSimple.restraint TauCeti.LowSimple.diagUse) e := by
    intro e _
    obtain ⟨b, hb⟩ := TauCeti.LowSimple.exists_eventually_restraint_eq e
    exact ⟨some b, hb⟩
  have hbudget : ∀ e < N,
      HasStableRestraint (TauCeti.RestrainedSimple.restraint TauCeti.LowSimple.diagUse) e ∧
      (injurySet (TauCeti.RestrainedSimple.stage TauCeti.LowSimple.diagUse)
        (TauCeti.RestrainedSimple.restraint TauCeti.LowSimple.diagUse) e).Finite ∧
      (injurySet (TauCeti.RestrainedSimple.stage TauCeti.LowSimple.diagUse)
        (TauCeti.RestrainedSimple.restraint TauCeti.LowSimple.diagUse) e).ncard ≤ e := by
    intro e he
    have hfb := TauCeti.RestrainedSimple.finite_injurySet_and_ncard_le
      (R := TauCeti.LowSimple.diagUse) e
    exact ⟨hst e he, hfb.1, hfb.2⟩
  obtain ⟨s₀, o, h1, h2⟩ := finiteInjury_stableRestraint_uniformStabilization
    (TauCeti.RestrainedSimple.monotone_stage TauCeti.LowSimple.diagUse)
    (TauCeti.RestrainedSimple.restraint TauCeti.LowSimple.diagUse) N hst
  refine ⟨hbudget, s₀, o, h1, ?_⟩
  simpa only [← TauCeti.lowSimpleSet_eq_stageLimit] using h2

end FiniteInjuryStabilization

/-! ### Section 3: Low-Simple Set Invariants and Turing-Incomparable C.E. Witness -/

section LowSimpleInvariants

/-- Soare's `TauCeti.lowSimpleSet` is simple, low, noncomputable, neither many-one nor one-one
complete, and strictly Turing-below `(∅ : Set ℕ).jump`. -/
theorem lowSimpleSet_strictlyIntermediate_notMComplete :
    TauCeti.lowSimpleSet.Simple ∧
      TauCeti.lowSimpleSet.Low ∧
      ¬ ComputablePred (· ∈ TauCeti.lowSimpleSet) ∧
      ¬ REPred.IsManyOneComplete (· ∈ TauCeti.lowSimpleSet) ∧
      ¬ REPred.IsOneOneComplete (· ∈ TauCeti.lowSimpleSet) ∧
      ¬ TuringReducible (∅ : Set ℕ).jump.oracle TauCeti.lowSimpleSet.oracle :=
  ⟨TauCeti.simple_lowSimpleSet, TauCeti.low_lowSimpleSet,
    TauCeti.simple_lowSimpleSet.not_computablePred,
    TauCeti.simple_lowSimpleSet.not_isManyOneComplete,
    TauCeti.simple_lowSimpleSet.not_isOneOneComplete,
    TauCeti.low_lowSimpleSet.not_jump_empty_turingReducible⟩

/-- **Low Simple Set with Incomparable C.E. Witness**: `TauCeti.lowSimpleSet` is simple, low,
fails to compute `(∅ : Set ℕ).jump`, and there exists a computably enumerable set `B : Set ℕ`
that is Turing-incomparable with `TauCeti.lowSimpleSet` (obtained by Sacks-splitting
`(∅ : Set ℕ).jump` avoiding `TauCeti.lowSimpleSet`). -/
theorem lowSimpleSet_isSimple_incomparableWitness :
    TauCeti.lowSimpleSet.Simple ∧
      TauCeti.lowSimpleSet.Low ∧
      ¬ TuringReducible (∅ : Set ℕ).jump.oracle TauCeti.lowSimpleSet.oracle ∧
      ∃ B : Set ℕ, REPred (· ∈ B) ∧
        ¬ TuringReducible TauCeti.lowSimpleSet.oracle B.oracle ∧
        ¬ TuringReducible B.oracle TauCeti.lowSimpleSet.oracle := by
  have hnot : ¬ TuringReducible (∅ : Set ℕ).jump.oracle TauCeti.lowSimpleSet.oracle :=
    TauCeti.low_lowSimpleSet.not_jump_empty_turingReducible
  refine ⟨TauCeti.simple_lowSimpleSet, TauCeti.low_lowSimpleSet, hnot, ?_⟩
  obtain ⟨A₀, A₁, hA₀, hA₁, -, hunion, hA₀n, hA₁n⟩ :=
    TauCeti.SacksSplitting.exists_split_not_turingReducible
      Set.rePred_jump_empty TauCeti.simple_lowSimpleSet.rePred
      TauCeti.simple_lowSimpleSet.not_computablePred
  by_cases h0 : TuringReducible A₀.oracle TauCeti.lowSimpleSet.oracle
  · by_cases h1 : TuringReducible A₁.oracle TauCeti.lowSimpleSet.oracle
    · have hun : TuringReducible (A₀ ∪ A₁).oracle TauCeti.lowSimpleSet.oracle :=
        Set.union_turingReducible h0 h1
      rw [hunion] at hun
      exact False.elim (hnot hun)
    · exact ⟨A₁, hA₁, hA₁n, h1⟩
  · exact ⟨A₀, hA₀, hA₀n, h0⟩

/-- **Turing-Degree Separation Between Canonical Simple Sets**: both `TauCeti.postSimpleSet` and
`TauCeti.lowSimpleSet` are simple, `TauCeti.lowSimpleSet ≤ᵀ TauCeti.postSimpleSet`, and
`TauCeti.postSimpleSet ≰ᵀ TauCeti.lowSimpleSet`. -/
theorem postSimpleSet_vs_lowSimpleSet_turingSeparation :
    TauCeti.postSimpleSet.Simple ∧
      TauCeti.lowSimpleSet.Simple ∧
      TuringReducible TauCeti.lowSimpleSet.oracle TauCeti.postSimpleSet.oracle ∧
      ¬ TuringReducible TauCeti.postSimpleSet.oracle TauCeti.lowSimpleSet.oracle := by
  have hpost_eq : TuringEquivalent TauCeti.postSimpleSet.oracle (∅ : Set ℕ).jump.oracle :=
    TauCeti.effectivelySimple_postSimpleSet.turingEquivalent_jump_empty
  have hlow_le : TuringReducible TauCeti.lowSimpleSet.oracle TauCeti.postSimpleSet.oracle :=
    TauCeti.low_lowSimpleSet.turingReducible_jump_empty.trans hpost_eq.2
  have hpost_not : ¬ TuringReducible TauCeti.postSimpleSet.oracle TauCeti.lowSimpleSet.oracle :=
    fun h ↦ TauCeti.low_lowSimpleSet.not_jump_empty_turingReducible (hpost_eq.2.trans h)
  exact ⟨TauCeti.simple_postSimpleSet, TauCeti.simple_lowSimpleSet, hlow_le, hpost_not⟩

end LowSimpleInvariants

/-! ### Section 4: Sacks Splitting Stage Invariants and Disjoint C.E. Decomposition -/

section SacksSplittingBridge

/-- **Sacks Splitting Stage Invariants**: for arbitrary stage enumerations `B C : ℕ → Finset ℕ` and
any stage `s : ℕ`:
1. the two half-stages `halfStage B C false s` and `halfStage B C true s` are disjoint,
2. their union is `(Finset.range s).biUnion B`,
3. both half-stages are monotone in `s`, and
4. for `k < 2 * s`, the `k`-th entry of the recorded restraint list equals `agreementRestraint`. -/
theorem sacksSplitting_stage_invariants (B C : ℕ → Finset ℕ) (s : ℕ) :
    Disjoint (TauCeti.SacksSplitting.halfStage B C false s)
      (TauCeti.SacksSplitting.halfStage B C true s) ∧
      TauCeti.SacksSplitting.halfStage B C false s ∪
        TauCeti.SacksSplitting.halfStage B C true s = (Finset.range s).biUnion B ∧
      Monotone (TauCeti.SacksSplitting.halfStage B C false) ∧
      Monotone (TauCeti.SacksSplitting.halfStage B C true) ∧
      ∀ k < 2 * s,
        (TauCeti.SacksSplitting.restraints C (TauCeti.SacksSplitting.stage B C s) s)[k]?.getD 0 =
          TauCeti.SacksSplitting.agreementRestraint C (TauCeti.SacksSplitting.stage B C s) s k :=
  ⟨TauCeti.SacksSplitting.disjoint_halfStage B C s,
    TauCeti.SacksSplitting.halfStage_false_union_halfStage_true B C s,
    TauCeti.SacksSplitting.monotone_halfStage B C false,
    TauCeti.SacksSplitting.monotone_halfStage B C true,
    fun _ hk ↦ TauCeti.SacksSplitting.getD_restraints_of_lt hk⟩

/-- **Sacks Splitting Restraint Stabilization**: under the Sacks-splitting hypotheses (`Monotone C`,
computable stage codes for `B` and `C`, and noncomputable `stageLimit C`), for every requirement
`k : ℕ`, `TauCeti.SacksSplitting.restraint B C` has stable restraint (and eventually bounded
restraint), the injury set in half `k.bodd` is finite, and the recorded restraint list entry
`(restraints C (stage B C s) s)[k]?.getD 0` stabilizes to the same limiting restraint. -/
theorem sacksSplitting_restraints_eventuallyStabilize {B C : ℕ → Finset ℕ}
    (hB : Computable fun s ↦ Finset.equivBitIndices.symm (B s))
    (hCm : Monotone C)
    (hC : Computable fun s ↦ Finset.equivBitIndices.symm (C s))
    (hnc : ¬ ComputablePred (· ∈ stageLimit C)) (k : ℕ) :
    HasStableRestraint (TauCeti.SacksSplitting.restraint B C) k ∧
      HasEventuallyBoundedRestraint (TauCeti.SacksSplitting.restraint B C) k ∧
      (injurySet (TauCeti.SacksSplitting.halfStage B C k.bodd)
        (TauCeti.SacksSplitting.restraint B C) k).Finite ∧
      ∃ b : ℕ, ∀ᶠ s in atTop,
        TauCeti.SacksSplitting.restraint B C k s = some b ∧
        (TauCeti.SacksSplitting.restraints C (TauCeti.SacksSplitting.stage B C s) s)[k]?.getD 0 =
          b := by
  obtain ⟨_, b, hb⟩ :=
    TauCeti.SacksSplitting.exists_eventually_agreementLength_eq_and_agreementRestraint_eq
      hB hCm hC hnc k
  have hr : ∀ᶠ s in atTop, TauCeti.SacksSplitting.restraint B C k s = some b := by
    refine hb.mono fun s hs ↦ ?_
    rw [TauCeti.SacksSplitting.restraint_def, hs.2]
  have hst : HasStableRestraint (TauCeti.SacksSplitting.restraint B C) k := ⟨some b, hr⟩
  have hget : ∀ᶠ s in atTop,
      (TauCeti.SacksSplitting.restraints C (TauCeti.SacksSplitting.stage B C s) s)[k]?.getD 0 =
        b := by
    filter_upwards [eventually_ge_atTop (k + 1), hb] with s hs1 hs2
    have hk : k < 2 * s := by omega
    rw [TauCeti.SacksSplitting.getD_restraints_of_lt hk, hs2.2]
  have hboth : ∀ᶠ s in atTop,
      TauCeti.SacksSplitting.restraint B C k s = some b ∧
      (TauCeti.SacksSplitting.restraints C (TauCeti.SacksSplitting.stage B C s) s)[k]?.getD 0 =
        b := by
    filter_upwards [hr, hget] with s hs1 hs2
    exact ⟨hs1, hs2⟩
  exact ⟨hst, hst.hasEventuallyBoundedRestraint,
    TauCeti.SacksSplitting.finite_injurySet hB hCm hC hnc k, b, hboth⟩

/-- **Sacks Splitting Disjoint C.E. Decomposition**: for any c.e. set `B` and any noncomputable
c.e. set `C`, there exist disjoint c.e. sets `A₀, A₁ : Set ℕ` partitioning `B` (`A₀ ∪ A₁ = B`)
such that `A₀ ≤ᵀ B`, `A₁ ≤ᵀ B`, `A₀.turingJoin A₁ ≡ᵀ B`, and neither `A₀` nor `A₁` computes `C`. -/
theorem sacksSplitting_disjointCeDecomposition {B C : Set ℕ}
    (hB : REPred (· ∈ B)) (hC : REPred (· ∈ C)) (hnc : ¬ ComputablePred (· ∈ C)) :
    ∃ A₀ A₁ : Set ℕ,
      REPred (· ∈ A₀) ∧ REPred (· ∈ A₁) ∧ Disjoint A₀ A₁ ∧ A₀ ∪ A₁ = B ∧
      TuringReducible A₀.oracle B.oracle ∧ TuringReducible A₁.oracle B.oracle ∧
      TuringEquivalent (A₀.turingJoin A₁).oracle B.oracle ∧
      ¬ TuringReducible C.oracle A₀.oracle ∧ ¬ TuringReducible C.oracle A₁.oracle := by
  obtain ⟨A₀, A₁, hA₀, hA₁, hdisj, hunion, hCA₀, hCA₁⟩ :=
    TauCeti.SacksSplitting.exists_split_not_turingReducible hB hC hnc
  have hA₀B : TuringReducible A₀.oracle B.oracle := by
    simpa [hunion] using hdisj.turingReducible_union_left hA₀ hA₁
  have hA₁B : TuringReducible A₁.oracle B.oracle := by
    simpa [hunion] using hdisj.turingReducible_union_right hA₀ hA₁
  have hjoinB : TuringReducible (A₀.turingJoin A₁).oracle B.oracle :=
    Set.oracle_turingJoin_turingReducible_iff.mpr ⟨hA₀B, hA₁B⟩
  have hBjoin : TuringReducible B.oracle (A₀.turingJoin A₁).oracle := by
    rw [← hunion]
    exact Set.union_turingReducible
      (Set.oracle_turingReducible_turingJoin_left A₀ A₁)
      (Set.oracle_turingReducible_turingJoin_right A₀ A₁)
  exact ⟨A₀, A₁, hA₀, hA₁, hdisj, hunion, hA₀B, hA₁B, ⟨hjoinB, hBjoin⟩, hCA₀, hCA₁⟩

/-- **Self-Splitting into Incomparable Halves**: applying `sacksSplitting_disjointCeDecomposition`
with `B = C` for any noncomputable c.e. set `B` yields two disjoint c.e. sets `A₀, A₁` whose
union is `B`, whose Turing join is Turing equivalent to `B`, and which are noncomputable,
Turing-incomparable, and strictly Turing-below `B`. -/
theorem sacksSplitting_self_incomparable {B : Set ℕ}
    (hB : REPred (· ∈ B)) (hnc : ¬ ComputablePred (· ∈ B)) :
    ∃ A₀ A₁ : Set ℕ,
      REPred (· ∈ A₀) ∧ REPred (· ∈ A₁) ∧ Disjoint A₀ A₁ ∧ A₀ ∪ A₁ = B ∧
      TuringEquivalent (A₀.turingJoin A₁).oracle B.oracle ∧
      ¬ ComputablePred (· ∈ A₀) ∧ ¬ ComputablePred (· ∈ A₁) ∧
      ¬ TuringReducible A₀.oracle A₁.oracle ∧ ¬ TuringReducible A₁.oracle A₀.oracle ∧
      TuringReducible A₀.oracle B.oracle ∧ ¬ TuringReducible B.oracle A₀.oracle ∧
      TuringReducible A₁.oracle B.oracle ∧ ¬ TuringReducible B.oracle A₁.oracle := by
  obtain ⟨A₀, A₁, hA₀, hA₁, hdisj, hunion, hA₀B, hA₁B, hjoinB, hBA₀, hBA₁⟩ :=
    sacksSplitting_disjointCeDecomposition hB hB hnc
  have h01 : ¬ TuringReducible A₀.oracle A₁.oracle := by
    intro hred
    have hun : TuringReducible (A₀ ∪ A₁).oracle A₁.oracle :=
      Set.union_turingReducible hred (TuringReducible.refl _)
    rw [hunion] at hun
    exact hBA₁ hun
  have h10 : ¬ TuringReducible A₁.oracle A₀.oracle := by
    intro hred
    have hun : TuringReducible (A₀ ∪ A₁).oracle A₀.oracle :=
      Set.union_turingReducible (TuringReducible.refl _) hred
    rw [hunion] at hun
    exact hBA₀ hun
  have hnc0 : ¬ ComputablePred (· ∈ A₀) := fun hc ↦
    h01 (((Set.turingReducible_empty_iff A₀).mpr hc).trans (Set.empty_turingReducible _))
  have hnc1 : ¬ ComputablePred (· ∈ A₁) := fun hc ↦
    h10 (((Set.turingReducible_empty_iff A₁).mpr hc).trans (Set.empty_turingReducible _))
  exact ⟨A₀, A₁, hA₀, hA₁, hdisj, hunion, hjoinB, hnc0, hnc1, h01, h10, hA₀B, hBA₀, hA₁B, hBA₁⟩

end SacksSplittingBridge

/-! ### Section 5: Concrete Non-Vacuity & Sharpness Witnesses -/

section ConcreteWitnesses

/-- Positive witness: a constant restraint function satisfies both `HasStableRestraint` and
`HasEventuallyBoundedRestraint`. -/
theorem constant_restraint_stable_and_bounded (c e : ℕ) :
    HasStableRestraint (fun _ _ ↦ some c) e ∧
      HasEventuallyBoundedRestraint (fun _ _ ↦ some c) e :=
  let h : HasStableRestraint (fun _ _ ↦ some c) e := ⟨some c, Eventually.of_forall fun _ ↦ rfl⟩
  ⟨h, h.hasEventuallyBoundedRestraint⟩

/-- Negative separation witness: the oscillating restraint `fun _ s ↦ some (s % 2)` has
eventually bounded restraint (bounded by `1`) at every `e`, yet does not have stable restraint. -/
theorem oscillating_restraint_bounded_not_stable (e : ℕ) :
    HasEventuallyBoundedRestraint (fun _ s ↦ some (s % 2)) e ∧
      ¬ HasStableRestraint (fun _ s ↦ some (s % 2)) e := by
  have hbdd : HasEventuallyBoundedRestraint (fun _ s ↦ some (s % 2)) e := by
    refine ⟨1, Eventually.of_forall fun s b hb ↦ ?_⟩
    cases hb
    exact Nat.le_of_lt_succ (Nat.mod_lt s (by decide))
  refine ⟨hbdd, fun ⟨o, ho⟩ ↦ ?_⟩
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ho
  have heven : some ((2 * s₀) % 2) = o := hs₀ (2 * s₀) (by omega)
  have hodd : some ((2 * s₀ + 1) % 2) = o := hs₀ (2 * s₀ + 1) (by omega)
  have heq : (2 * s₀) % 2 = (2 * s₀ + 1) % 2 := Option.some.inj (heven.trans hodd.symm)
  omega

/-- Negative witness: the unbounded restraint `fun _ s ↦ some s` fails both
`HasEventuallyBoundedRestraint` and `HasStableRestraint`. -/
theorem unbounded_restraint_not_bounded_not_stable (e : ℕ) :
    ¬ HasEventuallyBoundedRestraint (fun _ s ↦ some s) e ∧
      ¬ HasStableRestraint (fun _ s ↦ some s) e := by
  have hnot : ¬ HasEventuallyBoundedRestraint (fun _ s ↦ some s) e := by
    rintro ⟨R, hR⟩
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 hR
    have hle : max s₀ (R + 1) ≤ R := hs₀ (max s₀ (R + 1)) (le_max_left _ _) _ rfl
    omega
  exact ⟨hnot, fun hs ↦ hnot hs.hasEventuallyBoundedRestraint⟩

/-- Concrete Sacks-splitting witness applied to `(∅ : Set ℕ).jump`: produces two disjoint
Turing-incomparable c.e. sets `A₀, A₁` strictly between `∅` and `(∅ : Set ℕ).jump` whose union is
`(∅ : Set ℕ).jump`. -/
private theorem haltingSet_sacksSplitting_witness :
    ∃ A₀ A₁ : Set ℕ,
      REPred (· ∈ A₀) ∧ REPred (· ∈ A₁) ∧ Disjoint A₀ A₁ ∧
      A₀ ∪ A₁ = (∅ : Set ℕ).jump ∧
      TuringEquivalent (A₀.turingJoin A₁).oracle (∅ : Set ℕ).jump.oracle ∧
      ¬ ComputablePred (· ∈ A₀) ∧ ¬ ComputablePred (· ∈ A₁) ∧
      ¬ TuringReducible A₀.oracle A₁.oracle ∧ ¬ TuringReducible A₁.oracle A₀.oracle ∧
      TuringReducible A₀.oracle (∅ : Set ℕ).jump.oracle ∧
      ¬ TuringReducible (∅ : Set ℕ).jump.oracle A₀.oracle ∧
      TuringReducible A₁.oracle (∅ : Set ℕ).jump.oracle ∧
      ¬ TuringReducible (∅ : Set ℕ).jump.oracle A₁.oracle :=
  sacksSplitting_self_incomparable Set.rePred_jump_empty Set.not_computablePred_jump_empty

end ConcreteWitnesses

end PaperLib.Computability.TuringDegree
