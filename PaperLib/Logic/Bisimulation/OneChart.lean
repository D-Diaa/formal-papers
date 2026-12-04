module

public import PaperLib.Logic.Bisimulation.Defs
public import Mathlib.Logic.Relation

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic

/-!
# Rooted 1-Charts, Weak Guardedness, and 1-Bisimilarity

This module develops finite rooted transition systems with empty-step (`1`) transitions,
called *1-charts* (`PaperLib.Bisimulation.OneChart`), together with weak guardedness, induced
transitions, ($1$-)bisimilarity (`PaperLib.Bisimulation.OneChart.IsOneBisimulation`,
`PaperLib.Bisimulation.OneChart.OneBisimilar`), functional $1$-bisimulations, induced $1$-free
charts, and factor (quotient) charts:

- **1-Charts and weak guardedness (`PaperLib.Bisimulation.OneChart`,
  `PaperLib.Bisimulation.OneChart.IsWeaklyGuarded`,
  `PaperLib.Bisimulation.OneChart.IsOneFree`)**:
  finite vertex types `V : Type u` with distinguished `start : V`, transition relation
  `trans : V → Option A → V → Prop` distinguishing empty steps (`none`) from proper actions
  (`some a`), immediate termination `terminates : V → Prop`, and finiteness of transitions;
  characterization of weak guardedness as well-foundedness of reverse $1$-steps
  (`PaperLib.Bisimulation.OneChart.isWeaklyGuarded_iff_wf`).
- **Induced transitions and ($1$-)bisimilarity (`PaperLib.Bisimulation.OneChart.InducedTrans`,
  `PaperLib.Bisimulation.OneChart.InducedTerminates`,
  `PaperLib.Bisimulation.OneChart.IsOneBisimulation`,
  `PaperLib.Bisimulation.OneChart.OneBisimilar`,
  `PaperLib.Bisimulation.OneChart.FunOneBisimilar`)**:
  equivalence properties across distinct vertex universes, specialization to $1$-free charts,
  and bridge (`PaperLib.Bisimulation.OneChart.isOneBisimulation_self_iff_isStrongBisimulation`)
  to `SetRel.IsStrongBisimulation`.
- **Induced charts and factor charts (`PaperLib.Bisimulation.OneChart.inducedChart`,
  `PaperLib.Bisimulation.OneChart.factorChart`)**: construction of the $1$-free induced chart
  preserving functional $1$-bisimilarity in both directions, and quotient charts with
  functional bisimilarity under bisimulation congruences
  (`PaperLib.Bisimulation.OneChart.factorChart_funOneBisimilar`).

## Main definitions

- `PaperLib.Bisimulation.OneChart`, `PaperLib.Bisimulation.OneChart.oneStep`,
  `PaperLib.Bisimulation.OneChart.properStep`:
  finite rooted $1$-charts and single-step predicates.
- `PaperLib.Bisimulation.OneChart.IsWeaklyGuarded`, `PaperLib.Bisimulation.OneChart.IsOneFree`,
  `PaperLib.Bisimulation.OneChart.HasInfinitePath`,
  `PaperLib.Bisimulation.OneChart.NoInfinitePath`: path, termination, and guardedness properties.
- `PaperLib.Bisimulation.OneChart.InducedTrans`,
  `PaperLib.Bisimulation.OneChart.InducedTerminates`,
  `PaperLib.Bisimulation.OneChart.IsOneBisimulation`,
  `PaperLib.Bisimulation.OneChart.OneBisimilar`,
  `PaperLib.Bisimulation.OneChart.IsFunOneBisimulation`,
  `PaperLib.Bisimulation.OneChart.FunOneBisimilar`:
  induced behavior and bisimilarity relations.
- `PaperLib.Bisimulation.OneChart.inducedActionLTS`:
  encoding of induced transitions and termination as an `Option A`-labelled transition system.
- `PaperLib.Bisimulation.OneChart.inducedChart`, `PaperLib.Bisimulation.OneChart.factorChart`:
  induced $1$-free chart and quotient chart constructions.

## Main results

- `PaperLib.Bisimulation.OneChart.isWeaklyGuarded_iff_wf`,
  `PaperLib.Bisimulation.OneChart.IsOneFree.isWeaklyGuarded`,
  `PaperLib.Bisimulation.OneChart.NoInfinitePath.isWeaklyGuarded`:
  characterizations and sufficient conditions for weak guardedness.
- `PaperLib.Bisimulation.OneChart.IsOneFree.inducedTrans_iff`,
  `PaperLib.Bisimulation.OneChart.IsOneFree.inducedTerminates_iff`,
  `PaperLib.Bisimulation.OneChart.IsOneBisimulation.of_isOneFree`:
  simplification of induced behavior and $1$-bisimulation on $1$-free charts.
- `PaperLib.Bisimulation.OneChart.OneBisimilar.refl`,
  `PaperLib.Bisimulation.OneChart.OneBisimilar.symm`,
  `PaperLib.Bisimulation.OneChart.OneBisimilar.trans`,
  `PaperLib.Bisimulation.OneChart.FunOneBisimilar.oneBisimilar`:
  equivalence properties and functional $1$-bisimilarity.
- `PaperLib.Bisimulation.OneChart.isOneBisimulation_self_iff_isStrongBisimulation`:
  correspondence with `SetRel.IsStrongBisimulation` on `inducedActionLTS`.
- `PaperLib.Bisimulation.OneChart.inducedChart_funOneBisimilar`,
  `PaperLib.Bisimulation.OneChart.funOneBisimilar_inducedChart`,
  `PaperLib.Bisimulation.OneChart.factorChart_funOneBisimilar`:
  bisimilarity preservation for induced and quotient charts.

## References

- C. Grabmayer (2021), *CALCO 2021*, LIPIcs, DOI `10.4230/lipics.calco.2021.16`.
- C. Grabmayer and W. Fokkink (2020), `arXiv:2004.12740`.
- R. Milner (1989), *Communication and Concurrency*, Prentice Hall, ISBN `978-0-13-115007-2`.
-/

public section

namespace PaperLib

namespace Bisimulation

universe u v w z

/-- A finite rooted $1$-chart over vertex type `V` and proper action type `A`.
Transitions labeled by `none` represent empty ($1$-)steps and transitions labeled by `some a`
represent proper action steps. -/
structure OneChart (V : Type u) (A : Type v) where
  /-- The distinguished start vertex of the $1$-chart. -/
  start : V
  /-- Set of transitions `(u, α, v)`: `none` is the silent $1$-step and `some a` is action `a`. -/
  transSet : Set (V × Option A × V)
  /-- Set of vertices permitting immediate termination. -/
  terminatesSet : Set V
  /-- Finiteness of the vertex set. -/
  finiteVerts : Finite V
  /-- Finiteness of the transition set. -/
  finiteTrans : Finite { t : V × Option A × V // (t.1, t.2.1, t.2.2) ∈ transSet }

namespace OneChart

section Basic

variable {V : Type u} {A : Type v} (C : OneChart V A)

/-- Transition relation `u →_α v` in `C`, given by `(u, α, v) ∈ C.transSet`. -/
abbrev trans (u : V) (α : Option A) (v : V) : Prop :=
  (u, α, v) ∈ C.transSet

/-- Immediate termination predicate `u↓` in `C`, given by `u ∈ C.terminatesSet`. -/
abbrev terminates (u : V) : Prop :=
  u ∈ C.terminatesSet

/-- An empty ($1$-)transition step `u →_1 v` in `C`. -/
@[expose]
def oneStep (u v : V) : Prop :=
  C.trans u none v

/-- A proper action transition step `u →_a v` in `C`. -/
@[expose]
def properStep (a : A) (u v : V) : Prop :=
  C.trans u (some a) v

@[simp, grind =]
lemma oneStep_iff {u v : V} : C.oneStep u v ↔ C.trans u none v := Iff.rfl

@[simp, grind =]
lemma properStep_iff {a : A} {u v : V} : C.properStep a u v ↔ C.trans u (some a) v := Iff.rfl

/-- A $1$-chart is *weakly guarded* if it contains no nonempty cycle of $1$-transitions. -/
@[expose]
def IsWeaklyGuarded : Prop :=
  ∀ v : V, ¬ Relation.TransGen C.oneStep v v

/-- Definitional expansion of `PaperLib.Bisimulation.OneChart.IsWeaklyGuarded`. -/
lemma isWeaklyGuarded_def :
    C.IsWeaklyGuarded = ∀ v : V, ¬ Relation.TransGen C.oneStep v v := rfl

/-- Unfolding characterization of `PaperLib.Bisimulation.OneChart.IsWeaklyGuarded`. -/
@[grind =]
theorem isWeaklyGuarded_iff :
    C.IsWeaklyGuarded ↔ ∀ v : V, ¬ Relation.TransGen C.oneStep v v := Iff.rfl

/-- A $1$-chart is *$1$-free* (a *chart*) if it has no $1$-transitions. -/
@[expose]
def IsOneFree : Prop :=
  ∀ u v : V, ¬ C.oneStep u v

/-- Definitional expansion of `PaperLib.Bisimulation.OneChart.IsOneFree`. -/
lemma isOneFree_def : C.IsOneFree = ∀ u v : V, ¬ C.oneStep u v := rfl

/-- Unfolding characterization of `PaperLib.Bisimulation.OneChart.IsOneFree`. -/
@[grind =]
theorem isOneFree_iff : C.IsOneFree ↔ ∀ u v : V, ¬ C.oneStep u v := Iff.rfl

/-- `C` has an infinite transition path starting at some vertex. -/
@[expose]
def HasInfinitePath : Prop :=
  ∃ f : ℕ → V, ∀ n : ℕ, ∃ α : Option A, C.trans (f n) α (f (n + 1))

/-- Definitional expansion of `PaperLib.Bisimulation.OneChart.HasInfinitePath`. -/
lemma hasInfinitePath_def :
    C.HasInfinitePath =
      ∃ f : ℕ → V, ∀ n : ℕ, ∃ α : Option A, C.trans (f n) α (f (n + 1)) := rfl

/-- `C` permits no infinite transition paths. -/
@[expose]
def NoInfinitePath : Prop :=
  ¬ C.HasInfinitePath

/-- Definitional expansion of `PaperLib.Bisimulation.OneChart.NoInfinitePath`. -/
lemma noInfinitePath_def : C.NoInfinitePath = ¬ C.HasInfinitePath := rfl

/-- Unfolding characterization of `PaperLib.Bisimulation.OneChart.NoInfinitePath`. -/
theorem noInfinitePath_iff :
    C.NoInfinitePath ↔ ∀ f : ℕ → V, ∃ n : ℕ, ∀ α : Option A, ¬ C.trans (f n) α (f (n + 1)) := by
  simp [noInfinitePath_def, hasInfinitePath_def]

private lemma transGen_head_decomp {X : Type*} {r : X → X → Prop} {a b : X}
    (h : Relation.TransGen r a b) : ∃ c : X, r a c ∧ Relation.ReflTransGen r c b := by
  induction h with
  | single h1 => exact ⟨_, h1, Relation.ReflTransGen.refl⟩
  | tail _ hlast ih =>
    obtain ⟨c, hac, hcb⟩ := ih
    exact ⟨c, hac, Relation.ReflTransGen.tail hcb hlast⟩

private lemma transGen_of_seq {X : Type*} {r : X → X → Prop} (f : ℕ → X)
    (hf : ∀ n, r (f n) (f (n + 1))) : ∀ a k, Relation.TransGen r (f a) (f (a + k + 1)) := by
  intro a k
  induction k with
  | zero => exact Relation.TransGen.single (hf a)
  | succ k ih => exact Relation.TransGen.tail ih (hf (a + k + 1))

/-- Any self-looping transitive cycle in a binary relation produces an infinite path starting
at the witnessing vertex. -/
theorem exists_infinite_of_transGen_self {X : Type*} {r : X → X → Prop} {x : X}
    (hx : Relation.TransGen r x x) :
    ∃ f : ℕ → X, f 0 = x ∧ ∀ n : ℕ, r (f n) (f (n + 1)) := by
  classical
  have hstep :
      ∀ y : X, Relation.TransGen r y x → ∃ y' : X, r y y' ∧ Relation.TransGen r y' x := by
    intro y hy
    obtain ⟨y', hyy', hyx⟩ := transGen_head_decomp hy
    refine ⟨y', hyy', ?_⟩
    cases Relation.ReflTransGen.cases_head hyx with
    | inl hEq => simpa [hEq] using hx
    | inr htail =>
      obtain ⟨z, hyz, hzx⟩ := htail
      exact Relation.TransGen.head' hyz hzx
  let step : { y : X // Relation.TransGen r y x } → { y : X // Relation.TransGen r y x } :=
    fun y ↦ ⟨(hstep y.1 y.2).choose, (hstep y.1 y.2).choose_spec.2⟩
  let seq : ℕ → { y : X // Relation.TransGen r y x } :=
    Nat.rec ⟨x, hx⟩ (fun _ cur ↦ step cur)
  refine ⟨fun n ↦ (seq n).1, rfl, fun n ↦ ?_⟩
  exact (hstep (seq n).1 (seq n).2).choose_spec.1

/-- On a finite vertex set, acyclicity (`∀ x, ¬ TransGen r x x`) is equivalent to
well-foundedness of the converse relation `fun y x ↦ r x y`. -/
theorem forall_not_transGen_iff_wf {X : Type*} [Finite X] (r : X → X → Prop) :
    (∀ x : X, ¬ Relation.TransGen r x x) ↔ WellFounded (fun y x ↦ r x y) := by
  constructor
  · intro hNoCyc
    refine ⟨fun x ↦ ?_⟩
    by_contra hNotAcc
    classical
    have hstep : ∀ y : X, ¬ Acc (fun b a ↦ r a b) y →
        ∃ z : X, r y z ∧ ¬ Acc (fun b a ↦ r a b) z := by
      intro y hy
      by_contra hAll
      push Not at hAll
      exact hy ⟨_, fun z hrz ↦ hAll z hrz⟩
    let step : { y : X // ¬ Acc (fun b a ↦ r a b) y } →
        { y : X // ¬ Acc (fun b a ↦ r a b) y } :=
      fun y ↦ ⟨(hstep y.1 y.2).choose, (hstep y.1 y.2).choose_spec.2⟩
    let seq : ℕ → { y : X // ¬ Acc (fun b a ↦ r a b) y } :=
      Nat.rec ⟨x, hNotAcc⟩ (fun _ cur ↦ step cur)
    have hseq : ∀ n, r (seq n).1 (seq (n + 1)).1 :=
      fun n ↦ (hstep (seq n).1 (seq n).2).choose_spec.1
    obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n ↦ (seq n).1)
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hk : i + (j - i - 1) + 1 = j := by omega
      have hcyc := transGen_of_seq (fun n ↦ (seq n).1) hseq i (j - i - 1)
      rw [hk, heq] at hcyc
      exact hNoCyc (seq j).1 hcyc
    · have hk : j + (i - j - 1) + 1 = i := by omega
      have hcyc := transGen_of_seq (fun n ↦ (seq n).1) hseq j (i - j - 1)
      rw [hk, ← heq] at hcyc
      exact hNoCyc (seq i).1 hcyc
  · intro hwf x hx
    obtain ⟨f, _, hf⟩ := exists_infinite_of_transGen_self hx
    let S : Set X := { y | ∃ n, f n = y }
    have hne : S.Nonempty := ⟨f 0, 0, rfl⟩
    obtain ⟨m, ⟨n, rfl⟩, hmin⟩ := hwf.has_min S hne
    exact hmin (f (n + 1)) ⟨n + 1, rfl⟩ (hf n)

/-- A $1$-chart is weakly guarded if and only if the converse of its $1$-step relation is
well-founded. -/
theorem isWeaklyGuarded_iff_wf :
    C.IsWeaklyGuarded ↔ WellFounded (fun v u ↦ C.oneStep u v) := by
  have := C.finiteVerts
  exact forall_not_transGen_iff_wf C.oneStep

/-- Every $1$-free chart is weakly guarded. -/
theorem IsOneFree.isWeaklyGuarded {C : OneChart V A} (h : C.IsOneFree) : C.IsWeaklyGuarded := by
  intro v hv
  cases hv with
  | single h1 => exact h v v h1
  | tail _ h1 => exact h _ v h1

/-- Every $1$-chart without infinite paths is weakly guarded. -/
theorem NoInfinitePath.isWeaklyGuarded {C : OneChart V A} (h : C.NoInfinitePath) :
    C.IsWeaklyGuarded := by
  intro v hv
  obtain ⟨f, _, hf⟩ := exists_infinite_of_transGen_self hv
  exact h ⟨f, fun n ↦ ⟨none, hf n⟩⟩

/-- Induced proper transition `u ⇒_1 · →_a v` consisting of zero or more $1$-steps followed by
a proper `a`-step. -/
@[expose]
def InducedTrans (a : A) (u v : V) : Prop :=
  ∃ m : V, Relation.ReflTransGen C.oneStep u m ∧ C.properStep a m v

/-- Definitional expansion of `PaperLib.Bisimulation.OneChart.InducedTrans`. -/
lemma inducedTrans_def (a : A) (u v : V) :
    C.InducedTrans a u v =
      ∃ m : V, Relation.ReflTransGen C.oneStep u m ∧ C.properStep a m v := rfl

/-- Unfolding characterization of `PaperLib.Bisimulation.OneChart.InducedTrans`. -/
@[grind =]
theorem inducedTrans_iff {a : A} {u v : V} :
    C.InducedTrans a u v ↔
      ∃ m : V, Relation.ReflTransGen C.oneStep u m ∧ C.properStep a m v := Iff.rfl

/-- Every proper step is an induced transition. -/
theorem InducedTrans.of_properStep {C : OneChart V A} {a : A} {u v : V}
    (h : C.properStep a u v) : C.InducedTrans a u v :=
  ⟨u, Relation.ReflTransGen.refl, h⟩

/-- On a $1$-free chart, induced transitions coincide with proper transitions. -/
theorem IsOneFree.inducedTrans_iff {C : OneChart V A} (hfree : C.IsOneFree)
    {a : A} {u v : V} : C.InducedTrans a u v ↔ C.properStep a u v := by
  refine ⟨?_, InducedTrans.of_properStep⟩
  rintro ⟨m, hum, hmv⟩
  cases Relation.ReflTransGen.cases_head hum with
  | inl hEq => simpa [hEq] using hmv
  | inr hstep =>
    obtain ⟨w, huw, _⟩ := hstep
    exact (hfree u w huw).elim

/-- Induced termination `u ⇒_1↓` consisting of zero or more $1$-steps to an immediately
terminating vertex. -/
@[expose]
def InducedTerminates (u : V) : Prop :=
  ∃ m : V, Relation.ReflTransGen C.oneStep u m ∧ C.terminates m

/-- Definitional expansion of `PaperLib.Bisimulation.OneChart.InducedTerminates`. -/
lemma inducedTerminates_def (u : V) :
    C.InducedTerminates u =
      ∃ m : V, Relation.ReflTransGen C.oneStep u m ∧ C.terminates m := rfl

/-- Unfolding characterization of `PaperLib.Bisimulation.OneChart.InducedTerminates`. -/
@[grind =]
theorem inducedTerminates_iff {u : V} :
    C.InducedTerminates u ↔
      ∃ m : V, Relation.ReflTransGen C.oneStep u m ∧ C.terminates m := Iff.rfl

/-- Every immediately terminating vertex induces termination. -/
theorem InducedTerminates.of_terminates {C : OneChart V A} {u : V}
    (h : C.terminates u) : C.InducedTerminates u :=
  ⟨u, Relation.ReflTransGen.refl, h⟩

/-- On a $1$-free chart, induced termination coincides with immediate termination. -/
theorem IsOneFree.inducedTerminates_iff {C : OneChart V A} (hfree : C.IsOneFree) {u : V} :
    C.InducedTerminates u ↔ C.terminates u := by
  refine ⟨?_, InducedTerminates.of_terminates⟩
  rintro ⟨m, hum, hm⟩
  cases Relation.ReflTransGen.cases_head hum with
  | inl hEq => simpa [hEq] using hm
  | inr hstep =>
    obtain ⟨w, huw, _⟩ := hstep
    exact (hfree u w huw).elim

end Basic

section Bisimulation

/-- A binary relation `R : V₁ → V₂ → Prop` is a *$1$-bisimulation* between `C₁` and `C₂` if it
relates their start vertices and satisfies the forth, back, and termination conditions on
induced transitions and induced termination. -/
@[expose]
def IsOneBisimulation {V₁ : Type u} {V₂ : Type w} {A : Type v}
    (C₁ : OneChart V₁ A) (C₂ : OneChart V₂ A) (R : V₁ → V₂ → Prop) : Prop :=
  R C₁.start C₂.start ∧
    ∀ v₁ v₂, R v₁ v₂ →
      (∀ v₁' a, C₁.InducedTrans a v₁ v₁' → ∃ v₂', C₂.InducedTrans a v₂ v₂' ∧ R v₁' v₂') ∧
      (∀ v₂' a, C₂.InducedTrans a v₂ v₂' → ∃ v₁', C₁.InducedTrans a v₁ v₁' ∧ R v₁' v₂') ∧
      (C₁.InducedTerminates v₁ ↔ C₂.InducedTerminates v₂)

/-- Definitional expansion of `PaperLib.Bisimulation.OneChart.IsOneBisimulation`. -/
lemma isOneBisimulation_def {V₁ : Type u} {V₂ : Type w} {A : Type v}
    (C₁ : OneChart V₁ A) (C₂ : OneChart V₂ A) (R : V₁ → V₂ → Prop) :
    IsOneBisimulation C₁ C₂ R =
      (R C₁.start C₂.start ∧
        ∀ v₁ v₂, R v₁ v₂ →
          (∀ v₁' a, C₁.InducedTrans a v₁ v₁' → ∃ v₂', C₂.InducedTrans a v₂ v₂' ∧ R v₁' v₂') ∧
          (∀ v₂' a, C₂.InducedTrans a v₂ v₂' → ∃ v₁', C₁.InducedTrans a v₁ v₁' ∧ R v₁' v₂') ∧
          (C₁.InducedTerminates v₁ ↔ C₂.InducedTerminates v₂)) := rfl

/-- Unfolding characterization of `PaperLib.Bisimulation.OneChart.IsOneBisimulation`. -/
@[grind =]
theorem isOneBisimulation_iff {V₁ : Type u} {V₂ : Type w} {A : Type v}
    {C₁ : OneChart V₁ A} {C₂ : OneChart V₂ A} {R : V₁ → V₂ → Prop} :
    IsOneBisimulation C₁ C₂ R ↔
      R C₁.start C₂.start ∧
        ∀ v₁ v₂, R v₁ v₂ →
          (∀ v₁' a, C₁.InducedTrans a v₁ v₁' → ∃ v₂', C₂.InducedTrans a v₂ v₂' ∧ R v₁' v₂') ∧
          (∀ v₂' a, C₂.InducedTrans a v₂ v₂' → ∃ v₁', C₁.InducedTrans a v₁ v₁' ∧ R v₁' v₂') ∧
          (C₁.InducedTerminates v₁ ↔ C₂.InducedTerminates v₂) := Iff.rfl

/-- The diagonal equality relation is a $1$-bisimulation from any $1$-chart to itself. -/
theorem isOneBisimulation_id {V : Type u} {A : Type v} (C : OneChart V A) :
    IsOneBisimulation C C Eq := by
  refine ⟨rfl, ?_⟩
  rintro v₁ v₂ rfl
  exact ⟨fun v₁' a h ↦ ⟨v₁', h, rfl⟩, fun v₂' a h ↦ ⟨v₂', h, rfl⟩, Iff.rfl⟩

/-- Symmetry of $1$-bisimulations. -/
theorem IsOneBisimulation.symm {V₁ : Type u} {V₂ : Type w} {A : Type v}
    {C₁ : OneChart V₁ A} {C₂ : OneChart V₂ A} {R : V₁ → V₂ → Prop}
    (hR : IsOneBisimulation C₁ C₂ R) :
    IsOneBisimulation C₂ C₁ (fun v₂ v₁ ↦ R v₁ v₂) := by
  refine ⟨hR.1, fun v₂ v₁ h ↦ ?_⟩
  obtain ⟨hf, hb, ht⟩ := hR.2 v₁ v₂ h
  exact ⟨hb, hf, ht.symm⟩

/-- Relational composition of $1$-bisimulations is a $1$-bisimulation. -/
theorem IsOneBisimulation.comp {V₁ : Type u} {V₂ : Type w} {V₃ : Type z} {A : Type v}
    {C₁ : OneChart V₁ A} {C₂ : OneChart V₂ A} {C₃ : OneChart V₃ A}
    {R₁ : V₁ → V₂ → Prop} {R₂ : V₂ → V₃ → Prop}
    (h₁ : IsOneBisimulation C₁ C₂ R₁) (h₂ : IsOneBisimulation C₂ C₃ R₂) :
    IsOneBisimulation C₁ C₃ (fun v₁ v₃ ↦ ∃ v₂, R₁ v₁ v₂ ∧ R₂ v₂ v₃) := by
  refine ⟨⟨C₂.start, h₁.1, h₂.1⟩, ?_⟩
  rintro v₁ v₃ ⟨v₂, hr₁, hr₂⟩
  obtain ⟨hf₁, hb₁, ht₁⟩ := h₁.2 v₁ v₂ hr₁
  obtain ⟨hf₂, hb₂, ht₂⟩ := h₂.2 v₂ v₃ hr₂
  refine ⟨?_, ?_, ht₁.trans ht₂⟩
  · intro v₁' a hstep
    obtain ⟨v₂', hv₂', hr₁'⟩ := hf₁ v₁' a hstep
    obtain ⟨v₃', hv₃', hr₂'⟩ := hf₂ v₂' a hv₂'
    exact ⟨v₃', hv₃', v₂', hr₁', hr₂'⟩
  · intro v₃' a hstep
    obtain ⟨v₂', hv₂', hr₂'⟩ := hb₂ v₃' a hstep
    obtain ⟨v₁', hv₁', hr₁'⟩ := hb₁ v₂' a hv₂'
    exact ⟨v₁', hv₁', v₂', hr₁', hr₂'⟩

/-- For $1$-free charts, $1$-bisimulation reduces to standard bisimulation on proper
transitions and immediate termination. -/
theorem IsOneBisimulation.of_isOneFree {V₁ : Type u} {V₂ : Type w} {A : Type v}
    {C₁ : OneChart V₁ A} {C₂ : OneChart V₂ A}
    (hfree₁ : C₁.IsOneFree) (hfree₂ : C₂.IsOneFree) {R : V₁ → V₂ → Prop} :
    IsOneBisimulation C₁ C₂ R ↔
      R C₁.start C₂.start ∧
        ∀ v₁ v₂, R v₁ v₂ →
          (∀ v₁' a, C₁.properStep a v₁ v₁' → ∃ v₂', C₂.properStep a v₂ v₂' ∧ R v₁' v₂') ∧
          (∀ v₂' a, C₂.properStep a v₂ v₂' → ∃ v₁', C₁.properStep a v₁ v₁' ∧ R v₁' v₂') ∧
          (C₁.terminates v₁ ↔ C₂.terminates v₂) := by
  simp only [isOneBisimulation_def, hfree₁.inducedTrans_iff, hfree₂.inducedTrans_iff,
    hfree₁.inducedTerminates_iff, hfree₂.inducedTerminates_iff]

/-- Two $1$-charts `C₁` and `C₂` are *$1$-bisimilar* if there exists a $1$-bisimulation
between them. -/
@[expose]
def OneBisimilar {V₁ : Type u} {V₂ : Type w} {A : Type v}
    (C₁ : OneChart V₁ A) (C₂ : OneChart V₂ A) : Prop :=
  ∃ R : V₁ → V₂ → Prop, IsOneBisimulation C₁ C₂ R

/-- Definitional expansion of `PaperLib.Bisimulation.OneChart.OneBisimilar`. -/
lemma oneBisimilar_def {V₁ : Type u} {V₂ : Type w} {A : Type v}
    (C₁ : OneChart V₁ A) (C₂ : OneChart V₂ A) :
    OneBisimilar C₁ C₂ = ∃ R : V₁ → V₂ → Prop, IsOneBisimulation C₁ C₂ R := rfl

/-- Unfolding characterization of `PaperLib.Bisimulation.OneChart.OneBisimilar`. -/
@[grind =]
theorem oneBisimilar_iff {V₁ : Type u} {V₂ : Type w} {A : Type v}
    {C₁ : OneChart V₁ A} {C₂ : OneChart V₂ A} :
    OneBisimilar C₁ C₂ ↔ ∃ R : V₁ → V₂ → Prop, IsOneBisimulation C₁ C₂ R := Iff.rfl

/-- Reflexivity of $1$-bisimilarity. -/
theorem OneBisimilar.refl {V : Type u} {A : Type v} (C : OneChart V A) : OneBisimilar C C :=
  ⟨Eq, isOneBisimulation_id C⟩

/-- Symmetry of $1$-bisimilarity. -/
theorem OneBisimilar.symm {V₁ : Type u} {V₂ : Type w} {A : Type v}
    {C₁ : OneChart V₁ A} {C₂ : OneChart V₂ A} (h : OneBisimilar C₁ C₂) :
    OneBisimilar C₂ C₁ :=
  let ⟨R, hR⟩ := h
  ⟨fun v₂ v₁ ↦ R v₁ v₂, hR.symm⟩

/-- Transitivity of $1$-bisimilarity. -/
theorem OneBisimilar.trans {V₁ : Type u} {V₂ : Type w} {V₃ : Type z} {A : Type v}
    {C₁ : OneChart V₁ A} {C₂ : OneChart V₂ A} {C₃ : OneChart V₃ A}
    (h₁ : OneBisimilar C₁ C₂) (h₂ : OneBisimilar C₂ C₃) :
    OneBisimilar C₁ C₃ :=
  let ⟨_, hR₁⟩ := h₁
  let ⟨_, hR₂⟩ := h₂
  ⟨_, hR₁.comp hR₂⟩

/-- A function `φ : V₁ → V₂` is a *functional $1$-bisimulation* from `C₁` to `C₂` if its graph
`fun v₁ v₂ ↦ φ v₁ = v₂` is a $1$-bisimulation between `C₁` and `C₂`. -/
@[expose]
def IsFunOneBisimulation {V₁ : Type u} {V₂ : Type w} {A : Type v}
    (C₁ : OneChart V₁ A) (C₂ : OneChart V₂ A) (φ : V₁ → V₂) : Prop :=
  IsOneBisimulation C₁ C₂ (fun v₁ v₂ ↦ φ v₁ = v₂)

/-- Definitional expansion of `PaperLib.Bisimulation.OneChart.IsFunOneBisimulation`. -/
lemma isFunOneBisimulation_def {V₁ : Type u} {V₂ : Type w} {A : Type v}
    (C₁ : OneChart V₁ A) (C₂ : OneChart V₂ A) (φ : V₁ → V₂) :
    IsFunOneBisimulation C₁ C₂ φ =
      IsOneBisimulation C₁ C₂ (fun v₁ v₂ ↦ φ v₁ = v₂) := rfl

/-- Unfolding characterization of `PaperLib.Bisimulation.OneChart.IsFunOneBisimulation`. -/
theorem isFunOneBisimulation_iff {V₁ : Type u} {V₂ : Type w} {A : Type v}
    {C₁ : OneChart V₁ A} {C₂ : OneChart V₂ A} {φ : V₁ → V₂} :
    IsFunOneBisimulation C₁ C₂ φ ↔
      φ C₁.start = C₂.start ∧
        ∀ v₁ : V₁,
          (∀ v₁' a, C₁.InducedTrans a v₁ v₁' → C₂.InducedTrans a (φ v₁) (φ v₁')) ∧
          (∀ v₂' a, C₂.InducedTrans a (φ v₁) v₂' →
            ∃ v₁', C₁.InducedTrans a v₁ v₁' ∧ φ v₁' = v₂') ∧
          (C₁.InducedTerminates v₁ ↔ C₂.InducedTerminates (φ v₁)) := by
  constructor
  · intro h
    refine ⟨h.1, fun v₁ ↦ ?_⟩
    obtain ⟨hf, hb, ht⟩ := h.2 v₁ (φ v₁) rfl
    refine ⟨fun v₁' a htr ↦ ?_, hb, ht⟩
    obtain ⟨v₂', hv₂', heq⟩ := hf v₁' a htr
    simpa [← heq] using hv₂'
  · intro h
    refine ⟨h.1, ?_⟩
    rintro v₁ v₂ rfl
    obtain ⟨hf, hb, ht⟩ := h.2 v₁
    exact ⟨fun v₁' a htr ↦ ⟨φ v₁', hf v₁' a htr, rfl⟩, hb, ht⟩

/-- Extracting the underlying graph $1$-bisimulation from a functional $1$-bisimulation. -/
theorem IsFunOneBisimulation.isOneBisimulation {V₁ : Type u} {V₂ : Type w} {A : Type v}
    {C₁ : OneChart V₁ A} {C₂ : OneChart V₂ A} {φ : V₁ → V₂}
    (h : IsFunOneBisimulation C₁ C₂ φ) :
    IsOneBisimulation C₁ C₂ (fun v₁ v₂ ↦ φ v₁ = v₂) := h

/-- Composition of functional $1$-bisimulations is a functional $1$-bisimulation. -/
theorem IsFunOneBisimulation.comp {V₁ : Type u} {V₂ : Type w} {V₃ : Type z} {A : Type v}
    {C₁ : OneChart V₁ A} {C₂ : OneChart V₂ A} {C₃ : OneChart V₃ A}
    {φ : V₁ → V₂} {ψ : V₂ → V₃}
    (h₁ : IsFunOneBisimulation C₁ C₂ φ) (h₂ : IsFunOneBisimulation C₂ C₃ ψ) :
    IsFunOneBisimulation C₁ C₃ (ψ ∘ φ) := by
  rw [isFunOneBisimulation_iff] at h₁ h₂ ⊢
  refine ⟨by simp [h₁.1, h₂.1], fun v₁ ↦ ?_⟩
  obtain ⟨hf₁, hb₁, ht₁⟩ := h₁.2 v₁
  obtain ⟨hf₂, hb₂, ht₂⟩ := h₂.2 (φ v₁)
  refine ⟨fun v₁' a htr ↦ hf₂ (φ v₁') a (hf₁ v₁' a htr), ?_, ht₁.trans ht₂⟩
  intro v₃' a htr
  obtain ⟨v₂', hv₂', rfl⟩ := hb₂ v₃' a htr
  obtain ⟨v₁', hv₁', rfl⟩ := hb₁ v₂' a hv₂'
  exact ⟨v₁', hv₁', rfl⟩

/-- Existence of a functional $1$-bisimulation from `C₁` to `C₂`. -/
@[expose]
def FunOneBisimilar {V₁ : Type u} {V₂ : Type w} {A : Type v}
    (C₁ : OneChart V₁ A) (C₂ : OneChart V₂ A) : Prop :=
  ∃ φ : V₁ → V₂, IsFunOneBisimulation C₁ C₂ φ

/-- Definitional expansion of `PaperLib.Bisimulation.OneChart.FunOneBisimilar`. -/
lemma funOneBisimilar_def {V₁ : Type u} {V₂ : Type w} {A : Type v}
    (C₁ : OneChart V₁ A) (C₂ : OneChart V₂ A) :
    FunOneBisimilar C₁ C₂ = ∃ φ : V₁ → V₂, IsFunOneBisimulation C₁ C₂ φ := rfl

/-- Unfolding characterization of `PaperLib.Bisimulation.OneChart.FunOneBisimilar`. -/
@[grind =]
theorem funOneBisimilar_iff {V₁ : Type u} {V₂ : Type w} {A : Type v}
    {C₁ : OneChart V₁ A} {C₂ : OneChart V₂ A} :
    FunOneBisimilar C₁ C₂ ↔ ∃ φ : V₁ → V₂, IsFunOneBisimulation C₁ C₂ φ := Iff.rfl

/-- Reflexivity of functional $1$-bisimilarity via `id`. -/
theorem FunOneBisimilar.refl {V : Type u} {A : Type v} (C : OneChart V A) :
    FunOneBisimilar C C := by
  refine ⟨id, ?_⟩
  rw [isFunOneBisimulation_iff]
  exact ⟨rfl, fun _ ↦ ⟨fun _ _ h ↦ h, fun v' _ h ↦ ⟨v', h, rfl⟩, Iff.rfl⟩⟩

/-- Transitivity of functional $1$-bisimilarity. -/
theorem FunOneBisimilar.trans {V₁ : Type u} {V₂ : Type w} {V₃ : Type z} {A : Type v}
    {C₁ : OneChart V₁ A} {C₂ : OneChart V₂ A} {C₃ : OneChart V₃ A}
    (h₁ : FunOneBisimilar C₁ C₂) (h₂ : FunOneBisimilar C₂ C₃) :
    FunOneBisimilar C₁ C₃ :=
  let ⟨φ, hφ⟩ := h₁
  let ⟨ψ, hψ⟩ := h₂
  ⟨ψ ∘ φ, hφ.comp hψ⟩

/-- Functional $1$-bisimilarity implies $1$-bisimilarity. -/
theorem FunOneBisimilar.oneBisimilar {V₁ : Type u} {V₂ : Type w} {A : Type v}
    {C₁ : OneChart V₁ A} {C₂ : OneChart V₂ A}
    (h : FunOneBisimilar C₁ C₂) : OneBisimilar C₁ C₂ :=
  let ⟨_, hφ⟩ := h
  ⟨_, hφ.isOneBisimulation⟩

/-- The `(Option A)`-labelled transition system encoding induced proper transitions (`some a`)
and induced termination as a self-loop on `none`. -/
@[expose]
def inducedActionLTS {V : Type u} {A : Type v} (C : OneChart V A) :
    Option A → _root_.SetRel V V
  | some a => { p : V × V | C.InducedTrans a p.1 p.2 }
  | none => { p : V × V | p.1 = p.2 ∧ C.InducedTerminates p.1 }

@[simp, grind =]
lemma inducedActionLTS_some {V : Type u} {A : Type v} (C : OneChart V A) (a : A) {x y : V} :
    (x, y) ∈ C.inducedActionLTS (some a) ↔ C.InducedTrans a x y := Iff.rfl

/-- Characterization of `none`-transitions in `C.inducedActionLTS` as induced-termination
self-loops. -/
@[grind =]
lemma inducedActionLTS_none {V : Type u} {A : Type v} (C : OneChart V A) {x y : V} :
    (x, y) ∈ C.inducedActionLTS none ↔ x = y ∧ C.InducedTerminates x := Iff.rfl

/-- Symmetric $1$-bisimulations on `C` that relate `C.start` to itself coincide with strong
bisimulations (`SetRel.IsStrongBisimulation`) on `C.inducedActionLTS`. -/
theorem isOneBisimulation_self_iff_isStrongBisimulation {V : Type u} {A : Type v}
    {C : OneChart V A} {R : _root_.SetRel V V}
    (hSymm : R.IsSymm) (hStart : (C.start, C.start) ∈ R) :
    IsOneBisimulation C C (fun x y ↦ (x, y) ∈ R) ↔
      _root_.SetRel.IsStrongBisimulation C.inducedActionLTS R := by
  have : R.IsSymm := hSymm
  rw [_root_.SetRel.isStrongBisimulation_iff_zigzag]
  constructor
  · intro h
    refine ⟨hSymm, fun x y hxy ↦ ⟨?_, ?_⟩⟩
    · rintro (_ | a) x' hx
      · simp only [inducedActionLTS_none] at hx
        rcases hx with ⟨rfl, hterm⟩
        exact ⟨y, ⟨rfl, (h.2 x y hxy).2.2.mp hterm⟩, hxy⟩
      · exact (h.2 x y hxy).1 x' a hx
    · rintro (_ | a) y' hy
      · simp only [inducedActionLTS_none] at hy
        rcases hy with ⟨rfl, hterm⟩
        exact ⟨x, ⟨rfl, (h.2 x y hxy).2.2.mpr hterm⟩, hxy⟩
      · exact (h.2 x y hxy).2.1 y' a hy
  · rintro ⟨_, hzig⟩
    refine ⟨hStart, fun x y hxy ↦ ?_⟩
    obtain ⟨hf, hb⟩ := hzig x y hxy
    refine ⟨fun x' a hx ↦ hf (some a) x' hx, fun y' a hy ↦ hb (some a) y' hy, ⟨?_, ?_⟩⟩
    · intro hx
      obtain ⟨y', hy', _⟩ := hf none x ((inducedActionLTS_none C).mpr ⟨rfl, hx⟩)
      exact (inducedActionLTS_none C).mp hy' |>.2
    · intro hy
      obtain ⟨x', hx', _⟩ := hb none y ((inducedActionLTS_none C).mpr ⟨rfl, hy⟩)
      exact (inducedActionLTS_none C).mp hx' |>.2

end Bisimulation

section Constructions

/-- The $1$-free *induced chart* of `C`, whose proper transitions and immediate termination are
the induced transitions and induced termination of `C`. -/
@[expose]
def inducedChart {V : Type u} {A : Type v} (C : OneChart V A) : OneChart V A where
  start := C.start
  transSet := { t : V × Option A × V |
    match t.2.1 with
    | none => False
    | some a => C.InducedTrans a t.1 t.2.2 }
  terminatesSet := { u | C.InducedTerminates u }
  finiteVerts := C.finiteVerts
  finiteTrans := by
    have := C.finiteVerts
    have := C.finiteTrans
    let proj : V × { t : V × Option A × V // C.trans t.1 t.2.1 t.2.2 } → V × Option A × V :=
      fun p ↦ (p.1, p.2.1.2.1, p.2.1.2.2)
    have hrange : (Set.range proj).Finite := Set.finite_range proj
    have : Finite (Set.range proj) := hrange.to_subtype
    refine Finite.of_injective
      (fun t : { t : V × Option A × V //
        (t.1, t.2.1, t.2.2) ∈ { t : V × Option A × V |
          match t.2.1 with
          | none => False
          | some a => C.InducedTrans a t.1 t.2.2 } } ↦
        (⟨t.1, ?_⟩ : Set.range proj))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun x : Set.range proj ↦ x.1) h))
    rcases t with ⟨⟨u, α, v⟩, ht⟩
    cases α with
    | none => exact ht.elim
    | some a =>
      obtain ⟨m, _, hmv⟩ := ht
      exact ⟨(u, ⟨(m, some a, v), hmv⟩), rfl⟩

@[simp]
lemma inducedChart_start {V : Type u} {A : Type v} (C : OneChart V A) :
    (inducedChart C).start = C.start := rfl

@[simp, grind =]
lemma inducedChart_trans_none {V : Type u} {A : Type v} (C : OneChart V A) (u v : V) :
    (inducedChart C).trans u none v ↔ False := Iff.rfl

@[simp, grind =]
lemma inducedChart_trans_some {V : Type u} {A : Type v} (C : OneChart V A)
    (a : A) (u v : V) :
    (inducedChart C).trans u (some a) v ↔ C.InducedTrans a u v := Iff.rfl

@[simp, grind =]
lemma inducedChart_terminates {V : Type u} {A : Type v} (C : OneChart V A) (u : V) :
    (inducedChart C).terminates u ↔ C.InducedTerminates u := Iff.rfl

/-- The induced chart of any $1$-chart is $1$-free. -/
theorem isOneFree_inducedChart {V : Type u} {A : Type v} (C : OneChart V A) :
    (inducedChart C).IsOneFree :=
  fun _ _ h ↦ h

/-- The identity map is a functional $1$-bisimulation from `C` to `inducedChart C`. -/
theorem inducedChart_funOneBisimilar {V : Type u} {A : Type v} (C : OneChart V A) :
    IsFunOneBisimulation C (inducedChart C) id := by
  have hfree := isOneFree_inducedChart C
  rw [isFunOneBisimulation_iff]
  refine ⟨rfl, fun v ↦ ?_⟩
  simp only [hfree.inducedTrans_iff, hfree.inducedTerminates_iff, inducedChart_terminates]
  exact ⟨fun v' a h ↦ h, fun v' a h ↦ ⟨v', h, rfl⟩, Iff.rfl⟩

/-- The identity map is a functional $1$-bisimulation from `inducedChart C` to `C`. -/
theorem funOneBisimilar_inducedChart {V : Type u} {A : Type v} (C : OneChart V A) :
    IsFunOneBisimulation (inducedChart C) C id := by
  have hfree := isOneFree_inducedChart C
  rw [isFunOneBisimulation_iff]
  refine ⟨rfl, fun v ↦ ?_⟩
  simp only [hfree.inducedTrans_iff, hfree.inducedTerminates_iff, inducedChart_terminates]
  exact ⟨fun v' a h ↦ h, fun v' a h ↦ ⟨v', h, rfl⟩, Iff.rfl⟩

/-- The *factor chart* `factorChart C s` obtained by quotienting the vertices of `C` by a
setoid `s : Setoid V`. -/
@[expose]
def factorChart {V : Type u} {A : Type v} (C : OneChart V A) (s : Setoid V) :
    OneChart (Quotient s) A where
  start := ⟦C.start⟧
  transSet := { t : Quotient s × Option A × Quotient s |
    ∃ v₁ v₂ : V, ⟦v₁⟧ = t.1 ∧ ⟦v₂⟧ = t.2.2 ∧ C.trans v₁ t.2.1 v₂ }
  terminatesSet := { q : Quotient s | ∃ v : V, ⟦v⟧ = q ∧ C.terminates v }
  finiteVerts := by
    have := C.finiteVerts
    exact Finite.of_surjective Quotient.mk' Quotient.mk'_surjective
  finiteTrans := by
    have := C.finiteTrans
    let map : { t : V × Option A × V // C.trans t.1 t.2.1 t.2.2 } →
        { t : Quotient s × Option A × Quotient s //
          ∃ v₁ v₂ : V, ⟦v₁⟧ = t.1 ∧ ⟦v₂⟧ = t.2.2 ∧ C.trans v₁ t.2.1 v₂ } :=
      fun t ↦ ⟨(⟦t.1.1⟧, t.1.2.1, ⟦t.1.2.2⟧), t.1.1, t.1.2.2, rfl, rfl, t.2⟩
    refine Finite.of_surjective map ?_
    rintro ⟨⟨q₁, α, q₂⟩, v₁, v₂, h₁, h₂, ht⟩
    refine ⟨⟨(v₁, α, v₂), ht⟩, Subtype.ext ?_⟩
    simp [map, h₁, h₂]

@[simp]
lemma factorChart_start {V : Type u} {A : Type v} (C : OneChart V A) (s : Setoid V) :
    (factorChart C s).start = ⟦C.start⟧ := rfl

@[grind =]
lemma factorChart_trans_iff {V : Type u} {A : Type v} (C : OneChart V A) (s : Setoid V)
    {q₁ q₂ : Quotient s} {α : Option A} :
    (factorChart C s).trans q₁ α q₂ ↔
      ∃ v₁ v₂ : V, ⟦v₁⟧ = q₁ ∧ ⟦v₂⟧ = q₂ ∧ C.trans v₁ α v₂ := Iff.rfl

@[grind =]
lemma factorChart_terminates_iff {V : Type u} {A : Type v} (C : OneChart V A) (s : Setoid V)
    {q : Quotient s} :
    (factorChart C s).terminates q ↔ ∃ v : V, ⟦v⟧ = q ∧ C.terminates v := Iff.rfl

/-- If `s` preserves immediate termination, then termination in `factorChart C s` at `⟦v⟧`
is equivalent to termination in `C` at `v`. -/
theorem factorChart_terminates_iff_of_respects {V : Type u} {A : Type v}
    (C : OneChart V A) (s : Setoid V)
    (hresp : ∀ v₁ v₂ : V, s.r v₁ v₂ → (C.terminates v₁ ↔ C.terminates v₂)) (v : V) :
    (factorChart C s).terminates ⟦v⟧ ↔ C.terminates v := by
  refine ⟨?_, fun h ↦ ⟨v, rfl, h⟩⟩
  rintro ⟨w, hw, hterm⟩
  exact (hresp w v (Quotient.eq.mp hw)).mp hterm

/-- Factoring a $1$-free chart yields a $1$-free chart. -/
theorem isOneFree_factorChart_of_isOneFree {V : Type u} {A : Type v}
    {C : OneChart V A} (hfree : C.IsOneFree) (s : Setoid V) :
    (factorChart C s).IsOneFree := by
  rintro q₁ q₂ ⟨v₁, v₂, _, _, htr⟩
  exact hfree v₁ v₂ htr

/-- If a setoid `s` on a $1$-free chart `C` is a bisimulation on `C`, then the quotient
projection `Quotient.mk'` is a functional $1$-bisimulation from `C` to `factorChart C s`. -/
theorem factorChart_funOneBisimilar {V : Type u} {A : Type v}
    {C : OneChart V A} (hfree : C.IsOneFree) (s : Setoid V)
    (hbisim : ∀ v₁ v₂ : V, s.r v₁ v₂ →
      (∀ v₁' a, C.properStep a v₁ v₁' → ∃ v₂', C.properStep a v₂ v₂' ∧ s.r v₁' v₂') ∧
      (∀ v₂' a, C.properStep a v₂ v₂' → ∃ v₁', C.properStep a v₁ v₁' ∧ s.r v₁' v₂') ∧
      (C.terminates v₁ ↔ C.terminates v₂)) :
    IsFunOneBisimulation C (factorChart C s) Quotient.mk' := by
  have hfreeq := isOneFree_factorChart_of_isOneFree hfree s
  rw [isFunOneBisimulation_iff]
  refine ⟨rfl, fun v₁ ↦ ?_⟩
  simp only [hfree.inducedTrans_iff, hfreeq.inducedTrans_iff,
    hfree.inducedTerminates_iff, hfreeq.inducedTerminates_iff]
  refine ⟨fun v₁' a htr ↦ ⟨v₁, v₁', rfl, rfl, htr⟩, ?_,
    (factorChart_terminates_iff_of_respects C s (fun a b hab ↦ (hbisim a b hab).2.2) v₁).symm⟩
  rintro q₂' a ⟨u₁, u₂, hu₁, hu₂, htr⟩
  dsimp only at hu₁ hu₂ htr
  have hrel : s.r u₁ v₁ := Quotient.eq.mp hu₁
  obtain ⟨v₁', hv₁', hr⟩ := (hbisim u₁ v₁ hrel).1 u₂ a htr
  refine ⟨v₁', hv₁', ?_⟩
  rw [← hu₂]
  exact Quotient.sound (Setoid.symm hr)

end Constructions

section Witnesses

/-- Existence of a weakly guarded, non-$1$-free $1$-chart on `Fin 2` that is $1$-bisimilar to a
$1$-free chart. -/
theorem exists_nontrivial_oneBisimilar_not_isOneFree :
    ∃ (C₁ C₂ : OneChart (Fin 2) Unit),
      C₁.IsWeaklyGuarded ∧ ¬ C₁.IsOneFree ∧ C₂.IsOneFree ∧ OneBisimilar C₁ C₂ := by
  let C₁ : OneChart (Fin 2) Unit :=
    { start := 0
      transSet :=
        { t | (t.1 = 0 ∧ t.2.1 = none ∧ t.2.2 = 1) ∨ (t.1 = 1 ∧ t.2.1 = some () ∧ t.2.2 = 1) }
      terminatesSet := { v | v = 1 }
      finiteVerts := inferInstance
      finiteTrans := inferInstance }
  let C₂ : OneChart (Fin 2) Unit :=
    { start := 0
      transSet := { t | t.1 = 0 ∧ t.2.1 = some () ∧ t.2.2 = 0 }
      terminatesSet := { v | v = 0 }
      finiteVerts := inferInstance
      finiteTrans := inferInstance }
  refine ⟨C₁, C₂, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨w, hw1, hrest⟩ := transGen_head_decomp hv
    have hw : w = 1 := by
      rcases hw1 with ⟨_, _, rfl⟩ | ⟨_, hsome, _⟩
      · rfl
      · cases hsome
    subst hw
    cases Relation.ReflTransGen.cases_head hrest with
    | inl hEq =>
      cases hEq
      rcases hw1 with ⟨h0, _, _⟩ | ⟨_, hsome, _⟩
      · cases h0
      · cases hsome
    | inr hstep =>
      obtain ⟨z, hz, _⟩ := hstep
      rcases hz with ⟨h0, _, _⟩ | ⟨_, hsome, _⟩
      · cases h0
      · cases hsome
  · intro hfree
    exact hfree 0 1 (Or.inl ⟨rfl, rfl, rfl⟩)
  · rintro u v ⟨_, hsome, _⟩
    cases hsome
  · refine ⟨fun _ v₂ ↦ v₂ = 0, rfl, ?_⟩
    rintro v₁ v₂ rfl
    refine ⟨?_, ?_, ?_⟩
    · intro v₁' a _
      exact ⟨0, ⟨0, Relation.ReflTransGen.refl, ⟨rfl, rfl, rfl⟩⟩, rfl⟩
    · intro v₂' a hv₂'
      obtain ⟨m, _, hmv⟩ := hv₂'
      rcases hmv with ⟨_, _, rfl⟩
      rcases (by omega : v₁ = 0 ∨ v₁ = 1) with rfl | rfl
      · exact ⟨1, ⟨1, Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl, rfl⟩),
          Or.inr ⟨rfl, rfl, rfl⟩⟩, rfl⟩
      · exact ⟨1, ⟨1, Relation.ReflTransGen.refl, Or.inr ⟨rfl, rfl, rfl⟩⟩, rfl⟩
    · rcases (by omega : v₁ = 0 ∨ v₁ = 1) with rfl | rfl
      · exact ⟨fun _ ↦ ⟨0, Relation.ReflTransGen.refl, rfl⟩,
          fun _ ↦ ⟨1, Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl, rfl⟩), rfl⟩⟩
      · exact ⟨fun _ ↦ ⟨0, Relation.ReflTransGen.refl, rfl⟩,
          fun _ ↦ ⟨1, Relation.ReflTransGen.refl, rfl⟩⟩

/-- Existence of a $1$-chart on `Fin 2` that fails weak guardedness. -/
theorem exists_nontrivial_not_isWeaklyGuarded :
    ∃ C : OneChart (Fin 2) Unit, ¬ C.IsWeaklyGuarded := by
  let C : OneChart (Fin 2) Unit :=
    { start := 0
      transSet :=
        { t | (t.1 = 0 ∧ t.2.1 = none ∧ t.2.2 = 1) ∨ (t.1 = 1 ∧ t.2.1 = none ∧ t.2.2 = 0) }
      terminatesSet := ∅
      finiteVerts := inferInstance
      finiteTrans := inferInstance }
  refine ⟨C, fun h ↦ h 0 ?_⟩
  exact Relation.TransGen.tail (Relation.TransGen.single (Or.inl ⟨rfl, rfl, rfl⟩))
    (Or.inr ⟨rfl, rfl, rfl⟩)

end Witnesses

end OneChart

end Bisimulation

end PaperLib
