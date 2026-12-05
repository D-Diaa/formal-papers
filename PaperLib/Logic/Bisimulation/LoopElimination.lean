module

public import PaperLib.Logic.Bisimulation.OneChart

/-!
# Loop Existence and Elimination (LEE / LLEE) on Rooted 1-Charts

This module formalizes loop $1$-charts, loop sub-$1$-charts, single-step and multi-step loop
elimination (`→_elim`, `⇒_elim`), layered loop existence and elimination (`LEE` / `LLEE`),
entry-body labelings and LLEE-witnesses, guardedness, the loop-descent order `v ↷ w`, and the
well-foundedness of body steps and loop-descent steps on LLEE-witnesses:

- **Loop $1$-charts and loop sub-$1$-charts (`PaperLib.Bisimulation.OneChart.IsLoopOneChart`,
  `PaperLib.Bisimulation.OneChart.LoopSubOneChart`)**: conditions (L1)–(L3) for loop $1$-charts,
  body vertices `BodyVert`, and induced loop sub-$1$-charts from a start vertex.
- **Single-step and multi-step loop elimination (`PaperLib.Bisimulation.OneChart.elimEdges`,
  `PaperLib.Bisimulation.OneChart.LoopElimStep`,
  `PaperLib.Bisimulation.OneChart.LoopElimMultiStep`)**: edge removal with unreachable-vertex
  garbage collection, (ms-1)–(ms-2), compositionality of `elimEdges`, and
  ${\to_{\mathrm{elim}}} \subseteq {\Rightarrow_{\mathrm{elim}}} \subseteq {\to_{\mathrm{elim}}}^+$
  (`PaperLib.Bisimulation.OneChart.loopElimMultiStep_subset_transGen_loopElimStep`).
- **LLEE-witnesses and well-foundedness (`PaperLib.Bisimulation.OneChart.EntryBodyLabeling`,
  `PaperLib.Bisimulation.OneChart.ElimTrace`, `PaperLib.Bisimulation.OneChart.IsLLEEWitness`,
  `PaperLib.Bisimulation.OneChart.HasGuardedLLEE`,
  `PaperLib.Bisimulation.OneChart.DescendsInLoopTo`)**: natural-number markings, weak
  guardedness for guarded LLEE, well-foundedness of reverse body and loop-descent steps
  (`PaperLib.Bisimulation.OneChart.IsLLEEWitness.bodyStep_wf`,
  `PaperLib.Bisimulation.OneChart.IsLLEEWitness.descendsInLoopTo_wf`), and finite witnesses.

## Main definitions

- `PaperLib.Bisimulation.OneChart.IsLoopOneChart`, `PaperLib.Bisimulation.OneChart.BodyVert`,
  `PaperLib.Bisimulation.OneChart.LoopSubOneChart`: loop $1$-charts and sub-$1$-charts.
- `PaperLib.Bisimulation.OneChart.elimEdges`, `PaperLib.Bisimulation.OneChart.LoopElimStep`,
  `PaperLib.Bisimulation.OneChart.MultiStepElim`,
  `PaperLib.Bisimulation.OneChart.LoopElimMultiStep`: loop elimination reductions.
- `PaperLib.Bisimulation.OneChart.EntryBodyLabeling`, `PaperLib.Bisimulation.OneChart.ElimTrace`,
  `PaperLib.Bisimulation.OneChart.HasLEE`, `PaperLib.Bisimulation.OneChart.HasLLEE`,
  `PaperLib.Bisimulation.OneChart.IsLLEEWitness`,
  `PaperLib.Bisimulation.OneChart.HasGuardedLLEE`,
  `PaperLib.Bisimulation.OneChart.DescendsInLoopTo`: LEE/LLEE witnesses and descent order.

## Main results

- `PaperLib.Bisimulation.OneChart.loopElimStep_reflTransGen_iff_loopElimMultiStep`:
  equivalence of single-step and multi-step loop elimination closures.
- `PaperLib.Bisimulation.OneChart.hasLEE_iff_nonempty_elimTrace`:
  characterization of `HasLEE` via finite elimination traces.
- `PaperLib.Bisimulation.OneChart.IsLLEEWitness.bodyStep_wf`,
  `PaperLib.Bisimulation.OneChart.IsLLEEWitness.descendsInLoopTo_wf`:
  well-foundedness of reverse body and loop-descent relations on LLEE-witnesses.
- `PaperLib.Bisimulation.OneChart.IsGuardedLLEEWitness.isWeaklyGuarded`:
  guarded LLEE witnesses imply weak guardedness.

## References

- C. Grabmayer and W. Fokkink (2020), `arXiv:2004.12740`.
- C. Grabmayer (2021), *CALCO 2021*, LIPIcs, DOI `10.4230/lipics.calco.2021.16`.
- D. Sangiorgi (2012), *Introduction to Bisimulation and Coinduction*, ISBN `978-1-107-00363-7`.
-/

public section

namespace PaperLib

namespace Bisimulation

namespace OneChart

universe u v

private lemma transGen_mono {X : Type*} {r p : X → X → Prop} (h : ∀ a b, r a b → p a b)
    {a b : X} (hab : Relation.TransGen r a b) : Relation.TransGen p a b :=
  Relation.TransGen.mono h _ _ hab

private lemma reflTransGen_mono {X : Type*} {r p : X → X → Prop} (h : ∀ a b, r a b → p a b)
    {a b : X} (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b :=
  Relation.ReflTransGen.mono h _ _ hab

section LoopCharts

variable {V : Type u} {A : Type v}

/-- A $1$-chart `C` is a *loop $1$-chart* if:
(L1) there is an infinite path from `C.start`,
(L2) every infinite path from `C.start` returns to `C.start` at some positive step, and
(L3) only `C.start` may permit immediate termination. -/
@[expose] def IsLoopOneChart (C : OneChart V A) : Prop :=
  (∃ f : ℕ → V, f 0 = C.start ∧ ∀ n, ∃ α, C.trans (f n) α (f (n + 1))) ∧
  (∀ f : ℕ → V, f 0 = C.start →
    (∀ n, ∃ α, C.trans (f n) α (f (n + 1))) → ∃ n > 0, f n = C.start) ∧
  (∀ v, C.terminates v → v = C.start)

/-- Definitional expansion of `PaperLib.Bisimulation.OneChart.IsLoopOneChart`. -/
lemma isLoopOneChart_def (C : OneChart V A) :
    IsLoopOneChart C =
      ((∃ f : ℕ → V, f 0 = C.start ∧ ∀ n, ∃ α, C.trans (f n) α (f (n + 1))) ∧
      (∀ f : ℕ → V, f 0 = C.start →
        (∀ n, ∃ α, C.trans (f n) α (f (n + 1))) → ∃ n > 0, f n = C.start) ∧
      (∀ v, C.terminates v → v = C.start)) := rfl

/-- Unfolding characterization of `PaperLib.Bisimulation.OneChart.IsLoopOneChart`. -/
@[grind =]
theorem isLoopOneChart_iff {C : OneChart V A} :
    IsLoopOneChart C ↔
      (∃ f : ℕ → V, f 0 = C.start ∧ ∀ n, ∃ α, C.trans (f n) α (f (n + 1))) ∧
      (∀ f : ℕ → V, f 0 = C.start →
        (∀ n, ∃ α, C.trans (f n) α (f (n + 1))) → ∃ n > 0, f n = C.start) ∧
      (∀ v, C.terminates v → v = C.start) := Iff.rfl

/-- Reachability from vertex `s` to vertex `v` along a ternary transition predicate `R`. -/
@[expose] def ReachableFrom (R : V → Option A → V → Prop) (s v : V) : Prop :=
  Relation.ReflTransGen (fun x y ↦ ∃ α, R x α y) s v

/-- Definitional expansion of `PaperLib.Bisimulation.OneChart.ReachableFrom`. -/
lemma reachableFrom_def (R : V → Option A → V → Prop) (s v : V) :
    ReachableFrom R s v = Relation.ReflTransGen (fun x y ↦ ∃ α, R x α y) s v := rfl

@[simp]
lemma reachableFrom_self (R : V → Option A → V → Prop) (s : V) : ReachableFrom R s s :=
  Relation.ReflTransGen.refl

lemma ReachableFrom.trans {R : V → Option A → V → Prop} {s u v : V}
    (h₁ : ReachableFrom R s u) (h₂ : ReachableFrom R u v) : ReachableFrom R s v :=
  Relation.ReflTransGen.trans h₁ h₂

lemma ReachableFrom.step {R : V → Option A → V → Prop} {s u v : V} {α : Option A}
    (h₁ : ReachableFrom R s u) (h₂ : R u α v) : ReachableFrom R s v :=
  Relation.ReflTransGen.tail h₁ ⟨α, h₂⟩

lemma reachableFrom_mono {R₁ R₂ : V → Option A → V → Prop}
    (hmono : ∀ u α w, R₁ u α w → R₂ u α w) {s v : V} (h : ReachableFrom R₁ s v) :
    ReachableFrom R₂ s v :=
  reflTransGen_mono (fun _ _ ⟨α, hR⟩ ↦ ⟨α, hmono _ α _ hR⟩) h

/-- Internal (non-start) body vertices of a loop sub-$1$-chart starting at `start` induced by
entry transitions `entry`: vertices reachable from an `entry` transition by following `C.trans`
without returning to `start`. -/
inductive BodyVert (C : OneChart V A) (start : V) (entry : V → Option A → V → Prop) : V → Prop
  | base {α w} : entry start α w → w ≠ start → BodyVert C start entry w
  | step {u α w} : BodyVert C start entry u → C.trans u α w → w ≠ start →
      BodyVert C start entry w

/-- Every body vertex is distinct from the start vertex of the loop sub-$1$-chart. -/
theorem BodyVert.ne {C : OneChart V A} {start : V} {entry : V → Option A → V → Prop} {v : V}
    (h : BodyVert C start entry v) : v ≠ start := by
  cases h with | base _ hne | step _ _ hne => exact hne

/-- Transition relation on `{ v : V // v = start ∨ BodyVert C start entry v }` induced by
`entry` at `start` and `C.trans` at body vertices. -/
@[expose] def loopSubTrans (C : OneChart V A) (start : V) (entry : V → Option A → V → Prop)
    (u : { v : V // v = start ∨ BodyVert C start entry v }) (α : Option A)
    (w : { v : V // v = start ∨ BodyVert C start entry v }) : Prop :=
  (u.1 = start ∧ entry start α w.1) ∨ (BodyVert C start entry u.1 ∧ C.trans u.1 α w.1)

/-- The sub-$1$-chart of `C` formed by `start`, `BodyVert C start entry`, entry transitions
`entry` from `start`, and all `C`-transitions out of body vertices. -/
@[expose] def loopSubOneChart (C : OneChart V A) (start : V) (entry : V → Option A → V → Prop)
    (hentry : ∀ u α w, entry u α w → u = start ∧ C.trans u α w) :
    OneChart { v : V // v = start ∨ BodyVert C start entry v } A where
  start := ⟨start, Or.inl rfl⟩
  transSet := { t | loopSubTrans C start entry t.1 t.2.1 t.2.2 }
  terminatesSet := { u | C.terminates u.1 }
  finiteVerts := have := C.finiteVerts; inferInstance
  finiteTrans := by
    have := C.finiteTrans
    let proj :
        { t : { v : V // v = start ∨ BodyVert C start entry v } × Option A ×
            { v : V // v = start ∨ BodyVert C start entry v } //
          loopSubTrans C start entry t.1 t.2.1 t.2.2 } →
        { t : V × Option A × V // C.trans t.1 t.2.1 t.2.2 } :=
      fun ⟨⟨u, α, w⟩, ht⟩ ↦
        ⟨(u.1, α, w.1), Or.elim ht
          (fun h ↦ by rw [h.1]; exact (hentry start α w.1 h.2).2) (·.2)⟩
    refine Finite.of_injective proj ?_
    rintro ⟨⟨⟨u, hu⟩, α, ⟨w, hw⟩⟩, _⟩ ⟨⟨⟨u', hu'⟩, α', ⟨w', hw'⟩⟩, _⟩ heq
    have hval := congrArg Subtype.val heq
    simp only [proj, Prod.mk.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl⟩; rfl

/-- A *loop sub-$1$-chart* of `C`: a start vertex `start` and a nonempty set `entrySet` of
outgoing `C`-transitions from `start` whose induced sub-$1$-chart is a loop $1$-chart. -/
structure LoopSubOneChart (C : OneChart V A) where
  /-- Start vertex of the loop sub-$1$-chart. -/
  start : V
  /-- Set of entry transitions `(u, α, w)` from `start`. -/
  entrySet : Set (V × Option A × V)
  /-- At least one entry transition departs from `start`. -/
  entry_nonempty : ∃ α w, (start, α, w) ∈ entrySet
  /-- Every entry transition belongs to `C` and departs from `start`. -/
  entry_sub : ∀ u α w, (u, α, w) ∈ entrySet → u = start ∧ C.trans u α w
  /-- The induced sub-$1$-chart satisfies conditions (L1)–(L3). -/
  isLoop :
    IsLoopOneChart (loopSubOneChart C start (fun u α w ↦ (u, α, w) ∈ entrySet) entry_sub)

/-- Entry transition predicate `(u, α, w) ∈ L.entrySet` of a loop sub-$1$-chart. -/
abbrev LoopSubOneChart.entry {C : OneChart V A} (L : LoopSubOneChart C)
    (u : V) (α : Option A) (w : V) : Prop :=
  (u, α, w) ∈ L.entrySet

end LoopCharts

section Elimination

variable {V : Type u} {A : Type v}

/-- Vertex retention predicate after removing edge set `E` from `C`: a vertex is kept iff
it remains reachable from `C.start` in `C \ E` or was already unreachable from `C.start` in `C`
(i.e. precisely the vertices that *become* unreachable are dropped). -/
@[expose] def keepAfterElim (C : OneChart V A) (E : V → Option A → V → Prop) (v : V) : Prop :=
  ReachableFrom (fun u α w ↦ C.trans u α w ∧ ¬ E u α w) C.start v ∨
    ¬ ReachableFrom C.trans C.start v

lemma keepAfterElim_start (C : OneChart V A) (E : V → Option A → V → Prop) :
    keepAfterElim C E C.start :=
  Or.inl (reachableFrom_self _ _)

/-- Result of removing transitions in `E` from `C` and garbage-collecting vertices that become
unreachable from `C.start`. -/
@[expose] def elimEdges (C : OneChart V A) (E : V → Option A → V → Prop) : OneChart V A where
  start := C.start
  transSet := { t | keepAfterElim C E t.1 ∧ keepAfterElim C E t.2.2 ∧
    C.trans t.1 t.2.1 t.2.2 ∧ ¬ E t.1 t.2.1 t.2.2 }
  terminatesSet := { u | keepAfterElim C E u ∧ C.terminates u }
  finiteVerts := C.finiteVerts
  finiteTrans := by
    have := C.finiteTrans
    let proj : { t : V × Option A × V // keepAfterElim C E t.1 ∧ keepAfterElim C E t.2.2 ∧
          C.trans t.1 t.2.1 t.2.2 ∧ ¬ E t.1 t.2.1 t.2.2 } →
        { t : V × Option A × V // C.trans t.1 t.2.1 t.2.2 } := fun x ↦ ⟨x.1, x.2.2.2.1⟩
    exact Finite.of_injective proj fun _ _ h ↦
      Subtype.ext (congrArg (fun x : { t : V × Option A × V // C.trans t.1 t.2.1 t.2.2 } ↦ x.1) h)

@[simp]
lemma elimEdges_start (C : OneChart V A) (E : V → Option A → V → Prop) :
    (elimEdges C E).start = C.start := rfl

private lemma oneChart_eq_of_fields {C₁ C₂ : OneChart V A}
    (hs : C₁.start = C₂.start) (ht : C₁.transSet = C₂.transSet)
    (he : C₁.terminatesSet = C₂.terminatesSet) : C₁ = C₂ := by
  cases C₁; cases C₂; simp only at hs ht he; subst hs ht he; rfl

private lemma reachableFrom_elimEdges_imp (C : OneChart V A) (E : V → Option A → V → Prop)
    {v : V} (h : ReachableFrom (elimEdges C E).trans C.start v) :
    ReachableFrom (fun u α w ↦ C.trans u α w ∧ ¬ E u α w) C.start v :=
  reachableFrom_mono (fun _ _ _ htr ↦ ⟨htr.2.2.1, htr.2.2.2⟩) h

private lemma reachableFrom_elimEdges_iff (C : OneChart V A) (E : V → Option A → V → Prop)
    {v : V} :
    ReachableFrom (elimEdges C E).trans C.start v ↔
      ReachableFrom (fun u α w ↦ C.trans u α w ∧ ¬ E u α w) C.start v := by
  refine ⟨reachableFrom_elimEdges_imp C E, fun h ↦ ?_⟩
  induction h with
  | refl => exact reachableFrom_self _ _
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨α, hc, hne⟩
    exact ih.step ⟨Or.inl (reachableFrom_elimEdges_imp C E ih),
      Or.inl ((reachableFrom_elimEdges_imp C E ih).step ⟨hc, hne⟩), hc, hne⟩

private lemma reachableFrom_elimEdges_union_mp {C : OneChart V A}
    {E₁ E₂ : V → Option A → V → Prop} {x : V}
    (hx : ReachableFrom (fun u α w ↦ C.trans u α w ∧ ¬ (E₁ u α w ∨ E₂ u α w)) C.start x) :
    ReachableFrom (fun u α w ↦ (elimEdges C E₁).trans u α w ∧ ¬ E₂ u α w) C.start x := by
  induction hx with
  | refl => exact reachableFrom_self _ _
  | @tail b c hbc hstep ih =>
    obtain ⟨α, htr, hno⟩ := hstep
    have h1 : ∀ {y},
        ReachableFrom (fun u α w ↦ C.trans u α w ∧ ¬ (E₁ u α w ∨ E₂ u α w)) C.start y →
        ReachableFrom (fun u α w ↦ C.trans u α w ∧ ¬ E₁ u α w) C.start y :=
      reachableFrom_mono (fun _ _ _ ⟨hc, hne⟩ ↦ ⟨hc, fun h ↦ hne (Or.inl h)⟩)
    exact ih.tail ⟨α, ⟨Or.inl (h1 hbc),
      Or.inl (ReachableFrom.step (h1 hbc) ⟨htr, fun h ↦ hno (Or.inl h)⟩),
      htr, fun h ↦ hno (Or.inl h)⟩, fun h ↦ hno (Or.inr h)⟩

private lemma keepAfterElim_elimEdges_iff (C : OneChart V A)
    (E₁ E₂ : V → Option A → V → Prop) (x : V) :
    (keepAfterElim (elimEdges C E₁) E₂ x ∧ keepAfterElim C E₁ x) ↔
      keepAfterElim C (fun u α w ↦ E₁ u α w ∨ E₂ u α w) x := by
  constructor
  · rintro ⟨hx₂, hx₁⟩
    rcases hx₁ with hreach₁ | hunreach
    · rcases hx₂ with hreach₂ | hnotreach₁
      · exact Or.inl (reachableFrom_mono (fun _ _ _ ⟨ht₁, hn₂⟩ ↦
          ⟨ht₁.2.2.1, fun hor ↦ hor.elim ht₁.2.2.2 hn₂⟩) hreach₂)
      · exact (hnotreach₁ ((reachableFrom_elimEdges_iff C E₁).mpr hreach₁)).elim
    · exact Or.inr hunreach
  · rintro (hreach | hunreach)
    · exact ⟨Or.inl (reachableFrom_elimEdges_union_mp hreach),
        Or.inl (reachableFrom_mono (fun _ _ _ ⟨hc, hno⟩ ↦ ⟨hc, fun h ↦ hno (Or.inl h)⟩) hreach)⟩
    · exact ⟨Or.inr (fun hr ↦ hunreach (reachableFrom_mono (fun _ _ _ h ↦ h.2.2.1) hr)),
        Or.inr hunreach⟩

/-- Sequential edge elimination followed by removing another disjoint/arbitrary edge set equals
simultaneous elimination of their union. -/
theorem elimEdges_elimEdges (C : OneChart V A) (E₁ E₂ : V → Option A → V → Prop) :
    elimEdges (elimEdges C E₁) E₂ =
      elimEdges C (fun u α w ↦ E₁ u α w ∨ E₂ u α w) := by
  refine oneChart_eq_of_fields rfl (Set.ext ?_) (Set.ext ?_)
  · rintro ⟨u, α, w⟩
    have hu := keepAfterElim_elimEdges_iff C E₁ E₂ u
    have hw := keepAfterElim_elimEdges_iff C E₁ E₂ w
    simp only [elimEdges, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hu₂, hw₂, ⟨hu₁, hw₁, htr, hn₁⟩, hn₂⟩ ↦
        ⟨hu.mp ⟨hu₂, hu₁⟩, hw.mp ⟨hw₂, hw₁⟩, htr, fun h ↦ h.elim hn₁ hn₂⟩,
      fun ⟨hu', hw', htr, hnor⟩ ↦ ?_⟩
    obtain ⟨hu₂, hu₁⟩ := hu.mpr hu'; obtain ⟨hw₂, hw₁⟩ := hw.mpr hw'
    exact ⟨hu₂, hw₂, ⟨hu₁, hw₁, htr, fun h ↦ hnor (Or.inl h)⟩, fun h ↦ hnor (Or.inr h)⟩
  · intro u
    have hu := keepAfterElim_elimEdges_iff C E₁ E₂ u
    simp only [elimEdges, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h2, h1, ht⟩ ↦ ⟨hu.mp ⟨h2, h1⟩, ht⟩,
      fun ⟨hu', ht⟩ ↦ let ⟨h2, h1⟩ := hu.mpr hu'; ⟨h2, h1, ht⟩⟩

/-- Single-step loop elimination `C →_elim C'`: eliminates the entry transitions of one loop
sub-$1$-chart of `C`. -/
@[expose] def LoopElimStep (C C' : OneChart V A) : Prop :=
  ∃ L : LoopSubOneChart C, C' = elimEdges C L.entry

/-- Data for a multi-step loop elimination on `C`: `n > 0` loop sub-$1$-charts satisfying
(ms-1) disjointness of entry transitions and (ms-2) no start vertex of one loop lies in the
body of another. -/
structure MultiStepElim (C : OneChart V A) where
  /-- Number of loop sub-$1$-charts eliminated simultaneously. -/
  n : ℕ
  /-- Positivity of `n`. -/
  hn : 0 < n
  /-- Family of loop sub-$1$-charts. -/
  loops : Fin n → LoopSubOneChart C
  /-- Condition (ms-1): pairwise disjoint entry transition sets. -/
  disjoint_entry : ∀ i j, i ≠ j → ∀ u α w, ¬ ((loops i).entry u α w ∧ (loops j).entry u α w)
  /-- Condition (ms-2): no start vertex of one loop lies in the body of another. -/
  disjoint_start_body : ∀ i j, i ≠ j →
    ¬ BodyVert C (loops j).start (loops j).entry (loops i).start

/-- Union of all entry transitions removed in a multi-step elimination `s`. -/
@[expose] def MultiStepElim.elimSet {C : OneChart V A} (s : MultiStepElim C)
    (u : V) (α : Option A) (w : V) : Prop :=
  ∃ i : Fin s.n, (s.loops i).entry u α w

/-- The $1$-chart produced by executing multi-step elimination `s` on `C`. -/
@[expose] def MultiStepElim.nextChart {C : OneChart V A} (s : MultiStepElim C) : OneChart V A :=
  elimEdges C s.elimSet

/-- Multi-step loop elimination `C ⇒_elim C'`. -/
@[expose] def LoopElimMultiStep (C C' : OneChart V A) : Prop :=
  ∃ s : MultiStepElim C, C' = s.nextChart

/-- Every single-step loop elimination is a multi-step loop elimination (`→_elim ⊆ ⇒_elim`). -/
theorem LoopElimStep.loopElimMultiStep {C C' : OneChart V A} (h : LoopElimStep C C') :
    LoopElimMultiStep C C' := by
  obtain ⟨L, rfl⟩ := h
  let s : MultiStepElim C :=
    { n := 1
      hn := Nat.one_pos
      loops := fun _ ↦ L
      disjoint_entry := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
      disjoint_start_body := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim }
  refine ⟨s, ?_⟩
  unfold MultiStepElim.nextChart; congr 1; funext u α w
  exact propext ⟨fun h ↦ ⟨0, h⟩, fun ⟨_, h⟩ ↦ h⟩

private lemma bodyVert_of_not_keepAfterElim {C : OneChart V A}
    {ι : Type*} (starts : ι → V) (entries : ι → V → Option A → V → Prop)
    (hentry : ∀ i u α w, entries i u α w → u = starts i ∧ C.trans u α w)
    (E : V → Option A → V → Prop) (hE : ∀ u α w, E u α w ↔ ∃ i, entries i u α w)
    {x : V} (hxC : ReachableFrom C.trans C.start x)
    (hxnot : ¬ ReachableFrom (fun u α w ↦ C.trans u α w ∧ ¬ E u α w) C.start x) :
    ∃ i : ι,
      ReachableFrom (fun u α w ↦ C.trans u α w ∧ ¬ E u α w) C.start (starts i) ∧
      BodyVert C (starts i) (entries i) x := by
  induction hxC with
  | refl => exact (hxnot (reachableFrom_self _ _)).elim
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨α, hbc⟩
    by_cases hb : ReachableFrom (fun u α w ↦ C.trans u α w ∧ ¬ E u α w) C.start b
    · have hEbc : E b α c := by by_contra hnot; exact hxnot (hb.step ⟨hbc, hnot⟩)
      obtain ⟨i, hi⟩ := (hE b α c).mp hEbc
      obtain ⟨rfl, _⟩ := hentry i b α c hi
      exact ⟨i, hb, BodyVert.base hi fun heq ↦ by subst heq; exact hxnot hb⟩
    · obtain ⟨i, hsi, hbody⟩ := ih hb
      exact ⟨i, hsi, BodyVert.step hbody hbc fun heq ↦ by subst heq; exact hxnot hsi⟩

private lemma keepAfterElim_mono {C : OneChart V A}
    {E₁ E₂ : V → Option A → V → Prop} (hsub : ∀ u α w, E₁ u α w → E₂ u α w)
    {v : V} (hv : keepAfterElim C E₂ v) : keepAfterElim C E₁ v := by
  rcases hv with hr | hnr
  · exact Or.inl (reachableFrom_mono
      (fun _ _ _ ⟨ht, hn⟩ ↦ ⟨ht, fun h ↦ hn (hsub _ _ _ h)⟩) hr)
  · exact Or.inr hnr

private lemma keepAfterElim_elimSet_start {C : OneChart V A}
    (s : MultiStepElim C) (i : Fin s.n) :
    keepAfterElim C s.elimSet (s.loops i).start := by
  by_contra hnot
  unfold keepAfterElim at hnot; push Not at hnot
  obtain ⟨hnotreach, hreach⟩ := hnot
  obtain ⟨j, _, hbody⟩ := bodyVert_of_not_keepAfterElim
    (fun k ↦ (s.loops k).start) (fun k ↦ (s.loops k).entry)
    (fun k ↦ (s.loops k).entry_sub) s.elimSet (fun _ _ _ ↦ Iff.rfl) hreach hnotreach
  by_cases hij : i = j
  · subst hij; exact hbody.ne rfl
  · exact s.disjoint_start_body i j hij hbody

private lemma loopSubOneChart_all_kept {C : OneChart V A} {s : MultiStepElim C}
    {j j0 : Fin s.n} (hj0 : j ≠ j0) :
    let L₀ := s.loops j0; let L := s.loops j
    ∀ f : ℕ → { v : V // v = L.start ∨ BodyVert C L.start L.entry v },
      f 0 = ⟨L.start, Or.inl rfl⟩ →
      (∀ n, ∃ α, (loopSubOneChart C L.start L.entry L.entry_sub).trans (f n) α (f (n + 1))) →
      (∀ n, keepAfterElim C L₀.entry (f n).1) ∧
      (∀ n α, (loopSubOneChart C L.start L.entry L.entry_sub).trans (f n) α (f (n + 1)) →
        (elimEdges C L₀.entry).trans (f n).1 α (f (n + 1)).1) := by
  intro L₀ L f hf0 hf
  have hkeepStart : keepAfterElim C L₀.entry L.start :=
    keepAfterElim_mono (fun _ _ _ h ↦ ⟨j0, h⟩) (keepAfterElim_elimSet_start s j)
  have hstepEdge : ∀ m α,
      (loopSubOneChart C L.start L.entry L.entry_sub).trans (f m) α (f (m + 1)) →
      C.trans (f m).1 α (f (m + 1)).1 ∧ ¬ L₀.entry (f m).1 α (f (m + 1)).1 := by
    intro m α htr
    rcases htr with ⟨hust, he⟩ | ⟨hub, hc⟩
    · refine ⟨by rw [hust]; exact (L.entry_sub _ _ _ he).2, fun he0 ↦ ?_⟩
      rw [hust] at he0; exact s.disjoint_entry j0 j hj0.symm _ α _ ⟨he0, he⟩
    · refine ⟨hc, fun he0 ↦ ?_⟩
      rw [(L₀.entry_sub _ _ _ he0).1] at hub; exact s.disjoint_start_body j0 j hj0.symm hub
  have hstepC : ∀ m, ∃ α,
      C.trans (f m).1 α (f (m + 1)).1 ∧ ¬ L₀.entry (f m).1 α (f (m + 1)).1 := fun m ↦
    let ⟨α, htr⟩ := hf m; ⟨α, hstepEdge m α htr⟩
  have hkeepAll : ∀ m, keepAfterElim C L₀.entry (f m).1 := by
    rcases hkeepStart with hrStart | hnrStart
    · intro m; refine Or.inl ?_
      induction m with
      | zero => simpa [congrArg Subtype.val hf0] using hrStart
      | succ m ih => obtain ⟨α, hcm, hnem⟩ := hstepC m; exact ih.step ⟨hcm, hnem⟩
    · have hret : ∀ m, ∃ p ≥ m, (f p).1 = L.start := by
        intro m
        induction m with
        | zero => exact ⟨0, le_rfl, congrArg Subtype.val hf0⟩
        | @succ m ih =>
          obtain ⟨p, hpm, hfp⟩ := ih
          rcases Nat.lt_or_eq_of_le hpm with hlt | rfl
          · exact ⟨p, hlt, hfp⟩
          · obtain ⟨q, _, hfq⟩ := L.isLoop.2.1 (fun t ↦ f (m + t)) (Subtype.ext hfp)
              (fun t ↦ hf (m + t))
            exact ⟨m + q, by omega, congrArg Subtype.val hfq⟩
      have hmpC : ∀ m d, ReachableFrom C.trans (f m).1 (f (m + d)).1 := fun m d ↦ by
        induction d with
        | zero => exact reachableFrom_self _ _
        | succ d ihd =>
          obtain ⟨α, hcd, _⟩ := hstepC (m + d)
          exact ReachableFrom.step ihd (by simpa [Nat.add_assoc] using hcd)
      intro m; refine Or.inr fun hrm ↦ hnrStart ?_
      obtain ⟨p, hmp, hfp⟩ := hret m
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmp
      have hmC := hmpC m d
      rw [← hd, hfp] at hmC
      exact hrm.trans hmC
  refine ⟨hkeepAll, fun n α htr ↦ ?_⟩
  obtain ⟨hc, hne⟩ := hstepEdge n α htr
  exact ⟨hkeepAll n, hkeepAll (n + 1), hc, hne⟩

private lemma bodyVert_mono {C₁ C₂ : OneChart V A}
    {start : V} {e₁ e₂ : V → Option A → V → Prop}
    (he : ∀ u α w, e₁ u α w → e₂ u α w) (hc : ∀ u α w, C₁.trans u α w → C₂.trans u α w)
    {v : V} (hv : BodyVert C₁ start e₁ v) : BodyVert C₂ start e₂ v := by
  induction hv with
  | base h1 hne => exact BodyVert.base (he _ _ _ h1) hne
  | step _ htr hne ih => exact BodyVert.step ih (hc _ _ _ htr) hne

private lemma fin_pred_lift {k n : ℕ} (hn : n = k + 2) (i : Fin n) (hi0 : i ≠ ⟨0, by omega⟩) :
    ∃ j : Fin (k + 1), (⟨j.1 + 1, by omega⟩ : Fin n) = i :=
  have hi_ne : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
  ⟨⟨i.1 - 1, by have := i.isLt; omega⟩, Fin.ext (by dsimp only; omega)⟩

private lemma loopElimMultiStep_of_succ :
    ∀ k : ℕ, ∀ {C' : OneChart V A} (s : MultiStepElim C'),
      s.n = k + 1 → Relation.TransGen LoopElimStep C' s.nextChart
  | 0, C', s, hn => by
    refine Relation.TransGen.single ⟨s.loops ⟨0, by omega⟩, ?_⟩
    unfold MultiStepElim.nextChart; congr 1; funext u α w
    exact propext ⟨fun ⟨i, hi⟩ ↦ by
        rwa [show i = ⟨0, by omega⟩ from Fin.ext (by have := i.isLt; omega)] at hi,
      fun h ↦ ⟨⟨0, by omega⟩, h⟩⟩
  | k + 1, C', s, hn => by
    let j0 : Fin s.n := ⟨0, by omega⟩
    let L₀ := s.loops j0
    let C₁ := elimEdges C' L₀.entry
    have hstep₀ : LoopElimStep C' C₁ := ⟨L₀, rfl⟩
    let liftIdx : Fin (k + 1) → Fin s.n := fun j ↦ ⟨j.1 + 1, by omega⟩
    have hne0 : ∀ j : Fin (k + 1), liftIdx j ≠ j0 := fun j h ↦ by
      have := congrArg Fin.val h; dsimp only [liftIdx, j0] at this; omega
    have hlift_inj : Function.Injective liftIdx := fun j₁ j₂ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp only [liftIdx] at this; omega)
    let entry' : Fin (k + 1) → V → Option A → V → Prop :=
      fun j u α w ↦ (s.loops (liftIdx j)).entry u α w ∧ C₁.trans u α w
    have hentry'_sub : ∀ j u α w, entry' j u α w →
        u = (s.loops (liftIdx j)).start ∧ C₁.trans u α w :=
      fun j u α w ⟨he, hc⟩ ↦ ⟨((s.loops (liftIdx j)).entry_sub u α w he).1, hc⟩
    have hL'_build : ∀ j : Fin (k + 1),
        (∃ α w, entry' j (s.loops (liftIdx j)).start α w) ∧
        IsLoopOneChart (loopSubOneChart C₁ (s.loops (liftIdx j)).start (entry' j)
          (hentry'_sub j)) := by
      intro j; let L := s.loops (liftIdx j)
      obtain ⟨f, hf0, hf⟩ := L.isLoop.1
      obtain ⟨_, hktrans⟩ := loopSubOneChart_all_kept (hne0 j) f hf0 hf
      have hne_entry : ∃ α w, entry' j L.start α w := by
        obtain ⟨α, htr0⟩ := hf 0; have hc1 := hktrans 0 α htr0
        rcases htr0 with ⟨_, he⟩ | ⟨hub, _⟩
        · rw [congrArg Subtype.val hf0] at hc1; exact ⟨α, (f 1).1, he, hc1⟩
        · rw [congrArg Subtype.val hf0] at hub; exact (hub.ne rfl).elim
      have hvert_in : ∀ n, (f n).1 = L.start ∨ BodyVert C₁ L.start (entry' j) (f n).1 := by
        intro n; induction n with
        | zero => exact Or.inl (congrArg Subtype.val hf0)
        | succ n ih =>
          by_cases hst : (f (n + 1)).1 = L.start
          · exact Or.inl hst
          · obtain ⟨α, htr⟩ := hf n; have hc1 := hktrans n α htr
            rcases ih with hfn | hfn
            · rcases htr with ⟨_, he⟩ | ⟨hub, _⟩
              · rw [hfn] at hc1; exact Or.inr (BodyVert.base ⟨he, hc1⟩ hst)
              · rw [hfn] at hub; exact (hub.ne rfl).elim
            · exact Or.inr (BodyVert.step hfn hc1 hst)
      let f' : ℕ → { v : V // v = L.start ∨ BodyVert C₁ L.start (entry' j) v } :=
        fun n ↦ ⟨(f n).1, hvert_in n⟩
      have hf'0 : f' 0 = ⟨L.start, Or.inl rfl⟩ := by
        have h : (f 0).1 = L.start := congrArg Subtype.val hf0; exact Subtype.ext h
      have hf' : ∀ n, ∃ α,
          (loopSubOneChart C₁ L.start (entry' j) (hentry'_sub j)).trans (f' n) α (f' (n + 1)) := by
        intro n; obtain ⟨α, htr⟩ := hf n; have hc1 := hktrans n α htr; refine ⟨α, ?_⟩
        rcases hvert_in n with hfn | hfn
        · rcases htr with ⟨_, he⟩ | ⟨hub, _⟩
          · rw [hfn] at hc1; exact Or.inl ⟨hfn, he, hc1⟩
          · rw [hfn] at hub; exact (hub.ne rfl).elim
        · exact Or.inr ⟨hfn, hc1⟩
      have toC' := fun {v} ↦ bodyVert_mono (C₁ := C₁) (C₂ := C') (start := L.start)
        (e₁ := entry' j) (e₂ := L.entry) (fun _ _ _ h ↦ h.1) (fun _ _ _ h ↦ h.2.2.1) (v := v)
      refine ⟨hne_entry, ⟨f', hf'0, hf'⟩, fun g hg0 hg ↦ ?_, fun v hv ↦ ?_⟩
      · have hg0' : (g 0).1 = L.start := congrArg Subtype.val hg0
        obtain ⟨n, hnpos, hnEq⟩ := L.isLoop.2.1 (fun t ↦ ⟨(g t).1, (g t).2.imp_right toC'⟩)
          (Subtype.ext hg0') (fun t ↦ by
            obtain ⟨α, htr⟩ := hg t; refine ⟨α, ?_⟩
            rcases htr with ⟨hgs, ⟨he, _⟩⟩ | ⟨hgb, (hc1 : C₁.trans _ _ _)⟩
            · exact Or.inl ⟨hgs, he⟩
            · exact Or.inr ⟨toC' hgb, hc1.2.2.1⟩)
        have hnEq' : (g n).1 = L.start := congrArg Subtype.val hnEq
        exact ⟨n, hnpos, Subtype.ext hnEq'⟩
      · have hveq : v.1 = L.start :=
          congrArg Subtype.val (L.isLoop.2.2 ⟨v.1, v.2.imp_right toC'⟩ hv.2)
        exact Subtype.ext hveq
    let s' : MultiStepElim C₁ :=
      { n := k + 1, hn := Nat.succ_pos k
        loops := fun j ↦
          { start := (s.loops (liftIdx j)).start
            entrySet := { t | entry' j t.1 t.2.1 t.2.2 }
            entry_nonempty := (hL'_build j).1, entry_sub := hentry'_sub j
            isLoop := (hL'_build j).2 }
        disjoint_entry := fun i j hij u α w ⟨hi, hj⟩ ↦
          s.disjoint_entry (liftIdx i) (liftIdx j) (hlift_inj.ne hij) u α w ⟨hi.1, hj.1⟩
        disjoint_start_body := fun i j hij hbody ↦
          s.disjoint_start_body (liftIdx i) (liftIdx j) (hlift_inj.ne hij)
            (bodyVert_mono (fun _ _ _ h ↦ h.1) (fun _ _ _ (h : C₁.trans _ _ _) ↦ h.2.2.1) hbody) }
    have hreach_eq : ∀ x : V,
        ReachableFrom (fun u α w ↦ C'.trans u α w ∧
          ¬ (L₀.entry u α w ∨ s'.elimSet u α w)) C'.start x ↔
        ReachableFrom (fun u α w ↦ C'.trans u α w ∧ ¬ s.elimSet u α w) C'.start x := by
      intro x; constructor
      · intro h; induction h with
        | refl => exact reachableFrom_self _ _
        | @tail b c _ hstep ih =>
          rcases hstep with ⟨α, hc, hnot⟩
          have hn0 : ¬ L₀.entry b α c := fun h0 ↦ hnot (Or.inl h0)
          have hns' : ¬ s'.elimSet b α c := fun hs' ↦ hnot (Or.inr hs')
          have hb1 : ReachableFrom (fun u α w ↦ C'.trans u α w ∧ ¬ L₀.entry u α w) C'.start b :=
            reachableFrom_mono (fun _ _ _ ⟨h1, h2⟩ ↦ ⟨h1, fun hs ↦ h2 ⟨j0, hs⟩⟩) ih
          have hc1_edge : C₁.trans b α c := ⟨Or.inl hb1, Or.inl (hb1.step ⟨hc, hn0⟩), hc, hn0⟩
          refine ih.step ⟨hc, fun ⟨i, hi⟩ ↦ ?_⟩
          by_cases hi0 : i = j0
          · subst hi0; exact hn0 hi
          · obtain ⟨j, hj⟩ := fin_pred_lift hn i hi0; rw [← hj] at hi
            exact hns' ⟨j, hi, hc1_edge⟩
      · refine reachableFrom_mono (fun u α w ⟨hc, hns⟩ ↦ ⟨hc, fun hor ↦ ?_⟩)
        rcases hor with h0 | ⟨j, hj, _⟩
        · exact hns ⟨j0, h0⟩
        · exact hns ⟨liftIdx j, hj⟩
    have hnext : s'.nextChart = s.nextChart := by
      change elimEdges C₁ s'.elimSet = elimEdges C' s.elimSet; rw [elimEdges_elimEdges]
      have hkeep_eq : ∀ x, keepAfterElim C' (fun u α w ↦ L₀.entry u α w ∨ s'.elimSet u α w) x ↔
          keepAfterElim C' s.elimSet x := fun x ↦ by simp only [keepAfterElim, hreach_eq]
      refine oneChart_eq_of_fields rfl (Set.ext ?_)
        (Set.ext fun u ↦ by simp only [elimEdges, Set.mem_ofPred_eq, hkeep_eq])
      rintro ⟨u, α, w⟩; simp only [elimEdges, Set.mem_ofPred_eq, hkeep_eq]; constructor
      · rintro ⟨hu, hw, hc, hnor⟩; refine ⟨hu, hw, hc, fun ⟨i, hi⟩ ↦ hnor ?_⟩
        by_cases hi0 : i = j0
        · subst hi0; exact Or.inl hi
        · obtain ⟨j, hj⟩ := fin_pred_lift hn i hi0
          by_cases h0 : L₀.entry u α w
          · exact Or.inl h0
          · exact Or.inr ⟨j, by rwa [← hj] at hi, keepAfterElim_mono (fun _ _ _ h ↦ ⟨j0, h⟩) hu,
              keepAfterElim_mono (fun _ _ _ h ↦ ⟨j0, h⟩) hw, hc, h0⟩
      · rintro ⟨hu, hw, hc, hns⟩; refine ⟨hu, hw, hc, fun hor ↦ hns ?_⟩
        rcases hor with h0 | ⟨j, hj, _⟩
        · exact ⟨j0, h0⟩
        · exact ⟨liftIdx j, hj⟩
    rw [← hnext]; exact Relation.TransGen.head hstep₀ (loopElimMultiStep_of_succ k s' rfl)

/-- Every multi-step loop elimination can be realized as a nonempty sequence of single-step
loop eliminations (`⇒_elim ⊆ →_elim⁺`). -/
theorem loopElimMultiStep_subset_transGen_loopElimStep {C C' : OneChart V A}
    (h : LoopElimMultiStep C C') : Relation.TransGen LoopElimStep C C' := by
  obtain ⟨s, rfl⟩ := h
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt s.hn)
  exact loopElimMultiStep_of_succ k s hk

/-- The reflexive-transitive closures of single-step loop elimination and multi-step loop
elimination coincide (`→_elim^* = ⇒_elim^*`). -/
theorem loopElimStep_reflTransGen_iff_loopElimMultiStep {C C' : OneChart V A} :
    Relation.ReflTransGen LoopElimStep C C' ↔
      Relation.ReflTransGen LoopElimMultiStep C C' := by
  constructor
  · exact reflTransGen_mono (fun _ _ h ↦ h.loopElimMultiStep)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact ih.trans (loopElimMultiStep_subset_transGen_loopElimStep hstep).to_reflTransGen

end Elimination

section LEEAndWitnesses

variable {V : Type u} {A : Type v}

/-- An *entry/body labeling* of a $1$-chart `C` attaches a natural-number marking label to every
transition: positive marks `n > 0` identify loop-entry transitions (eliminated at step `n`),
while mark `0` identifies body transitions. -/
@[ext]
structure EntryBodyLabeling (C : OneChart V A) where
  /-- Marking label attached to transitions `(u, α, w)`. -/
  mark : V → Option A → V → ℕ

namespace EntryBodyLabeling

/-- Marked transition `(u, α, w)` in `C` with positive mark (`0 < L.mark u α w`). -/
@[expose] def entryTrans {C : OneChart V A} (L : EntryBodyLabeling C)
    (u : V) (α : Option A) (w : V) : Prop :=
  C.trans u α w ∧ 0 < L.mark u α w

/-- Marked transition `(u, α, w)` in `C` with mark `0` (body transition). -/
@[expose] def bodyTrans {C : OneChart V A} (L : EntryBodyLabeling C)
    (u : V) (α : Option A) (w : V) : Prop :=
  C.trans u α w ∧ L.mark u α w = 0

/-- Marked loop-entry transition `(u, α, w)` in `C` with specific positive mark `n > 0`. -/
@[expose] def loopEntryTrans {C : OneChart V A} (L : EntryBodyLabeling C) (n : ℕ)
    (u : V) (α : Option A) (w : V) : Prop :=
  C.trans u α w ∧ L.mark u α w = n ∧ 0 < n

/-- Binary entry-step relation on `V`: `u` has some positively marked `C`-transition to `w`. -/
@[expose] def entryStep {C : OneChart V A} (L : EntryBodyLabeling C) (u w : V) : Prop :=
  ∃ α : Option A, C.trans u α w ∧ 0 < L.mark u α w

/-- Binary body-step relation `u →_bo w` on `V`: `u` has some mark-`0` `C`-transition to `w`. -/
@[expose] def bodyStep {C : OneChart V A} (L : EntryBodyLabeling C) (u w : V) : Prop :=
  ∃ α : Option A, C.trans u α w ∧ L.mark u α w = 0

/-- Characterization of positively marked entry transitions in `EntryBodyLabeling`. -/
@[grind =] lemma entryTrans_iff {C : OneChart V A} (L : EntryBodyLabeling C)
    {u : V} {α : Option A} {w : V} :
    L.entryTrans u α w ↔ C.trans u α w ∧ 0 < L.mark u α w := Iff.rfl

/-- Characterization of zero-marked body transitions in `EntryBodyLabeling`. -/
@[grind =] lemma bodyTrans_iff {C : OneChart V A} (L : EntryBodyLabeling C)
    {u : V} {α : Option A} {w : V} :
    L.bodyTrans u α w ↔ C.trans u α w ∧ L.mark u α w = 0 := Iff.rfl

@[grind =] lemma loopEntryTrans_iff {C : OneChart V A} (L : EntryBodyLabeling C) {n : ℕ}
    {u : V} {α : Option A} {w : V} :
    L.loopEntryTrans n u α w ↔ C.trans u α w ∧ L.mark u α w = n ∧ 0 < n := Iff.rfl

@[grind =] lemma entryStep_iff {C : OneChart V A} (L : EntryBodyLabeling C) {u w : V} :
    L.entryStep u w ↔ ∃ α : Option A, C.trans u α w ∧ 0 < L.mark u α w := Iff.rfl

@[grind =] lemma bodyStep_iff {C : OneChart V A} (L : EntryBodyLabeling C) {u w : V} :
    L.bodyStep u w ↔ ∃ α : Option A, C.trans u α w ∧ L.mark u α w = 0 := Iff.rfl

/-- An entry/body labeling `L` is *guarded* if no silent ($1$-)transition carries a positive
loop-entry mark (`L.mark u none w = 0` for all $1$-transitions). -/
@[expose] def IsGuarded {C : OneChart V A} (L : EntryBodyLabeling C) : Prop :=
  ∀ u w : V, C.trans u none w → L.mark u none w = 0

@[grind =] lemma isGuarded_iff {C : OneChart V A} (L : EntryBodyLabeling C) :
    L.IsGuarded ↔ ∀ u w : V, C.trans u none w → L.mark u none w = 0 := Iff.rfl

/-- Two entry/body labelings of `C` induce the *same partition* into loop-entry transitions
(`0 < mark`) and body transitions (`mark = 0`) on all transitions of `C`. -/
@[expose] def SamePartition {C : OneChart V A} (L₁ L₂ : EntryBodyLabeling C) : Prop :=
  ∀ u α w, C.trans u α w → (L₁.mark u α w = 0 ↔ L₂.mark u α w = 0)

lemma SamePartition.refl {C : OneChart V A} (L : EntryBodyLabeling C) : L.SamePartition L :=
  fun _ _ _ _ ↦ Iff.rfl

lemma SamePartition.symm {C : OneChart V A} {L₁ L₂ : EntryBodyLabeling C}
    (h : L₁.SamePartition L₂) : L₂.SamePartition L₁ :=
  fun u α w htr ↦ (h u α w htr).symm

lemma SamePartition.trans {C : OneChart V A} {L₁ L₂ L₃ : EntryBodyLabeling C}
    (h₁ : L₁.SamePartition L₂) (h₂ : L₂.SamePartition L₃) : L₁.SamePartition L₃ :=
  fun u α w htr ↦ (h₁ u α w htr).trans (h₂ u α w htr)

lemma SamePartition.bodyTrans_iff {C : OneChart V A} {L₁ L₂ : EntryBodyLabeling C}
    (h : L₁.SamePartition L₂) {u : V} {α : Option A} {w : V} :
    L₁.bodyTrans u α w ↔ L₂.bodyTrans u α w :=
  ⟨fun ⟨htr, hm⟩ ↦ ⟨htr, (h u α w htr).mp hm⟩, fun ⟨htr, hm⟩ ↦ ⟨htr, (h u α w htr).mpr hm⟩⟩

lemma SamePartition.entryTrans_iff {C : OneChart V A} {L₁ L₂ : EntryBodyLabeling C}
    (h : L₁.SamePartition L₂) {u : V} {α : Option A} {w : V} :
    L₁.entryTrans u α w ↔ L₂.entryTrans u α w :=
  ⟨fun ⟨htr, hp⟩ ↦ ⟨htr, Nat.pos_of_ne_zero (mt (h u α w htr).mpr (Nat.ne_of_gt hp))⟩,
   fun ⟨htr, hp⟩ ↦ ⟨htr, Nat.pos_of_ne_zero (mt (h u α w htr).mp (Nat.ne_of_gt hp))⟩⟩

lemma SamePartition.bodyStep_iff {C : OneChart V A} {L₁ L₂ : EntryBodyLabeling C}
    (h : L₁.SamePartition L₂) {u w : V} : L₁.bodyStep u w ↔ L₂.bodyStep u w :=
  exists_congr (fun _ ↦ h.bodyTrans_iff)

lemma SamePartition.entryStep_iff {C : OneChart V A} {L₁ L₂ : EntryBodyLabeling C}
    (h : L₁.SamePartition L₂) {u w : V} : L₁.entryStep u w ↔ L₂.entryStep u w :=
  exists_congr (fun _ ↦ h.entryTrans_iff)

lemma SamePartition.isGuarded_iff {C : OneChart V A} {L₁ L₂ : EntryBodyLabeling C}
    (h : L₁.SamePartition L₂) : L₁.IsGuarded ↔ L₂.IsGuarded :=
  ⟨fun hg u w htr ↦ (h u none w htr).mp (hg u w htr),
   fun hg u w htr ↦ (h u none w htr).mpr (hg u w htr)⟩

end EntryBodyLabeling

/-- A finite multi-step loop-elimination run from `C` reaching a $1$-chart with no infinite
transition path. -/
inductive ElimTrace : OneChart V A → Type (max u v) where
  | nil {C : OneChart V A} (hno : C.NoInfinitePath) : ElimTrace C
  | cons {C : OneChart V A} (s : MultiStepElim C) (rest : ElimTrace s.nextChart) : ElimTrace C

namespace ElimTrace

/-- Final $1$-chart reached at the end of an elimination trace. -/
@[expose] def target : ∀ {C : OneChart V A}, ElimTrace C → OneChart V A
  | C, .nil _ => C
  | _, .cons _ rest => rest.target

/-- Every elimination trace reaches `t.target` by multi-step loop elimination. -/
theorem target_reachable : ∀ {C : OneChart V A} (t : ElimTrace C),
    Relation.ReflTransGen LoopElimMultiStep C t.target
  | _, .nil _ => Relation.ReflTransGen.refl
  | _, .cons s rest => Relation.ReflTransGen.head ⟨s, rfl⟩ rest.target_reachable

/-- The target $1$-chart of any elimination trace permits no infinite path. -/
theorem target_noInfinitePath : ∀ {C : OneChart V A} (t : ElimTrace C),
    t.target.NoInfinitePath
  | _, .nil hno => hno
  | _, .cons _ rest => rest.target_noInfinitePath

/-- Layeredness of an elimination trace relative to `banned`: no loop sub-$1$-chart eliminated in
this trace or its continuation starts at a vertex already marked as belonging to the body of an
earlier eliminated loop. -/
@[expose] def isLayeredFrom : ∀ {C : OneChart V A}, (V → Prop) → ElimTrace C → Prop
  | _, _, .nil _ => True
  | C, banned, .cons s rest =>
      (∀ i : Fin s.n, ¬ banned (s.loops i).start) ∧
      rest.isLayeredFrom
        (fun v ↦ banned v ∨ ∃ i : Fin s.n, BodyVert C (s.loops i).start (s.loops i).entry v)

/-- A trace `t` is *layered* (`isLayered`) if no eliminated loop sub-$1$-chart starts at a body
vertex of a previously eliminated loop sub-$1$-chart. -/
@[expose] def isLayered {C : OneChart V A} (t : ElimTrace C) : Prop :=
  t.isLayeredFrom (fun _ ↦ False)

/-- Numeric marking function associated with an elimination trace starting at step index `k`. -/
@[expose] noncomputable def markFrom :
    ∀ {C : OneChart V A}, ℕ → ElimTrace C → V → Option A → V → ℕ
  | _, _, .nil _, _, _, _ => 0
  | C, k, .cons s rest, u, α, w => by
      classical
      exact if C.trans u α w ∧ s.elimSet u α w then k else rest.markFrom (k + 1) u α w

/-- Entry/body labeling recording `t` with step numbering starting at `k`. -/
@[expose] noncomputable def toLabelingFrom {C : OneChart V A} (t : ElimTrace C) (k : ℕ) :
    EntryBodyLabeling C :=
  ⟨t.markFrom k⟩

/-- Canonical entry/body labeling recording `t` (`1, 2, ...` for steps, `0` for body edges). -/
@[expose] noncomputable def toLabeling {C : OneChart V A} (t : ElimTrace C) : EntryBodyLabeling C :=
  t.toLabelingFrom 1

end ElimTrace

/-- A $1$-chart `C` satisfies *LEE* (loop existence and elimination) if multi-step (equivalently
single-step) loop elimination reaches a $1$-chart without infinite paths. -/
@[expose] def HasLEE (C : OneChart V A) : Prop :=
  ∃ C' : OneChart V A, Relation.ReflTransGen LoopElimMultiStep C C' ∧ C'.NoInfinitePath

/-- Equivalence between `HasLEE C` and nonemptiness of `ElimTrace C`. -/
theorem hasLEE_iff_nonempty_elimTrace {C : OneChart V A} :
    HasLEE C ↔ Nonempty (ElimTrace C) := by
  constructor
  · rintro ⟨C', hreach, hno⟩
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨ElimTrace.nil hno⟩
    | head hstep _ ih =>
      obtain ⟨s, rfl⟩ := hstep; obtain ⟨rest⟩ := ih; exact ⟨ElimTrace.cons s rest⟩
  · rintro ⟨t⟩; exact ⟨t.target, t.target_reachable, t.target_noInfinitePath⟩

/-- A $1$-chart `C` satisfies *LLEE* (layered LEE) if it admits a layered elimination trace. -/
@[expose] def HasLLEE (C : OneChart V A) : Prop :=
  ∃ t : ElimTrace C, t.isLayered

/-- An entry/body labeling `L` of `C` is a *LLEE-witness* if it is the recording `t.toLabeling`
of some layered elimination trace `t : ElimTrace C`. -/
@[expose] def IsLLEEWitness (C : OneChart V A) (L : EntryBodyLabeling C) : Prop :=
  ∃ t : ElimTrace C, t.isLayered ∧ L = t.toLabeling

/-- A *guarded LLEE-witness* of `C` is a LLEE-witness whose positive-marked transitions are all
proper actions (`L.IsGuarded`). -/
@[expose] def IsGuardedLLEEWitness (C : OneChart V A) (L : EntryBodyLabeling C) : Prop :=
  IsLLEEWitness C L ∧ L.IsGuarded

/-- A $1$-chart `C` has *guarded LLEE* if it admits a guarded LLEE-witness. -/
@[expose] def HasGuardedLLEE (C : OneChart V A) : Prop :=
  ∃ L : EntryBodyLabeling C, IsGuardedLLEEWitness C L

/-- Vertices `v` reachable from a positively marked entry step out of `u` along zero or more
body steps in `L` without revisiting `u`. -/
inductive LoopBodyPath {C : OneChart V A} (L : EntryBodyLabeling C) (u : V) : V → Prop
  | base {w : V} : L.entryStep u w → w ≠ u → LoopBodyPath L u w
  | step {x w : V} : LoopBodyPath L u x → L.bodyStep x w → w ≠ u → LoopBodyPath L u w

lemma LoopBodyPath.ne {C : OneChart V A} {L : EntryBodyLabeling C} {u v : V}
    (h : LoopBodyPath L u v) : v ≠ u := by
  cases h with | base _ hne | step _ _ hne => exact hne

/-- The *descends-in-loop-to* relation `u ↷ v` (`DescendsInLoopTo L u v`) defined by `L`:
there is a loop-entry transition from `u` followed by zero or more body steps to `v` without
revisiting `u`. -/
@[expose] def DescendsInLoopTo {C : OneChart V A} (L : EntryBodyLabeling C) (u v : V) : Prop :=
  LoopBodyPath L u v

/-- Definitional expansion of `PaperLib.Bisimulation.OneChart.DescendsInLoopTo`. -/
lemma descendsInLoopTo_def {C : OneChart V A} (L : EntryBodyLabeling C) (u v : V) :
    DescendsInLoopTo L u v = LoopBodyPath L u v := rfl

/-- Unfolding characterization of `PaperLib.Bisimulation.OneChart.DescendsInLoopTo`. -/
@[simp, grind =]
theorem descendsInLoopTo_iff {C : OneChart V A} {L : EntryBodyLabeling C} {u v : V} :
    DescendsInLoopTo L u v ↔ LoopBodyPath L u v := Iff.rfl

private lemma loopBodyPath_samePartition {C : OneChart V A} {L₁ L₂ : EntryBodyLabeling C}
    (h : L₁.SamePartition L₂) {u v : V} (hp : LoopBodyPath L₁ u v) : LoopBodyPath L₂ u v := by
  induction hp with
  | base h1 hne => exact LoopBodyPath.base (h.entryStep_iff.mp h1) hne
  | step _ hb hne ih => exact LoopBodyPath.step ih (h.bodyStep_iff.mp hb) hne

lemma EntryBodyLabeling.SamePartition.descendsInLoopTo_iff {C : OneChart V A}
    {L₁ L₂ : EntryBodyLabeling C} (h : L₁.SamePartition L₂) {u v : V} :
    DescendsInLoopTo L₁ u v ↔ DescendsInLoopTo L₂ u v :=
  ⟨loopBodyPath_samePartition h, loopBodyPath_samePartition h.symm⟩

private lemma markFrom_pos_of_trans {C : OneChart V A} :
    ∀ (t : ElimTrace C) {k : ℕ} {u : V} {α : Option A} {w : V},
      0 < t.markFrom k u α w → C.trans u α w
  | .nil _, _, _, _, _, h => by simp [ElimTrace.markFrom] at h
  | .cons s rest, k, u, α, w, h => by
    classical
    simp only [ElimTrace.markFrom] at h
    split_ifs at h with hif
    · exact hif.1
    · exact (markFrom_pos_of_trans rest h).2.2.1

private lemma entryStep_false_of_banned {C : OneChart V A} :
    ∀ (t : ElimTrace C) {banned : V → Prop}, t.isLayeredFrom banned →
      ∀ {k : ℕ}, 0 < k → ∀ {u w : V}, banned u → ¬ (t.toLabelingFrom k).entryStep u w
  | .nil _, _, _, _, _, _, _, _, h => by
    rcases h with ⟨α, _, hpos⟩
    simp [ElimTrace.toLabelingFrom, ElimTrace.markFrom] at hpos
  | .cons s rest, banned, hl, k, _, u, w, hban, ⟨α, htr, hpos⟩ => by
    classical
    simp only [ElimTrace.toLabelingFrom, ElimTrace.markFrom] at hpos
    split_ifs at hpos with hif
    · obtain ⟨i, hi⟩ := hif.2
      obtain ⟨rfl, _⟩ := (s.loops i).entry_sub u α w hi
      exact hl.1 i hban
    · have htr' : s.nextChart.trans u α w :=
        Classical.byContradiction fun hnt ↦ hnt (markFrom_pos_of_trans rest hpos)
      exact entryStep_false_of_banned rest hl.2 (Nat.succ_pos k) (Or.inl hban) ⟨α, htr', hpos⟩

private lemma transGen_split_or_avoid {X : Type*} {r : X → X → Prop} {u : X} :
    ∀ {a b : X}, Relation.TransGen r a b →
      (Relation.ReflTransGen r a u ∧ Relation.ReflTransGen r u b) ∨
      (Relation.TransGen (fun x y ↦ r x y ∧ y ≠ u) a b)
  | _, _, h => by
    induction h with
    | @single b hab =>
      by_cases hb : b = u
      · subst hb; exact Or.inl ⟨Relation.ReflTransGen.single hab, Relation.ReflTransGen.refl⟩
      · exact Or.inr (Relation.TransGen.single ⟨hab, hb⟩)
    | @tail b c _ hbc ih =>
      rcases ih with ⟨hau, hub⟩ | hav
      · exact Or.inl ⟨hau, hub.tail hbc⟩
      · by_cases hc : c = u
        · subst hc
          exact Or.inl ⟨(transGen_mono (fun _ _ h' ↦ h'.1) hav).to_reflTransGen.tail hbc,
            Relation.ReflTransGen.refl⟩
        · exact Or.inr (hav.tail ⟨hbc, hc⟩)

private lemma bodyVert_finite_walk {C : OneChart V A} {start : V}
    {entry : V → Option A → V → Prop}
    (hentry : ∀ u α w, entry u α w → u = start ∧ C.trans u α w)
    {v : V} (hv : BodyVert C start entry v) :
    ∃ m > 0, ∃ g : ℕ → { x : V // x = start ∨ BodyVert C start entry x },
      g 0 = ⟨start, Or.inl rfl⟩ ∧ (g m).1 = v ∧
      (∀ t < m, ∃ α, (loopSubOneChart C start entry hentry).trans (g t) α (g (t + 1))) ∧
      (∀ t, 0 < t → t ≤ m → (g t).1 ≠ start) := by
  induction hv with
  | @base α w h1 hne =>
    refine ⟨1, Nat.one_pos,
      fun t ↦ if t = 0 then ⟨start, Or.inl rfl⟩ else ⟨w, Or.inr (.base h1 hne)⟩,
      rfl, rfl, ?_, ?_⟩
    · intro t ht; obtain rfl : t = 0 := (by omega); exact ⟨α, Or.inl ⟨rfl, h1⟩⟩
    · intro t ht0 ht1; obtain rfl : t = 1 := (by omega); exact hne
  | @step u α w hu htr hne ih =>
    obtain ⟨m, _, g, hg0, hgm, hgstep, hgne⟩ := ih
    let v_w : { x : V // x = start ∨ BodyVert C start entry x } :=
      ⟨w, Or.inr (BodyVert.step hu htr hne)⟩
    refine ⟨m + 1, Nat.succ_pos m, fun t ↦ if t ≤ m then g t else v_w,
      by simp [hg0], by simp [v_w], fun t ht ↦ ?_, fun t ht0 htm1 ↦ ?_⟩
    · by_cases htm : t < m
      · simpa [show t ≤ m by omega, show t + 1 ≤ m by omega] using hgstep t htm
      · obtain rfl : t = m := by omega
        simp only [le_refl, ↓reduceIte, show ¬ (t + 1 ≤ t) by omega]
        exact ⟨α, Or.inr ⟨by simpa [hgm] using hu, by simpa [hgm] using htr⟩⟩
    · by_cases htm : t ≤ m
      · simpa [htm] using hgne t ht0 htm
      · obtain rfl : t = m + 1 := (by omega); simpa [show ¬ (m + 1 ≤ m) by omega] using hne

private lemma keepAfterElim_of_closedWalk {C : OneChart V A} (s : MultiStepElim C)
    {r : V → V → Prop} (hr : ∀ x y, r x y → ∃ α, C.trans x α y ∧ ¬ s.elimSet x α y)
    {v : V} (hv : Relation.TransGen r v v) : keepAfterElim C s.elimSet v := by
  by_contra hnot
  unfold keepAfterElim at hnot; push Not at hnot
  obtain ⟨hnotreach, hreach⟩ := hnot
  obtain ⟨i, _, hbody⟩ := bodyVert_of_not_keepAfterElim (fun k ↦ (s.loops k).start)
    (fun k ↦ (s.loops k).entry) (fun k ↦ (s.loops k).entry_sub) s.elimSet
    (fun _ _ _ ↦ Iff.rfl) hreach hnotreach
  let L := s.loops i
  rcases transGen_split_or_avoid (u := L.start) hv with ⟨hvu, huv⟩ | havoid
  · have hstartC : ReachableFrom C.trans C.start L.start :=
      hreach.trans (reflTransGen_mono (fun x y hxy ↦ let ⟨α, hc, _⟩ := hr x y hxy; ⟨α, hc⟩) hvu)
    have hstartE : ReachableFrom (fun u α w ↦ C.trans u α w ∧ ¬ s.elimSet u α w)
        C.start L.start := Or.elim (keepAfterElim_elimSet_start s i) id (fun h ↦ (h hstartC).elim)
    exact hnotreach (hstartE.trans (reflTransGen_mono hr huv))
  · obtain ⟨f, hf0, hf⟩ := exists_infinite_of_transGen_self havoid
    obtain ⟨m, hm, g, hg0, hgm, hgstep, hgne⟩ := bodyVert_finite_walk L.entry_sub hbody
    have hvert_f : ∀ n, BodyVert C L.start L.entry (f n) := fun n ↦ by
      induction n with
      | zero => simpa [hf0] using hbody
      | succ n ih =>
        obtain ⟨hnr, hne⟩ := hf n; obtain ⟨α, hc, _⟩ := hr _ _ hnr
        exact BodyVert.step ih hc hne
    let h : ℕ → { x : V // x = L.start ∨ BodyVert C L.start L.entry x } :=
      fun t ↦ if t < m then g t else ⟨f (t - m), Or.inr (hvert_f (t - m))⟩
    have hhstep : ∀ t, ∃ α,
        (loopSubOneChart C L.start L.entry L.entry_sub).trans (h t) α (h (t + 1)) := by
      intro t
      by_cases htm : t + 1 < m
      · simpa [h, show t < m by omega, htm] using hgstep t (by omega)
      · by_cases htlt : t < m
        · obtain ⟨α, htr⟩ := hgstep t htlt
          have hgmeq : g (t + 1) = ⟨f 0, Or.inr (hvert_f 0)⟩ :=
            Subtype.ext (by simp [show t + 1 = m by omega, hgm, hf0])
          simpa [h, htlt, htm, show t + 1 - m = 0 by omega, ← hgmeq] using ⟨α, htr⟩
        · obtain ⟨α, hc, _⟩ := hr _ _ (hf (t - m)).1
          refine ⟨α, ?_⟩
          simp only [h, htlt, ↓reduceIte, show ¬ (t + 1 < m) by omega,
            show t + 1 - m = (t - m) + 1 by omega]
          exact Or.inr ⟨hvert_f (t - m), hc⟩
    obtain ⟨p, hppos, hpEq⟩ :=
      L.isLoop.2.1 h (Subtype.ext (by simp [h, hm, hg0]; rfl)) hhstep
    have hpVal : (h p).1 = L.start := congrArg Subtype.val hpEq
    by_cases hpm : p < m
    · exact hgne p hppos (Nat.le_of_lt hpm) (by simpa [h, hpm] using hpVal)
    · exact (hvert_f (p - m)).ne (by simpa [h, hpm] using hpVal)

private lemma transGen_head_decomp {X : Type*} {r : X → X → Prop} {a b : X}
    (h : Relation.TransGen r a b) : ∃ c : X, r a c ∧ Relation.ReflTransGen r c b := by
  induction h with
  | single h1 => exact ⟨_, h1, Relation.ReflTransGen.refl⟩
  | tail _ hlast ih =>
    obtain ⟨c, hac, hcb⟩ := ih; exact ⟨c, hac, Relation.ReflTransGen.tail hcb hlast⟩

private lemma transGen_cycle_restrict {X : Type*} {r : X → X → Prop} {v₀ : X} :
    ∀ {a b : X}, Relation.TransGen r a b →
      Relation.TransGen r v₀ a → Relation.TransGen r b v₀ →
      Relation.TransGen (fun x y ↦ r x y ∧ Relation.TransGen r v₀ x ∧
        Relation.TransGen r y v₀) a b
  | _, _, hab => by
    induction hab with
    | single h1 => intro hva hbv; exact Relation.TransGen.single ⟨h1, hva, hbv⟩
    | @tail b c hab hbc ih =>
      intro hva hcv
      exact Relation.TransGen.tail (ih hva (Relation.TransGen.head hbc hcv))
        ⟨hbc, Relation.TransGen.trans hva hab, hcv⟩

private lemma markFrom_cons_ne_zero_of_elimSet {C : OneChart V A} {s : MultiStepElim C}
    {rest : ElimTrace s.nextChart} {k : ℕ} (hk : 0 < k) {u : V} {α : Option A} {w : V}
    (htr : C.trans u α w) (hel : s.elimSet u α w) :
    (ElimTrace.cons s rest).markFrom k u α w ≠ 0 := by
  classical
  simp [ElimTrace.markFrom, htr, hel, Nat.ne_of_gt hk]

private lemma bodyStep_no_cycle_of_trace {C : OneChart V A} :
    ∀ (t : ElimTrace C) {k : ℕ}, 0 < k → ∀ v : V,
      ¬ Relation.TransGen (t.toLabelingFrom k).bodyStep v v
  | .nil hno, _, _, v, hcyc => by
    obtain ⟨f, _, hf⟩ := exists_infinite_of_transGen_self hcyc
    exact hno ⟨f, fun n ↦ let ⟨α, htr, _⟩ := hf n; ⟨α, htr⟩⟩
  | .cons s rest, k, hk, v, hcyc => by
    let L := (ElimTrace.cons s rest).toLabelingFrom k
    let r : V → V → Prop := fun x y ↦ L.bodyStep x y ∧
      Relation.TransGen L.bodyStep v x ∧ Relation.TransGen L.bodyStep y v
    have hrcyc : Relation.TransGen r v v := transGen_cycle_restrict hcyc hcyc hcyc
    have hr_prop : ∀ x y, r x y → ∃ α, C.trans x α y ∧ ¬ s.elimSet x α y := by
      rintro x y ⟨⟨α, htr, hmark⟩, _, _⟩
      exact ⟨α, htr, fun hel ↦ markFrom_cons_ne_zero_of_elimSet hk htr hel hmark⟩
    have hr_next : ∀ x y, r x y → (rest.toLabelingFrom (k + 1)).bodyStep x y := by
      rintro x y ⟨⟨α, htr, hmark⟩, hvx, hyv⟩
      have hxx : Relation.TransGen r x x := Relation.TransGen.trans
        (transGen_cycle_restrict (Relation.TransGen.head ⟨α, htr, hmark⟩ hyv) hvx hcyc)
        (transGen_cycle_restrict hvx hcyc (Relation.TransGen.head ⟨α, htr, hmark⟩ hyv))
      have hyy : Relation.TransGen r y y :=
        let hvy' : Relation.TransGen L.bodyStep v y := Relation.TransGen.tail hvx ⟨α, htr, hmark⟩
        Relation.TransGen.trans (transGen_cycle_restrict hyv hvy' hcyc)
          (transGen_cycle_restrict hvy' hcyc hyv)
      have hne : ¬ s.elimSet x α y := fun hel ↦ markFrom_cons_ne_zero_of_elimSet hk htr hel hmark
      have hnextMark : rest.markFrom (k + 1) x α y = 0 := by
        classical
        change (ElimTrace.cons s rest).markFrom k x α y = 0 at hmark
        simpa [ElimTrace.markFrom, htr, hne] using hmark
      exact ⟨α, ⟨keepAfterElim_of_closedWalk s hr_prop hxx,
        keepAfterElim_of_closedWalk s hr_prop hyy, htr, hne⟩, hnextMark⟩
    exact bodyStep_no_cycle_of_trace rest (Nat.succ_pos k) v (transGen_mono hr_next hrcyc)

private lemma LoopBodyPath.exists_entryStep {C : OneChart V A} {L : EntryBodyLabeling C}
    {u w : V} (hp : LoopBodyPath L u w) : ∃ z, L.entryStep u z := by
  induction hp with
  | base he _ => exact ⟨_, he⟩
  | step _ _ _ ih => exact ih

private lemma loopBodyPath_cases_elim {C : OneChart V A} {s : MultiStepElim C}
    {rest : ElimTrace s.nextChart} {k : ℕ} (hk : 0 < k) {u w : V}
    (hp : LoopBodyPath ((ElimTrace.cons s rest).toLabelingFrom k) u w) :
    (∃ i : Fin s.n, u = (s.loops i).start ∧
      BodyVert C (s.loops i).start (s.loops i).entry w) ∨
    (∃ u', (∃ α, C.trans u α u' ∧ 0 < rest.markFrom (k + 1) u α u' ∧ ¬ s.elimSet u α u') ∧
      u' ≠ u ∧
      Relation.ReflTransGen (fun x y ↦ ∃ α, C.trans x α y ∧ ¬ s.elimSet x α y ∧
        rest.markFrom (k + 1) x α y = 0 ∧ y ≠ u) u' w) := by
  induction hp with
  | @base w' he hne =>
    obtain ⟨α, htr, hpos⟩ := he
    by_cases hel : s.elimSet u α w'
    · obtain ⟨i, hi⟩ := hel; obtain ⟨hu, _⟩ := (s.loops i).entry_sub u α w' hi
      exact Or.inl ⟨i, hu, BodyVert.base (by simpa [hu] using hi) (by simpa [hu] using hne)⟩
    · have hpos' : 0 < rest.markFrom (k + 1) u α w' := by
        classical
        change 0 < (ElimTrace.cons s rest).markFrom k u α w' at hpos
        simpa [ElimTrace.markFrom, htr, hel] using hpos
      exact Or.inr ⟨w', ⟨α, htr, hpos', hel⟩, hne, Relation.ReflTransGen.refl⟩
  | @step x w' _ hb hne ih =>
    obtain ⟨α, htr, hmk0⟩ := hb
    have hnx : ¬ s.elimSet x α w' := fun hel ↦ markFrom_cons_ne_zero_of_elimSet hk htr hel hmk0
    have hrest0 : rest.markFrom (k + 1) x α w' = 0 := by
      classical
      change (ElimTrace.cons s rest).markFrom k x α w' = 0 at hmk0
      simpa [ElimTrace.markFrom, htr, hnx] using hmk0
    rcases ih with ⟨i, hu, hxbody⟩ | ⟨u', hu', hu'ne, hwalk⟩
    · exact Or.inl ⟨i, hu, BodyVert.step hxbody htr (by simpa [hu] using hne)⟩
    · exact Or.inr ⟨u', hu', hu'ne, hwalk.tail ⟨α, htr, hnx, hrest0, hne⟩⟩

private lemma descends_no_cycle_of_trace {C : OneChart V A} :
    ∀ (t : ElimTrace C) {banned : V → Prop}, t.isLayeredFrom banned →
      ∀ {k : ℕ}, 0 < k → ∀ v : V, ¬ Relation.TransGen (DescendsInLoopTo (t.toLabelingFrom k)) v v
  | .nil _, _, _, _, _, _, hcyc => by
    obtain ⟨w, hw, _⟩ := transGen_head_decomp hcyc
    obtain ⟨z, α, _, hpos⟩ := hw.exists_entryStep
    simp [ElimTrace.toLabelingFrom, ElimTrace.markFrom] at hpos
  | .cons s rest, _, hl, k, hk, v₀, hcyc => by
    let L := (ElimTrace.cons s rest).toLabelingFrom k
    let D := DescendsInLoopTo L
    let r_cyc : V → V → Prop := fun x y ↦ D x y ∧
      Relation.TransGen D v₀ x ∧ Relation.TransGen D y v₀
    have hrcyc : Relation.TransGen r_cyc v₀ v₀ := transGen_cycle_restrict hcyc hcyc hcyc
    let stepNoElim : V → V → Prop := fun x y ↦ ∃ α, C.trans x α y ∧ ¬ s.elimSet x α y
    have hr_elim : ∀ u w, r_cyc u w →
        ∃ u', (∃ α, C.trans u α u' ∧ 0 < rest.markFrom (k + 1) u α u' ∧ ¬ s.elimSet u α u') ∧
          u' ≠ u ∧
          Relation.ReflTransGen (fun x y ↦ ∃ α, C.trans x α y ∧ ¬ s.elimSet x α y ∧
            rest.markFrom (k + 1) x α y = 0 ∧ y ≠ u) u' w := by
      rintro u w ⟨hduw, _, hwv⟩
      obtain ⟨z, hwz, _⟩ := transGen_head_decomp hwv
      obtain ⟨z', α, htr, hpos⟩ := hwz.exists_entryStep
      rcases loopBodyPath_cases_elim hk hduw with ⟨i, _, hwbody⟩ | hright
      · exfalso
        by_cases hel : s.elimSet w α z'
        · obtain ⟨j, hj⟩ := hel; obtain ⟨hwst, _⟩ := (s.loops j).entry_sub w α z' hj
          by_cases hij : i = j
          · subst hij; exact hwbody.ne hwst
          · exact s.disjoint_start_body j i (Ne.symm hij) (by simpa [← hwst] using hwbody)
        · have hpos' : 0 < rest.markFrom (k + 1) w α z' := by
            classical
            change 0 < (ElimTrace.cons s rest).markFrom k w α z' at hpos
            simpa [ElimTrace.markFrom, htr, hel] using hpos
          exact entryStep_false_of_banned rest hl.2 (Nat.succ_pos k) (Or.inr ⟨i, hwbody⟩)
            ⟨α, markFrom_pos_of_trans rest hpos', hpos'⟩
      · exact hright
    have hr_walk : ∀ u w, r_cyc u w → Relation.TransGen stepNoElim u w := fun u w h ↦ by
      obtain ⟨u', ⟨α, htr, _, hne⟩, _, hwalk⟩ := hr_elim u w h
      exact Relation.TransGen.head' ⟨α, htr, hne⟩
        (reflTransGen_mono (fun _ _ ⟨β, h1, h2, _⟩ ↦ ⟨β, h1, h2⟩) hwalk)
    have hr_next : ∀ u w, r_cyc u w → DescendsInLoopTo (rest.toLabelingFrom (k + 1)) u w := by
      intro u w ⟨hduw, hvu, hwv⟩
      have hwv_cyc : Relation.TransGen r_cyc w v₀ :=
        transGen_cycle_restrict hwv (Relation.TransGen.tail hvu hduw) hcyc
      have hvu_cyc : Relation.TransGen r_cyc v₀ u :=
        transGen_cycle_restrict hvu hcyc (Relation.TransGen.head hduw hwv)
      have hflat : ∀ {a b}, Relation.TransGen (Relation.TransGen stepNoElim) a b →
          Relation.TransGen stepNoElim a b := fun h ↦ by
        induction h with | single h1 => exact h1 | tail _ h1 ih => exact ih.trans h1
      have hwu : Relation.TransGen stepNoElim w u :=
        hflat (transGen_mono hr_walk (hwv_cyc.trans hvu_cyc))
      obtain ⟨u', ⟨α, hu'tr, hu'pos, hu'ne⟩, hu'neq, hwalk⟩ := hr_elim u w ⟨hduw, hvu, hwv⟩
      let R' : V → V → Prop := fun x y ↦ ∃ α, C.trans x α y ∧ ¬ s.elimSet x α y ∧
        rest.markFrom (k + 1) x α y = 0 ∧ y ≠ u
      have hstep_R' : ∀ x y, R' x y → stepNoElim x y := fun _ _ ⟨β, h1, h2, _⟩ ↦ ⟨β, h1, h2⟩
      have hconcat : ∀ {a b c : V}, Relation.ReflTransGen stepNoElim a b →
          Relation.TransGen stepNoElim b c → Relation.TransGen stepNoElim a c := by
        intro a b c hab hbc
        induction hab using Relation.ReflTransGen.head_induction_on with
        | refl => exact hbc
        | head h1 _ ih => exact Relation.TransGen.head h1 ih
      have hkeep_between : ∀ z, Relation.TransGen stepNoElim u z →
          Relation.ReflTransGen stepNoElim z w → keepAfterElim C s.elimSet z := fun z huz hzw ↦
        keepAfterElim_of_closedWalk s (fun _ _ h' ↦ h') (hconcat hzw (hwu.trans huz))
      have hkeep_u : keepAfterElim C s.elimSet u :=
        keepAfterElim_of_closedWalk s (fun _ _ h' ↦ h') ((hr_walk u w ⟨hduw, hvu, hwv⟩).trans hwu)
      have hkeep_u' : keepAfterElim C s.elimSet u' := hkeep_between u'
        (Relation.TransGen.single ⟨α, hu'tr, hu'ne⟩) (reflTransGen_mono hstep_R' hwalk)
      have hl'_entry : (rest.toLabelingFrom (k + 1)).entryStep u u' :=
        ⟨α, ⟨hkeep_u, hkeep_u', hu'tr, hu'ne⟩, hu'pos⟩
      have hbuild : ∀ {z}, Relation.ReflTransGen R' u' z → Relation.ReflTransGen R' z w →
          LoopBodyPath (rest.toLabelingFrom (k + 1)) u z := by
        intro z huz hzw
        induction huz with
        | refl => exact LoopBodyPath.base hl'_entry hu'neq
        | @tail b c hub hbc ih =>
          have hbc' := hbc
          obtain ⟨β, htrb, hneb, hmkb, huc⟩ := hbc'
          have hkeep_b := hkeep_between b
            (Relation.TransGen.head' ⟨α, hu'tr, hu'ne⟩ (reflTransGen_mono hstep_R' hub))
            (reflTransGen_mono hstep_R' (Relation.ReflTransGen.head hbc hzw))
          have hkeep_c := hkeep_between c
            (Relation.TransGen.head' ⟨α, hu'tr, hu'ne⟩
              (reflTransGen_mono hstep_R' (hub.tail hbc)))
            (reflTransGen_mono hstep_R' hzw)
          exact LoopBodyPath.step (ih (Relation.ReflTransGen.head hbc hzw))
            ⟨β, ⟨hkeep_b, hkeep_c, htrb, hneb⟩, hmkb⟩ huc
      exact hbuild hwalk Relation.ReflTransGen.refl
    exact descends_no_cycle_of_trace rest hl.2 (Nat.succ_pos k) v₀ (transGen_mono hr_next hrcyc)

/-- A LLEE-witness permits no nonempty cycle of body steps (`v →_bo⁺ v`). -/
theorem IsLLEEWitness.bodyStep_no_cycle {C : OneChart V A} {L : EntryBodyLabeling C}
    (hL : IsLLEEWitness C L) (v : V) : ¬ Relation.TransGen L.bodyStep v v := by
  obtain ⟨t, _, rfl⟩ := hL
  exact bodyStep_no_cycle_of_trace t Nat.one_pos v

/-- The reverse body-step relation of a LLEE-witness is well-founded. -/
theorem IsLLEEWitness.bodyStep_wf {C : OneChart V A} {L : EntryBodyLabeling C}
    (hL : IsLLEEWitness C L) : WellFounded (fun y x ↦ L.bodyStep x y) := by
  have := C.finiteVerts
  exact (forall_not_transGen_iff_wf L.bodyStep).mp hL.bodyStep_no_cycle

/-- The transitive closure of body steps in a LLEE-witness is irreflexive (hence a strict partial
order). -/
theorem IsLLEEWitness.irrefl_transGen_bodyStep {C : OneChart V A} {L : EntryBodyLabeling C}
    (hL : IsLLEEWitness C L) : Std.Irrefl (Relation.TransGen L.bodyStep) :=
  ⟨hL.bodyStep_no_cycle⟩

/-- A LLEE-witness permits no nonempty cycle of loop-descent steps (`v ↷⁺ v`). -/
theorem IsLLEEWitness.descendsInLoopTo_no_cycle {C : OneChart V A} {L : EntryBodyLabeling C}
    (hL : IsLLEEWitness C L) (v : V) : ¬ Relation.TransGen (DescendsInLoopTo L) v v := by
  obtain ⟨t, ht, rfl⟩ := hL
  exact descends_no_cycle_of_trace t ht Nat.one_pos v

/-- The reverse loop-descent relation `w ↶ u` (`DescendsInLoopTo L u w`) of a LLEE-witness is
well-founded. -/
theorem IsLLEEWitness.descendsInLoopTo_wf {C : OneChart V A} {L : EntryBodyLabeling C}
    (hL : IsLLEEWitness C L) : WellFounded (fun y x ↦ DescendsInLoopTo L x y) := by
  have := C.finiteVerts
  exact (forall_not_transGen_iff_wf (DescendsInLoopTo L)).mp hL.descendsInLoopTo_no_cycle

/-- The transitive closure of `DescendsInLoopTo L` in a LLEE-witness is irreflexive (hence a
well-founded strict partial order). -/
theorem IsLLEEWitness.irrefl_transGen_descendsInLoopTo {C : OneChart V A}
    {L : EntryBodyLabeling C} (hL : IsLLEEWitness C L) :
    Std.Irrefl (Relation.TransGen (DescendsInLoopTo L)) :=
  ⟨hL.descendsInLoopTo_no_cycle⟩

/-- Every $1$-chart admitting a guarded LLEE-witness is weakly guarded. -/
theorem IsGuardedLLEEWitness.isWeaklyGuarded {C : OneChart V A} {L : EntryBodyLabeling C}
    (hL : IsGuardedLLEEWitness C L) : C.IsWeaklyGuarded := fun v hv ↦
  hL.1.bodyStep_no_cycle v (transGen_mono (fun x y htr ↦ ⟨none, htr, hL.2 x y htr⟩) hv)

/-- Every $1$-chart satisfying guarded LLEE is weakly guarded. -/
theorem HasGuardedLLEE.isWeaklyGuarded {C : OneChart V A} (h : HasGuardedLLEE C) :
    C.IsWeaklyGuarded :=
  let ⟨_, hL⟩ := h; hL.isWeaklyGuarded

/-- Well-foundedness of reverse body steps transfers along `SamePartition`. -/
theorem EntryBodyLabeling.SamePartition.bodyStep_wf {C : OneChart V A}
    {L₁ L₂ : EntryBodyLabeling C} (h : L₁.SamePartition L₂) (h₁ : IsLLEEWitness C L₁) :
    WellFounded (fun y x ↦ L₂.bodyStep x y) := by
  have := C.finiteVerts
  exact (forall_not_transGen_iff_wf L₂.bodyStep).mp fun v hcyc ↦
    h₁.bodyStep_no_cycle v (transGen_mono (fun _ _ ↦ h.bodyStep_iff.mpr) hcyc)

/-- Well-foundedness of reverse loop-descent steps transfers along `SamePartition`. -/
theorem EntryBodyLabeling.SamePartition.descendsInLoopTo_wf {C : OneChart V A}
    {L₁ L₂ : EntryBodyLabeling C} (h : L₁.SamePartition L₂) (h₁ : IsLLEEWitness C L₁) :
    WellFounded (fun y x ↦ DescendsInLoopTo L₂ x y) := by
  have := C.finiteVerts
  exact (forall_not_transGen_iff_wf (DescendsInLoopTo L₂)).mp fun v hcyc ↦
    h₁.descendsInLoopTo_no_cycle v (transGen_mono (fun _ _ ↦ h.descendsInLoopTo_iff.mpr) hcyc)

/-- Weak guardedness transfers from a guarded labeling sharing its partition with a LLEE-witness. -/
theorem EntryBodyLabeling.SamePartition.isWeaklyGuarded {C : OneChart V A}
    {L₁ L₂ : EntryBodyLabeling C} (h : L₁.SamePartition L₂) (h₁ : IsLLEEWitness C L₁)
    (h₂ : L₂.IsGuarded) : C.IsWeaklyGuarded :=
  IsGuardedLLEEWitness.isWeaklyGuarded ⟨h₁, h.isGuarded_iff.mpr h₂⟩

end LEEAndWitnesses

section Witnesses

/-- Existence of a $4$-vertex $1$-chart witnessing both an unlayered LEE run and a layered,
guarded LLEE-witness (formalizing Grabmayer's two-run example on `Fin 4`). -/
theorem exists_unlayered_elimTrace_and_hasGuardedLLEE :
    ∃ C : OneChart (Fin 4) Unit,
      (∃ t : ElimTrace C, ¬ t.isLayered) ∧ HasGuardedLLEE C := by
  let C : OneChart (Fin 4) Unit :=
    { start := 0
      transSet := { t | t.2.1 = some () ∧ ((t.1 = 0 ∧ t.2.2 = 2) ∨ t.2.2 = t.1 + 1) }
      terminatesSet := ∅
      finiteVerts := inferInstance, finiteTrans := inferInstance }
  let e02 : Fin 4 → Option Unit → Fin 4 → Prop := fun u α w ↦ u = 0 ∧ α = some () ∧ w = 2
  have he02_sub : ∀ u α w, e02 u α w → u = 0 ∧ C.trans u α w := by
    rintro u α w ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  have h02_b2 : BodyVert C 0 e02 2 := BodyVert.base ⟨rfl, rfl, rfl⟩ (by decide)
  have h02_b3 : BodyVert C 0 e02 3 := BodyVert.step h02_b2 ⟨rfl, Or.inr rfl⟩ (by decide)
  let loop1 : LoopSubOneChart C :=
    { start := 0
      entrySet := { t | e02 t.1 t.2.1 t.2.2 }
      entry_nonempty := ⟨some (), 2, rfl, rfl, rfl⟩
      entry_sub := he02_sub
      isLoop := by
        let g : ℕ → { v : Fin 4 // v = 0 ∨ BodyVert C 0 e02 v } := fun n ↦
          if n % 3 = 0 then ⟨0, Or.inl rfl⟩
          else if n % 3 = 1 then ⟨2, Or.inr h02_b2⟩ else ⟨3, Or.inr h02_b3⟩
        have hbody_step : ∀ {u w : { v : Fin 4 // v = 0 ∨ BodyVert C 0 e02 v }} {α},
            (loopSubOneChart C 0 e02 he02_sub).trans u α w → u.1 ≠ 0 → w.1 = u.1 + 1 := by
          rintro u w α (⟨hu0, _⟩ | ⟨_, _, ⟨hx0, _⟩ | hw⟩) hne
          · exact (hne hu0).elim
          · exact (hne hx0).elim
          · exact hw
        refine ⟨⟨g, rfl, fun n ↦ ⟨some (), ?_⟩⟩, fun f hf0 hf ↦ ⟨3, by decide, ?_⟩,
          fun _ h ↦ False.elim h⟩
        · rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
          · rw [show g n = ⟨0, Or.inl rfl⟩ by simp [g, h0],
              show g (n + 1) = ⟨2, Or.inr h02_b2⟩ by simp [g, show (n + 1) % 3 = 1 by omega]]
            exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
          · rw [show g n = ⟨2, Or.inr h02_b2⟩ by simp [g, h1],
              show g (n + 1) = ⟨3, Or.inr h02_b3⟩ by simp [g, show (n + 1) % 3 = 2 by omega]]
            exact Or.inr ⟨h02_b2, ⟨rfl, Or.inr rfl⟩⟩
          · rw [show g n = ⟨3, Or.inr h02_b3⟩ by simp [g, h2],
              show g (n + 1) = ⟨0, Or.inl rfl⟩ by simp [g, show (n + 1) % 3 = 0 by omega]]
            exact Or.inr ⟨h02_b3, ⟨rfl, Or.inr rfl⟩⟩
        · obtain ⟨_, htr0⟩ := hf 0; obtain ⟨_, htr1⟩ := hf 1; obtain ⟨_, htr2⟩ := hf 2
          have h0 : (f 0).1 = 0 := congrArg Subtype.val hf0
          have h1 : (f 1).1 = 2 := by
            rcases htr0 with ⟨_, _, _, hw⟩ | ⟨hbd, _⟩
            · simpa using hw
            · exact (hbd.ne h0).elim
          have h2 : (f 2).1 = 3 :=
            (hbody_step htr1 (by rw [h1]; decide)).trans (by rw [h1]; rfl)
          have h3 : (f 3).1 = 0 :=
            (hbody_step htr2 (by rw [h2]; decide)).trans (by rw [h2]; rfl)
          exact Subtype.ext h3 }
  have hf4_ne1 : ∀ x : Fin 4, x + 1 ≠ x := by decide
  have hf4_2 : ∀ x : Fin 4, x + 2 = x + 1 + 1 ∧ x + 2 ≠ x := by decide
  have hf4_3 : ∀ x : Fin 4, x + 3 = x + 2 + 1 ∧ x + 3 ≠ x := by decide
  have hf4_4 : ∀ x : Fin 4, x = x + 3 + 1 ∧ x + 1 + 1 + 1 + 1 = x := by decide
  let s1 : MultiStepElim C :=
    { n := 1, hn := Nat.one_pos, loops := fun _ ↦ loop1
      disjoint_entry := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
      disjoint_start_body := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim }
  let C1 := s1.nextChart
  have hkeepAll : ∀ v : Fin 4, keepAfterElim C s1.elimSet v := fun v ↦ by
    have hs : ∀ u : Fin 4, C.trans u (some ()) (u + 1) ∧ ¬ s1.elimSet u (some ()) (u + 1) :=
      fun u ↦ ⟨⟨rfl, Or.inr rfl⟩, fun h ↦ by
        obtain ⟨_, hu0, _, hu2⟩ := h; dsimp only at hu0 hu2
        rw [hu0] at hu2; exact absurd hu2 (by decide)⟩
    have h0 := reachableFrom_self (fun u α w ↦ C.trans u α w ∧ ¬ s1.elimSet u α w) 0
    have h1 := h0.step (hs 0); have h2 := h1.step (hs 1); have h3 := h2.step (hs 2)
    rcases (by revert v; decide : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) with rfl | rfl | rfl | rfl <;>
      first | exact Or.inl h0 | exact Or.inl h1 | exact Or.inl h2 | exact Or.inl h3
  have hC1_trans : ∀ u α w, C1.trans u α w ↔ α = some () ∧ w = u + 1 := by
    intro u α w
    refine ⟨fun ⟨_, _, ⟨ha, htr⟩, hns⟩ ↦ ⟨ha, ?_⟩, fun ⟨ha, hw⟩ ↦ ⟨hkeepAll u, hkeepAll w, ?_, ?_⟩⟩
    · dsimp only at ha htr hns
      rcases htr with ⟨rfl, rfl⟩ | rfl
      · exact (hns ⟨0, rfl, ha, rfl⟩).elim
      · rfl
    · exact ⟨ha, Or.inr hw⟩
    · rintro ⟨_, rfl, _, rfl⟩; exact absurd hw (by decide)
  let mkLoop (st : Fin 4) : LoopSubOneChart C1 :=
    let e : Fin 4 → Option Unit → Fin 4 → Prop := fun u α w ↦ u = st ∧ α = some () ∧ w = st + 1
    have he_sub : ∀ u α w, e u α w → u = st ∧ C1.trans u α w := by
      rintro u α w ⟨rfl, rfl, rfl⟩; exact ⟨rfl, (hC1_trans _ _ _).mpr ⟨rfl, rfl⟩⟩
    have b1 : BodyVert C1 st e (st + 1) := .base ⟨rfl, rfl, rfl⟩ (hf4_ne1 st)
    have b2 : BodyVert C1 st e (st + 2) :=
      .step b1 ((hC1_trans _ _ _).mpr ⟨rfl, (hf4_2 st).1⟩) (hf4_2 st).2
    have b3 : BodyVert C1 st e (st + 3) :=
      .step b2 ((hC1_trans _ _ _).mpr ⟨rfl, (hf4_3 st).1⟩) (hf4_3 st).2
    let g : ℕ → { v : Fin 4 // v = st ∨ BodyVert C1 st e v } := fun n ↦
      if n % 4 = 0 then ⟨st, Or.inl rfl⟩ else if n % 4 = 1 then ⟨st + 1, Or.inr b1⟩
      else if n % 4 = 2 then ⟨st + 2, Or.inr b2⟩ else ⟨st + 3, Or.inr b3⟩
    { start := st
      entrySet := { t | e t.1 t.2.1 t.2.2 }
      entry_nonempty := ⟨some (), st + 1, rfl, rfl, rfl⟩
      entry_sub := he_sub
      isLoop := by
        have hgstep : ∀ n, ∃ α, (loopSubOneChart C1 st e he_sub).trans (g n) α (g (n + 1)) := by
          intro n; refine ⟨some (), ?_⟩
          rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with
            h0 | h1 | h2 | h3
          · rw [show g n = ⟨st, Or.inl rfl⟩ by simp [g, h0],
              show g (n + 1) = ⟨st + 1, Or.inr b1⟩ by simp [g, show (n + 1) % 4 = 1 by omega]]
            exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
          · rw [show g n = ⟨st + 1, Or.inr b1⟩ by simp [g, h1],
              show g (n + 1) = ⟨st + 2, Or.inr b2⟩ by simp [g, show (n + 1) % 4 = 2 by omega]]
            exact Or.inr ⟨b1, (hC1_trans _ _ _).mpr ⟨rfl, (hf4_2 st).1⟩⟩
          · rw [show g n = ⟨st + 2, Or.inr b2⟩ by simp [g, h2],
              show g (n + 1) = ⟨st + 3, Or.inr b3⟩ by simp [g, show (n + 1) % 4 = 3 by omega]]
            exact Or.inr ⟨b2, (hC1_trans _ _ _).mpr ⟨rfl, (hf4_3 st).1⟩⟩
          · rw [show g n = ⟨st + 3, Or.inr b3⟩ by simp [g, h3],
              show g (n + 1) = ⟨st, Or.inl rfl⟩ by simp [g, show (n + 1) % 4 = 0 by omega]]
            exact Or.inr ⟨b3, (hC1_trans _ _ _).mpr ⟨rfl, (hf4_4 st).1⟩⟩
        refine ⟨⟨g, rfl, hgstep⟩, fun f hf0 hf ↦ ⟨4, by decide, ?_⟩, fun _ hv ↦ False.elim hv.2⟩
        have hstep4 : ∀ n, (f (n + 1)).1 = (f n).1 + 1 := fun n ↦ by
          obtain ⟨α, htr⟩ := hf n; rcases htr with ⟨hu, _, _, hw⟩ | ⟨_, hc⟩
          · dsimp only at hu hw; rw [hu, hw]
          · exact ((hC1_trans _ _ _).mp hc).2
        exact Subtype.ext <| by
          rw [hstep4 3, hstep4 2, hstep4 1, hstep4 0, congrArg Subtype.val hf0]
          exact (hf4_4 st).2 }
  let s2 : MultiStepElim C1 :=
    { n := 1, hn := Nat.one_pos, loops := fun _ ↦ mkLoop 2
      disjoint_entry := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
      disjoint_start_body := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim }
  have hs2_no : s2.nextChart.NoInfinitePath := by
    rintro ⟨f, hf⟩
    have h01 := (hC1_trans 0 (some ()) 1).mpr ⟨rfl, rfl⟩
    have h12 := (hC1_trans 1 (some ()) 2).mpr ⟨rfl, rfl⟩
    have h23 := (hC1_trans 2 (some ()) 3).mpr ⟨rfl, rfl⟩
    have hk3 : ¬ keepAfterElim C1 s2.elimSet 3 := by
      rintro (hr | hnr)
      · have hinv : ∀ x, ReachableFrom (fun a α b ↦ C1.trans a α b ∧ ¬ s2.elimSet a α b) 0 x →
            x = 0 ∨ x = 1 ∨ x = 2 := fun x hx ↦ by
          induction hx with
          | refl => exact Or.inl rfl
          | @tail b c _ hbc ih =>
            obtain ⟨α, hc, hns⟩ := hbc; obtain ⟨rfl, hw⟩ := (hC1_trans _ _ _).mp hc
            rcases ih with rfl | rfl | rfl
            · exact Or.inr (Or.inl hw)
            · exact Or.inr (Or.inr hw)
            · exact (hns ⟨0, rfl, rfl, hw⟩).elim
        rcases hinv 3 hr with h | h | h <;> cases h
      · exact hnr (((reachableFrom_self _ 0).step h01).step h12 |>.step h23)
    have hstep_le : ∀ n, (f n = 0 ∧ f (n + 1) = 1) ∨ (f n = 1 ∧ f (n + 1) = 2) := fun n ↦ by
      obtain ⟨α, hu, _, hc, hns⟩ := hf n; obtain ⟨rfl, hw⟩ := (hC1_trans _ _ _).mp hc
      rcases (by generalize f n = x; revert x; decide :
        f n = 0 ∨ f n = 1 ∨ f n = 2 ∨ f n = 3) with h | h | h | h
      · exact Or.inl ⟨h, by rw [h] at hw; exact hw⟩
      · exact Or.inr ⟨h, by rw [h] at hw; exact hw⟩
      · exact (hns ⟨0, h, rfl, by rw [h] at hw; exact hw⟩).elim
      · rw [h] at hu; exact (hk3 hu).elim
    rcases hstep_le 0 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases hstep_le 1 with ⟨h1', _⟩ | ⟨h1', h2⟩
    · simp [h1] at h1'
    · rcases hstep_le 2 with ⟨h2', _⟩ | ⟨h2', _⟩ <;> simp [h2] at h2'
    · simp [h1] at h1'
    · simp [h1] at h1'
  let t1 : ElimTrace C := ElimTrace.cons s1 (ElimTrace.cons s2 (ElimTrace.nil hs2_no))
  have ht1_unlayered : ¬ t1.isLayered := fun hl ↦ hl.2.1 0 (Or.inr ⟨0, h02_b2⟩)
  let s2' : MultiStepElim C1 :=
    { n := 1, hn := Nat.one_pos, loops := fun _ ↦ mkLoop 0
      disjoint_entry := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
      disjoint_start_body := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim }
  have hs2'_no : s2'.nextChart.NoInfinitePath := by
    rintro ⟨f, hf⟩
    have h0 := reachableFrom_self C1.trans 0
    have h1 := h0.step ((hC1_trans 0 _ 1).mpr ⟨rfl, rfl⟩)
    have h2 := h1.step ((hC1_trans 1 _ 2).mpr ⟨rfl, rfl⟩)
    have h3 := h2.step ((hC1_trans 2 _ 3).mpr ⟨rfl, rfl⟩)
    have hreach : ∀ v : Fin 4, ReachableFrom C1.trans 0 v := fun v ↦ by
      rcases (by revert v; decide : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) with rfl | rfl | rfl | rfl <;>
        first | exact h0 | exact h1 | exact h2 | exact h3
    have hzero : ∀ x, ReachableFrom (fun a α b ↦ C1.trans a α b ∧ ¬ s2'.elimSet a α b) 0 x →
        x = 0 := fun x hx ↦ by
      induction hx with
      | refl => rfl
      | @tail b c _ hbc ih =>
        subst ih; obtain ⟨α, hc, hns⟩ := hbc
        obtain ⟨rfl, rfl⟩ := (hC1_trans _ _ _).mp hc; exact (hns ⟨0, rfl, rfl, rfl⟩).elim
    obtain ⟨α, htr⟩ := hf 0
    have hf0 : f 0 = 0 := htr.1.elim (fun hr ↦ hzero _ hr) fun hnr ↦ (hnr (hreach (f 0))).elim
    obtain ⟨rfl, hw⟩ := (hC1_trans _ _ _).mp htr.2.2.1
    exact htr.2.2.2 ⟨0, hf0, rfl, by rw [hf0] at hw; exact hw⟩
  let t2 : ElimTrace C := ElimTrace.cons s1 (ElimTrace.cons s2' (ElimTrace.nil hs2'_no))
  have ht2_layered : t2.isLayered :=
    ⟨fun _ h ↦ h, ⟨fun _ hor ↦ hor.elim id (fun ⟨_, hbd⟩ ↦ hbd.ne rfl), trivial⟩⟩
  have ht2_guarded : t2.toLabeling.IsGuarded := fun _ _ ⟨hnone, _⟩ ↦ by cases hnone
  exact ⟨C, ⟨t1, ht1_unlayered⟩, ⟨t2.toLabeling, ⟨t2, ht2_layered, rfl⟩, ht2_guarded⟩⟩

/-- Existence of finite $1$-charts separating loop $1$-charts from non-loop $1$-charts. -/
theorem exists_not_isLoopOneChart_and_isLoopOneChart :
    ∃ C₁ C₂ : OneChart (Fin 2) Unit, ¬ IsLoopOneChart C₁ ∧ IsLoopOneChart C₂ := by
  let C₁ : OneChart (Fin 2) Unit :=
    { start := 0, transSet := ∅, terminatesSet := ∅
      finiteVerts := inferInstance, finiteTrans := inferInstance }
  let C₂ : OneChart (Fin 2) Unit :=
    { start := 0
      transSet :=
        { t | t.2.1 = some () ∧ ((t.1 = 0 ∧ t.2.2 = 1) ∨ (t.1 = 1 ∧ t.2.2 = 0)) }
      terminatesSet := { v | v = 0 }
      finiteVerts := inferInstance, finiteTrans := inferInstance }
  refine ⟨C₁, C₂, fun ⟨⟨f, _, hf⟩, _⟩ ↦ (hf 0).choose_spec, ?_⟩
  let g : ℕ → Fin 2 := fun n ↦ if n % 2 = 0 then 0 else 1
  refine ⟨⟨g, rfl, fun n ↦ ⟨some (), rfl, ?_⟩⟩, fun f hf0 hf ↦ ?_, fun _ hv ↦ hv⟩
  · by_cases hn : n % 2 = 0
    · simp [g, hn, show (n + 1) % 2 ≠ 0 by omega]
    · simp [g, hn, show (n + 1) % 2 = 0 by omega]
  · obtain ⟨_, _, h0⟩ := hf 0; change f 0 = 0 at hf0; rw [hf0] at h0
    have h1 : f 1 = 1 := h0.elim (·.2) (fun h ↦ by cases h.1)
    obtain ⟨_, _, h1s⟩ := hf 1; rw [h1] at h1s
    exact ⟨2, by decide, h1s.elim (fun h ↦ by cases h.1) (·.2)⟩

end Witnesses

end OneChart

end Bisimulation

end PaperLib
