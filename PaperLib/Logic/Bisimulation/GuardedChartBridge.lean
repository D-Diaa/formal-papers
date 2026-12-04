module

public import PaperLib.Logic.Bisimulation.OneChart
public import PaperLib.Logic.Bisimulation.Expansion
public import PaperLib.Logic.Bisimulation.LoopElimination
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Option.Basic
import Mathlib.Data.Quot
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.WellFounded
import Mathlib.Tactic.ApplyFun
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

/-!
# Weakly Guarded 1-Charts, Silent-Cycle Condensation, and Branching Bisimulation Interop

Bridges finite rooted $1$-charts (`Bisimulation.OneChart`) and guarded layered loop elimination
(`Bisimulation.OneChart.HasGuardedLLEE`) with the labelled transition system bisimulation
hierarchy (`SetRel.IsStrongBisimulation`, `SetRel.BranchingBisim`, `SetRel.tauStar`,
`SetRel.strictWeakStep`, `SetRel.Diverges`) strictly under standard Lean axioms, building on
`PaperLib.Logic.Bisimulation.OneChart`, `Expansion`, and `LoopElimination`. Specifically, it
develops:

- **Raw and disjoint LTS embeddings (`chartRawLTS`, `disjChartRawLTS`)**: exact characterizations
  of `tauStar`, `strictWeakStep`, `InducedTrans`, `InducedTerminates`, weak guardedness via
  divergence freedom (`isWeaklyGuarded_iff_not_diverges`,
  `isWeaklyGuarded_iff_not_strictWeakStep_self`), and guarded LLEE divergence freedom
  (`hasGuardedLLEE_not_diverges_tau`).
- **Guarded proper-step decomposition (`oneChart_isWeaklyGuarded_properStep_decomp`)**: unique
  fixed-point equation for `InducedTrans` and existence of $1$-irreducible normal forms under
  weak guardedness, with an unguarded $2$-state counterexample.
- **Branching/strong bisimulation transfer
  (`branchingBisim_disjChartRawLTS_implies_oneBisimilar`)**: branching (hence strong)
  bisimilarity on `disjChartRawLTS` implies $1$-bisimilarity across distinct vertex universes.
- **Loop unfolding, silent-cycle condensation, and factor-chart congruence (`unfoldAt`,
  `unfoldRoot`, `tauSCCSetoid`, `condenseSilentCycles`, `factorChart_oneBisimilar_congruence`,
  `oneChart_bisimCongruence_loopUnfolding`)** plus explicit `Fin 2` examples.

## Main definitions

- `PaperLib.Logic.BisimulationSpectrumInterop.chartRawLTS`,
  `PaperLib.Logic.BisimulationSpectrumInterop.disjChartRawLTS`: raw and disjoint-union LTS
  embeddings of $1$-charts.
- `PaperLib.Logic.BisimulationSpectrumInterop.unfoldAt`,
  `PaperLib.Logic.BisimulationSpectrumInterop.unfoldRoot`: single-step vertex and root loop
  unfolding constructions.
- `PaperLib.Logic.BisimulationSpectrumInterop.tauSCCSetoid`,
  `PaperLib.Logic.BisimulationSpectrumInterop.condenseSilentCycles`: silent strongly connected
  component setoid and silent-cycle condensation chart.

## Main results

- `PaperLib.Logic.BisimulationSpectrumInterop.isWeaklyGuarded_iff_not_diverges`,
  `PaperLib.Logic.BisimulationSpectrumInterop.hasGuardedLLEE_not_diverges_tau`: characterization of
  weak guardedness and guarded LLEE via divergence freedom.
- `PaperLib.Logic.BisimulationSpectrumInterop.oneChart_isWeaklyGuarded_properStep_decomp`: unique
  fixed-point equation for `InducedTrans` and normal-form reachability under weak guardedness.
- `PaperLib.Logic.BisimulationSpectrumInterop.branchingBisim_disjChartRawLTS_implies_oneBisimilar`,
  `PaperLib.Logic.BisimulationSpectrumInterop.strongBisim_disjChartRawLTS_implies_oneBisimilar`:
  transfer from branching and strong bisimilarity to $1$-bisimilarity.
- `PaperLib.Logic.BisimulationSpectrumInterop.condenseSilentCycles_isWeaklyGuarded`,
  `PaperLib.Logic.BisimulationSpectrumInterop.condenseSilentCycles_branchingBisim`,
  `PaperLib.Logic.BisimulationSpectrumInterop.factorChart_oneBisimilar_congruence`,
  `PaperLib.Logic.BisimulationSpectrumInterop.oneChart_bisimCongruence_loopUnfolding`:
  weak guardedness, branching bisimilarity, and congruence for unfolding and condensation.

## References

- C. Grabmayer (2022), *LICS '22*.
- C. Grabmayer and W. Fokkink (2020), *LICS '20*.
- R. J. van Glabbeek, B. Luttik, and N. Trčka (2009), *Fundamenta Informaticae*,
  DOI `10.3233/fi-2009-109`.
-/

public section

namespace PaperLib

namespace Logic.BisimulationSpectrumInterop

universe u v w

private def sumGraphRel {X : Type u} {Y : Type w} (f : X → Y) : SetRel (X ⊕ Y) (X ⊕ Y) :=
  { p | (∃ x y, p = (Sum.inl x, Sum.inr y) ∧ f x = y) ∨
        (∃ y x, p = (Sum.inr y, Sum.inl x) ∧ f x = y) }

private lemma sumGraphRel_isSymm {X : Type u} {Y : Type w} (f : X → Y) :
    (sumGraphRel f).IsSymm :=
  ⟨fun _ _ h ↦ by
    rcases h with ⟨x, y, hpq, h⟩ | ⟨y, x, hpq, h⟩ <;> rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩
    · exact Or.inr ⟨y, x, rfl, h⟩
    · exact Or.inl ⟨x, y, rfl, h⟩⟩

private def sumCoGraphRel {X : Type u} {Y : Type w} (g : Y → X) : SetRel (X ⊕ Y) (X ⊕ Y) :=
  { p | (∃ x y, p = (Sum.inl x, Sum.inr y) ∧ x = g y) ∨
        (∃ y x, p = (Sum.inr y, Sum.inl x) ∧ x = g y) }

private lemma sumCoGraphRel_isSymm {X : Type u} {Y : Type w} (g : Y → X) :
    (sumCoGraphRel g).IsSymm :=
  ⟨fun _ _ h ↦ by
    rcases h with ⟨x, y, hpq, h⟩ | ⟨y, x, hpq, h⟩ <;> rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩
    · exact Or.inr ⟨y, x, rfl, h⟩
    · exact Or.inl ⟨x, y, rfl, h⟩⟩

private lemma transGen_of_reflTransGen_step {X : Type u} {r : X → X → Prop} {a b c d : X}
    (h₁ : Relation.ReflTransGen r a b) (h₂ : r b c) (h₃ : Relation.ReflTransGen r c d) :
    Relation.TransGen r a d := by
  have h12 : Relation.TransGen r a c := by
    clear h₃
    induction h₁ generalizing c with
    | refl => exact .single h₂
    | tail _ hstep ih => exact (ih hstep).tail h₂
  induction h₃ with
  | refl => exact h12
  | tail _ hstep ih => exact .tail ih hstep

private lemma transGen_cases_head {X : Type u} {r : X → X → Prop} {a b : X}
    (h : Relation.TransGen r a b) :
    r a b ∨ ∃ c : X, r a c ∧ Relation.TransGen r c b := by
  induction h with
  | single hab => exact Or.inl hab
  | tail _ hstep ih =>
    rcases ih with h1 | ⟨c, hac, hcb⟩
    · exact Or.inr ⟨_, h1, .single hstep⟩
    · exact Or.inr ⟨c, hac, hcb.tail hstep⟩

/-! ### 1. Raw and Disjoint-Union LTS Embeddings of 1-Charts -/

section RawLTS

variable {V : Type u} {A : Type v}

/-- The raw labelled transition system induced by a $1$-chart `C`, with silent label `none`
carrying $1$-steps, `some (some a)` carrying proper `a`-steps, and `some none` carrying immediate
termination self-loops. -/
def chartRawLTS (C : Bisimulation.OneChart V A) : Option (Option A) → SetRel V V
  | none => { p | C.oneStep p.1 p.2 }
  | some (some a) => { p | C.properStep a p.1 p.2 }
  | some none => { p | p.1 = p.2 ∧ C.terminates p.1 }

/-- Definitional expansion of `chartRawLTS`. -/
lemma chartRawLTS_def (C : Bisimulation.OneChart V A) :
    chartRawLTS C = fun α ↦ match α with
      | none => { p | C.oneStep p.1 p.2 }
      | some (some a) => { p | C.properStep a p.1 p.2 }
      | some none => { p | p.1 = p.2 ∧ C.terminates p.1 } := by
  funext α; cases α with | none => rfl | some β => cases β <;> rfl

/-- Silent (`none`) transitions in `chartRawLTS C` are precisely the $1$-steps of `C`. -/
@[simp, grind =]
lemma chartRawLTS_none (C : Bisimulation.OneChart V A) {u v : V} :
    (u, v) ∈ chartRawLTS C none ↔ C.oneStep u v := by rfl

/-- Proper (`some (some a)`) transitions in `chartRawLTS C` are precisely `C.properStep a`. -/
@[simp, grind =]
lemma chartRawLTS_some_some (C : Bisimulation.OneChart V A) (a : A) {u v : V} :
    (u, v) ∈ chartRawLTS C (some (some a)) ↔ C.properStep a u v := by rfl

/-- Termination (`some none`) transitions in `chartRawLTS C` are self-loops at terminating
vertices. -/
@[grind =]
lemma chartRawLTS_some_none (C : Bisimulation.OneChart V A) {u v : V} :
    (u, v) ∈ chartRawLTS C (some none) ↔ u = v ∧ C.terminates u := by rfl

/-- Every $1$-chart induces an image-finite raw labelled transition system. -/
theorem isImageFiniteLTS_chartRawLTS (C : Bisimulation.OneChart V A) :
    SetRel.IsImageFiniteLTS (chartRawLTS C) := by
  have := C.finiteVerts; exact SetRel.IsImageFiniteLTS.of_finite (chartRawLTS C)

/-- The disjoint-union raw LTS of two $1$-charts `C₁` and `C₂` on `V₁ ⊕ V₂`. -/
def disjChartRawLTS {V₁ : Type u} {V₂ : Type w}
    (C₁ : Bisimulation.OneChart V₁ A) (C₂ : Bisimulation.OneChart V₂ A)
    (α : Option (Option A)) : SetRel (V₁ ⊕ V₂) (V₁ ⊕ V₂) :=
  { p | (∃ u v : V₁, p.1 = Sum.inl u ∧ p.2 = Sum.inl v ∧ (u, v) ∈ chartRawLTS C₁ α) ∨
        (∃ u v : V₂, p.1 = Sum.inr u ∧ p.2 = Sum.inr v ∧ (u, v) ∈ chartRawLTS C₂ α) }

/-- Definitional expansion of `disjChartRawLTS`. -/
lemma disjChartRawLTS_def {V₁ : Type u} {V₂ : Type w}
    (C₁ : Bisimulation.OneChart V₁ A) (C₂ : Bisimulation.OneChart V₂ A)
    (α : Option (Option A)) :
    disjChartRawLTS C₁ C₂ α =
      { p | (∃ u v : V₁, p.1 = Sum.inl u ∧ p.2 = Sum.inl v ∧ (u, v) ∈ chartRawLTS C₁ α) ∨
            (∃ u v : V₂, p.1 = Sum.inr u ∧ p.2 = Sum.inr v ∧ (u, v) ∈ chartRawLTS C₂ α) } := by rfl

/-- Left-summand transitions in `disjChartRawLTS C₁ C₂` coincide with `chartRawLTS C₁`. -/
@[simp, grind =]
lemma disjChartRawLTS_inl {V₁ : Type u} {V₂ : Type w}
    (C₁ : Bisimulation.OneChart V₁ A) (C₂ : Bisimulation.OneChart V₂ A)
    (α : Option (Option A)) {u v : V₁} :
    (Sum.inl u, Sum.inl v) ∈ disjChartRawLTS C₁ C₂ α ↔ (u, v) ∈ chartRawLTS C₁ α := by
  refine ⟨?_, fun h ↦ Or.inl ⟨u, v, rfl, rfl, h⟩⟩
  rintro (⟨_, _, hu, hv, h⟩ | ⟨_, _, hu, _, _⟩)
  · cases Sum.inl.inj hu; cases Sum.inl.inj hv; exact h
  · cases hu

/-- Right-summand transitions in `disjChartRawLTS C₁ C₂` coincide with `chartRawLTS C₂`. -/
@[simp, grind =]
lemma disjChartRawLTS_inr {V₁ : Type u} {V₂ : Type w}
    (C₁ : Bisimulation.OneChart V₁ A) (C₂ : Bisimulation.OneChart V₂ A)
    (α : Option (Option A)) {u v : V₂} :
    (Sum.inr u, Sum.inr v) ∈ disjChartRawLTS C₁ C₂ α ↔ (u, v) ∈ chartRawLTS C₂ α := by
  refine ⟨?_, fun h ↦ Or.inr ⟨u, v, rfl, rfl, h⟩⟩
  rintro (⟨_, _, hu, _, _⟩ | ⟨_, _, hu, hv, h⟩)
  · cases hu
  · cases Sum.inr.inj hu; cases Sum.inr.inj hv; exact h

/-- No transitions cross from the left summand to the right summand in `disjChartRawLTS`. -/
@[simp, grind =]
lemma disjChartRawLTS_inl_inr {V₁ : Type u} {V₂ : Type w}
    (C₁ : Bisimulation.OneChart V₁ A) (C₂ : Bisimulation.OneChart V₂ A)
    (α : Option (Option A)) {u : V₁} {v : V₂} :
    (Sum.inl u, Sum.inr v) ∈ disjChartRawLTS C₁ C₂ α ↔ False := by
  refine ⟨?_, False.elim⟩
  rintro (⟨_, _, _, hv, _⟩ | ⟨_, _, hu, _, _⟩)
  · cases hv
  · cases hu

/-- No transitions cross from the right summand to the left summand in `disjChartRawLTS`. -/
@[simp, grind =]
lemma disjChartRawLTS_inr_inl {V₁ : Type u} {V₂ : Type w}
    (C₁ : Bisimulation.OneChart V₁ A) (C₂ : Bisimulation.OneChart V₂ A)
    (α : Option (Option A)) {u : V₂} {v : V₁} :
    (Sum.inr u, Sum.inl v) ∈ disjChartRawLTS C₁ C₂ α ↔ False := by
  refine ⟨?_, False.elim⟩
  rintro (⟨_, _, hu, _, _⟩ | ⟨_, _, _, hv, _⟩)
  · cases hu
  · cases hv

/-- Silent reachability in `chartRawLTS C` coincides with `Relation.ReflTransGen C.oneStep`. -/
theorem tauStar_chartRawLTS_iff (C : Bisimulation.OneChart V A) {u v : V} :
    (u, v) ∈ SetRel.tauStar (chartRawLTS C) none ↔ Relation.ReflTransGen C.oneStep u v := by
  rw [SetRel.mem_tauStar_iff]; rfl

/-- Silent reachability in `disjChartRawLTS C₁ C₂` from the left summand stays in the left
summand and coincides with silent reachability in `chartRawLTS C₁`. -/
theorem tauStar_disjChartRawLTS_inl_iff {V₁ : Type u} {V₂ : Type w}
    (C₁ : Bisimulation.OneChart V₁ A) (C₂ : Bisimulation.OneChart V₂ A)
    {u : V₁} {x : V₁ ⊕ V₂} :
    (Sum.inl u, x) ∈ SetRel.tauStar (disjChartRawLTS C₁ C₂) none ↔
      ∃ v : V₁, x = Sum.inl v ∧ (u, v) ∈ SetRel.tauStar (chartRawLTS C₁) none := by
  constructor
  · intro h; rw [SetRel.mem_tauStar_iff] at h
    induction h with
    | refl => exact ⟨u, rfl, SetRel.tauStar_refl _ _ _⟩
    | tail _ hstep ih =>
      rcases ih with ⟨_, rfl, huw⟩
      rcases hstep with ⟨_, b, ha, hb, htr⟩ | ⟨_, _, ha, _, _⟩
      · cases Sum.inl.inj ha; exact ⟨b, hb, SetRel.tauStar_tail huw htr⟩
      · cases ha
  · rintro ⟨v, rfl, h⟩; rw [SetRel.mem_tauStar_iff] at h ⊢
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail ((disjChartRawLTS_inl C₁ C₂ none).mpr hstep)

/-- Silent reachability in `disjChartRawLTS C₁ C₂` from the right summand stays in the right
summand and coincides with silent reachability in `chartRawLTS C₂`. -/
theorem tauStar_disjChartRawLTS_inr_iff {V₁ : Type u} {V₂ : Type w}
    (C₁ : Bisimulation.OneChart V₁ A) (C₂ : Bisimulation.OneChart V₂ A)
    {u : V₂} {x : V₁ ⊕ V₂} :
    (Sum.inr u, x) ∈ SetRel.tauStar (disjChartRawLTS C₁ C₂) none ↔
      ∃ v : V₂, x = Sum.inr v ∧ (u, v) ∈ SetRel.tauStar (chartRawLTS C₂) none := by
  constructor
  · intro h; rw [SetRel.mem_tauStar_iff] at h
    induction h with
    | refl => exact ⟨u, rfl, SetRel.tauStar_refl _ _ _⟩
    | tail _ hstep ih =>
      rcases ih with ⟨_, rfl, huw⟩
      rcases hstep with ⟨_, _, ha, _, _⟩ | ⟨_, b, ha, hb, htr⟩
      · cases ha
      · cases Sum.inr.inj ha; exact ⟨b, hb, SetRel.tauStar_tail huw htr⟩
  · rintro ⟨v, rfl, h⟩; rw [SetRel.mem_tauStar_iff] at h ⊢
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail ((disjChartRawLTS_inr C₁ C₂ none).mpr hstep)

/-- Left-to-left silent reachability in `disjChartRawLTS`. -/
theorem tauStar_disjChartRawLTS_inl_inl {V₁ : Type u} {V₂ : Type w}
    (C₁ : Bisimulation.OneChart V₁ A) (C₂ : Bisimulation.OneChart V₂ A) {u v : V₁} :
    (Sum.inl u, Sum.inl v) ∈ SetRel.tauStar (disjChartRawLTS C₁ C₂) none ↔
      (u, v) ∈ SetRel.tauStar (chartRawLTS C₁) none := by
  rw [tauStar_disjChartRawLTS_inl_iff]
  exact ⟨fun ⟨_, hw, h⟩ ↦ by cases Sum.inl.inj hw; exact h, fun h ↦ ⟨v, rfl, h⟩⟩

/-- Right-to-right silent reachability in `disjChartRawLTS`. -/
theorem tauStar_disjChartRawLTS_inr_inr {V₁ : Type u} {V₂ : Type w}
    (C₁ : Bisimulation.OneChart V₁ A) (C₂ : Bisimulation.OneChart V₂ A) {u v : V₂} :
    (Sum.inr u, Sum.inr v) ∈ SetRel.tauStar (disjChartRawLTS C₁ C₂) none ↔
      (u, v) ∈ SetRel.tauStar (chartRawLTS C₂) none := by
  rw [tauStar_disjChartRawLTS_inr_iff]
  exact ⟨fun ⟨_, hw, h⟩ ↦ by cases Sum.inr.inj hw; exact h, fun h ↦ ⟨v, rfl, h⟩⟩

/-- Strict weak silent transitions in `chartRawLTS C` coincide with `Relation.TransGen C.oneStep`.
-/
theorem strictWeakStep_chartRawLTS_none_iff (C : Bisimulation.OneChart V A) {u v : V} :
    (u, v) ∈ SetRel.strictWeakStep (chartRawLTS C) none none ↔
      Relation.TransGen C.oneStep u v := by
  rw [SetRel.mem_strictWeakStep_iff]
  constructor
  · rintro ⟨_, _, h₁, hstep, h₂⟩
    rw [tauStar_chartRawLTS_iff] at h₁ h₂
    exact transGen_of_reflTransGen_step h₁ ((chartRawLTS_none C).mp hstep) h₂
  · intro h; cases h with
    | single hstep => exact ⟨u, v, SetRel.tauStar_refl _ _ _, hstep, SetRel.tauStar_refl _ _ _⟩
    | tail h' hstep =>
      exact ⟨_, v, (tauStar_chartRawLTS_iff C).mpr h'.to_reflTransGen, hstep,
        SetRel.tauStar_refl _ _ _⟩

/-- Induced proper transitions of `C` expressed via `SetRel.tauStar` and `chartRawLTS C`. -/
theorem inducedTrans_iff_chartRawLTS (C : Bisimulation.OneChart V A) {a : A} {u v : V} :
    C.InducedTrans a u v ↔
      ∃ m : V, (u, m) ∈ SetRel.tauStar (chartRawLTS C) none ∧
        (m, v) ∈ chartRawLTS C (some (some a)) := by
  simp_rw [Bisimulation.OneChart.inducedTrans_iff, tauStar_chartRawLTS_iff, chartRawLTS_some_some]

/-- Induced termination of `C` expressed via `SetRel.tauStar` and `chartRawLTS C`. -/
theorem inducedTerminates_iff_chartRawLTS (C : Bisimulation.OneChart V A) {u : V} :
    C.InducedTerminates u ↔
      ∃ m : V, (u, m) ∈ SetRel.tauStar (chartRawLTS C) none ∧
        (m, m) ∈ chartRawLTS C (some none) := by
  rw [Bisimulation.OneChart.inducedTerminates_iff]
  exact ⟨fun ⟨m, hm, ht⟩ ↦ ⟨m, (tauStar_chartRawLTS_iff C).mpr hm, rfl, ht⟩,
    fun ⟨m, hm, _, ht⟩ ↦ ⟨m, (tauStar_chartRawLTS_iff C).mp hm, ht⟩⟩

private lemma transGen_of_nat_chain {r : V → V → Prop} {f : ℕ → V}
    (hf : ∀ n : ℕ, r (f n) (f (n + 1))) {i j : ℕ} (hij : i < j) :
    Relation.TransGen r (f i) (f j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij; clear hij
  induction k with
  | zero => exact .single (hf i)
  | succ k ih =>
    exact ih.tail (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf (i + k + 1))

/-- A finite $1$-chart is weakly guarded iff no vertex diverges silently in `chartRawLTS C`. -/
theorem isWeaklyGuarded_iff_not_diverges (C : Bisimulation.OneChart V A) :
    C.IsWeaklyGuarded ↔ ∀ v : V, ¬ SetRel.Diverges (chartRawLTS C) none v := by
  rw [Bisimulation.OneChart.isWeaklyGuarded_iff]
  constructor
  · intro hwg v hdiv
    rcases SetRel.diverges_iff.mp hdiv with ⟨f, _, hf⟩
    have := C.finiteVerts
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have htr := transGen_of_nat_chain (r := C.oneStep) hf hlt
      rw [← heq] at htr; exact hwg (f i) htr
    · have htr := transGen_of_nat_chain (r := C.oneStep) hf hgt
      rw [heq] at htr; exact hwg (f j) htr
  · intro hnd v hcyc
    exact hnd v
      (SetRel.diverges_iff.mpr (Bisimulation.OneChart.exists_infinite_of_transGen_self hcyc))

/-- A finite $1$-chart is weakly guarded iff no vertex has a strict weak silent self-loop in
`chartRawLTS C`. -/
theorem isWeaklyGuarded_iff_not_strictWeakStep_self (C : Bisimulation.OneChart V A) :
    C.IsWeaklyGuarded ↔ ∀ v : V, (v, v) ∉ SetRel.strictWeakStep (chartRawLTS C) none none := by
  rw [Bisimulation.OneChart.isWeaklyGuarded_iff]
  simp_rw [strictWeakStep_chartRawLTS_none_iff]

/-- Every $1$-chart admitting a guarded layered loop elimination (`HasGuardedLLEE`) is
divergence-free on silent transitions in `chartRawLTS C`. -/
theorem hasGuardedLLEE_not_diverges_tau {C : Bisimulation.OneChart V A}
    (h : C.HasGuardedLLEE) (v : V) : ¬ SetRel.Diverges (chartRawLTS C) none v :=
  (isWeaklyGuarded_iff_not_diverges C).mp h.isWeaklyGuarded v

/-- Every $1$-chart admitting a guarded layered loop elimination has no strict weak silent
self-loops in `chartRawLTS C`. -/
theorem hasGuardedLLEE_not_strictWeakStep_self {C : Bisimulation.OneChart V A}
    (h : C.HasGuardedLLEE) (v : V) : (v, v) ∉ SetRel.strictWeakStep (chartRawLTS C) none none :=
  (isWeaklyGuarded_iff_not_strictWeakStep_self C).mp h.isWeaklyGuarded v

end RawLTS

/-! ### 2. Guarded Proper-Step Decomposition and Unique Fixed-Point Equations -/

section ProperStepDecomp

variable {V : Type u} {A : Type v}

/-- Recursive one-step decomposition of induced proper transitions `C.InducedTrans`. -/
theorem inducedTrans_iff_properStep_or_oneStep (C : Bisimulation.OneChart V A) (a : A) (u v : V) :
    C.InducedTrans a u v ↔
      C.properStep a u v ∨ ∃ w : V, C.oneStep u w ∧ C.InducedTrans a w v := by
  rw [Bisimulation.OneChart.inducedTrans_iff]
  constructor
  · rintro ⟨m, hm, hstep⟩
    rcases Relation.ReflTransGen.cases_head hm with rfl | ⟨w, huw, hwm⟩
    · exact Or.inl hstep
    · exact Or.inr ⟨w, huw, (Bisimulation.OneChart.inducedTrans_iff C).mpr ⟨m, hwm, hstep⟩⟩
  · rintro (hstep | ⟨w, huw, hwv⟩)
    · exact ⟨u, .refl, hstep⟩
    · rcases (Bisimulation.OneChart.inducedTrans_iff C).mp hwv with ⟨m, hwm, hstep⟩
      exact ⟨m, .head huw hwm, hstep⟩

/-- On any weakly guarded $1$-chart `C`, `C.InducedTrans` is the unique solution of the guarded
one-step recursive proper-step equation, and every vertex reaches a $1$-irreducible normal form
along `SetRel.tauStar (chartRawLTS C) none`. -/
theorem oneChart_isWeaklyGuarded_properStep_decomp {C : Bisimulation.OneChart V A}
    (hwg : C.IsWeaklyGuarded) :
    (∀ (a : A) (u v : V),
      C.InducedTrans a u v ↔
        C.properStep a u v ∨ ∃ w : V, C.oneStep u w ∧ C.InducedTrans a w v) ∧
    (∀ P : A → V → V → Prop,
      (∀ (a : A) (u v : V),
        P a u v ↔ C.properStep a u v ∨ ∃ w : V, C.oneStep u w ∧ P a w v) →
      ∀ (a : A) (u v : V), P a u v ↔ C.InducedTrans a u v) ∧
    (∀ u : V, ∃ m : V,
      (u, m) ∈ SetRel.tauStar (chartRawLTS C) none ∧ ∀ w : V, ¬ C.oneStep m w) := by
  have hwf : WellFounded (fun v u ↦ C.oneStep u v) :=
    (Bisimulation.OneChart.isWeaklyGuarded_iff_wf C).mp hwg
  refine ⟨inducedTrans_iff_properStep_or_oneStep C, ?_, ?_⟩
  · intro P hP a u v
    induction u using hwf.induction with
    | h u ih =>
      rw [hP a u v, inducedTrans_iff_properStep_or_oneStep C a u v]
      have hex : (∃ w, C.oneStep u w ∧ P a w v) ↔ (∃ w, C.oneStep u w ∧ C.InducedTrans a w v) :=
        ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, hw, (ih w hw).mp h⟩, fun ⟨w, hw, h⟩ ↦ ⟨w, hw, (ih w hw).mpr h⟩⟩
      rw [hex]
  · intro u
    induction u using hwf.induction with
    | h u ih =>
      by_cases hex : ∃ w : V, C.oneStep u w
      · rcases hex with ⟨w, huw⟩; rcases ih w huw with ⟨m, hwm, hirr⟩
        exact ⟨m, SetRel.tauStar_head huw hwm, hirr⟩
      · push Not at hex; exact ⟨u, SetRel.tauStar_refl _ _ _, hex⟩

/-- Sharpness witness: on a $2$-state unguarded silent $2$-cycle, the recursive proper-step
equation admits a spurious solution strictly larger than `InducedTrans`, and no $1$-irreducible
normal form is reachable from `C.start`. -/
private theorem exists_not_isWeaklyGuarded_nonunique_properStep_witness :
    ∃ (C : Bisimulation.OneChart (Fin 2) Unit) (P : Unit → Fin 2 → Fin 2 → Prop),
      ¬ C.IsWeaklyGuarded ∧
      SetRel.Diverges (chartRawLTS C) none C.start ∧
      (∀ (a : Unit) (u v : Fin 2),
        P a u v ↔ C.properStep a u v ∨ ∃ w : Fin 2, C.oneStep u w ∧ P a w v) ∧
      (∃ (a : Unit) (u v : Fin 2), P a u v ∧ ¬ C.InducedTrans a u v) ∧
      ¬ (∃ m : Fin 2,
        (C.start, m) ∈ SetRel.tauStar (chartRawLTS C) none ∧ ∀ w : Fin 2, ¬ C.oneStep m w) := by
  let C : Bisimulation.OneChart (Fin 2) Unit :=
    { start := 0
      transSet := { t | t.2.1 = none ∧ ((t.1 = 0 ∧ t.2.2 = 1) ∨ (t.1 = 1 ∧ t.2.2 = 0)) }
      terminatesSet := ∅
      finiteVerts := inferInstance, finiteTrans := inferInstance }
  have h01 : C.oneStep 0 1 := ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have h10 : C.oneStep 1 0 := ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  have hcyc : Relation.TransGen C.oneStep 0 0 := (Relation.TransGen.single h01).tail h10
  have hnotwg : ¬ C.IsWeaklyGuarded := by
    by_contra hwg; exact (Bisimulation.OneChart.isWeaklyGuarded_iff C).mp hwg 0 hcyc
  refine ⟨C, fun _ _ _ ↦ True, hnotwg,
    SetRel.diverges_iff.mpr (Bisimulation.OneChart.exists_infinite_of_transGen_self hcyc),
    ?_, ⟨(), 0, 0, trivial, fun h ↦ by rcases h with ⟨_, _, hp⟩; cases hp.1⟩, ?_⟩
  · intro _ u _; simp only [true_iff]; right
    fin_cases u
    · exact ⟨1, h01, trivial⟩
    · exact ⟨0, h10, trivial⟩
  · rintro ⟨m, _, hirr⟩; fin_cases m
    · exact hirr 1 h01
    · exact hirr 0 h10

end ProperStepDecomp

/-! ### 3. Branching and Strong Bisimulation Transfer to 1-Bisimilarity -/

section BisimTransfer

private lemma branchingBisim_lift_tauStar_inl {V₁ : Type u} {V₂ : Type w} {A : Type v}
    {C₁ : Bisimulation.OneChart V₁ A} {C₂ : Bisimulation.OneChart V₂ A}
    {R : SetRel (V₁ ⊕ V₂) (V₁ ⊕ V₂)}
    (hR : SetRel.IsBranchingBisimulation (disjChartRawLTS C₁ C₂) none R)
    {u m : V₁} (hm : Relation.ReflTransGen C₁.oneStep u m) :
    ∀ {v : V₂}, (Sum.inl u, Sum.inr v) ∈ R →
      ∃ n : V₂, Relation.ReflTransGen C₂.oneStep v n ∧ (Sum.inl m, Sum.inr n) ∈ R := by
  induction hm with
  | refl => exact fun huv ↦ ⟨_, .refl, huv⟩
  | tail _ hstep ih =>
    intro v huv; obtain ⟨n₁, hvn₁, hr₁⟩ := ih huv
    obtain ⟨_, _, hny', hy'y'', _, hr₂⟩ :=
      hR.step hr₁ ((disjChartRawLTS_inl C₁ C₂ none).mpr hstep)
    obtain ⟨n₂, rfl, hn₁n₂⟩ := (tauStar_disjChartRawLTS_inr_iff C₁ C₂).mp hny'
    rw [tauStar_chartRawLTS_iff] at hn₁n₂; rw [SetRel.mem_optStep_iff] at hy'y''
    rcases hy'y'' with (⟨_, _, hbad, _, _⟩ | ⟨_, b, ha, hb, htr₂⟩) | ⟨_, rfl⟩
    · cases hbad
    · cases Sum.inr.inj ha; subst hb; exact ⟨b, (hvn₁.trans hn₁n₂).tail htr₂, hr₂⟩
    · exact ⟨n₂, hvn₁.trans hn₁n₂, hr₂⟩

private lemma branchingBisim_lift_tauStar_inr {V₁ : Type u} {V₂ : Type w} {A : Type v}
    {C₁ : Bisimulation.OneChart V₁ A} {C₂ : Bisimulation.OneChart V₂ A}
    {R : SetRel (V₁ ⊕ V₂) (V₁ ⊕ V₂)}
    (hR : SetRel.IsBranchingBisimulation (disjChartRawLTS C₁ C₂) none R)
    {v n : V₂} (hn : Relation.ReflTransGen C₂.oneStep v n) :
    ∀ {u : V₁}, (Sum.inl u, Sum.inr v) ∈ R →
      ∃ m : V₁, Relation.ReflTransGen C₁.oneStep u m ∧ (Sum.inl m, Sum.inr n) ∈ R := by
  induction hn with
  | refl => exact fun huv ↦ ⟨_, .refl, huv⟩
  | tail _ hstep ih =>
    intro u huv; obtain ⟨m₁, hum₁, hr₁⟩ := ih huv
    obtain ⟨_, _, hmx', hx'x'', _, hr₂⟩ :=
      hR.step (hR.symm hr₁) ((disjChartRawLTS_inr C₁ C₂ none).mpr hstep)
    obtain ⟨m₂, rfl, hm₁m₂⟩ := (tauStar_disjChartRawLTS_inl_iff C₁ C₂).mp hmx'
    rw [tauStar_chartRawLTS_iff] at hm₁m₂; rw [SetRel.mem_optStep_iff] at hx'x''
    rcases hx'x'' with (⟨_, b, ha, hb, htr₁⟩ | ⟨_, _, hbad, _, _⟩) | ⟨_, rfl⟩
    · cases Sum.inl.inj ha; subst hb; exact ⟨b, (hum₁.trans hm₁m₂).tail htr₁, hR.symm hr₂⟩
    · cases hbad
    · exact ⟨m₂, hum₁.trans hm₁m₂, hR.symm hr₂⟩

/-- Branching bisimilarity on `disjChartRawLTS C₁ C₂` implies $1$-bisimilarity
`C₁.OneBisimilar C₂` across distinct vertex universes. -/
theorem branchingBisim_disjChartRawLTS_implies_oneBisimilar
    {V₁ : Type u} {V₂ : Type w} {A : Type v}
    {C₁ : Bisimulation.OneChart V₁ A} {C₂ : Bisimulation.OneChart V₂ A}
    (h : SetRel.BranchingBisim (disjChartRawLTS C₁ C₂) none
      (Sum.inl C₁.start) (Sum.inr C₂.start)) :
    C₁.OneBisimilar C₂ := by
  rcases SetRel.branchingBisim_iff.mp h with ⟨R, hR, hstart⟩
  refine Bisimulation.OneChart.oneBisimilar_iff.mpr ⟨fun u v ↦ (Sum.inl u, Sum.inr v) ∈ R, ?_⟩
  rw [Bisimulation.OneChart.isOneBisimulation_iff]
  refine ⟨hstart, fun u v huv ↦ ⟨?_, ?_, ?_⟩⟩
  · intro u' a hu'
    rcases (Bisimulation.OneChart.inducedTrans_iff C₁).mp hu' with ⟨m, hum, hstep⟩
    obtain ⟨n, hvn, hmn⟩ := branchingBisim_lift_tauStar_inl hR hum huv
    obtain ⟨_, _, hny', hy'y'', _, hr'⟩ :=
      hR.step hmn ((disjChartRawLTS_inl C₁ C₂ (some (some a))).mpr hstep)
    obtain ⟨n', rfl, hnn'⟩ := (tauStar_disjChartRawLTS_inr_iff C₁ C₂).mp hny'
    rw [tauStar_chartRawLTS_iff] at hnn'; rw [SetRel.mem_optStep_iff] at hy'y''
    rcases hy'y'' with (⟨_, _, hbad, _, _⟩ | ⟨_, v', hp, hv', htr₂⟩) | ⟨hbad, _⟩
    · cases hbad
    · cases Sum.inr.inj hp; subst hv'
      exact ⟨v', (Bisimulation.OneChart.inducedTrans_iff C₂).mpr ⟨n', hvn.trans hnn', htr₂⟩, hr'⟩
    · cases hbad
  · intro v' a hv'
    rcases (Bisimulation.OneChart.inducedTrans_iff C₂).mp hv' with ⟨n, hvn, hstep⟩
    obtain ⟨m, hum, hmn⟩ := branchingBisim_lift_tauStar_inr hR hvn huv
    obtain ⟨_, _, hmx', hx'x'', _, hr'⟩ :=
      hR.step (hR.symm hmn) ((disjChartRawLTS_inr C₁ C₂ (some (some a))).mpr hstep)
    obtain ⟨m', rfl, hmm'⟩ := (tauStar_disjChartRawLTS_inl_iff C₁ C₂).mp hmx'
    rw [tauStar_chartRawLTS_iff] at hmm'; rw [SetRel.mem_optStep_iff] at hx'x''
    rcases hx'x'' with (⟨_, u', hp, hu', htr₁⟩ | ⟨_, _, hbad, _, _⟩) | ⟨hbad, _⟩
    · cases Sum.inl.inj hp; subst hu'
      exact ⟨u', (Bisimulation.OneChart.inducedTrans_iff C₁).mpr ⟨m', hum.trans hmm', htr₁⟩,
        hR.symm hr'⟩
    · cases hbad
    · cases hbad
  · simp_rw [Bisimulation.OneChart.inducedTerminates_iff]
    constructor
    · rintro ⟨m, hum, hterm⟩
      obtain ⟨n, hvn, hmn⟩ := branchingBisim_lift_tauStar_inl hR hum huv
      obtain ⟨_, _, hny', hy'y'', _, _⟩ :=
        hR.step hmn ((disjChartRawLTS_inl C₁ C₂ (some none)).mpr ⟨rfl, hterm⟩)
      obtain ⟨n', rfl, hnn'⟩ := (tauStar_disjChartRawLTS_inr_iff C₁ C₂).mp hny'
      rw [tauStar_chartRawLTS_iff] at hnn'; rw [SetRel.mem_optStep_iff] at hy'y''
      rcases hy'y'' with (⟨_, _, hbad, _, _⟩ | ⟨_, _, hp, _, htr₂⟩) | ⟨hbad, _⟩
      · cases hbad
      · cases Sum.inr.inj hp; exact ⟨n', hvn.trans hnn', htr₂.2⟩
      · cases hbad
    · rintro ⟨n, hvn, hterm⟩
      obtain ⟨m, hum, hmn⟩ := branchingBisim_lift_tauStar_inr hR hvn huv
      obtain ⟨_, _, hmx', hx'x'', _, _⟩ :=
        hR.step (hR.symm hmn) ((disjChartRawLTS_inr C₁ C₂ (some none)).mpr ⟨rfl, hterm⟩)
      obtain ⟨m', rfl, hmm'⟩ := (tauStar_disjChartRawLTS_inl_iff C₁ C₂).mp hmx'
      rw [tauStar_chartRawLTS_iff] at hmm'; rw [SetRel.mem_optStep_iff] at hx'x''
      rcases hx'x'' with (⟨_, _, hp, _, htr₁⟩ | ⟨_, _, hbad, _, _⟩) | ⟨hbad, _⟩
      · cases Sum.inl.inj hp; exact ⟨m', hum.trans hmm', htr₁.2⟩
      · cases hbad
      · cases hbad

/-- Strong bisimilarity on `disjChartRawLTS C₁ C₂` implies $1$-bisimilarity
`C₁.OneBisimilar C₂`. -/
theorem strongBisim_disjChartRawLTS_implies_oneBisimilar
    {V₁ : Type u} {V₂ : Type w} {A : Type v}
    {C₁ : Bisimulation.OneChart V₁ A} {C₂ : Bisimulation.OneChart V₂ A}
    (h : SetRel.StrongBisim (disjChartRawLTS C₁ C₂) (Sum.inl C₁.start) (Sum.inr C₂.start)) :
    C₁.OneBisimilar C₂ :=
  branchingBisim_disjChartRawLTS_implies_oneBisimilar (h.branchingBisim none)

end BisimTransfer

/-! ### 4. Explicit Loop Unfolding (`unfoldAt`, `unfoldRoot`) -/

section LoopUnfolding

variable {V : Type u} {A : Type v}

/-- Canonical projection `Option V → V` collapsing the fresh unfolded vertex `none` to `v₀`. -/
def unfoldProj (v₀ : V) : Option V → V
  | none => v₀
  | some v => v

/-- Definitional expansion of `unfoldProj`. -/
lemma unfoldProj_def (v₀ : V) :
    unfoldProj v₀ = fun x ↦ match x with | none => v₀ | some v => v := by
  funext x; cases x <;> rfl

/-- Evaluating `unfoldProj v₀` at `none`. -/
@[simp, grind =] lemma unfoldProj_none (v₀ : V) : unfoldProj v₀ none = v₀ := by rfl

/-- Evaluating `unfoldProj v₀` at `some v`. -/
@[simp, grind =] lemma unfoldProj_some (v₀ v : V) : unfoldProj v₀ (some v) = v := by rfl

/-- Peeling one transition step off vertex `v₀ : V` by adjoining a fresh copy `none` of `v₀` with
no incoming transitions, keeping the start vertex at `some C.start`. -/
def unfoldAt (C : Bisimulation.OneChart V A) (v₀ : V) : Bisimulation.OneChart (Option V) A where
  start := some C.start
  transSet := { t : Option V × Option A × Option V |
    match t.1, t.2.2 with
    | none, some w => C.trans v₀ t.2.1 w
    | some x, some w => C.trans x t.2.1 w
    | _, none => False }
  terminatesSet := { u : Option V |
    match u with | none => C.terminates v₀ | some x => C.terminates x }
  finiteVerts := by have := C.finiteVerts; infer_instance
  finiteTrans := by
    have := C.finiteTrans
    let f : { t : Option V × Option A × Option V //
          match t.1, t.2.2 with
          | none, some w => C.trans v₀ t.2.1 w
          | some x, some w => C.trans x t.2.1 w
          | _, none => False } →
        Bool × { t : V × Option A × V // C.trans t.1 t.2.1 t.2.2 } := fun ⟨t, ht⟩ ↦
      match t with
      | (none, α, some w) => (false, ⟨(v₀, α, w), ht⟩)
      | (some x, α, some w) => (true, ⟨(x, α, w), ht⟩)
      | (none, _, none) => False.elim ht
      | (some _, _, none) => False.elim ht
    refine Finite.of_injective f ?_
    rintro ⟨⟨u₁, _, v₁⟩, h₁⟩ ⟨⟨u₂, _, v₂⟩, h₂⟩ heq
    cases v₁ with
    | none => cases u₁ <;> exact False.elim h₁
    | some _ =>
      cases v₂ with
      | none => cases u₂ <;> exact False.elim h₂
      | some _ =>
        cases u₁ <;> cases u₂ <;> simp only [f, Prod.mk.injEq, Subtype.mk.injEq,
          Bool.false_eq_true, Bool.true_eq_false, false_and] at heq
        · rcases heq with ⟨_, _, rfl, rfl⟩; rfl
        · rcases heq with ⟨_, rfl, rfl, rfl⟩; rfl

/-- Start vertex of `unfoldAt C v₀`. -/
@[simp, grind =] lemma unfoldAt_start (C : Bisimulation.OneChart V A) (v₀ : V) :
    (unfoldAt C v₀).start = some C.start := by rfl

/-- Outgoing transitions from `none` in `unfoldAt C v₀`. -/
@[simp, grind =] lemma unfoldAt_trans_none_some (C : Bisimulation.OneChart V A) (v₀ : V)
    (α : Option A) (w : V) : (unfoldAt C v₀).trans none α (some w) ↔ C.trans v₀ α w := by rfl

/-- Transitions between original vertices in `unfoldAt C v₀`. -/
@[simp, grind =] lemma unfoldAt_trans_some_some (C : Bisimulation.OneChart V A) (v₀ x : V)
    (α : Option A) (w : V) : (unfoldAt C v₀).trans (some x) α (some w) ↔ C.trans x α w := by rfl

/-- The fresh copy `none` in `unfoldAt C v₀` has no incoming transitions. -/
@[simp, grind =] lemma unfoldAt_trans_none_right (C : Bisimulation.OneChart V A) (v₀ : V)
    (u : Option V) (α : Option A) : (unfoldAt C v₀).trans u α none ↔ False := by cases u <;> rfl

/-- Termination at `none` in `unfoldAt C v₀`. -/
@[simp, grind =] lemma unfoldAt_terminates_none (C : Bisimulation.OneChart V A) (v₀ : V) :
    (unfoldAt C v₀).terminates none ↔ C.terminates v₀ := by rfl

/-- Termination at `some x` in `unfoldAt C v₀`. -/
@[simp, grind =] lemma unfoldAt_terminates_some (C : Bisimulation.OneChart V A) (v₀ x : V) :
    (unfoldAt C v₀).terminates (some x) ↔ C.terminates x := by rfl

/-- Root loop unfolding `unfoldRoot C`, peeling one step off `C.start` into fresh root `none`. -/
def unfoldRoot (C : Bisimulation.OneChart V A) : Bisimulation.OneChart (Option V) A :=
  { unfoldAt C C.start with start := none }

/-- Definitional expansion of `unfoldRoot`. -/
lemma unfoldRoot_def (C : Bisimulation.OneChart V A) :
    unfoldRoot C = { unfoldAt C C.start with start := none } := by rfl

/-- Start vertex of `unfoldRoot C`. -/
@[simp, grind =] lemma unfoldRoot_start (C : Bisimulation.OneChart V A) :
    (unfoldRoot C).start = none := by rfl

/-- Outgoing transitions from `none` in `unfoldRoot C`. -/
@[simp, grind =] lemma unfoldRoot_trans_none_some (C : Bisimulation.OneChart V A) (α : Option A)
    (w : V) : (unfoldRoot C).trans none α (some w) ↔ C.trans C.start α w := by rfl

/-- Transitions between original vertices in `unfoldRoot C`. -/
@[simp, grind =] lemma unfoldRoot_trans_some_some (C : Bisimulation.OneChart V A) (x : V)
    (α : Option A) (w : V) : (unfoldRoot C).trans (some x) α (some w) ↔ C.trans x α w := by rfl

/-- The unfolded root `none` in `unfoldRoot C` has no incoming transitions. -/
@[simp, grind =] lemma unfoldRoot_trans_none_right (C : Bisimulation.OneChart V A) (u : Option V)
    (α : Option A) : (unfoldRoot C).trans u α none ↔ False :=
  unfoldAt_trans_none_right C C.start u α

/-- Termination at `none` in `unfoldRoot C`. -/
@[simp, grind =] lemma unfoldRoot_terminates_none (C : Bisimulation.OneChart V A) :
    (unfoldRoot C).terminates none ↔ C.terminates C.start := by rfl

/-- Termination at `some x` in `unfoldRoot C`. -/
@[simp, grind =] lemma unfoldRoot_terminates_some (C : Bisimulation.OneChart V A) (x : V) :
    (unfoldRoot C).terminates (some x) ↔ C.terminates x := by rfl

private lemma unfoldAt_trans_iff_proj (C : Bisimulation.OneChart V A) (v₀ : V) (x : Option V)
    (α : Option A) (y : Option V) :
    (unfoldAt C v₀).trans x α y ↔ ∃ w : V, y = some w ∧ C.trans (unfoldProj v₀ x) α w := by
  cases y with
  | none => simp only [unfoldAt_trans_none_right, reduceCtorEq, false_and, exists_false]
  | some _ => cases x <;> simp

private lemma unfoldAt_terminates_iff_proj (C : Bisimulation.OneChart V A) (v₀ : V) (x : Option V) :
    (unfoldAt C v₀).terminates x ↔ C.terminates (unfoldProj v₀ x) := by cases x <;> rfl

private lemma unfoldAt_transGen_oneStep_iff (C : Bisimulation.OneChart V A) (v₀ : V)
    (x y : Option V) :
    Relation.TransGen (unfoldAt C v₀).oneStep x y ↔
      ∃ w : V, y = some w ∧ Relation.TransGen C.oneStep (unfoldProj v₀ x) w := by
  constructor
  · intro h; induction h with
    | single hstep =>
      rcases (unfoldAt_trans_iff_proj C v₀ _ none _).mp hstep with ⟨w, rfl, hw⟩
      exact ⟨w, rfl, .single hw⟩
    | tail _ hstep ih =>
      rcases ih with ⟨_, rfl, hw₁⟩
      rcases (unfoldAt_trans_iff_proj C v₀ _ none _).mp hstep with ⟨w₂, rfl, hw₂⟩
      exact ⟨w₂, rfl, hw₁.tail hw₂⟩
  · rintro ⟨w, rfl, h⟩
    have haux : ∀ (u w : V), Relation.TransGen C.oneStep u w →
        ∀ x : Option V, unfoldProj v₀ x = u →
          Relation.TransGen (unfoldAt C v₀).oneStep x (some w) := by
      intro u w htr; induction htr with
      | single hstep =>
        exact fun x hx ↦ .single ((unfoldAt_trans_iff_proj C v₀ x none (some _)).mpr
          ⟨_, rfl, hx.symm ▸ hstep⟩)
      | tail _ hstep ih => exact fun x hx ↦ (ih x hx).tail hstep
    exact haux _ w h x rfl

private lemma unfoldAt_reflTransGen_oneStep_proj (C : Bisimulation.OneChart V A) (v₀ : V)
    {x y : Option V} (h : Relation.ReflTransGen (unfoldAt C v₀).oneStep x y) :
    Relation.ReflTransGen C.oneStep (unfoldProj v₀ x) (unfoldProj v₀ y) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    rcases (unfoldAt_trans_iff_proj C v₀ _ none _).mp hstep with ⟨_, rfl, hw⟩; exact ih.tail hw

private lemma unfoldAt_reflTransGen_oneStep_lift (C : Bisimulation.OneChart V A) (v₀ : V)
    {x : Option V} {w : V} (h : Relation.ReflTransGen C.oneStep (unfoldProj v₀ x) w) :
    ∃ y : Option V, Relation.ReflTransGen (unfoldAt C v₀).oneStep x y ∧
      unfoldProj v₀ y = w := by
  rcases Relation.ReflTransGen.cases_head h with heq | ⟨_, hxu, huw⟩
  · exact ⟨x, .refl, heq⟩
  · exact ⟨some w, ((unfoldAt_transGen_oneStep_iff C v₀ x (some w)).mpr
      ⟨w, rfl, transGen_of_reflTransGen_step .refl hxu huw⟩).to_reflTransGen, rfl⟩

/-- Vertex unfolding `unfoldAt C v₀` preserves and reflects weak guardedness. -/
theorem unfoldAt_isWeaklyGuarded_iff (C : Bisimulation.OneChart V A) (v₀ : V) :
    (unfoldAt C v₀).IsWeaklyGuarded ↔ C.IsWeaklyGuarded := by
  simp_rw [Bisimulation.OneChart.isWeaklyGuarded_iff, unfoldAt_transGen_oneStep_iff]
  exact ⟨fun h v hv ↦ h (some v) ⟨v, rfl, hv⟩, fun h x ⟨w, hxw, hw⟩ ↦ by subst hxw; exact h w hw⟩

/-- Root loop unfolding `unfoldRoot C` preserves and reflects weak guardedness. -/
theorem unfoldRoot_isWeaklyGuarded_iff (C : Bisimulation.OneChart V A) :
    (unfoldRoot C).IsWeaklyGuarded ↔ C.IsWeaklyGuarded :=
  unfoldAt_isWeaklyGuarded_iff C C.start

private lemma unfoldProj_isStrongBisimulation (C : Bisimulation.OneChart V A) (v₀ : V)
    (s : Option V) :
    SetRel.IsStrongBisimulation
      (disjChartRawLTS C { unfoldAt C v₀ with start := s })
      (sumCoGraphRel (unfoldProj v₀)) := by
  set C' : Bisimulation.OneChart (Option V) A := { unfoldAt C v₀ with start := s }
  refine ⟨sumCoGraphRel_isSymm (unfoldProj v₀), fun _ _ hpq α _ hstep ↦ ?_⟩
  rcases hpq with ⟨u, x, heq, hu⟩ | ⟨x, u, heq, hu⟩
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rcases hstep with ⟨_, b, ha, hb, htr⟩ | ⟨_, _, ha, _, _⟩
    · cases Sum.inl.inj ha; subst hb
      cases α with
      | none =>
        rw [chartRawLTS_none] at htr
        exact ⟨Sum.inr (some b), (disjChartRawLTS_inr C C' none).mpr
          ((unfoldAt_trans_iff_proj C v₀ x none (some b)).mpr ⟨b, rfl, hu ▸ htr⟩),
          Or.inl ⟨b, some b, rfl, rfl⟩⟩
      | some β => cases β with
        | none =>
          rw [chartRawLTS_some_none] at htr; rcases htr with ⟨rfl, hterm⟩
          exact ⟨Sum.inr x, (disjChartRawLTS_inr C C' (some none)).mpr
            ⟨rfl, (unfoldAt_terminates_iff_proj C v₀ x).mpr (hu ▸ hterm)⟩,
            Or.inl ⟨u, x, rfl, hu⟩⟩
        | some act =>
          rw [chartRawLTS_some_some] at htr
          exact ⟨Sum.inr (some b), (disjChartRawLTS_inr C C' (some (some act))).mpr
            ((unfoldAt_trans_iff_proj C v₀ x (some act) (some b)).mpr ⟨b, rfl, hu ▸ htr⟩),
            Or.inl ⟨b, some b, rfl, rfl⟩⟩
    · cases ha
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rcases hstep with ⟨_, _, ha, _, _⟩ | ⟨_, b, ha, hb, htr⟩
    · cases ha
    · cases Sum.inr.inj ha; subst hb
      cases α with
      | none =>
        rw [chartRawLTS_none] at htr
        rcases (unfoldAt_trans_iff_proj C v₀ x none b).mp htr with ⟨w, rfl, hw⟩
        exact ⟨Sum.inl w, (disjChartRawLTS_inl C C' none).mpr (hu.symm ▸ hw),
          Or.inr ⟨some w, w, rfl, rfl⟩⟩
      | some β => cases β with
        | none =>
          rw [chartRawLTS_some_none] at htr; rcases htr with ⟨rfl, hterm⟩
          exact ⟨Sum.inl u, (disjChartRawLTS_inl C C' (some none)).mpr
            ⟨rfl, hu.symm ▸ (unfoldAt_terminates_iff_proj C v₀ x).mp hterm⟩,
            Or.inr ⟨x, u, rfl, hu⟩⟩
        | some act =>
          rw [chartRawLTS_some_some] at htr
          rcases (unfoldAt_trans_iff_proj C v₀ x (some act) b).mp htr with ⟨w, rfl, hw⟩
          exact ⟨Sum.inl w, (disjChartRawLTS_inl C C' (some (some act))).mpr (hu.symm ▸ hw),
            Or.inr ⟨some w, w, rfl, rfl⟩⟩

/-- Strong bisimilarity on `disjChartRawLTS` between `C` and `unfoldAt C v₀`. -/
theorem unfoldAt_disjChartRawLTS_strongBisim (C : Bisimulation.OneChart V A) (v₀ : V) :
    SetRel.StrongBisim (disjChartRawLTS C (unfoldAt C v₀))
      (Sum.inl C.start) (Sum.inr (some C.start)) :=
  SetRel.strongBisim_iff.mpr
    ⟨_, unfoldProj_isStrongBisimulation C v₀ (some C.start),
      Or.inl ⟨C.start, some C.start, rfl, rfl⟩⟩

/-- Strong bisimilarity on `disjChartRawLTS` between `C` and its root unfolding `unfoldRoot C`. -/
theorem unfoldRoot_disjChartRawLTS_strongBisim (C : Bisimulation.OneChart V A) :
    SetRel.StrongBisim (disjChartRawLTS C (unfoldRoot C))
      (Sum.inl C.start) (Sum.inr none) :=
  SetRel.strongBisim_iff.mpr
    ⟨_, unfoldProj_isStrongBisimulation C C.start none, Or.inl ⟨C.start, none, rfl, rfl⟩⟩

private lemma unfoldProj_isFunOneBisimulation (C : Bisimulation.OneChart V A) (v₀ : V)
    (s : Option V) (hs : unfoldProj v₀ s = C.start) :
    Bisimulation.OneChart.IsFunOneBisimulation { unfoldAt C v₀ with start := s } C
      (unfoldProj v₀) := by
  rw [Bisimulation.OneChart.isFunOneBisimulation_iff]
  refine ⟨hs, fun x ↦ ⟨?_, ?_, ?_⟩⟩
  · intro x' a hx'
    rcases (Bisimulation.OneChart.inducedTrans_iff _).mp hx' with ⟨m, hxm, hstep⟩
    rcases (unfoldAt_trans_iff_proj C v₀ m (some a) x').mp hstep with ⟨w, rfl, hw⟩
    exact (Bisimulation.OneChart.inducedTrans_iff C).mpr
      ⟨unfoldProj v₀ m, unfoldAt_reflTransGen_oneStep_proj C v₀ hxm, hw⟩
  · intro v' a hv'
    rcases (Bisimulation.OneChart.inducedTrans_iff C).mp hv' with ⟨m, hxm, hstep⟩
    obtain ⟨y, hxy, hy⟩ := unfoldAt_reflTransGen_oneStep_lift C v₀ hxm
    exact ⟨some v', (Bisimulation.OneChart.inducedTrans_iff _).mpr
      ⟨y, hxy, (unfoldAt_trans_iff_proj C v₀ y (some a) (some v')).mpr
        ⟨v', rfl, hy.symm ▸ hstep⟩⟩, rfl⟩
  · simp_rw [Bisimulation.OneChart.inducedTerminates_iff]
    exact ⟨fun ⟨m, hxm, ht⟩ ↦ ⟨unfoldProj v₀ m, unfoldAt_reflTransGen_oneStep_proj C v₀ hxm,
        (unfoldAt_terminates_iff_proj C v₀ m).mp ht⟩,
      fun ⟨m, hxm, ht⟩ ↦ by
        obtain ⟨y, hxy, hy⟩ := unfoldAt_reflTransGen_oneStep_lift C v₀ hxm
        exact ⟨y, hxy, (unfoldAt_terminates_iff_proj C v₀ y).mpr (hy.symm ▸ ht)⟩⟩

/-- The projection `unfoldProj v₀` is a functional $1$-bisimulation from `unfoldAt C v₀` to `C`. -/
theorem unfoldAt_isFunOneBisimulation (C : Bisimulation.OneChart V A) (v₀ : V) :
    Bisimulation.OneChart.IsFunOneBisimulation (unfoldAt C v₀) C (unfoldProj v₀) :=
  unfoldProj_isFunOneBisimulation C v₀ (some C.start) rfl

/-- The inclusion `Option.some` is a functional $1$-bisimulation from `C` to `unfoldAt C v₀`. -/
theorem some_isFunOneBisimulation_unfoldAt (C : Bisimulation.OneChart V A) (v₀ : V) :
    Bisimulation.OneChart.IsFunOneBisimulation C (unfoldAt C v₀) some := by
  rw [Bisimulation.OneChart.isFunOneBisimulation_iff]
  refine ⟨rfl, fun x ↦ ⟨?_, ?_, ?_⟩⟩
  · intro x' a hx'
    rcases (Bisimulation.OneChart.inducedTrans_iff C).mp hx' with ⟨m, hxm, hstep⟩
    obtain ⟨y, hxy, hy⟩ := unfoldAt_reflTransGen_oneStep_lift C v₀ (x := some x) hxm
    exact (Bisimulation.OneChart.inducedTrans_iff _).mpr
      ⟨y, hxy, (unfoldAt_trans_iff_proj C v₀ y (some a) (some x')).mpr ⟨x', rfl, hy.symm ▸ hstep⟩⟩
  · intro y' a hy'
    rcases (Bisimulation.OneChart.inducedTrans_iff _).mp hy' with ⟨m, hxm, hstep⟩
    rcases (unfoldAt_trans_iff_proj C v₀ m (some a) y').mp hstep with ⟨w, rfl, hw⟩
    exact ⟨w, (Bisimulation.OneChart.inducedTrans_iff C).mpr
      ⟨unfoldProj v₀ m, unfoldAt_reflTransGen_oneStep_proj C v₀ hxm, hw⟩, rfl⟩
  · simp_rw [Bisimulation.OneChart.inducedTerminates_iff]
    exact ⟨fun ⟨m, hxm, ht⟩ ↦ by
        obtain ⟨y, hxy, hy⟩ := unfoldAt_reflTransGen_oneStep_lift C v₀ (x := some x) hxm
        exact ⟨y, hxy, (unfoldAt_terminates_iff_proj C v₀ y).mpr (hy.symm ▸ ht)⟩,
      fun ⟨m, hxm, ht⟩ ↦ ⟨unfoldProj v₀ m, unfoldAt_reflTransGen_oneStep_proj C v₀ hxm,
        (unfoldAt_terminates_iff_proj C v₀ m).mp ht⟩⟩

/-- The projection `unfoldProj C.start` is a functional $1$-bisimulation from `unfoldRoot C` to
`C`. -/
theorem unfoldRoot_isFunOneBisimulation (C : Bisimulation.OneChart V A) :
    Bisimulation.OneChart.IsFunOneBisimulation (unfoldRoot C) C (unfoldProj C.start) :=
  unfoldProj_isFunOneBisimulation C C.start none rfl

/-- `unfoldRoot C` is functionally $1$-bisimilar to `C`. -/
theorem unfoldRoot_funOneBisimilar (C : Bisimulation.OneChart V A) :
    (unfoldRoot C).FunOneBisimilar C :=
  Bisimulation.OneChart.funOneBisimilar_iff.mpr
    ⟨unfoldProj C.start, unfoldRoot_isFunOneBisimulation C⟩

/-- `unfoldRoot C` is $1$-bisimilar to `C`. -/
theorem unfoldRoot_oneBisimilar (C : Bisimulation.OneChart V A) : (unfoldRoot C).OneBisimilar C :=
  (unfoldRoot_funOneBisimilar C).oneBisimilar

/-- `C` is $1$-bisimilar to its root unfolding `unfoldRoot C`. -/
theorem oneBisimilar_unfoldRoot (C : Bisimulation.OneChart V A) : C.OneBisimilar (unfoldRoot C) :=
  (unfoldRoot_oneBisimilar C).symm

end LoopUnfolding

/-! ### 5. Silent-Cycle Condensation (`tauSCCSetoid`, `condenseSilentCycles`) -/

section SilentCycleCondensation

variable {V : Type u} {A : Type v}

/-- The mutual $1$-reachability equivalence relation (silent strongly connected components) on
the vertices of a $1$-chart `C`. -/
def tauSCCSetoid (C : Bisimulation.OneChart V A) : Setoid V where
  r u v := Relation.ReflTransGen C.oneStep u v ∧ Relation.ReflTransGen C.oneStep v u
  iseqv := ⟨fun _ ↦ ⟨.refl, .refl⟩, fun h ↦ ⟨h.2, h.1⟩,
    fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩⟩

/-- Definitional expansion of `tauSCCSetoid`. -/
lemma tauSCCSetoid_def (C : Bisimulation.OneChart V A) :
    (tauSCCSetoid C).r = fun u v ↦
      Relation.ReflTransGen C.oneStep u v ∧ Relation.ReflTransGen C.oneStep v u := by rfl

/-- Characterization of equivalence in `tauSCCSetoid C`. -/
lemma tauSCCSetoid_iff (C : Bisimulation.OneChart V A) {u v : V} :
    (tauSCCSetoid C).r u v ↔
      Relation.ReflTransGen C.oneStep u v ∧ Relation.ReflTransGen C.oneStep v u := by rfl

/-- Condensing all silent strongly connected components of `C` into quotient vertices and dropping
intra-component silent self-loops yields a weakly guarded $1$-chart. -/
def condenseSilentCycles (C : Bisimulation.OneChart V A) :
    Bisimulation.OneChart (Quotient (tauSCCSetoid C)) A where
  start := ⟦C.start⟧
  transSet := { t : Quotient (tauSCCSetoid C) × Option A × Quotient (tauSCCSetoid C) |
    match t.2.1 with
    | none => t.1 ≠ t.2.2 ∧ ∃ v₁ v₂ : V, ⟦v₁⟧ = t.1 ∧ ⟦v₂⟧ = t.2.2 ∧ C.oneStep v₁ v₂
    | some a => ∃ v₁ v₂ : V, ⟦v₁⟧ = t.1 ∧ ⟦v₂⟧ = t.2.2 ∧ C.properStep a v₁ v₂ }
  terminatesSet := { q : Quotient (tauSCCSetoid C) | ∃ v : V, ⟦v⟧ = q ∧ C.terminates v }
  finiteVerts := (C.factorChart (tauSCCSetoid C)).finiteVerts
  finiteTrans := by
    have := (C.factorChart (tauSCCSetoid C)).finiteTrans
    let incl :
        { t : Quotient (tauSCCSetoid C) × Option A × Quotient (tauSCCSetoid C) //
          match t.2.1 with
          | none => t.1 ≠ t.2.2 ∧
              ∃ v₁ v₂ : V, ⟦v₁⟧ = t.1 ∧ ⟦v₂⟧ = t.2.2 ∧ C.oneStep v₁ v₂
          | some a => ∃ v₁ v₂ : V, ⟦v₁⟧ = t.1 ∧ ⟦v₂⟧ = t.2.2 ∧ C.properStep a v₁ v₂ } →
        { t : Quotient (tauSCCSetoid C) × Option A × Quotient (tauSCCSetoid C) //
          (C.factorChart (tauSCCSetoid C)).trans t.1 t.2.1 t.2.2 } := fun ⟨t, ht⟩ ↦
      match t with
      | (q₁, none, q₂) => ⟨(q₁, none, q₂), ht.2⟩
      | (q₁, some a, q₂) => ⟨(q₁, some a, q₂), ht⟩
    refine Finite.of_injective incl ?_
    rintro ⟨⟨_, α₁, _⟩, _⟩ ⟨⟨_, β₁, _⟩, _⟩ heq
    cases α₁ <;> cases β₁ <;>
      · dsimp only [incl] at heq; have hval := congrArg Subtype.val heq; exact Subtype.ext hval

/-- Start vertex of `condenseSilentCycles C`. -/
@[simp, grind =] lemma condenseSilentCycles_start (C : Bisimulation.OneChart V A) :
    (condenseSilentCycles C).start = ⟦C.start⟧ := by rfl

/-- Silent transitions of `condenseSilentCycles C` connect distinct silent SCCs. -/
lemma condenseSilentCycles_trans_none (C : Bisimulation.OneChart V A)
    {q₁ q₂ : Quotient (tauSCCSetoid C)} :
    (condenseSilentCycles C).trans q₁ none q₂ ↔
      q₁ ≠ q₂ ∧ ∃ v₁ v₂ : V, ⟦v₁⟧ = q₁ ∧ ⟦v₂⟧ = q₂ ∧ C.oneStep v₁ v₂ := by rfl

/-- Proper action transitions of `condenseSilentCycles C`. -/
lemma condenseSilentCycles_trans_some (C : Bisimulation.OneChart V A) (a : A)
    {q₁ q₂ : Quotient (tauSCCSetoid C)} :
    (condenseSilentCycles C).trans q₁ (some a) q₂ ↔
      ∃ v₁ v₂ : V, ⟦v₁⟧ = q₁ ∧ ⟦v₂⟧ = q₂ ∧ C.properStep a v₁ v₂ := by rfl

/-- Characterization of `oneStep` in `condenseSilentCycles C`. -/
lemma condenseSilentCycles_oneStep_iff (C : Bisimulation.OneChart V A)
    {q₁ q₂ : Quotient (tauSCCSetoid C)} :
    (condenseSilentCycles C).oneStep q₁ q₂ ↔
      q₁ ≠ q₂ ∧ ∃ v₁ v₂ : V, ⟦v₁⟧ = q₁ ∧ ⟦v₂⟧ = q₂ ∧ C.oneStep v₁ v₂ := by rfl

/-- Characterization of `properStep` in `condenseSilentCycles C`. -/
lemma condenseSilentCycles_properStep_iff (C : Bisimulation.OneChart V A) (a : A)
    {q₁ q₂ : Quotient (tauSCCSetoid C)} :
    (condenseSilentCycles C).properStep a q₁ q₂ ↔
      ∃ v₁ v₂ : V, ⟦v₁⟧ = q₁ ∧ ⟦v₂⟧ = q₂ ∧ C.properStep a v₁ v₂ := by rfl

/-- Termination in `condenseSilentCycles C`. -/
lemma condenseSilentCycles_terminates_iff (C : Bisimulation.OneChart V A)
    {q : Quotient (tauSCCSetoid C)} :
    (condenseSilentCycles C).terminates q ↔ ∃ v : V, ⟦v⟧ = q ∧ C.terminates v := by rfl

private lemma condenseSilentCycles_oneStep_imp_reflTransGen (C : Bisimulation.OneChart V A)
    {u v : V} (h : (condenseSilentCycles C).oneStep (Quotient.mk (tauSCCSetoid C) u)
      (Quotient.mk (tauSCCSetoid C) v)) :
    Relation.ReflTransGen C.oneStep u v := by
  rcases h with ⟨_, _, _, hu, hv, hstep⟩
  exact ((Quotient.eq.mp hu).2.tail hstep).trans (Quotient.eq.mp hv).1

/-- Silent reachability in `condenseSilentCycles C` coincides with silent reachability in `C`. -/
theorem tauStar_condenseSilentCycles_iff (C : Bisimulation.OneChart V A) (u v : V) :
    Relation.ReflTransGen (condenseSilentCycles C).oneStep
        (Quotient.mk (tauSCCSetoid C) u) (Quotient.mk (tauSCCSetoid C) v) ↔
      Relation.ReflTransGen C.oneStep u v := by
  constructor
  · intro h
    have haux : ∀ (q₁ q₂ : Quotient (tauSCCSetoid C)),
        Relation.ReflTransGen (condenseSilentCycles C).oneStep q₁ q₂ →
        ∀ a b : V, Quotient.mk (tauSCCSetoid C) a = q₁ →
          Quotient.mk (tauSCCSetoid C) b = q₂ → Relation.ReflTransGen C.oneStep a b := by
      intro q₁ q₂ htr; induction htr with
      | refl => exact fun a b ha hb ↦ (Quotient.eq.mp (ha.trans hb.symm)).1
      | @tail qm _ _ hstep ih =>
        intro a b ha hb
        refine Quotient.inductionOn qm (fun m hstep ih ↦ ?_) hstep ih
        exact (ih a m ha rfl).trans
          (condenseSilentCycles_oneStep_imp_reflTransGen C (hb.symm ▸ hstep))
    exact haux _ _ h u v rfl rfl
  · intro h; induction h with
    | refl => exact .refl
    | @tail w v' _ hstep ih =>
      by_cases heq : Quotient.mk (tauSCCSetoid C) w = Quotient.mk (tauSCCSetoid C) v'
      · exact heq ▸ ih
      · exact ih.tail ⟨heq, w, v', rfl, rfl, hstep⟩

/-- Condensing silent SCCs always yields a weakly guarded $1$-chart. -/
theorem condenseSilentCycles_isWeaklyGuarded (C : Bisimulation.OneChart V A) :
    (condenseSilentCycles C).IsWeaklyGuarded := by
  rw [Bisimulation.OneChart.isWeaklyGuarded_iff]
  intro q hcyc
  refine Quotient.inductionOn q (fun u hcyc ↦ ?_) hcyc
  rcases transGen_cases_head hcyc with hself | ⟨q', hstep, hback⟩
  · exact hself.1 rfl
  · refine Quotient.inductionOn q' (fun w hstep hback ↦ ?_) hstep hback
    exact hstep.1 (Quotient.sound ⟨condenseSilentCycles_oneStep_imp_reflTransGen C hstep,
      (tauStar_condenseSilentCycles_iff C w u).mp hback.to_reflTransGen⟩)

/-- The quotient projection is a functional $1$-bisimulation from `C` to
`condenseSilentCycles C`. -/
theorem condenseSilentCycles_funOneBisimilar (C : Bisimulation.OneChart V A) :
    Bisimulation.OneChart.IsFunOneBisimulation C (condenseSilentCycles C)
      (Quotient.mk (tauSCCSetoid C)) := by
  rw [Bisimulation.OneChart.isFunOneBisimulation_iff]
  refine ⟨rfl, fun u ↦ ⟨?_, ?_, ?_⟩⟩
  · intro u' a hu'
    rcases (Bisimulation.OneChart.inducedTrans_iff C).mp hu' with ⟨m, hum, hstep⟩
    exact (Bisimulation.OneChart.inducedTrans_iff _).mpr
      ⟨⟦m⟧, (tauStar_condenseSilentCycles_iff C u m).mpr hum, m, u', rfl, rfl, hstep⟩
  · intro q' a hq'
    rcases (Bisimulation.OneChart.inducedTrans_iff _).mp hq' with ⟨_, huqm, m', v', hm', hv', hstep⟩
    exact ⟨v', (Bisimulation.OneChart.inducedTrans_iff C).mpr
      ⟨m', (tauStar_condenseSilentCycles_iff C u m').mp (hm'.symm ▸ huqm), hstep⟩, hv'⟩
  · simp_rw [Bisimulation.OneChart.inducedTerminates_iff]
    exact ⟨fun ⟨m, hum, ht⟩ ↦ ⟨⟦m⟧, (tauStar_condenseSilentCycles_iff C u m).mpr hum, m, rfl, ht⟩,
      fun ⟨_, huqm, m', hm', ht⟩ ↦
        ⟨m', (tauStar_condenseSilentCycles_iff C u m').mp (hm'.symm ▸ huqm), ht⟩⟩

/-- Any $1$-chart `C` is $1$-bisimilar to its silent-cycle condensation
`condenseSilentCycles C`. -/
theorem condenseSilentCycles_oneBisimilar (C : Bisimulation.OneChart V A) :
    C.OneBisimilar (condenseSilentCycles C) :=
  (Bisimulation.OneChart.funOneBisimilar_iff.mpr
    ⟨Quotient.mk (tauSCCSetoid C), condenseSilentCycles_funOneBisimilar C⟩).oneBisimilar

/-- Any $1$-chart `C` is branching bisimilar on `disjChartRawLTS` to its silent-cycle
condensation `condenseSilentCycles C`. -/
theorem condenseSilentCycles_branchingBisim (C : Bisimulation.OneChart V A) :
    SetRel.BranchingBisim (disjChartRawLTS C (condenseSilentCycles C)) none
      (Sum.inl C.start) (Sum.inr (Quotient.mk (tauSCCSetoid C) C.start)) := by
  set Cq := condenseSilentCycles C
  refine SetRel.branchingBisim_iff.mpr ⟨sumGraphRel (Quotient.mk (tauSCCSetoid C)),
    ⟨sumGraphRel_isSymm _, fun _ _ hpq α _ hstep ↦ ?_⟩, Or.inl ⟨C.start, ⟦C.start⟧, rfl, rfl⟩⟩
  rcases hpq with ⟨u, _, heq, hu⟩ | ⟨_, u, heq, hu⟩
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; subst hu
    rcases hstep with ⟨_, b, ha, hb, htr⟩ | ⟨_, _, ha, _, _⟩
    · cases Sum.inl.inj ha; subst hb
      cases α with
      | none =>
        rw [chartRawLTS_none] at htr
        by_cases hsame : Quotient.mk (tauSCCSetoid C) u = Quotient.mk (tauSCCSetoid C) b
        · exact ⟨Sum.inr ⟦u⟧, Sum.inr ⟦u⟧, SetRel.tauStar_refl _ _ _,
            SetRel.mem_optStep_tau_refl _ _ _, Or.inl ⟨u, ⟦u⟧, rfl, rfl⟩,
            Or.inl ⟨b, ⟦u⟧, rfl, hsame.symm⟩⟩
        · exact ⟨Sum.inr ⟦u⟧, Sum.inr ⟦b⟧, SetRel.tauStar_refl _ _ _,
            SetRel.mem_optStep_of_step _ ((disjChartRawLTS_inr C Cq none).mpr
              ⟨hsame, u, b, rfl, rfl, htr⟩),
            Or.inl ⟨u, ⟦u⟧, rfl, rfl⟩, Or.inl ⟨b, ⟦b⟧, rfl, rfl⟩⟩
      | some β => cases β with
        | none =>
          rw [chartRawLTS_some_none] at htr; rcases htr with ⟨rfl, hterm⟩
          exact ⟨Sum.inr ⟦u⟧, Sum.inr ⟦u⟧, SetRel.tauStar_refl _ _ _,
            SetRel.mem_optStep_of_step _ ((disjChartRawLTS_inr C Cq (some none)).mpr
              ⟨rfl, u, rfl, hterm⟩),
            Or.inl ⟨u, ⟦u⟧, rfl, rfl⟩, Or.inl ⟨u, ⟦u⟧, rfl, rfl⟩⟩
        | some act =>
          rw [chartRawLTS_some_some] at htr
          exact ⟨Sum.inr ⟦u⟧, Sum.inr ⟦b⟧, SetRel.tauStar_refl _ _ _,
            SetRel.mem_optStep_of_step _ ((disjChartRawLTS_inr C Cq (some (some act))).mpr
              ⟨u, b, rfl, rfl, htr⟩),
            Or.inl ⟨u, ⟦u⟧, rfl, rfl⟩, Or.inl ⟨b, ⟦b⟧, rfl, rfl⟩⟩
    · cases ha
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; subst hu
    rcases hstep with ⟨_, _, ha, _, _⟩ | ⟨_, b, ha, hb, htr⟩
    · cases ha
    · cases Sum.inr.inj ha; subst hb
      cases α with
      | none =>
        rw [chartRawLTS_none] at htr; rcases htr with ⟨_, u', v', hu', hv', htr'⟩
        exact ⟨Sum.inl u', Sum.inl v',
          (tauStar_disjChartRawLTS_inl_inl C Cq).mpr
            ((tauStar_chartRawLTS_iff C).mpr (Quotient.eq.mp hu').2),
          SetRel.mem_optStep_of_step _ ((disjChartRawLTS_inl C Cq none).mpr htr'),
          Or.inr ⟨⟦u⟧, u', rfl, hu'⟩, Or.inr ⟨b, v', rfl, hv'⟩⟩
      | some β => cases β with
        | none =>
          rw [chartRawLTS_some_none] at htr; rcases htr with ⟨rfl, u', hu', hterm⟩
          exact ⟨Sum.inl u', Sum.inl u',
            (tauStar_disjChartRawLTS_inl_inl C Cq).mpr
              ((tauStar_chartRawLTS_iff C).mpr (Quotient.eq.mp hu').2),
            SetRel.mem_optStep_of_step _ ((disjChartRawLTS_inl C Cq (some none)).mpr ⟨rfl, hterm⟩),
            Or.inr ⟨⟦u⟧, u', rfl, hu'⟩, Or.inr ⟨⟦u⟧, u', rfl, hu'⟩⟩
        | some act =>
          rw [chartRawLTS_some_some] at htr; rcases htr with ⟨u', v', hu', hv', htr'⟩
          exact ⟨Sum.inl u', Sum.inl v',
            (tauStar_disjChartRawLTS_inl_inl C Cq).mpr
              ((tauStar_chartRawLTS_iff C).mpr (Quotient.eq.mp hu').2),
            SetRel.mem_optStep_of_step _ ((disjChartRawLTS_inl C Cq (some (some act))).mpr htr'),
            Or.inr ⟨⟦u⟧, u', rfl, hu'⟩, Or.inr ⟨b, v', rfl, hv'⟩⟩

end SilentCycleCondensation

/-! ### 6. Factor-Chart Weak Guardedness and Congruence -/

section FactorChartCongruence

variable {V : Type u} {A : Type v}

private lemma factorChart_lift_step_of_isStrongBisimulation
    {C : Bisimulation.OneChart V A} {s : Setoid V}
    (hs : SetRel.IsStrongBisimulation (chartRawLTS C) { p : V × V | s.r p.1 p.2 })
    {u : V} {α : Option (Option A)} {q' : Quotient s}
    (hstep : (Quotient.mk s u, q') ∈ chartRawLTS (C.factorChart s) α) :
    ∃ v : V, (u, v) ∈ chartRawLTS C α ∧ Quotient.mk s v = q' := by
  cases α with
  | none =>
    rw [chartRawLTS_none] at hstep; rcases hstep with ⟨u', v', hu', hv', htr⟩
    obtain ⟨v, huv, hvv'⟩ := hs.step (Quotient.eq.mp hu') ((chartRawLTS_none C).mpr htr)
    exact ⟨v, huv, (Quotient.sound (Setoid.symm hvv')).trans hv'⟩
  | some β => cases β with
    | none =>
      rw [chartRawLTS_some_none] at hstep; rcases hstep with ⟨heq, u', hu', hterm⟩
      obtain ⟨_, huv, _⟩ :=
        hs.step (Quotient.eq.mp hu') ((chartRawLTS_some_none C).mpr ⟨rfl, hterm⟩)
      exact ⟨u, ⟨rfl, huv.2⟩, heq⟩
    | some act =>
      rw [chartRawLTS_some_some] at hstep; rcases hstep with ⟨u', v', hu', hv', htr⟩
      obtain ⟨v, huv, hvv'⟩ := hs.step (Quotient.eq.mp hu') ((chartRawLTS_some_some C act).mpr htr)
      exact ⟨v, huv, (Quotient.sound (Setoid.symm hvv')).trans hv'⟩

/-- Quotienting a weakly guarded $1$-chart by a strong-bisimulation setoid preserves weak
guardedness. -/
theorem factorChart_isWeaklyGuarded_of_isStrongBisimulation {C : Bisimulation.OneChart V A}
    (hwg : C.IsWeaklyGuarded) (s : Setoid V)
    (hs : SetRel.IsStrongBisimulation (chartRawLTS C) { p : V × V | s.r p.1 p.2 }) :
    (C.factorChart s).IsWeaklyGuarded := by
  rw [isWeaklyGuarded_iff_not_diverges] at hwg ⊢
  intro q hdiv; rcases SetRel.diverges_iff.mp hdiv with ⟨qf, hq0, hqf⟩
  refine Quotient.inductionOn q (fun v₀ hq0 ↦ ?_) hq0
  have hlift : ∀ n : ℕ, ∀ u : V, Quotient.mk s u = qf n →
      ∃ v : V, (u, v) ∈ chartRawLTS C none ∧ Quotient.mk s v = qf (n + 1) :=
    fun n u hu ↦ factorChart_lift_step_of_isStrongBisimulation hs (hu.symm ▸ hqf n)
  let seq : (n : ℕ) → { v : V // Quotient.mk s v = qf n } :=
    Nat.rec ⟨v₀, hq0.symm⟩ (fun n prev ↦
      ⟨Classical.choose (hlift n prev.1 prev.2),
       (Classical.choose_spec (hlift n prev.1 prev.2)).2⟩)
  exact hwg v₀ (SetRel.diverges_iff.mpr
    ⟨fun n ↦ (seq n).1, rfl, fun n ↦ (Classical.choose_spec (hlift n (seq n).1 (seq n).2)).1⟩)

/-- If a setoid `s` is a strong bisimulation on `chartRawLTS C`, then `C` and `C.factorChart s`
are strongly bisimilar on `disjChartRawLTS`. -/
theorem factorChart_disjChartRawLTS_strongBisim_of_isStrongBisimulation
    {C : Bisimulation.OneChart V A} (s : Setoid V)
    (hs : SetRel.IsStrongBisimulation (chartRawLTS C) { p : V × V | s.r p.1 p.2 }) :
    SetRel.StrongBisim (disjChartRawLTS C (C.factorChart s))
      (Sum.inl C.start) (Sum.inr (Quotient.mk s C.start)) := by
  set Cq := C.factorChart s
  refine SetRel.strongBisim_iff.mpr ⟨sumGraphRel (Quotient.mk s),
    ⟨sumGraphRel_isSymm _, fun _ _ hpq α _ hstep ↦ ?_⟩, Or.inl ⟨C.start, ⟦C.start⟧, rfl, rfl⟩⟩
  rcases hpq with ⟨u, _, heq, hu⟩ | ⟨_, u, heq, hu⟩
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; subst hu
    rcases hstep with ⟨_, b, ha, hb, htr⟩ | ⟨_, _, ha, _, _⟩
    · cases Sum.inl.inj ha; subst hb
      cases α with
      | none =>
        exact ⟨Sum.inr ⟦b⟧, (disjChartRawLTS_inr C Cq none).mpr ⟨u, b, rfl, rfl, htr⟩,
          Or.inl ⟨b, ⟦b⟧, rfl, rfl⟩⟩
      | some β => cases β with
        | none =>
          rw [chartRawLTS_some_none] at htr; rcases htr with ⟨rfl, hterm⟩
          exact ⟨Sum.inr ⟦u⟧,
            (disjChartRawLTS_inr C Cq (some none)).mpr ⟨rfl, u, rfl, hterm⟩,
            Or.inl ⟨u, ⟦u⟧, rfl, rfl⟩⟩
        | some act =>
          exact ⟨Sum.inr ⟦b⟧,
            (disjChartRawLTS_inr C Cq (some (some act))).mpr ⟨u, b, rfl, rfl, htr⟩,
            Or.inl ⟨b, ⟦b⟧, rfl, rfl⟩⟩
    · cases ha
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; subst hu
    rcases hstep with ⟨_, _, ha, _, _⟩ | ⟨_, b, ha, hb, htr⟩
    · cases ha
    · cases Sum.inr.inj ha; subst hb
      obtain ⟨v, huv, hv⟩ := factorChart_lift_step_of_isStrongBisimulation hs htr
      exact ⟨Sum.inl v, (disjChartRawLTS_inl C Cq α).mpr huv, Or.inr ⟨b, v, rfl, hv⟩⟩

/-- If `s` is a strong bisimulation on `chartRawLTS C`, then the quotient projection is a
functional $1$-bisimulation from `C` to `C.factorChart s` (without assuming `C.IsOneFree`). -/
theorem factorChart_isFunOneBisimulation_of_isStrongBisimulation
    {C : Bisimulation.OneChart V A} (s : Setoid V)
    (hs : SetRel.IsStrongBisimulation (chartRawLTS C) { p : V × V | s.r p.1 p.2 }) :
    Bisimulation.OneChart.IsFunOneBisimulation C (C.factorChart s) (Quotient.mk s) := by
  have hliftTau : ∀ {q₁ q₂ : Quotient s},
      Relation.ReflTransGen (C.factorChart s).oneStep q₁ q₂ →
      ∀ u : V, Quotient.mk s u = q₁ →
        ∃ v : V, Relation.ReflTransGen C.oneStep u v ∧ Quotient.mk s v = q₂ := by
    intro _ _ htr; induction htr with
    | refl => exact fun u hu ↦ ⟨u, .refl, hu⟩
    | tail _ hstep ih =>
      intro u hu; obtain ⟨w, huw, hw⟩ := ih u hu
      obtain ⟨v, hwv, hv⟩ := factorChart_lift_step_of_isStrongBisimulation hs
        (α := none) (hw.symm ▸ hstep)
      exact ⟨v, huw.tail hwv, hv⟩
  have hprojTau : ∀ {u v : V}, Relation.ReflTransGen C.oneStep u v →
      Relation.ReflTransGen (C.factorChart s).oneStep (Quotient.mk s u) (Quotient.mk s v) := by
    intro _ _ htr; induction htr with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail ⟨_, _, rfl, rfl, hstep⟩
  rw [Bisimulation.OneChart.isFunOneBisimulation_iff]
  refine ⟨rfl, fun u ↦ ⟨?_, ?_, ?_⟩⟩
  · intro u' a hu'
    rcases (Bisimulation.OneChart.inducedTrans_iff C).mp hu' with ⟨m, hum, hstep⟩
    exact (Bisimulation.OneChart.inducedTrans_iff _).mpr ⟨⟦m⟧, hprojTau hum, m, u', rfl, rfl, hstep⟩
  · intro q' a hq'
    rcases (Bisimulation.OneChart.inducedTrans_iff _).mp hq' with ⟨_, huqm, hstep⟩
    obtain ⟨m, hum, hm⟩ := hliftTau huqm u rfl
    obtain ⟨v', hmv', hv'⟩ := factorChart_lift_step_of_isStrongBisimulation hs
      (α := some (some a)) (hm.symm ▸ hstep)
    exact ⟨v', (Bisimulation.OneChart.inducedTrans_iff C).mpr ⟨m, hum, hmv'⟩, hv'⟩
  · simp_rw [Bisimulation.OneChart.inducedTerminates_iff]
    refine ⟨fun ⟨m, hum, ht⟩ ↦ ⟨⟦m⟧, hprojTau hum, m, rfl, ht⟩, fun ⟨_, huqm, hterm⟩ ↦ ?_⟩
    obtain ⟨m, hum, hm⟩ := hliftTau huqm u rfl
    obtain ⟨_, hstep, _⟩ := factorChart_lift_step_of_isStrongBisimulation hs
      (α := some none) (u := m) (q' := Quotient.mk s m) ⟨rfl, hm.symm ▸ hterm⟩
    exact ⟨m, hum, hstep.2⟩

/-- Congruence of $1$-bisimilarity under strong-bisimulation quotienting (`factorChart`). -/
theorem factorChart_oneBisimilar_congruence {V₁ : Type u} {V₂ : Type w}
    {C₁ : Bisimulation.OneChart V₁ A} {C₂ : Bisimulation.OneChart V₂ A}
    (hbis : C₁.OneBisimilar C₂)
    (s₁ : Setoid V₁) (s₂ : Setoid V₂)
    (hs₁ : SetRel.IsStrongBisimulation (chartRawLTS C₁) { p : V₁ × V₁ | s₁.r p.1 p.2 })
    (hs₂ : SetRel.IsStrongBisimulation (chartRawLTS C₂) { p : V₂ × V₂ | s₂.r p.1 p.2 }) :
    (C₁.factorChart s₁).OneBisimilar (C₂.factorChart s₂) := by
  have h₁ : C₁.OneBisimilar (C₁.factorChart s₁) :=
    (Bisimulation.OneChart.funOneBisimilar_iff.mpr
      ⟨Quotient.mk s₁,
        factorChart_isFunOneBisimulation_of_isStrongBisimulation s₁ hs₁⟩).oneBisimilar
  have h₂ : C₂.OneBisimilar (C₂.factorChart s₂) :=
    (Bisimulation.OneChart.funOneBisimilar_iff.mpr
      ⟨Quotient.mk s₂,
        factorChart_isFunOneBisimulation_of_isStrongBisimulation s₂ hs₂⟩).oneBisimilar
  exact h₁.symm.trans (hbis.trans h₂)

end FactorChartCongruence

/-! ### 7. Unified Congruence Theorem for Loop Unfolding and Silent-Cycle Elimination -/

section UnifiedBridge

/-- Unified bisimulation congruence for loop unfolding, induced $1$-free charts, and silent-cycle
condensation across distinct vertex universes. -/
theorem oneChart_bisimCongruence_loopUnfolding
    {V₁ : Type u} {V₂ : Type w} {A : Type v}
    {C₁ : Bisimulation.OneChart V₁ A} {C₂ : Bisimulation.OneChart V₂ A}
    (hbis : C₁.OneBisimilar C₂) :
    ((unfoldRoot C₁).IsWeaklyGuarded ↔ C₁.IsWeaklyGuarded) ∧
    SetRel.StrongBisim (disjChartRawLTS C₁ (unfoldRoot C₁))
      (Sum.inl C₁.start) (Sum.inr none) ∧
    (unfoldRoot C₁).OneBisimilar (unfoldRoot C₂) ∧
    C₁.inducedChart.OneBisimilar C₂.inducedChart ∧
    (condenseSilentCycles C₁).OneBisimilar (condenseSilentCycles C₂) ∧
    SetRel.BranchingBisim (disjChartRawLTS C₁ (condenseSilentCycles C₁)) none
      (Sum.inl C₁.start) (Sum.inr (Quotient.mk (tauSCCSetoid C₁) C₁.start)) := by
  have hind₁ : C₁.inducedChart.OneBisimilar C₁ :=
    (Bisimulation.OneChart.funOneBisimilar_iff.mpr
      ⟨id, Bisimulation.OneChart.funOneBisimilar_inducedChart C₁⟩).oneBisimilar
  have hind₂ : C₂.OneBisimilar C₂.inducedChart :=
    (Bisimulation.OneChart.funOneBisimilar_iff.mpr
      ⟨id, Bisimulation.OneChart.inducedChart_funOneBisimilar C₂⟩).oneBisimilar
  refine ⟨unfoldRoot_isWeaklyGuarded_iff C₁, unfoldRoot_disjChartRawLTS_strongBisim C₁,
    (unfoldRoot_oneBisimilar C₁).trans (hbis.trans (oneBisimilar_unfoldRoot C₂)),
    hind₁.trans (hbis.trans hind₂),
    (condenseSilentCycles_oneBisimilar C₁).symm.trans
      (hbis.trans (condenseSilentCycles_oneBisimilar C₂)),
    condenseSilentCycles_branchingBisim C₁⟩

end UnifiedBridge

/-! ### 8. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete $2$-state witness with a silent $2$-cycle `0 →_1 1 →_1 0`, proper transition
`1 →_() 0`, and termination at `1`: the chart is not weakly guarded and diverges silently, yet
`condenseSilentCycles C` is weakly guarded, branching bisimilar, and $1$-bisimilar to `C`. -/
private theorem exists_silentCycle_elimination_witness :
    ∃ C : Bisimulation.OneChart (Fin 2) Unit,
      ¬ C.IsWeaklyGuarded ∧
      SetRel.Diverges (chartRawLTS C) none C.start ∧
      (condenseSilentCycles C).IsWeaklyGuarded ∧
      SetRel.BranchingBisim (disjChartRawLTS C (condenseSilentCycles C)) none
        (Sum.inl C.start) (Sum.inr (Quotient.mk (tauSCCSetoid C) C.start)) ∧
      C.OneBisimilar (condenseSilentCycles C) := by
  let C : Bisimulation.OneChart (Fin 2) Unit :=
    { start := 0
      transSet := { t |
        (t.2.1 = none ∧ ((t.1 = 0 ∧ t.2.2 = 1) ∨ (t.1 = 1 ∧ t.2.2 = 0))) ∨
          (t.2.1 = some () ∧ t.1 = 1 ∧ t.2.2 = 0) }
      terminatesSet := { u | u = 1 }
      finiteVerts := inferInstance, finiteTrans := inferInstance }
  have h01 : C.oneStep 0 1 := Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have h10 : C.oneStep 1 0 := Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  have hcyc : Relation.TransGen C.oneStep 0 0 := (Relation.TransGen.single h01).tail h10
  have hnotwg : ¬ C.IsWeaklyGuarded := by
    by_contra hwg; exact (Bisimulation.OneChart.isWeaklyGuarded_iff C).mp hwg 0 hcyc
  exact ⟨C, hnotwg,
    SetRel.diverges_iff.mpr (Bisimulation.OneChart.exists_infinite_of_transGen_self hcyc),
    condenseSilentCycles_isWeaklyGuarded C, condenseSilentCycles_branchingBisim C,
    condenseSilentCycles_oneBisimilar C⟩

/-- Concrete $2$-state weakly guarded, non-$1$-free witness with a proper root loop
`0 →_1 1 →_() 0`, confirming weak guardedness preservation, strong bisimilarity, $1$-bisimilarity,
and elimination of incoming edges to the unfolded root `none` in `unfoldRoot C`. -/
private theorem exists_weaklyGuarded_loopUnfolding_witness :
    ∃ C : Bisimulation.OneChart (Fin 2) Unit,
      C.IsWeaklyGuarded ∧
      ¬ C.IsOneFree ∧
      C.InducedTrans () C.start C.start ∧
      (unfoldRoot C).IsWeaklyGuarded ∧
      SetRel.StrongBisim (disjChartRawLTS C (unfoldRoot C)) (Sum.inl C.start) (Sum.inr none) ∧
      C.OneBisimilar (unfoldRoot C) ∧
      ¬ (∃ x : Option (Fin 2),
        (unfoldRoot C).oneStep x none ∨ (unfoldRoot C).properStep () x none) := by
  let C : Bisimulation.OneChart (Fin 2) Unit :=
    { start := 0
      transSet := { t |
        (t.2.1 = none ∧ t.1 = 0 ∧ t.2.2 = 1) ∨ (t.2.1 = some () ∧ t.1 = 1 ∧ t.2.2 = 0) }
      terminatesSet := { u | u = 1 }
      finiteVerts := inferInstance, finiteTrans := inferInstance }
  have h01 : C.oneStep 0 1 := Or.inl ⟨rfl, rfl, rfl⟩
  have h10 : C.properStep () 1 0 := Or.inr ⟨rfl, rfl, rfl⟩
  have hwg : C.IsWeaklyGuarded := by
    rw [Bisimulation.OneChart.isWeaklyGuarded_iff]
    intro v hcyc
    have hstep : ∀ a b : Fin 2, C.oneStep a b → a = 0 ∧ b = 1 := by
      rintro a b (⟨_, ha, hb⟩ | ⟨hbad, _⟩)
      · exact ⟨ha, hb⟩
      · cases hbad
    have h0ne1 : (0 : Fin 2) ≠ 1 := fun h ↦ by apply_fun Fin.val at h; norm_num at h
    rcases transGen_cases_head hcyc with hself | ⟨w, hvw, hwv⟩
    · exact h0ne1 ((hstep v v hself).1.symm.trans (hstep v v hself).2)
    · rcases transGen_cases_head hwv with h1 | ⟨z, hwz, _⟩
      · exact h0ne1 ((hstep w v h1).1.symm.trans (hstep v w hvw).2)
      · exact h0ne1 ((hstep w z hwz).1.symm.trans (hstep v w hvw).2)
  have hnotfree : ¬ C.IsOneFree := by
    rw [Bisimulation.OneChart.isOneFree_iff]; push Not; exact ⟨0, 1, h01⟩
  have hcong := oneChart_bisimCongruence_loopUnfolding (Bisimulation.OneChart.OneBisimilar.refl C)
  have hnoin : ¬ (∃ x : Option (Fin 2),
      (unfoldRoot C).oneStep x none ∨ (unfoldRoot C).properStep () x none) := by
    rintro ⟨x, h | h⟩
    · exact (unfoldRoot_trans_none_right C x none).mp h
    · exact (unfoldRoot_trans_none_right C x (some ())).mp h
  exact ⟨C, hwg, hnotfree, (Bisimulation.OneChart.inducedTrans_iff C).mpr ⟨1, .single h01, h10⟩,
    hcong.1.mpr hwg, hcong.2.1, oneBisimilar_unfoldRoot C, hnoin⟩

end Witnesses

end Logic.BisimulationSpectrumInterop

end PaperLib
