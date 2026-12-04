module

public import Mathlib.Data.PFun
public import Mathlib.Order.OmegaCompletePartialOrder

import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relator
import Mathlib.Order.RelClasses
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push
import TauCeti.Data.PFun.Basic

/-!
# Deterministic Partial While Semantics, Park Coinduction, KAT Laws, and Floyd--Hoare Logic

Develops the denotational and step-indexed operational semantics of deterministic `while` loops
over Mathlib's partial functions `PFun` (`α →. β`), together with Kleene--Kozen KAT-style
loop identities, Park simulation and bisimulation coinduction, Rogers--Kleene tail-recursion
elimination, and Floyd--Hoare partial and total correctness (soundness and completeness).
All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Data.BirkhoffSeparationWhile.pfunLe`,
  `PaperLib.Data.BirkhoffSeparationWhile.pfunSeq`,
  `PaperLib.Data.BirkhoffSeparationWhile.pfunIf`: refinement order, sequential composition, and
  conditional branching on `PFun`.
- `PaperLib.Data.BirkhoffSeparationWhile.pfunWhileStep`,
  `PaperLib.Data.BirkhoffSeparationWhile.pfunWhileFunctional`,
  `PaperLib.Data.BirkhoffSeparationWhile.pfunWhileLoop`: finite-step approximations, one-step
  loop functional, and `PFun.fix`-based `while` loop.
- `PaperLib.Data.BirkhoffSeparationWhile.HoarePartial`,
  `PaperLib.Data.BirkhoffSeparationWhile.HoareTotal`,
  `PaperLib.Data.BirkhoffSeparationWhile.pfunWlp`,
  `PaperLib.Data.BirkhoffSeparationWhile.pfunWp`: Floyd--Hoare partial and total correctness
  triples and Dijkstra weakest (liberal) preconditions.

## Main results

- `PaperLib.Data.BirkhoffSeparationWhile.pfunWhile_leastFixedPoint_unfolding`: fixed-point
  unfolding, Park induction, `ω`-Scott continuity on `α → Part α`, and `ωSup` equivalence.
- `PaperLib.Data.BirkhoffSeparationWhile.pfunWhile_simulation`,
  `PaperLib.Data.BirkhoffSeparationWhile.pfunWhile_bisimulation`,
  `PaperLib.Data.BirkhoffSeparationWhile.pfunWhileLoop_unroll`,
  `PaperLib.Data.BirkhoffSeparationWhile.pfunWhileLoop_seq_self`,
  `PaperLib.Data.BirkhoffSeparationWhile.pfunWhileLoop_unroll_two`,
  `PaperLib.Data.BirkhoffSeparationWhile.pfunWhileLoop_seq_of_imp`,
  `PaperLib.Data.BirkhoffSeparationWhile.pfunWhileLoop_comm_of_comm`,
  `PaperLib.Data.BirkhoffSeparationWhile.pfunWhileLoop_sum_eq_fix`,
  `PaperLib.Data.BirkhoffSeparationWhile.pfunFix_eq_whileLoop`: simulation, bisimulation,
  KAT-style loop transformation laws, and Rogers--Kleene tail-recursion elimination.
- `PaperLib.Data.BirkhoffSeparationWhile.pfunWhile_hoarePartialCorrectness_soundComplete`,
  `PaperLib.Data.BirkhoffSeparationWhile.pfunWhile_hoareTotal_of_wellFounded`,
  `PaperLib.Data.BirkhoffSeparationWhile.pfunWhile_hoareTotal_iff_wellFounded_variant`:
  Floyd--Hoare partial and total correctness, `PFun.core`/`PFun.preimage` bridges, invariant
  completeness via weakest liberal preconditions, and well-founded variant completeness, together
  with terminating and diverging concrete loop witnesses.

## References

- D. Park, "Concurrency and automata on infinite sequences", *Theoretical Computer Science
  (LNCS 104)*, 1981, doi:10.1007/bfb0017309.
- G. Winskel, *The Formal Semantics of Programming Languages*, MIT Press, 1993,
  ISBN 978-0-262-29145-3.
- E. W. Dijkstra, *A Discipline of Programming*, Prentice-Hall, 1976, ISBN 0-13-215871-X.
- R. W. Floyd, "Assigning meanings to programs", *Proceedings of Symposia in Applied
  Mathematics*, 1967, doi:10.1090/psapm/019/0235771.
- C. A. R. Hoare, "An axiomatic basis for computer programming", *Communications of the ACM*,
  1969, doi:10.1145/363235.363259.
- S. A. Cook, "Soundness and Completeness of an Axiom System for Program Verification",
  *SIAM Journal on Computing*, 1978, doi:10.1137/0207005.
- D. C. Kozen, "On Hoare logic and Kleene algebra with tests", *ACM Transactions on
  Computational Logic*, 2000, doi:10.1145/343369.343378.
-/

public section

namespace PaperLib.Data.BirkhoffSeparationWhile

universe u v w z

private theorem mem_pfunBind_iff {α : Type u} {β : Type v}
    {x : Part α} {g : α →. β} {y : β} :
    y ∈ x.bind g ↔ ∃ a, a ∈ x ∧ y ∈ g a :=
  Part.mem_bind_iff

private theorem part_mem_unique_via_relator {α : Type u} {o : Part α} {a b : α}
    (ha : a ∈ o) (hb : b ∈ o) : a = b :=
  Part.Mem.left_unique ha hb

private theorem sum_elim_inr_pfun {α : Type u} {β : Type v}
    (step : α →. β ⊕ α) (a : α) :
    (Sum.elim (fun _ : β ↦ (Part.none : Part (β ⊕ α))) step (Sum.inr a) : Part (β ⊕ α)) =
      step a := by
  rfl

/-! ### Partial function order, composition, and conditionals -/

/-- Pointwise refinement order on partial functions: `f ≤ g` iff every defined output of `f`
is also an output of `g`. -/
def pfunLe {α : Type u} {β : Type v} (f g : α →. β) : Prop :=
  ∀ s y, y ∈ f s → y ∈ g s

theorem pfunLe_def {α : Type u} {β : Type v} (f g : α →. β) :
    pfunLe f g = ∀ s y, y ∈ f s → y ∈ g s := by
  rfl

theorem pfunLe_iff_le {α : Type u} {β : Type v} (f g : α → Part β) :
    pfunLe f g ↔ f ≤ g := by
  rfl

@[simp]
theorem pfunLe_refl {α : Type u} {β : Type v} (f : α →. β) : pfunLe f f :=
  fun _ _ hy ↦ hy

theorem pfunLe_trans {α : Type u} {β : Type v} {f g h : α →. β}
    (hfg : pfunLe f g) (hgh : pfunLe g h) : pfunLe f h :=
  fun s y hy ↦ hgh s y (hfg s y hy)

theorem pfunLe_antisymm {α : Type u} {β : Type v} {f g : α →. β}
    (hfg : pfunLe f g) (hgf : pfunLe g f) : f = g :=
  PFun.ext fun s y ↦ ⟨hfg s y, hgf s y⟩

@[simp]
theorem pfunLe_none {α : Type u} {β : Type v} (f : α →. β) :
    pfunLe (fun _ ↦ Part.none) f :=
  fun _ _ hy ↦ False.elim (Part.notMem_none _ hy)

/-- Sequential composition `f ; g` of two partial functions. -/
def pfunSeq {α : Type u} {β : Type v} {γ : Type w}
    (f : α →. β) (g : β →. γ) : α →. γ :=
  fun s ↦ (f s).bind g

theorem pfunSeq_def {α : Type u} {β : Type v} {γ : Type w}
    (f : α →. β) (g : β →. γ) :
    pfunSeq f g = fun s ↦ (f s).bind g := by
  rfl

theorem pfunSeq_apply {α : Type u} {β : Type v} {γ : Type w}
    (f : α →. β) (g : β →. γ) (s : α) :
    pfunSeq f g s = (f s).bind g := by
  rfl

theorem mem_pfunSeq_iff {α : Type u} {β : Type v} {γ : Type w}
    {f : α →. β} {g : β →. γ} {s : α} {y : γ} :
    y ∈ pfunSeq f g s ↔ ∃ x, x ∈ f s ∧ y ∈ g x :=
  Part.mem_bind_iff

theorem pfunSeq_assoc {α : Type u} {β : Type v} {γ : Type w} {δ : Type z}
    (f : α →. β) (g : β →. γ) (h : γ →. δ) :
    pfunSeq (pfunSeq f g) h = pfunSeq f (pfunSeq g h) := by
  funext s
  exact Part.bind_assoc (f s) g h

@[simp]
theorem pfunSeq_id_left {α : Type u} {β : Type v} (f : α →. β) :
    pfunSeq (PFun.id α) f = f := by
  funext s
  rw [pfunSeq_apply, PFun.id_apply]
  exact Part.bind_some s f

@[simp]
theorem pfunSeq_id_right {α : Type u} {β : Type v} (f : α →. β) :
    pfunSeq f (PFun.id β) = f := by
  funext s
  exact Part.bind_some_right (f s)

theorem pfunSeq_lift_left {α : Type u} {β : Type v} {γ : Type w}
    (h : α → β) (g : β →. γ) (s : α) :
    pfunSeq (PFun.lift h) g s = g (h s) := by
  rw [pfunSeq_apply, PFun.coe_val]
  exact Part.bind_some (h s) g

theorem pfunSeq_lift_right {α : Type u} {β : Type v} {γ : Type w}
    (f : α →. β) (h : β → γ) (s : α) :
    pfunSeq f (PFun.lift h) s = (f s).map h :=
  Part.bind_some_eq_map h (f s)

theorem pfunSeq_mono {α : Type u} {β : Type v} {γ : Type w}
    {f₁ f₂ : α →. β} {g₁ g₂ : β →. γ}
    (hf : pfunLe f₁ f₂) (hg : pfunLe g₁ g₂) :
    pfunLe (pfunSeq f₁ g₁) (pfunSeq f₂ g₂) := by
  intro s y hy
  rcases mem_pfunSeq_iff.mp hy with ⟨x, hfx, hgx⟩
  exact mem_pfunSeq_iff.mpr ⟨x, hf s x hfx, hg x y hgx⟩

/-- Pointwise conditional branching on a Boolean guard `b : α → Bool`. -/
def pfunIf {α : Type u} {β : Type v}
    (b : α → Bool) (c₁ c₂ : α →. β) : α →. β :=
  fun s ↦ if b s then c₁ s else c₂ s

theorem pfunIf_def {α : Type u} {β : Type v}
    (b : α → Bool) (c₁ c₂ : α →. β) :
    pfunIf b c₁ c₂ = fun s ↦ if b s then c₁ s else c₂ s := by
  rfl

theorem pfunIf_apply {α : Type u} {β : Type v}
    (b : α → Bool) (c₁ c₂ : α →. β) (s : α) :
    pfunIf b c₁ c₂ s = if b s then c₁ s else c₂ s := by
  rfl

theorem pfunIf_pos {α : Type u} {β : Type v}
    (b : α → Bool) (c₁ c₂ : α →. β) {s : α} (hs : b s = true) :
    pfunIf b c₁ c₂ s = c₁ s := by
  simp [pfunIf, hs]

theorem pfunIf_neg {α : Type u} {β : Type v}
    (b : α → Bool) (c₁ c₂ : α →. β) {s : α} (hs : b s = false) :
    pfunIf b c₁ c₂ s = c₂ s := by
  simp [pfunIf, hs]

theorem pfunIf_mono {α : Type u} {β : Type v} (b : α → Bool)
    {c₁ c₁' c₂ c₂' : α →. β} (h₁ : pfunLe c₁ c₁') (h₂ : pfunLe c₂ c₂') :
    pfunLe (pfunIf b c₁ c₂) (pfunIf b c₁' c₂') := by
  intro s y hy
  cases hb : b s
  · simp only [pfunIf_apply, hb, Bool.false_eq_true, ↓reduceIte] at hy ⊢
    exact h₂ s y hy
  · simp only [pfunIf_apply, hb, ↓reduceIte] at hy ⊢
    exact h₁ s y hy

/-! ### Step-indexed operational approximation, loop functional, and `PFun.fix` -/

/-- Step-indexed operational approximation to `while b do c` with fuel bound `n : ℕ`. -/
def pfunWhileStep {α : Type u} (b : α → Bool) (c : α →. α) : ℕ → α →. α
  | 0 => fun _ ↦ Part.none
  | n + 1 => fun s ↦ if b s then (c s).bind (pfunWhileStep b c n) else Part.some s

theorem pfunWhileStep_zero {α : Type u} (b : α → Bool) (c : α →. α) :
    pfunWhileStep b c 0 = fun _ ↦ Part.none := by
  rfl

theorem pfunWhileStep_succ {α : Type u} (b : α → Bool) (c : α →. α) (n : ℕ) :
    pfunWhileStep b c (n + 1) =
      fun s ↦ if b s then (c s).bind (pfunWhileStep b c n) else Part.some s := by
  rfl

@[simp]
theorem pfunWhileStep_zero_apply {α : Type u} (b : α → Bool) (c : α →. α) (s : α) :
    pfunWhileStep b c 0 s = Part.none := by
  rfl

@[simp]
theorem pfunWhileStep_succ_apply {α : Type u} (b : α → Bool) (c : α →. α)
    (n : ℕ) (s : α) :
    pfunWhileStep b c (n + 1) s =
      if b s then (c s).bind (pfunWhileStep b c n) else Part.some s := by
  rfl

private theorem pfunWhileStep_le_succ {α : Type u} (b : α → Bool) (c : α →. α) (n : ℕ) :
    pfunLe (pfunWhileStep b c n) (pfunWhileStep b c (n + 1)) := by
  induction n with
  | zero => exact pfunLe_none _
  | succ n ih =>
    intro s y hy
    cases hb : b s
    · simp only [pfunWhileStep_succ_apply, hb, Bool.false_eq_true, ↓reduceIte] at hy ⊢
      exact hy
    · simp only [pfunWhileStep_succ_apply, hb, ↓reduceIte, mem_pfunBind_iff] at hy ⊢
      rcases hy with ⟨s', hcs', hstep⟩
      exact ⟨s', hcs', ih s' y hstep⟩

theorem pfunWhileStep_mono {α : Type u} (b : α → Bool) (c : α →. α)
    {m n : ℕ} (h : m ≤ n) :
    pfunLe (pfunWhileStep b c m) (pfunWhileStep b c n) := by
  induction h with
  | refl => exact pfunLe_refl _
  | step _ ih => exact pfunLe_trans ih (pfunWhileStep_le_succ b c _)

/-- One-step loop functional `w ↦ fun s ↦ if b s then (c s).bind w else Part.some s`. -/
def pfunWhileFunctional {α : Type u} (b : α → Bool) (c : α →. α)
    (w : α →. α) : α →. α :=
  fun s ↦ if b s then (c s).bind w else Part.some s

theorem pfunWhileFunctional_def {α : Type u} (b : α → Bool) (c w : α →. α) :
    pfunWhileFunctional b c w = fun s ↦ if b s then (c s).bind w else Part.some s := by
  rfl

theorem pfunWhileFunctional_apply {α : Type u} (b : α → Bool) (c w : α →. α) (s : α) :
    pfunWhileFunctional b c w s = if b s then (c s).bind w else Part.some s := by
  rfl

theorem pfunWhileFunctional_mono {α : Type u} (b : α → Bool) (c : α →. α)
    {w₁ w₂ : α →. α} (h : pfunLe w₁ w₂) :
    pfunLe (pfunWhileFunctional b c w₁) (pfunWhileFunctional b c w₂) := by
  intro s y hy
  cases hb : b s
  · simp only [pfunWhileFunctional_apply, hb, Bool.false_eq_true, ↓reduceIte] at hy ⊢
    exact hy
  · simp only [pfunWhileFunctional_apply, hb, ↓reduceIte, mem_pfunBind_iff] at hy ⊢
    rcases hy with ⟨s', hcs', hws'⟩
    exact ⟨s', hcs', h s' y hws'⟩

/-- The monotone `ω`-chain of step-indexed `pfunWhileStep` approximations in `α → Part α`. -/
def pfunWhileStepChain {α : Type u} (b : α → Bool) (c : α →. α) :
    OmegaCompletePartialOrder.Chain (α → Part α) where
  toFun n := pfunWhileStep b c n
  monotone' _ _ h := pfunWhileStep_mono b c h

@[simp]
theorem pfunWhileStepChain_apply {α : Type u} (b : α → Bool) (c : α →. α) (n : ℕ) :
    pfunWhileStepChain b c n = pfunWhileStep b c n := by
  rfl

/-- The monotone `OrderHom` wrapping `pfunWhileFunctional b c` on `α → Part α`. -/
def pfunWhileFunctionalOrderHom {α : Type u} (b : α → Bool) (c : α →. α) :
    (α → Part α) →o (α → Part α) where
  toFun w := pfunWhileFunctional b c w
  monotone' _ _ h := pfunWhileFunctional_mono b c h

@[simp]
theorem pfunWhileFunctionalOrderHom_apply {α : Type u}
    (b : α → Bool) (c : α →. α) (w : α → Part α) :
    pfunWhileFunctionalOrderHom b c w = pfunWhileFunctional b c w := by
  rfl

theorem pfunWhileStep_eq_iterate {α : Type u}
    (b : α → Bool) (c : α →. α) (n : ℕ) :
    (pfunWhileStep b c n : α → Part α) =
      (pfunWhileFunctionalOrderHom b c)^[n] ⊥ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

/-- Deterministic partial `while` loop `while b do c` defined via `PFun.fix`. -/
def pfunWhileLoop {α : Type u} (b : α → Bool) (c : α →. α) : α →. α :=
  PFun.fix (fun s ↦ if b s then (c s).map Sum.inr else Part.some (Sum.inl s))

theorem pfunWhileLoop_def {α : Type u} (b : α → Bool) (c : α →. α) :
    pfunWhileLoop b c =
      PFun.fix (fun s ↦ if b s then (c s).map Sum.inr else Part.some (Sum.inl s)) := by
  rfl

private def pfunWhileFixStep {α : Type u} (b : α → Bool) (c : α →. α) : α →. α ⊕ α :=
  fun s ↦ if b s then (c s).map Sum.inr else Part.some (Sum.inl s)

private theorem pfunWhileLoop_eq_fix {α : Type u} (b : α → Bool) (c : α →. α) :
    pfunWhileLoop b c = PFun.fix (pfunWhileFixStep b c) := by
  rfl

theorem mem_pfunWhileLoop_iff_exists_step {α : Type u}
    {b : α → Bool} {c : α →. α} {s y : α} :
    y ∈ pfunWhileLoop b c s ↔ ∃ n, y ∈ pfunWhileStep b c n s := by
  constructor
  · intro hy
    refine PFun.fixInduction' (f := pfunWhileFixStep b c) hy ?_ ?_
    · intro a_final hfin
      cases hb : b a_final
      · simp only [pfunWhileFixStep, hb, Bool.false_eq_true, ↓reduceIte, Part.mem_some_iff,
          Sum.inl.injEq] at hfin
        exact ⟨1, by simp [pfunWhileStep_succ_apply, hb, hfin]⟩
      · simp only [pfunWhileFixStep, hb, ↓reduceIte, Part.mem_map_iff] at hfin
        rcases hfin with ⟨_, _, hne⟩
        cases hne
    · intro a₀ a₁ _ ha₀ ih
      rcases ih with ⟨n, hn⟩
      cases hb : b a₀
      · simp only [pfunWhileFixStep, hb, Bool.false_eq_true, ↓reduceIte,
          Part.mem_some_iff] at ha₀
        cases ha₀
      · simp only [pfunWhileFixStep, hb, ↓reduceIte, Part.mem_map_iff,
          Sum.inr.injEq] at ha₀
        rcases ha₀ with ⟨s', hs', rfl⟩
        refine ⟨n + 1, ?_⟩
        simp only [pfunWhileStep_succ_apply, hb, ↓reduceIte, mem_pfunBind_iff]
        exact ⟨s', hs', hn⟩
  · rintro ⟨n, hn⟩
    induction n generalizing s with
    | zero => exact False.elim (Part.notMem_none y hn)
    | succ n ih =>
      cases hb : b s
      · simp only [pfunWhileStep_succ_apply, hb, Bool.false_eq_true, ↓reduceIte,
          Part.mem_some_iff] at hn
        rcases hn with rfl
        rw [pfunWhileLoop_eq_fix]
        apply PFun.fix_stop
        simp [pfunWhileFixStep, hb]
      · simp only [pfunWhileStep_succ_apply, hb, ↓reduceIte, mem_pfunBind_iff] at hn
        rcases hn with ⟨s', hs', hstep⟩
        rw [pfunWhileLoop_eq_fix, PFun.mem_fix_iff]
        right
        refine ⟨s', ?_, ih hstep⟩
        simp only [pfunWhileFixStep, hb, ↓reduceIte, Part.mem_map_iff]
        exact ⟨s', hs', rfl⟩

theorem pfunWhileLoop_apply {α : Type u} (b : α → Bool) (c : α →. α) (s : α) :
    pfunWhileLoop b c s = if b s then (c s).bind (pfunWhileLoop b c) else Part.some s := by
  apply Part.ext
  intro y
  cases hb : b s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hy
      rcases mem_pfunWhileLoop_iff_exists_step.mp hy with ⟨n, hn⟩
      cases n with
      | zero => exact False.elim (Part.notMem_none y hn)
      | succ n =>
        simp only [pfunWhileStep_succ_apply, hb, Bool.false_eq_true, ↓reduceIte] at hn
        exact hn
    · intro hy
      rcases Part.mem_some_iff.mp hy with rfl
      exact mem_pfunWhileLoop_iff_exists_step.mpr
        ⟨1, by simp [pfunWhileStep_succ_apply, hb]⟩
  · simp only [↓reduceIte, mem_pfunBind_iff]
    rw [pfunWhileLoop_eq_fix, PFun.mem_fix_iff]
    simp only [pfunWhileFixStep, hb, ↓reduceIte, Part.mem_map_iff]
    constructor
    · rintro (⟨s', _, hne⟩ | ⟨s', ⟨s'', hs'', heq⟩, hy'⟩)
      · cases hne
      · exact ⟨s'', hs'', Sum.inr.inj heq ▸ hy'⟩
    · rintro ⟨s', hs', hy'⟩
      right
      exact ⟨s', ⟨s', hs', rfl⟩, hy'⟩

theorem pfunWhileFunctional_fixedPoint {α : Type u} (b : α → Bool) (c : α →. α) :
    pfunWhileFunctional b c (pfunWhileLoop b c) = pfunWhileLoop b c := by
  funext s
  exact (pfunWhileLoop_apply b c s).symm

theorem pfunWhileLoop_le_of_prefixed {α : Type u} (b : α → Bool) (c w : α →. α)
    (hw : pfunLe (pfunWhileFunctional b c w) w) :
    pfunLe (pfunWhileLoop b c) w := by
  intro s y hy
  obtain ⟨n, hn⟩ := mem_pfunWhileLoop_iff_exists_step.mp hy
  clear hy
  induction n generalizing s with
  | zero => exact False.elim (Part.notMem_none y hn)
  | succ n ih =>
    apply hw s y
    cases hb : b s
    · simp only [pfunWhileStep_succ_apply, hb, Bool.false_eq_true, ↓reduceIte] at hn
      simp only [pfunWhileFunctional_apply, hb, Bool.false_eq_true, ↓reduceIte]
      exact hn
    · simp only [pfunWhileStep_succ_apply, hb, ↓reduceIte, mem_pfunBind_iff] at hn
      rcases hn with ⟨s', hs', hstep⟩
      simp only [pfunWhileFunctional_apply, hb, ↓reduceIte, mem_pfunBind_iff]
      exact ⟨s', hs', ih s' hstep⟩

theorem pfunWhileFunctional_ωScottContinuous {α : Type u} (b : α → Bool) (c : α →. α) :
    @OmegaCompletePartialOrder.ωScottContinuous (α → Part α) (α → Part α) _ _
      (pfunWhileFunctional b c) := by
  apply OmegaCompletePartialOrder.ωScottContinuous.of_apply₂
  intro s
  cases hb : b s
  · have hfn : (fun w : α → Part α ↦ pfunWhileFunctional b c w s) =
        fun _ ↦ Part.some s := by
      funext w
      change (if b s then (c s).bind w else Part.some s) = Part.some s
      exact ite_eq_right (by simp [hb])
    rw [hfn]
    exact OmegaCompletePartialOrder.ωScottContinuous.const
  · have hfn : (fun w : α → Part α ↦ pfunWhileFunctional b c w s) =
        fun w ↦ (c s : Part α) >>= fun x ↦ w x := by
      funext w
      change (if b s then (c s).bind w else Part.some s) = (c s).bind w
      exact ite_eq_left (by simp [hb])
    rw [hfn]
    exact OmegaCompletePartialOrder.ContinuousHom.ωScottContinuous.bind
      OmegaCompletePartialOrder.ωScottContinuous.const
      (by fun_prop)

theorem pfunWhileLoop_eq_ωSup_stepChain {α : Type u} (b : α → Bool) (c : α →. α) :
    (pfunWhileLoop b c : α → Part α) =
      OmegaCompletePartialOrder.ωSup (pfunWhileStepChain b c) := by
  funext s
  apply Part.ext
  intro y
  rw [Pi.ωSup_apply, Part.mem_ωSup, mem_pfunWhileLoop_iff_exists_step,
    OmegaCompletePartialOrder.Chain.mem_map_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨pfunWhileStep b c n, ⟨n, rfl⟩, ?_⟩
    rw [Pi.evalOrderHom_coe]
    exact Part.eq_some_iff.mpr hn
  · rintro ⟨_, ⟨n, rfl⟩, hfn⟩
    rw [Pi.evalOrderHom_coe, pfunWhileStepChain_apply] at hfn
    exact ⟨n, Part.eq_some_iff.mp hfn⟩

theorem pfunWhileLoop_eq_ωSup_iterateChain {α : Type u} (b : α → Bool) (c : α →. α) :
    (pfunWhileLoop b c : α → Part α) =
      OmegaCompletePartialOrder.ωSup
        (OmegaCompletePartialOrder.fixedPoints.iterateChain
          (pfunWhileFunctionalOrderHom b c) ⊥ bot_le) := by
  rw [pfunWhileLoop_eq_ωSup_stepChain b c]
  apply congrArg (@OmegaCompletePartialOrder.ωSup (α → Part α) _)
  apply OmegaCompletePartialOrder.Chain.ext
  funext n s
  exact congrFun (pfunWhileStep_eq_iterate b c n) s

/-- Least fixed-point characterization of `pfunWhileLoop`: unfolding equation, Park
induction for pre-fixed points, `ω`-Scott continuity of `pfunWhileFunctional`, and
equivalence with the Kleene `ωSup` chain from `⊥`. -/
theorem pfunWhile_leastFixedPoint_unfolding {α : Type u} (b : α → Bool) (c : α →. α) :
    (pfunWhileFunctional b c (pfunWhileLoop b c) = pfunWhileLoop b c ∧
      ∀ s, pfunWhileLoop b c s =
        if b s then (c s).bind (pfunWhileLoop b c) else Part.some s) ∧
    (∀ w : α →. α, pfunLe (pfunWhileFunctional b c w) w → pfunLe (pfunWhileLoop b c) w) ∧
    (@OmegaCompletePartialOrder.ωScottContinuous (α → Part α) (α → Part α) _ _
      (pfunWhileFunctional b c) ∧
      (pfunWhileLoop b c : α → Part α) =
        OmegaCompletePartialOrder.ωSup (pfunWhileStepChain b c)) :=
  ⟨⟨pfunWhileFunctional_fixedPoint b c, pfunWhileLoop_apply b c⟩,
   fun w hw ↦ pfunWhileLoop_le_of_prefixed b c w hw,
   ⟨pfunWhileFunctional_ωScottContinuous b c, pfunWhileLoop_eq_ωSup_stepChain b c⟩⟩

/-! ### Park coinduction, simulation, bisimulation, and KAT-style loop laws -/

/-- Relational simulation for deterministic partial `while` loops: if `R` preserves the
guard and simulates one body step, then terminating runs of the first loop simulate into
terminating `R`-related runs of the second loop. -/
theorem pfunWhile_simulation {α : Type u} {β : Type v} (R : α → β → Prop)
    {b₁ : α → Bool} {c₁ : α →. α} {b₂ : β → Bool} {c₂ : β →. β}
    (hb : ∀ s t, R s t → b₁ s = b₂ t)
    (hc : ∀ s t s', R s t → b₁ s = true → s' ∈ c₁ s → ∃ t', t' ∈ c₂ t ∧ R s' t')
    {s : α} {t : β} {s' : α} (hst : R s t) (hs' : s' ∈ pfunWhileLoop b₁ c₁ s) :
    ∃ t', t' ∈ pfunWhileLoop b₂ c₂ t ∧ R s' t' := by
  obtain ⟨n, hn⟩ := mem_pfunWhileLoop_iff_exists_step.mp hs'
  clear hs'
  induction n generalizing s t with
  | zero => exact False.elim (Part.notMem_none s' hn)
  | succ n ih =>
    cases hb₁ : b₁ s
    · have hb₂ : b₂ t = false := (hb s t hst).symm.trans hb₁
      simp only [pfunWhileStep_succ_apply, hb₁, Bool.false_eq_true, ↓reduceIte,
        Part.mem_some_iff] at hn
      rcases hn with rfl
      refine ⟨t, ?_, hst⟩
      rw [pfunWhileLoop_apply, hb₂, ite_eq_right (by simp)]
      exact Part.mem_some t
    · have hb₂ : b₂ t = true := (hb s t hst).symm.trans hb₁
      simp only [pfunWhileStep_succ_apply, hb₁, ↓reduceIte, mem_pfunBind_iff] at hn
      rcases hn with ⟨s₁, hs₁, hstep⟩
      rcases hc s t s₁ hst hb₁ hs₁ with ⟨t₁, ht₁, hR₁⟩
      rcases ih hR₁ hstep with ⟨t', ht', hR'⟩
      refine ⟨t', ?_, hR'⟩
      rw [pfunWhileLoop_apply, hb₂]
      simp only [↓reduceIte, mem_pfunBind_iff]
      exact ⟨t₁, ht₁, ht'⟩

/-- Relational bisimulation for deterministic partial `while` loops: related initial states
have identical termination domains and produce `R`-related final states. -/
theorem pfunWhile_bisimulation {α : Type u} {β : Type v} (R : α → β → Prop)
    {b₁ : α → Bool} {c₁ : α →. α} {b₂ : β → Bool} {c₂ : β →. β}
    (hb : ∀ s t, R s t → b₁ s = b₂ t)
    (hfwd : ∀ s t s', R s t → b₁ s = true → s' ∈ c₁ s → ∃ t', t' ∈ c₂ t ∧ R s' t')
    (hbwd : ∀ s t t', R s t → b₂ t = true → t' ∈ c₂ t → ∃ s', s' ∈ c₁ s ∧ R s' t')
    {s : α} {t : β} (hst : R s t) :
    ((pfunWhileLoop b₁ c₁ s).Dom ↔ (pfunWhileLoop b₂ c₂ t).Dom) ∧
    (∀ s', s' ∈ pfunWhileLoop b₁ c₁ s → ∃ t', t' ∈ pfunWhileLoop b₂ c₂ t ∧ R s' t') ∧
    (∀ t', t' ∈ pfunWhileLoop b₂ c₂ t → ∃ s', s' ∈ pfunWhileLoop b₁ c₁ s ∧ R s' t') := by
  have h12 : ∀ s', s' ∈ pfunWhileLoop b₁ c₁ s → ∃ t', t' ∈ pfunWhileLoop b₂ c₂ t ∧ R s' t' :=
    fun _ hs' ↦ pfunWhile_simulation R hb hfwd hst hs'
  have h21 : ∀ t', t' ∈ pfunWhileLoop b₂ c₂ t → ∃ s', s' ∈ pfunWhileLoop b₁ c₁ s ∧ R s' t' := by
    intro t' ht'
    exact pfunWhile_simulation (flip R) (fun t₀ s₀ h ↦ (hb s₀ t₀ h).symm)
      (fun t₀ s₀ t₁ h hb₂ ht₁ ↦ hbwd s₀ t₀ t₁ h hb₂ ht₁) hst ht'
  refine ⟨?_, h12, h21⟩
  simp only [Part.dom_iff_mem]
  exact ⟨fun ⟨s', hs'⟩ ↦ let ⟨t', ht', _⟩ := h12 s' hs'; ⟨t', ht'⟩,
    fun ⟨t', ht'⟩ ↦ let ⟨s', hs', _⟩ := h21 t' ht'; ⟨s', hs'⟩⟩

/-- Semiconjugation of `while` loops along any partial function `h : α →. β` preserving the
guard on its graph and commuting with the loop bodies. -/
theorem pfunWhile_semiconj_of_comm {α : Type u} {β : Type v} (h : α →. β)
    {b₁ : α → Bool} {c₁ : α →. α} {b₂ : β → Bool} {c₂ : β →. β}
    (hb : ∀ s t, t ∈ h s → b₁ s = b₂ t)
    (hc : pfunSeq h c₂ = pfunSeq c₁ h) :
    pfunSeq h (pfunWhileLoop b₂ c₂) = pfunSeq (pfunWhileLoop b₁ c₁) h := by
  apply PFun.ext
  intro s t'
  constructor
  · intro ht'
    rcases mem_pfunSeq_iff.mp ht' with ⟨t, hht, hloop⟩
    obtain ⟨n, hn⟩ := mem_pfunWhileLoop_iff_exists_step.mp hloop
    clear hloop ht'
    induction n generalizing s t with
    | zero => exact False.elim (Part.notMem_none t' hn)
    | succ n ih =>
      cases hb₂ : b₂ t
      · have hb₁ : b₁ s = false := (hb s t hht).trans hb₂
        simp only [pfunWhileStep_succ_apply, hb₂, Bool.false_eq_true, ↓reduceIte,
          Part.mem_some_iff] at hn
        rcases hn with rfl
        refine mem_pfunSeq_iff.mpr ⟨s, ?_, hht⟩
        rw [pfunWhileLoop_apply, hb₁, ite_eq_right (by simp)]
        exact Part.mem_some s
      · have hb₁ : b₁ s = true := (hb s t hht).trans hb₂
        simp only [pfunWhileStep_succ_apply, hb₂, ↓reduceIte, mem_pfunBind_iff] at hn
        rcases hn with ⟨t₁, ht₁, hstep⟩
        have hseq : t₁ ∈ pfunSeq h c₂ s := mem_pfunSeq_iff.mpr ⟨t, hht, ht₁⟩
        rw [hc] at hseq
        rcases mem_pfunSeq_iff.mp hseq with ⟨s₁, hs₁, hhs₁⟩
        rcases mem_pfunSeq_iff.mp (ih s₁ t₁ hhs₁ hstep) with ⟨s', hs', hhs'⟩
        refine mem_pfunSeq_iff.mpr ⟨s', ?_, hhs'⟩
        rw [pfunWhileLoop_apply, hb₁]
        simp only [↓reduceIte, mem_pfunBind_iff]
        exact ⟨s₁, hs₁, hs'⟩
  · intro ht'
    rcases mem_pfunSeq_iff.mp ht' with ⟨s', hs', hhs'⟩
    obtain ⟨n, hn⟩ := mem_pfunWhileLoop_iff_exists_step.mp hs'
    clear hs' ht'
    induction n generalizing s with
    | zero => exact False.elim (Part.notMem_none s' hn)
    | succ n ih =>
      cases hb₁ : b₁ s
      · simp only [pfunWhileStep_succ_apply, hb₁, Bool.false_eq_true, ↓reduceIte,
          Part.mem_some_iff] at hn
        rcases hn with rfl
        have hb₂ : b₂ t' = false := (hb s' t' hhs').symm.trans hb₁
        refine mem_pfunSeq_iff.mpr ⟨t', hhs', ?_⟩
        rw [pfunWhileLoop_apply, hb₂, ite_eq_right (by simp)]
        exact Part.mem_some t'
      · simp only [pfunWhileStep_succ_apply, hb₁, ↓reduceIte, mem_pfunBind_iff] at hn
        rcases hn with ⟨s₁, hs₁, hstep⟩
        rcases mem_pfunSeq_iff.mp (ih s₁ hstep) with ⟨t₁, ht₁, hloop⟩
        have hseq : t₁ ∈ pfunSeq c₁ h s := mem_pfunSeq_iff.mpr ⟨s₁, hs₁, ht₁⟩
        rw [← hc] at hseq
        rcases mem_pfunSeq_iff.mp hseq with ⟨t, hht, hct⟩
        have hb₂ : b₂ t = true := (hb s t hht).symm.trans hb₁
        refine mem_pfunSeq_iff.mpr ⟨t, hht, ?_⟩
        rw [pfunWhileLoop_apply, hb₂]
        simp only [↓reduceIte, mem_pfunBind_iff]
        exact ⟨t₁, hct, hloop⟩

theorem pfunWhile_map_comm {α : Type u} {β : Type v} (h : α → β)
    {b₁ : α → Bool} {c₁ : α →. α} {b₂ : β → Bool} {c₂ : β →. β}
    (hb : ∀ s, b₁ s = b₂ (h s))
    (hc : pfunSeq (PFun.lift h) c₂ = pfunSeq c₁ (PFun.lift h)) :
    pfunSeq (PFun.lift h) (pfunWhileLoop b₂ c₂) =
      pfunSeq (pfunWhileLoop b₁ c₁) (PFun.lift h) :=
  pfunWhile_semiconj_of_comm (PFun.lift h)
    (fun s t ht ↦ by rw [PFun.coe_val, Part.mem_some_iff] at ht; subst ht; exact hb s) hc

/-- One-step unrolling identity: `while b do c = if b then (c ; while b do c) else id`. -/
theorem pfunWhileLoop_unroll {α : Type u} (b : α → Bool) (c : α →. α) :
    pfunWhileLoop b c = pfunIf b (pfunSeq c (pfunWhileLoop b c)) (PFun.id α) := by
  funext s
  rw [pfunWhileLoop_apply]
  rfl

/-- Any halting state of `while b do c` satisfies `b y = false`. -/
theorem pfunWhileLoop_exit_false {α : Type u} {b : α → Bool} {c : α →. α}
    {s y : α} (hy : y ∈ pfunWhileLoop b c s) : b y = false := by
  obtain ⟨n, hn⟩ := mem_pfunWhileLoop_iff_exists_step.mp hy
  clear hy
  induction n generalizing s with
  | zero => exact False.elim (Part.notMem_none y hn)
  | succ n ih =>
    cases hb : b s
    · simp only [pfunWhileStep_succ_apply, hb, Bool.false_eq_true, ↓reduceIte,
        Part.mem_some_iff] at hn
      exact hn ▸ hb
    · simp only [pfunWhileStep_succ_apply, hb, ↓reduceIte, mem_pfunBind_iff] at hn
      rcases hn with ⟨_, _, hstep⟩
      exact ih hstep

theorem pfunWhileLoop_of_false {α : Type u} {b : α → Bool} (c : α →. α)
    {s : α} (hs : b s = false) :
    pfunWhileLoop b c s = Part.some s := by
  rw [pfunWhileLoop_apply, hs]
  rfl

/-- Loop idempotence: `(while b do c) ; (while b do c) = while b do c`. -/
theorem pfunWhileLoop_seq_self {α : Type u} (b : α → Bool) (c : α →. α) :
    pfunSeq (pfunWhileLoop b c) (pfunWhileLoop b c) = pfunWhileLoop b c := by
  apply PFun.ext
  intro s y
  constructor
  · intro hy
    rcases mem_pfunSeq_iff.mp hy with ⟨y', hy', hyy'⟩
    have hby' : b y' = false := pfunWhileLoop_exit_false hy'
    rw [pfunWhileLoop_of_false c hby', Part.mem_some_iff] at hyy'
    exact hyy' ▸ hy'
  · intro hy
    refine mem_pfunSeq_iff.mpr ⟨y, hy, ?_⟩
    rw [pfunWhileLoop_of_false c (pfunWhileLoop_exit_false hy), Part.mem_some_iff]

/-- Two-step unrolling equivalence: `while b do c = while b do (c ; if b then c else id)`. -/
theorem pfunWhileLoop_unroll_two {α : Type u} (b : α → Bool) (c : α →. α) :
    pfunWhileLoop b c = pfunWhileLoop b (pfunSeq c (pfunIf b c (PFun.id α))) := by
  let c' : α →. α := pfunSeq c (pfunIf b c (PFun.id α))
  apply pfunLe_antisymm
  · intro s y hy
    obtain ⟨n, hn⟩ := mem_pfunWhileLoop_iff_exists_step.mp hy
    clear hy
    induction n using Nat.strong_induction_on generalizing s with
    | ind n ih =>
      cases n with
      | zero => exact False.elim (Part.notMem_none y hn)
      | succ n =>
        cases hb : b s
        · simp only [pfunWhileStep_succ_apply, hb, Bool.false_eq_true, ↓reduceIte,
            Part.mem_some_iff] at hn
          rcases hn with rfl
          rw [pfunWhileLoop_of_false c' hb]
          exact Part.mem_some y
        · simp only [pfunWhileStep_succ_apply, hb, ↓reduceIte, mem_pfunBind_iff] at hn
          rcases hn with ⟨s₁, hs₁, hstep₁⟩
          cases hb₁ : b s₁
          · have hny : y = s₁ := by
              cases n with
              | zero => exact False.elim (Part.notMem_none y hstep₁)
              | succ m =>
                simp only [pfunWhileStep_succ_apply, hb₁, Bool.false_eq_true, ↓reduceIte,
                  Part.mem_some_iff] at hstep₁
                exact hstep₁
            subst hny
            have hc' : y ∈ c' s := by
              refine mem_pfunSeq_iff.mpr ⟨y, hs₁, ?_⟩
              rw [pfunIf_neg _ _ _ hb₁]
              exact Part.mem_some y
            rw [pfunWhileLoop_apply, hb]
            simp only [↓reduceIte, mem_pfunBind_iff]
            exact ⟨y, hc', by rw [pfunWhileLoop_of_false c' hb₁]; exact Part.mem_some y⟩
          · cases n with
            | zero => exact False.elim (Part.notMem_none y hstep₁)
            | succ m =>
              simp only [pfunWhileStep_succ_apply, hb₁, ↓reduceIte,
                mem_pfunBind_iff] at hstep₁
              rcases hstep₁ with ⟨s₂, hs₂, hstep₂⟩
              have hc' : s₂ ∈ c' s := by
                refine mem_pfunSeq_iff.mpr ⟨s₁, hs₁, ?_⟩
                rw [pfunIf_pos _ _ _ hb₁]
                exact hs₂
              have hm : m < m + 2 := Nat.lt_add_of_pos_right (by decide)
              have hs₂y : y ∈ pfunWhileLoop b c' s₂ := ih m hm s₂ hstep₂
              rw [pfunWhileLoop_apply, hb]
              simp only [↓reduceIte, mem_pfunBind_iff]
              exact ⟨s₂, hc', hs₂y⟩
  · apply pfunWhileLoop_le_of_prefixed b c' (pfunWhileLoop b c)
    intro s y hy
    cases hb : b s
    · simp only [pfunWhileFunctional_apply, hb, Bool.false_eq_true, ↓reduceIte] at hy
      rw [pfunWhileLoop_of_false c hb]
      exact hy
    · simp only [pfunWhileFunctional_apply, hb, ↓reduceIte, mem_pfunBind_iff] at hy
      rcases hy with ⟨s₂, hs₂, hs₂y⟩
      rcases mem_pfunSeq_iff.mp hs₂ with ⟨s₁, hs₁, hs₁s₂⟩
      have hs₁y : y ∈ pfunWhileLoop b c s₁ := by
        cases hb₁ : b s₁
        · rw [pfunIf_neg _ _ _ hb₁, PFun.id_apply, Part.mem_some_iff] at hs₁s₂
          exact hs₁s₂ ▸ hs₂y
        · rw [pfunIf_pos _ _ _ hb₁] at hs₁s₂
          rw [pfunWhileLoop_apply, hb₁]
          simp only [↓reduceIte, mem_pfunBind_iff]
          exact ⟨s₂, hs₁s₂, hs₂y⟩
      rw [pfunWhileLoop_apply, hb]
      simp only [↓reduceIte, mem_pfunBind_iff]
      exact ⟨s₁, hs₁, hs₁y⟩

/-- Sequential loop fusion under guard implication: if `b₁` implies `b₂`, then
`(while b₁ do c) ; (while b₂ do c) = while b₂ do c`. -/
theorem pfunWhileLoop_seq_of_imp {α : Type u} {b₁ b₂ : α → Bool} (c : α →. α)
    (himp : ∀ s, b₁ s = true → b₂ s = true) :
    pfunSeq (pfunWhileLoop b₁ c) (pfunWhileLoop b₂ c) = pfunWhileLoop b₂ c := by
  apply pfunLe_antisymm
  · intro s y hy
    rcases mem_pfunSeq_iff.mp hy with ⟨s₁, hs₁, hloop₂⟩
    obtain ⟨n, hn⟩ := mem_pfunWhileLoop_iff_exists_step.mp hs₁
    clear hs₁ hy
    induction n generalizing s with
    | zero => exact False.elim (Part.notMem_none s₁ hn)
    | succ n ih =>
      cases hb₁ : b₁ s
      · simp only [pfunWhileStep_succ_apply, hb₁, Bool.false_eq_true, ↓reduceIte,
          Part.mem_some_iff] at hn
        exact hn ▸ hloop₂
      · simp only [pfunWhileStep_succ_apply, hb₁, ↓reduceIte, mem_pfunBind_iff] at hn
        rcases hn with ⟨s', hs', hstep⟩
        have hy' : y ∈ pfunWhileLoop b₂ c s' := ih s' hstep
        rw [pfunWhileLoop_apply, himp s hb₁]
        simp only [↓reduceIte, mem_pfunBind_iff]
        exact ⟨s', hs', hy'⟩
  · intro s y hy
    obtain ⟨n, hn⟩ := mem_pfunWhileLoop_iff_exists_step.mp hy
    clear hy
    induction n generalizing s with
    | zero => exact False.elim (Part.notMem_none y hn)
    | succ n ih =>
      cases hb₁ : b₁ s
      · refine mem_pfunSeq_iff.mpr ⟨s, ?_, ?_⟩
        · rw [pfunWhileLoop_of_false c hb₁]
          exact Part.mem_some s
        · exact mem_pfunWhileLoop_iff_exists_step.mpr ⟨n + 1, hn⟩
      · have hb₂ : b₂ s = true := himp s hb₁
        simp only [pfunWhileStep_succ_apply, hb₂, ↓reduceIte, mem_pfunBind_iff] at hn
        rcases hn with ⟨s', hs', hstep⟩
        rcases mem_pfunSeq_iff.mp (ih s' hstep) with ⟨t, ht, hty⟩
        refine mem_pfunSeq_iff.mpr ⟨t, ?_, hty⟩
        rw [pfunWhileLoop_apply, hb₁]
        simp only [↓reduceIte, mem_pfunBind_iff]
        exact ⟨s', hs', ht⟩

/-- Invariant hoisting / commuting transformation for total state maps preserving `b` and
commuting with `c`. -/
theorem pfunWhileLoop_comm_of_comm {α : Type u} (h : α → α)
    {b : α → Bool} {c : α →. α} (hb : ∀ s, b (h s) = b s)
    (hc : pfunSeq (PFun.lift h) c = pfunSeq c (PFun.lift h)) :
    pfunSeq (PFun.lift h) (pfunWhileLoop b c) =
      pfunSeq (pfunWhileLoop b c) (PFun.lift h) :=
  pfunWhile_map_comm h (fun s ↦ (hb s).symm) hc

/-- Pointwise Rogers--Kleene tail-recursion elimination relating `PFun.fix` to a `while`
loop over `β ⊕ α`. -/
theorem mem_pfunWhileLoop_sum_iff_mem_fix {α : Type u} {β : Type v}
    (step : α →. β ⊕ α) (a : α) (b : β) :
    Sum.inl b ∈
      pfunWhileLoop Sum.isRight (Sum.elim (fun _ ↦ Part.none) step) (Sum.inr a) ↔
      b ∈ PFun.fix step a := by
  let g : β ⊕ α → Bool := Sum.isRight
  let body : β ⊕ α →. β ⊕ α := Sum.elim (fun _ ↦ Part.none) step
  change Sum.inl b ∈ pfunWhileLoop g body (Sum.inr a) ↔ b ∈ PFun.fix step a
  constructor
  · intro hb
    obtain ⟨n, hn⟩ := mem_pfunWhileLoop_iff_exists_step.mp hb
    clear hb
    induction n generalizing a with
    | zero => exact False.elim (Part.notMem_none _ hn)
    | succ n ih =>
      rw [pfunWhileStep_succ_apply] at hn
      have hgt : g (Sum.inr a) = true := Sum.isRight_inr
      rw [ite_eq_left hgt, mem_pfunBind_iff] at hn
      rcases hn with ⟨x, hstep, hx⟩
      have hxa : x ∈ step a := by
        dsimp only [body] at hstep
        rwa [sum_elim_inr_pfun] at hstep
      cases x with
      | inl b' =>
        have hb' : b = b' := by
          cases n with
          | zero => exact False.elim (Part.notMem_none _ hx)
          | succ m =>
            rw [pfunWhileStep_succ_apply] at hx
            have hgf : g (Sum.inl b') = false := Sum.isRight_inl
            rw [ite_eq_right (by simp [hgf]), Part.mem_some_iff, Sum.inl.injEq] at hx
            exact hx
        subst hb'
        exact PFun.fix_stop hxa
      | inr a' =>
        rw [PFun.mem_fix_iff]
        right
        exact ⟨a', hxa, ih a' hx⟩
  · intro hfix
    refine PFun.fixInduction' hfix ?_ ?_
    · intro a_final hfin
      rw [pfunWhileLoop_apply]
      have hgt : g (Sum.inr a_final) = true := Sum.isRight_inr
      rw [ite_eq_left hgt, mem_pfunBind_iff]
      refine ⟨Sum.inl b, ?_, ?_⟩
      · dsimp only [body]
        rw [sum_elim_inr_pfun]
        exact hfin
      · rw [pfunWhileLoop_of_false body Sum.isRight_inl]
        exact Part.mem_some (Sum.inl b)
    · intro a₀ a₁ _ ha₀ ih
      rw [pfunWhileLoop_apply]
      have hgt : g (Sum.inr a₀) = true := Sum.isRight_inr
      rw [ite_eq_left hgt, mem_pfunBind_iff]
      refine ⟨Sum.inr a₁, ?_, ih⟩
      dsimp only [body]
      rw [sum_elim_inr_pfun]
      exact ha₀

/-- Rogers--Kleene tail-recursion elimination on partial functions: `PFun.fix step` equals
injecting into `β ⊕ α`, running `pfunWhileLoop`, and projecting `Sum.inl`. -/
theorem pfunWhileLoop_sum_eq_fix {α : Type u} {β : Type v} (step : α →. β ⊕ α) :
    pfunSeq (PFun.lift (Sum.inr : α → β ⊕ α))
      (pfunSeq (pfunWhileLoop Sum.isRight (Sum.elim (fun _ ↦ Part.none) step))
        (Sum.elim Part.some (fun _ ↦ Part.none))) =
      PFun.fix step := by
  apply PFun.ext
  intro a b
  rw [mem_pfunSeq_iff]
  constructor
  · rintro ⟨x, hx, hy⟩
    rw [PFun.coe_val, Part.mem_some_iff] at hx
    subst hx
    rcases mem_pfunSeq_iff.mp hy with ⟨z, hz, hproj⟩
    cases z with
    | inl b' =>
      simp only [Sum.elim_inl, Part.mem_some_iff] at hproj
      subst hproj
      exact (mem_pfunWhileLoop_sum_iff_mem_fix step a b).mp hz
    | inr a' =>
      simp only [Sum.elim_inr] at hproj
      exact False.elim (Part.notMem_none b hproj)
  · intro hfix
    refine ⟨Sum.inr a, by rw [PFun.coe_val]; exact Part.mem_some _, ?_⟩
    refine mem_pfunSeq_iff.mpr ⟨Sum.inl b,
      (mem_pfunWhileLoop_sum_iff_mem_fix step a b).mpr hfix, ?_⟩
    exact Part.mem_some b

theorem pfunFix_eq_whileLoop {α : Type u} {β : Type v} (step : α →. β ⊕ α) (a : α) :
    PFun.fix step a =
      (pfunWhileLoop Sum.isRight (Sum.elim (fun _ ↦ Part.none) step) (Sum.inr a)).bind
        (Sum.elim Part.some (fun _ ↦ Part.none)) := by
  have h := congrFun (pfunWhileLoop_sum_eq_fix step) a
  rw [pfunSeq_lift_left] at h
  exact h.symm

/-! ### Floyd--Hoare partial and total correctness, completeness, and variants -/

/-- Partial-correctness Hoare triple `{P} f {Q}` for a partial state transformer `f`. -/
def HoarePartial {α : Type u} (P : α → Prop) (f : α →. α) (Q : α → Prop) : Prop :=
  ∀ s y, P s → y ∈ f s → Q y

theorem hoarePartial_def {α : Type u} (P : α → Prop) (f : α →. α) (Q : α → Prop) :
    HoarePartial P f Q = ∀ s y, P s → y ∈ f s → Q y := by
  rfl

theorem hoarePartial_iff {α : Type u} (P : α → Prop) (f : α →. α) (Q : α → Prop) :
    HoarePartial P f Q ↔ ∀ s y, P s → y ∈ f s → Q y :=
  Iff.rfl

/-- Total-correctness Hoare triple `[P] f [Q]` for a partial state transformer `f`. -/
def HoareTotal {α : Type u} (P : α → Prop) (f : α →. α) (Q : α → Prop) : Prop :=
  ∀ s, P s → ∃ y, y ∈ f s ∧ Q y

theorem hoareTotal_def {α : Type u} (P : α → Prop) (f : α →. α) (Q : α → Prop) :
    HoareTotal P f Q = ∀ s, P s → ∃ y, y ∈ f s ∧ Q y := by
  rfl

theorem hoareTotal_iff {α : Type u} (P : α → Prop) (f : α →. α) (Q : α → Prop) :
    HoareTotal P f Q ↔ ∀ s, P s → ∃ y, y ∈ f s ∧ Q y :=
  Iff.rfl

theorem not_hoareTotal_iff {α : Type u} (P : α → Prop) (f : α →. α) (Q : α → Prop) :
    ¬ HoareTotal P f Q ↔ ∃ s, P s ∧ ∀ y, y ∈ f s → ¬ Q y := by
  rw [hoareTotal_iff]
  push Not
  rfl

/-- Weakest liberal precondition `wlp(f, Q)` of a postcondition `Q` under `f`. -/
def pfunWlp {α : Type u} (f : α →. α) (Q : α → Prop) : α → Prop :=
  fun s ↦ ∀ y, y ∈ f s → Q y

theorem pfunWlp_def {α : Type u} (f : α →. α) (Q : α → Prop) :
    pfunWlp f Q = fun s ↦ ∀ y, y ∈ f s → Q y := by
  rfl

theorem pfunWlp_apply {α : Type u} (f : α →. α) (Q : α → Prop) (s : α) :
    pfunWlp f Q s = ∀ y, y ∈ f s → Q y := by
  rfl

/-- Weakest total precondition `wp(f, Q)` of a postcondition `Q` under `f`. -/
def pfunWp {α : Type u} (f : α →. α) (Q : α → Prop) : α → Prop :=
  fun s ↦ ∃ y, y ∈ f s ∧ Q y

theorem pfunWp_def {α : Type u} (f : α →. α) (Q : α → Prop) :
    pfunWp f Q = fun s ↦ ∃ y, y ∈ f s ∧ Q y := by
  rfl

theorem pfunWp_apply {α : Type u} (f : α →. α) (Q : α → Prop) (s : α) :
    pfunWp f Q s = ∃ y, y ∈ f s ∧ Q y := by
  rfl

theorem hoarePartial_iff_subset_core {α : Type u}
    (P : α → Prop) (f : α →. α) (Q : α → Prop) :
    HoarePartial P f Q ↔ { s | P s } ⊆ f.core { y | Q y } := by
  rw [hoarePartial_iff, Set.subset_def]
  simp only [Set.mem_ofPred_eq, PFun.mem_core]
  exact ⟨fun h s hP y hy ↦ h s y hP hy, fun h s y hP hy ↦ h s hP y hy⟩

theorem hoareTotal_iff_subset_preimage {α : Type u}
    (P : α → Prop) (f : α →. α) (Q : α → Prop) :
    HoareTotal P f Q ↔ { s | P s } ⊆ f.preimage { y | Q y } := by
  rw [hoareTotal_iff, Set.subset_def]
  simp only [Set.mem_ofPred_eq, PFun.mem_preimage]
  exact ⟨fun h s hP ↦ let ⟨y, hy, hQ⟩ := h s hP; ⟨y, hQ, hy⟩,
    fun h s hP ↦ let ⟨y, hQ, hy⟩ := h s hP; ⟨y, hy, hQ⟩⟩

theorem hoareTotal_iff_hoarePartial_and_dom {α : Type u}
    (P : α → Prop) (f : α →. α) (Q : α → Prop) :
    HoareTotal P f Q ↔ HoarePartial P f Q ∧ { s | P s } ⊆ f.Dom := by
  rw [hoareTotal_iff_subset_preimage, hoarePartial_iff_subset_core, PFun.preimage_eq]
  exact Set.subset_inter_iff

theorem hoarePartial_conseq {α : Type u} {P P' Q Q' : α → Prop} {f : α →. α}
    (hP : ∀ s, P' s → P s) (hf : HoarePartial P f Q) (hQ : ∀ y, Q y → Q' y) :
    HoarePartial P' f Q' :=
  fun s y hs hy ↦ hQ y (hf s y (hP s hs) hy)

theorem hoarePartial_seq {α : Type u} {P M Q : α → Prop} {f g : α →. α}
    (hf : HoarePartial P f M) (hg : HoarePartial M g Q) :
    HoarePartial P (pfunSeq f g) Q := by
  intro s z hs hz
  rcases mem_pfunSeq_iff.mp hz with ⟨y, hfy, hgz⟩
  exact hg y z (hf s y hs hfy) hgz

theorem hoareTotal_seq {α : Type u} {P M Q : α → Prop} {f g : α →. α}
    (hf : HoareTotal P f M) (hg : HoareTotal M g Q) :
    HoareTotal P (pfunSeq f g) Q := by
  intro s hs
  rcases hf s hs with ⟨y, hfy, hyM⟩
  rcases hg y hyM with ⟨z, hgz, hzQ⟩
  exact ⟨z, mem_pfunSeq_iff.mpr ⟨y, hfy, hgz⟩, hzQ⟩

theorem hoareTotal_exists_selector {α : Type u}
    {P : α → Prop} {f : α →. α} {Q : α → Prop} (h : HoareTotal P f Q) :
    ∃ g : ∀ s, P s → α, ∀ s (hs : P s), g s hs ∈ f s ∧ Q (g s hs) := by
  choose g hg using h
  exact ⟨g, hg⟩

theorem pfunWhile_hoarePartial_sound {α : Type u}
    {P Q : α → Prop} {b : α → Bool} {c : α →. α} (I : α → Prop)
    (hpre : ∀ s, P s → I s)
    (hinv : HoarePartial (fun s ↦ I s ∧ b s = true) c I)
    (hpost : ∀ s, I s → b s = false → Q s) :
    HoarePartial P (pfunWhileLoop b c) Q := by
  intro s y hs hy
  obtain ⟨n, hn⟩ := mem_pfunWhileLoop_iff_exists_step.mp hy
  have hI : I s := hpre s hs
  clear hy hs
  induction n generalizing s with
  | zero => exact False.elim (Part.notMem_none y hn)
  | succ n ih =>
    cases hb : b s
    · simp only [pfunWhileStep_succ_apply, hb, Bool.false_eq_true, ↓reduceIte,
        Part.mem_some_iff] at hn
      exact hn ▸ hpost s hI hb
    · simp only [pfunWhileStep_succ_apply, hb, ↓reduceIte, mem_pfunBind_iff] at hn
      rcases hn with ⟨s', hs', hstep⟩
      exact ih s' hstep (hinv s s' ⟨hI, hb⟩ hs')

theorem pfunWhile_hoarePartial_complete {α : Type u}
    {P Q : α → Prop} {b : α → Bool} {c : α →. α}
    (h : HoarePartial P (pfunWhileLoop b c) Q) :
    ∃ I : α → Prop,
      (∀ s, P s → I s) ∧
      HoarePartial (fun s ↦ I s ∧ b s = true) c I ∧
      (∀ s, I s → b s = false → Q s) := by
  refine ⟨pfunWlp (pfunWhileLoop b c) Q, ?_, ?_, ?_⟩
  · intro s hs y hy
    exact h s y hs hy
  · intro s s' ⟨hs, hb⟩ hs' y hy
    apply hs y
    rw [pfunWhileLoop_apply, hb]
    simp only [↓reduceIte, mem_pfunBind_iff]
    exact ⟨s', hs', hy⟩
  · intro s hs hb
    apply hs s
    rw [pfunWhileLoop_of_false c hb]
    exact Part.mem_some s

/-- Soundness and relative completeness of the Floyd--Hoare partial-correctness rule for
deterministic `while` loops via the weakest liberal precondition invariant. -/
theorem pfunWhile_hoarePartialCorrectness_soundComplete {α : Type u}
    (P : α → Prop) (b : α → Bool) (c : α →. α) (Q : α → Prop) :
    HoarePartial P (pfunWhileLoop b c) Q ↔
      ∃ I : α → Prop,
        (∀ s, P s → I s) ∧
        HoarePartial (fun s ↦ I s ∧ b s = true) c I ∧
        (∀ s, I s → b s = false → Q s) :=
  ⟨pfunWhile_hoarePartial_complete, fun ⟨I, h1, h2, h3⟩ ↦
    pfunWhile_hoarePartial_sound I h1 h2 h3⟩

/-- Soundness of the well-founded variant rule for total correctness of `while` loops. -/
theorem pfunWhile_hoareTotal_of_wellFounded {α : Type u} {β : Type v}
    {P Q : α → Prop} {b : α → Bool} {c : α →. α}
    (I : α → Prop) (r : β → β → Prop) (hr : WellFounded r) (v : α → β)
    (hpre : ∀ s, P s → I s)
    (hstep : ∀ s, I s → b s = true → ∃ s', s' ∈ c s ∧ I s' ∧ r (v s') (v s))
    (hpost : ∀ s, I s → b s = false → Q s) :
    HoareTotal P (pfunWhileLoop b c) Q := by
  have hinv : ∀ s : α, I s → ∃ y, y ∈ pfunWhileLoop b c s ∧ Q y := by
    intro s
    induction s using (InvImage.wf v hr).induction with
    | h s ih =>
      intro hI
      cases hb : b s
      · refine ⟨s, ?_, hpost s hI hb⟩
        rw [pfunWhileLoop_of_false c hb]
        exact Part.mem_some s
      · rcases hstep s hI hb with ⟨s', hs', hI', hr'⟩
        rcases ih s' hr' hI' with ⟨y, hy, hyQ⟩
        refine ⟨y, ?_, hyQ⟩
        rw [pfunWhileLoop_apply, hb]
        simp only [↓reduceIte, mem_pfunBind_iff]
        exact ⟨s', hs', hy⟩
  intro s hs
  exact hinv s (hpre s hs)

private theorem acc_stepRelation_of_mem_step {α : Type u} {b : α → Bool} {c : α →. α}
    {n : ℕ} {s y : α} (hn : y ∈ pfunWhileStep b c n s) :
    Acc (fun s' t ↦ b t = true ∧ s' ∈ c t ∧ (pfunWhileLoop b c t).Dom) s := by
  induction n generalizing s with
  | zero => exact False.elim (Part.notMem_none y hn)
  | succ n ih =>
    refine Acc.intro s fun s' ⟨hb, hs', _⟩ ↦ ?_
    simp only [pfunWhileStep_succ_apply, hb, ↓reduceIte, mem_pfunBind_iff] at hn
    rcases hn with ⟨s₁, hs₁, hstep⟩
    have heq : s' = s₁ := part_mem_unique_via_relator hs' hs₁
    exact ih (heq ▸ hstep)

/-- Soundness and completeness of the well-founded variant rule for total correctness of
deterministic partial `while` loops. -/
theorem pfunWhile_hoareTotal_iff_wellFounded_variant {α : Type u}
    (P : α → Prop) (b : α → Bool) (c : α →. α) (Q : α → Prop) :
    HoareTotal P (pfunWhileLoop b c) Q ↔
      ∃ (I : α → Prop) (r : α → α → Prop),
        WellFounded r ∧
        (∀ s, P s → I s) ∧
        (∀ s, I s → b s = true → ∃ s', s' ∈ c s ∧ I s' ∧ r s' s) ∧
        (∀ s, I s → b s = false → Q s) := by
  constructor
  · intro htot
    let I : α → Prop := pfunWp (pfunWhileLoop b c) Q
    let r : α → α → Prop := fun s' s ↦
      b s = true ∧ s' ∈ c s ∧ (pfunWhileLoop b c s).Dom
    refine ⟨I, r, ⟨fun s ↦ ?_⟩, ?_, ?_, ?_⟩
    · by_cases hdom : (pfunWhileLoop b c s).Dom
      · rcases Part.dom_iff_mem.mp hdom with ⟨y, hy⟩
        rcases mem_pfunWhileLoop_iff_exists_step.mp hy with ⟨n, hn⟩
        exact acc_stepRelation_of_mem_step hn
      · exact Acc.intro s fun _ hr ↦ False.elim (hdom hr.2.2)
    · intro s hs
      exact htot s hs
    · intro s hs hb
      rcases hs with ⟨y, hy, hyQ⟩
      have hdom : (pfunWhileLoop b c s).Dom := Part.dom_iff_mem.mpr ⟨y, hy⟩
      rw [pfunWhileLoop_apply, hb] at hy
      simp only [↓reduceIte, mem_pfunBind_iff] at hy
      rcases hy with ⟨s', hs', hy'⟩
      exact ⟨s', hs', ⟨y, hy', hyQ⟩, hb, hs', hdom⟩
    · intro s hs hb
      rcases hs with ⟨y, hy, hyQ⟩
      rw [pfunWhileLoop_of_false c hb, Part.mem_some_iff] at hy
      exact hy ▸ hyQ
  · rintro ⟨I, r, hr, hpre, hstep, hpost⟩
    exact pfunWhile_hoareTotal_of_wellFounded I r hr id hpre hstep hpost

/-- Soundness and completeness of `ℕ`-valued ranking functions for total correctness of
deterministic partial `while` loops. -/
theorem pfunWhile_hoareTotal_iff_nat_variant {α : Type u}
    (P : α → Prop) (b : α → Bool) (c : α →. α) (Q : α → Prop) :
    HoareTotal P (pfunWhileLoop b c) Q ↔
      ∃ (I : α → Prop) (v : α → ℕ),
        (∀ s, P s → I s) ∧
        (∀ s, I s → b s = true → ∃ s', s' ∈ c s ∧ I s' ∧ v s' < v s) ∧
        (∀ s, I s → b s = false → Q s) := by
  classical
  constructor
  · intro htot
    let I : α → Prop := pfunWp (pfunWhileLoop b c) Q
    let v : α → ℕ := fun s ↦
      if h : ∃ n, (pfunWhileStep b c n s).Dom then Nat.find h else 0
    refine ⟨I, v, ?_, ?_, ?_⟩
    · intro s hs
      exact htot s hs
    · intro s hs hb
      rcases hs with ⟨y, hy, hyQ⟩
      have hex : ∃ n, (pfunWhileStep b c n s).Dom := by
        rcases mem_pfunWhileLoop_iff_exists_step.mp hy with ⟨n, hn⟩
        exact ⟨n, Part.dom_iff_mem.mpr ⟨y, hn⟩⟩
      rw [pfunWhileLoop_apply, hb] at hy
      simp only [↓reduceIte, mem_pfunBind_iff] at hy
      rcases hy with ⟨s', hs', hy'⟩
      have hex' : ∃ m, (pfunWhileStep b c m s').Dom := by
        rcases mem_pfunWhileLoop_iff_exists_step.mp hy' with ⟨m, hm⟩
        exact ⟨m, Part.dom_iff_mem.mpr ⟨y, hm⟩⟩
      refine ⟨s', hs', ⟨y, hy', hyQ⟩, ?_⟩
      simp only [v, dite_eq_left hex, dite_eq_left hex']
      have hpos : 0 < Nat.find hex := by
        rw [Nat.find_pos]
        simp [Part.not_none_dom]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      have hdomk : (pfunWhileStep b c (k + 1) s).Dom := by
        rw [← Nat.succ_eq_add_one, ← hk]
        exact Nat.find_spec hex
      rcases Part.dom_iff_mem.mp hdomk with ⟨z, hz⟩
      simp only [pfunWhileStep_succ_apply, hb, ↓reduceIte, mem_pfunBind_iff] at hz
      rcases hz with ⟨s₁, hs₁, hstep⟩
      have heq : s' = s₁ := part_mem_unique_via_relator hs' hs₁
      have hfind : Nat.find hex' ≤ k :=
        Nat.find_le (Part.dom_iff_mem.mpr ⟨z, heq ▸ hstep⟩)
      omega
    · intro s hs hb
      rcases hs with ⟨y, hy, hyQ⟩
      rw [pfunWhileLoop_of_false c hb, Part.mem_some_iff] at hy
      exact hy ▸ hyQ
  · rintro ⟨I, v, hpre, hstep, hpost⟩
    exact pfunWhile_hoareTotal_of_wellFounded I (· < ·) Nat.lt_wfRel.wf v hpre hstep hpost

theorem pfunWhile_not_dom_of_invariant {α : Type u}
    {I : α → Prop} {b : α → Bool} {c : α →. α}
    (hb : ∀ s, I s → b s = true)
    (hc : ∀ s s', I s → s' ∈ c s → I s')
    {s : α} (hs : I s) :
    ¬ (pfunWhileLoop b c s).Dom := by
  by_contra hdom
  rcases Part.dom_iff_mem.mp hdom with ⟨y, hy⟩
  obtain ⟨n, hn⟩ := mem_pfunWhileLoop_iff_exists_step.mp hy
  clear hy hdom
  induction n generalizing s with
  | zero => exact Part.notMem_none y hn
  | succ n ih =>
    rw [pfunWhileStep_succ_apply, ite_eq_left (hb s hs), mem_pfunBind_iff] at hn
    rcases hn with ⟨s', hs', hstep⟩
    exact ih (hc s s' hs hs') hstep

/-! ### Non-degenerate terminating and divergent loop witnesses -/

/-- Guard testing whether a natural number is positive, for a countdown loop. -/
def countdownGuard : ℕ → Bool := fun n ↦ decide (0 < n)

theorem countdownGuard_def : countdownGuard = fun n ↦ decide (0 < n) := by
  rfl

/-- Decrement body `n ↦ n - 1` for a countdown loop on `ℕ`. -/
def countdownBody : ℕ →. ℕ := PFun.lift (fun n ↦ n - 1)

theorem countdownBody_def : countdownBody = PFun.lift (fun n ↦ n - 1) := by
  rfl

theorem countdownBody_apply (n : ℕ) : countdownBody n = Part.some (n - 1) := by
  rfl

theorem countdownWhileLoop_hoareTotal :
    HoareTotal (fun _ : ℕ ↦ True)
      (pfunWhileLoop countdownGuard countdownBody) (fun n ↦ n = 0) := by
  refine pfunWhile_hoareTotal_of_wellFounded
    (fun _ : ℕ ↦ True) (· < ·) Nat.lt_wfRel.wf id
    (fun _ _ ↦ trivial) ?_ ?_
  · intro n _ hn
    refine ⟨n - 1, ?_, trivial, ?_⟩
    · rw [countdownBody_apply]
      exact Part.mem_some _
    · rw [countdownGuard_def] at hn
      exact Nat.sub_lt (of_decide_eq_true hn) Nat.zero_lt_one
  · intro n _ hn
    rw [countdownGuard_def, Bool.decide_false_iff] at hn
    exact Nat.eq_zero_of_not_pos hn

theorem countdownWhileLoop_eq_zero (n : ℕ) :
    pfunWhileLoop countdownGuard countdownBody n = Part.some 0 := by
  rcases countdownWhileLoop_hoareTotal n trivial with ⟨y, hy, hy0⟩
  subst hy0
  exact Part.eq_some_iff.mpr hy

/-- A loop whose guard is identically `true` diverges everywhere (`Part.none`), even when
the body is `PFun.id`. -/
theorem infiniteWhileLoop_eq_none {α : Type u} :
    pfunWhileLoop (fun _ : α ↦ true) (PFun.id α) = fun _ ↦ Part.none := by
  let w : α →. α := fun _ ↦ Part.none
  change pfunWhileLoop (fun _ : α ↦ true) (PFun.id α) = w
  apply pfunLe_antisymm
  · apply pfunWhileLoop_le_of_prefixed
    intro s y hy
    rw [pfunWhileFunctional_apply, ite_eq_left rfl, PFun.id_apply] at hy
    change y ∈ Part.some s >>= w at hy
    rw [PFun.some_bind] at hy
    exact hy
  · exact pfunLe_none _

theorem infiniteWhileLoop_hoarePartial {α : Type u} (P Q : α → Prop) :
    HoarePartial P (pfunWhileLoop (fun _ : α ↦ true) (PFun.id α)) Q := by
  intro s y _ hy
  rw [infiniteWhileLoop_eq_none] at hy
  exact False.elim (Part.notMem_none y hy)

theorem infiniteWhileLoop_not_hoareTotal {α : Type u} [Nonempty α] (Q : α → Prop) :
    ¬ HoareTotal (fun _ : α ↦ True) (pfunWhileLoop (fun _ : α ↦ true) (PFun.id α)) Q := by
  obtain ⟨s⟩ := ‹Nonempty α›
  rw [not_hoareTotal_iff]
  refine ⟨s, trivial, fun y hy _ ↦ ?_⟩
  rw [infiniteWhileLoop_eq_none] at hy
  exact Part.notMem_none y hy

theorem infiniteWhileLoop_nat_not_hoareTotal :
    ¬ HoareTotal (fun _ : ℕ ↦ True)
      (pfunWhileLoop (fun _ : ℕ ↦ true) (PFun.id ℕ)) (fun _ ↦ True) :=
  infiniteWhileLoop_not_hoareTotal (fun _ ↦ True)

end PaperLib.Data.BirkhoffSeparationWhile
