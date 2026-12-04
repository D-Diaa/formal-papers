module

public import Mathlib.Basic.Finite.Sum
public import PaperLib.Logic.SecondOrder.MSO

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Compositional `MSO1` Hintikka Types

This module develops finite compositional Hintikka types for pure-set `MSO1` formulas and proves
that the `MSO1` Hintikka type of any finite functional digraph `D_f = (Fin N, {(x, f x)})` can be
computed bottom-up from its rooted trees, periodic cycles, and disjoint components via five
constant-time operations (`emptyType`, `singletonType`, `disjointUnion`, `addEdges`, `relabel`) on
the finite type `HintikkaType q 3`.

## Main definitions

* `PaperLib.FunctionalMSO.HintikkaType`: the finite `MSO1` Hintikka type of rank `q` and `p`
  colors.
* `PaperLib.FunctionalMSO.typeOf`: the `MSO1` Hintikka type of a finite colored digraph.
* `PaperLib.FunctionalMSO.emptyType`, `singletonType`, `disjointUnion`, `addEdges`, `relabel`,
  `evalMSO1`: compositional operations and formula evaluation on `HintikkaType`.
* `PaperLib.FunctionalMSO.assembleFunctionalType`: explicit finite-table bottom-up computation of
  the `MSO1` Hintikka type of `f : Fin N → Fin N`.

## Main results

* `PaperLib.FunctionalMSO.evalMSO1_typeOf`: semantic soundness of `evalMSO1`.
* `PaperLib.FunctionalMSO.typeOf_iso`, `typeOf_empty`, `typeOf_singleton`,
  `typeOf_disjointUnion`, `typeOf_addEdges`, `typeOf_relabel`: exact compositionality laws.
* `PaperLib.FunctionalMSO.typeOf_functional_eq_assemble`: for every `f : Fin N → Fin N`,
  `assembleFunctionalType q N f = typeOf q 0 (fun x y ↦ f x = y) Fin.elim0`.

## References

* B. Courcelle, *The monadic second-order logic of graphs. I. Recognizable sets of finite graphs*,
  Inform. and Comput. 85 (1990), 12–75. doi:10.1016/0890-5401(90)90043-H
* R. G. Downey, M. R. Fellows, *Fundamentals of Parameterized Complexity*, Springer, 2013,
  Chapter 13. doi:10.1007/978-1-4471-5559-1
* S. Shelah, *The monadic theory of order*, Ann. of Math. 102 (1975), 379–419.
  doi:10.2307/1971037
-/

public section

namespace PaperLib.FunctionalMSO

open Function

universe u v

/-! ### Compositional `MSO1` Hintikka types -/

/-- The finite `MSO1` Hintikka type of quantifier rank `q` with `p` free set variables. -/
@[expose]
def HintikkaType : ℕ → ℕ → Type
  | 0, p => ((Fin p → Bool) → Bool) × ((Fin p → Bool) → (Fin p → Bool) → Bool)
  | q + 1, p => HintikkaType q (p + 1) → Bool

/-- Recursive construction of `Fintype` and `DecidableEq` instances for `HintikkaType q p`. -/
@[expose]
def hintikkaFintypeDecEq :
    (q p : ℕ) → Fintype (HintikkaType q p) × DecidableEq (HintikkaType q p)
  | 0, _ => by dsimp only [HintikkaType]; exact ⟨inferInstance, inferInstance⟩
  | q + 1, p => by
    have := (hintikkaFintypeDecEq q (p + 1)).1
    have := (hintikkaFintypeDecEq q (p + 1)).2
    dsimp only [HintikkaType]
    exact ⟨inferInstance, inferInstance⟩

instance instFintypeHintikkaType (q p : ℕ) : Fintype (HintikkaType q p) :=
  (hintikkaFintypeDecEq q p).1

instance instDecidableEqHintikkaType (q p : ℕ) : DecidableEq (HintikkaType q p) :=
  (hintikkaFintypeDecEq q p).2

/-- Membership predicate of a rank-`q + 1` Hintikka type, returning `Bool` directly for
reducible typeclass synthesis. -/
@[expose]
def HintikkaType.mem {q p : ℕ} (t : HintikkaType (q + 1) p) (a : HintikkaType q (p + 1)) : Bool :=
  t a

/-- The `MSO1` Hintikka type of a finite digraph `(V, Adj)` under set assignment `env`. -/
noncomputable def typeOf : (q p : ℕ) → {V : Type u} → [Finite V] →
    (V → V → Prop) → (Fin p → V → Bool) → HintikkaType q p
  | 0, p, V, _, Adj, env => by
    classical
    exact
      (fun m ↦ decide (∃ x : V, ∀ i : Fin p, env i x = m i),
       fun m₁ m₂ ↦ decide (∃ x y : V,
         (∀ i : Fin p, env i x = m₁ i) ∧ (∀ i : Fin p, env i y = m₂ i) ∧ Adj x y))
  | q + 1, p, V, _, Adj, env => by
    classical
    exact fun t ↦ decide (∃ S : V → Bool, typeOf q (p + 1) Adj (Fin.cons S env) = t)

/-- Type of the empty digraph. -/
def emptyType : (q p : ℕ) → HintikkaType q p
  | 0, _ => (fun _ ↦ false, fun _ _ ↦ false)
  | q + 1, p => fun t ↦ decide (t = emptyType q (p + 1))

/-- Type of a single isolated vertex colored by `c : Fin p → Bool`. -/
def singletonType : (q p : ℕ) → (Fin p → Bool) → HintikkaType q p
  | 0, _, c => (fun m ↦ decide (m = c), fun _ _ ↦ false)
  | q + 1, p, c => fun t ↦
      decide (∃ b : Bool, singletonType q (p + 1) (Fin.cons b c) = t)

/-- Disjoint union of two `MSO1` Hintikka types. -/
def disjointUnion : (q p : ℕ) → HintikkaType q p → HintikkaType q p → HintikkaType q p
  | 0, _, t₁, t₂ =>
    (fun m ↦ t₁.1 m || t₂.1 m, fun m₁ m₂ ↦ t₁.2 m₁ m₂ || t₂.2 m₁ m₂)
  | q + 1, p, t₁, t₂ =>
    fun t ↦ decide (∃ a b : HintikkaType q (p + 1),
      t₁.mem a = true ∧ t₂.mem b = true ∧ disjointUnion q (p + 1) a b = t)

/-- Add directed edges from all vertices in set `i` to all vertices in set `j`. -/
def addEdges : (q p : ℕ) → Fin p → Fin p → HintikkaType q p → HintikkaType q p
  | 0, _, i, j, t =>
    (t.1, fun m₁ m₂ ↦ t.2 m₁ m₂ || (t.1 m₁ && t.1 m₂ && m₁ i && m₂ j))
  | q + 1, p, i, j, t =>
    fun t' ↦ decide (∃ a : HintikkaType q (p + 1),
      t.mem a = true ∧ addEdges q (p + 1) i.succ j.succ a = t')

/-- Reindex/project/clear colors according to `ρ : Fin p' → Option (Fin p)`. -/
def relabel : (q : ℕ) → {p p' : ℕ} → (Fin p' → Option (Fin p)) →
    HintikkaType q p → HintikkaType q p'
  | 0, _, _, ρ, t =>
    (fun m' ↦ decide (∃ m, t.1 m = true ∧ ∀ j, m' j = (ρ j).elim false m),
     fun m₁' m₂' ↦ decide (∃ m₁ m₂, t.2 m₁ m₂ = true ∧
       (∀ j, m₁' j = (ρ j).elim false m₁) ∧ (∀ j, m₂' j = (ρ j).elim false m₂)))
  | q + 1, _, _, ρ, t =>
    let liftρ : Fin (_ + 1) → Option (Fin (_ + 1)) :=
      Fin.cons (some 0) (fun j ↦ (ρ j).map Fin.succ)
    fun t' ↦ decide (∃ a, t.mem a = true ∧ relabel q liftρ a = t')

/-- Evaluate an `MSO1` formula directly from a Hintikka type of rank `q ≥ φ.rank`. -/
def evalMSO1 : (q : ℕ) → {p : ℕ} → (φ : MSO1Formula p) → φ.rank ≤ q →
    HintikkaType q p → Bool
  | 0, _, .subset i j, _, t =>
    decide (∀ m, t.1 m = true → m i = true → m j = true)
  | 0, _, .hasEdge i j, _, t =>
    decide (∃ m₁ m₂, t.2 m₁ m₂ = true ∧ m₁ i = true ∧ m₂ j = true)
  | 0, _, .bot, _, _ => false
  | 0, _, .top, _, _ => true
  | 0, _, .not φ, h, t => !evalMSO1 0 φ h t
  | 0, _, .and φ ψ, h, t =>
    evalMSO1 0 φ (le_trans (le_max_left _ _) h) t &&
    evalMSO1 0 ψ (le_trans (le_max_right _ _) h) t
  | 0, _, .or φ ψ, h, t =>
    evalMSO1 0 φ (le_trans (le_max_left _ _) h) t ||
    evalMSO1 0 ψ (le_trans (le_max_right _ _) h) t
  | 0, _, .exSet φ, h, _ => absurd h (by simp [MSO1Formula.rank_exSet])
  | q + 1, _, .exSet φ, h, t =>
    decide (∃ a, t.mem a = true ∧ evalMSO1 q φ (Nat.succ_le_succ_iff.1 h) a = true)
  | q + 1, _, .not φ, h, t => !evalMSO1 (q + 1) φ h t
  | q + 1, _, .and φ ψ, h, t =>
    evalMSO1 (q + 1) φ (le_trans (le_max_left _ _) h) t &&
    evalMSO1 (q + 1) ψ (le_trans (le_max_right _ _) h) t
  | q + 1, _, .or φ ψ, h, t =>
    evalMSO1 (q + 1) φ (le_trans (le_max_left _ _) h) t ||
    evalMSO1 (q + 1) ψ (le_trans (le_max_right _ _) h) t
  | q + 1, _, .bot, _, _ => false
  | q + 1, _, .top, _, _ => true
  | q + 1, _, .subset i j, _, t =>
    decide (∃ a, t.mem a = true ∧
      evalMSO1 q (.subset i.succ j.succ) (Nat.zero_le q) a = true)
  | q + 1, _, .hasEdge i j, _, t =>
    decide (∃ a, t.mem a = true ∧
      evalMSO1 q (.hasEdge i.succ j.succ) (Nat.zero_le q) a = true)

/-- **Semantic soundness of `evalMSO1`**: `evalMSO1 q φ h (typeOf q p Adj env) = true` iff
`φ.eval Adj env`. -/
theorem evalMSO1_typeOf {V : Type u} [Finite V] (Adj : V → V → Prop) :
    ∀ (q : ℕ) {p : ℕ} (φ : MSO1Formula p) (h : φ.rank ≤ q) (env : Fin p → V → Bool),
      evalMSO1 q φ h (typeOf q p Adj env) = true ↔ φ.eval Adj env := by
  intro q
  induction q with
  | zero =>
    intro p φ h env
    induction φ with
    | subset i j =>
      simp only [evalMSO1, MSO1Formula.eval_subset]
      rw [decide_eq_true_iff]
      simp only [typeOf, decide_eq_true_iff]
      constructor
      · intro hm x hx
        exact hm (fun k ↦ env k x) ⟨x, fun _ ↦ rfl⟩ hx
      · rintro hm m ⟨x, hx⟩ hmi
        rw [← hx j, ← hx i] at *
        exact hm x hmi
    | hasEdge i j =>
      simp only [evalMSO1, MSO1Formula.eval_hasEdge]
      rw [decide_eq_true_iff]
      simp only [typeOf, decide_eq_true_iff]
      constructor
      · rintro ⟨m₁, m₂, ⟨x, y, hx, hy, hadj⟩, h1, h2⟩
        exact ⟨x, y, (hx i).trans h1, (hy j).trans h2, hadj⟩
      · rintro ⟨x, y, h1, h2, hadj⟩
        exact ⟨fun k ↦ env k x, fun k ↦ env k y, ⟨x, y, fun _ ↦ rfl, fun _ ↦ rfl, hadj⟩, h1, h2⟩
    | bot => simp [evalMSO1, MSO1Formula.eval_bot]
    | top => simp [evalMSO1, MSO1Formula.eval_top]
    | not φ ih =>
      cases hb : evalMSO1 0 φ h (typeOf 0 _ Adj env) <;>
        simp [evalMSO1, MSO1Formula.eval_not, ← ih h, hb]
    | and φ ψ ih1 ih2 =>
      simp [evalMSO1, MSO1Formula.eval_and, ih1 (le_trans (le_max_left _ _) h),
        ih2 (le_trans (le_max_right _ _) h)]
    | or φ ψ ih1 ih2 =>
      simp [evalMSO1, MSO1Formula.eval_or, ih1 (le_trans (le_max_left _ _) h),
        ih2 (le_trans (le_max_right _ _) h)]
    | exSet φ _ => exact absurd h (by simp [MSO1Formula.rank_exSet])
  | succ q ih =>
    intro p φ h env
    induction φ with
    | subset i j =>
      simp only [evalMSO1, MSO1Formula.eval_subset]
      rw [decide_eq_true_iff]
      simp only [HintikkaType.mem, typeOf, decide_eq_true_iff]
      constructor
      · rintro ⟨a, ⟨S, rfl⟩, ha⟩
        exact (ih (.subset i.succ j.succ) (Nat.zero_le q) (Fin.cons S env)).1 ha
      · intro hsub
        refine ⟨typeOf q _ Adj (Fin.cons (fun _ ↦ false) env), ⟨fun _ ↦ false, rfl⟩, ?_⟩
        exact (ih (.subset i.succ j.succ) (Nat.zero_le q) _).2 hsub
    | hasEdge i j =>
      simp only [evalMSO1, MSO1Formula.eval_hasEdge]
      rw [decide_eq_true_iff]
      simp only [HintikkaType.mem, typeOf, decide_eq_true_iff]
      constructor
      · rintro ⟨a, ⟨S, rfl⟩, ha⟩
        exact (ih (.hasEdge i.succ j.succ) (Nat.zero_le q) (Fin.cons S env)).1 ha
      · intro hedge
        refine ⟨typeOf q _ Adj (Fin.cons (fun _ ↦ false) env), ⟨fun _ ↦ false, rfl⟩, ?_⟩
        exact (ih (.hasEdge i.succ j.succ) (Nat.zero_le q) _).2 hedge
    | bot => simp [evalMSO1, MSO1Formula.eval_bot]
    | top => simp [evalMSO1, MSO1Formula.eval_top]
    | not φ ihφ =>
      cases hb : evalMSO1 (q + 1) φ h (typeOf (q + 1) _ Adj env) <;>
        simp [evalMSO1, MSO1Formula.eval_not, ← ihφ h, hb]
    | and φ ψ ih1 ih2 =>
      simp [evalMSO1, MSO1Formula.eval_and, ih1 (le_trans (le_max_left _ _) h),
        ih2 (le_trans (le_max_right _ _) h)]
    | or φ ψ ih1 ih2 =>
      simp [evalMSO1, MSO1Formula.eval_or, ih1 (le_trans (le_max_left _ _) h),
        ih2 (le_trans (le_max_right _ _) h)]
    | exSet φ _ =>
      simp only [evalMSO1, MSO1Formula.eval_exSet]
      rw [decide_eq_true_iff]
      simp only [HintikkaType.mem, typeOf, decide_eq_true_iff]
      constructor
      · rintro ⟨a, ⟨S, rfl⟩, ha⟩
        exact ⟨S, (ih φ (Nat.succ_le_succ_iff.1 h) (Fin.cons S env)).1 ha⟩
      · rintro ⟨S, hS⟩
        exact ⟨typeOf q _ Adj (Fin.cons S env), ⟨S, rfl⟩,
          (ih φ (Nat.succ_le_succ_iff.1 h) (Fin.cons S env)).2 hS⟩

/-- Isomorphic finite digraphs with matching colorings have identical Hintikka types. -/
theorem typeOf_iso {V : Type u} {W : Type v} [Finite V] [Finite W]
    (e : V ≃ W) {AdjV : V → V → Prop} {AdjW : W → W → Prop}
    (hAdj : ∀ x y, AdjV x y ↔ AdjW (e x) (e y)) :
    ∀ (q p : ℕ) (env : Fin p → W → Bool),
      typeOf q p AdjV (fun i x ↦ env i (e x)) = typeOf q p AdjW env := by
  intro q
  induction q with
  | zero =>
    intro p env
    apply Prod.ext <;> funext m
    · simp only [typeOf, decide_eq_decide]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨e x, hx⟩, fun ⟨y, hy⟩ ↦ ⟨e.symm y, by simpa using hy⟩⟩
    · funext m₂
      simp only [typeOf, decide_eq_decide]
      constructor
      · rintro ⟨x, y, hx, hy, hxy⟩
        exact ⟨e x, e y, hx, hy, (hAdj x y).1 hxy⟩
      · rintro ⟨x, y, hx, hy, hxy⟩
        refine ⟨e.symm x, e.symm y, by simpa using hx, by simpa using hy, ?_⟩
        rw [hAdj]; simpa using hxy
  | succ q ih =>
    intro p env
    funext t
    simp only [typeOf, decide_eq_decide]
    constructor
    · rintro ⟨S, rfl⟩
      refine ⟨fun y ↦ S (e.symm y), ?_⟩
      have hcons : (fun i x ↦ Fin.cons (α := fun _ ↦ W → Bool) (fun y ↦ S (e.symm y)) env i (e x)) =
          Fin.cons (α := fun _ ↦ V → Bool) S (fun i x ↦ env i (e x)) := by
        funext i x; cases i using Fin.cases <;> simp
      rw [← hcons, ih]
    · rintro ⟨S, rfl⟩
      refine ⟨fun x ↦ S (e x), ?_⟩
      have hcons : (fun i x ↦ Fin.cons (α := fun _ ↦ W → Bool) S env i (e x)) =
          Fin.cons (α := fun _ ↦ V → Bool) (fun x ↦ S (e x)) (fun i x ↦ env i (e x)) := by
        funext i x; cases i using Fin.cases <;> rfl
      rw [← hcons, ih]

/-- Hintikka type of the empty digraph equals `emptyType`. -/
theorem typeOf_empty (q p : ℕ) (Adj : Empty → Empty → Prop) (env : Fin p → Empty → Bool) :
    typeOf q p Adj env = emptyType q p := by
  induction q generalizing p with
  | zero =>
    apply Prod.ext <;> funext m
    · simp [typeOf, emptyType]
    · funext m₂; simp [typeOf, emptyType]
  | succ q ih =>
    funext t
    simp only [typeOf, emptyType, decide_eq_decide]
    constructor
    · rintro ⟨S, rfl⟩; exact ih (p + 1) _
    · intro ht; exact ⟨fun x ↦ x.elim, (ih (p + 1) _).trans ht.symm⟩

/-- Hintikka type of a single isolated vertex equals `singletonType`. -/
theorem typeOf_singleton (q p : ℕ) (env : Fin p → Unit → Bool) :
    typeOf q p (fun _ _ : Unit ↦ False) env = singletonType q p (fun i ↦ env i ()) := by
  induction q generalizing p with
  | zero =>
    apply Prod.ext <;> funext m
    · simp only [typeOf, singletonType, decide_eq_decide]
      exact ⟨fun ⟨_, hx⟩ ↦ funext fun i ↦ (hx i).symm, fun h ↦ ⟨(), fun i ↦ (congrFun h i).symm⟩⟩
    · funext m₂; simp [typeOf, singletonType]
  | succ q ih =>
    funext t
    simp only [typeOf, singletonType, decide_eq_decide]
    constructor
    · rintro ⟨S, rfl⟩
      refine ⟨S (), ?_⟩
      rw [ih]
      congr 1; funext i; cases i using Fin.cases <;> rfl
    · rintro ⟨b, rfl⟩
      refine ⟨fun _ ↦ b, ?_⟩
      rw [ih]
      congr 1; funext i; cases i using Fin.cases <;> rfl

/-- Disjoint union adjacency on `V₁ ⊕ V₂`. -/
@[expose]
def sumAdj {V₁ : Type u} {V₂ : Type v} (Adj₁ : V₁ → V₁ → Prop) (Adj₂ : V₂ → V₂ → Prop) :
    V₁ ⊕ V₂ → V₁ ⊕ V₂ → Prop
  | .inl x, .inl y => Adj₁ x y
  | .inr x, .inr y => Adj₂ x y
  | _, _ => False

@[simp] theorem sumAdj_inl_inl {V₁ : Type u} {V₂ : Type v} (Adj₁ : V₁ → V₁ → Prop)
    (Adj₂ : V₂ → V₂ → Prop) (x y : V₁) : sumAdj Adj₁ Adj₂ (.inl x) (.inl y) ↔ Adj₁ x y := Iff.rfl

@[simp] theorem sumAdj_inr_inr {V₁ : Type u} {V₂ : Type v} (Adj₁ : V₁ → V₁ → Prop)
    (Adj₂ : V₂ → V₂ → Prop) (x y : V₂) : sumAdj Adj₁ Adj₂ (.inr x) (.inr y) ↔ Adj₂ x y := Iff.rfl

@[simp] theorem sumAdj_inl_inr {V₁ : Type u} {V₂ : Type v} (Adj₁ : V₁ → V₁ → Prop)
    (Adj₂ : V₂ → V₂ → Prop) (x : V₁) (y : V₂) : ¬ sumAdj Adj₁ Adj₂ (.inl x) (.inr y) := not_false

@[simp] theorem sumAdj_inr_inl {V₁ : Type u} {V₂ : Type v} (Adj₁ : V₁ → V₁ → Prop)
    (Adj₂ : V₂ → V₂ → Prop) (x : V₂) (y : V₁) : ¬ sumAdj Adj₁ Adj₂ (.inr x) (.inl y) := not_false

/-- **Compositionality under disjoint union.** -/
theorem typeOf_disjointUnion {V₁ : Type u} {V₂ : Type v} [Finite V₁] [Finite V₂]
    (Adj₁ : V₁ → V₁ → Prop) (Adj₂ : V₂ → V₂ → Prop) :
    ∀ (q p : ℕ) (env₁ : Fin p → V₁ → Bool) (env₂ : Fin p → V₂ → Bool),
      typeOf q p (sumAdj Adj₁ Adj₂) (fun i ↦ Sum.elim (env₁ i) (env₂ i)) =
        disjointUnion q p (typeOf q p Adj₁ env₁) (typeOf q p Adj₂ env₂) := by
  intro q
  induction q with
  | zero =>
    intro p env₁ env₂
    apply Prod.ext <;> funext m
    · rw [Bool.eq_iff_iff]
      simp only [typeOf, disjointUnion, Bool.or_eq_true, decide_eq_true_iff]
      constructor
      · rintro ⟨x | y, h⟩
        · exact Or.inl ⟨x, h⟩
        · exact Or.inr ⟨y, h⟩
      · rintro (⟨x, h⟩ | ⟨y, h⟩)
        · exact ⟨Sum.inl x, h⟩
        · exact ⟨Sum.inr y, h⟩
    · funext m₂
      rw [Bool.eq_iff_iff]
      simp only [typeOf, disjointUnion, Bool.or_eq_true, decide_eq_true_iff]
      constructor
      · rintro ⟨x | x, y | y, hx, hy, hadj⟩
        · exact Or.inl ⟨x, y, hx, hy, hadj⟩
        · exact False.elim hadj
        · exact False.elim hadj
        · exact Or.inr ⟨x, y, hx, hy, hadj⟩
      · rintro (⟨x, y, hx, hy, hadj⟩ | ⟨x, y, hx, hy, hadj⟩)
        · exact ⟨Sum.inl x, Sum.inl y, hx, hy, hadj⟩
        · exact ⟨Sum.inr x, Sum.inr y, hx, hy, hadj⟩
  | succ q ih =>
    intro p env₁ env₂
    funext t
    rw [Bool.eq_iff_iff]
    simp only [disjointUnion]
    rw [decide_eq_true_iff]
    simp only [HintikkaType.mem, typeOf, decide_eq_true_iff]
    constructor
    · rintro ⟨S, rfl⟩
      refine ⟨typeOf q (p + 1) Adj₁ (Fin.cons (S ∘ Sum.inl) env₁),
        typeOf q (p + 1) Adj₂ (Fin.cons (S ∘ Sum.inr) env₂),
        ⟨S ∘ Sum.inl, rfl⟩, ⟨S ∘ Sum.inr, rfl⟩, ?_⟩
      rw [← ih]
      congr 1
      funext i x
      cases i using Fin.cases <;> cases x <;> rfl
    · rintro ⟨a, b, ⟨S₁, rfl⟩, ⟨S₂, rfl⟩, rfl⟩
      refine ⟨Sum.elim S₁ S₂, ?_⟩
      rw [← ih]
      congr 1
      funext i x
      cases i using Fin.cases <;> cases x <;> rfl

/-- **Compositionality under adding edges between two color classes.** -/
theorem typeOf_addEdges {V : Type u} [Finite V] (Adj : V → V → Prop) :
    ∀ (q p : ℕ) (i j : Fin p) (env : Fin p → V → Bool),
      typeOf q p (fun x y ↦ Adj x y ∨ (env i x = true ∧ env j y = true)) env =
        addEdges q p i j (typeOf q p Adj env) := by
  intro q
  induction q with
  | zero =>
    intro p i j env
    apply Prod.ext
    · rfl
    · funext m₁ m₂
      rw [Bool.eq_iff_iff]
      simp only [typeOf, addEdges, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]
      constructor
      · rintro ⟨x, y, hx, hy, hadj | ⟨hxi, hyj⟩⟩
        · exact Or.inl ⟨x, y, hx, hy, hadj⟩
        · exact Or.inr ⟨⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, (hx i).symm.trans hxi⟩, (hy j).symm.trans hyj⟩
      · rintro (⟨x, y, hx, hy, hadj⟩ | ⟨⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hi⟩, hj⟩)
        · exact ⟨x, y, hx, hy, Or.inl hadj⟩
        · exact ⟨x, y, hx, hy, Or.inr ⟨(hx i).trans hi, (hy j).trans hj⟩⟩
  | succ q ih =>
    intro p i j env
    funext t'
    rw [Bool.eq_iff_iff]
    simp only [addEdges]
    rw [decide_eq_true_iff]
    simp only [HintikkaType.mem, typeOf, decide_eq_true_iff]
    constructor
    · rintro ⟨S, rfl⟩
      refine ⟨typeOf q (p + 1) Adj (Fin.cons S env), ⟨S, rfl⟩, ?_⟩
      simpa using (ih (p + 1) i.succ j.succ (Fin.cons S env)).symm
    · rintro ⟨a, ⟨S, rfl⟩, rfl⟩
      exact ⟨S, by simpa using ih (p + 1) i.succ j.succ (Fin.cons S env)⟩

/-- **Compositionality under color relabeling/forgetting.** -/
theorem typeOf_relabel {V : Type u} [Finite V] (Adj : V → V → Prop) :
    ∀ (q : ℕ) {p p' : ℕ} (ρ : Fin p' → Option (Fin p)) (env : Fin p → V → Bool),
      typeOf q p' Adj (fun j x ↦ (ρ j).elim false (fun i ↦ env i x)) =
        relabel q ρ (typeOf q p Adj env) := by
  intro q
  induction q with
  | zero =>
    intro p p' ρ env
    apply Prod.ext <;> funext m'
    · rw [Bool.eq_iff_iff]
      simp only [relabel]
      rw [decide_eq_true_iff]
      simp only [typeOf, decide_eq_true_iff]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨fun i ↦ env i x, ⟨x, fun _ ↦ rfl⟩, fun j ↦ ?_⟩
        rw [← hx j]
      · rintro ⟨m, ⟨x, hx⟩, hm⟩
        refine ⟨x, fun j ↦ ?_⟩
        rw [hm j]; cases hρ : ρ j with
        | none => rfl
        | some i => exact hx i
    · funext m₂'
      rw [Bool.eq_iff_iff]
      simp only [relabel]
      rw [decide_eq_true_iff]
      simp only [typeOf, decide_eq_true_iff]
      constructor
      · rintro ⟨x, y, hx, hy, hadj⟩
        refine ⟨fun i ↦ env i x, fun i ↦ env i y, ⟨x, y, fun _ ↦ rfl, fun _ ↦ rfl, hadj⟩,
          fun j ↦ ?_, fun j ↦ ?_⟩
        · rw [← hx j]
        · rw [← hy j]
      · rintro ⟨m₁, m₂, ⟨x, y, hx, hy, hadj⟩, hm₁, hm₂⟩
        refine ⟨x, y, fun j ↦ ?_, fun j ↦ ?_, hadj⟩
        · rw [hm₁ j]; cases ρ j <;> [rfl; exact hx _]
        · rw [hm₂ j]; cases ρ j <;> [rfl; exact hy _]
  | succ q ih =>
    intro p p' ρ env
    funext t'
    rw [Bool.eq_iff_iff]
    simp only [relabel]
    rw [decide_eq_true_iff]
    simp only [HintikkaType.mem, typeOf, decide_eq_true_iff]
    constructor
    · rintro ⟨S, rfl⟩
      refine ⟨typeOf q (p + 1) Adj (Fin.cons S env), ⟨S, rfl⟩, ?_⟩
      rw [← ih]
      congr 1
      funext j x
      cases j using Fin.cases with
      | zero => rfl
      | succ j' => cases hρ : ρ j' <;> simp [hρ]
    · rintro ⟨a, ⟨S, rfl⟩, rfl⟩
      refine ⟨S, ?_⟩
      rw [← ih]
      congr 1
      funext j x
      cases j using Fin.cases with
      | zero => rfl
      | succ j' => cases hρ : ρ j' <;> simp [hρ]

end PaperLib.FunctionalMSO
