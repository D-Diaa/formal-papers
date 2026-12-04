module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation

/-!
# First-Order and Monadic Second-Order Logic on Digraphs

This module formalizes first-order logic `FO(=, →)` with quantifier-alternation fragments
`FOΣ_i` and `FOΠ_i`, monadic second-order logic `MSO2` on digraphs (quantifying over vertices,
edges, vertex sets, and edge sets), and pure-set `MSO1`, together with the semantics-preserving
translation from `MSO2` to `MSO1` over functional digraphs `D_f = (V, {(x, f x)})`.

## Main definitions

* `PaperLib.FunctionalMSO.FOFormula`, `QFFOFormula`, `PrenexFO`, `InFOSigma`, `InFOPi`:
  first-order logic over `(=, →)` and its bounded quantifier-alternation fragments.
* `PaperLib.FunctionalMSO.MSO2Formula`, `MSO2Sentence`: monadic second-order logic on digraphs with
  vertex, edge, vertex-set, and edge-set quantification.
* `PaperLib.FunctionalMSO.MSO1Formula`: pure-set monadic second-order logic with subset and
  edge-existence atoms.
* `PaperLib.FunctionalMSO.MSO2Formula.toMSO1`, `functionalEnv`: translation of `MSO2` formulas to
  `MSO1` over functional digraphs.

## Main results

* `PaperLib.FunctionalMSO.PrenexFO.eval_neg`, `eval_weaken`, `eval_conj`, `eval_disj`: closure of
  `FOΣ_i` and `FOΠ_i` under Boolean operations and alternation-depth weakening.
* `PaperLib.FunctionalMSO.eval_toMSO1`: every `MSO2` formula on a functional digraph is
  equivalent to its `MSO1` translation.

## References

* B. Courcelle, *The monadic second-order logic of graphs. I. Recognizable sets of finite graphs*,
  Inform. and Comput. 85 (1990), 12–75. doi:10.1016/0890-5401(90)90043-H
* R. G. Downey, M. R. Fellows, *Fundamentals of Parameterized Complexity*, Springer, 2013,
  Chapter 13. doi:10.1007/978-1-4471-5559-1
-/

public section

namespace PaperLib.FunctionalMSO

open Function Relation

universe u v

/-! ### First-order logic `FO(=, →)` and quantifier-alternation fragments -/

/-- First-order formulas in the signature `(=, →)` with `k` free variables. -/
inductive FOFormula : ℕ → Type
  | eq {k : ℕ} (i j : Fin k) : FOFormula k
  | arc {k : ℕ} (i j : Fin k) : FOFormula k
  | bot {k : ℕ} : FOFormula k
  | top {k : ℕ} : FOFormula k
  | not {k : ℕ} (φ : FOFormula k) : FOFormula k
  | and {k : ℕ} (φ ψ : FOFormula k) : FOFormula k
  | or {k : ℕ} (φ ψ : FOFormula k) : FOFormula k
  | ex {k : ℕ} (φ : FOFormula (k + 1)) : FOFormula k
  | all {k : ℕ} (φ : FOFormula (k + 1)) : FOFormula k
  deriving DecidableEq

/-- Quantifier-free first-order formulas in `(=, →)` with `k` free variables. -/
inductive QFFOFormula : ℕ → Type
  | eq {k : ℕ} (i j : Fin k) : QFFOFormula k
  | arc {k : ℕ} (i j : Fin k) : QFFOFormula k
  | bot {k : ℕ} : QFFOFormula k
  | top {k : ℕ} : QFFOFormula k
  | not {k : ℕ} (φ : QFFOFormula k) : QFFOFormula k
  | and {k : ℕ} (φ ψ : QFFOFormula k) : QFFOFormula k
  | or {k : ℕ} (φ ψ : QFFOFormula k) : QFFOFormula k
  deriving DecidableEq

/-- Prenex first-order formulas with polarity `q` (`true` for existential-first `Σ`, `false` for
universal-first `Π`), alternation depth `i`, and `k` free variables. -/
inductive PrenexFO : Bool → ℕ → ℕ → Type
  | qf {q : Bool} {k : ℕ} (ψ : QFFOFormula k) : PrenexFO q 0 k
  | block {q : Bool} {i k : ℕ} (m : ℕ) (φ : PrenexFO (!q) i (k + m)) : PrenexFO q (i + 1) k
  deriving DecidableEq

/-- Evaluate a quantifier-free `FO(=, →)` formula on a transformation `f : α → α`. -/
@[expose]
def QFFOFormula.eval {α : Type u} (f : α → α) :
    {k : ℕ} → QFFOFormula k → (Fin k → α) → Prop
  | _, .eq i j, env => env i = env j
  | _, .arc i j, env => f (env i) = env j
  | _, .bot, _ => False
  | _, .top, _ => True
  | _, .not φ, env => ¬ φ.eval f env
  | _, .and φ ψ, env => φ.eval f env ∧ ψ.eval f env
  | _, .or φ ψ, env => φ.eval f env ∨ ψ.eval f env

@[simp] theorem QFFOFormula.eval_eq {α : Type u} (f : α → α) {k : ℕ} (i j : Fin k)
    (env : Fin k → α) : (QFFOFormula.eq i j).eval f env ↔ env i = env j := by
  simp [eval]

@[simp] theorem QFFOFormula.eval_arc {α : Type u} (f : α → α) {k : ℕ} (i j : Fin k)
    (env : Fin k → α) : (QFFOFormula.arc i j).eval f env ↔ f (env i) = env j := by
  simp [eval]

@[simp] theorem QFFOFormula.eval_bot {α : Type u} (f : α → α) {k : ℕ} (env : Fin k → α) :
    (QFFOFormula.bot : QFFOFormula k).eval f env ↔ False := by
  simp [eval]

@[simp] theorem QFFOFormula.eval_top {α : Type u} (f : α → α) {k : ℕ} (env : Fin k → α) :
    (QFFOFormula.top : QFFOFormula k).eval f env ↔ True := by
  simp [eval]

@[simp] theorem QFFOFormula.eval_not {α : Type u} (f : α → α) {k : ℕ} (φ : QFFOFormula k)
    (env : Fin k → α) : (QFFOFormula.not φ).eval f env ↔ ¬ φ.eval f env := by
  simp [eval]

theorem QFFOFormula.eval_and {α : Type u} (f : α → α) {k : ℕ} (φ ψ : QFFOFormula k)
    (env : Fin k → α) : (QFFOFormula.and φ ψ).eval f env ↔ φ.eval f env ∧ ψ.eval f env := by
  simp [eval]

theorem QFFOFormula.eval_or {α : Type u} (f : α → α) {k : ℕ} (φ ψ : QFFOFormula k)
    (env : Fin k → α) : (QFFOFormula.or φ ψ).eval f env ↔ φ.eval f env ∨ ψ.eval f env := by
  simp [eval]

/-- Boolean evaluation of a quantifier-free `FO(=, →)` formula. -/
@[expose]
def QFFOFormula.evalBool {α : Type u} [DecidableEq α] (f : α → α) :
    {k : ℕ} → QFFOFormula k → (Fin k → α) → Bool
  | _, .eq i j, env => decide (env i = env j)
  | _, .arc i j, env => decide (f (env i) = env j)
  | _, .bot, _ => false
  | _, .top, _ => true
  | _, .not φ, env => !φ.evalBool f env
  | _, .and φ ψ, env => φ.evalBool f env && ψ.evalBool f env
  | _, .or φ ψ, env => φ.evalBool f env || ψ.evalBool f env

theorem QFFOFormula.evalBool_eq_true_iff {α : Type u} [DecidableEq α] (f : α → α)
    {k : ℕ} (φ : QFFOFormula k) (env : Fin k → α) :
    φ.evalBool f env = true ↔ φ.eval f env := by
  induction φ with
  | eq i j => simp [evalBool]
  | arc i j => simp [evalBool]
  | bot => simp [evalBool]
  | top => simp [evalBool]
  | not φ ih => cases h : φ.evalBool f env <;> simp [evalBool, ← ih, h]
  | and φ ψ ih1 ih2 => simp [evalBool, eval, ih1, ih2]
  | or φ ψ ih1 ih2 => simp [evalBool, eval, ih1, ih2]

/-- Evaluate an `FO(=, →)` formula on a transformation `f : α → α`. -/
@[expose]
def FOFormula.eval {α : Type u} (f : α → α) :
    {k : ℕ} → FOFormula k → (Fin k → α) → Prop
  | _, .eq i j, env => env i = env j
  | _, .arc i j, env => f (env i) = env j
  | _, .bot, _ => False
  | _, .top, _ => True
  | _, .not φ, env => ¬ φ.eval f env
  | _, .and φ ψ, env => φ.eval f env ∧ ψ.eval f env
  | _, .or φ ψ, env => φ.eval f env ∨ ψ.eval f env
  | _, .ex φ, env => ∃ x : α, φ.eval f (Fin.cons x env)
  | _, .all φ, env => ∀ x : α, φ.eval f (Fin.cons x env)

/-- Evaluate a prenex `FO(=, →)` formula on a transformation `f : α → α`. -/
@[expose]
def PrenexFO.eval {α : Type u} (f : α → α) :
    {q : Bool} → {i k : ℕ} → PrenexFO q i k → (Fin k → α) → Prop
  | _, _, _, .qf ψ, env => ψ.eval f env
  | true, _, _, .block m φ, env => ∃ xs : Fin m → α, φ.eval f (Fin.append env xs)
  | false, _, _, .block m φ, env => ∀ xs : Fin m → α, φ.eval f (Fin.append env xs)

@[simp] theorem PrenexFO.eval_qf {α : Type u} (f : α → α) {q : Bool} {k : ℕ}
    (ψ : QFFOFormula k) (env : Fin k → α) :
    (PrenexFO.qf (q := q) ψ).eval f env ↔ ψ.eval f env := Iff.rfl

theorem PrenexFO.eval_block_true {α : Type u} (f : α → α) {i k : ℕ} (m : ℕ)
    (φ : PrenexFO false i (k + m)) (env : Fin k → α) :
    (PrenexFO.block (q := true) m φ).eval f env ↔
      ∃ xs : Fin m → α, φ.eval f (Fin.append env xs) := Iff.rfl

theorem PrenexFO.eval_block_false {α : Type u} (f : α → α) {i k : ℕ} (m : ℕ)
    (φ : PrenexFO true i (k + m)) (env : Fin k → α) :
    (PrenexFO.block (q := false) m φ).eval f env ↔
      ∀ xs : Fin m → α, φ.eval f (Fin.append env xs) := Iff.rfl

/-- Rename free variables in a quantifier-free formula. -/
def QFFOFormula.rename {k k' : ℕ} (ρ : Fin k → Fin k') : QFFOFormula k → QFFOFormula k'
  | .eq i j => .eq (ρ i) (ρ j)
  | .arc i j => .arc (ρ i) (ρ j)
  | .bot => .bot
  | .top => .top
  | .not φ => .not (φ.rename ρ)
  | .and φ ψ => .and (φ.rename ρ) (ψ.rename ρ)
  | .or φ ψ => .or (φ.rename ρ) (ψ.rename ρ)

theorem QFFOFormula.eval_rename {α : Type u} (f : α → α) {k k' : ℕ} (ρ : Fin k → Fin k')
    (φ : QFFOFormula k) (env : Fin k' → α) :
    (φ.rename ρ).eval f env ↔ φ.eval f (env ∘ ρ) := by
  induction φ with
  | eq _ _ | arc _ _ | bot | top => simp [rename]
  | not _ ih => simp [rename, ih]
  | and _ _ ih1 ih2 => simp [rename, eval, ih1, ih2]
  | or _ _ ih1 ih2 => simp [rename, eval, ih1, ih2]

/-- Rename free variables in a prenex formula. -/
def PrenexFO.rename : {q : Bool} → {i k k' : ℕ} → (Fin k → Fin k') →
    PrenexFO q i k → PrenexFO q i k'
  | _, _, _, _, ρ, .qf ψ => .qf (ψ.rename ρ)
  | _, _, _, _, ρ, .block m φ =>
    .block m (φ.rename (Fin.addCases (fun a ↦ Fin.castAdd m (ρ a)) (fun b ↦ Fin.natAdd _ b)))

theorem PrenexFO.eval_rename {α : Type u} (f : α → α) {q : Bool} {i k k' : ℕ}
    (ρ : Fin k → Fin k') (φ : PrenexFO q i k) (env : Fin k' → α) :
    (φ.rename ρ).eval f env ↔ φ.eval f (env ∘ ρ) := by
  induction φ generalizing k' with
  | qf ψ => exact ψ.eval_rename f ρ env
  | @block q' i' k0 m φ ih =>
    have happ (xs : Fin m → α) :
        Fin.append env xs ∘ Fin.addCases (fun a ↦ Fin.castAdd m (ρ a)) (fun b ↦ Fin.natAdd k' b) =
          Fin.append (env ∘ ρ) xs := by
      funext j
      induction j using Fin.addCases with
      | left a => simp [Fin.append_left]
      | right b => simp [Fin.append_right]
    cases q' <;> simp only [rename, eval, ih, happ]

/-- Negate a prenex formula, flipping its quantifier polarity. -/
def PrenexFO.neg : {q : Bool} → {i k : ℕ} → PrenexFO q i k → PrenexFO (!q) i k
  | _, _, _, .qf ψ => .qf (.not ψ)
  | true, _, _, .block m φ => .block m φ.neg
  | false, _, _, .block m φ => .block m φ.neg

theorem PrenexFO.eval_neg {α : Type u} (f : α → α) {q : Bool} {i k : ℕ}
    (φ : PrenexFO q i k) (env : Fin k → α) :
    φ.neg.eval f env ↔ ¬ φ.eval f env := by
  induction φ with
  | qf ψ => simp [neg, eval]
  | @block q' i' k0 m φ ih =>
    cases q'
    · simp [neg, eval, ih]
    · simp [neg, eval, ih]

/-- Increase alternation depth by adding an empty outermost quantifier block. -/
def PrenexFO.weaken {q : Bool} {i k : ℕ} (φ : PrenexFO (!q) i k) : PrenexFO q (i + 1) k :=
  .block 0 (φ.rename (Fin.cast (Nat.add_zero k).symm))

theorem PrenexFO.eval_weaken {α : Type u} (f : α → α) {q : Bool} {i k : ℕ}
    (φ : PrenexFO (!q) i k) (env : Fin k → α) :
    φ.weaken.eval f env ↔ φ.eval f env := by
  have heq : ∀ xs : Fin 0 → α, Fin.append env xs ∘ Fin.cast (Nat.add_zero k).symm = env := by
    intro xs; funext j; simpa using Fin.append_left env xs j
  cases q
  · simp only [weaken, eval, PrenexFO.eval_rename, heq, forall_const]
  · simp only [weaken, eval, PrenexFO.eval_rename, heq]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Fin.elim0, h⟩⟩

/-- Conjunction of two prenex formulas of the same polarity and depth. -/
def PrenexFO.conj : {q : Bool} → {i k : ℕ} → PrenexFO q i k → PrenexFO q i k → PrenexFO q i k
  | _, _, _, .qf ψ₁, .qf ψ₂ => .qf (.and ψ₁ ψ₂)
  | true, _, k, .block m₁ φ₁, .block m₂ φ₂ =>
    let r₁ : Fin (k + m₁) → Fin (k + (m₁ + m₂)) :=
      Fin.addCases (fun a ↦ Fin.castAdd (m₁ + m₂) a) (fun b ↦ Fin.natAdd k (Fin.castAdd m₂ b))
    let r₂ : Fin (k + m₂) → Fin (k + (m₁ + m₂)) :=
      Fin.addCases (fun a ↦ Fin.castAdd (m₁ + m₂) a) (fun b ↦ Fin.natAdd k (Fin.natAdd m₁ b))
    .block (m₁ + m₂) ((φ₁.rename r₁).conj (φ₂.rename r₂))
  | false, _, k, .block m₁ φ₁, .block m₂ φ₂ =>
    let r₁ : Fin (k + m₁) → Fin (k + (m₁ + m₂)) :=
      Fin.addCases (fun a ↦ Fin.castAdd (m₁ + m₂) a) (fun b ↦ Fin.natAdd k (Fin.castAdd m₂ b))
    let r₂ : Fin (k + m₂) → Fin (k + (m₁ + m₂)) :=
      Fin.addCases (fun a ↦ Fin.castAdd (m₁ + m₂) a) (fun b ↦ Fin.natAdd k (Fin.natAdd m₁ b))
    .block (m₁ + m₂) ((φ₁.rename r₁).conj (φ₂.rename r₂))

/-- Disjunction of two prenex formulas of the same polarity and depth. -/
def PrenexFO.disj : {q : Bool} → {i k : ℕ} → PrenexFO q i k → PrenexFO q i k → PrenexFO q i k
  | _, _, _, .qf ψ₁, .qf ψ₂ => .qf (.or ψ₁ ψ₂)
  | true, _, k, .block m₁ φ₁, .block m₂ φ₂ =>
    let r₁ : Fin (k + m₁) → Fin (k + (m₁ + m₂)) :=
      Fin.addCases (fun a ↦ Fin.castAdd (m₁ + m₂) a) (fun b ↦ Fin.natAdd k (Fin.castAdd m₂ b))
    let r₂ : Fin (k + m₂) → Fin (k + (m₁ + m₂)) :=
      Fin.addCases (fun a ↦ Fin.castAdd (m₁ + m₂) a) (fun b ↦ Fin.natAdd k (Fin.natAdd m₁ b))
    .block (m₁ + m₂) ((φ₁.rename r₁).disj (φ₂.rename r₂))
  | false, _, k, .block m₁ φ₁, .block m₂ φ₂ =>
    let r₁ : Fin (k + m₁) → Fin (k + (m₁ + m₂)) :=
      Fin.addCases (fun a ↦ Fin.castAdd (m₁ + m₂) a) (fun b ↦ Fin.natAdd k (Fin.castAdd m₂ b))
    let r₂ : Fin (k + m₂) → Fin (k + (m₁ + m₂)) :=
      Fin.addCases (fun a ↦ Fin.castAdd (m₁ + m₂) a) (fun b ↦ Fin.natAdd k (Fin.natAdd m₁ b))
    .block (m₁ + m₂) ((φ₁.rename r₁).disj (φ₂.rename r₂))

private theorem append_comp_left {α : Type u} {k m₁ m₂ : ℕ} (env : Fin k → α)
    (xs₁ : Fin m₁ → α) (xs₂ : Fin m₂ → α) :
    Fin.append env (Fin.append xs₁ xs₂) ∘
        Fin.addCases (fun a ↦ Fin.castAdd (m₁ + m₂) a)
          (fun b ↦ Fin.natAdd k (Fin.castAdd m₂ b)) =
      Fin.append env xs₁ := by
  funext j
  induction j using Fin.addCases with
  | left a => simp [Fin.append_left]
  | right b => simp [Fin.append_right, Fin.append_left]

private theorem append_comp_right {α : Type u} {k m₁ m₂ : ℕ} (env : Fin k → α)
    (xs₁ : Fin m₁ → α) (xs₂ : Fin m₂ → α) :
    Fin.append env (Fin.append xs₁ xs₂) ∘
        Fin.addCases (fun a ↦ Fin.castAdd (m₁ + m₂) a)
          (fun b ↦ Fin.natAdd k (Fin.natAdd m₁ b)) =
      Fin.append env xs₂ := by
  funext j
  induction j using Fin.addCases with
  | left a => simp [Fin.append_left]
  | right b => simp [Fin.append_right]

private def splitFinAdd {α : Type u} {m₁ m₂ : ℕ} (xs : Fin (m₁ + m₂) → α) :
    (Fin m₁ → α) × (Fin m₂ → α) :=
  (fun a ↦ xs (Fin.castAdd m₂ a), fun b ↦ xs (Fin.natAdd m₁ b))

private theorem append_splitFinAdd {α : Type u} {m₁ m₂ : ℕ} (xs : Fin (m₁ + m₂) → α) :
    Fin.append (splitFinAdd xs).1 (splitFinAdd xs).2 = xs := by
  funext j
  induction j using Fin.addCases with
  | left a => simp [splitFinAdd, Fin.append_left]
  | right b => simp [splitFinAdd, Fin.append_right]

theorem PrenexFO.eval_conj_and_disj {α : Type u} [Nonempty α] (f : α → α) :
    ∀ {q : Bool} {i k : ℕ} (φ₁ φ₂ : PrenexFO q i k) (env : Fin k → α),
      ((φ₁.conj φ₂).eval f env ↔ φ₁.eval f env ∧ φ₂.eval f env) ∧
      ((φ₁.disj φ₂).eval f env ↔ φ₁.eval f env ∨ φ₂.eval f env) := by
  intro q i
  induction i generalizing q with
  | zero =>
    intro k φ₁ φ₂ env
    cases φ₁ with | qf ψ₁ => cases φ₂ with | qf ψ₂ => simp [conj, disj, eval, QFFOFormula.eval]
  | succ i ih =>
    intro k φ₁ φ₂ env
    cases φ₁ with | block m₁ ψ₁ => cases φ₂ with | block m₂ ψ₂ =>
      cases q
      · constructor
        · simp only [conj, eval, (ih _ _ _).1, PrenexFO.eval_rename]
          constructor
          · intro h
            refine ⟨fun xs₁ ↦ ?_, fun xs₂ ↦ ?_⟩
            · have := (h (Fin.append xs₁ (fun _ ↦ Classical.arbitrary α))).1
              rwa [append_comp_left] at this
            · have := (h (Fin.append (fun _ ↦ Classical.arbitrary α) xs₂)).2
              rwa [append_comp_right] at this
          · rintro ⟨h1, h2⟩ xs
            rw [← append_splitFinAdd xs, append_comp_left, append_comp_right]
            exact ⟨h1 _, h2 _⟩
        · simp only [disj, eval, (ih _ _ _).2, PrenexFO.eval_rename]
          constructor
          · intro h
            by_contra hnot
            rw [not_or] at hnot
            obtain ⟨xs₁, hxs₁⟩ := not_forall.1 hnot.1
            obtain ⟨xs₂, hxs₂⟩ := not_forall.1 hnot.2
            have := h (Fin.append xs₁ xs₂)
            rw [append_comp_left, append_comp_right] at this
            exact this.elim hxs₁ hxs₂
          · rintro (h1 | h2) xs
            · rw [← append_splitFinAdd xs, append_comp_left]; exact Or.inl (h1 _)
            · rw [← append_splitFinAdd xs, append_comp_right]; exact Or.inr (h2 _)
      · constructor
        · simp only [conj, eval, (ih _ _ _).1, PrenexFO.eval_rename]
          constructor
          · rintro ⟨xs, h⟩
            rw [← append_splitFinAdd xs, append_comp_left, append_comp_right] at h
            exact ⟨⟨_, h.1⟩, ⟨_, h.2⟩⟩
          · rintro ⟨⟨xs₁, h1⟩, ⟨xs₂, h2⟩⟩
            refine ⟨Fin.append xs₁ xs₂, ?_⟩
            rw [append_comp_left, append_comp_right]
            exact ⟨h1, h2⟩
        · simp only [disj, eval, (ih _ _ _).2, PrenexFO.eval_rename]
          constructor
          · rintro ⟨xs, h⟩
            rw [← append_splitFinAdd xs, append_comp_left, append_comp_right] at h
            exact h.imp (fun h1 ↦ ⟨_, h1⟩) (fun h2 ↦ ⟨_, h2⟩)
          · rintro (⟨xs₁, h1⟩ | ⟨xs₂, h2⟩)
            · refine ⟨Fin.append xs₁ (fun _ ↦ Classical.arbitrary α), ?_⟩
              rw [append_comp_left]; exact Or.inl h1
            · refine ⟨Fin.append (fun _ ↦ Classical.arbitrary α) xs₂, ?_⟩
              rw [append_comp_right]; exact Or.inr h2

theorem PrenexFO.eval_conj {α : Type u} [Nonempty α] (f : α → α) {q : Bool} {i k : ℕ}
    (φ₁ φ₂ : PrenexFO q i k) (env : Fin k → α) :
    (φ₁.conj φ₂).eval f env ↔ φ₁.eval f env ∧ φ₂.eval f env :=
  (eval_conj_and_disj f φ₁ φ₂ env).1

theorem PrenexFO.eval_disj {α : Type u} [Nonempty α] (f : α → α) {q : Bool} {i k : ℕ}
    (φ₁ φ₂ : PrenexFO q i k) (env : Fin k → α) :
    (φ₁.disj φ₂).eval f env ↔ φ₁.eval f env ∨ φ₂.eval f env :=
  (eval_conj_and_disj f φ₁ φ₂ env).2

/-- A property of finite transformations belongs to `FOΣ_i` if defined by a `PrenexFO true i 0`
sentence on nonempty finite domains. -/
def InFOSigma (i : ℕ) (P : ∀ {α : Type u} [Fintype α], (α → α) → Prop) : Prop :=
  ∃ φ : PrenexFO true i 0, ∀ {α : Type u} [Fintype α], Nonempty α →
    ∀ f : α → α, P f ↔ φ.eval f Fin.elim0

/-- A property of finite transformations belongs to `FOΠ_i` if defined by a `PrenexFO false i 0`
sentence on nonempty finite domains. -/
def InFOPi (i : ℕ) (P : ∀ {α : Type u} [Fintype α], (α → α) → Prop) : Prop :=
  ∃ φ : PrenexFO false i 0, ∀ {α : Type u} [Fintype α], Nonempty α →
    ∀ f : α → α, P f ↔ φ.eval f Fin.elim0

/-! ### Monadic second-order logic `MSO2` on digraphs -/

/-- `MSO2` formulas on digraphs with `nv` vertex variables, `ne` edge variables, `nvs` vertex-set
variables, and `nes` edge-set variables. -/
inductive MSO2Formula : ℕ → ℕ → ℕ → ℕ → Type
  | eqV {nv ne nvs nes} (i j : Fin nv) : MSO2Formula nv ne nvs nes
  | eqE {nv ne nvs nes} (i j : Fin ne) : MSO2Formula nv ne nvs nes
  | memV {nv ne nvs nes} (i : Fin nv) (X : Fin nvs) : MSO2Formula nv ne nvs nes
  | memE {nv ne nvs nes} (i : Fin ne) (Y : Fin nes) : MSO2Formula nv ne nvs nes
  | src {nv ne nvs nes} (e : Fin ne) (v : Fin nv) : MSO2Formula nv ne nvs nes
  | tgt {nv ne nvs nes} (e : Fin ne) (v : Fin nv) : MSO2Formula nv ne nvs nes
  | adj {nv ne nvs nes} (u v : Fin nv) : MSO2Formula nv ne nvs nes
  | bot {nv ne nvs nes} : MSO2Formula nv ne nvs nes
  | top {nv ne nvs nes} : MSO2Formula nv ne nvs nes
  | not {nv ne nvs nes} (φ : MSO2Formula nv ne nvs nes) : MSO2Formula nv ne nvs nes
  | and {nv ne nvs nes} (φ ψ : MSO2Formula nv ne nvs nes) : MSO2Formula nv ne nvs nes
  | or {nv ne nvs nes} (φ ψ : MSO2Formula nv ne nvs nes) : MSO2Formula nv ne nvs nes
  | exV {nv ne nvs nes} (φ : MSO2Formula (nv + 1) ne nvs nes) : MSO2Formula nv ne nvs nes
  | exE {nv ne nvs nes} (φ : MSO2Formula nv (ne + 1) nvs nes) : MSO2Formula nv ne nvs nes
  | exVS {nv ne nvs nes} (φ : MSO2Formula nv ne (nvs + 1) nes) : MSO2Formula nv ne nvs nes
  | exES {nv ne nvs nes} (φ : MSO2Formula nv ne nvs (nes + 1)) : MSO2Formula nv ne nvs nes
  deriving DecidableEq

/-- Closed `MSO2` sentences on digraphs. -/
abbrev MSO2Sentence := MSO2Formula 0 0 0 0

/-- Semantics of `MSO2Formula` on a digraph `D : Digraph V`. -/
@[expose]
def MSO2Formula.eval {V : Type u} (D : Digraph V) :
    {nv ne nvs nes : ℕ} → MSO2Formula nv ne nvs nes →
    (Fin nv → V) →
    (Fin ne → {p : V × V // D.Adj p.1 p.2}) →
    (Fin nvs → V → Bool) →
    (Fin nes → {p : V × V // D.Adj p.1 p.2} → Bool) → Prop
  | _, _, _, _, .eqV i j, eV, _, _, _ => eV i = eV j
  | _, _, _, _, .eqE i j, _, eE, _, _ => eE i = eE j
  | _, _, _, _, .memV i X, eV, _, eVS, _ => eVS X (eV i) = true
  | _, _, _, _, .memE i Y, _, eE, _, eES => eES Y (eE i) = true
  | _, _, _, _, .src e v, eV, eE, _, _ => (eE e).1.1 = eV v
  | _, _, _, _, .tgt e v, eV, eE, _, _ => (eE e).1.2 = eV v
  | _, _, _, _, .adj u v, eV, _, _, _ => D.Adj (eV u) (eV v)
  | _, _, _, _, .bot, _, _, _, _ => False
  | _, _, _, _, .top, _, _, _, _ => True
  | _, _, _, _, .not φ, eV, eE, eVS, eES => ¬ φ.eval D eV eE eVS eES
  | _, _, _, _, .and φ ψ, eV, eE, eVS, eES =>
      φ.eval D eV eE eVS eES ∧ ψ.eval D eV eE eVS eES
  | _, _, _, _, .or φ ψ, eV, eE, eVS, eES =>
      φ.eval D eV eE eVS eES ∨ ψ.eval D eV eE eVS eES
  | _, _, _, _, .exV φ, eV, eE, eVS, eES =>
      ∃ x : V, φ.eval D (Fin.cons x eV) eE eVS eES
  | _, _, _, _, .exE φ, eV, eE, eVS, eES =>
      ∃ e : {p : V × V // D.Adj p.1 p.2}, φ.eval D eV (Fin.cons e eE) eVS eES
  | _, _, _, _, .exVS φ, eV, eE, eVS, eES =>
      ∃ X : V → Bool, φ.eval D eV eE (Fin.cons X eVS) eES
  | _, _, _, _, .exES φ, eV, eE, eVS, eES =>
      ∃ Y : {p : V × V // D.Adj p.1 p.2} → Bool, φ.eval D eV eE eVS (Fin.cons Y eES)

@[simp] theorem MSO2Formula.eval_eqV {V : Type u} (D : Digraph V) {nv ne nvs nes : ℕ}
    (i j : Fin nv) (eV : Fin nv → V) (eE) (eVS) (eES) :
    (MSO2Formula.eqV (ne := ne) (nvs := nvs) (nes := nes) i j).eval D eV eE eVS eES ↔
      eV i = eV j := Iff.rfl

@[simp] theorem MSO2Formula.eval_adj {V : Type u} (D : Digraph V) {nv ne nvs nes : ℕ}
    (u v : Fin nv) (eV : Fin nv → V) (eE) (eVS) (eES) :
    (MSO2Formula.adj (ne := ne) (nvs := nvs) (nes := nes) u v).eval D eV eE eVS eES ↔
      D.Adj (eV u) (eV v) := Iff.rfl

@[simp] theorem MSO2Formula.eval_bot {V : Type u} (D : Digraph V) {nv ne nvs nes : ℕ}
    (eV : Fin nv → V) (eE) (eVS) (eES) :
    (MSO2Formula.bot (nv := nv) (ne := ne) (nvs := nvs) (nes := nes)).eval D eV eE eVS eES ↔
      False := Iff.rfl

@[simp] theorem MSO2Formula.eval_top {V : Type u} (D : Digraph V) {nv ne nvs nes : ℕ}
    (eV : Fin nv → V) (eE) (eVS) (eES) :
    (MSO2Formula.top (nv := nv) (ne := ne) (nvs := nvs) (nes := nes)).eval D eV eE eVS eES ↔
      True := Iff.rfl

@[simp] theorem MSO2Formula.eval_not {V : Type u} (D : Digraph V) {nv ne nvs nes : ℕ}
    (φ : MSO2Formula nv ne nvs nes) (eV : Fin nv → V) (eE) (eVS) (eES) :
    (MSO2Formula.not φ).eval D eV eE eVS eES ↔ ¬ φ.eval D eV eE eVS eES := Iff.rfl

theorem MSO2Formula.eval_and {V : Type u} (D : Digraph V) {nv ne nvs nes : ℕ}
    (φ ψ : MSO2Formula nv ne nvs nes) (eV : Fin nv → V) (eE) (eVS) (eES) :
    (MSO2Formula.and φ ψ).eval D eV eE eVS eES ↔
      φ.eval D eV eE eVS eES ∧ ψ.eval D eV eE eVS eES := Iff.rfl

theorem MSO2Formula.eval_or {V : Type u} (D : Digraph V) {nv ne nvs nes : ℕ}
    (φ ψ : MSO2Formula nv ne nvs nes) (eV : Fin nv → V) (eE) (eVS) (eES) :
    (MSO2Formula.or φ ψ).eval D eV eE eVS eES ↔
      φ.eval D eV eE eVS eES ∨ ψ.eval D eV eE eVS eES := Iff.rfl

theorem MSO2Formula.eval_exV {V : Type u} (D : Digraph V) {nv ne nvs nes : ℕ}
    (φ : MSO2Formula (nv + 1) ne nvs nes) (eV : Fin nv → V) (eE) (eVS) (eES) :
    (MSO2Formula.exV φ).eval D eV eE eVS eES ↔
      ∃ x : V, φ.eval D (Fin.cons x eV) eE eVS eES := Iff.rfl

/-- Embed a quantifier-free `FO(=, →)` formula into `MSO2Formula`. -/
def QFFOFormula.toMSO2 : {k : ℕ} → QFFOFormula k → MSO2Formula k 0 0 0
  | _, .eq i j => .eqV i j
  | _, .arc i j => .adj i j
  | _, .bot => .bot
  | _, .top => .top
  | _, .not φ => .not φ.toMSO2
  | _, .and φ ψ => .and φ.toMSO2 ψ.toMSO2
  | _, .or φ ψ => .or φ.toMSO2 ψ.toMSO2

/-- Check `QFFOFormula.toMSO2` soundness on functional digraphs. -/
theorem QFFOFormula.eval_toMSO2 {α : Type u} (f : α → α) {k : ℕ} (φ : QFFOFormula k)
    (eV : Fin k → α) (eE : Fin 0 → {p : α × α // f p.1 = p.2})
    (eVS : Fin 0 → α → Bool) (eES : Fin 0 → {p : α × α // f p.1 = p.2} → Bool) :
    φ.toMSO2.eval ⟨fun x y ↦ f x = y⟩ eV eE eVS eES ↔ φ.eval f eV := by
  induction φ with
  | eq _ _ | arc _ _ | bot | top => simp [toMSO2]
  | not _ ih => simp [toMSO2, ih]
  | and _ _ ih1 ih2 => simp [toMSO2, MSO2Formula.eval, eval, ih1, ih2]
  | or _ _ ih1 ih2 => simp [toMSO2, MSO2Formula.eval, eval, ih1, ih2]

/-! ### Pure-set `MSO1` and translation from `MSO2` on functional digraphs -/

/-- Pure-set `MSO1` formulas with `p` free set variables. -/
inductive MSO1Formula : ℕ → Type
  | subset {p : ℕ} (i j : Fin p) : MSO1Formula p
  | hasEdge {p : ℕ} (i j : Fin p) : MSO1Formula p
  | bot {p : ℕ} : MSO1Formula p
  | top {p : ℕ} : MSO1Formula p
  | not {p : ℕ} (φ : MSO1Formula p) : MSO1Formula p
  | and {p : ℕ} (φ ψ : MSO1Formula p) : MSO1Formula p
  | or {p : ℕ} (φ ψ : MSO1Formula p) : MSO1Formula p
  | exSet {p : ℕ} (φ : MSO1Formula (p + 1)) : MSO1Formula p
  deriving DecidableEq

/-- Quantifier rank of an `MSO1` formula. -/
@[expose]
def MSO1Formula.rank : {p : ℕ} → MSO1Formula p → ℕ
  | _, .subset _ _ => 0
  | _, .hasEdge _ _ => 0
  | _, .bot => 0
  | _, .top => 0
  | _, .not φ => φ.rank
  | _, .and φ ψ => max φ.rank ψ.rank
  | _, .or φ ψ => max φ.rank ψ.rank
  | _, .exSet φ => φ.rank + 1

@[simp] theorem MSO1Formula.rank_exSet {p : ℕ} (φ : MSO1Formula (p + 1)) :
    (MSO1Formula.exSet φ).rank = φ.rank + 1 := rfl

/-- Evaluate an `MSO1` formula on a digraph `(V, Adj)` under a set-variable assignment. -/
@[expose]
def MSO1Formula.eval {V : Type u} (Adj : V → V → Prop) :
    {p : ℕ} → MSO1Formula p → (Fin p → V → Bool) → Prop
  | _, .subset i j, env => ∀ x : V, env i x = true → env j x = true
  | _, .hasEdge i j, env => ∃ x y : V, env i x = true ∧ env j y = true ∧ Adj x y
  | _, .bot, _ => False
  | _, .top, _ => True
  | _, .not φ, env => ¬ φ.eval Adj env
  | _, .and φ ψ, env => φ.eval Adj env ∧ ψ.eval Adj env
  | _, .or φ ψ, env => φ.eval Adj env ∨ ψ.eval Adj env
  | _, .exSet φ, env => ∃ S : V → Bool, φ.eval Adj (Fin.cons S env)

theorem MSO1Formula.eval_subset {V : Type u} (Adj : V → V → Prop) {p : ℕ} (i j : Fin p)
    (env : Fin p → V → Bool) :
    (MSO1Formula.subset i j).eval Adj env ↔ ∀ x : V, env i x = true → env j x = true := Iff.rfl

theorem MSO1Formula.eval_hasEdge {V : Type u} (Adj : V → V → Prop) {p : ℕ} (i j : Fin p)
    (env : Fin p → V → Bool) :
    (MSO1Formula.hasEdge i j).eval Adj env ↔
      ∃ x y : V, env i x = true ∧ env j y = true ∧ Adj x y := Iff.rfl

@[simp] theorem MSO1Formula.eval_bot {V : Type u} (Adj : V → V → Prop) {p : ℕ}
    (env : Fin p → V → Bool) : (MSO1Formula.bot : MSO1Formula p).eval Adj env ↔ False := Iff.rfl

@[simp] theorem MSO1Formula.eval_top {V : Type u} (Adj : V → V → Prop) {p : ℕ}
    (env : Fin p → V → Bool) : (MSO1Formula.top : MSO1Formula p).eval Adj env ↔ True := Iff.rfl

@[simp] theorem MSO1Formula.eval_not {V : Type u} (Adj : V → V → Prop) {p : ℕ}
    (φ : MSO1Formula p) (env : Fin p → V → Bool) :
    (MSO1Formula.not φ).eval Adj env ↔ ¬ φ.eval Adj env := Iff.rfl

theorem MSO1Formula.eval_and {V : Type u} (Adj : V → V → Prop) {p : ℕ}
    (φ ψ : MSO1Formula p) (env : Fin p → V → Bool) :
    (MSO1Formula.and φ ψ).eval Adj env ↔ φ.eval Adj env ∧ ψ.eval Adj env := Iff.rfl

theorem MSO1Formula.eval_or {V : Type u} (Adj : V → V → Prop) {p : ℕ}
    (φ ψ : MSO1Formula p) (env : Fin p → V → Bool) :
    (MSO1Formula.or φ ψ).eval Adj env ↔ φ.eval Adj env ∨ ψ.eval Adj env := Iff.rfl

theorem MSO1Formula.eval_exSet {V : Type u} (Adj : V → V → Prop) {p : ℕ}
    (φ : MSO1Formula (p + 1)) (env : Fin p → V → Bool) :
    (MSO1Formula.exSet φ).eval Adj env ↔ ∃ S : V → Bool, φ.eval Adj (Fin.cons S env) := Iff.rfl

/-- Lift an `MSO1` formula under a variable map `Fin p → Fin p'`. -/
def MSO1Formula.rename {p p' : ℕ} (ρ : Fin p → Fin p') : MSO1Formula p → MSO1Formula p'
  | .subset i j => .subset (ρ i) (ρ j)
  | .hasEdge i j => .hasEdge (ρ i) (ρ j)
  | .bot => .bot
  | .top => .top
  | .not φ => .not (φ.rename ρ)
  | .and φ ψ => .and (φ.rename ρ) (ψ.rename ρ)
  | .or φ ψ => .or (φ.rename ρ) (ψ.rename ρ)
  | .exSet φ => .exSet (φ.rename (Fin.cons 0 (fun i ↦ (ρ i).succ)))

@[simp]
theorem MSO1Formula.rank_rename {p p' : ℕ} (ρ : Fin p → Fin p') (φ : MSO1Formula p) :
    (φ.rename ρ).rank = φ.rank := by
  induction φ generalizing p' with
  | subset _ _ | hasEdge _ _ | bot | top => rfl
  | not _ ih => exact ih ρ
  | and _ _ ih1 ih2 => simp [rename, rank, ih1, ih2]
  | or _ _ ih1 ih2 => simp [rename, rank, ih1, ih2]
  | exSet _ ih => simp [rename, rank, ih]

theorem MSO1Formula.eval_rename {V : Type u} (Adj : V → V → Prop) {p p' : ℕ}
    (ρ : Fin p → Fin p') (φ : MSO1Formula p) (env : Fin p' → V → Bool) :
    (φ.rename ρ).eval Adj env ↔ φ.eval Adj (env ∘ ρ) := by
  induction φ generalizing p' with
  | subset _ _ | hasEdge _ _ | bot | top => simp [rename, eval]
  | not _ ih => exact not_congr (ih ρ env)
  | and _ _ ih1 ih2 => exact and_congr (ih1 ρ env) (ih2 ρ env)
  | or _ _ ih1 ih2 => exact or_congr (ih1 ρ env) (ih2 ρ env)
  | exSet φ ih =>
    simp only [rename, eval, ih]
    refine exists_congr fun S ↦ ?_
    have hcomp : Fin.cons S env ∘ Fin.cons 0 (fun i ↦ (ρ i).succ) = Fin.cons S (env ∘ ρ) := by
      funext j; cases j using Fin.cases <;> rfl
    rw [hcomp]

/-- `MSO1` formula asserting that set `i` is empty. -/
def MSO1Formula.isEmpty {p : ℕ} (i : Fin p) : MSO1Formula p :=
  .not (.exSet (.not (.subset i.succ 0)))

/-- `MSO1` formula asserting that set `i` is a singleton. -/
def MSO1Formula.isSingleton {p : ℕ} (i : Fin p) : MSO1Formula p :=
  .and (.not (.isEmpty i))
    (.not (.exSet (.and (.subset 0 i.succ)
      (.and (.not (.isEmpty 0)) (.not (.subset i.succ 0))))))

theorem MSO1Formula.eval_isEmpty {V : Type u} (Adj : V → V → Prop) {p : ℕ} (i : Fin p)
    (env : Fin p → V → Bool) :
    (MSO1Formula.isEmpty i).eval Adj env ↔ ∀ x : V, env i x = false := by
  simp only [isEmpty, eval, not_exists, not_not, Fin.cons_succ, Fin.cons_zero]
  constructor
  · intro h x
    have := h (fun _ ↦ false) x
    cases hx : env i x
    · rfl
    · simp [hx] at this
  · intro h S x hx; rw [h x] at hx; cases hx

theorem MSO1Formula.eval_isSingleton {V : Type u} (Adj : V → V → Prop) {p : ℕ} (i : Fin p)
    (env : Fin p → V → Bool) :
    (MSO1Formula.isSingleton i).eval Adj env ↔ ∃ x : V, ∀ y : V, env i y = true ↔ y = x := by
  classical
  simp only [isSingleton, eval, eval_isEmpty, not_forall, not_exists, not_and, not_not,
    Fin.cons_succ, Fin.cons_zero]
  constructor
  · rintro ⟨⟨x, hx⟩, hall⟩
    have hxt : env i x = true := by cases h : env i x <;> simp_all
    refine ⟨x, fun y ↦ ⟨fun hyt ↦ ?_, fun hyx ↦ hyx ▸ hxt⟩⟩
    by_contra hyx
    have hsub := hall (fun z ↦ decide (z = x)) (fun z hz ↦ by
      simp only [decide_eq_true_eq] at hz; subst hz; exact hxt) ⟨x, by simp⟩
    exact hyx (by simpa using hsub y hyt)
  · rintro ⟨x, hx⟩
    refine ⟨⟨x, by simp [(hx x).2 rfl]⟩, fun S hS ⟨y, hy⟩ z hz ↦ ?_⟩
    have hzx : z = x := (hx z).1 hz
    have hy' : S y = true := by cases h : S y <;> simp_all
    have hyx : y = x := (hx y).1 (hS y hy')
    subst hzx; subst hyx; exact hy'

private def renExV (nv ne nvs nes : ℕ) :
    Fin (nv + 1 + ne + nvs + nes) → Fin (nv + ne + nvs + nes + 1) := fun idx ↦
  Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ Fin.addCases
    (fun c ↦ Fin.cases (0 : Fin _) (fun c' ↦
      (Fin.castAdd nes (Fin.castAdd nvs (Fin.castAdd ne c'))).succ) c)
    (fun d ↦ (Fin.castAdd nes (Fin.castAdd nvs (Fin.natAdd nv d))).succ) b)
    (fun c ↦ (Fin.castAdd nes (Fin.natAdd (nv + ne) c)).succ) a)
    (fun d ↦ (Fin.natAdd (nv + ne + nvs) d).succ) idx

private def renExE (nv ne nvs nes : ℕ) :
    Fin (nv + (ne + 1) + nvs + nes) → Fin (nv + ne + nvs + nes + 1) := fun idx ↦
  Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ Fin.addCases
    (fun c ↦ (Fin.castAdd nes (Fin.castAdd nvs (Fin.castAdd ne c))).succ)
    (fun d ↦ Fin.cases (0 : Fin _) (fun d' ↦
      (Fin.castAdd nes (Fin.castAdd nvs (Fin.natAdd nv d'))).succ) d) b)
    (fun c ↦ (Fin.castAdd nes (Fin.natAdd (nv + ne) c)).succ) a)
    (fun d ↦ (Fin.natAdd (nv + ne + nvs) d).succ) idx

private def renExVS (nv ne nvs nes : ℕ) :
    Fin (nv + ne + (nvs + 1) + nes) → Fin (nv + ne + nvs + nes + 1) := fun idx ↦
  Fin.addCases (fun a ↦ Fin.addCases (fun b ↦
    (Fin.castAdd nes (Fin.castAdd nvs b)).succ)
    (fun c ↦ Fin.cases (0 : Fin _) (fun c' ↦
      (Fin.castAdd nes (Fin.natAdd (nv + ne) c')).succ) c) a)
    (fun d ↦ (Fin.natAdd (nv + ne + nvs) d).succ) idx

private def renExES (nv ne nvs nes : ℕ) :
    Fin (nv + ne + nvs + (nes + 1)) → Fin (nv + ne + nvs + nes + 1) := fun idx ↦
  Fin.addCases (fun a ↦ (Fin.castAdd nes a).succ)
    (fun d ↦ Fin.cases (0 : Fin _) (fun d' ↦
      (Fin.natAdd (nv + ne + nvs) d').succ) d) idx

/-- Translate an `MSO2` formula into an `MSO1` formula over functional digraphs. -/
def MSO2Formula.toMSO1 : {nv ne nvs nes : ℕ} → MSO2Formula nv ne nvs nes →
    MSO1Formula (nv + ne + nvs + nes)
  | nv, ne, nvs, nes, .eqV i j =>
    let idx (a : Fin nv) : Fin (nv + ne + nvs + nes) :=
      Fin.castAdd nes (Fin.castAdd nvs (Fin.castAdd ne a))
    .and (.subset (idx i) (idx j)) (.subset (idx j) (idx i))
  | nv, ne, nvs, nes, .eqE i j =>
    let idx (a : Fin ne) : Fin (nv + ne + nvs + nes) :=
      Fin.castAdd nes (Fin.castAdd nvs (Fin.natAdd nv a))
    .and (.subset (idx i) (idx j)) (.subset (idx j) (idx i))
  | nv, ne, nvs, nes, .memV i X =>
    .subset (Fin.castAdd nes (Fin.castAdd nvs (Fin.castAdd ne i)))
      (Fin.castAdd nes (Fin.natAdd (nv + ne) X))
  | nv, ne, nvs, nes, .memE i Y =>
    .subset (Fin.castAdd nes (Fin.castAdd nvs (Fin.natAdd nv i)))
      (Fin.natAdd (nv + ne + nvs) Y)
  | nv, ne, nvs, nes, .src e v =>
    let iv : Fin (nv + ne + nvs + nes) := Fin.castAdd nes (Fin.castAdd nvs (Fin.castAdd ne v))
    let ie : Fin (nv + ne + nvs + nes) := Fin.castAdd nes (Fin.castAdd nvs (Fin.natAdd nv e))
    .and (.subset ie iv) (.subset iv ie)
  | nv, ne, nvs, nes, .tgt e v =>
    let iv : Fin (nv + ne + nvs + nes) := Fin.castAdd nes (Fin.castAdd nvs (Fin.castAdd ne v))
    let ie : Fin (nv + ne + nvs + nes) := Fin.castAdd nes (Fin.castAdd nvs (Fin.natAdd nv e))
    .hasEdge ie iv
  | nv, ne, nvs, nes, .adj u v =>
    let iu : Fin (nv + ne + nvs + nes) := Fin.castAdd nes (Fin.castAdd nvs (Fin.castAdd ne u))
    let iv : Fin (nv + ne + nvs + nes) := Fin.castAdd nes (Fin.castAdd nvs (Fin.castAdd ne v))
    .hasEdge iu iv
  | _, _, _, _, .bot => .bot
  | _, _, _, _, .top => .top
  | _, _, _, _, .not φ => .not φ.toMSO1
  | _, _, _, _, .and φ ψ => .and φ.toMSO1 ψ.toMSO1
  | _, _, _, _, .or φ ψ => .or φ.toMSO1 ψ.toMSO1
  | nv, ne, nvs, nes, .exV φ =>
    .exSet (.and (.isSingleton 0) (φ.toMSO1.rename (renExV nv ne nvs nes)))
  | nv, ne, nvs, nes, .exE φ =>
    .exSet (.and (.isSingleton 0) (φ.toMSO1.rename (renExE nv ne nvs nes)))
  | nv, ne, nvs, nes, .exVS φ =>
    .exSet (φ.toMSO1.rename (renExVS nv ne nvs nes))
  | nv, ne, nvs, nes, .exES φ =>
    .exSet (φ.toMSO1.rename (renExES nv ne nvs nes))

/-- Combine vertex, edge, vertex-set, and edge-set environments on a functional digraph `D_f`
into a single `MSO1` set-variable environment. -/
def functionalEnv {V : Type u} [DecidableEq V] (f : V → V) {nv ne nvs nes : ℕ}
    (eV : Fin nv → V)
    (eE : Fin ne → {p : V × V // f p.1 = p.2})
    (eVS : Fin nvs → V → Bool)
    (eES : Fin nes → {p : V × V // f p.1 = p.2} → Bool) :
    Fin (nv + ne + nvs + nes) → V → Bool :=
  Fin.addCases
    (Fin.addCases
      (Fin.addCases
        (fun i x ↦ decide (x = eV i))
        (fun i x ↦ decide (x = (eE i).1.1)))
      eVS)
    (fun Y x ↦ eES Y ⟨(x, f x), rfl⟩)

/-- **Soundness of `MSO2`-to-`MSO1` translation on functional digraphs.** -/
theorem eval_toMSO1 {V : Type u} [DecidableEq V] (f : V → V) :
    ∀ {nv ne nvs nes : ℕ} (φ : MSO2Formula nv ne nvs nes)
      (eV : Fin nv → V)
      (eE : Fin ne → {p : V × V // f p.1 = p.2})
      (eVS : Fin nvs → V → Bool)
      (eES : Fin nes → {p : V × V // f p.1 = p.2} → Bool),
      φ.eval ⟨fun x y ↦ f x = y⟩ eV eE eVS eES ↔
        φ.toMSO1.eval (fun x y ↦ f x = y) (functionalEnv f eV eE eVS eES) := by
  intro nv ne nvs nes φ
  induction φ with
  | eqV i j =>
    intro eV eE eVS eES
    simp only [MSO2Formula.eval, MSO2Formula.toMSO1, MSO1Formula.eval, functionalEnv,
      Fin.addCases_left, decide_eq_true_eq]
    exact ⟨fun h ↦ by rw [h]; exact ⟨fun _ ↦ id, fun _ ↦ id⟩, fun ⟨h1, _⟩ ↦ h1 (eV i) rfl⟩
  | eqE i j =>
    intro eV eE eVS eES
    simp only [MSO2Formula.eval, MSO2Formula.toMSO1, MSO1Formula.eval, functionalEnv,
      Fin.addCases_left, Fin.addCases_right, decide_eq_true_eq]
    constructor
    · intro h; rw [h]; exact ⟨fun _ ↦ id, fun _ ↦ id⟩
    · rintro ⟨h1, _⟩
      have hfst : (eE i).1.1 = (eE j).1.1 := h1 _ rfl
      exact Subtype.ext (Prod.ext hfst (by rw [← (eE i).2, ← (eE j).2, hfst]))
  | memV i X =>
    intro eV eE eVS eES
    simp only [MSO2Formula.eval, MSO2Formula.toMSO1, MSO1Formula.eval, functionalEnv,
      Fin.addCases_left, Fin.addCases_right, decide_eq_true_eq]
    exact ⟨fun h x hx ↦ hx ▸ h, fun h ↦ h _ rfl⟩
  | memE i Y =>
    intro eV eE eVS eES
    simp only [MSO2Formula.eval, MSO2Formula.toMSO1, MSO1Formula.eval, functionalEnv,
      Fin.addCases_left, Fin.addCases_right, decide_eq_true_eq]
    have hpair : (⟨((eE i).1.1, f (eE i).1.1), rfl⟩ : {p : V × V // f p.1 = p.2}) = eE i :=
      Subtype.ext (Prod.ext rfl (eE i).2)
    exact ⟨fun h x hx ↦ by subst hx; simpa [hpair] using h, fun h ↦ by simpa [hpair] using h _ rfl⟩
  | src e v =>
    intro eV eE eVS eES
    simp only [MSO2Formula.eval, MSO2Formula.toMSO1, MSO1Formula.eval, functionalEnv,
      Fin.addCases_left, Fin.addCases_right, decide_eq_true_eq]
    exact ⟨fun h ↦ by rw [h]; exact ⟨fun _ ↦ id, fun _ ↦ id⟩, fun ⟨h1, _⟩ ↦ h1 _ rfl⟩
  | tgt e v =>
    intro eV eE eVS eES
    simp only [MSO2Formula.eval, MSO2Formula.toMSO1, MSO1Formula.eval, functionalEnv,
      Fin.addCases_left, Fin.addCases_right, decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨(eE e).1.1, eV v, rfl, rfl, by rw [(eE e).2, h]⟩,
      fun ⟨_, _, h1, h2, h3⟩ ↦ by rw [← (eE e).2, ← h1, ← h2, h3]⟩
  | adj u v =>
    intro eV eE eVS eES
    simp only [MSO2Formula.eval, MSO2Formula.toMSO1, MSO1Formula.eval, functionalEnv,
      Fin.addCases_left, decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨eV u, eV v, rfl, rfl, h⟩, fun ⟨_, _, h1, h2, h3⟩ ↦ h1 ▸ h2 ▸ h3⟩
  | bot => intros; exact Iff.rfl
  | top => intros; exact Iff.rfl
  | not _ ih => intro eV eE eVS eES; exact not_congr (ih eV eE eVS eES)
  | and _ _ ih1 ih2 => intro eV eE eVS eES; exact and_congr (ih1 eV eE eVS eES) (ih2 eV eE eVS eES)
  | or _ _ ih1 ih2 => intro eV eE eVS eES; exact or_congr (ih1 eV eE eVS eES) (ih2 eV eE eVS eES)
  | exV φ ih =>
    intro eV eE eVS eES
    simp only [MSO2Formula.eval, MSO2Formula.toMSO1, MSO1Formula.eval,
      MSO1Formula.eval_isSingleton, MSO1Formula.eval_rename, Fin.cons_zero]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨fun y ↦ decide (y = x), ⟨x, fun y ↦ decide_eq_true_iff⟩, ?_⟩
      have henv : Fin.cons (fun y ↦ decide (y = x)) (functionalEnv f eV eE eVS eES) ∘
            renExV _ _ _ _ =
          functionalEnv f (Fin.cons x eV) eE eVS eES := by
        funext idx y
        induction idx using Fin.addCases with
        | left a =>
          induction a using Fin.addCases with
          | left b =>
            induction b using Fin.addCases with
            | left c => cases c using Fin.cases <;> simp [functionalEnv, renExV]
            | right d => simp [functionalEnv, renExV]
          | right c => simp [functionalEnv, renExV]
        | right d => simp [functionalEnv, renExV]
      rw [henv]
      exact (ih (Fin.cons x eV) eE eVS eES).1 hx
    · rintro ⟨S, ⟨x, hS⟩, hφ⟩
      refine ⟨x, (ih (Fin.cons x eV) eE eVS eES).2 ?_⟩
      have hS' : ∀ y, S y = decide (y = x) := fun y ↦ by
        cases hy : S y
        · simp only [Bool.false_eq, decide_eq_false_iff_not]
          intro h; exact absurd ((hS y).2 h) (by simp [hy])
        · exact ((decide_eq_true_iff).2 ((hS y).1 hy)).symm
      have henv : Fin.cons S (functionalEnv f eV eE eVS eES) ∘ renExV _ _ _ _ =
          functionalEnv f (Fin.cons x eV) eE eVS eES := by
        funext idx y
        induction idx using Fin.addCases with
        | left a =>
          induction a using Fin.addCases with
          | left b =>
            induction b using Fin.addCases with
            | left c =>
              cases c using Fin.cases with
              | zero => simp [functionalEnv, renExV, hS' y]
              | succ c' => simp [functionalEnv, renExV]
            | right d => simp [functionalEnv, renExV]
          | right c => simp [functionalEnv, renExV]
        | right d => simp [functionalEnv, renExV]
      rwa [← henv]
  | exE φ ih =>
    intro eV eE eVS eES
    simp only [MSO2Formula.eval, MSO2Formula.toMSO1, MSO1Formula.eval,
      MSO1Formula.eval_isSingleton, MSO1Formula.eval_rename, Fin.cons_zero]
    constructor
    · rintro ⟨e, he⟩
      refine ⟨fun y ↦ decide (y = e.1.1), ⟨e.1.1, fun y ↦ decide_eq_true_iff⟩, ?_⟩
      have henv : Fin.cons (fun y ↦ decide (y = e.1.1)) (functionalEnv f eV eE eVS eES) ∘
            renExE _ _ _ _ =
          functionalEnv f eV (Fin.cons e eE) eVS eES := by
        funext idx y
        induction idx using Fin.addCases with
        | left a =>
          induction a using Fin.addCases with
          | left b =>
            induction b using Fin.addCases with
            | left c => simp [functionalEnv, renExE]
            | right d => cases d using Fin.cases <;> simp [functionalEnv, renExE]
          | right c => simp [functionalEnv, renExE]
        | right d => simp [functionalEnv, renExE]
      rw [henv]
      exact (ih eV (Fin.cons e eE) eVS eES).1 he
    · rintro ⟨S, ⟨x, hS⟩, hφ⟩
      let e : {p : V × V // f p.1 = p.2} := ⟨(x, f x), rfl⟩
      refine ⟨e, (ih eV (Fin.cons e eE) eVS eES).2 ?_⟩
      have hS' : ∀ y, S y = decide (y = x) := fun y ↦ by
        cases hy : S y
        · simp only [Bool.false_eq, decide_eq_false_iff_not]
          intro h; exact absurd ((hS y).2 h) (by simp [hy])
        · exact ((decide_eq_true_iff).2 ((hS y).1 hy)).symm
      have henv : Fin.cons S (functionalEnv f eV eE eVS eES) ∘ renExE _ _ _ _ =
          functionalEnv f eV (Fin.cons e eE) eVS eES := by
        funext idx y
        induction idx using Fin.addCases with
        | left a =>
          induction a using Fin.addCases with
          | left b =>
            induction b using Fin.addCases with
            | left c => simp [functionalEnv, renExE]
            | right d =>
              cases d using Fin.cases with
              | zero => simp [functionalEnv, renExE, hS' y, e]
              | succ d' => simp [functionalEnv, renExE]
          | right c => simp [functionalEnv, renExE]
        | right d => simp [functionalEnv, renExE]
      rwa [← henv]
  | exVS φ ih =>
    intro eV eE eVS eES
    simp only [MSO2Formula.eval, MSO2Formula.toMSO1, MSO1Formula.eval, MSO1Formula.eval_rename]
    refine exists_congr fun X ↦ ?_
    have henv : Fin.cons X (functionalEnv f eV eE eVS eES) ∘ renExVS _ _ _ _ =
        functionalEnv f eV eE (Fin.cons X eVS) eES := by
      funext idx y
      induction idx using Fin.addCases with
      | left a =>
        induction a using Fin.addCases with
        | left b => simp [functionalEnv, renExVS]
        | right c => cases c using Fin.cases <;> simp [functionalEnv, renExVS]
      | right d => simp [functionalEnv, renExVS]
    rw [henv]
    exact ih eV eE (Fin.cons X eVS) eES
  | exES φ ih =>
    intro eV eE eVS eES
    simp only [MSO2Formula.eval, MSO2Formula.toMSO1, MSO1Formula.eval, MSO1Formula.eval_rename]
    constructor
    · rintro ⟨Y, hY⟩
      refine ⟨fun x ↦ Y ⟨(x, f x), rfl⟩, ?_⟩
      have henv : Fin.cons (fun x ↦ Y ⟨(x, f x), rfl⟩) (functionalEnv f eV eE eVS eES) ∘
            renExES _ _ _ _ =
          functionalEnv f eV eE eVS (Fin.cons Y eES) := by
        funext idx y
        induction idx using Fin.addCases with
        | left a => simp [functionalEnv, renExES]
        | right d => cases d using Fin.cases <;> simp [functionalEnv, renExES]
      rw [henv]
      exact (ih eV eE eVS (Fin.cons Y eES)).1 hY
    · rintro ⟨S, hS⟩
      let Y : {p : V × V // f p.1 = p.2} → Bool := fun p ↦ S p.1.1
      refine ⟨Y, (ih eV eE eVS (Fin.cons Y eES)).2 ?_⟩
      have henv : Fin.cons S (functionalEnv f eV eE eVS eES) ∘ renExES _ _ _ _ =
          functionalEnv f eV eE eVS (Fin.cons Y eES) := by
        funext idx y
        induction idx using Fin.addCases with
        | left a => simp [functionalEnv, renExES]
        | right d => cases d using Fin.cases <;> simp [functionalEnv, renExES, Y]
      rwa [← henv]

end PaperLib.FunctionalMSO
