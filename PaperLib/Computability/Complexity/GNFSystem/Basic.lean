/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.BitChunkList
public import PaperLib.Computability.Complexity.HereditaryList
public import Mathlib.ModelTheory.Semantics

/-!
# GNF-Systems, Partial Function Extensions, and Strict Term Semantics

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module formalizes
the foundational syntactic and semantic machinery for Gandy-type normal-form (GNF) recursive term
systems over the hereditary finite list superstructure `Computability.HWList M`, including
signature extension by unary recursive symbols, partial function extension ordering, GNF
normal-form variable separation, strict propagation of the distinguished false atom, and linear
encoding bounds on subnode count, rank, and arity.

## Main definitions

Inside `namespace PaperLib.Computability`:

- **Signature extension and recursive structures**: `unaryFunLang`, `withUnaryFuns`, `baseSym`,
  `recSym`, `recStructure`, `rawEvalTerm`.
- **Partial function extension ordering**: `partialExtends`, `tupleExtends`.
- **GNF term syntax, reduced decomposition, and strict semantics**: `HasShallowRecCalls`, `xVars`,
  `recPairs`, `IsGNFTerm`, `toXYTerm`, `xVarIndices`, `yVarIndices`, `recCallTarget`,
  `strictEvalTerm`.
- **Bit encodings**: `encodeFinBits`, `encodeRecCallList`, `encodeHWList`.

## Main results

Inside `namespace PaperLib.Computability`:

- **Recursive structure & extension order**: `recStructure_funMap_base`, `recStructure_funMap_rec`,
  `partialExtends_refl`, `partialExtends_trans`, `partialExtends_antisymm`, `tupleExtends_refl`,
  `tupleExtends_trans`, `tupleExtends_antisymm`.
- **GNF variable separation & strict evaluation**: `xVarIndices_eq_xVars`,
  `mem_yVarIndices_iff_exists_recPairs`, `disjoint_xVarIndices_yVarIndices`,
  `mem_recPairs_of_recCallTarget`, `recCallTarget_eq_some_iff`, `isSome_recCallTarget_iff`,
  `realize_toXYTerm`, `strictEvalTerm_congr`, `strictEvalTerm_of_yVarIndices_empty`.
- **Encoding injectivity & linear bounds**: `length_encodeFinBits`, `encodeFinBits_injective`,
  `encodeRecCallList_injective`, `length_encodeHWList`, `subnodeCount_le_length_of_polyHW`,
  `rank_le_length_of_polyHW`, `arity_le_length_of_polyHW`.

## Implementation notes

All public declarations live under `namespace PaperLib.Computability` inside a plain
`public section`. All proofs rely exclusively on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## References

- R. O. Gandy, *Inductive Definitions*, in *Generalized Recursion Theory*, Studies in Logic and
  the Foundations of Mathematics 79, Elsevier, 1974, pp. 265--299,
  doi:10.1016/S0049-237X(08)70591-3.
- S. S. Goncharov and D. I. Sviridenko, *$\Sigma$-programming*, American Mathematical Society
  Translations: Series 2, vol. 142, 1989, pp. 101--121, doi:10.1090/trans2/142/10.
- Yu. L. Ershov, *Definability and Computability*, Consultants Bureau, New York, 1996.
- Yu. L. Ershov, *Chapter 5: $\Sigma$-Definability of algebraic structures*, in *Handbook of
  Recursive Mathematics*, Studies in Logic and the Foundations of Mathematics, Elsevier, 1998,
  doi:10.1016/S0049-237X(98)80006-2.
- S. S. Goncharov, *Conditional terms in semantic programming*, Siberian Mathematical Journal 58
  (2017), doi:10.1134/S0037446617050068.
- S. S. Goncharov and D. I. Sviridenko, *Recursive terms in semantic programming*, Siberian
  Mathematical Journal 59 (2018), doi:10.1134/S0037446618060058.
- S. Goncharov and A. Nechesov, *Polynomial analogue of Gandy's fixed point theorem*, Mathematics 9
  (2021), no. 17, 2102, doi:10.3390/math9172102.

## Tags

GNF term system, semantic programming, hereditary finite lists, strict semantics, partial
extension order
-/

public section

universe u v

open Computability FirstOrder FirstOrder.Language

namespace PaperLib.Computability

/-! ### Section 1: Signature Extension and Recursive Function Structures -/

/-- Purely unary-function first-order language with `n` distinguished unary symbols `Fin n`. -/
abbrev unaryFunLang (n : ℕ) : FirstOrder.Language.{0, 0} where
  Functions := fun
    | 1 => Fin n
    | _ => Empty
  Relations := fun _ ↦ Empty

/-- Extension of a base signature `L₀` by `n` unary recursive function symbols `Fin n`. -/
abbrev withUnaryFuns (L₀ : FirstOrder.Language.{u, v}) (n : ℕ) :
    FirstOrder.Language.{u, v} :=
  L₀.sum (unaryFunLang n)

/-- Embeds a base function symbol `f : L₀.Functions l` into `withUnaryFuns L₀ n`. -/
abbrev baseSym {L₀ : FirstOrder.Language.{u, v}} {n l : ℕ}
    (f : L₀.Functions l) : (withUnaryFuns L₀ n).Functions l :=
  Sum.inl f

/-- The `j`-th unary recursive function symbol in `withUnaryFuns L₀ n`. -/
abbrev recSym {L₀ : FirstOrder.Language.{u, v}} {n : ℕ}
    (j : Fin n) : (withUnaryFuns L₀ n).Functions 1 :=
  Sum.inr j

/-- Expands a base `L₀`-structure on `HWList M` by interpreting the `n` recursive unary symbols
`recSym j` via `g j`. Kept as an explicit definition rather than a global instance. -/
@[instance_reducible]
def recStructure {M : Type*} (L₀ : FirstOrder.Language.{u, v}) [L₀.Structure (HWList M)]
    {n : ℕ} (g : Fin n → HWList M → HWList M) :
    (withUnaryFuns L₀ n).Structure (HWList M) where
  funMap {l} f xs :=
    match l, f with
    | _, Sum.inl f₀ => Structure.funMap f₀ xs
    | 1, Sum.inr j => g j (xs 0)
    | 0, Sum.inr e => Empty.elim e
    | _ + 2, Sum.inr e => Empty.elim e
  RelMap {_} r xs :=
    match r with
    | Sum.inl r₀ => Structure.RelMap r₀ xs
    | Sum.inr e => Empty.elim e

/-- Evaluating a base symbol `baseSym f₀` in `recStructure L₀ g` agrees with `L₀`. -/
lemma recStructure_funMap_base {M : Type*} (L₀ : FirstOrder.Language.{u, v})
    [L₀.Structure (HWList M)] {n l : ℕ} (g : Fin n → HWList M → HWList M)
    (f₀ : L₀.Functions l) (xs : Fin l → HWList M) :
    @Structure.funMap (withUnaryFuns L₀ n) (HWList M) (recStructure L₀ g) l (baseSym f₀) xs =
      Structure.funMap f₀ xs := by
  rfl

/-- Evaluating a recursive unary symbol `recSym j` in `recStructure L₀ g` applies `g j`. -/
lemma recStructure_funMap_rec {M : Type*} (L₀ : FirstOrder.Language.{u, v})
    [L₀.Structure (HWList M)] {n : ℕ} (g : Fin n → HWList M → HWList M)
    (j : Fin n) (xs : Fin 1 → HWList M) :
    @Structure.funMap (withUnaryFuns L₀ n) (HWList M) (recStructure L₀ g) 1 (recSym j) xs =
      g j (xs 0) := by
  rfl

/-- Uninterpreted (non-strict) term evaluation of `t : (withUnaryFuns L₀ n).Term (Fin k)` under
the structure `recStructure L₀ g`. -/
def rawEvalTerm {M : Type*} (L₀ : FirstOrder.Language.{u, v}) [L₀.Structure (HWList M)]
    {n k : ℕ} (g : Fin n → HWList M → HWList M)
    (t : (withUnaryFuns L₀ n).Term (Fin k)) (ws : Fin k → HWList M) : HWList M :=
  @Term.realize (withUnaryFuns L₀ n) (HWList M) (recStructure L₀ g) (Fin k) ws t

/-- Definitional unfolding of `rawEvalTerm`. -/
lemma rawEvalTerm_def {M : Type*} (L₀ : FirstOrder.Language.{u, v}) [L₀.Structure (HWList M)]
    {n k : ℕ} (g : Fin n → HWList M → HWList M)
    (t : (withUnaryFuns L₀ n).Term (Fin k)) (ws : Fin k → HWList M) :
    rawEvalTerm L₀ g t ws =
      @Term.realize (withUnaryFuns L₀ n) (HWList M) (recStructure L₀ g) (Fin k) ws t := by
  rfl

/-! ### Section 2: Partial Extension Ordering `f ⊆ g` -/

/-- Partial-function extension ordering `f ⊆ g` relative to the distinguished false atom
`.atom falseAtom`: whenever `f w ≠ .atom falseAtom`, `g w = f w`. -/
def partialExtends {M : Type*} (falseAtom : M) (f g : HWList M → HWList M) : Prop :=
  ∀ w : HWList M, f w ≠ .atom falseAtom → g w = f w

/-- Definitional unfolding of `partialExtends`. -/
lemma partialExtends_def {M : Type*} (falseAtom : M) (f g : HWList M → HWList M) :
    partialExtends falseAtom f g = (∀ w : HWList M, f w ≠ .atom falseAtom → g w = f w) := by
  rfl

/-- Equivalence characterization of `partialExtends`. -/
@[grind =] lemma partialExtends_iff {M : Type*} (falseAtom : M)
    (f g : HWList M → HWList M) :
    partialExtends falseAtom f g ↔ ∀ w : HWList M, f w ≠ .atom falseAtom → g w = f w :=
  Iff.rfl

/-- Reflexivity of `partialExtends`. -/
theorem partialExtends_refl {M : Type*} (falseAtom : M) (f : HWList M → HWList M) :
    partialExtends falseAtom f f :=
  fun _ _ ↦ rfl

/-- Transitivity of `partialExtends`. -/
theorem partialExtends_trans {M : Type*} (falseAtom : M) {f g h : HWList M → HWList M}
    (hfg : partialExtends falseAtom f g) (hgh : partialExtends falseAtom g h) :
    partialExtends falseAtom f h := by
  intro w hw
  have hgw := hfg w hw
  rw [hgh w (by rw [hgw]; exact hw), hgw]

/-- Antisymmetry of `partialExtends`. -/
theorem partialExtends_antisymm {M : Type*} (falseAtom : M) {f g : HWList M → HWList M}
    (hfg : partialExtends falseAtom f g) (hgf : partialExtends falseAtom g f) : f = g := by
  funext w
  by_cases hf : f w = .atom falseAtom
  · by_cases hg : g w = .atom falseAtom
    · rw [hf, hg]
    · exact hgf w hg
  · exact (hfg w hf).symm

/-- Pointwise extension ordering on `n`-tuples of functions `Fin n → HWList M → HWList M`. -/
def tupleExtends {M : Type*} (falseAtom : M) {n : ℕ}
    (f g : Fin n → HWList M → HWList M) : Prop :=
  ∀ i : Fin n, partialExtends falseAtom (f i) (g i)

/-- Definitional unfolding of `tupleExtends`. -/
lemma tupleExtends_def {M : Type*} (falseAtom : M) {n : ℕ}
    (f g : Fin n → HWList M → HWList M) :
    tupleExtends falseAtom f g = (∀ i : Fin n, partialExtends falseAtom (f i) (g i)) := by
  rfl

/-- Equivalence characterization of `tupleExtends`. -/
@[grind =] lemma tupleExtends_iff {M : Type*} (falseAtom : M) {n : ℕ}
    (f g : Fin n → HWList M → HWList M) :
    tupleExtends falseAtom f g ↔ ∀ i : Fin n, partialExtends falseAtom (f i) (g i) :=
  Iff.rfl

/-- Reflexivity of `tupleExtends`. -/
theorem tupleExtends_refl {M : Type*} (falseAtom : M) {n : ℕ}
    (f : Fin n → HWList M → HWList M) : tupleExtends falseAtom f f :=
  fun i ↦ partialExtends_refl falseAtom (f i)

/-- Transitivity of `tupleExtends`. -/
theorem tupleExtends_trans {M : Type*} (falseAtom : M) {n : ℕ}
    {f g h : Fin n → HWList M → HWList M}
    (hfg : tupleExtends falseAtom f g) (hgh : tupleExtends falseAtom g h) :
    tupleExtends falseAtom f h :=
  fun i ↦ partialExtends_trans falseAtom (hfg i) (hgh i)

/-- Antisymmetry of `tupleExtends`. -/
theorem tupleExtends_antisymm {M : Type*} (falseAtom : M) {n : ℕ}
    {f g : Fin n → HWList M → HWList M}
    (hfg : tupleExtends falseAtom f g) (hgf : tupleExtends falseAtom g f) : f = g :=
  funext fun i ↦ partialExtends_antisymm falseAtom (hfg i) (hgf i)

/-! ### Section 3: GNF Term Syntax, Reduced Term `t^y(x, y)`, and Strict Evaluation -/

/-- GNF Condition 1: every occurrence of a recursive unary symbol `recSym j` in `t` is directly
applied to a variable `.var i`. -/
def HasShallowRecCalls {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ} :
    (withUnaryFuns L₀ n).Term (Fin k) → Prop
  | .var _ => True
  | @Term.func _ _ _ (Sum.inl _) ts => ∀ r, HasShallowRecCalls (ts r)
  | @Term.func _ _ 1 (Sum.inr _) ts => ∃ i : Fin k, ts 0 = .var i
  | @Term.func _ _ 0 (Sum.inr e) _ => Empty.elim e
  | @Term.func _ _ (_ + 2) (Sum.inr e) _ => Empty.elim e

/-- Simplification of `HasShallowRecCalls` on a variable term. -/
@[simp, grind =] lemma hasShallowRecCalls_var {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    (i : Fin k) : HasShallowRecCalls (L₀ := L₀) (n := n) (.var i) ↔ True := by
  rfl

/-- Simplification of `HasShallowRecCalls` on a base function symbol application. -/
@[simp, grind =] lemma hasShallowRecCalls_base {L₀ : FirstOrder.Language.{u, v}} {n k l : ℕ}
    (f : L₀.Functions l) (ts : Fin l → (withUnaryFuns L₀ n).Term (Fin k)) :
    HasShallowRecCalls (.func (baseSym f) ts) ↔ ∀ r, HasShallowRecCalls (ts r) := by
  rfl

/-- Simplification of `HasShallowRecCalls` on a recursive unary function symbol application. -/
@[simp, grind =] lemma hasShallowRecCalls_rec {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    (j : Fin n) (ts : Fin 1 → (withUnaryFuns L₀ n).Term (Fin k)) :
    HasShallowRecCalls (.func (recSym j) ts) ↔ ∃ i : Fin k, ts 0 = .var i := by
  rfl

/-- Set of variable indices occurring outside recursive calls `recSym j (var i)` in `t`. -/
def xVars {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ} :
    (withUnaryFuns L₀ n).Term (Fin k) → Finset (Fin k)
  | .var i => {i}
  | @Term.func _ _ l (Sum.inl _) ts => Finset.univ.biUnion fun r : Fin l ↦ xVars (ts r)
  | @Term.func _ _ 1 (Sum.inr _) ts =>
    let fallback := xVars (ts 0)
    match ts 0 with
    | .var _ => ∅
    | _ => fallback
  | @Term.func _ _ 0 (Sum.inr e) _ => Empty.elim e
  | @Term.func _ _ (_ + 2) (Sum.inr e) _ => Empty.elim e

/-- Simplification of `xVars` on a variable term. -/
@[simp, grind =] lemma xVars_var {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ} (i : Fin k) :
    xVars (L₀ := L₀) (n := n) (.var i) = {i} := by
  rfl

/-- Simplification of `xVars` on a base function symbol application. -/
@[simp, grind =] lemma xVars_base {L₀ : FirstOrder.Language.{u, v}} {n k l : ℕ}
    (f : L₀.Functions l) (ts : Fin l → (withUnaryFuns L₀ n).Term (Fin k)) :
    xVars (.func (baseSym f) ts) = Finset.univ.biUnion fun r : Fin l ↦ xVars (ts r) := by
  rfl

/-- Simplification of `xVars` on a shallow recursive call `recSym j (.var i)`. -/
@[simp, grind =] lemma xVars_rec_var {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    (j : Fin n) (i : Fin k) :
    xVars (.func (recSym (L₀ := L₀) j) ![Term.var i]) = ∅ := by
  rfl

/-- Set of pairs `(i, j)` for which `recSym j (var i)` occurs in `t`. -/
def recPairs {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ} :
    (withUnaryFuns L₀ n).Term (Fin k) → Finset (Fin k × Fin n)
  | .var _ => ∅
  | @Term.func _ _ l (Sum.inl _) ts => Finset.univ.biUnion fun r : Fin l ↦ recPairs (ts r)
  | @Term.func _ _ 1 (Sum.inr j) ts =>
    let fallback := recPairs (ts 0)
    match ts 0 with
    | .var i => {(i, j)}
    | _ => fallback
  | @Term.func _ _ 0 (Sum.inr e) _ => Empty.elim e
  | @Term.func _ _ (_ + 2) (Sum.inr e) _ => Empty.elim e

/-- Simplification of `recPairs` on a variable term. -/
@[simp, grind =] lemma recPairs_var {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ} (i : Fin k) :
    recPairs (L₀ := L₀) (n := n) (.var i) = ∅ := by
  rfl

/-- Simplification of `recPairs` on a base function symbol application. -/
@[simp, grind =] lemma recPairs_base {L₀ : FirstOrder.Language.{u, v}} {n k l : ℕ}
    (f : L₀.Functions l) (ts : Fin l → (withUnaryFuns L₀ n).Term (Fin k)) :
    recPairs (.func (baseSym f) ts) = Finset.univ.biUnion fun r : Fin l ↦ recPairs (ts r) := by
  rfl

/-- Simplification of `recPairs` on a shallow recursive call `recSym j (.var i)`. -/
@[simp, grind =] lemma recPairs_rec_var {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    (j : Fin n) (i : Fin k) :
    recPairs (.func (recSym (L₀ := L₀) j) ![Term.var i]) = {(i, j)} := by
  rfl

/-- Combined GNF Conditions 1--3 on a term `t : (withUnaryFuns L₀ n).Term (Fin k)`:
(1) every recursive symbol `recSym j` is applied only to a variable `.var i`;
(2) no variable `x_i` appears under two distinct recursive symbols `recSym j₁` and `recSym j₂`;
(3) no variable index `i` occurs both free outside recursive calls (`xVars`) and inside a
recursive call (`recPairs`). -/
def IsGNFTerm {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    (t : (withUnaryFuns L₀ n).Term (Fin k)) : Prop :=
  HasShallowRecCalls t ∧
  (∀ i j₁ j₂, (i, j₁) ∈ recPairs t → (i, j₂) ∈ recPairs t → j₁ = j₂) ∧
  (∀ i j, (i, j) ∈ recPairs t → i ∉ xVars t)

/-- Definitional unfolding of `IsGNFTerm`. -/
lemma isGNFTerm_def {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    (t : (withUnaryFuns L₀ n).Term (Fin k)) :
    IsGNFTerm t =
      (HasShallowRecCalls t ∧
      (∀ i j₁ j₂, (i, j₁) ∈ recPairs t → (i, j₂) ∈ recPairs t → j₁ = j₂) ∧
      (∀ i j, (i, j) ∈ recPairs t → i ∉ xVars t)) := by
  rfl

/-- Reduced base-language term `t^{\overline{y}}(\overline{x}, \overline{y})` obtained by
replacing every occurrence `recSym j (var i)` in `t` with variable `Sum.inr i` (`y_i`) and every
remaining variable `var i` with `Sum.inl i` (`x_i`). -/
def toXYTerm {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ} :
    (withUnaryFuns L₀ n).Term (Fin k) → L₀.Term (Fin k ⊕ Fin k)
  | .var i => .var (.inl i)
  | @Term.func _ _ _ (Sum.inl f) ts => .func f fun r ↦ toXYTerm (ts r)
  | @Term.func _ _ 1 (Sum.inr _) ts =>
    let fallback := toXYTerm (ts 0)
    match ts 0 with
    | .var i => .var (.inr i)
    | _ => fallback
  | @Term.func _ _ 0 (Sum.inr e) _ => Empty.elim e
  | @Term.func _ _ (_ + 2) (Sum.inr e) _ => Empty.elim e

/-- Simplification of `toXYTerm` on a variable term. -/
@[simp, grind =] lemma toXYTerm_var {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ} (i : Fin k) :
    toXYTerm (L₀ := L₀) (n := n) (.var i) = .var (.inl i) := by
  rfl

/-- Simplification of `toXYTerm` on a base function symbol application. -/
@[simp, grind =] lemma toXYTerm_base {L₀ : FirstOrder.Language.{u, v}} {n k l : ℕ}
    (f : L₀.Functions l) (ts : Fin l → (withUnaryFuns L₀ n).Term (Fin k)) :
    toXYTerm (.func (baseSym f) ts) = .func f fun r ↦ toXYTerm (ts r) := by
  rfl

/-- Simplification of `toXYTerm` on a shallow recursive call `recSym j (.var i)`. -/
@[simp, grind =] lemma toXYTerm_rec_var {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    (j : Fin n) (i : Fin k) :
    toXYTerm (.func (recSym (L₀ := L₀) j) ![Term.var i]) = .var (.inr i) := by
  rfl

/-- Set `V_x(t^{\overline{y}})` of `x`-variable indices occurring in `toXYTerm t`. -/
noncomputable def xVarIndices {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    (t : (withUnaryFuns L₀ n).Term (Fin k)) : Finset (Fin k) :=
  (toXYTerm t).varFinset.preimage Sum.inl Sum.inl_injective.injOn

/-- Set `V_y(t^{\overline{y}})` of `y`-variable indices occurring in `toXYTerm t`. -/
noncomputable def yVarIndices {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    (t : (withUnaryFuns L₀ n).Term (Fin k)) : Finset (Fin k) :=
  (toXYTerm t).varFinset.preimage Sum.inr Sum.inr_injective.injOn

/-- Characterization of `xVarIndices` via `(toXYTerm t).varFinset`. -/
@[simp, grind =] lemma mem_xVarIndices {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    (t : (withUnaryFuns L₀ n).Term (Fin k)) (i : Fin k) :
    i ∈ xVarIndices t ↔ Sum.inl i ∈ (toXYTerm t).varFinset := by
  simp [xVarIndices]

/-- Characterization of `yVarIndices` via `(toXYTerm t).varFinset`. -/
@[simp, grind =] lemma mem_yVarIndices {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    (t : (withUnaryFuns L₀ n).Term (Fin k)) (i : Fin k) :
    i ∈ yVarIndices t ↔ Sum.inr i ∈ (toXYTerm t).varFinset := by
  simp [yVarIndices]

/-- On any term satisfying `HasShallowRecCalls t`, `xVarIndices t = xVars t`. -/
theorem xVarIndices_eq_xVars {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    {t : (withUnaryFuns L₀ n).Term (Fin k)} (ht : HasShallowRecCalls t) :
    xVarIndices t = xVars t := by
  ext i
  rw [mem_xVarIndices]
  induction t with
  | var a => simp [Sum.inl.injEq]
  | @func l f ts ih =>
    cases f with
    | inl f₀ =>
      change Sum.inl i ∈ (toXYTerm (.func (baseSym f₀) ts)).varFinset ↔
        i ∈ xVars (.func (baseSym f₀) ts)
      simp only [toXYTerm_base, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ,
        true_and, xVars_base]
      exact exists_congr fun r ↦ ih r (ht r)
    | inr f₁ =>
      cases l with
      | zero => exact Empty.elim f₁
      | succ l =>
        cases l with
        | zero =>
          rcases ht with ⟨a, ha⟩
          change Sum.inl i ∈ (toXYTerm (.func (recSym f₁) ts)).varFinset ↔
            i ∈ xVars (.func (recSym f₁) ts)
          have h1 : toXYTerm (.func (recSym f₁) ts) = .var (.inr a) := by
            dsimp only [toXYTerm]; rw [ha]
          have h2 : xVars (.func (recSym f₁) ts) = ∅ := by
            dsimp only [xVars]; rw [ha]
          rw [h1, h2]; simp
        | succ _ => exact Empty.elim f₁

/-- On any term satisfying `HasShallowRecCalls t`, `i ∈ yVarIndices t` iff
`∃ j, (i, j) ∈ recPairs t`. -/
theorem mem_yVarIndices_iff_exists_recPairs {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    {t : (withUnaryFuns L₀ n).Term (Fin k)} (ht : HasShallowRecCalls t) (i : Fin k) :
    i ∈ yVarIndices t ↔ ∃ j : Fin n, (i, j) ∈ recPairs t := by
  rw [mem_yVarIndices]
  induction t with
  | var a => simp
  | @func l f ts ih =>
    cases f with
    | inl f₀ =>
      change Sum.inr i ∈ (toXYTerm (.func (baseSym f₀) ts)).varFinset ↔
        ∃ j : Fin n, (i, j) ∈ recPairs (.func (baseSym f₀) ts)
      simp only [toXYTerm_base, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ,
        true_and, recPairs_base]
      constructor
      · rintro ⟨r, hr⟩
        obtain ⟨j, hj⟩ := (ih r (ht r)).mp hr
        exact ⟨j, r, hj⟩
      · rintro ⟨j, r, hj⟩
        exact ⟨r, (ih r (ht r)).mpr ⟨j, hj⟩⟩
    | inr f₁ =>
      cases l with
      | zero => exact Empty.elim f₁
      | succ l =>
        cases l with
        | zero =>
          rcases ht with ⟨a, ha⟩
          have h1 : toXYTerm (.func (recSym f₁) ts) = .var (.inr a) := by
            dsimp only [toXYTerm]; rw [ha]
          have h2 : recPairs (.func (recSym f₁) ts) = {(a, f₁)} := by
            dsimp only [recPairs]; rw [ha]
          change Sum.inr i ∈ (toXYTerm (.func (recSym f₁) ts)).varFinset ↔
            ∃ j, (i, j) ∈ recPairs (.func (recSym f₁) ts)
          rw [h1, h2]
          simp
        | succ _ => exact Empty.elim f₁

/-- Under `IsGNFTerm t`, `xVarIndices t` and `yVarIndices t` are disjoint (GNF Condition 3). -/
theorem disjoint_xVarIndices_yVarIndices {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    {t : (withUnaryFuns L₀ n).Term (Fin k)} (ht : IsGNFTerm t) :
    Disjoint (xVarIndices t) (yVarIndices t) := by
  rw [Finset.disjoint_left, xVarIndices_eq_xVars ht.1]
  intro i hix hiy
  obtain ⟨j, hj⟩ := (mem_yVarIndices_iff_exists_recPairs ht.1 i).mp hiy
  exact ht.2.2 i j hj hix

/-- Constructive extractor returning `some j` when `recSym j (var i)` appears in `t`. -/
def recCallTarget {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ} :
    (withUnaryFuns L₀ n).Term (Fin k) → Fin k → Option (Fin n)
  | .var _, _ => none
  | @Term.func _ _ l (Sum.inl _) ts, i =>
    (List.finRange l).findSome? fun r ↦ recCallTarget (ts r) i
  | @Term.func _ _ 1 (Sum.inr j) ts, i =>
    match ts 0 with
    | .var i' => if i' = i then some j else none
    | _ => none
  | @Term.func _ _ 0 (Sum.inr e) _, _ => Empty.elim e
  | @Term.func _ _ (_ + 2) (Sum.inr e) _, _ => Empty.elim e

private lemma isGNFTerm_func_arg {L₀ : FirstOrder.Language.{u, v}} {n k l : ℕ}
    {f₀ : L₀.Functions l} {ts : Fin l → (withUnaryFuns L₀ n).Term (Fin k)}
    (ht : IsGNFTerm (.func (baseSym f₀) ts)) (r : Fin l) :
    IsGNFTerm (ts r) :=
  ⟨ht.1 r,
    fun i' j₁ j₂ h₁ h₂ ↦ ht.2.1 i' j₁ j₂
      (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, h₁⟩)
      (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, h₂⟩),
    fun i' j' h' hnot ↦ ht.2.2 i' j'
      (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, h'⟩)
      (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hnot⟩)⟩

/-- On any term satisfying `HasShallowRecCalls t`, `recCallTarget t i = some j` implies
`(i, j) ∈ recPairs t`. -/
theorem mem_recPairs_of_recCallTarget {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    {t : (withUnaryFuns L₀ n).Term (Fin k)} (ht : HasShallowRecCalls t)
    {i : Fin k} {j : Fin n} (h : recCallTarget t i = some j) :
    (i, j) ∈ recPairs t := by
  induction t with
  | var _ => simp [recCallTarget] at h
  | @func l f ts ih =>
    cases f with
    | inl f₀ =>
      change (List.finRange l).findSome? (fun r ↦ recCallTarget (ts r) i) = some j at h
      obtain ⟨_, r, _, _, hsome, _⟩ := List.findSome?_eq_some_iff.mp h
      change (i, j) ∈ recPairs (.func (baseSym f₀) ts)
      simp only [recPairs_base, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨r, ih r (ht r) hsome⟩
    | inr f₁ =>
      cases l with
      | zero => exact Empty.elim f₁
      | succ l =>
        cases l with
        | zero =>
          rcases ht with ⟨a, ha⟩
          change recCallTarget (.func (recSym f₁) ts) i = some j at h
          change (i, j) ∈ recPairs (.func (recSym f₁) ts)
          have h1 : recCallTarget (.func (recSym f₁) ts) i =
              if a = i then some f₁ else none := by
            dsimp only [recCallTarget]; rw [ha]
          have h2 : recPairs (.func (recSym f₁) ts) = {(a, f₁)} := by
            dsimp only [recPairs]; rw [ha]
          rw [h1] at h
          split_ifs at h with hai
          · obtain rfl := Option.some.inj h
            subst hai; rw [h2]; simp
        | succ _ => exact Empty.elim f₁

/-- On any `IsGNFTerm t`, `recCallTarget t i = some j ↔ (i, j) ∈ recPairs t`. -/
theorem recCallTarget_eq_some_iff {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    {t : (withUnaryFuns L₀ n).Term (Fin k)} (ht : IsGNFTerm t) {i : Fin k} {j : Fin n} :
    recCallTarget t i = some j ↔ (i, j) ∈ recPairs t := by
  refine ⟨mem_recPairs_of_recCallTarget ht.1, fun hmem ↦ ?_⟩
  induction t with
  | var _ => simp at hmem
  | @func l f ts ih =>
    cases f with
    | inl f₀ =>
      change (i, j) ∈ recPairs (.func (baseSym f₀) ts) at hmem
      simp only [recPairs_base, Finset.mem_biUnion, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨r₀, hr₀⟩
      have hGNF_r := isGNFTerm_func_arg ht
      have hrec0 : recCallTarget (ts r₀) i = some j := ih r₀ (hGNF_r r₀) hr₀
      change (List.finRange l).findSome? (fun r ↦ recCallTarget (ts r) i) = some j
      have his :
          ((List.finRange l).findSome? (fun r ↦ recCallTarget (ts r) i)).isSome = true :=
        List.findSome?_isSome_iff.mpr ⟨r₀, List.mem_finRange r₀, by simp [hrec0]⟩
      obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.mp his
      have hmem' : (i, j') ∈ recPairs (.func (baseSym f₀) ts) :=
        mem_recPairs_of_recCallTarget ht.1 hj'
      have heq : j' = j :=
        ht.2.1 i j' j hmem' (Finset.mem_biUnion.mpr ⟨r₀, Finset.mem_univ r₀, hr₀⟩)
      simpa [heq] using hj'
    | inr f₁ =>
      cases l with
      | zero => exact Empty.elim f₁
      | succ l =>
        cases l with
        | zero =>
          rcases ht.1 with ⟨a, ha⟩
          change (i, j) ∈ recPairs (.func (recSym f₁) ts) at hmem
          change recCallTarget (.func (recSym f₁) ts) i = some j
          have h2 : recPairs (.func (recSym f₁) ts) = {(a, f₁)} := by
            dsimp only [recPairs]; rw [ha]
          have h1 : recCallTarget (.func (recSym f₁) ts) i =
              if a = i then some f₁ else none := by
            dsimp only [recCallTarget]; rw [ha]
          rw [h2, Finset.mem_singleton, Prod.mk.injEq] at hmem
          obtain ⟨rfl, rfl⟩ := hmem
          rw [h1]; simp
        | succ _ => exact Empty.elim f₁

/-- On any `IsGNFTerm t`, `(recCallTarget t i).isSome ↔ i ∈ yVarIndices t`. -/
theorem isSome_recCallTarget_iff {L₀ : FirstOrder.Language.{u, v}} {n k : ℕ}
    {t : (withUnaryFuns L₀ n).Term (Fin k)} (ht : IsGNFTerm t) (i : Fin k) :
    (recCallTarget t i).isSome ↔ i ∈ yVarIndices t := by
  rw [Option.isSome_iff_exists, mem_yVarIndices_iff_exists_recPairs ht.1]
  exact exists_congr fun j ↦ recCallTarget_eq_some_iff ht

private lemma term_realize_congr {L : FirstOrder.Language.{u, v}} {M : Type*} [L.Structure M]
    {α : Type*} [DecidableEq α] (t : L.Term α) {v₁ v₂ : α → M}
    (hv : ∀ a ∈ t.varFinset, v₁ a = v₂ a) : t.realize v₁ = t.realize v₂ := by
  induction t with
  | var a => exact hv a (Finset.mem_singleton_self a)
  | func f ts ih =>
    simp only [Term.realize_func]
    congr 1; funext r
    exact ih r fun a ha ↦ hv a (by
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨r, ha⟩)

/-- Realizing a GNF term `t` under `recStructure L₀ g` equals realizing the base reduced term
`toXYTerm t` with `x_i ↦ ws i` and `y_i ↦ g j (ws i)`. -/
theorem realize_toXYTerm {M : Type*} (L₀ : FirstOrder.Language.{u, v}) [L₀.Structure (HWList M)]
    {n k : ℕ} (g : Fin n → HWList M → HWList M) {t : (withUnaryFuns L₀ n).Term (Fin k)}
    (ht : IsGNFTerm t) (ws : Fin k → HWList M) (d : HWList M) :
    rawEvalTerm L₀ g t ws =
      (toXYTerm t).realize (Sum.elim ws fun i ↦
        match recCallTarget t i with
        | some j => g j (ws i)
        | none => d) := by
  rw [rawEvalTerm_def]
  induction t with
  | var i => simp
  | @func l f ts ih =>
    cases f with
    | inl f₀ =>
      have hGNF_r := isGNFTerm_func_arg ht
      change Structure.funMap f₀
          (fun r ↦ @Term.realize (withUnaryFuns L₀ n) (HWList M) (recStructure L₀ g)
            (Fin k) ws (ts r)) =
        Structure.funMap f₀ (fun r ↦ (toXYTerm (ts r)).realize _)
      congr 1; funext r
      rw [ih r (hGNF_r r)]
      refine term_realize_congr (toXYTerm (ts r)) fun v hv ↦ ?_
      cases v with
      | inl i => rfl
      | inr i =>
        have hi : i ∈ yVarIndices (ts r) := (mem_yVarIndices (ts r) i).mpr hv
        obtain ⟨j, hj⟩ := (mem_yVarIndices_iff_exists_recPairs (hGNF_r r).1 i).mp hi
        have htr : recCallTarget (ts r) i = some j :=
          (recCallTarget_eq_some_iff (hGNF_r r)).mpr hj
        have htp : recCallTarget (.func (baseSym f₀) ts) i = some j :=
          (recCallTarget_eq_some_iff ht).mpr
            (by rw [recPairs_base]; exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hj⟩)
        simp only [Sum.elim_inr]
        change (match recCallTarget (ts r) i with | some j => g j (ws i) | none => d) =
          match recCallTarget (.func (baseSym f₀) ts) i with
          | some j => g j (ws i) | none => d
        rw [htr, htp]
    | inr f₁ =>
      cases l with
      | zero => exact Empty.elim f₁
      | succ l =>
        cases l with
        | zero =>
          rcases ht.1 with ⟨a, ha⟩
          have h1 : toXYTerm (.func (recSym f₁) ts) = .var (.inr a) := by
            dsimp only [toXYTerm]; rw [ha]
          have h2 : recCallTarget (.func (recSym f₁) ts) a = some f₁ := by
            dsimp only [recCallTarget]; rw [ha]; simp
          change g f₁ (@Term.realize (withUnaryFuns L₀ n) (HWList M) (recStructure L₀ g)
              (Fin k) ws (ts 0)) =
            (toXYTerm (.func (recSym f₁) ts)).realize _
          rw [ha]
          change g f₁ (ws a) = (toXYTerm (.func (recSym f₁) ts)).realize _
          rw [h1, Term.realize_var]
          simp only [Sum.elim_inr]
          change g f₁ (ws a) = match recCallTarget (.func (recSym f₁) ts) a with
            | some j => g j (ws a) | none => d
          rw [h2]
        | succ _ => exact Empty.elim f₁

/-- Strict evaluation of `t : (withUnaryFuns L₀ n).Term (Fin k)` under `g`: if any recursive call
`recCallTarget t i = some j` yields `.atom falseAtom`, the whole evaluation returns
`.atom falseAtom`; otherwise it evaluates `toXYTerm t` with `x_i ↦ ws i` and `y_i ↦ g j (ws i)`. -/
noncomputable def strictEvalTerm {M : Type*} (falseAtom : M) (L₀ : FirstOrder.Language.{u, v})
    [L₀.Structure (HWList M)] {n k : ℕ} (g : Fin n → HWList M → HWList M)
    (t : (withUnaryFuns L₀ n).Term (Fin k)) (ws : Fin k → HWList M) : HWList M :=
  @ite _ (∃ i : Fin k, ∃ j : Fin n, recCallTarget t i = some j ∧ g j (ws i) = .atom falseAtom)
    (Classical.propDecidable _)
    (.atom falseAtom)
    ((toXYTerm t).realize (Sum.elim ws fun i ↦
      match recCallTarget t i with
      | some j => g j (ws i)
      | none => .atom falseAtom))

/-- Definitional unfolding of `strictEvalTerm`. -/
lemma strictEvalTerm_def {M : Type*} (falseAtom : M) (L₀ : FirstOrder.Language.{u, v})
    [L₀.Structure (HWList M)] {n k : ℕ} (g : Fin n → HWList M → HWList M)
    (t : (withUnaryFuns L₀ n).Term (Fin k)) (ws : Fin k → HWList M) :
    strictEvalTerm falseAtom L₀ g t ws =
      @ite _ (∃ i : Fin k, ∃ j : Fin n, recCallTarget t i = some j ∧ g j (ws i) = .atom falseAtom)
        (Classical.propDecidable _)
        (.atom falseAtom)
        ((toXYTerm t).realize (Sum.elim ws fun i ↦
          match recCallTarget t i with
          | some j => g j (ws i)
          | none => .atom falseAtom)) := by
  rfl

/-- Agreement of `strictEvalTerm` when `g` and `h` agree at all recursive calls of `t`. -/
theorem strictEvalTerm_congr {M : Type*} (falseAtom : M) (L₀ : FirstOrder.Language.{u, v})
    [L₀.Structure (HWList M)] {n k : ℕ} {g h : Fin n → HWList M → HWList M}
    {t : (withUnaryFuns L₀ n).Term (Fin k)} {ws : Fin k → HWList M}
    (hgh : ∀ i j, recCallTarget t i = some j → g j (ws i) = h j (ws i)) :
    strictEvalTerm falseAtom L₀ g t ws = strictEvalTerm falseAtom L₀ h t ws := by
  have hcond : (∃ i j, recCallTarget t i = some j ∧ g j (ws i) = .atom falseAtom) ↔
      (∃ i j, recCallTarget t i = some j ∧ h j (ws i) = .atom falseAtom) :=
    exists_congr fun i ↦ exists_congr fun j ↦ and_congr_right fun hr ↦ by rw [hgh i j hr]
  by_cases hg : ∃ i j, recCallTarget t i = some j ∧ g j (ws i) = .atom falseAtom
  · have hh : ∃ i j, recCallTarget t i = some j ∧ h j (ws i) = .atom falseAtom := hcond.mp hg
    rw [strictEvalTerm_def, strictEvalTerm_def]
    simp only [hg, hh, ↓reduceIte]
  · have hh : ¬ ∃ i j, recCallTarget t i = some j ∧ h j (ws i) = .atom falseAtom :=
      fun h' ↦ hg (hcond.mpr h')
    rw [strictEvalTerm_def, strictEvalTerm_def]
    simp only [hg, hh, ↓reduceIte]
    refine term_realize_congr (toXYTerm t) fun v _ ↦ ?_
    cases v with
    | inl _ => rfl
    | inr i =>
      dsimp only [Sum.elim_inr]
      cases hrc : recCallTarget t i with
      | none => rfl
      | some j => exact hgh i j hrc

/-- When `yVarIndices t = ∅` (and `IsGNFTerm t`), `strictEvalTerm` has no recursive calls. -/
theorem strictEvalTerm_of_yVarIndices_empty {M : Type*} (falseAtom : M)
    (L₀ : FirstOrder.Language.{u, v}) [L₀.Structure (HWList M)] {n k : ℕ}
    (g : Fin n → HWList M → HWList M) {t : (withUnaryFuns L₀ n).Term (Fin k)}
    (ht : IsGNFTerm t) (hy : yVarIndices t = ∅) (ws : Fin k → HWList M) :
    strictEvalTerm falseAtom L₀ g t ws =
      (toXYTerm t).realize (Sum.elim ws fun _ ↦ .atom falseAtom) := by
  have hno : ∀ i, recCallTarget t i = none := fun i ↦ by
    cases h : recCallTarget t i with
    | none => rfl
    | some j =>
      have him : i ∈ yVarIndices t :=
        (isSome_recCallTarget_iff ht i).mp (by rw [h]; rfl)
      simp [hy] at him
  have hneg : ¬ ∃ i j, recCallTarget t i = some j ∧ g j (ws i) = .atom falseAtom := by
    rintro ⟨i, j, hj, _⟩; simp [hno i] at hj
  rw [strictEvalTerm_def]
  simp only [hneg, ↓reduceIte]
  refine term_realize_congr (toXYTerm t) fun v _ ↦ ?_
  cases v with
  | inl _ => rfl
  | inr i => simp [hno i]

/-! ### Section 4: Bit Encodings and Linear Hereditary List Bounds -/

/-- Unary bit-string encoding `List.replicate j.1 true` of `j : Fin n`. -/
def encodeFinBits {n : ℕ} (j : Fin n) : List Bool :=
  List.replicate j.1 true

/-- Definitional unfolding of `encodeFinBits`. -/
lemma encodeFinBits_def {n : ℕ} (j : Fin n) :
    encodeFinBits j = List.replicate j.1 true := by
  rfl

/-- Exact bit-length of `encodeFinBits j`. -/
@[simp, grind =] lemma length_encodeFinBits {n : ℕ} (j : Fin n) :
    (encodeFinBits j).length = j.1 := by
  simp [encodeFinBits]

/-- `encodeFinBits` is injective on `Fin n`. -/
theorem encodeFinBits_injective (n : ℕ) : Function.Injective (encodeFinBits (n := n)) := by
  intro a b h
  have hl := congrArg List.length h
  simp only [length_encodeFinBits] at hl
  exact Fin.ext hl

/-- Bit-chunk encoding of `List (Option (Fin n))` using `encodeOptionBits encodeFinBits`. -/
def encodeRecCallList (n : ℕ) (calls : List (Option (Fin n))) : List Bool :=
  encodeBitChunks (calls.map (encodeOptionBits encodeFinBits))

/-- Definitional unfolding of `encodeRecCallList`. -/
lemma encodeRecCallList_def (n : ℕ) (calls : List (Option (Fin n))) :
    encodeRecCallList n calls = encodeBitChunks (calls.map (encodeOptionBits encodeFinBits)) := by
  rfl

/-- `encodeRecCallList n` is injective. -/
theorem encodeRecCallList_injective (n : ℕ) : Function.Injective (encodeRecCallList n) := by
  intro xs ys h
  have h1 := encodeBitChunks_injective h
  exact List.map_injective_iff.mpr (encodeOptionBits_injective (encodeFinBits_injective n)) h1

/-- Bit-chunk encoding of `List (HWList M)` obtained by serializing each element via
`encodeListToBits (e w)` and wrapping with `encodeBitChunks`. -/
noncomputable def encodeHWList {M : Type*} {Γ : Type*} [Finite Γ] (e : HWList M → List Γ)
    (ws : List (HWList M)) : List Bool :=
  encodeBitChunks (ws.map fun w ↦ encodeListToBits (e w))

/-- Definitional unfolding of `encodeHWList`. -/
lemma encodeHWList_def {M : Type*} {Γ : Type*} [Finite Γ] (e : HWList M → List Γ)
    (ws : List (HWList M)) :
    encodeHWList e ws = encodeBitChunks (ws.map fun w ↦ encodeListToBits (e w)) := by
  rfl

/-- Exact bit-length of `encodeHWList e ws`. -/
theorem length_encodeHWList {M : Type*} {Γ : Type*} [Finite Γ] (e : HWList M → List Γ)
    (ws : List (HWList M)) :
    (encodeHWList e ws).length =
      2 * (ws.map fun w ↦ (e w).length * finiteSymbolBitWidth Γ).sum + 2 * ws.length := by
  rw [encodeHWList_def, length_encodeBitChunks, List.length_map, List.map_map]
  have hmap : (ws.map (List.length ∘ fun w ↦ encodeListToBits (e w))).sum =
      (ws.map fun w ↦ (e w).length * finiteSymbolBitWidth Γ).sum := by
    congr 1; refine List.map_congr_left fun w _ ↦ ?_
    exact length_encodeListToBits (e w)
  rw [hmap]

/-- Under constructor overhead `1 + ∑ |e u| ≤ |e (.list ws)|`, `w.subnodeCount ≤ (e w).length`. -/
theorem subnodeCount_le_length_of_polyHW {M Γ : Type} [Finite Γ]
    (e : HWList M → List Γ) (falseAtom : M) [hEnc : IsPolyHWListEncoding e falseAtom]
    (hsum : ∀ ws : List (HWList M),
      1 + (ws.map fun u ↦ (e u).length).sum ≤ (e (.list ws)).length)
    (w : HWList M) :
    w.subnodeCount ≤ (e w).length := by
  induction w using HWList.listInduction with
  | atom a =>
    rw [HWList.subnodeCount_atom]
    exact hEnc.one_le_length (HWList.atom a)
  | list ws ih =>
    rw [HWList.subnodeCount_list]
    have hmap : (ws.map HWList.subnodeCount).sum ≤ (ws.map fun u ↦ (e u).length).sum := by
      induction ws with
      | nil => simp
      | cons u us ihus =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (ih u List.mem_cons_self)
          (ihus fun v hv ↦ ih v (List.mem_cons_of_mem u hv))
    exact (Nat.add_le_add_left hmap 1).trans (hsum ws)

/-- Under constructor overhead `1 + ∑ |e u| ≤ |e (.list ws)|`, `w.rank ≤ (e w).length`. -/
theorem rank_le_length_of_polyHW {M : Type*} {Γ : Type*}
    (e : HWList M → List Γ)
    (hsum : ∀ ws : List (HWList M),
      1 + (ws.map fun u ↦ (e u).length).sum ≤ (e (.list ws)).length)
    (w : HWList M) :
    w.rank ≤ (e w).length := by
  induction w using HWList.listInduction with
  | atom a => simp [HWList.rank_atom]
  | list ws ih =>
    rw [HWList.rank_list]
    have hfold : ∀ us : List (HWList M), (∀ u ∈ us, u.rank ≤ (e u).length) →
        us.foldr (fun u m ↦ max (u.rank + 1) m) 0 ≤ 1 + (us.map fun u ↦ (e u).length).sum := by
      intro us hus
      induction us with
      | nil => simp
      | cons u vs ihvs =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        have hu := hus u List.mem_cons_self
        have hvs := ihvs fun v hv ↦ hus v (List.mem_cons_of_mem u hv)
        exact max_le (by omega) (by omega)
    exact (hfold ws ih).trans (hsum ws)

/-- List arity `w.arity` is bounded by encoding length `(e w).length`. -/
theorem arity_le_length_of_polyHW {M Γ : Type} [Finite Γ] (e : HWList M → List Γ)
    (falseAtom : M) [hEnc : IsPolyHWListEncoding e falseAtom] (w : HWList M) :
    w.arity ≤ (e w).length := by
  cases w with
  | atom _ => simp
  | list ws =>
    rw [HWList.arity_list]
    have h1 : ws.length ≤ (ws.map fun u ↦ (e u).length).sum := by
      induction ws with
      | nil => simp
      | cons u us ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have hu := hEnc.one_le_length u
        omega
    exact h1.trans (hEnc.sum_children_length_le ws)

/-- Non-degenerate witness over a binary base signature (`L₀.Functions 2 = Unit`, interpreted by
`fun xs ↦ .list [xs 0, xs 1]`) with `n = 2`, `k = 2`, and the mixed GNF term
`pair(x₀, rec₁(x₁))`: verifies `IsGNFTerm`, disjoint non-empty `xVarIndices`/`yVarIndices`,
`recCallTarget`, `toXYTerm`, non-false `strictEvalTerm`, strict separation between `strictEvalTerm`
and `rawEvalTerm` on a false recursive call, a strict `partialExtends` extension of a non-bottom
function, and non-empty `encodeFinBits` / `encodeRecCallList`. -/
private theorem gnfSystem_basic_witness :
    let L₀ : FirstOrder.Language.{0, 0} :=
      { Functions := fun | 2 => Unit | _ => Empty, Relations := fun _ ↦ Empty }
    let _ : L₀.Structure (HWList ℕ) :=
      { funMap := fun {l} f xs ↦
          match l, f with
          | 2, () => HWList.list [xs 0, xs 1]
          | 0, e => Empty.elim e
          | 1, e => Empty.elim e
          | _ + 3, e => Empty.elim e
        RelMap := fun r _ ↦ Empty.elim r }
    let t : (withUnaryFuns L₀ 2).Term (Fin 2) :=
      .func (baseSym (L₀ := L₀) (n := 2) (l := 2) ())
        ![.var 0, .func (recSym (L₀ := L₀) (n := 2) (1 : Fin 2)) ![.var 1] ]
    let g : Fin 2 → HWList ℕ → HWList ℕ :=
      fun j w ↦ if j = 1 then w else HWList.atom 0
    let f₁ : HWList ℕ → HWList ℕ :=
      fun w ↦ if w = HWList.atom 1 then HWList.atom 2 else HWList.atom 0
    let f₂ : HWList ℕ → HWList ℕ :=
      fun w ↦
        if w = HWList.atom 1 then HWList.atom 2
        else if w = HWList.atom 2 then HWList.atom 3
        else HWList.atom 0
    IsGNFTerm t ∧
    xVarIndices t = {0} ∧
    yVarIndices t = {1} ∧
    recCallTarget t 0 = none ∧
    recCallTarget t 1 = some 1 ∧
    toXYTerm t = Term.func (L := L₀) (l := 2) () ![.var (.inl 0), .var (.inr 1)] ∧
    strictEvalTerm (0 : ℕ) L₀ g t ![HWList.atom 1, HWList.atom 2] =
      HWList.list [HWList.atom 1, HWList.atom 2] ∧
    strictEvalTerm (0 : ℕ) L₀ g t ![HWList.atom 1, HWList.atom 0] = HWList.atom 0 ∧
    rawEvalTerm L₀ g t ![HWList.atom 1, HWList.atom 0] =
      HWList.list [HWList.atom 1, HWList.atom 0] ∧
    partialExtends (0 : ℕ) f₁ f₂ ∧
    f₁ (HWList.atom 1) ≠ HWList.atom 0 ∧
    f₁ ≠ f₂ ∧
    encodeFinBits (1 : Fin 2) = [true] ∧
    encodeRecCallList 2 [none, some 1] ≠ [] := by
  dsimp only
  let L₀ : FirstOrder.Language.{0, 0} :=
    { Functions := fun | 2 => Unit | _ => Empty, Relations := fun _ ↦ Empty }
  let _ : L₀.Structure (HWList ℕ) :=
    { funMap := fun {l} f xs ↦
        match l, f with
        | 2, () => HWList.list [xs 0, xs 1]
        | 0, e => Empty.elim e
        | 1, e => Empty.elim e
        | _ + 3, e => Empty.elim e
      RelMap := fun r _ ↦ Empty.elim r }
  let t : (withUnaryFuns L₀ 2).Term (Fin 2) :=
    .func (baseSym (L₀ := L₀) (n := 2) (l := 2) ())
      ![.var 0, .func (recSym (L₀ := L₀) (n := 2) (1 : Fin 2)) ![.var 1] ]
  let g : Fin 2 → HWList ℕ → HWList ℕ :=
    fun j w ↦ if j = 1 then w else HWList.atom 0
  let f₁ : HWList ℕ → HWList ℕ :=
    fun w ↦ if w = HWList.atom 1 then HWList.atom 2 else HWList.atom 0
  let f₂ : HWList ℕ → HWList ℕ :=
    fun w ↦
      if w = HWList.atom 1 then HWList.atom 2
      else if w = HWList.atom 2 then HWList.atom 3
      else HWList.atom 0
  have hfin2 : ∀ r : Fin 2, r = 0 ∨ r = 1 := fun ⟨k, hk⟩ ↦ by
    cases k with
    | zero => left; rfl
    | succ k =>
      cases k with
      | zero => right; rfl
      | succ _ => omega
  have hsh : HasShallowRecCalls t := by
    rw [hasShallowRecCalls_base]
    intro r
    rcases hfin2 r with rfl | rfl
    · simp
    · simp
  have hx : xVars t = {0} := by
    ext i
    simp only [t, xVars_base, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨r, hr⟩
      rcases hfin2 r with rfl | rfl
      · simpa using hr
      · simp at hr
    · rintro rfl
      exact ⟨0, by simp⟩
  have hrp : recPairs t = {(1, 1)} := by
    ext ⟨i, j⟩
    simp only [t, recPairs_base, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨r, hr⟩
      rcases hfin2 r with rfl | rfl
      · simp at hr
      · simpa using hr
    · rintro ⟨rfl, rfl⟩
      exact ⟨1, by simp⟩
  have hgnf : IsGNFTerm t := by
    refine ⟨hsh, ?_, ?_⟩
    · intro i j₁ j₂ h₁ h₂
      rw [hrp, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      exact h₁.2.trans h₂.2.symm
    · intro i j hmem
      rw [hrp, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rw [hx, Finset.mem_singleton, hmem.1]
      decide
  have hx_idx : xVarIndices t = {0} := (xVarIndices_eq_xVars hsh).trans hx
  have hy_idx : yVarIndices t = {1} := by
    ext i
    rw [mem_yVarIndices_iff_exists_recPairs hsh, hrp]
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨j, hi, _⟩; exact hi
    · rintro rfl; exact ⟨1, rfl, rfl⟩
  have hrc0 : recCallTarget t 0 = none := by
    cases h : recCallTarget t 0 with
    | none => rfl
    | some j =>
      have hmem := (recCallTarget_eq_some_iff hgnf).mp h
      rw [hrp, Finset.mem_singleton, Prod.mk.injEq] at hmem
      exact absurd hmem.1 (by decide)
  have hrc1 : recCallTarget t 1 = some 1 :=
    (recCallTarget_eq_some_iff hgnf).mpr (by rw [hrp]; exact Finset.mem_singleton_self _)
  have hxy : toXYTerm t = Term.func (L := L₀) (l := 2) () ![.var (.inl 0), .var (.inr 1)] := by
    rw [toXYTerm_base]
    congr 1
    funext r
    rcases hfin2 r with rfl | rfl <;> simp
  have hno : ¬ ∃ (i : Fin 2) (j : Fin 2),
      recCallTarget t i = some j ∧
      g j ((![HWList.atom 1, HWList.atom 2] : Fin 2 → HWList ℕ) i) = HWList.atom 0 := by
    rintro ⟨i, j, hrc, hval⟩
    rcases hfin2 i with rfl | rfl
    · rw [hrc0] at hrc; cases hrc
    · rw [hrc1] at hrc
      obtain rfl := Option.some.inj hrc
      simp [g] at hval
  have hstrict_pos :
      strictEvalTerm (0 : ℕ) L₀ g t ![HWList.atom 1, HWList.atom 2] =
        HWList.list [HWList.atom 1, HWList.atom 2] := by
    rw [strictEvalTerm_def, ite_eq_right hno, hxy, Term.realize_func]
    change HWList.list
      [(Term.var (L := L₀) (Sum.inl (0 : Fin 2))).realize _,
       (Term.var (L := L₀) (Sum.inr (1 : Fin 2))).realize _] = _
    simp [hrc1, g]
  have hex : ∃ (i : Fin 2) (j : Fin 2),
      recCallTarget t i = some j ∧
      g j ((![HWList.atom 1, HWList.atom 0] : Fin 2 → HWList ℕ) i) = HWList.atom 0 :=
    ⟨1, 1, hrc1, by simp [g]⟩
  have hstrict_false :
      strictEvalTerm (0 : ℕ) L₀ g t ![HWList.atom 1, HWList.atom 0] = HWList.atom 0 := by
    rw [strictEvalTerm_def, ite_eq_left hex]
  have hraw_false :
      rawEvalTerm L₀ g t ![HWList.atom 1, HWList.atom 0] =
        HWList.list [HWList.atom 1, HWList.atom 0] := by
    rw [realize_toXYTerm L₀ g hgnf ![HWList.atom 1, HWList.atom 0] (HWList.atom 0),
      hxy, Term.realize_func]
    change HWList.list
      [(Term.var (L := L₀) (Sum.inl (0 : Fin 2))).realize _,
       (Term.var (L := L₀) (Sum.inr (1 : Fin 2))).realize _] = _
    simp [hrc1, g]
  have hext : partialExtends (0 : ℕ) f₁ f₂ := by
    intro w hw
    by_cases h1 : w = HWList.atom 1
    · simp [f₁, f₂, h1]
    · simp [f₁, h1] at hw
  have hf1_nonbot : f₁ (HWList.atom 1) ≠ HWList.atom 0 := by
    simp [f₁]
  have hf1_ne_f2 : f₁ ≠ f₂ := by
    intro h
    have h2 := congrFun h (HWList.atom 2)
    simp [f₁, f₂] at h2
  have hcalls_ne : encodeRecCallList 2 [none, some 1] ≠ [] := by
    intro h
    have hl := congrArg List.length h
    rw [encodeRecCallList_def, length_encodeBitChunks] at hl
    simp at hl
  exact ⟨hgnf, hx_idx, hy_idx, hrc0, hrc1, hxy, hstrict_pos, hstrict_false, hraw_false,
    hext, hf1_nonbot, hf1_ne_f2, rfl, hcalls_ne⟩

end PaperLib.Computability
