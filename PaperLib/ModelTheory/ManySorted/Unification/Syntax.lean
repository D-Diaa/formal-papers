module

public import PaperLib.ModelTheory.MultiSorted.Relationalization
public import Mathlib.ModelTheory.Semantics

/-!
# Single-Sorted Unification of Sorts: Syntax and Semantics

This module constructs the single-sorted relational unification of an arbitrary multi-sorted
first-order language `L : MSLanguage S` over an arbitrary sort type `S : Type w` (allowing empty
sort carriers and empty total carriers unconditionally): the unified language `L.unifySorts`, the
disjoint-union structure `MSStructure.unifySorts L M` on `Σ s : S, M s`, the order-reversing
bound-variable equivalence `BVar.sigmaEquivFinRev`, relativized translation of terms, bounded
formulas, sentences, and theories, functoriality on multi-sorted embeddings and isomorphisms, and
unconditional Tarski truth preservation.

## Main declarations

- `FirstOrder.MSLanguage.UnifiedRelation`, `FirstOrder.MSLanguage.unifySorts`,
  `FirstOrder.MSLanguage.MSStructure.unifySorts`: single-sorted relational unified language and
  disjoint-union structure on `Σ s : S, M s`.
- `FirstOrder.MSLanguage.BVar.toFinRev`, `FirstOrder.MSLanguage.BVar.finRevToSigma`,
  `FirstOrder.MSLanguage.BVar.sigmaEquivFinRev`: order-reversing bijection `(Σ s, BVar Γ s) ≃
  Fin Γ.length` aligning `BVar.cons` with `Fin.snoc`.
- `FirstOrder.MSLanguage.unifyRelTerm`, `FirstOrder.MSLanguage.unifyRelSymbol`,
  `FirstOrder.MSLanguage.unifyRelBoundedFormula`,
  `FirstOrder.MSLanguage.MSBoundedFormula.unifySorts`,
  `FirstOrder.MSLanguage.MSSentence.unifySorts`, `FirstOrder.MSLanguage.MSTheory.unifySorts`:
  relativization of multi-sorted bounded formulas, sentences, and theories.
- `FirstOrder.MSLanguage.Embedding.unifySorts`, `FirstOrder.MSLanguage.Equiv.unifySorts`,
  `FirstOrder.MSLanguage.MSBoundedFormula.realize_unifySorts_iff`,
  `FirstOrder.MSLanguage.MSSentence.realize_unifySorts_iff`,
  `FirstOrder.MSLanguage.MSTheory.models_unifySorts_iff`: functoriality and unconditional truth
  preservation.
-/

@[expose] public section

/- Explicit universe variables parameterize symbol, sort, variable, and carrier universes. -/
universe u v w w₁ w₂ w₃ z₁

namespace FirstOrder.MSLanguage

open Set
open scoped FirstOrder FirstOrder.MSLanguage

variable {S : Type w}

/-- Relation symbols of the single-sorted unified language `L.unifySorts` associated to a
multi-sorted language `L : MSLanguage S`: unary sort predicates `sortPred s`, original `k`-ary
relation symbols `rel R`, and `(n + 1)`-ary function-graph relation symbols `funGraph f`. -/
inductive UnifiedRelation (L : MSLanguage.{u, v, w} S) : ℕ → Type (max u v w)
  /-- Unary sort predicate `U_s` picking out elements of sort `s`. -/
  | sortPred (s : S) : UnifiedRelation L 1
  /-- Unified `k`-ary relation symbol attached to `R : L.Relations k σ`. -/
  | rel {k : ℕ} {σ : Fin k → S} (R : L.Relations k σ) : UnifiedRelation L k
  /-- Unified `(n + 1)`-ary function-graph relation symbol attached to `f : L.Functions n σ s`. -/
  | funGraph {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s) : UnifiedRelation L (n + 1)

/-- Single-sorted relational unification `L.unifySorts` of a multi-sorted language `L`, having no
function symbols (`PEmpty`) and relation symbols `UnifiedRelation L`. -/
def unifySorts (L : MSLanguage.{u, v, w} S) : FirstOrder.Language.{0, max u v w} where
  Functions _ := PEmpty
  Relations := UnifiedRelation L

/-- Definitional unfolding of `L.unifySorts`. -/
lemma unifySorts_def (L : MSLanguage.{u, v, w} S) :
    L.unifySorts = ⟨fun _ ↦ PEmpty, UnifiedRelation L⟩ := rfl

/-- `L.unifySorts` has no `n`-ary function symbols. -/
@[simp, grind =] lemma unifySorts_functions (L : MSLanguage.{u, v, w} S) (n : ℕ) :
    L.unifySorts.Functions n = PEmpty := rfl

/-- The `n`-ary relation symbols of `L.unifySorts` are `UnifiedRelation L n`. -/
@[simp, grind =] lemma unifySorts_relations (L : MSLanguage.{u, v, w} S) (n : ℕ) :
    L.unifySorts.Relations n = UnifiedRelation L n := rfl

/-- Unary sort predicate `UnifiedRelation.sortPred s` viewed in `L.unifySorts.Relations 1`. -/
abbrev sortPredRel {L : MSLanguage.{u, v, w} S} (s : S) : L.unifySorts.Relations 1 :=
  UnifiedRelation.sortPred s

/-- Original `k`-ary relation symbol `R : L.Relations k σ` viewed in `L.unifySorts.Relations k`. -/
abbrev unifiedRel {L : MSLanguage.{u, v, w} S} {k : ℕ} {σ : Fin k → S}
    (R : L.Relations k σ) : L.unifySorts.Relations k :=
  UnifiedRelation.rel R

/-- Function-graph `(n + 1)`-ary relation symbol `f : L.Functions n σ s` viewed in
`L.unifySorts.Relations (n + 1)`. -/
abbrev unifiedFunGraph {L : MSLanguage.{u, v, w} S} {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) : L.unifySorts.Relations (n + 1) :=
  UnifiedRelation.funGraph f

/-- The unified single-sorted language `L.unifySorts` is always purely relational. -/
instance instIsRelationalUnifySorts (L : MSLanguage.{u, v, w} S) :
    L.unifySorts.IsRelational :=
  fun _ ↦ ⟨PEmpty.elim⟩

/-- Unified single-sorted `L.unifySorts`-structure on the disjoint union `Σ s : S, M s` of a
multi-sorted `L`-structure `M` (allowing empty sort carriers and empty total carriers). -/
@[instance_reducible] def MSStructure.unifySorts (L : MSLanguage.{u, v, w} S)
    (M : S → Type w₁) [L.MSStructure M] : L.unifySorts.Structure (Σ s : S, M s) where
  funMap e _ := PEmpty.elim e
  RelMap {_} sym x :=
    match sym, x with
    | .sortPred s, x => (x 0).1 = s
    | .rel (σ := σ) R, x =>
      ∃ a ∈ MSStructure.relMap (L := L) (M := M) R, ∀ i, x i = ⟨σ i, a i⟩
    | .funGraph (n := n) (σ := σ) (s := s) f, x =>
      ∃ a : ∀ i : Fin n, M (σ i),
        (∀ i : Fin n, x i.castSucc = ⟨σ i, a i⟩) ∧
          x (Fin.last n) = ⟨s, MSStructure.funMap (L := L) (M := M) f a⟩

/-- Definitional unfolding of `MSStructure.unifySorts L M`. -/
lemma MSStructure.unifySorts_def (L : MSLanguage.{u, v, w} S) (M : S → Type w₁)
    [L.MSStructure M] :
    MSStructure.unifySorts L M =
      { funMap := fun e _ ↦ PEmpty.elim e
        RelMap := fun {_} sym x ↦
          match sym, x with
          | .sortPred s, x => (x 0).1 = s
          | .rel (σ := σ) R, x =>
            ∃ a ∈ MSStructure.relMap (L := L) (M := M) R, ∀ i, x i = ⟨σ i, a i⟩
          | .funGraph (n := n) (σ := σ) (s := s) f, x =>
            ∃ a : ∀ i : Fin n, M (σ i),
              (∀ i : Fin n, x i.castSucc = ⟨σ i, a i⟩) ∧
                x (Fin.last n) = ⟨s, MSStructure.funMap (L := L) (M := M) f a⟩ } := rfl

/-- Canonical `L.unifySorts.Structure (Σ s, M s)` instance induced by `[L.MSStructure M]`. -/
instance instStructureUnifySorts {L : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [L.MSStructure M] : L.unifySorts.Structure (Σ s : S, M s) :=
  MSStructure.unifySorts L M

/-- Interpretation of the unary sort predicate `sortPred s` in `MSStructure.unifySorts L M`. -/
@[simp, grind =] lemma MSStructure.relMap_sortPred {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] (s : S) (x : Fin 1 → Σ r : S, M r) :
    FirstOrder.Language.Structure.RelMap (L := L.unifySorts)
        (.sortPred s : L.unifySorts.Relations 1) x ↔
      (x 0).1 = s := Iff.rfl

/-- Interpretation of an original relation symbol `rel R` in `MSStructure.unifySorts L M`. -/
@[grind =] lemma MSStructure.relMap_rel {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] {k : ℕ} {σ : Fin k → S} (R : L.Relations k σ)
    (x : Fin k → Σ r : S, M r) :
    FirstOrder.Language.Structure.RelMap (L := L.unifySorts) (.rel R : L.unifySorts.Relations k) x ↔
      ∃ a ∈ MSStructure.relMap (L := L) (M := M) R, ∀ i, x i = ⟨σ i, a i⟩ := Iff.rfl

/-- Interpretation of a function-graph symbol `funGraph f` in `MSStructure.unifySorts L M`. -/
@[grind =] lemma MSStructure.relMap_funGraph {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) (x : Fin (n + 1) → Σ r : S, M r) :
    FirstOrder.Language.Structure.RelMap (L := L.unifySorts)
        (.funGraph f : L.unifySorts.Relations (n + 1)) x ↔
      ∃ a : ∀ i : Fin n, M (σ i),
        (∀ i : Fin n, x i.castSucc = ⟨σ i, a i⟩) ∧
          x (Fin.last n) = ⟨s, MSStructure.funMap (L := L) (M := M) f a⟩ := Iff.rfl

/-- Maps a typed de Bruijn index `BVar Γ s` to the single-sorted bound-variable level `Fin Γ.length`
matching Mathlib's `Fin.snoc` convention (`BVar.zero` maps to `Fin.last`). -/
def BVar.toFinRev : ∀ {Γ : List S} {s : S}, BVar Γ s → Fin Γ.length
  | _ :: Γ', _, .zero => Fin.last Γ'.length
  | _ :: _, _, .succ u => (toFinRev u).castSucc

/-- Definitional unfolding of `BVar.toFinRev`. -/
lemma BVar.toFinRev_def {Γ : List S} {s : S} (u : BVar Γ s) :
    BVar.toFinRev u =
      (match Γ, u with
       | _ :: Γ', .zero => Fin.last Γ'.length
       | _ :: _, .succ w => (BVar.toFinRev w).castSucc) := by
  cases u <;> rfl

/-- `BVar.toFinRev` sends `BVar.zero` to `Fin.last Γ.length`. -/
@[simp, grind =] lemma BVar.toFinRev_zero {s₀ : S} {Γ : List S} :
    BVar.toFinRev (BVar.zero : BVar (s₀ :: Γ) s₀) = Fin.last Γ.length := rfl

/-- `BVar.toFinRev` sends `BVar.succ u` to `(BVar.toFinRev u).castSucc`. -/
@[simp, grind =] lemma BVar.toFinRev_succ {s₀ s : S} {Γ : List S} (u : BVar Γ s) :
    BVar.toFinRev (BVar.succ u : BVar (s₀ :: Γ) s) = (BVar.toFinRev u).castSucc := rfl

/-- Maps a single-sorted bound-variable level `Fin Γ.length` to the corresponding sorted de Bruijn
variable `Σ s, BVar Γ s` (`Fin.last` maps to `⟨s₀, BVar.zero⟩`). -/
def BVar.finRevToSigma : ∀ (Γ : List S), Fin Γ.length → Σ s, BVar Γ s
  | [], i => i.elim0
  | s₀ :: Γ', i =>
    Fin.lastCases ⟨s₀, .zero⟩ (fun j ↦ ⟨(finRevToSigma Γ' j).1, .succ (finRevToSigma Γ' j).2⟩) i

/-- Definitional unfolding of `BVar.finRevToSigma`. -/
lemma BVar.finRevToSigma_def (Γ : List S) (i : Fin Γ.length) :
    BVar.finRevToSigma Γ i =
      (match Γ, i with
       | [], i => i.elim0
       | s₀ :: Γ', i =>
         Fin.lastCases ⟨s₀, .zero⟩
           (fun j ↦ ⟨(BVar.finRevToSigma Γ' j).1, .succ (BVar.finRevToSigma Γ' j).2⟩) i) := by
  cases Γ with
  | nil => exact i.elim0
  | cons _ _ => rfl

/-- `BVar.finRevToSigma` sends `Fin.last Γ.length` to `⟨s₀, BVar.zero⟩`. -/
@[simp, grind =] lemma BVar.finRevToSigma_last (s₀ : S) (Γ : List S) :
    BVar.finRevToSigma (s₀ :: Γ) (Fin.last Γ.length) = ⟨s₀, .zero⟩ := by
  simp [BVar.finRevToSigma]

/-- `BVar.finRevToSigma` shifts `j.castSucc` via `BVar.succ`. -/
@[simp, grind =] lemma BVar.finRevToSigma_castSucc (s₀ : S) (Γ : List S) (j : Fin Γ.length) :
    BVar.finRevToSigma (s₀ :: Γ) j.castSucc =
      ⟨(BVar.finRevToSigma Γ j).1, .succ (BVar.finRevToSigma Γ j).2⟩ := by
  simp [BVar.finRevToSigma]

/-- `BVar.finRevToSigma` is a left inverse to `BVar.toFinRev`. -/
@[simp, grind =] lemma BVar.finRevToSigma_toFinRev :
    ∀ {Γ : List S} {s : S} (u : BVar Γ s),
      BVar.finRevToSigma Γ (BVar.toFinRev u) = ⟨s, u⟩
  | _ :: _, _, .zero => BVar.finRevToSigma_last _ _
  | _ :: _, _, .succ w => by
    rw [BVar.toFinRev_succ, BVar.finRevToSigma_castSucc, BVar.finRevToSigma_toFinRev w]

/-- `BVar.toFinRev` is a left inverse to `BVar.finRevToSigma`. -/
@[simp, grind =] lemma BVar.toFinRev_finRevToSigma :
    ∀ (Γ : List S) (i : Fin Γ.length),
      BVar.toFinRev (BVar.finRevToSigma Γ i).2 = i
  | [], i => i.elim0
  | _ :: Γ', i => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [BVar.finRevToSigma_last]; rfl
    · rw [BVar.finRevToSigma_castSucc, BVar.toFinRev_succ, BVar.toFinRev_finRevToSigma Γ' j]

/-- Order-reversing equivalence `(Σ s, BVar Γ s) ≃ Fin Γ.length` identifying multi-sorted bound
variables in context `Γ` with single-sorted bound-variable levels. -/
@[simps] def BVar.sigmaEquivFinRev (Γ : List S) : (Σ s, BVar Γ s) ≃ Fin Γ.length where
  toFun p := BVar.toFinRev p.2
  invFun := BVar.finRevToSigma Γ
  left_inv p := BVar.finRevToSigma_toFinRev p.2
  right_inv := BVar.toFinRev_finRevToSigma Γ

/-- Pushing a bound-variable assignment `xs` on `s₀ :: Γ` to `Fin (s₀ :: Γ).length → Σ s, M s` via
`BVar.finRevToSigma` sends `BVar.cons a xs` to `Fin.snoc _ ⟨s₀, a⟩`. -/
lemma BVar.finRevToSigma_cons {M : S → Type w₁} {s₀ : S} {Γ : List S}
    (a : M s₀) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    (fun i : Fin (s₀ :: Γ).length ↦
      (⟨(BVar.finRevToSigma (s₀ :: Γ) i).1,
        BVar.cons a xs (BVar.finRevToSigma (s₀ :: Γ) i).2⟩ : Σ s, M s)) =
    Fin.snoc
      (fun j : Fin Γ.length ↦
        (⟨(BVar.finRevToSigma Γ j).1, xs (BVar.finRevToSigma Γ j).2⟩ : Σ s, M s))
      (⟨s₀, a⟩ : Σ s, M s) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [BVar.finRevToSigma_last, Fin.snoc_last]; rfl
  · rw [BVar.finRevToSigma_castSucc, Fin.snoc_castSucc]; rfl

/-- Translates a term in the purely relational language `L.relationalize` into a variable term of
`L.unifySorts` over `(Σ r, α r) ⊕ Fin Γ.length`. -/
def unifyRelTerm {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} {Γ : List S} :
    ∀ {s : S}, L.relationalize.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s →
      L.unifySorts.Term ((Σ r, α r) ⊕ Fin Γ.length)
  | s, .var (Sum.inl a) => .var (Sum.inl ⟨s, a⟩)
  | _, .var (Sum.inr u) => .var (Sum.inr (BVar.toFinRev u))
  | _, .func e _ => PEmpty.elim e

/-- Definitional unfolding of `unifyRelTerm`. -/
lemma unifyRelTerm_def {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} {Γ : List S}
    {s : S} (t : L.relationalize.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    unifyRelTerm t =
      (match t with
       | .var (Sum.inl a) => .var (Sum.inl ⟨s, a⟩)
       | .var (Sum.inr u) => .var (Sum.inr (BVar.toFinRev u))
       | .func e _ => PEmpty.elim e) := by
  cases t with
  | var x => cases x <;> rfl
  | func e _ => exact PEmpty.elim e

/-- `unifyRelTerm` maps a free variable `Sum.inl a` of sort `s` to `Sum.inl ⟨s, a⟩`. -/
@[simp, grind =] lemma unifyRelTerm_var_inl {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}
    {Γ : List S} {s : S} (a : α s) :
    unifyRelTerm (L := L) (Γ := Γ) (.var (Sum.inl a)) = .var (Sum.inl ⟨s, a⟩) := rfl

/-- `unifyRelTerm` maps a bound variable `Sum.inr u` to `Sum.inr (BVar.toFinRev u)`. -/
@[simp, grind =] lemma unifyRelTerm_var_inr {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}
    {Γ : List S} {s : S} (u : BVar Γ s) :
    unifyRelTerm (L := L) (α := α) (.var (Sum.inr u)) = .var (Sum.inr (BVar.toFinRev u)) := rfl

private lemma realize_unifyRelTerm {L : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [L.MSStructure M] {α : S → Type z₁} {Γ : List S}
    (v : ∀ r, α r → M r) (xs : ∀ ⦃r⦄, BVar Γ r → M r) {s : S}
    (t : L.relationalize.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    FirstOrder.Language.Term.realize (L := L.unifySorts) (M := Σ r, M r)
        (Sum.elim (fun p : Σ r, α r ↦ (⟨p.1, v p.1 p.2⟩ : Σ r, M r))
          (fun i : Fin Γ.length ↦
            (⟨(BVar.finRevToSigma Γ i).1, xs (BVar.finRevToSigma Γ i).2⟩ : Σ r, M r)))
        (unifyRelTerm t) =
      ⟨s, @MSTerm.realize S L.relationalize M (relationalizeStructure L M) _
        (fun r ↦ Sum.elim (v r) (@xs r)) s t⟩ := by
  cases t with
  | var x =>
    cases x with
    | inl a => rfl
    | inr u =>
      change (⟨(BVar.finRevToSigma Γ (BVar.toFinRev u)).1,
        xs (BVar.finRevToSigma Γ (BVar.toFinRev u)).2⟩ : Σ r, M r) = ⟨s, xs u⟩
      rw [BVar.finRevToSigma_toFinRev]
  | func e _ => exact PEmpty.elim e

/-- Maps each relation symbol of `L.relationalize` (`origRel R` or `graphRel f`) to the
corresponding `UnifiedRelation` symbol of `L.unifySorts`. -/
def unifyRelSymbol {L : MSLanguage.{u, v, w} S} {m : ℕ} {τ : Fin m → S}
    (sym : L.relationalize.Relations m τ) : L.unifySorts.Relations m :=
  match (sym : ULift.{max u w} (L.Relations m τ) ⊕ ULift.{v} (FunctionGraphSymbol L m τ)) with
  | Sum.inl R => .rel R.down
  | Sum.inr ⟨.mk f⟩ => .funGraph f

/-- Definitional unfolding of `unifyRelSymbol`. -/
lemma unifyRelSymbol_def {L : MSLanguage.{u, v, w} S} {m : ℕ} {τ : Fin m → S}
    (sym : L.relationalize.Relations m τ) :
    unifyRelSymbol sym =
      (match (sym : ULift.{max u w} (L.Relations m τ) ⊕ ULift.{v} (FunctionGraphSymbol L m τ)) with
       | Sum.inl R => .rel R.down
       | Sum.inr ⟨.mk f⟩ => .funGraph f) := rfl

/-- `unifyRelSymbol` sends `origRel R` to `UnifiedRelation.rel R`. -/
@[simp, grind =] lemma unifyRelSymbol_origRel {L : MSLanguage.{u, v, w} S} {m : ℕ}
    {τ : Fin m → S} (R : L.Relations m τ) :
    unifyRelSymbol (origRel R) = .rel R := rfl

/-- `unifyRelSymbol` sends `graphRel f` to `UnifiedRelation.funGraph f`. -/
@[simp, grind =] lemma unifyRelSymbol_graphRel {L : MSLanguage.{u, v, w} S} {n : ℕ}
    {σ : Fin n → S} {s : S} (f : L.Functions n σ s) :
    unifyRelSymbol (graphRel f) = .funGraph f := rfl

/-- Translates any bounded formula `ψ` in the relationalized multi-sorted language `L.relationalize`
to a relativized single-sorted bounded formula in `L.unifySorts` with free variables `Σ s, α s` and
bound-variable count `Γ.length`. -/
def unifyRelBoundedFormula {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} :
    ∀ {Γ : List S}, L.relationalize.MSBoundedFormula α Γ →
      L.unifySorts.BoundedFormula (Σ s, α s) Γ.length
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (unifyRelTerm t₁) (unifyRelTerm t₂)
  | _, .rel sym ts => .rel (unifyRelSymbol sym) (fun i ↦ unifyRelTerm (ts i))
  | _, .imp ψ₁ ψ₂ => .imp (unifyRelBoundedFormula ψ₁) (unifyRelBoundedFormula ψ₂)
  | Γ, .all s χ =>
    ∀' (FirstOrder.Language.Relations.boundedFormula₁
      (sortPredRel (L := L) s) &(Fin.last Γ.length) ⟹ unifyRelBoundedFormula χ)

/-- Definitional unfolding of `unifyRelBoundedFormula`. -/
lemma unifyRelBoundedFormula_def {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} {Γ : List S}
    (ψ : L.relationalize.MSBoundedFormula α Γ) :
    unifyRelBoundedFormula ψ =
      (match ψ with
       | .falsum => .falsum
       | .equal t₁ t₂ => .equal (unifyRelTerm t₁) (unifyRelTerm t₂)
       | .rel sym ts => .rel (unifyRelSymbol sym) (fun i ↦ unifyRelTerm (ts i))
       | .imp ψ₁ ψ₂ => .imp (unifyRelBoundedFormula ψ₁) (unifyRelBoundedFormula ψ₂)
       | @MSBoundedFormula.all _ _ _ Γ' s χ =>
         ∀' (FirstOrder.Language.Relations.boundedFormula₁
           (sortPredRel (L := L) s) &(Fin.last Γ'.length) ⟹ unifyRelBoundedFormula χ)) := by
  cases ψ <;> rfl

/-- `unifyRelBoundedFormula` preserves `⊥`. -/
@[simp, grind =] lemma unifyRelBoundedFormula_falsum {L : MSLanguage.{u, v, w} S}
    {α : S → Type z₁} {Γ : List S} :
    unifyRelBoundedFormula (.falsum : L.relationalize.MSBoundedFormula α Γ) = .falsum := rfl

/-- `unifyRelBoundedFormula` maps term equalities to unified term equalities. -/
@[simp, grind =] lemma unifyRelBoundedFormula_equal {L : MSLanguage.{u, v, w} S}
    {α : S → Type z₁} {Γ : List S} {s : S}
    (t₁ t₂ : L.relationalize.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    unifyRelBoundedFormula (.equal t₁ t₂) = .equal (unifyRelTerm t₁) (unifyRelTerm t₂) := rfl

/-- `unifyRelBoundedFormula` maps relational atoms via `unifyRelSymbol` and `unifyRelTerm`. -/
@[simp, grind =] lemma unifyRelBoundedFormula_rel {L : MSLanguage.{u, v, w} S}
    {α : S → Type z₁} {Γ : List S} {m : ℕ} {τ : Fin m → S}
    (sym : L.relationalize.Relations m τ)
    (ts : ∀ i : Fin m, L.relationalize.MSTerm (fun r ↦ α r ⊕ BVar Γ r) (τ i)) :
    unifyRelBoundedFormula (.rel sym ts) =
      .rel (unifyRelSymbol sym) (fun i ↦ unifyRelTerm (ts i)) := rfl

/-- `unifyRelBoundedFormula` commutes with implication. -/
@[simp, grind =] lemma unifyRelBoundedFormula_imp {L : MSLanguage.{u, v, w} S}
    {α : S → Type z₁} {Γ : List S} (ψ₁ ψ₂ : L.relationalize.MSBoundedFormula α Γ) :
    unifyRelBoundedFormula (.imp ψ₁ ψ₂) =
      .imp (unifyRelBoundedFormula ψ₁) (unifyRelBoundedFormula ψ₂) := rfl

/-- `unifyRelBoundedFormula` relativizes universal quantification at sort `s` by `sortPredRel s`. -/
@[simp, grind =] lemma unifyRelBoundedFormula_all {L : MSLanguage.{u, v, w} S}
    {α : S → Type z₁} {Γ : List S} (s : S) (χ : L.relationalize.MSBoundedFormula α (s :: Γ)) :
    unifyRelBoundedFormula (.all s χ) =
      ∀' (FirstOrder.Language.Relations.boundedFormula₁
        (sortPredRel (L := L) s) &(Fin.last Γ.length) ⟹ unifyRelBoundedFormula χ) := rfl

/-- Relativizes an arbitrary multi-sorted bounded formula `φ : L.MSBoundedFormula α Γ` into a
single-sorted `L.unifySorts`-bounded formula by composing `toRelationalFormula` with
`unifyRelBoundedFormula`. -/
def MSBoundedFormula.unifySorts {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} {Γ : List S}
    (φ : L.MSBoundedFormula α Γ) : L.unifySorts.BoundedFormula (Σ s, α s) Γ.length :=
  unifyRelBoundedFormula (toRelationalFormula φ)

/-- Definitional unfolding of `MSBoundedFormula.unifySorts`. -/
lemma MSBoundedFormula.unifySorts_def {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} {Γ : List S}
    (φ : L.MSBoundedFormula α Γ) :
    φ.unifySorts = unifyRelBoundedFormula (toRelationalFormula φ) := rfl

/-- Relativizes a multi-sorted sentence `σ : L.MSSentence` into a single-sorted sentence in
`L.unifySorts.Sentence`. -/
def MSSentence.unifySorts {L : MSLanguage.{u, v, w} S} (σ : L.MSSentence) :
    L.unifySorts.Sentence :=
  FirstOrder.Language.Formula.relabel (fun p : Σ _ : S, Empty ↦ p.2.elim)
    (MSBoundedFormula.unifySorts σ)

/-- Definitional unfolding of `MSSentence.unifySorts`. -/
lemma MSSentence.unifySorts_def {L : MSLanguage.{u, v, w} S} (σ : L.MSSentence) :
    MSSentence.unifySorts σ =
      FirstOrder.Language.Formula.relabel (fun p : Σ _ : S, Empty ↦ p.2.elim)
        (MSBoundedFormula.unifySorts σ) := rfl

/-- Relativizes a multi-sorted theory `T : L.MSTheory` into `L.unifySorts.Theory` as the image of
`T` under `MSSentence.unifySorts`. -/
def MSTheory.unifySorts {L : MSLanguage.{u, v, w} S} (T : L.MSTheory) : L.unifySorts.Theory :=
  MSSentence.unifySorts '' T

/-- Definitional unfolding of `MSTheory.unifySorts`. -/
lemma MSTheory.unifySorts_def {L : MSLanguage.{u, v, w} S} (T : L.MSTheory) :
    T.unifySorts = MSSentence.unifySorts '' T := rfl

/-- Membership characterization for `T.unifySorts`. -/
@[simp, grind =] lemma MSTheory.mem_unifySorts_iff {L : MSLanguage.{u, v, w} S} {T : L.MSTheory}
    {τ : L.unifySorts.Sentence} :
    τ ∈ T.unifySorts ↔ ∃ σ ∈ T, MSSentence.unifySorts σ = τ := Iff.rfl

/-- Every multi-sorted `L`-embedding `e : M ↪[L] N` induces a single-sorted
`L.unifySorts`-embedding `(Σ s, M s) ↪[L.unifySorts] (Σ s, N s)` sending `⟨s, a⟩` to
`⟨s, e s a⟩`. -/
def Embedding.unifySorts {L : MSLanguage.{u, v, w} S} {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (e : M ↪[L] N) :
    (Σ s, M s) ↪[L.unifySorts] (Σ s, N s) where
  toFun p := ⟨p.1, e p.1 p.2⟩
  inj' := by
    rintro ⟨s₁, a₁⟩ ⟨s₂, a₂⟩ h
    injection h with hs ha
    subst hs
    exact congrArg (Sigma.mk s₁) (e.injective s₁ (eq_of_heq ha))
  map_fun' {_} f _ := PEmpty.elim f
  map_rel' {m} sym x := by
    cases sym with
    | sortPred s => exact Iff.rfl
    | @rel k σ R =>
      rw [MSStructure.relMap_rel, MSStructure.relMap_rel]
      refine ⟨fun ⟨b, hb, hbx⟩ ↦ ?_, fun ⟨a, ha, hax⟩ ↦ ?_⟩
      · have hex : ∀ i : Fin m, ∃ aᵢ : M (σ i), x i = ⟨σ i, aᵢ⟩ ∧ b i = e (σ i) aᵢ := by
          intro i
          have hi := hbx i
          rcases x_i : x i with ⟨r, m₀⟩
          rw [Function.comp_apply, x_i] at hi
          change (⟨r, e r m₀⟩ : Σ t, N t) = ⟨σ i, b i⟩ at hi
          injection hi with hr hm
          subst hr
          exact ⟨m₀, rfl, (eq_of_heq hm).symm⟩
        choose a hxa hba using hex
        have hbeq : b = fun i ↦ e (σ i) (a i) := funext hba
        rw [hbeq, e.map_rel R a] at hb
        exact ⟨a, hb, hxa⟩
      · refine ⟨fun i ↦ e (σ i) (a i), (e.map_rel R a).mpr ha, fun i ↦ ?_⟩
        rw [Function.comp_apply, hax i]
    | @funGraph n σ s f =>
      rw [MSStructure.relMap_funGraph, MSStructure.relMap_funGraph]
      refine ⟨fun ⟨b, hbx, hby⟩ ↦ ?_, fun ⟨a, hax, hay⟩ ↦ ?_⟩
      · have hex : ∀ i : Fin n, ∃ aᵢ : M (σ i),
            x i.castSucc = ⟨σ i, aᵢ⟩ ∧ b i = e (σ i) aᵢ := by
          intro i
          have hi := hbx i
          rcases x_i : x i.castSucc with ⟨r, m₀⟩
          rw [Function.comp_apply, x_i] at hi
          change (⟨r, e r m₀⟩ : Σ t, N t) = ⟨σ i, b i⟩ at hi
          injection hi with hr hm
          subst hr
          exact ⟨m₀, rfl, (eq_of_heq hm).symm⟩
        choose a hxa hba using hex
        have hbeq : b = fun i ↦ e (σ i) (a i) := funext hba
        rcases x_last : x (Fin.last n) with ⟨r, y⟩
        rw [Function.comp_apply, x_last, hbeq, ← e.map_fun f a] at hby
        change (⟨r, e r y⟩ : Σ t, N t) = ⟨s, e s (MSStructure.funMap f a)⟩ at hby
        injection hby with hr hy
        subst hr
        have hyeq : y = MSStructure.funMap f a := e.injective r (eq_of_heq hy)
        exact ⟨a, hxa, congrArg (Sigma.mk r) hyeq⟩
      · refine ⟨fun i ↦ e (σ i) (a i), fun i ↦ ?_, ?_⟩
        · rw [Function.comp_apply, hax i]
        · rw [Function.comp_apply, hay]; exact congrArg (Sigma.mk s) (e.map_fun f a)

/-- Definitional unfolding of `Embedding.unifySorts`. -/
lemma Embedding.unifySorts_def {L : MSLanguage.{u, v, w} S} {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (e : M ↪[L] N) (p : Σ s, M s) :
    e.unifySorts p = ⟨p.1, e p.1 p.2⟩ := rfl

/-- Evaluation of `e.unifySorts` on `⟨s, a⟩`. -/
@[simp, grind =] lemma Embedding.unifySorts_apply {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    (e : M ↪[L] N) (s : S) (a : M s) :
    e.unifySorts ⟨s, a⟩ = ⟨s, e s a⟩ := rfl

/-- `Embedding.unifySorts` preserves the identity embedding. -/
@[simp, grind =] lemma Embedding.unifySorts_refl (L : MSLanguage.{u, v, w} S)
    (M : S → Type w₁) [L.MSStructure M] :
    (Embedding.refl L M).unifySorts =
      FirstOrder.Language.Embedding.refl L.unifySorts (Σ s, M s) := by
  apply FirstOrder.Language.Embedding.ext
  rintro ⟨s, a⟩; rfl

/-- `Embedding.unifySorts` preserves composition of embeddings. -/
@[simp, grind =] lemma Embedding.unifySorts_comp {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} {N : S → Type w₂} {P : S → Type w₃}
    [L.MSStructure M] [L.MSStructure N] [L.MSStructure P]
    (g : N ↪[L] P) (f : M ↪[L] N) :
    (g.comp f).unifySorts = g.unifySorts.comp f.unifySorts := by
  apply FirstOrder.Language.Embedding.ext
  rintro ⟨s, a⟩; rfl

/-- Every multi-sorted `L`-isomorphism `g : M ≃[L] N` induces a single-sorted
`L.unifySorts`-isomorphism `(Σ s, M s) ≃[L.unifySorts] (Σ s, N s)` sending `⟨s, a⟩` to
`⟨s, g s a⟩`. -/
def Equiv.unifySorts {L : MSLanguage.{u, v, w} S} {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (g : M ≃[L] N) :
    (Σ s, M s) ≃[L.unifySorts] (Σ s, N s) where
  toEquiv := _root_.Equiv.sigmaCongrRight fun s ↦ g.toEquiv s
  map_fun' {_} f _ := PEmpty.elim f
  map_rel' {_} sym x := g.toEmbedding.unifySorts.map_rel' sym x

/-- Definitional unfolding of the underlying equivalence of `Equiv.unifySorts`. -/
lemma Equiv.unifySorts_def {L : MSLanguage.{u, v, w} S} {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (g : M ≃[L] N) :
    g.unifySorts.toEquiv = _root_.Equiv.sigmaCongrRight fun s ↦ g.toEquiv s := rfl

/-- Evaluation of `g.unifySorts` on `⟨s, a⟩`. -/
@[simp, grind =] lemma Equiv.unifySorts_apply {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    (g : M ≃[L] N) (s : S) (a : M s) :
    g.unifySorts ⟨s, a⟩ = ⟨s, g s a⟩ := rfl

/-- Evaluation of `g.unifySorts.symm` on `⟨s, b⟩`. -/
@[simp, grind =] lemma Equiv.unifySorts_symm_apply {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    (g : M ≃[L] N) (s : S) (b : N s) :
    g.unifySorts.symm ⟨s, b⟩ = ⟨s, g.symm s b⟩ := rfl

/-- `Equiv.unifySorts` preserves the identity isomorphism. -/
@[simp, grind =] lemma Equiv.unifySorts_refl (L : MSLanguage.{u, v, w} S)
    (M : S → Type w₁) [L.MSStructure M] :
    (Equiv.refl L M).unifySorts =
      FirstOrder.Language.Equiv.refl L.unifySorts (Σ s, M s) := by
  apply FirstOrder.Language.Equiv.ext
  rintro ⟨s, a⟩; rfl

/-- `Equiv.unifySorts` commutes with taking inverses. -/
@[simp, grind =] lemma Equiv.unifySorts_symm {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N] (g : M ≃[L] N) :
    g.symm.unifySorts = g.unifySorts.symm := by
  apply FirstOrder.Language.Equiv.ext
  rintro ⟨s, b⟩; rfl

/-- `Equiv.unifySorts` preserves composition of isomorphisms. -/
@[simp, grind =] lemma Equiv.unifySorts_comp {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} {N : S → Type w₂} {P : S → Type w₃}
    [L.MSStructure M] [L.MSStructure N] [L.MSStructure P]
    (h : N ≃[L] P) (g : M ≃[L] N) :
    (h.comp g).unifySorts = h.unifySorts.comp g.unifySorts := by
  apply FirstOrder.Language.Equiv.ext
  rintro ⟨s, a⟩; rfl

private lemma sigma_initDepTuple_castSucc {M : S → Type w₁} :
    ∀ {n : ℕ} {σ : Fin n → S} {s : S}
      (zs : ∀ j : Fin (n + 1), M (appendOneSort σ s j)) (i : Fin n),
      (⟨appendOneSort σ s i.castSucc, zs i.castSucc⟩ : Σ r, M r) =
        ⟨σ i, initDepTuple zs i⟩
  | _ + 1, _, _, _, ⟨0, _⟩ => rfl
  | _ + 1, σ, s, zs, ⟨i + 1, hi⟩ =>
    sigma_initDepTuple_castSucc (σ := fun k ↦ σ k.succ) (s := s)
      (fun j ↦ zs j.succ) ⟨i, Nat.lt_of_succ_lt_succ hi⟩

private lemma sigma_lastDepTuple_last {M : S → Type w₁} :
    ∀ {n : ℕ} {σ : Fin n → S} {s : S}
      (zs : ∀ j : Fin (n + 1), M (appendOneSort σ s j)),
      (⟨appendOneSort σ s (Fin.last n), zs (Fin.last n)⟩ : Σ r, M r) =
        ⟨s, lastDepTuple zs⟩
  | 0, _, _, _ => rfl
  | n + 1, σ, s, zs => by
    change (⟨appendOneSort σ s (Fin.last n).succ, zs (Fin.last n).succ⟩ : Σ r, M r) =
      ⟨s, lastDepTuple (σ := fun k ↦ σ k.succ) (s := s) (fun j ↦ zs j.succ)⟩
    exact sigma_lastDepTuple_last (σ := fun k ↦ σ k.succ) (s := s) (fun j ↦ zs j.succ)

private lemma realize_unifyRelBoundedFormula_iff {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] {α : S → Type z₁} {Γ : List S}
    (ψ : L.relationalize.MSBoundedFormula α Γ)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    @MSBoundedFormula.Realize S L.relationalize M (relationalizeStructure L M) α Γ ψ v xs ↔
      (unifyRelBoundedFormula ψ).Realize
        (fun p : Σ s, α s ↦ (⟨p.1, v p.1 p.2⟩ : Σ s, M s))
        (fun i : Fin Γ.length ↦
          (⟨(BVar.finRevToSigma Γ i).1, xs (BVar.finRevToSigma Γ i).2⟩ : Σ s, M s)) := by
  let _ : L.relationalize.MSStructure M := relationalizeStructure L M
  induction ψ with
  | falsum => exact ⟨False.elim, False.elim⟩
  | @equal Γ' s t₁ t₂ =>
    rw [unifyRelBoundedFormula_equal, MSBoundedFormula.realize_equal]
    change _ = _ ↔
      FirstOrder.Language.Term.realize _ (unifyRelTerm t₁) =
        FirstOrder.Language.Term.realize _ (unifyRelTerm t₂)
    rw [realize_unifyRelTerm, realize_unifyRelTerm]
    exact ⟨congrArg (Sigma.mk s), fun h ↦ eq_of_heq (Sigma.mk.inj h).2⟩
  | @rel Γ' m τ sym ts =>
    rw [unifyRelBoundedFormula_rel, MSBoundedFormula.realize_rel]
    change _ ↔
      FirstOrder.Language.Structure.RelMap (L := L.unifySorts) (unifyRelSymbol sym)
        (fun i ↦ FirstOrder.Language.Term.realize _ (unifyRelTerm (ts i)))
    have hts : (fun i ↦ FirstOrder.Language.Term.realize
        (Sum.elim (fun p : Σ r, α r ↦ (⟨p.1, v p.1 p.2⟩ : Σ r, M r))
          (fun j : Fin Γ'.length ↦
            (⟨(BVar.finRevToSigma Γ' j).1, xs (BVar.finRevToSigma Γ' j).2⟩ : Σ r, M r)))
        (unifyRelTerm (ts i))) =
        fun i ↦ ⟨τ i, (ts i).realize (fun r ↦ Sum.elim (v r) (@xs r))⟩ :=
      funext fun i ↦ realize_unifyRelTerm v xs (ts i)
    rw [hts]
    cases sym with
    | inl R =>
      cases R with
      | up r₀ =>
        have hsym : (Sum.inl (ULift.up r₀) : L.relationalize.Relations m τ) = origRel r₀ := rfl
        rw [hsym, mem_relationalizeStructure_origRel, unifyRelSymbol_origRel,
          MSStructure.relMap_rel]
        refine ⟨fun h ↦ ⟨_, h, fun _ ↦ rfl⟩, fun ⟨a, ha, hax⟩ ↦ ?_⟩
        have heq : (fun i ↦ (ts i).realize (fun r ↦ Sum.elim (v r) (@xs r))) = a :=
          funext fun i ↦ eq_of_heq (Sigma.mk.inj (hax i)).2
        rwa [heq]
    | inr G =>
      cases G with
      | up g =>
        cases g with
        | @mk n σ s f =>
          have hsym : (Sum.inr (ULift.up (FunctionGraphSymbol.mk f)) :
              L.relationalize.Relations _ _) = graphRel f := rfl
          rw [hsym, mem_relationalizeStructure_graphRel, unifyRelSymbol_graphRel,
            MSStructure.relMap_funGraph]
          set zs : ∀ j : Fin (n + 1), M (appendOneSort σ s j) :=
            fun j ↦ (ts j).realize (fun r ↦ Sum.elim (v r) (@xs r))
          refine ⟨fun hfun ↦ ⟨initDepTuple zs, fun i ↦ sigma_initDepTuple_castSucc zs i, ?_⟩,
            fun ⟨a, hinit, hlast⟩ ↦ ?_⟩
          · rw [sigma_lastDepTuple_last zs, hfun]
          · have ha : initDepTuple zs = a := funext fun i ↦ by
              have hi := (sigma_initDepTuple_castSucc zs i).symm.trans (hinit i)
              exact eq_of_heq (Sigma.mk.inj hi).2
            have hl : lastDepTuple zs = MSStructure.funMap f a := by
              have h₀ := (sigma_lastDepTuple_last zs).symm.trans hlast
              exact eq_of_heq (Sigma.mk.inj h₀).2
            rw [ha, hl]
  | imp _ _ ih₁ ih₂ =>
    rw [unifyRelBoundedFormula_imp, MSBoundedFormula.realize_imp,
      FirstOrder.Language.BoundedFormula.realize_imp]
    exact imp_congr (ih₁ xs) (ih₂ xs)
  | @all Γ' s₀ χ ih =>
    rw [unifyRelBoundedFormula_all, MSBoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_all]
    refine ⟨fun hall z ↦ ?_, fun hall a ↦ ?_⟩
    · rw [FirstOrder.Language.BoundedFormula.realize_imp,
        @FirstOrder.Language.BoundedFormula.realize_rel₁ L.unifySorts, MSStructure.relMap_sortPred]
      intro hz
      rcases z with ⟨s, a⟩
      have hs : s = s₀ := by
        simpa [Fin.snoc_last] using hz
      subst hs
      rw [← BVar.finRevToSigma_cons a xs]
      exact (ih (BVar.cons a xs)).mp (hall a)
    · have hspec := hall ⟨s₀, a⟩
      rw [FirstOrder.Language.BoundedFormula.realize_imp,
        @FirstOrder.Language.BoundedFormula.realize_rel₁ L.unifySorts, MSStructure.relMap_sortPred,
        ← BVar.finRevToSigma_cons a xs] at hspec
      refine (ih (BVar.cons a xs)).mpr (hspec ?_)
      simp

/-- Unconditional relativized truth preservation for bounded formulas: `M` realizes a multi-sorted
bounded formula `φ` at `(v, xs)` if and only if `MSStructure.unifySorts L M` realizes `φ.unifySorts`
at the induced disjoint-union valuations (allowing empty sort carriers and empty total carriers). -/
theorem MSBoundedFormula.realize_unifySorts_iff {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] {α : S → Type z₁} {Γ : List S}
    (φ : L.MSBoundedFormula α Γ) (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    φ.Realize v xs ↔
      @FirstOrder.Language.BoundedFormula.Realize L.unifySorts (Σ s, M s)
        (MSStructure.unifySorts L M) (Σ s, α s) Γ.length φ.unifySorts
        (fun p ↦ ⟨p.1, v p.1 p.2⟩)
        (fun i ↦ ⟨(BVar.finRevToSigma Γ i).1, xs (BVar.finRevToSigma Γ i).2⟩) :=
  (realize_toRelationalFormula v φ xs).symm.trans
    (realize_unifyRelBoundedFormula_iff (toRelationalFormula φ) v xs)

/-- Unconditional relativized truth preservation for sentences: `MSStructure.unifySorts L M`
realizes `σ.unifySorts` if and only if `M ⊨ σ` (even when `Σ s, M s` is empty). -/
@[simp, grind =] theorem MSSentence.realize_unifySorts_iff {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] (σ : L.MSSentence) :
    @FirstOrder.Language.Sentence.Realize L.unifySorts (Σ s, M s)
      (MSStructure.unifySorts L M) σ.unifySorts ↔ M ⊨ σ := by
  rw [MSSentence.realize_iff,
    MSBoundedFormula.realize_unifySorts_iff σ (fun _ ↦ Empty.elim) BVar.elimNil,
    MSSentence.unifySorts_def, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.realize_relabel]
  have hbf := FirstOrder.Language.Formula.boundedFormula_realize_eq_realize
    (L := L.unifySorts) (M := Σ s, M s) (MSBoundedFormula.unifySorts σ)
    (fun p : Σ _ : S, Empty ↦ (⟨p.1, Empty.elim p.2⟩ : Σ s, M s))
    (fun i : Fin 0 ↦ i.elim0)
  have heq : (fun p : Σ _ : S, Empty ↦ (⟨p.1, Empty.elim p.2⟩ : Σ s, M s)) =
      ((default : Empty → Σ s, M s) ∘ fun p : Σ _ : S, Empty ↦ p.2.elim) :=
    funext fun p ↦ p.2.elim
  have hxs : (fun i : Fin ([] : List S).length ↦
      (⟨(BVar.finRevToSigma [] i).1, BVar.elimNil (BVar.finRevToSigma [] i).2⟩ : Σ s, M s)) =
      (fun i : Fin 0 ↦ i.elim0) :=
    funext fun i ↦ i.elim0
  rw [hxs, hbf, heq]

/-- Unconditional relativized truth preservation for theories: `M ⊨ T` if and only if every sentence
in `T.unifySorts` holds in `MSStructure.unifySorts L M`. -/
@[grind =] theorem MSTheory.models_unifySorts_iff {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] (T : L.MSTheory) :
    M ⊨ T ↔
      ∀ τ ∈ T.unifySorts,
        @FirstOrder.Language.Sentence.Realize L.unifySorts (Σ s, M s)
          (MSStructure.unifySorts L M) τ := by
  rw [MSTheory.models_iff]
  refine ⟨?_, fun hU σ hσ ↦
    (MSSentence.realize_unifySorts_iff σ).mp (hU σ.unifySorts ⟨σ, hσ, rfl⟩)⟩
  rintro hM _ ⟨σ, hσ, rfl⟩
  exact (MSSentence.realize_unifySorts_iff σ).mpr (hM σ hσ)

end FirstOrder.MSLanguage
