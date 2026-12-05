module

public import PaperLib.Logic.MatrixLogic.Consequence

import Mathlib.Topology.Constructions

/-!
# Partial Nondeterministic Matrices, Finitary Companions, and Expansions

General theory of partial nondeterministic matrices (PNmatrices) over arbitrary algebraic
signatures `L : FirstOrder.Language`, including multialgebras, multihomomorphisms, valuations,
valuation extension lemmas for total multialgebras, refinement antitonicity, Tychonoff compactness
for finite PNmatrices, finitary companions and classes of consequence relations, conservative
expansions, and self-extensionality. All results are proved under standard Lean axioms.

## Main declarations

- `MatrixLogic.MultiStructure`, `MatrixLogic.MultiStructure.IsDeterministic`,
  `MatrixLogic.MultiStructure.IsTotal`, `MatrixLogic.MultiStructure.ofStructure`,
  `MatrixLogic.MultiHom`, `MatrixLogic.MultiStructure.IsValuation`,
  `MatrixLogic.MultiStructure.exists_isValuation_extending_var`,
  `MatrixLogic.MultiStructure.exists_isValuation_extending_bin`:
  multialgebras, multihomomorphisms, valuations, and valuation extension lemmas for total
  multialgebras.
- `MatrixLogic.PNMatrix`, `MatrixLogic.PNMatrix.ofLogicalMatrix`,
  `MatrixLogic.PNMatrix.IsRefinement`, `MatrixLogic.PNMatrix.setSetRel`,
  `MatrixLogic.PNMatrix.setFmlaRel`, `MatrixLogic.PNMatrix.setSetRel_finitary`,
  `MatrixLogic.PNMatrix.isSetSetLogic_setSetRel`,
  `MatrixLogic.PNMatrix.isSetFmlaLogic_setFmlaRel`:
  PNmatrices, refinement antitonicity, and Tychonoff compactness for finite PNmatrices.
- `MatrixLogic.IsFinitarySetSet`, `MatrixLogic.finitaryCompanion`,
  `MatrixLogic.isSetSetLogic_finitaryCompanion`, `MatrixLogic.isFinitarySetSet_iInter`,
  `MatrixLogic.classSetSetRel`, `MatrixLogic.classSetFmlaRel`,
  `MatrixLogic.mapTermSet`, `MatrixLogic.IsExpansion`,
  `MatrixLogic.IsConservativeExpansion`, `MatrixLogic.IsConservativeExpansionSetFmla`,
  `MatrixLogic.logEquivSetSet`, `MatrixLogic.logEquivSetFmla`,
  `MatrixLogic.IsSelfExtensionalSetSet`, `MatrixLogic.IsSelfExtensionalSetFmla`:
  finitary companions, finite intersections, conservative expansions, and self-extensionality.
-/

public section

universe u v w w₁ w₂

open FirstOrder FirstOrder.Language

namespace MatrixLogic

/-! ### 1. Multialgebras (`MultiStructure`) and PNmatrices (`PNMatrix`) -/

section Multialgebras

/-- A partial nondeterministic algebra (multialgebra) over `L : Language.{u, v}` on carrier
`A : Type w`, interpreting each `n`-ary function symbol as a set-valued operation. -/
class MultiStructure (L : Language.{u, v}) (A : Type w) where
  /-- Multivalued interpretation of `n`-ary function symbols. -/
  multiFunMap : ∀ {n : ℕ}, L.Functions n → (Fin n → A) → Set A

variable {L : Language.{u, v}} {A : Type w}

/-- A multialgebra is *deterministic* if every operation produces a singleton on every tuple. -/
def MultiStructure.IsDeterministic (L : Language.{u, v}) (A : Type w) [MultiStructure L A] :
    Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → A), ∃ x : A, MultiStructure.multiFunMap f a = {x}

/-- Definitional expansion of `MultiStructure.IsDeterministic`. -/
theorem MultiStructure.isDeterministic_def (L : Language.{u, v}) (A : Type w) [MultiStructure L A] :
    MultiStructure.IsDeterministic L A =
      ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → A),
        ∃ x : A, MultiStructure.multiFunMap f a = {x} := by rfl

/-- Characterization of `MultiStructure.IsDeterministic`. -/
@[simp, grind =]
theorem MultiStructure.isDeterministic_iff (L : Language.{u, v}) (A : Type w) [MultiStructure L A] :
    MultiStructure.IsDeterministic L A ↔
      ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → A),
        ∃ x : A, MultiStructure.multiFunMap f a = {x} := by rfl

/-- A multialgebra is *total* if every operation produces a nonempty set on every input tuple. -/
def MultiStructure.IsTotal (L : Language.{u, v}) (A : Type w) [MultiStructure L A] : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → A), (MultiStructure.multiFunMap f a).Nonempty

/-- Definitional expansion of `MultiStructure.IsTotal`. -/
theorem MultiStructure.isTotal_def (L : Language.{u, v}) (A : Type w) [MultiStructure L A] :
    MultiStructure.IsTotal L A =
      ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → A),
        (MultiStructure.multiFunMap f a).Nonempty := by rfl

/-- Characterization of `MultiStructure.IsTotal`. -/
@[simp, grind =]
theorem MultiStructure.isTotal_iff (L : Language.{u, v}) (A : Type w) [MultiStructure L A] :
    MultiStructure.IsTotal L A ↔
      ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → A),
        (MultiStructure.multiFunMap f a).Nonempty := by rfl

/-- Every deterministic multialgebra is total. -/
theorem MultiStructure.IsDeterministic.isTotal {L : Language.{u, v}} {A : Type w}
    [MultiStructure L A] (hdet : MultiStructure.IsDeterministic L A) :
    MultiStructure.IsTotal L A := by
  intro n f a; obtain ⟨x, hx⟩ := hdet f a; exact ⟨x, hx.symm ▸ Set.mem_singleton x⟩

/-- Explicit conversion of an ordinary `L.Structure A` into a deterministic `MultiStructure L A`.
Kept as a `def` rather than a global instance to avoid typeclass diamonds. -/
@[instance_reducible]
def MultiStructure.ofStructure (L : Language.{u, v}) (A : Type w) [L.Structure A] :
    MultiStructure L A where
  multiFunMap f a := {Structure.funMap (M := A) f a}

/-- Definitional expansion of `MultiStructure.ofStructure`. -/
theorem MultiStructure.ofStructure_def (L : Language.{u, v}) (A : Type w) [L.Structure A] :
    MultiStructure.ofStructure L A = ⟨fun f a ↦ {Structure.funMap (M := A) f a}⟩ := by rfl

/-- Multivalued operation map of `MultiStructure.ofStructure`. -/
@[simp, grind =]
theorem MultiStructure.multiFunMap_ofStructure [L.Structure A] {n : ℕ} (f : L.Functions n)
    (a : Fin n → A) :
    @MultiStructure.multiFunMap L A (MultiStructure.ofStructure L A) n f a =
      {Structure.funMap f a} := by rfl

/-- Any multialgebra induced by an ordinary `L.Structure A` is deterministic. -/
theorem MultiStructure.isDeterministic_ofStructure (L : Language.{u, v}) (A : Type w)
    [L.Structure A] :
    @MultiStructure.IsDeterministic L A (MultiStructure.ofStructure L A) := by
  intro n f a; exact ⟨Structure.funMap f a, rfl⟩

/-- Any multialgebra induced by an ordinary `L.Structure A` is total. -/
theorem MultiStructure.isTotal_ofStructure (L : Language.{u, v}) (A : Type w) [L.Structure A] :
    @MultiStructure.IsTotal L A (MultiStructure.ofStructure L A) :=
  @MultiStructure.IsDeterministic.isTotal L A (MultiStructure.ofStructure L A)
    (MultiStructure.isDeterministic_ofStructure L A)

/-- Canonical trivial `MultiStructure` on `PUnit`. -/
@[instance_reducible]
instance MultiStructure.instPUnit (L : Language.{u, v}) : MultiStructure L PUnit :=
  MultiStructure.ofStructure L PUnit

/-- Evaluation of `multiFunMap` on `PUnit`. -/
theorem MultiStructure.multiFunMap_punit (L : Language.{u, v}) {n : ℕ} (f : L.Functions n)
    (a : Fin n → PUnit) : MultiStructure.multiFunMap f a = {PUnit.unit} := by rfl

/-- A homomorphism between two `L`-multialgebras preserving set-valued operations forward:
`toFun '' multiFunMap f a ⊆ multiFunMap f (toFun ∘ a)`. -/
structure MultiHom (L : Language.{u, v}) (A : Type w₁) (B : Type w₂)
    [MultiStructure L A] [MultiStructure L B] where
  /-- Underlying function of the multihomomorphism. -/
  toFun : A → B
  /-- Forward preservation of multivalued operations. -/
  map_multiFun' : ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → A) (y : A),
    y ∈ MultiStructure.multiFunMap f a → toFun y ∈ MultiStructure.multiFunMap f (toFun ∘ a)

namespace MultiHom

/-- Identity multihomomorphism on a multialgebra. -/
def id (L : Language.{u, v}) (A : Type w) [MultiStructure L A] : MultiHom L A A where
  toFun a := by let _ := L; let _ := A; exact a
  map_multiFun' _ _ _ hy := hy

/-- Definitional expansion of `MultiHom.id`. -/
theorem id_def (L : Language.{u, v}) (A : Type w) [MultiStructure L A] :
    MultiHom.id L A = ⟨fun a ↦ a, fun _ _ _ hy ↦ hy⟩ := by rfl

variable {B : Type w₁} {C : Type w₂}
variable [MultiStructure L A] [MultiStructure L B] [MultiStructure L C]

/-- `FunLike` instance for `MultiHom`. -/
instance instFunLike : FunLike (MultiHom L A B) A B where
  coe h := h.toFun
  coe_injective h₁ h₂ h := by cases h₁; cases h₂; congr

/-- Extensionality for `MultiHom`. -/
@[ext]
theorem ext {h₁ h₂ : MultiHom L A B} (h : ∀ a : A, h₁ a = h₂ a) : h₁ = h₂ :=
  DFunLike.ext h₁ h₂ h

/-- Forward preservation of multivalued operations along a `MultiHom`. -/
theorem map_multiFun (h : MultiHom L A B) {n : ℕ} (f : L.Functions n) (a : Fin n → A) {y : A}
    (hy : y ∈ MultiStructure.multiFunMap f a) :
    h y ∈ MultiStructure.multiFunMap f (h ∘ a) :=
  h.map_multiFun' f a y hy

/-- Evaluation of `MultiHom.id`. -/
@[simp, grind =]
theorem id_apply (a : A) : MultiHom.id L A a = a := by rfl

/-- Composition of multihomomorphisms. -/
def comp (g : MultiHom L B C) (h : MultiHom L A B) : MultiHom L A C where
  toFun := g ∘ h
  map_multiFun' f a _ hy := g.map_multiFun f (h ∘ a) (h.map_multiFun f a hy)

/-- Definitional expansion of `MultiHom.comp`. -/
theorem comp_def (g : MultiHom L B C) (h : MultiHom L A B) :
    g.comp h = ⟨g ∘ h, fun f a _ hy ↦ g.map_multiFun f (h ∘ a) (h.map_multiFun f a hy)⟩ := by rfl

/-- Evaluation of `MultiHom.comp`. -/
@[simp, grind =]
theorem comp_apply (g : MultiHom L B C) (h : MultiHom L A B) (a : A) :
    g.comp h a = g (h a) := by rfl

end MultiHom

/-- A map `v : L.Term P → A` is a *valuation* in `[MultiStructure L A]` if
`v (func f ts) ∈ multiFunMap f (fun i ↦ v (ts i))` for every operation symbol `f`. -/
def MultiStructure.IsValuation {P : Type*} [MultiStructure L A] (v : L.Term P → A) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term P),
    v (Term.func f ts) ∈ MultiStructure.multiFunMap f (fun i ↦ v (ts i))

/-- Definitional expansion of `MultiStructure.IsValuation`. -/
theorem MultiStructure.isValuation_def {P : Type*} [MultiStructure L A] (v : L.Term P → A) :
    MultiStructure.IsValuation v =
      ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term P),
        v (Term.func f ts) ∈ MultiStructure.multiFunMap f (fun i ↦ v (ts i)) := by rfl

/-- Characterization of `MultiStructure.IsValuation`. -/
@[simp, grind =]
theorem MultiStructure.isValuation_iff {P : Type*} [MultiStructure L A] (v : L.Term P → A) :
    MultiStructure.IsValuation v ↔
      ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term P),
        v (Term.func f ts) ∈ MultiStructure.multiFunMap f (fun i ↦ v (ts i)) := by rfl

/-- Composing a valuation with a `MultiHom` yields a valuation in the target multialgebra. -/
theorem MultiHom.comp_isValuation {B : Type w₁} {P : Type*}
    [MultiStructure L A] [MultiStructure L B]
    (h : MultiHom L A B) {v : L.Term P → A} (hv : MultiStructure.IsValuation v) :
    MultiStructure.IsValuation (h ∘ v) := by
  intro n f ts; exact h.map_multiFun f (fun i ↦ v (ts i)) (hv f ts)

/-- Precomposing a valuation with a syntactic term substitution yields a valuation. -/
theorem MultiStructure.isValuation_comp_subst {P Q : Type*} [MultiStructure L A]
    {v : L.Term Q → A} (hv : MultiStructure.IsValuation v) (σ : P → L.Term Q) :
    MultiStructure.IsValuation (fun t : L.Term P ↦ v (t.subst σ)) := by
  intro n f ts; exact hv f (fun i ↦ (ts i).subst σ)

/-- Over a deterministic multialgebra induced by `L.Structure A`, valuations are precisely term
realizations `t ↦ t.realize (v ∘ Term.var)`. -/
theorem MultiStructure.isValuation_ofStructure_iff {P : Type*} [L.Structure A]
    (v : L.Term P → A) :
    @MultiStructure.IsValuation L A P (MultiStructure.ofStructure L A) v ↔
      v = fun t ↦ t.realize (v ∘ Term.var) := by
  constructor
  · intro hv; funext t
    induction t with
    | var p => rfl
    | func f ts ih =>
      have hmem := hv f ts
      rw [MultiStructure.multiFunMap_ofStructure, Set.mem_singleton_iff] at hmem
      simp only [Term.realize_func, hmem]
      exact congrArg (Structure.funMap f) (funext ih)
  · intro hv n f ts
    rw [MultiStructure.multiFunMap_ofStructure, Set.mem_singleton_iff,
      congrFun hv (Term.func f ts), Term.realize_func]
    exact congrArg (Structure.funMap f) (funext fun i ↦ (congrFun hv (ts i)).symm)

private noncomputable def extendVarAux {P : Type*} [MultiStructure L A]
    (htot : MultiStructure.IsTotal L A) (g : P → A) : L.Term P → A
  | .var p => g p
  | .func f ts => (htot f fun i ↦ extendVarAux htot g (ts i)).choose

/-- Extension lemma for total multialgebras: every variable assignment `g : P → A` extends to a
valuation `v : L.Term P → A`. -/
theorem MultiStructure.exists_isValuation_extending_var {P : Type*} [MultiStructure L A]
    (htot : MultiStructure.IsTotal L A) (g : P → A) :
    ∃ v : L.Term P → A, MultiStructure.IsValuation v ∧ ∀ p : P, v (Term.var p) = g p := by
  refine ⟨extendVarAux htot g, ?_, fun _ ↦ rfl⟩
  intro n f ts; exact (htot f fun i ↦ extendVarAux htot g (ts i)).choose_spec

private noncomputable def extendBinAux {P : Type*} [MultiStructure L A]
    (htot : MultiStructure.IsTotal L A) (f : L.Functions 2) (p q : P) (a b c : A) :
    L.Term P → A
  | .var x => by classical exact if x = p then a else b
  | .func f' ts => by
      classical
      exact if Term.func f' ts = Term.func f ![Term.var p, Term.var q] then c
        else (htot f' fun i ↦ extendBinAux htot f p q a b c (ts i)).choose

/-- Binary extension lemma for total multialgebras: given distinct variables `p ≠ q`, a binary
operation `f : L.Functions 2`, and `c ∈ multiFunMap f ![a, b]`, there exists a valuation assigning
`a` to `var p`, `b` to `var q`, and `c` to `func f ![var p, var q]`. -/
theorem MultiStructure.exists_isValuation_extending_bin {P : Type*} [MultiStructure L A]
    (htot : MultiStructure.IsTotal L A) (f : L.Functions 2) {p q : P} (hpq : p ≠ q)
    {a b c : A} (hc : c ∈ MultiStructure.multiFunMap f ![a, b]) :
    ∃ v : L.Term P → A, MultiStructure.IsValuation v ∧
      v (Term.var p) = a ∧ v (Term.var q) = b ∧
      v (Term.func f ![Term.var p, Term.var q]) = c := by
  classical
  let v := extendBinAux htot f p q a b c
  have hvp : v (Term.var p) = a := by simp [v, extendBinAux]
  have hvq : v (Term.var q) = b := by simp [v, extendBinAux, hpq.symm]
  have hvf : v (Term.func f ![Term.var p, Term.var q]) = c := by simp [v, extendBinAux]
  refine ⟨v, ?_, hvp, hvq, hvf⟩
  intro n f' ts
  change (if Term.func f' ts = Term.func f ![Term.var p, Term.var q] then c
    else (htot f' fun i ↦ v (ts i)).choose) ∈ MultiStructure.multiFunMap f' (fun i ↦ v (ts i))
  split_ifs with heq
  · cases heq
    have hargs : (fun i : Fin 2 ↦ v (![Term.var p, Term.var q] i)) = ![a, b] := by
      funext i; fin_cases i
      · exact hvp
      · exact hvq
    rw [hargs]; exact hc
  · exact (htot f' fun i ↦ v (ts i)).choose_spec

/-- A partial nondeterministic matrix (PNmatrix) `⟨A, D⟩` over signature `L`, consisting of a
multialgebra on a nonempty carrier `A` and a set of designated truth values `designated`. -/
@[ext]
structure PNMatrix (L : Language.{u, v}) (A : Type w) [MultiStructure L A] [Nonempty A] where
  /-- Set of designated truth values $D \subseteq A$. -/
  designated : Set A

/-- Explicit lift of a deterministic `LogicalMatrix L A` to a `PNMatrix L A` over
`MultiStructure.ofStructure L A`. -/
def PNMatrix.ofLogicalMatrix [L.Structure A] [Nonempty A] (M : LogicalMatrix L A) :
    @PNMatrix L A (MultiStructure.ofStructure L A) _ :=
  @PNMatrix.mk L A (MultiStructure.ofStructure L A) _ M.designated

/-- Definitional expansion of `PNMatrix.ofLogicalMatrix`. -/
theorem PNMatrix.ofLogicalMatrix_def [L.Structure A] [Nonempty A] (M : LogicalMatrix L A) :
    PNMatrix.ofLogicalMatrix M =
      @PNMatrix.mk L A (MultiStructure.ofStructure L A) _ M.designated := by rfl

/-- Designated values of `PNMatrix.ofLogicalMatrix M` coincide with `M.designated`. -/
@[simp, grind =]
theorem PNMatrix.designated_ofLogicalMatrix [L.Structure A] [Nonempty A] (M : LogicalMatrix L A) :
    @PNMatrix.designated L A (MultiStructure.ofStructure L A) _ (PNMatrix.ofLogicalMatrix M) =
      M.designated := by rfl

/-- Refinement order between two PNmatrices on the same carrier `A`. -/
def PNMatrix.IsRefinement [Nonempty A] {s₁ s₂ : MultiStructure L A}
    (M₁ : @PNMatrix L A s₁ _) (M₂ : @PNMatrix L A s₂ _) : Prop :=
  @PNMatrix.designated L A s₁ _ M₁ = @PNMatrix.designated L A s₂ _ M₂ ∧
    ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → A),
      @MultiStructure.multiFunMap L A s₁ n f a ⊆ @MultiStructure.multiFunMap L A s₂ n f a

/-- Definitional expansion of `PNMatrix.IsRefinement`. -/
theorem PNMatrix.isRefinement_def [Nonempty A] {s₁ s₂ : MultiStructure L A}
    (M₁ : @PNMatrix L A s₁ _) (M₂ : @PNMatrix L A s₂ _) :
    M₁.IsRefinement M₂ =
      (@PNMatrix.designated L A s₁ _ M₁ = @PNMatrix.designated L A s₂ _ M₂ ∧
        ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → A),
          @MultiStructure.multiFunMap L A s₁ n f a ⊆ @MultiStructure.multiFunMap L A s₂ n f a) := by
  rfl

/-- Characterization of `PNMatrix.IsRefinement`. -/
@[simp, grind =]
theorem PNMatrix.isRefinement_iff [Nonempty A] {s₁ s₂ : MultiStructure L A}
    (M₁ : @PNMatrix L A s₁ _) (M₂ : @PNMatrix L A s₂ _) :
    M₁.IsRefinement M₂ ↔
      @PNMatrix.designated L A s₁ _ M₁ = @PNMatrix.designated L A s₂ _ M₂ ∧
        ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → A),
          @MultiStructure.multiFunMap L A s₁ n f a ⊆ @MultiStructure.multiFunMap L A s₂ n f a := by
  rfl

/-- Every PNmatrix refines itself. -/
theorem PNMatrix.IsRefinement.refl [Nonempty A] {s : MultiStructure L A} (M : @PNMatrix L A s _) :
    M.IsRefinement M :=
  ⟨rfl, fun _ _ _ h ↦ h⟩

section PNMatrixSemantics

variable [MultiStructure L A] [Nonempty A] {P : Type*}

/-- $\textsc{Set-Set}$ consequence relation $\rhd_{\mathbb{M}}$ induced by a PNmatrix `M`. -/
def PNMatrix.setSetRel (M : PNMatrix L A) (P : Type*) : SetSetRelation L P :=
  fun Γ Δ ↦
    ∀ v : L.Term P → A, MultiStructure.IsValuation v →
      (∀ γ ∈ Γ, v γ ∈ M.designated) → ∃ δ ∈ Δ, v δ ∈ M.designated

/-- Definitional expansion of `PNMatrix.setSetRel`. -/
theorem PNMatrix.setSetRel_def (M : PNMatrix L A) (P : Type*) :
    M.setSetRel P = fun Γ Δ ↦
      ∀ v : L.Term P → A, MultiStructure.IsValuation v →
        (∀ γ ∈ Γ, v γ ∈ M.designated) → ∃ δ ∈ Δ, v δ ∈ M.designated := by rfl

/-- Valuation characterization of `PNMatrix.setSetRel`. -/
@[simp, grind =]
theorem PNMatrix.setSetRel_iff (M : PNMatrix L A) {Γ Δ : Set (L.Term P)} :
    M.setSetRel P Γ Δ ↔
      ∀ v : L.Term P → A, MultiStructure.IsValuation v →
        (∀ γ ∈ Γ, v γ ∈ M.designated) → ∃ δ ∈ Δ, v δ ∈ M.designated := by rfl

/-- $\textsc{Set-Fmla}$ consequence relation $\vdash_{\mathbb{M}}$ induced by a PNmatrix `M`. -/
def PNMatrix.setFmlaRel (M : PNMatrix L A) (P : Type*) : SetFmlaRelation L P :=
  fun Γ φ ↦
    ∀ v : L.Term P → A, MultiStructure.IsValuation v →
      (∀ γ ∈ Γ, v γ ∈ M.designated) → v φ ∈ M.designated

/-- Definitional expansion of `PNMatrix.setFmlaRel`. -/
theorem PNMatrix.setFmlaRel_def (M : PNMatrix L A) (P : Type*) :
    M.setFmlaRel P = fun Γ φ ↦
      ∀ v : L.Term P → A, MultiStructure.IsValuation v →
        (∀ γ ∈ Γ, v γ ∈ M.designated) → v φ ∈ M.designated := by rfl

/-- Valuation characterization of `PNMatrix.setFmlaRel`. -/
@[simp, grind =]
theorem PNMatrix.setFmlaRel_iff (M : PNMatrix L A) {Γ : Set (L.Term P)} {φ : L.Term P} :
    M.setFmlaRel P Γ φ ↔
      ∀ v : L.Term P → A, MultiStructure.IsValuation v →
        (∀ γ ∈ Γ, v γ ∈ M.designated) → v φ ∈ M.designated := by rfl

/-- The $\textsc{Set-Fmla}$ companion of `M.setSetRel P` coincides with `M.setFmlaRel P`. -/
@[simp]
theorem PNMatrix.setSetCompanion_setSetRel (M : PNMatrix L A) :
    setSetCompanion (M.setSetRel P) = M.setFmlaRel P := by
  ext Γ φ
  simp only [setSetCompanion_iff, PNMatrix.setSetRel_iff, Set.mem_singleton_iff,
    exists_eq_left, PNMatrix.setFmlaRel_iff]

/-- PNmatrix $\textsc{Set-Set}$ consequence satisfies Overlap `(O)`. -/
theorem PNMatrix.setSetRel_overlap (M : PNMatrix L A) {Γ Δ : Set (L.Term P)}
    (h : (Γ ∩ Δ).Nonempty) : M.setSetRel P Γ Δ := by
  intro v _ hv; rcases h with ⟨φ, hφΓ, hφΔ⟩; exact ⟨φ, hφΔ, hv φ hφΓ⟩

/-- PNmatrix $\textsc{Set-Set}$ consequence satisfies Dilution `(D)`. -/
theorem PNMatrix.setSetRel_dilution (M : PNMatrix L A) {Γ Γ' Δ Δ' : Set (L.Term P)}
    (h : M.setSetRel P Γ Δ) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') : M.setSetRel P Γ' Δ' := by
  intro v hv hΓ'
  obtain ⟨δ, hδΔ, hδD⟩ := h v hv fun γ hγ ↦ hΓ' γ (hΓ hγ)
  exact ⟨δ, hΔ hδΔ, hδD⟩

/-- PNmatrix $\textsc{Set-Set}$ consequence satisfies Cut `(C)`. -/
theorem PNMatrix.setSetRel_cut (M : PNMatrix L A) {Γ Δ : Set (L.Term P)}
    (h : ∀ Λ : Set (L.Term P), M.setSetRel P (Λ ∪ Γ) (Δ ∪ Λᶜ)) : M.setSetRel P Γ Δ := by
  intro v hv hΓ
  let Λ : Set (L.Term P) := {φ | v φ ∈ M.designated}
  obtain ⟨δ, hδΔ | hδnΛ, hδD⟩ := h Λ v hv fun φ hφ ↦ hφ.elim id (hΓ φ)
  · exact ⟨δ, hδΔ, hδD⟩
  · exact False.elim (hδnΛ hδD)

/-- PNmatrix $\textsc{Set-Set}$ consequence satisfies Substitution-invariance `(S)`. -/
theorem PNMatrix.setSetRel_subst (M : PNMatrix L A) {Γ Δ : Set (L.Term P)}
    (σ : P → L.Term P) (h : M.setSetRel P Γ Δ) :
    M.setSetRel P ((fun φ ↦ φ.subst σ) '' Γ) ((fun φ ↦ φ.subst σ) '' Δ) := by
  intro v hv hΓ
  obtain ⟨δ, hδΔ, hδD⟩ := h (fun t ↦ v (t.subst σ))
    (MultiStructure.isValuation_comp_subst hv σ) fun γ hγ ↦ hΓ (γ.subst σ) ⟨γ, hγ, rfl⟩
  exact ⟨δ.subst σ, ⟨δ, hδΔ, rfl⟩, hδD⟩

/-- Every finite PNmatrix induces a finitary $\textsc{Set-Set}$ consequence relation `(F)` by
Tychonoff compactness on the closed subspace of valuations in the discrete product
`L.Term P → A`. -/
theorem PNMatrix.setSetRel_finitary [Finite A] (M : PNMatrix L A)
    {Γ Δ : Set (L.Term P)} (h : M.setSetRel P Γ Δ) :
    ∃ Γ₀ Δ₀ : Finset (L.Term P), ↑Γ₀ ⊆ Γ ∧ ↑Δ₀ ⊆ Δ ∧ M.setSetRel P ↑Γ₀ ↑Δ₀ := by
  classical
  let _ : TopologicalSpace A := ⊥
  have _ : DiscreteTopology A := ⟨rfl⟩
  have _ : CompactSpace (L.Term P → A) := Pi.compactSpace
  let V : Set (L.Term P → A) := {v | MultiStructure.IsValuation v}
  have hV_closed : IsClosed V := by
    have hEq : V = ⋂ p : Σ n : ℕ, L.Functions n × (Fin n → L.Term P),
        {v : L.Term P → A | v (Term.func p.2.1 p.2.2) ∈
          MultiStructure.multiFunMap p.2.1 (fun i ↦ v (p.2.2 i))} := by
      ext v
      simp only [V, Set.mem_ofPred_eq, MultiStructure.isValuation_iff, Set.mem_iInter,
        Sigma.forall, Prod.forall]
    rw [hEq]
    refine isClosed_iInter fun ⟨n, f, ts⟩ ↦ ?_
    let evalMap : (L.Term P → A) → A × (Fin n → A) :=
      fun v ↦ (v (Term.func f ts), fun i ↦ v (ts i))
    have hcont : Continuous evalMap :=
      (continuous_apply (Term.func f ts)).prodMk (continuous_pi fun i ↦ continuous_apply (ts i))
    change IsClosed (evalMap ⁻¹' {q : A × (Fin n → A) | q.1 ∈ MultiStructure.multiFunMap f q.2})
    exact (isClosed_discrete _).preimage hcont
  let I := Γ ⊕ Δ
  let F : I → Set (L.Term P → A) :=
    Sum.elim (fun γ : Γ ↦ {v | v γ.1 ∈ M.designated}) (fun δ : Δ ↦ {v | v δ.1 ∉ M.designated})
  have hF_closed : ∀ i : I, IsClosed (F i) := by
    rintro (⟨γ, _⟩ | ⟨δ, _⟩)
    · change IsClosed ((fun v : L.Term P → A ↦ v γ) ⁻¹' M.designated)
      exact (isClosed_discrete M.designated).preimage (continuous_apply γ)
    · change IsClosed ((fun v : L.Term P → A ↦ v δ) ⁻¹' M.designatedᶜ)
      exact (isClosed_discrete M.designatedᶜ).preimage (continuous_apply δ)
  have hdisj : Disjoint V (⋂ i : I, F i) := by
    rw [Set.disjoint_iff_inter_eq_empty]; ext v
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hvV, hvI⟩
    obtain ⟨δ, hδΔ, hδD⟩ := h v hvV fun γ hγ ↦ hvI (Sum.inl ⟨γ, hγ⟩)
    exact hvI (Sum.inr ⟨δ, hδΔ⟩) hδD
  obtain ⟨s, hs⟩ := hV_closed.isCompact.elim_finite_subfamily_closed F hF_closed hdisj
  let Γ₀ : Finset (L.Term P) := (s.filterMap (Sum.elim some fun _ ↦ none) (by
    intro a b _ _; cases a <;> cases b <;> simp_all)).map ⟨Subtype.val, Subtype.val_injective⟩
  let Δ₀ : Finset (L.Term P) := (s.filterMap (Sum.elim (fun _ ↦ none) some) (by
    intro a b _ _; cases a <;> cases b <;> simp_all)).map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨Γ₀, Δ₀, ?_, ?_, ?_⟩
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_filterMap,
      Function.Embedding.coeFn_mk, Γ₀] at hφ
    rcases hφ with ⟨⟨γ, hγ⟩, ⟨_, _, _⟩, rfl⟩; exact hγ
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_filterMap,
      Function.Embedding.coeFn_mk, Δ₀] at hφ
    rcases hφ with ⟨⟨δ, hδ⟩, ⟨_, _, _⟩, rfl⟩; exact hδ
  · intro v hv hvΓ₀
    by_contra hnot; push Not at hnot
    have hvmem : v ∈ V ∩ ⋂ i ∈ s, F i := by
      refine ⟨hv, Set.mem_iInter₂.mpr fun i his ↦ ?_⟩
      rcases i with ⟨γ, hγ⟩ | ⟨δ, hδ⟩
      · refine hvΓ₀ γ ?_
        simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_filterMap,
          Function.Embedding.coeFn_mk, Γ₀]
        exact ⟨⟨γ, hγ⟩, ⟨Sum.inl ⟨γ, hγ⟩, his, rfl⟩, rfl⟩
      · refine hnot δ ?_
        simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_filterMap,
          Function.Embedding.coeFn_mk, Δ₀]
        exact ⟨⟨δ, hδ⟩, ⟨Sum.inr ⟨δ, hδ⟩, his, rfl⟩, rfl⟩
    rw [Set.disjoint_iff_inter_eq_empty.mp hs] at hvmem
    exact Set.notMem_empty v hvmem

/-- Every finite PNmatrix induces a finitary $\textsc{Set-Set}$ logic (`IsSetSetLogic`). -/
instance PNMatrix.isSetSetLogic_setSetRel [Finite A] (M : PNMatrix L A) :
    IsSetSetLogic (M.setSetRel P) where
  overlap _ _ h := M.setSetRel_overlap h
  dilution _ _ _ _ h hΓ hΔ := M.setSetRel_dilution h hΓ hΔ
  cut _ _ h := M.setSetRel_cut h
  subst_invariance _ _ σ h := M.setSetRel_subst σ h
  finitary _ _ h := M.setSetRel_finitary h

/-- Every finite PNmatrix induces a finitary $\textsc{Set-Fmla}$ logic (`IsSetFmlaLogic`). -/
instance PNMatrix.isSetFmlaLogic_setFmlaRel [Finite A] (M : PNMatrix L A) :
    IsSetFmlaLogic (M.setFmlaRel P) := by
  rw [← M.setSetCompanion_setSetRel]
  exact IsSetSetLogic.companion_isSetFmlaLogic (M.setSetRel P)

end PNMatrixSemantics

/-- The $\textsc{Set-Set}$ consequence relation of `PNMatrix.ofLogicalMatrix M` coincides with
`M.setSetRel P`. -/
theorem PNMatrix.setSetRel_ofLogicalMatrix_eq [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) (P : Type*) :
    @PNMatrix.setSetRel L A (MultiStructure.ofStructure L A) _ (PNMatrix.ofLogicalMatrix M) P =
      M.setSetRel P := by
  ext Γ Δ
  rw [@PNMatrix.setSetRel_iff L A (MultiStructure.ofStructure L A) _ P (PNMatrix.ofLogicalMatrix M),
    LogicalMatrix.setSetRel_iff, PNMatrix.designated_ofLogicalMatrix]
  constructor
  · intro h v hΓ
    have hv : @MultiStructure.IsValuation L A P (MultiStructure.ofStructure L A)
        (fun t ↦ t.realize v) :=
      (MultiStructure.isValuation_ofStructure_iff (fun t ↦ t.realize v)).mpr (by funext t; rfl)
    exact h (fun t ↦ t.realize v) hv hΓ
  · intro h v hv hΓ
    have hveq := (MultiStructure.isValuation_ofStructure_iff v).mp hv
    obtain ⟨δ, hδΔ, hδD⟩ := h (v ∘ Term.var) fun γ hγ ↦ by
      rw [← congrFun hveq γ]; exact hΓ γ hγ
    exact ⟨δ, hδΔ, by rw [congrFun hveq δ]; exact hδD⟩

/-- The $\textsc{Set-Fmla}$ consequence relation of `PNMatrix.ofLogicalMatrix M` coincides with
`M.setFmlaRel P`. -/
theorem PNMatrix.setFmlaRel_ofLogicalMatrix_eq [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) (P : Type*) :
    @PNMatrix.setFmlaRel L A (MultiStructure.ofStructure L A) _ (PNMatrix.ofLogicalMatrix M) P =
      M.setFmlaRel P := by
  rw [← @PNMatrix.setSetCompanion_setSetRel L A (MultiStructure.ofStructure L A) _,
    ← LogicalMatrix.setSetCompanion_setSetRel, PNMatrix.setSetRel_ofLogicalMatrix_eq]

/-- Refinement is antitone on $\textsc{Set-Set}$ consequence relations. -/
theorem PNMatrix.setSetRel_anti_of_isRefinement [Nonempty A] {P : Type*}
    {s₁ s₂ : MultiStructure L A} {M₁ : @PNMatrix L A s₁ _} {M₂ : @PNMatrix L A s₂ _}
    (href : M₁.IsRefinement M₂) :
    @PNMatrix.setSetRel L A s₂ _ M₂ P ≤ @PNMatrix.setSetRel L A s₁ _ M₁ P := by
  intro Γ Δ h₂ v hv₁ hΓ
  have hv₂ : @MultiStructure.IsValuation L A P s₂ v := fun f ts ↦
    href.2 f (fun i ↦ v (ts i)) (hv₁ f ts)
  rw [href.1] at hΓ ⊢; exact h₂ v hv₂ hΓ

end Multialgebras

/-! ### 2. Classes of Matrices, Finitary Companion, Conservative Expansions, Self-Extensionality -/

section ClassesAndCompanions

variable {L : Language.{u, v}} {P : Type w}

/-- Predicate expressing that a $\textsc{Set-Set}$ relation `R` is finitary. -/
def IsFinitarySetSet (R : SetSetRelation L P) : Prop :=
  ∀ Γ Δ : Set (L.Term P), R Γ Δ →
    ∃ Γ₀ Δ₀ : Finset (L.Term P), ↑Γ₀ ⊆ Γ ∧ ↑Δ₀ ⊆ Δ ∧ R ↑Γ₀ ↑Δ₀

/-- Definitional expansion of `IsFinitarySetSet`. -/
theorem isFinitarySetSet_def (R : SetSetRelation L P) :
    IsFinitarySetSet R =
      ∀ Γ Δ : Set (L.Term P), R Γ Δ →
        ∃ Γ₀ Δ₀ : Finset (L.Term P), ↑Γ₀ ⊆ Γ ∧ ↑Δ₀ ⊆ Δ ∧ R ↑Γ₀ ↑Δ₀ := by rfl

/-- Characterization of `IsFinitarySetSet`. -/
@[simp, grind =]
theorem isFinitarySetSet_iff (R : SetSetRelation L P) :
    IsFinitarySetSet R ↔
      ∀ Γ Δ : Set (L.Term P), R Γ Δ →
        ∃ Γ₀ Δ₀ : Finset (L.Term P), ↑Γ₀ ⊆ Γ ∧ ↑Δ₀ ⊆ Δ ∧ R ↑Γ₀ ↑Δ₀ := by rfl

/-- The finitary companion `R_fin` of a $\textsc{Set-Set}$ relation `R`. -/
def finitaryCompanion (R : SetSetRelation L P) : SetSetRelation L P :=
  fun Γ Δ ↦ ∃ Γ₀ Δ₀ : Finset (L.Term P), ↑Γ₀ ⊆ Γ ∧ ↑Δ₀ ⊆ Δ ∧ R ↑Γ₀ ↑Δ₀

/-- Definitional expansion of `finitaryCompanion`. -/
theorem finitaryCompanion_def (R : SetSetRelation L P) :
    finitaryCompanion R =
      fun Γ Δ ↦ ∃ Γ₀ Δ₀ : Finset (L.Term P), ↑Γ₀ ⊆ Γ ∧ ↑Δ₀ ⊆ Δ ∧ R ↑Γ₀ ↑Δ₀ := by rfl

/-- Characterization of `finitaryCompanion`. -/
@[simp, grind =]
theorem finitaryCompanion_iff (R : SetSetRelation L P) (Γ Δ : Set (L.Term P)) :
    finitaryCompanion R Γ Δ ↔
      ∃ Γ₀ Δ₀ : Finset (L.Term P), ↑Γ₀ ⊆ Γ ∧ ↑Δ₀ ⊆ Δ ∧ R ↑Γ₀ ↑Δ₀ := by rfl

/-- The finitary companion of any $\textsc{Set-Set}$ relation is finitary. -/
theorem isFinitarySetSet_finitaryCompanion (R : SetSetRelation L P) :
    IsFinitarySetSet (finitaryCompanion R) := by
  intro Γ Δ ⟨Γ₀, Δ₀, hΓ₀, hΔ₀, hR⟩
  exact ⟨Γ₀, Δ₀, hΓ₀, hΔ₀, Γ₀, Δ₀, Set.Subset.rfl, Set.Subset.rfl, hR⟩

/-- A monotone finitary $\textsc{Set-Set}$ relation coincides with its finitary companion. -/
theorem finitaryCompanion_eq_self_of_isFinitary {R : SetSetRelation L P}
    (hdil : ∀ ⦃Γ Γ' Δ Δ' : Set (L.Term P)⦄, R Γ Δ → Γ ⊆ Γ' → Δ ⊆ Δ' → R Γ' Δ')
    (hfin : IsFinitarySetSet R) :
    finitaryCompanion R = R := by
  ext Γ Δ; exact ⟨fun ⟨_, _, hΓ₀, hΔ₀, hR⟩ ↦ hdil hR hΓ₀ hΔ₀, hfin Γ Δ⟩

/-- The finitary companion of any $\textsc{Set-Set}$ relation satisfying Overlap, Dilution, Cut,
and Substitution-invariance is a finitary $\textsc{Set-Set}$ logic (`IsSetSetLogic`). Cut is
preserved via Tychonoff compactness of the Cantor space `L.Term P → Bool`. -/
theorem isSetSetLogic_finitaryCompanion {R : SetSetRelation L P}
    (hov : ∀ ⦃Γ Δ : Set (L.Term P)⦄, (Γ ∩ Δ).Nonempty → R Γ Δ)
    (hdil : ∀ ⦃Γ Γ' Δ Δ' : Set (L.Term P)⦄, R Γ Δ → Γ ⊆ Γ' → Δ ⊆ Δ' → R Γ' Δ')
    (hcut : ∀ ⦃Γ Δ : Set (L.Term P)⦄, (∀ Λ : Set (L.Term P), R (Λ ∪ Γ) (Δ ∪ Λᶜ)) → R Γ Δ)
    (hsubst : ∀ ⦃Γ Δ : Set (L.Term P)⦄ (σ : P → L.Term P),
      R Γ Δ → R ((fun φ ↦ φ.subst σ) '' Γ) ((fun φ ↦ φ.subst σ) '' Δ)) :
    IsSetSetLogic (finitaryCompanion R) where
  overlap {Γ Δ} h := by
    rcases h with ⟨φ, hφΓ, hφΔ⟩
    exact ⟨{φ}, {φ}, by simpa using hφΓ, by simpa using hφΔ, hov ⟨φ, by simp⟩⟩
  dilution {Γ Γ' Δ Δ'} h hΓ hΔ := by
    rcases h with ⟨Γ₀, Δ₀, hΓ₀, hΔ₀, hR⟩
    exact ⟨Γ₀, Δ₀, hΓ₀.trans hΓ, hΔ₀.trans hΔ, hR⟩
  cut {Γ Δ} h := by
    classical
    let _ : TopologicalSpace Bool := ⊥
    have _ : DiscreteTopology Bool := ⟨rfl⟩
    have _ : CompactSpace (L.Term P → Bool) := Pi.compactSpace
    let setOfChar : (L.Term P → Bool) → Set (L.Term P) := fun χ ↦ {φ | χ φ = true}
    choose Γc Δc hΓc hΔc hRc using fun χ : L.Term P → Bool ↦ h (setOfChar χ)
    let A : (L.Term P → Bool) → Finset (L.Term P) := fun χ ↦ (Γc χ).filter (· ∉ Γ)
    let B : (L.Term P → Bool) → Finset (L.Term P) := fun χ ↦ (Δc χ).filter (· ∉ Δ)
    let U : (L.Term P → Bool) → Set (L.Term P → Bool) :=
      fun χ ↦ {η | (∀ φ ∈ A χ, η φ = true) ∧ ∀ ψ ∈ B χ, η ψ = false}
    have hU_open : ∀ χ, IsOpen (U χ) := by
      intro χ
      have hEq : U χ = (⋂ φ ∈ A χ, {η : L.Term P → Bool | η φ = true}) ∩
          (⋂ ψ ∈ B χ, {η : L.Term P → Bool | η ψ = false}) := by
        ext η; simp only [U, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      rw [hEq]
      refine (isOpen_biInter_finset fun φ _ ↦ ?_).inter (isOpen_biInter_finset fun ψ _ ↦ ?_)
      · change IsOpen ((fun η : L.Term P → Bool ↦ η φ) ⁻¹' {true})
        exact (isOpen_discrete {true}).preimage (continuous_apply φ)
      · change IsOpen ((fun η : L.Term P → Bool ↦ η ψ) ⁻¹' {false})
        exact (isOpen_discrete {false}).preimage (continuous_apply ψ)
    have hcover : (Set.univ : Set (L.Term P → Bool)) ⊆ ⋃ χ, U χ := by
      intro χ _; refine Set.mem_iUnion.mpr ⟨χ, ?_, ?_⟩
      · intro φ hφ; rw [Finset.mem_filter] at hφ
        exact (hΓc χ hφ.1).elim id fun h2 ↦ False.elim (hφ.2 h2)
      · intro ψ hψ; rw [Finset.mem_filter] at hψ
        rcases hΔc χ hψ.1 with h1 | h2
        · exact False.elim (hψ.2 h1)
        · cases hη : χ ψ
          · rfl
          · exact False.elim (h2 hη)
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U hU_open hcover
    let Γ₀ : Finset (L.Term P) := S.biUnion fun χ ↦ (Γc χ).filter (· ∈ Γ)
    let Δ₀ : Finset (L.Term P) := S.biUnion fun χ ↦ (Δc χ).filter (· ∈ Δ)
    refine ⟨Γ₀, Δ₀, ?_, ?_, hcut fun Λ ↦ ?_⟩
    · intro φ hφ; simp only [Γ₀, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_filter] at hφ
      rcases hφ with ⟨_, _, _, hφΓ⟩; exact hφΓ
    · intro ψ hψ; simp only [Δ₀, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_filter] at hψ
      rcases hψ with ⟨_, _, _, hψΔ⟩; exact hψΔ
    · let η : L.Term P → Bool := fun φ ↦ decide (φ ∈ Λ)
      have hηmem : η ∈ ⋃ χ ∈ S, U χ := hS (Set.mem_univ η)
      simp only [Set.mem_iUnion, exists_prop] at hηmem
      obtain ⟨χ, hχS, hηA, hηB⟩ := hηmem
      refine hdil (hRc χ) ?_ ?_
      · intro φ hφ
        by_cases hφΓ : φ ∈ Γ
        · refine Or.inr ?_
          simp only [Γ₀, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨χ, hχS, hφ, hφΓ⟩
        · refine Or.inl ?_
          simpa only [η, decide_eq_true_eq] using hηA φ (Finset.mem_filter.mpr ⟨hφ, hφΓ⟩)
      · intro ψ hψ
        by_cases hψΔ : ψ ∈ Δ
        · refine Or.inl ?_
          simp only [Δ₀, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨χ, hχS, hψ, hψΔ⟩
        · refine Or.inr ?_; change ψ ∉ Λ
          simpa only [η, decide_eq_false_iff_not] using hηB ψ (Finset.mem_filter.mpr ⟨hψ, hψΔ⟩)
  subst_invariance {Γ Δ} σ h := by
    classical
    rcases h with ⟨Γ₀, Δ₀, hΓ₀, hΔ₀, hR⟩
    refine ⟨Γ₀.image (·.subst σ), Δ₀.image (·.subst σ), ?_, ?_, ?_⟩
    · rw [Finset.coe_image]; exact Set.image_mono hΓ₀
    · rw [Finset.coe_image]; exact Set.image_mono hΔ₀
    · rw [Finset.coe_image, Finset.coe_image]; exact hsubst σ hR
  finitary _ _ h := isFinitarySetSet_finitaryCompanion R _ _ h

/-- Any finite intersection of monotone finitary $\textsc{Set-Set}$ relations is finitary. -/
theorem isFinitarySetSet_iInter {ι : Type*} [Finite ι] (R : ι → SetSetRelation L P)
    (hdil : ∀ i : ι, ∀ ⦃Γ Γ' Δ Δ' : Set (L.Term P)⦄, R i Γ Δ → Γ ⊆ Γ' → Δ ⊆ Δ' → R i Γ' Δ')
    (hfin : ∀ i : ι, IsFinitarySetSet (R i)) :
    IsFinitarySetSet (fun Γ Δ ↦ ∀ i, R i Γ Δ) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  intro Γ Δ h
  choose Γi Δi hΓi hΔi hRi using fun i : ι ↦ hfin i Γ Δ (h i)
  refine ⟨Finset.univ.biUnion Γi, Finset.univ.biUnion Δi, ?_, ?_, fun i ↦ ?_⟩
  · intro φ hφ; simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and] at hφ
    rcases hφ with ⟨i, hi⟩; exact hΓi i hi
  · intro ψ hψ; simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and] at hψ
    rcases hψ with ⟨i, hi⟩; exact hΔi i hi
  · refine hdil i (hRi i) ?_ ?_
    · intro φ hφ
      simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨i, hφ⟩
    · intro ψ hψ
      simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨i, hψ⟩

/-- Intersection $\textsc{Set-Set}$ relation determined by an indexed family. -/
def classSetSetRel {ι : Type*} (R : ι → SetSetRelation L P) : SetSetRelation L P :=
  fun Γ Δ ↦ ∀ i, R i Γ Δ

/-- Definitional expansion of `classSetSetRel`. -/
theorem classSetSetRel_def {ι : Type*} (R : ι → SetSetRelation L P) :
    classSetSetRel R = fun Γ Δ ↦ ∀ i, R i Γ Δ := by rfl

/-- Characterization of `classSetSetRel`. -/
@[simp, grind =]
theorem classSetSetRel_iff {ι : Type*} (R : ι → SetSetRelation L P) (Γ Δ : Set (L.Term P)) :
    classSetSetRel R Γ Δ ↔ ∀ i, R i Γ Δ := by rfl

/-- Intersection $\textsc{Set-Fmla}$ relation determined by an indexed family. -/
def classSetFmlaRel {ι : Type*} (R : ι → SetFmlaRelation L P) : SetFmlaRelation L P :=
  fun Γ φ ↦ ∀ i, R i Γ φ

/-- Definitional expansion of `classSetFmlaRel`. -/
theorem classSetFmlaRel_def {ι : Type*} (R : ι → SetFmlaRelation L P) :
    classSetFmlaRel R = fun Γ φ ↦ ∀ i, R i Γ φ := by rfl

/-- Characterization of `classSetFmlaRel`. -/
@[simp, grind =]
theorem classSetFmlaRel_iff {ι : Type*} (R : ι → SetFmlaRelation L P) (Γ : Set (L.Term P))
    (φ : L.Term P) :
    classSetFmlaRel R Γ φ ↔ ∀ i, R i Γ φ := by rfl

/-- The $\textsc{Set-Fmla}$ companion of `classSetSetRel R` is the intersection of companions. -/
@[simp]
theorem setSetCompanion_classSetSetRel {ι : Type*} (R : ι → SetSetRelation L P) :
    setSetCompanion (classSetSetRel R) = classSetFmlaRel (fun i ↦ setSetCompanion (R i)) := by rfl

/-- Any finite intersection of finitary $\textsc{Set-Set}$ logics is a finitary
$\textsc{Set-Set}$ logic. -/
theorem isSetSetLogic_iInter_finitary {ι : Type*} [Finite ι] (R : ι → SetSetRelation L P)
    [∀ i, IsSetSetLogic (R i)] :
    IsSetSetLogic (classSetSetRel R) where
  overlap _ _ h _ := IsSetSetLogic.overlap h
  dilution _ _ _ _ h hΓ hΔ i := IsSetSetLogic.dilution (h i) hΓ hΔ
  cut _ _ h i := IsSetSetLogic.cut fun Λ ↦ h Λ i
  subst_invariance _ _ σ h i := IsSetSetLogic.subst_invariance σ (h i)
  finitary _ _ h :=
    isFinitarySetSet_iInter R
      (fun _ _ _ _ _ hr hΓ hΔ ↦ IsSetSetLogic.dilution hr hΓ hΔ)
      (fun _ _ _ hr ↦ IsSetSetLogic.finitary hr) _ _ h

section LanguageExpansions

variable {L₁ : Language.{u, v}} {L₂ : Language.{w₁, w₂}}

/-- Image of a set of `L₁`-terms under a language morphism `φ : L₁ →ᴸ L₂`. -/
def mapTermSet (φ : L₁ →ᴸ L₂) (Γ : Set (L₁.Term P)) : Set (L₂.Term P) :=
  (φ.onTerm ·) '' Γ

/-- Definitional expansion of `mapTermSet`. -/
theorem mapTermSet_def (φ : L₁ →ᴸ L₂) (Γ : Set (L₁.Term P)) :
    mapTermSet φ Γ = (φ.onTerm ·) '' Γ := by rfl

/-- Membership characterization for `mapTermSet`. -/
@[simp, grind =]
theorem mem_mapTermSet_iff (φ : L₁ →ᴸ L₂) {Γ : Set (L₁.Term P)} {ψ : L₂.Term P} :
    ψ ∈ mapTermSet φ Γ ↔ ∃ χ ∈ Γ, φ.onTerm χ = ψ := by rfl

/-- `mapTermSet` on a singleton set `{ψ}` is `{φ.onTerm ψ}`. -/
@[simp]
theorem mapTermSet_singleton (φ : L₁ →ᴸ L₂) (ψ : L₁.Term P) :
    mapTermSet φ {ψ} = {φ.onTerm ψ} := by rw [mapTermSet_def, Set.image_singleton]

/-- `R₂` is an *expansion* of `R₁` along `φ : L₁ →ᴸ L₂`. -/
def IsExpansion (φ : L₁ →ᴸ L₂) (R₁ : SetSetRelation L₁ P) (R₂ : SetSetRelation L₂ P) : Prop :=
  ∀ Γ Δ : Set (L₁.Term P), R₁ Γ Δ → R₂ (mapTermSet φ Γ) (mapTermSet φ Δ)

/-- Definitional expansion of `IsExpansion`. -/
theorem isExpansion_def (φ : L₁ →ᴸ L₂) (R₁ : SetSetRelation L₁ P) (R₂ : SetSetRelation L₂ P) :
    IsExpansion φ R₁ R₂ =
      ∀ Γ Δ : Set (L₁.Term P), R₁ Γ Δ → R₂ (mapTermSet φ Γ) (mapTermSet φ Δ) := by rfl

/-- Characterization of `IsExpansion`. -/
@[simp, grind =]
theorem isExpansion_iff (φ : L₁ →ᴸ L₂) (R₁ : SetSetRelation L₁ P) (R₂ : SetSetRelation L₂ P) :
    IsExpansion φ R₁ R₂ ↔
      ∀ Γ Δ : Set (L₁.Term P), R₁ Γ Δ → R₂ (mapTermSet φ Γ) (mapTermSet φ Δ) := by rfl

/-- `R₂` is a *conservative expansion* of `R₁` along `φ : L₁ →ᴸ L₂`. -/
def IsConservativeExpansion (φ : L₁ →ᴸ L₂) (R₁ : SetSetRelation L₁ P)
    (R₂ : SetSetRelation L₂ P) : Prop :=
  ∀ Γ Δ : Set (L₁.Term P), R₂ (mapTermSet φ Γ) (mapTermSet φ Δ) ↔ R₁ Γ Δ

/-- Definitional expansion of `IsConservativeExpansion`. -/
theorem isConservativeExpansion_def (φ : L₁ →ᴸ L₂) (R₁ : SetSetRelation L₁ P)
    (R₂ : SetSetRelation L₂ P) :
    IsConservativeExpansion φ R₁ R₂ =
      ∀ Γ Δ : Set (L₁.Term P), R₂ (mapTermSet φ Γ) (mapTermSet φ Δ) ↔ R₁ Γ Δ := by rfl

/-- Characterization of `IsConservativeExpansion`. -/
@[simp, grind =]
theorem isConservativeExpansion_iff (φ : L₁ →ᴸ L₂) (R₁ : SetSetRelation L₁ P)
    (R₂ : SetSetRelation L₂ P) :
    IsConservativeExpansion φ R₁ R₂ ↔
      ∀ Γ Δ : Set (L₁.Term P), R₂ (mapTermSet φ Γ) (mapTermSet φ Δ) ↔ R₁ Γ Δ := by rfl

/-- Every conservative expansion is an expansion. -/
theorem IsConservativeExpansion.isExpansion {φ : L₁ →ᴸ L₂} {R₁ : SetSetRelation L₁ P}
    {R₂ : SetSetRelation L₂ P} (h : IsConservativeExpansion φ R₁ R₂) :
    IsExpansion φ R₁ R₂ :=
  fun Γ Δ hR ↦ (h Γ Δ).mpr hR

/-- Every consequence relation is a conservative expansion of itself along `LHom.id`. -/
theorem isConservativeExpansion_id (L : Language.{u, v}) (P : Type*) (R : SetSetRelation L P) :
    IsConservativeExpansion (LHom.id L) R R := by
  intro Γ Δ
  have honTerm : ∀ t : L.Term P, (LHom.id L).onTerm t = t := by
    intro t
    induction t with
    | var p => rfl
    | func f ts ih =>
      change Term.func f (fun i ↦ (LHom.id L).onTerm (ts i)) = Term.func f ts
      exact congrArg (Term.func f) (funext ih)
  have hmap : ∀ S : Set (L.Term P), mapTermSet (LHom.id L) S = S := by
    intro S; ext t
    simp only [mapTermSet, Set.mem_image, honTerm, exists_eq_right]
  rw [hmap Γ, hmap Δ]

/-- `R₂` is a $\textsc{Set-Fmla}$ *conservative expansion* of `R₁` along `φ : L₁ →ᴸ L₂`. -/
def IsConservativeExpansionSetFmla (φ : L₁ →ᴸ L₂) (R₁ : SetFmlaRelation L₁ P)
    (R₂ : SetFmlaRelation L₂ P) : Prop :=
  ∀ (Γ : Set (L₁.Term P)) (ψ : L₁.Term P), R₂ (mapTermSet φ Γ) (φ.onTerm ψ) ↔ R₁ Γ ψ

/-- Definitional expansion of `IsConservativeExpansionSetFmla`. -/
theorem isConservativeExpansionSetFmla_def (φ : L₁ →ᴸ L₂) (R₁ : SetFmlaRelation L₁ P)
    (R₂ : SetFmlaRelation L₂ P) :
    IsConservativeExpansionSetFmla φ R₁ R₂ =
      ∀ (Γ : Set (L₁.Term P)) (ψ : L₁.Term P), R₂ (mapTermSet φ Γ) (φ.onTerm ψ) ↔ R₁ Γ ψ := by rfl

/-- Characterization of `IsConservativeExpansionSetFmla`. -/
@[simp, grind =]
theorem isConservativeExpansionSetFmla_iff (φ : L₁ →ᴸ L₂) (R₁ : SetFmlaRelation L₁ P)
    (R₂ : SetFmlaRelation L₂ P) :
    IsConservativeExpansionSetFmla φ R₁ R₂ ↔
      ∀ (Γ : Set (L₁.Term P)) (ψ : L₁.Term P), R₂ (mapTermSet φ Γ) (φ.onTerm ψ) ↔ R₁ Γ ψ := by rfl

/-- A $\textsc{Set-Set}$ conservative expansion restricts to a $\textsc{Set-Fmla}$ conservative
expansion on companions. -/
theorem IsConservativeExpansion.setFmla {φ : L₁ →ᴸ L₂} {R₁ : SetSetRelation L₁ P}
    {R₂ : SetSetRelation L₂ P} (h : IsConservativeExpansion φ R₁ R₂) :
    IsConservativeExpansionSetFmla φ (setSetCompanion R₁) (setSetCompanion R₂) := by
  intro Γ ψ; simpa only [setSetCompanion_iff, mapTermSet_singleton] using h Γ {ψ}

end LanguageExpansions

/-- Logical interderivability of two formulas under a $\textsc{Set-Set}$ relation. -/
def logEquivSetSet (R : SetSetRelation L P) (φ ψ : L.Term P) : Prop :=
  R {φ} {ψ} ∧ R {ψ} {φ}

/-- Definitional expansion of `logEquivSetSet`. -/
theorem logEquivSetSet_def (R : SetSetRelation L P) (φ ψ : L.Term P) :
    logEquivSetSet R φ ψ = (R {φ} {ψ} ∧ R {ψ} {φ}) := by rfl

/-- Characterization of `logEquivSetSet`. -/
@[simp, grind =]
theorem logEquivSetSet_iff (R : SetSetRelation L P) (φ ψ : L.Term P) :
    logEquivSetSet R φ ψ ↔ R {φ} {ψ} ∧ R {ψ} {φ} := by rfl

/-- Logical interderivability of two formulas under a $\textsc{Set-Fmla}$ relation. -/
def logEquivSetFmla (R : SetFmlaRelation L P) (φ ψ : L.Term P) : Prop :=
  R {φ} ψ ∧ R {ψ} φ

/-- Definitional expansion of `logEquivSetFmla`. -/
theorem logEquivSetFmla_def (R : SetFmlaRelation L P) (φ ψ : L.Term P) :
    logEquivSetFmla R φ ψ = (R {φ} ψ ∧ R {ψ} φ) := by rfl

/-- Characterization of `logEquivSetFmla`. -/
@[simp, grind =]
theorem logEquivSetFmla_iff (R : SetFmlaRelation L P) (φ ψ : L.Term P) :
    logEquivSetFmla R φ ψ ↔ R {φ} ψ ∧ R {ψ} φ := by rfl

/-- A $\textsc{Set-Set}$ relation is *self-extensional* if logical interderivability is a
congruence of the formula algebra. -/
def IsSelfExtensionalSetSet (R : SetSetRelation L P) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (ts₁ ts₂ : Fin n → L.Term P),
    (∀ i, logEquivSetSet R (ts₁ i) (ts₂ i)) →
      logEquivSetSet R (Term.func f ts₁) (Term.func f ts₂)

/-- Definitional expansion of `IsSelfExtensionalSetSet`. -/
theorem isSelfExtensionalSetSet_def (R : SetSetRelation L P) :
    IsSelfExtensionalSetSet R =
      ∀ {n : ℕ} (f : L.Functions n) (ts₁ ts₂ : Fin n → L.Term P),
        (∀ i, logEquivSetSet R (ts₁ i) (ts₂ i)) →
          logEquivSetSet R (Term.func f ts₁) (Term.func f ts₂) := by rfl

/-- Characterization of `IsSelfExtensionalSetSet`. -/
@[simp, grind =]
theorem isSelfExtensionalSetSet_iff (R : SetSetRelation L P) :
    IsSelfExtensionalSetSet R ↔
      ∀ {n : ℕ} (f : L.Functions n) (ts₁ ts₂ : Fin n → L.Term P),
        (∀ i, logEquivSetSet R (ts₁ i) (ts₂ i)) →
          logEquivSetSet R (Term.func f ts₁) (Term.func f ts₂) := by rfl

/-- A $\textsc{Set-Fmla}$ relation is *self-extensional* if logical interderivability is a
congruence of the formula algebra. -/
def IsSelfExtensionalSetFmla (R : SetFmlaRelation L P) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (ts₁ ts₂ : Fin n → L.Term P),
    (∀ i, logEquivSetFmla R (ts₁ i) (ts₂ i)) →
      logEquivSetFmla R (Term.func f ts₁) (Term.func f ts₂)

/-- Definitional expansion of `IsSelfExtensionalSetFmla`. -/
theorem isSelfExtensionalSetFmla_def (R : SetFmlaRelation L P) :
    IsSelfExtensionalSetFmla R =
      ∀ {n : ℕ} (f : L.Functions n) (ts₁ ts₂ : Fin n → L.Term P),
        (∀ i, logEquivSetFmla R (ts₁ i) (ts₂ i)) →
          logEquivSetFmla R (Term.func f ts₁) (Term.func f ts₂) := by rfl

/-- Characterization of `IsSelfExtensionalSetFmla`. -/
@[simp, grind =]
theorem isSelfExtensionalSetFmla_iff (R : SetFmlaRelation L P) :
    IsSelfExtensionalSetFmla R ↔
      ∀ {n : ℕ} (f : L.Functions n) (ts₁ ts₂ : Fin n → L.Term P),
        (∀ i, logEquivSetFmla R (ts₁ i) (ts₂ i)) →
          logEquivSetFmla R (Term.func f ts₁) (Term.func f ts₂) := by rfl

/-- Self-extensionality of `setSetCompanion R` is equivalent to self-extensionality of `R`. -/
theorem isSelfExtensionalSetFmla_setSetCompanion_iff (R : SetSetRelation L P) :
    IsSelfExtensionalSetFmla (setSetCompanion R) ↔ IsSelfExtensionalSetSet R := by rfl

end ClassesAndCompanions

end MatrixLogic
