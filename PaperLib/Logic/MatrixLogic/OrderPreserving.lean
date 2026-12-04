module

public import PaperLib.Logic.MatrixLogic.Consequence
public import PaperLib.Logic.MatrixLogic.PNMatrix
public import PaperLib.Logic.MatrixLogic.Disjunction
public import PaperLib.Logic.MatrixLogic.ClassicLikeImplication
public import PaperLib.Order.Lattice.InvolutiveStoneRepresentation

/-!
# Order-Preserving Consequence Relations over Bounded Distributive Lattices

This module develops the general theory of order-preserving $\textsc{Set-Set}$ and
$\textsc{Set-Fmla}$ consequence relations determined by indexed classes of bounded distributive
lattice algebras over an arbitrary first-order algebraic signature `L : FirstOrder.Language`.

## Main definitions and results

- `MatrixLogic.BoundedLatticeSymbols`, `MatrixLogic.IsBoundedDistribLatticeAlg`: signature
  symbols for binary meet, binary join, top, and bottom, and compatibility with a bounded
  distributive lattice structure.
- `MatrixLogic.BoundedLatticeSymbols.bigMeet`, `MatrixLogic.BoundedLatticeSymbols.bigJoin`,
  `MatrixLogic.BoundedLatticeSymbols.realize_bigMeet_le_iff`,
  `MatrixLogic.BoundedLatticeSymbols.realize_bigJoin_le_iff`,
  `MatrixLogic.BoundedLatticeSymbols.realize_disjList1_eq_bigJoin`: finite meet and join term
  constructors and their algebraic realization lemmas.
- `MatrixLogic.orderPresSetSetRel`, `MatrixLogic.orderPresSetFmlaRel`,
  `MatrixLogic.orderPresSetFmlaRel_eq_companion`, `MatrixLogic.orderPresSetFmlaRelNonempty`,
  `MatrixLogic.orderPresSetFmlaRelNonempty_ne_companion`: order-preserving $\textsc{Set-Set}$ and
  $\textsc{Set-Fmla}$ consequence relations, the companion identity, and the failure of the
  companion identity when empty premise lists are excluded.
- `MatrixLogic.primeFilterClassRel`,
  `MatrixLogic.orderPresSetSetRel_eq_finitary_primeFilterClassRel`,
  `MatrixLogic.finitePrimeFilterRel`, `MatrixLogic.orderPresSetSetRel_eq_finitePrimeFilterRel`:
  prime-filter matrix semantics via Birkhoff–Stone separation and finitariness for finite
  generating algebras.
- `MatrixLogic.logEquiv_orderPresSetSetRel_iff`, `MatrixLogic.isSelfExtensional_orderPresSetSetRel`,
  `MatrixLogic.isSelfExtensional_orderPresSetFmlaRel`: logical equivalence as algebraic identity
  and self-extensionality of order-preserving logics.
- `MatrixLogic.topAssertSetSetRel`, `MatrixLogic.topAssertSetFmlaRel`,
  `MatrixLogic.setSetCompanion_topAssertSetSetRel`: top-assertional matrix consequence relations.
- `MatrixLogic.IsResiduatedImp`, `MatrixLogic.isSetSetImplication_orderPres_of_residuated`,
  `MatrixLogic.hasDedProp_orderPres_of_residuated`: $\textsc{Set-Set}$ implication and the
  deduction property in the presence of a residuated implication connective.
- `MatrixLogic.boolLattice_witness`, `MatrixLogic.boolLattice_andSym_not_hasDedProp`: concrete
  nontrivial two-element witness on `Bool` and sharpness counterexample.

## Axioms

All results in this module rely solely on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

universe u v w w'

open FirstOrder FirstOrder.Language

namespace MatrixLogic

private theorem insert_empty_eq_singleton {α : Type*} (x : α) :
    insert x (∅ : Set α) = {x} :=
  Set.ext fun _ ↦ by simp

/-! ### 1. Bounded Lattice Symbols and Finite Meet / Join Terms -/

section LatticeTerms

/-- Signature symbols designating binary meet, binary join, top, and bottom in a language `L`. -/
structure BoundedLatticeSymbols (L : Language.{u, v}) : Type (max u v) where
  /-- Binary meet function symbol. -/
  andSym : L.Functions 2
  /-- Binary join function symbol. -/
  orSym : L.Functions 2
  /-- Nullary top function symbol. -/
  topSym : L.Functions 0
  /-- Nullary bottom function symbol. -/
  botSym : L.Functions 0

/-- Compatibility of an `L`-structure on a bounded distributive lattice `A` with the designated
lattice symbols `S`. -/
class IsBoundedDistribLatticeAlg (L : Language.{u, v}) (S : BoundedLatticeSymbols L)
    (A : Type w) [L.Structure A] [DistribLattice A] [BoundedOrder A] : Prop where
  /-- Interpretation of `S.andSym` agrees with lattice meet. -/
  funMap_and : ∀ a b : A, Structure.funMap S.andSym ![a, b] = a ⊓ b
  /-- Interpretation of `S.orSym` agrees with lattice join. -/
  funMap_or : ∀ a b : A, Structure.funMap S.orSym ![a, b] = a ⊔ b
  /-- Interpretation of `S.topSym` agrees with `⊤`. -/
  funMap_top : Structure.funMap S.topSym ![] = (⊤ : A)
  /-- Interpretation of `S.botSym` agrees with `⊥`. -/
  funMap_bot : Structure.funMap S.botSym ![] = (⊥ : A)

attribute [simp] IsBoundedDistribLatticeAlg.funMap_and IsBoundedDistribLatticeAlg.funMap_or
  IsBoundedDistribLatticeAlg.funMap_top IsBoundedDistribLatticeAlg.funMap_bot

variable {L : Language.{u, v}}

/-- Binary conjunction schema `x₀ ∧ x₁`. -/
@[expose] def BoundedLatticeSymbols.andTerm (S : BoundedLatticeSymbols L) : L.Term (Fin 2) :=
  Term.func S.andSym ![Term.var 0, Term.var 1]

/-- Definitional expansion of `BoundedLatticeSymbols.andTerm`. -/
theorem BoundedLatticeSymbols.andTerm_def (S : BoundedLatticeSymbols L) :
    S.andTerm = Term.func S.andSym ![Term.var 0, Term.var 1] := rfl

/-- Binary disjunction schema `x₀ ∨ x₁`. -/
@[expose] def BoundedLatticeSymbols.orTerm (S : BoundedLatticeSymbols L) : L.Term (Fin 2) :=
  Term.func S.orSym ![Term.var 0, Term.var 1]

/-- Definitional expansion of `BoundedLatticeSymbols.orTerm`. -/
theorem BoundedLatticeSymbols.orTerm_def (S : BoundedLatticeSymbols L) :
    S.orTerm = Term.func S.orSym ![Term.var 0, Term.var 1] := rfl

/-- Nullary verum term `⊤`. -/
@[expose] def BoundedLatticeSymbols.topTerm (S : BoundedLatticeSymbols L) {P : Type*} :
    L.Term P :=
  Term.func S.topSym ![]

/-- Definitional expansion of `BoundedLatticeSymbols.topTerm`. -/
theorem BoundedLatticeSymbols.topTerm_def (S : BoundedLatticeSymbols L) {P : Type*} :
    (S.topTerm : L.Term P) = Term.func S.topSym ![] := rfl

/-- Nullary falsum term `⊥`. -/
@[expose] def BoundedLatticeSymbols.botTerm (S : BoundedLatticeSymbols L) {P : Type*} :
    L.Term P :=
  Term.func S.botSym ![]

/-- Definitional expansion of `BoundedLatticeSymbols.botTerm`. -/
theorem BoundedLatticeSymbols.botTerm_def (S : BoundedLatticeSymbols L) {P : Type*} :
    (S.botTerm : L.Term P) = Term.func S.botSym ![] := rfl

/-- Finite conjunction `⋀ l`, with empty meet `⋀ [] = ⊤`. -/
@[expose] def BoundedLatticeSymbols.bigMeet (S : BoundedLatticeSymbols L) {P : Type*} :
    List (L.Term P) → L.Term P
  | [] => S.topTerm
  | φ :: l => S.andTerm.applyBin φ (S.bigMeet l)

@[simp] theorem BoundedLatticeSymbols.bigMeet_nil (S : BoundedLatticeSymbols L) {P : Type*} :
    S.bigMeet ([] : List (L.Term P)) = S.topTerm := rfl

@[simp] theorem BoundedLatticeSymbols.bigMeet_cons (S : BoundedLatticeSymbols L) {P : Type*}
    (φ : L.Term P) (l : List (L.Term P)) :
    S.bigMeet (φ :: l) = S.andTerm.applyBin φ (S.bigMeet l) := rfl

/-- Finite disjunction `⋁ l`, with empty join `⋁ [] = ⊥`. -/
@[expose] def BoundedLatticeSymbols.bigJoin (S : BoundedLatticeSymbols L) {P : Type*} :
    List (L.Term P) → L.Term P
  | [] => S.botTerm
  | φ :: l => S.orTerm.applyBin φ (S.bigJoin l)

@[simp] theorem BoundedLatticeSymbols.bigJoin_nil (S : BoundedLatticeSymbols L) {P : Type*} :
    S.bigJoin ([] : List (L.Term P)) = S.botTerm := rfl

@[simp] theorem BoundedLatticeSymbols.bigJoin_cons (S : BoundedLatticeSymbols L) {P : Type*}
    (φ : L.Term P) (l : List (L.Term P)) :
    S.bigJoin (φ :: l) = S.orTerm.applyBin φ (S.bigJoin l) := rfl

section Realize

variable {S : BoundedLatticeSymbols L} {A : Type w} [L.Structure A] [DistribLattice A]
  [BoundedOrder A] [IsBoundedDistribLatticeAlg L S A] {P : Type*}

@[simp] theorem BoundedLatticeSymbols.realize_topTerm (v : P → A) :
    (S.topTerm : L.Term P).realize v = ⊤ := by
  rw [BoundedLatticeSymbols.topTerm_def, Term.realize_func]
  have h : (fun i : Fin 0 ↦ (![] : Fin 0 → L.Term P) i |>.realize v) = ![] :=
    Matrix.empty_eq _
  rw [h, IsBoundedDistribLatticeAlg.funMap_top]

@[simp] theorem BoundedLatticeSymbols.realize_botTerm (v : P → A) :
    (S.botTerm : L.Term P).realize v = ⊥ := by
  rw [BoundedLatticeSymbols.botTerm_def, Term.realize_func]
  have h : (fun i : Fin 0 ↦ (![] : Fin 0 → L.Term P) i |>.realize v) = ![] :=
    Matrix.empty_eq _
  rw [h, IsBoundedDistribLatticeAlg.funMap_bot]

@[simp] theorem BoundedLatticeSymbols.realize_andTerm (x : Fin 2 → A) :
    S.andTerm.realize x = x 0 ⊓ x 1 := by
  rw [BoundedLatticeSymbols.andTerm_def, Term.realize_func]
  have h : (fun i : Fin 2 ↦ ((![Term.var 0, Term.var 1] : Fin 2 → L.Term (Fin 2)) i).realize x) =
      ![x 0, x 1] := by
    ext i
    fin_cases i <;> rfl
  rw [h, IsBoundedDistribLatticeAlg.funMap_and]

@[simp] theorem BoundedLatticeSymbols.realize_orTerm (x : Fin 2 → A) :
    S.orTerm.realize x = x 0 ⊔ x 1 := by
  rw [BoundedLatticeSymbols.orTerm_def, Term.realize_func]
  have h : (fun i : Fin 2 ↦ ((![Term.var 0, Term.var 1] : Fin 2 → L.Term (Fin 2)) i).realize x) =
      ![x 0, x 1] := by
    ext i
    fin_cases i <;> rfl
  rw [h, IsBoundedDistribLatticeAlg.funMap_or]

/-- Realizing `S.andTerm.applyBin φ ψ` evaluates to `φ.realize v ⊓ ψ.realize v`. -/
theorem BoundedLatticeSymbols.realize_andTerm_applyBin (φ ψ : L.Term P) (v : P → A) :
    (S.andTerm.applyBin φ ψ).realize v = φ.realize v ⊓ ψ.realize v := by
  rw [Term.realize_applyBin, S.realize_andTerm]
  rfl

/-- Realizing `S.orTerm.applyBin φ ψ` evaluates to `φ.realize v ⊔ ψ.realize v`. -/
theorem BoundedLatticeSymbols.realize_orTerm_applyBin (φ ψ : L.Term P) (v : P → A) :
    (S.orTerm.applyBin φ ψ).realize v = φ.realize v ⊔ ψ.realize v := by
  rw [Term.realize_applyBin, S.realize_orTerm]
  rfl

/-- Realizing `S.bigMeet []` evaluates to `⊤`. -/
theorem BoundedLatticeSymbols.realize_bigMeet_nil (v : P → A) :
    (S.bigMeet ([] : List (L.Term P))).realize v = ⊤ := by
  rw [S.bigMeet_nil, S.realize_topTerm]

/-- Realizing `S.bigMeet (φ :: l)` evaluates to `φ.realize v ⊓ (S.bigMeet l).realize v`. -/
theorem BoundedLatticeSymbols.realize_bigMeet_cons (φ : L.Term P) (l : List (L.Term P))
    (v : P → A) :
    (S.bigMeet (φ :: l)).realize v = φ.realize v ⊓ (S.bigMeet l).realize v := by
  rw [S.bigMeet_cons, S.realize_andTerm_applyBin]

/-- Realizing `S.bigJoin []` evaluates to `⊥`. -/
theorem BoundedLatticeSymbols.realize_bigJoin_nil (v : P → A) :
    (S.bigJoin ([] : List (L.Term P))).realize v = ⊥ := by
  rw [S.bigJoin_nil, S.realize_botTerm]

/-- Realizing `S.bigJoin (φ :: l)` evaluates to `φ.realize v ⊔ (S.bigJoin l).realize v`. -/
theorem BoundedLatticeSymbols.realize_bigJoin_cons (φ : L.Term P) (l : List (L.Term P))
    (v : P → A) :
    (S.bigJoin (φ :: l)).realize v = φ.realize v ⊔ (S.bigJoin l).realize v := by
  rw [S.bigJoin_cons, S.realize_orTerm_applyBin]

theorem BoundedLatticeSymbols.realize_bigMeet (l : List (L.Term P)) (v : P → A) :
    (S.bigMeet l).realize v = (l.map (·.realize v)).foldr (· ⊓ ·) ⊤ := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

theorem BoundedLatticeSymbols.realize_bigJoin (l : List (L.Term P)) (v : P → A) :
    (S.bigJoin l).realize v = (l.map (·.realize v)).foldr (· ⊔ ·) ⊥ := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

theorem BoundedLatticeSymbols.realize_bigMeet_le_of_mem {φ : L.Term P} {l : List (L.Term P)}
    (h : φ ∈ l) (v : P → A) :
    (S.bigMeet l).realize v ≤ φ.realize v := by
  induction l with
  | nil => cases h
  | cons ψ l ih =>
    rw [S.realize_bigMeet_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact inf_le_left
    · exact inf_le_of_right_le (ih hmem)

theorem BoundedLatticeSymbols.le_realize_bigJoin_of_mem {φ : L.Term P} {l : List (L.Term P)}
    (h : φ ∈ l) (v : P → A) :
    φ.realize v ≤ (S.bigJoin l).realize v := by
  induction l with
  | nil => cases h
  | cons ψ l ih =>
    rw [S.realize_bigJoin_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact le_sup_left
    · exact le_sup_of_le_right (ih hmem)

theorem BoundedLatticeSymbols.realize_bigMeet_le_iff (a : A) (l : List (L.Term P)) (v : P → A) :
    a ≤ (S.bigMeet l).realize v ↔ ∀ φ ∈ l, a ≤ φ.realize v := by
  induction l with
  | nil => simp
  | cons φ l ih =>
    simp [ih]

theorem BoundedLatticeSymbols.realize_bigJoin_le_iff (l : List (L.Term P)) (a : A) (v : P → A) :
    (S.bigJoin l).realize v ≤ a ↔ ∀ φ ∈ l, φ.realize v ≤ a := by
  induction l with
  | nil => simp
  | cons φ l ih =>
    simp [ih]

theorem BoundedLatticeSymbols.realize_disjList1_eq_bigJoin (a : L.Term P) (l : List (L.Term P))
    (v : P → A) :
    (Term.disjList1 S.orTerm a l).realize v = (S.bigJoin (a :: l)).realize v := by
  induction l generalizing a with
  | nil =>
    rw [Term.disjList1_nil, S.realize_bigJoin_cons, S.realize_bigJoin_nil, sup_bot_eq]
  | cons b l ih =>
    rw [Term.disjList1_cons, ih, S.realize_bigJoin_cons, S.realize_bigJoin_cons,
      S.realize_bigJoin_cons, S.realize_orTerm_applyBin, sup_assoc]

theorem BoundedLatticeSymbols.realize_bigMeet_mem_iff {D : Set A} (hD : Order.IsPrimeFilter D)
    (l : List (L.Term P)) (v : P → A) :
    (S.bigMeet l).realize v ∈ D ↔ ∀ φ ∈ l, φ.realize v ∈ D := by
  induction l with
  | nil => simp [hD.top_mem]
  | cons φ l ih =>
    rw [S.realize_bigMeet_cons, hD.inf_mem_iff, ih]
    simp

theorem BoundedLatticeSymbols.realize_bigJoin_mem_iff {D : Set A} (hD : Order.IsPrimeFilter D)
    (l : List (L.Term P)) (v : P → A) :
    (S.bigJoin l).realize v ∈ D ↔ ∃ φ ∈ l, φ.realize v ∈ D := by
  induction l with
  | nil => simp [hD.bot_notMem]
  | cons φ l ih =>
    rw [S.realize_bigJoin_cons, hD.sup_mem_iff, ih]
    simp

end Realize

end LatticeTerms

/-! ### 2. Order-Preserving Consequence Relations -/

section OrderPreserving

variable {L : Language.{u, v}} (S : BoundedLatticeSymbols L)
  {ι : Type w'} (A : ι → Type w) [∀ i, L.Structure (A i)]

/-- The order-preserving $\textsc{Set-Set}$ consequence relation determined by an indexed class `A`
of bounded distributive lattice algebras: `Γ ▷^≤_A Δ` holds iff there exist finite lists `l₁ ⊆ Γ`
and `l₂ ⊆ Δ` such that `⋀ l₁ ≤ ⋁ l₂` holds under every valuation in every `A i`. -/
@[expose] def orderPresSetSetRel [∀ i, LE (A i)] (P : Type*) : SetSetRelation L P :=
  fun Γ Δ ↦ ∃ l₁ l₂ : List (L.Term P),
    (∀ φ ∈ l₁, φ ∈ Γ) ∧ (∀ ψ ∈ l₂, ψ ∈ Δ) ∧
    ∀ (i : ι) (v : P → A i), (S.bigMeet l₁).realize v ≤ (S.bigJoin l₂).realize v

/-- Definitional expansion of `orderPresSetSetRel`. -/
theorem orderPresSetSetRel_def [∀ i, LE (A i)] (P : Type*) :
    orderPresSetSetRel S A P = fun Γ Δ ↦ ∃ l₁ l₂ : List (L.Term P),
      (∀ φ ∈ l₁, φ ∈ Γ) ∧ (∀ ψ ∈ l₂, ψ ∈ Δ) ∧
      ∀ (i : ι) (v : P → A i), (S.bigMeet l₁).realize v ≤ (S.bigJoin l₂).realize v := rfl

/-- Characterization of `orderPresSetSetRel`. -/
@[simp, grind =]
theorem orderPresSetSetRel_iff [∀ i, LE (A i)] {P : Type*} (Γ Δ : Set (L.Term P)) :
    orderPresSetSetRel S A P Γ Δ ↔ ∃ l₁ l₂ : List (L.Term P),
      (∀ φ ∈ l₁, φ ∈ Γ) ∧ (∀ ψ ∈ l₂, ψ ∈ Δ) ∧
      ∀ (i : ι) (v : P → A i), (S.bigMeet l₁).realize v ≤ (S.bigJoin l₂).realize v := Iff.rfl

/-- The order-preserving $\textsc{Set-Fmla}$ consequence relation determined by `A`: `Γ ⊢^≤_A ψ`
holds iff there exists a finite list `l ⊆ Γ` such that `⋀ l ≤ ψ` in every `A i`. -/
@[expose] def orderPresSetFmlaRel [∀ i, LE (A i)] (P : Type*) : SetFmlaRelation L P :=
  fun Γ ψ ↦ ∃ l : List (L.Term P),
    (∀ φ ∈ l, φ ∈ Γ) ∧
    ∀ (i : ι) (v : P → A i), (S.bigMeet l).realize v ≤ ψ.realize v

/-- Definitional expansion of `orderPresSetFmlaRel`. -/
theorem orderPresSetFmlaRel_def [∀ i, LE (A i)] (P : Type*) :
    orderPresSetFmlaRel S A P = fun Γ ψ ↦ ∃ l : List (L.Term P),
      (∀ φ ∈ l, φ ∈ Γ) ∧
      ∀ (i : ι) (v : P → A i), (S.bigMeet l).realize v ≤ ψ.realize v := rfl

/-- Characterization of `orderPresSetFmlaRel`. -/
@[simp, grind =]
theorem orderPresSetFmlaRel_iff [∀ i, LE (A i)] {P : Type*}
    (Γ : Set (L.Term P)) (ψ : L.Term P) :
    orderPresSetFmlaRel S A P Γ ψ ↔ ∃ l : List (L.Term P),
      (∀ φ ∈ l, φ ∈ Γ) ∧
      ∀ (i : ι) (v : P → A i), (S.bigMeet l).realize v ≤ ψ.realize v := Iff.rfl

/-- `orderPresSetFmlaRel S A P` coincides with the $\textsc{Set-Fmla}$ companion of
`orderPresSetSetRel S A P`. -/
theorem orderPresSetFmlaRel_eq_companion [∀ i, DistribLattice (A i)] [∀ i, BoundedOrder (A i)]
    [∀ i, IsBoundedDistribLatticeAlg L S (A i)] (P : Type*) :
    orderPresSetFmlaRel S A P = setSetCompanion (orderPresSetSetRel S A P) := by
  ext Γ ψ
  simp only [orderPresSetFmlaRel_iff, setSetCompanion_iff, orderPresSetSetRel_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, hl, hle⟩
    refine ⟨l, [ψ], hl, fun χ hχ ↦ ?_, fun i v ↦ ?_⟩
    · simp only [List.mem_singleton] at hχ
      exact hχ
    · simpa only [BoundedLatticeSymbols.realize_bigJoin_cons,
        BoundedLatticeSymbols.realize_bigJoin_nil, sup_bot_eq] using hle i v
  · rintro ⟨l₁, l₂, hl₁, hl₂, hle⟩
    refine ⟨l₁, hl₁, fun i v ↦ (hle i v).trans ?_⟩
    rw [S.realize_bigJoin_le_iff]
    intro χ hχ
    rw [hl₂ χ hχ]

/-- Variant of `orderPresSetFmlaRel` requiring a nonempty finite list of premises. -/
@[expose] def orderPresSetFmlaRelNonempty [∀ i, LE (A i)] (P : Type*) : SetFmlaRelation L P :=
  fun Γ ψ ↦ ∃ l : List (L.Term P), l ≠ [] ∧
    (∀ φ ∈ l, φ ∈ Γ) ∧
    ∀ (i : ι) (v : P → A i), (S.bigMeet l).realize v ≤ ψ.realize v

/-- Definitional expansion of `orderPresSetFmlaRelNonempty`. -/
theorem orderPresSetFmlaRelNonempty_def [∀ i, LE (A i)] (P : Type*) :
    orderPresSetFmlaRelNonempty S A P = fun Γ ψ ↦ ∃ l : List (L.Term P), l ≠ [] ∧
      (∀ φ ∈ l, φ ∈ Γ) ∧
      ∀ (i : ι) (v : P → A i), (S.bigMeet l).realize v ≤ ψ.realize v := rfl

/-- Characterization of `orderPresSetFmlaRelNonempty`. -/
@[simp, grind =]
theorem orderPresSetFmlaRelNonempty_iff [∀ i, LE (A i)] {P : Type*}
    (Γ : Set (L.Term P)) (ψ : L.Term P) :
    orderPresSetFmlaRelNonempty S A P Γ ψ ↔ ∃ l : List (L.Term P), l ≠ [] ∧
      (∀ φ ∈ l, φ ∈ Γ) ∧
      ∀ (i : ι) (v : P → A i), (S.bigMeet l).realize v ≤ ψ.realize v := Iff.rfl

/-- Requiring nonempty premise lists breaks equality with
`setSetCompanion (orderPresSetSetRel S A P)`: `∅ ▷^≤_A {⊤}` holds via the empty premise list,
whereas `∅ ⊢^≤_A ⊤` fails for nonempty lists. -/
theorem orderPresSetFmlaRelNonempty_ne_companion [∀ i, DistribLattice (A i)]
    [∀ i, BoundedOrder (A i)] [∀ i, IsBoundedDistribLatticeAlg L S (A i)] (P : Type*) :
    orderPresSetFmlaRelNonempty S A P ≠ setSetCompanion (orderPresSetSetRel S A P) := by
  intro heq
  have h1 : setSetCompanion (orderPresSetSetRel S A P) ∅ S.topTerm := by
    rw [setSetCompanion_iff, orderPresSetSetRel_iff]
    refine ⟨[], [S.topTerm], by simp, by simp, fun i v ↦ ?_⟩
    simp
  rw [← heq, orderPresSetFmlaRelNonempty_iff] at h1
  rcases h1 with ⟨l, hne, hl, _⟩
  rcases List.exists_mem_of_ne_nil l hne with ⟨φ, hφ⟩
  exact Set.notMem_empty φ (hl φ hφ)

/-! ### 3. Prime-Filter Matrix Semantics -/

/-- $\textsc{Set-Set}$ consequence relation determined by all prime-filter matrices `(A i, D)`
for `i : ι` and `Order.IsPrimeFilter D`. -/
@[expose] def primeFilterClassRel {ι : Type w'} (A : ι → Type w) [∀ i, L.Structure (A i)]
    [∀ i, Lattice (A i)] [∀ i, BoundedOrder (A i)] [∀ i, Nonempty (A i)]
    (P : Type*) : SetSetRelation L P :=
  fun Γ Δ ↦ ∀ (i : ι) (D : Set (A i)), Order.IsPrimeFilter D →
    (⟨D⟩ : LogicalMatrix L (A i)).setSetRel P Γ Δ

/-- Definitional expansion of `primeFilterClassRel`. -/
theorem primeFilterClassRel_def {ι : Type w'} (A : ι → Type w) [∀ i, L.Structure (A i)]
    [∀ i, Lattice (A i)] [∀ i, BoundedOrder (A i)] [∀ i, Nonempty (A i)] (P : Type*) :
    primeFilterClassRel A P = fun Γ Δ ↦ ∀ (i : ι) (D : Set (A i)), Order.IsPrimeFilter D →
      (⟨D⟩ : LogicalMatrix L (A i)).setSetRel P Γ Δ := rfl

/-- Characterization of `primeFilterClassRel`. -/
@[simp, grind =]
theorem primeFilterClassRel_iff {ι : Type w'} (A : ι → Type w) [∀ i, L.Structure (A i)]
    [∀ i, Lattice (A i)] [∀ i, BoundedOrder (A i)] [∀ i, Nonempty (A i)]
    {P : Type*} (Γ Δ : Set (L.Term P)) :
    primeFilterClassRel A P Γ Δ ↔ ∀ (i : ι) (D : Set (A i)), Order.IsPrimeFilter D →
      (⟨D⟩ : LogicalMatrix L (A i)).setSetRel P Γ Δ := Iff.rfl

/-- By Birkhoff–Stone prime-filter separation, the order-preserving $\textsc{Set-Set}$ relation
of `A` equals the finitary companion of the prime-filter matrix consequence relation of `A`. -/
theorem orderPresSetSetRel_eq_finitary_primeFilterClassRel [∀ i, DistribLattice (A i)]
    [∀ i, BoundedOrder (A i)] [∀ i, IsBoundedDistribLatticeAlg L S (A i)]
    [∀ i, Nonempty (A i)] (P : Type*) :
    orderPresSetSetRel S A P = finitaryCompanion (primeFilterClassRel A P) := by
  ext Γ Δ
  simp only [orderPresSetSetRel_iff, finitaryCompanion_iff, primeFilterClassRel_iff,
    LogicalMatrix.setSetRel_iff]
  constructor
  · rintro ⟨l₁, l₂, hl₁, hl₂, hle⟩
    classical
    refine ⟨l₁.toFinset, l₂.toFinset, ?_, ?_, fun i D hD v hv ↦ ?_⟩
    · intro φ hφ
      exact hl₁ φ (List.mem_toFinset.mp hφ)
    · intro ψ hψ
      exact hl₂ ψ (List.mem_toFinset.mp hψ)
    · have hmeet : (S.bigMeet l₁).realize v ∈ D := by
        rw [S.realize_bigMeet_mem_iff hD]
        intro φ hφ
        exact hv φ (List.mem_toFinset.mpr hφ)
      have hjoin : (S.bigJoin l₂).realize v ∈ D :=
        hD.isUpperSet (hle i v) hmeet
      rw [S.realize_bigJoin_mem_iff hD] at hjoin
      rcases hjoin with ⟨ψ, hψ, hψD⟩
      exact ⟨ψ, List.mem_toFinset.mpr hψ, hψD⟩
  · rintro ⟨Γ₀, Δ₀, hΓ₀, hΔ₀, hrel⟩
    refine ⟨Γ₀.toList, Δ₀.toList, fun φ hφ ↦ hΓ₀ (Finset.mem_toList.mp hφ),
      fun ψ hψ ↦ hΔ₀ (Finset.mem_toList.mp hψ), fun i v ↦ ?_⟩
    by_contra hnot
    rcases Order.exists_isPrimeFilter_separating hnot with ⟨D, hD, hmeet, hjoin⟩
    rw [S.realize_bigMeet_mem_iff hD] at hmeet
    have hv : ∀ γ ∈ (Γ₀ : Set (L.Term P)), γ.realize v ∈ D :=
      fun γ hγ ↦ hmeet γ (Finset.mem_toList.mpr hγ)
    rcases hrel i D hD v hv with ⟨δ, hδ, hδD⟩
    apply hjoin
    rw [S.realize_bigJoin_mem_iff hD]
    exact ⟨δ, Finset.mem_toList.mpr hδ, hδD⟩

/-- $\textsc{Set-Set}$ consequence relation determined by all prime filters of a single
bounded distributive lattice algebra `B`. -/
@[expose] def finitePrimeFilterRel (B : Type w) [L.Structure B] [DistribLattice B]
    [BoundedOrder B] [Nonempty B] (P : Type*) : SetSetRelation L P :=
  fun Γ Δ ↦ ∀ D : Set B, Order.IsPrimeFilter D →
    (⟨D⟩ : LogicalMatrix L B).setSetRel P Γ Δ

/-- Definitional expansion of `finitePrimeFilterRel`. -/
theorem finitePrimeFilterRel_def (B : Type w) [L.Structure B] [DistribLattice B]
    [BoundedOrder B] [Nonempty B] (P : Type*) :
    finitePrimeFilterRel B P = fun Γ Δ ↦ ∀ D : Set B, Order.IsPrimeFilter D →
      (⟨D⟩ : LogicalMatrix L B).setSetRel P Γ Δ := rfl

/-- Characterization of `finitePrimeFilterRel`. -/
@[simp, grind =]
theorem finitePrimeFilterRel_iff (B : Type w) [L.Structure B] [DistribLattice B]
    [BoundedOrder B] [Nonempty B] {P : Type*} (Γ Δ : Set (L.Term P)) :
    finitePrimeFilterRel B P Γ Δ ↔ ∀ D : Set B, Order.IsPrimeFilter D →
      (⟨D⟩ : LogicalMatrix L B).setSetRel P Γ Δ := Iff.rfl

private theorem finitaryCompanion_finitePrimeFilterRel_eq_self
    (B : Type w) [L.Structure B] [DistribLattice B] [BoundedOrder B] [Nonempty B]
    [Finite B] (P : Type*) :
    finitaryCompanion (finitePrimeFilterRel (L := L) B P) =
      finitePrimeFilterRel (L := L) B P := by
  let κ := {D : Set B // Order.IsPrimeFilter D}
  let mat : κ → LogicalMatrix L B := fun i ↦ ⟨i.1⟩
  let R : κ → SetSetRelation L P := fun i ↦ (mat i).setSetRel P
  have hEq : finitePrimeFilterRel (L := L) B P = fun Γ Δ ↦ ∀ i : κ, R i Γ Δ := by
    ext Γ Δ
    exact ⟨fun h i ↦ h i.1 i.2, fun h D hD ↦ h ⟨D, hD⟩⟩
  rw [hEq]
  refine finitaryCompanion_eq_self_of_isFinitary ?_ ?_
  · intro Γ Γ' Δ Δ' h hΓ hΔ i
    exact LogicalMatrix.setSetRel_dilution (mat i) (h i) hΓ hΔ
  · exact isFinitarySetSet_iInter R
      (fun i _ _ _ _ h hΓ hΔ ↦ LogicalMatrix.setSetRel_dilution (mat i) h hΓ hΔ)
      (fun i ↦ (isFinitarySetSet_iff (R i)).mpr
        fun _ _ h ↦ LogicalMatrix.setSetRel_finitary (mat i) h)

/-- When `B` is finite, appears at some index `i₀` in `A`, and every inequality valid in `B` holds
across `A`, the order-preserving $\textsc{Set-Set}$ logic of `A` is characterized directly
(without finitary restriction) by the prime-filter matrices of `B`. -/
theorem orderPresSetSetRel_eq_finitePrimeFilterRel [∀ i, LE (A i)]
    {B : Type w} [L.Structure B] [DistribLattice B] [BoundedOrder B] [Nonempty B]
    [IsBoundedDistribLatticeAlg L S B] [Finite B]
    (P : Type*) (hBA : ∀ t₁ t₂ : L.Term P,
      (∀ (i : ι) (v : P → A i), t₁.realize v ≤ t₂.realize v) →
      ∀ v : P → B, t₁.realize v ≤ t₂.realize v)
    (hvalid : ∀ t₁ t₂ : L.Term P,
      (∀ v : P → B, t₁.realize v ≤ t₂.realize v) →
      ∀ (i : ι) (v : P → A i), t₁.realize v ≤ t₂.realize v) :
    orderPresSetSetRel S A P = finitePrimeFilterRel (L := L) B P := by
  have hKeq : orderPresSetSetRel S A P = orderPresSetSetRel S (fun _ : Unit ↦ B) P := by
    ext Γ Δ
    simp only [orderPresSetSetRel_iff, forall_const]
    exact ⟨fun ⟨l₁, l₂, hl₁, hl₂, hle⟩ ↦
        ⟨l₁, l₂, hl₁, hl₂, hBA (S.bigMeet l₁) (S.bigJoin l₂) hle⟩,
      fun ⟨l₁, l₂, hl₁, hl₂, hle⟩ ↦
        ⟨l₁, l₂, hl₁, hl₂, hvalid (S.bigMeet l₁) (S.bigJoin l₂) hle⟩⟩
  have hprime : primeFilterClassRel (L := L) (fun _ : Unit ↦ B) P =
      finitePrimeFilterRel (L := L) B P := by
    ext Γ Δ
    simp only [primeFilterClassRel_iff, forall_const, finitePrimeFilterRel_iff]
  rw [hKeq, orderPresSetSetRel_eq_finitary_primeFilterClassRel S (fun _ : Unit ↦ B) P, hprime,
    finitaryCompanion_finitePrimeFilterRel_eq_self B P]

/-- Equational/variety variant of `orderPresSetSetRel_eq_finitePrimeFilterRel`: if every equation
valid in `A` holds in `B` and conversely, then `orderPresSetSetRel S A P =
  finitePrimeFilterRel B P`. -/
theorem orderPresSetSetRel_eq_finitePrimeFilterRel_of_eq [∀ i, DistribLattice (A i)]
    [∀ i, BoundedOrder (A i)] [∀ i, IsBoundedDistribLatticeAlg L S (A i)]
    {B : Type w} [L.Structure B] [DistribLattice B] [BoundedOrder B] [Nonempty B]
    [IsBoundedDistribLatticeAlg L S B] [Finite B]
    (P : Type*)
    (heqAB : ∀ t₁ t₂ : L.Term P,
      (∀ (i : ι) (v : P → A i), t₁.realize v = t₂.realize v) →
      ∀ v : P → B, t₁.realize v = t₂.realize v)
    (heqBA : ∀ t₁ t₂ : L.Term P,
      (∀ v : P → B, t₁.realize v = t₂.realize v) →
      ∀ (i : ι) (v : P → A i), t₁.realize v = t₂.realize v) :
    orderPresSetSetRel S A P = finitePrimeFilterRel B P := by
  refine orderPresSetSetRel_eq_finitePrimeFilterRel S A P
    (fun t₁ t₂ hle v ↦ ?_) (fun t₁ t₂ hle i v ↦ ?_)
  · have heqA : ∀ (i : ι) (w : P → A i),
        (S.andTerm.applyBin t₁ t₂).realize w = t₁.realize w := by
      intro i w
      rw [S.realize_andTerm_applyBin, inf_eq_left]
      exact hle i w
    have heqB := heqAB (S.andTerm.applyBin t₁ t₂) t₁ heqA v
    rw [S.realize_andTerm_applyBin, inf_eq_left] at heqB
    exact heqB
  · have heqB : ∀ w : P → B, (S.andTerm.applyBin t₁ t₂).realize w = t₁.realize w := by
      intro w
      rw [S.realize_andTerm_applyBin, inf_eq_left]
      exact hle w
    have heqA := heqBA (S.andTerm.applyBin t₁ t₂) t₁ heqB i v
    rw [S.realize_andTerm_applyBin, inf_eq_left] at heqA
    exact heqA

/-! ### 4. Self-Extensionality -/

/-- Two terms are logically equivalent in `orderPresSetSetRel S A P` iff they have identical
realizations across all valuations in all algebras `A i`. -/
theorem logEquiv_orderPresSetSetRel_iff [∀ i, DistribLattice (A i)] [∀ i, BoundedOrder (A i)]
    [∀ i, IsBoundedDistribLatticeAlg L S (A i)] (P : Type*) (φ ψ : L.Term P) :
    logEquivSetSet (orderPresSetSetRel S A P) φ ψ ↔
      ∀ (i : ι) (v : P → A i), φ.realize v = ψ.realize v := by
  simp only [logEquivSetSet_iff, orderPresSetSetRel_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨l₁, l₂, hl₁, hl₂, hle₁⟩, ⟨r₁, r₂, hr₁, hr₂, hle₂⟩⟩ i v
    apply le_antisymm
    · have h1 : φ.realize v ≤ (S.bigMeet l₁).realize v := by
        rw [S.realize_bigMeet_le_iff]
        intro χ hχ
        rw [hl₁ χ hχ]
      have h2 : (S.bigJoin l₂).realize v ≤ ψ.realize v := by
        rw [S.realize_bigJoin_le_iff]
        intro χ hχ
        rw [hl₂ χ hχ]
      exact h1.trans ((hle₁ i v).trans h2)
    · have h1 : ψ.realize v ≤ (S.bigMeet r₁).realize v := by
        rw [S.realize_bigMeet_le_iff]
        intro χ hχ
        rw [hr₁ χ hχ]
      have h2 : (S.bigJoin r₂).realize v ≤ φ.realize v := by
        rw [S.realize_bigJoin_le_iff]
        intro χ hχ
        rw [hr₂ χ hχ]
      exact h1.trans ((hle₂ i v).trans h2)
  · intro heq
    refine ⟨⟨[φ], [ψ], by simp, by simp, fun i v ↦ ?_⟩,
      ⟨[ψ], [φ], by simp, by simp, fun i v ↦ ?_⟩⟩
    · simp [heq i v]
    · simp [heq i v]

/-- `orderPresSetSetRel S A P` is self-extensional. -/
theorem isSelfExtensional_orderPresSetSetRel [∀ i, DistribLattice (A i)] [∀ i, BoundedOrder (A i)]
    [∀ i, IsBoundedDistribLatticeAlg L S (A i)] (P : Type*) :
    IsSelfExtensionalSetSet (orderPresSetSetRel S A P) := by
  rw [isSelfExtensionalSetSet_iff]
  intro n f ts₁ ts₂ h
  simp only [logEquiv_orderPresSetSetRel_iff] at h ⊢
  intro i v
  simp only [Term.realize_func]
  congr 1
  ext j
  exact h j i v

/-- `orderPresSetFmlaRel S A P` is self-extensional. -/
theorem isSelfExtensional_orderPresSetFmlaRel [∀ i, DistribLattice (A i)]
    [∀ i, BoundedOrder (A i)] [∀ i, IsBoundedDistribLatticeAlg L S (A i)] (P : Type*) :
    IsSelfExtensionalSetFmla (orderPresSetFmlaRel S A P) := by
  rw [orderPresSetFmlaRel_eq_companion, isSelfExtensionalSetFmla_setSetCompanion_iff]
  exact isSelfExtensional_orderPresSetSetRel S A P

/-! ### 5. Top-Assertional Consequence Relations -/

/-- Top-assertional $\textsc{Set-Set}$ consequence relation determined by `{⊤}`-designated matrices
`(A i, {⊤})` for `i : ι`. -/
@[expose] def topAssertSetSetRel {ι : Type w'} (A : ι → Type w) [∀ i, L.Structure (A i)]
    [∀ i, Top (A i)] [∀ i, Nonempty (A i)] (P : Type*) : SetSetRelation L P :=
  fun Γ Δ ↦ ∀ i : ι, (⟨{(⊤ : A i)}⟩ : LogicalMatrix L (A i)).setSetRel P Γ Δ

/-- Definitional expansion of `topAssertSetSetRel`. -/
theorem topAssertSetSetRel_def {ι : Type w'} (A : ι → Type w) [∀ i, L.Structure (A i)]
    [∀ i, Top (A i)] [∀ i, Nonempty (A i)] (P : Type*) :
    topAssertSetSetRel A P =
      fun Γ Δ ↦ ∀ i : ι, (⟨{(⊤ : A i)}⟩ : LogicalMatrix L (A i)).setSetRel P Γ Δ := rfl

/-- Characterization of `topAssertSetSetRel`. -/
@[simp, grind =]
theorem topAssertSetSetRel_iff {ι : Type w'} (A : ι → Type w) [∀ i, L.Structure (A i)]
    [∀ i, Top (A i)] [∀ i, Nonempty (A i)] {P : Type*} (Γ Δ : Set (L.Term P)) :
    topAssertSetSetRel A P Γ Δ ↔
      ∀ i : ι, (⟨{(⊤ : A i)}⟩ : LogicalMatrix L (A i)).setSetRel P Γ Δ := Iff.rfl

/-- Top-assertional $\textsc{Set-Fmla}$ consequence relation determined by `{⊤}`-designated
matrices `(A i, {⊤})` for `i : ι`. -/
@[expose] def topAssertSetFmlaRel {ι : Type w'} (A : ι → Type w) [∀ i, L.Structure (A i)]
    [∀ i, Top (A i)] [∀ i, Nonempty (A i)] (P : Type*) : SetFmlaRelation L P :=
  fun Γ ψ ↦ ∀ i : ι, (⟨{(⊤ : A i)}⟩ : LogicalMatrix L (A i)).setFmlaRel P Γ ψ

/-- Definitional expansion of `topAssertSetFmlaRel`. -/
theorem topAssertSetFmlaRel_def {ι : Type w'} (A : ι → Type w) [∀ i, L.Structure (A i)]
    [∀ i, Top (A i)] [∀ i, Nonempty (A i)] (P : Type*) :
    topAssertSetFmlaRel A P =
      fun Γ ψ ↦ ∀ i : ι, (⟨{(⊤ : A i)}⟩ : LogicalMatrix L (A i)).setFmlaRel P Γ ψ := rfl

/-- Characterization of `topAssertSetFmlaRel`. -/
@[simp, grind =]
theorem topAssertSetFmlaRel_iff {ι : Type w'} (A : ι → Type w) [∀ i, L.Structure (A i)]
    [∀ i, Top (A i)] [∀ i, Nonempty (A i)] {P : Type*} (Γ : Set (L.Term P)) (ψ : L.Term P) :
    topAssertSetFmlaRel A P Γ ψ ↔
      ∀ i : ι, (⟨{(⊤ : A i)}⟩ : LogicalMatrix L (A i)).setFmlaRel P Γ ψ := Iff.rfl

/-- The $\textsc{Set-Fmla}$ companion of `topAssertSetSetRel A P` equals
`topAssertSetFmlaRel A P`. -/
theorem setSetCompanion_topAssertSetSetRel {ι : Type w'} (A : ι → Type w)
    [∀ i, L.Structure (A i)] [∀ i, Top (A i)] [∀ i, Nonempty (A i)] (P : Type*) :
    setSetCompanion (topAssertSetSetRel (L := L) A P) =
      topAssertSetFmlaRel (L := L) A P := by
  ext Γ ψ
  simp only [setSetCompanion_iff, topAssertSetSetRel_iff, topAssertSetFmlaRel_iff,
    ← LogicalMatrix.setSetCompanion_setSetRel]

/-- Every order-preserving $\textsc{Set-Fmla}$ consequence is a top-assertional consequence. -/
theorem orderPresSetFmlaRel_le_topAssertSetFmlaRel [∀ i, DistribLattice (A i)]
    [∀ i, BoundedOrder (A i)] [∀ i, IsBoundedDistribLatticeAlg L S (A i)]
    [∀ i, Nonempty (A i)] (P : Type*) :
    orderPresSetFmlaRel S A P ≤ topAssertSetFmlaRel A P := by
  intro Γ ψ h i
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v hv
  rcases h with ⟨l, hl, hle⟩
  have hmeet : (S.bigMeet l).realize v = ⊤ := by
    apply top_unique
    rw [S.realize_bigMeet_le_iff]
    intro φ hφ
    have hφtop : φ.realize v = ⊤ := hv φ (hl φ hφ)
    simp [hφtop]
  have htop : (⊤ : A i) ≤ ψ.realize v := hmeet ▸ hle i v
  exact top_unique htop

/-! ### 6. Residuated / Heyting Implication and the Deduction Property -/

/-- A binary function symbol `impSym` is a residuated (Heyting) implication on `B` iff
`a ⊓ b ≤ c ↔ a ≤ b → c` holds for all `a, b, c : B`. -/
@[expose] def IsResiduatedImp (L : Language.{u, v})
    (impSym : L.Functions 2) (B : Type w) [L.Structure B] [Min B] [LE B] : Prop :=
  ∀ a b c : B, a ⊓ b ≤ c ↔ a ≤ Structure.funMap impSym ![b, c]

/-- Definitional expansion of `IsResiduatedImp`. -/
theorem isResiduatedImp_def (L : Language.{u, v})
    (impSym : L.Functions 2) (B : Type w) [L.Structure B] [Min B] [LE B] :
    IsResiduatedImp L impSym B =
      ∀ a b c : B, a ⊓ b ≤ c ↔ a ≤ Structure.funMap impSym ![b, c] := rfl

/-- Characterization of `IsResiduatedImp`. -/
@[simp, grind =]
theorem isResiduatedImp_iff (L : Language.{u, v})
    (impSym : L.Functions 2) (B : Type w) [L.Structure B] [Min B] [LE B] :
    IsResiduatedImp L impSym B ↔
      ∀ a b c : B, a ⊓ b ≤ c ↔ a ≤ Structure.funMap impSym ![b, c] := Iff.rfl

private theorem realize_impBin_applyBin {B : Type w} [L.Structure B]
    (impSym : L.Functions 2) {P : Type*} (φ ψ : L.Term P) (v : P → B) :
    ((Term.func impSym ![Term.var 0, Term.var 1]).applyBin φ ψ).realize v =
      Structure.funMap impSym ![φ.realize v, ψ.realize v] := by
  rw [Term.realize_applyBin, Term.realize_func]
  have h : (fun i : Fin 2 ↦ ((![Term.var 0, Term.var 1] : Fin 2 → L.Term (Fin 2)) i).realize
      ![φ.realize v, ψ.realize v]) = ![φ.realize v, ψ.realize v] := by
    ext i
    fin_cases i <;> rfl
  rw [h]

/-- If `impSym` is residuated in every algebra `A i`, then the binary term `impSym(x₀, x₁)` is a
$\textsc{Set-Set}$ implication relative to `S.orTerm` for `orderPresSetSetRel S A P`. -/
theorem isSetSetImplication_orderPres_of_residuated [∀ i, DistribLattice (A i)]
    [∀ i, BoundedOrder (A i)] [∀ i, IsBoundedDistribLatticeAlg L S (A i)]
    {impSym : L.Functions 2}
    (hres : ∀ i : ι, IsResiduatedImp L impSym (A i)) (P : Type*) :
    IsSetSetImplication S.orTerm (Term.func impSym ![Term.var 0, Term.var 1])
      (orderPresSetSetRel S A P) := by
  rw [isSetSetImplication_iff]
  intro Γ φ ψ l
  simp only [orderPresSetSetRel_iff, Set.mem_insert_iff, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨l₁, l₂, hl₁, hl₂, hle⟩
    classical
    let l₁' := l₁.filter (fun α ↦ α ≠ φ)
    refine ⟨l₁', [(Term.func impSym ![Term.var 0, Term.var 1]).applyBin φ
        (Term.disjList1 S.orTerm ψ l)], ?_, ?_, fun i v ↦ ?_⟩
    · intro α hα
      have hmem : α ∈ l₁ ∧ α ≠ φ := by simpa [l₁'] using hα
      exact (hl₁ α hmem.1).resolve_left hmem.2
    · simp
    · simp only [BoundedLatticeSymbols.realize_bigJoin_cons,
        BoundedLatticeSymbols.realize_bigJoin_nil, sup_bot_eq, realize_impBin_applyBin]
      rw [← hres i]
      have hmeet : (S.bigMeet l₁').realize v ⊓ φ.realize v ≤ (S.bigMeet l₁).realize v := by
        rw [S.realize_bigMeet_le_iff]
        intro α hα
        by_cases hαφ : α = φ
        · subst hαφ
          exact inf_le_right
        · have hα' : α ∈ l₁' := by simp [l₁', hα, hαφ]
          exact inf_le_of_left_le (S.realize_bigMeet_le_of_mem hα' v)
      have hjoin : (S.bigJoin l₂).realize v ≤ (Term.disjList1 S.orTerm ψ l).realize v := by
        rw [S.realize_disjList1_eq_bigJoin, S.realize_bigJoin_le_iff]
        intro β hβ
        exact S.le_realize_bigJoin_of_mem (List.mem_cons.mpr (hl₂ β hβ)) v
      exact hmeet.trans ((hle i v).trans hjoin)
  · rintro ⟨l₁, l₂, hl₁, hl₂, hle⟩
    refine ⟨φ :: l₁, ψ :: l, ?_, ?_, fun i v ↦ ?_⟩
    · intro α hα
      rcases List.mem_cons.mp hα with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (hl₁ α hmem)
    · intro β hβ
      exact List.mem_cons.mp hβ
    · have hjoin₂ : (S.bigJoin l₂).realize v ≤
          ((Term.func impSym ![Term.var 0, Term.var 1]).applyBin φ
            (Term.disjList1 S.orTerm ψ l)).realize v := by
        rw [S.realize_bigJoin_le_iff]
        intro β hβ
        rw [hl₂ β hβ]
      have himp : (S.bigMeet l₁).realize v ≤
          Structure.funMap impSym ![φ.realize v, (Term.disjList1 S.orTerm ψ l).realize v] := by
        rw [← realize_impBin_applyBin]
        exact (hle i v).trans hjoin₂
      have hresM := (hres i ((S.bigMeet l₁).realize v) (φ.realize v)
        ((Term.disjList1 S.orTerm ψ l).realize v)).mpr himp
      rw [BoundedLatticeSymbols.realize_bigMeet_cons, inf_comm, ← S.realize_disjList1_eq_bigJoin]
      exact hresM

/-- Corollary: if `impSym` is residuated in every algebra `A i`, then `orderPresSetFmlaRel S A P`
satisfies the deduction property for `impSym(x₀, x₁)`. -/
theorem hasDedProp_orderPres_of_residuated [∀ i, DistribLattice (A i)]
    [∀ i, BoundedOrder (A i)] [∀ i, IsBoundedDistribLatticeAlg L S (A i)]
    {impSym : L.Functions 2}
    (hres : ∀ i : ι, IsResiduatedImp L impSym (A i)) (P : Type*) :
    HasDedProp (Term.func impSym ![Term.var 0, Term.var 1]) (orderPresSetFmlaRel S A P) := by
  rw [orderPresSetFmlaRel_eq_companion]
  exact (isSetSetImplication_orderPres_of_residuated S A hres P).hasDedProp

end OrderPreserving

/-! ### 7. Concrete Nontrivial Witness and Sharpness Counterexample -/

section Witness

/-- Signature operations for the two-element Boolean lattice algebra witness. -/
inductive BoolLatticeOp : ℕ → Type
  | andOp : BoolLatticeOp 2
  | orOp : BoolLatticeOp 2
  | impOp : BoolLatticeOp 2
  | topOp : BoolLatticeOp 0
  | botOp : BoolLatticeOp 0

/-- Algebraic language with meet, join, implication, top, and bottom. -/
@[expose] def boolLatticeLang : Language.{0, 0} where
  Functions := BoolLatticeOp
  Relations _ := Empty

/-- Designated bounded lattice symbols in `boolLatticeLang`. -/
@[expose] def boolLatticeSymbols : BoundedLatticeSymbols boolLatticeLang where
  andSym := BoolLatticeOp.andOp
  orSym := BoolLatticeOp.orOp
  topSym := BoolLatticeOp.topOp
  botSym := BoolLatticeOp.botOp

/-- Definitional expansion of `boolLatticeSymbols`. -/
theorem boolLatticeSymbols_def :
    boolLatticeSymbols =
      ⟨BoolLatticeOp.andOp, BoolLatticeOp.orOp, BoolLatticeOp.topOp, BoolLatticeOp.botOp⟩ := rfl

/-- Implication function symbol in `boolLatticeLang`. -/
@[expose] def boolImpSym : boolLatticeLang.Functions 2 :=
  BoolLatticeOp.impOp

/-- Definitional expansion of `boolImpSym`. -/
theorem boolImpSym_def : boolImpSym = BoolLatticeOp.impOp := rfl

/-- Standard Boolean algebra interpretation of `boolLatticeLang` on `Bool`. -/
instance instBoolLatticeLangStructure : boolLatticeLang.Structure Bool where
  funMap
    | .andOp, args => args 0 && args 1
    | .orOp, args => args 0 || args 1
    | .impOp, args => !(args 0) || args 1
    | .topOp, _ => true
    | .botOp, _ => false
  RelMap r := Empty.elim r

/-- `Bool` is a compatible bounded distributive lattice algebra for `boolLatticeSymbols`. -/
theorem boolLattice_isBoundedDistribLatticeAlg :
    IsBoundedDistribLatticeAlg boolLatticeLang boolLatticeSymbols Bool where
  funMap_and a b := by cases a <;> cases b <;> rfl
  funMap_or a b := by cases a <;> cases b <;> rfl
  funMap_top := rfl
  funMap_bot := rfl

attribute [local instance] boolLattice_isBoundedDistribLatticeAlg

/-- Material implication `boolImpSym` is residuated on `Bool`. -/
theorem boolLattice_isResiduatedImp :
    IsResiduatedImp boolLatticeLang boolImpSym Bool := by
  intro a b c
  change (a && b) ≤ c ↔ a ≤ (!b || c)
  cases a <;> cases b <;> cases c <;>
    first
    | exact iff_of_true le_rfl le_rfl
    | exact iff_of_true bot_le le_rfl
    | exact iff_of_true bot_le bot_le
    | exact Iff.rfl

/-- Positive witness: `orderPresSetSetRel boolLatticeSymbols (fun _ : Unit ↦ Bool) (Fin 2)`
satisfies reflexivity on `Term.var 0` while separating `Term.var 0` from `Term.var 1`, and its
$\textsc{Set-Fmla}$ companion has the deduction property for `boolImpSym`. -/
theorem boolLattice_witness :
    orderPresSetSetRel boolLatticeSymbols (fun _ : Unit ↦ Bool) (Fin 2)
      {Term.var 0} {Term.var 0} ∧
    ¬ orderPresSetSetRel boolLatticeSymbols (fun _ : Unit ↦ Bool) (Fin 2)
      {Term.var 0} {Term.var 1} ∧
    HasDedProp (Term.func boolImpSym ![Term.var 0, Term.var 1])
      (orderPresSetFmlaRel boolLatticeSymbols (fun _ : Unit ↦ Bool) (Fin 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [orderPresSetSetRel_iff]
    refine ⟨[Term.var 0], [Term.var 0], by simp, by simp, fun _ v ↦ ?_⟩
    simp
  · rw [orderPresSetSetRel_iff]
    rintro ⟨l₁, l₂, hl₁, hl₂, hle⟩
    have h := hle () ![true, false]
    have h1 :
        (true : Bool) ≤
          (boolLatticeSymbols.bigMeet l₁).realize (![true, false] : Fin 2 → Bool) := by
      rw [boolLatticeSymbols.realize_bigMeet_le_iff]
      intro φ hφ
      have hφ0 : φ = Term.var 0 := by simpa using hl₁ φ hφ
      subst hφ0
      rfl
    have h2 :
        (boolLatticeSymbols.bigJoin l₂).realize (![true, false] : Fin 2 → Bool) ≤ false := by
      rw [boolLatticeSymbols.realize_bigJoin_le_iff]
      intro ψ hψ
      have hψ1 : ψ = Term.var 1 := by simpa using hl₂ ψ hψ
      subst hψ1
      rfl
    have htf : (true : Bool) ≤ false := h1.trans (h.trans h2)
    contradiction
  · exact hasDedProp_orderPres_of_residuated boolLatticeSymbols (fun _ : Unit ↦ Bool)
      (fun _ ↦ boolLattice_isResiduatedImp) (Fin 2)

/-- Negative sharpness witness: using conjunction `boolLatticeSymbols.andSym` in place of a
residuated implication fails `IsResiduatedImp` and fails `HasDedProp` on `Bool`. -/
theorem boolLattice_andSym_not_hasDedProp :
    ¬ IsResiduatedImp boolLatticeLang boolLatticeSymbols.andSym Bool ∧
    ¬ HasDedProp (Term.func boolLatticeSymbols.andSym ![Term.var 0, Term.var 1])
      (orderPresSetFmlaRel boolLatticeSymbols (fun _ : Unit ↦ Bool) (Fin 2)) := by
  refine ⟨?_, ?_⟩
  · intro hres
    have h := (hres true false false).mp (by change (true && false) ≤ false; simp)
    change (true : Bool) ≤ (false && false) at h
    contradiction
  · rw [hasDedProp_iff]
    intro hded
    have h1 : orderPresSetFmlaRel boolLatticeSymbols (fun _ : Unit ↦ Bool) (Fin 2)
        (insert (Term.var 0) ∅) (Term.var 0) := by
      rw [orderPresSetFmlaRel_iff]
      refine ⟨[Term.var 0], by simp, fun _ v ↦ ?_⟩
      simp
    have h2 := (hded ∅ (Term.var 0) (Term.var 0)).mp h1
    rw [orderPresSetFmlaRel_iff] at h2
    rcases h2 with ⟨l, hl, hle⟩
    have hl_nil : l = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun φ hφ ↦ Set.notMem_empty φ (hl φ hφ)
    subst hl_nil
    have h : (boolLatticeSymbols.bigMeet ([] : List (boolLatticeLang.Term (Fin 2)))).realize
          (fun _ : Fin 2 ↦ (false : Bool)) ≤
        ((Term.func boolLatticeSymbols.andSym ![Term.var 0, Term.var 1]).applyBin
          (Term.var 0) (Term.var 0)).realize (fun _ : Fin 2 ↦ (false : Bool)) :=
      hle () (fun _ ↦ false)
    rw [boolLatticeSymbols.realize_bigMeet_nil,
      realize_impBin_applyBin boolLatticeSymbols.andSym] at h
    change (true : Bool) ≤ (false && false) at h
    contradiction

end Witness

end MatrixLogic
