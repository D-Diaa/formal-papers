module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Types

/-!
# Tuple Elementary Equivalence and Quantifier-Free Equivalence

This module formalizes elementary equivalence and quantifier-free equivalence between indexed
tuples in possibly distinct first-order structures over a language `L`, together with free-variable
mapping on bounded formulas and surjectivity of elementary embeddings out of finite structures:
- Tuple elementary equivalence (`FirstOrder.Language.ElementarilyEquivalentOnTuples`) and
  quantifier-free tuple equivalence (`FirstOrder.Language.QFEquivalentOnTuples`).
- Bridges to structure-level elementary equivalence over empty index types
  (`FirstOrder.Language.elementarilyEquivalentOnTuples_of_isEmpty_iff`) and equality of complete
  types over the empty theory (`FirstOrder.Language.elementarilyEquivalentOnTuples_iff_typeOf_eq`).
- Free-variable mapping `FirstOrder.Language.BoundedFormula.mapFreeVar`, finite coordinate-equality
  disjunctions `FirstOrder.Language.existsEqFin`, and surjectivity of elementary embeddings out of
  finite structures (`FirstOrder.Language.ElementaryEmbedding.surjective_of_finite`).

## Main declarations

- `FirstOrder.Language.ElementarilyEquivalentOnTuples`,
  `FirstOrder.Language.QFEquivalentOnTuples`: elementary equivalence
  $(\mathbf{M}, a) \equiv (\mathbf{N}, b)$ and quantifier-free equivalence
  $(\mathbf{M}, a) \equiv_0 (\mathbf{N}, b)$ of $I$-indexed tuples.
- `FirstOrder.Language.elementarilyEquivalentOnTuples_of_isEmpty_iff`,
  `FirstOrder.Language.elementarilyEquivalentOnTuples_iff_typeOf_eq`: bridges between
  `FirstOrder.Language.ElementarilyEquivalentOnTuples`, structure-level elementary equivalence
  `FirstOrder.Language.ElementarilyEquivalent`, and `FirstOrder.Language.Theory.typeOf`.
- `FirstOrder.Language.BoundedFormula.mapFreeVar`,
  `FirstOrder.Language.Formula.mapFreeVar_eq_relabel`: arity-preserving free-variable mapping on
  bounded formulas and its agreement with `FirstOrder.Language.Formula.relabel`.
- `FirstOrder.Language.existsEqFin`,
  `FirstOrder.Language.ElementaryEmbedding.surjective_of_finite`: bounded-formula disjunction
  $\bigvee_{i < k} (x_0 = v_i)$ and surjectivity of elementary embeddings from finite structures.
-/

@[expose] public section

section TupleEquivalence

open FirstOrder.Language.BoundedFormula

universe u v w w' w''

namespace FirstOrder.Language

variable (L : Language.{u, v}) {M : Type w} {N : Type w'} {P : Type w''}
  [L.Structure M] [L.Structure N] [L.Structure P]

/-- Two $I$-indexed tuples $a : I \to M$ and $b : I \to N$ in $L$-structures $M$ and $N$ are
*elementarily equivalent* (`FirstOrder.Language.ElementarilyEquivalentOnTuples`, written
$(\mathbf{M}, a) \equiv (\mathbf{N}, b)$) if they satisfy the same $L$-formulas with free variables
indexed by $I$. -/
def ElementarilyEquivalentOnTuples {I : Type*} (a : I → M) (b : I → N) : Prop :=
  ∀ φ : L.Formula I, φ.Realize a ↔ φ.Realize b

/-- Two $I$-indexed tuples $a : I \to M$ and $b : I \to N$ in $L$-structures $M$ and $N$ are
*quantifier-free equivalent* (`FirstOrder.Language.QFEquivalentOnTuples`, written
$(\mathbf{M}, a) \equiv_0 (\mathbf{N}, b)$) if they satisfy the same quantifier-free $L$-formulas
with free variables indexed by $I$. -/
def QFEquivalentOnTuples {I : Type*} (a : I → M) (b : I → N) : Prop :=
  ∀ φ : L.Formula I, φ.IsQF → (φ.Realize a ↔ φ.Realize b)

variable {L}

/-- Definitional equality for `FirstOrder.Language.ElementarilyEquivalentOnTuples`. -/
lemma elementarilyEquivalentOnTuples_def {I : Type*} (a : I → M) (b : I → N) :
    L.ElementarilyEquivalentOnTuples a b = (∀ φ : L.Formula I, φ.Realize a ↔ φ.Realize b) :=
  rfl

/-- Two $I$-tuples $a : I \to M$ and $b : I \to N$ satisfy
`FirstOrder.Language.ElementarilyEquivalentOnTuples` if and only if every $L$-formula $\varphi$ in
free variables $I$ is realized by $a$ in $M$ iff it is realized by $b$ in $N$. -/
@[grind =]
lemma elementarilyEquivalentOnTuples_iff {I : Type*} {a : I → M} {b : I → N} :
    L.ElementarilyEquivalentOnTuples a b ↔ ∀ φ : L.Formula I, φ.Realize a ↔ φ.Realize b :=
  Iff.rfl

/-- Definitional equality for `FirstOrder.Language.QFEquivalentOnTuples`. -/
lemma qfEquivalentOnTuples_def {I : Type*} (a : I → M) (b : I → N) :
    L.QFEquivalentOnTuples a b = (∀ φ : L.Formula I, φ.IsQF → (φ.Realize a ↔ φ.Realize b)) :=
  rfl

/-- Two $I$-tuples $a : I \to M$ and $b : I \to N$ satisfy
`FirstOrder.Language.QFEquivalentOnTuples` if and only if every quantifier-free $L$-formula
$\varphi$ in free variables $I$ is realized by $a$ in $M$ iff it is realized by $b$ in $N$. -/
@[grind =]
lemma qfEquivalentOnTuples_iff {I : Type*} {a : I → M} {b : I → N} :
    L.QFEquivalentOnTuples a b ↔ ∀ φ : L.Formula I, φ.IsQF → (φ.Realize a ↔ φ.Realize b) :=
  Iff.rfl

/-- Reflexivity of `FirstOrder.Language.ElementarilyEquivalentOnTuples`. -/
@[refl]
lemma ElementarilyEquivalentOnTuples.refl {I : Type*} (a : I → M) :
    L.ElementarilyEquivalentOnTuples a a :=
  fun _ ↦ Iff.rfl

/-- Symmetry of `FirstOrder.Language.ElementarilyEquivalentOnTuples`. -/
@[symm]
lemma ElementarilyEquivalentOnTuples.symm {I : Type*} {a : I → M} {b : I → N}
    (h : L.ElementarilyEquivalentOnTuples a b) :
    L.ElementarilyEquivalentOnTuples b a :=
  fun φ ↦ (h φ).symm

/-- Transitivity of `FirstOrder.Language.ElementarilyEquivalentOnTuples`. -/
@[trans]
lemma ElementarilyEquivalentOnTuples.trans {I : Type*} {a : I → M} {b : I → N} {c : I → P}
    (hab : L.ElementarilyEquivalentOnTuples a b) (hbc : L.ElementarilyEquivalentOnTuples b c) :
    L.ElementarilyEquivalentOnTuples a c :=
  fun φ ↦ (hab φ).trans (hbc φ)

/-- Elementary equivalence of tuples implies quantifier-free equivalence of tuples. -/
lemma ElementarilyEquivalentOnTuples.qfEquivalentOnTuples {I : Type*} {a : I → M} {b : I → N}
    (h : L.ElementarilyEquivalentOnTuples a b) :
    L.QFEquivalentOnTuples a b :=
  fun φ _ ↦ h φ

/-- Any elementary embedding $e : M \hookrightarrow_e N$ preserves the complete type of any tuple
$a : I \to M$, so $(N, e \circ a) \equiv (M, a)$. -/
lemma ElementarilyEquivalentOnTuples.of_elementaryEmbedding {I : Type*}
    (e : M ↪ₑ[L] N) (a : I → M) :
    L.ElementarilyEquivalentOnTuples (e ∘ a) a :=
  fun φ ↦ e.map_formula φ a

/-- Over an empty index type $I$, two $I$-tuples $a : I \to M$ and $b : I \to N$ are elementarily
equivalent if and only if the structures $M$ and $N$ are elementarily equivalent
($M \equiv_L N$). -/
theorem elementarilyEquivalentOnTuples_of_isEmpty_iff {I : Type*} [IsEmpty I]
    (a : I → M) (b : I → N) :
    L.ElementarilyEquivalentOnTuples a b ↔ M ≅[L] N := by
  rw [elementarilyEquivalent_iff]
  constructor
  · intro h φ
    have h1 := h (φ.relabel isEmptyElim)
    rw [Formula.realize_relabel, Formula.realize_relabel] at h1
    simpa [Sentence.Realize, Subsingleton.elim (a ∘ isEmptyElim) default,
      Subsingleton.elim (b ∘ isEmptyElim) default] using h1
  · intro h φ
    have h1 := h (φ.relabel isEmptyElim)
    rw [Sentence.Realize, Sentence.Realize, Formula.realize_relabel,
      Formula.realize_relabel] at h1
    simpa [Subsingleton.elim ((default : Empty → M) ∘ isEmptyElim) a,
      Subsingleton.elim ((default : Empty → N) ∘ isEmptyElim) b] using h1

/-- Two $I$-tuples $a : I \to M$ and $b : I \to N$ in nonempty $L$-structures $M$ and $N$ are
elementarily equivalent if and only if they have the same complete type over the empty theory
$\emptyset$ (`FirstOrder.Language.Theory.typeOf`). -/
theorem elementarilyEquivalentOnTuples_iff_typeOf_eq [Nonempty M] [Nonempty N]
    {I : Type*} (a : I → M) (b : I → N) :
    L.ElementarilyEquivalentOnTuples a b ↔
      (∅ : L.Theory).typeOf a = (∅ : L.Theory).typeOf b := by
  rw [SetLike.ext_iff]
  constructor
  · intro h φ
    rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
    exact h (Formula.equivSentence.symm φ)
  · intro h φ
    have h1 := h (Formula.equivSentence φ)
    simpa [Theory.CompleteType.mem_typeOf] using h1

/-- Reflexivity of `FirstOrder.Language.QFEquivalentOnTuples`. -/
@[refl]
lemma QFEquivalentOnTuples.refl {I : Type*} (a : I → M) :
    L.QFEquivalentOnTuples a a :=
  fun _ _ ↦ Iff.rfl

/-- Symmetry of `FirstOrder.Language.QFEquivalentOnTuples`. -/
@[symm]
lemma QFEquivalentOnTuples.symm {I : Type*} {a : I → M} {b : I → N}
    (h : L.QFEquivalentOnTuples a b) :
    L.QFEquivalentOnTuples b a :=
  fun φ hφ ↦ (h φ hφ).symm

/-- Transitivity of `FirstOrder.Language.QFEquivalentOnTuples`. -/
@[trans]
lemma QFEquivalentOnTuples.trans {I : Type*} {a : I → M} {b : I → N} {c : I → P}
    (hab : L.QFEquivalentOnTuples a b) (hbc : L.QFEquivalentOnTuples b c) :
    L.QFEquivalentOnTuples a c :=
  fun φ hφ ↦ (hab φ hφ).trans (hbc φ hφ)

section EmptyWitnesses

attribute [local instance] Language.emptyStructure

/-- Over the empty language on a two-element carrier, the identity tuple and the transposition
$(0\;1)$ (`Equiv.swap`) are elementarily equivalent. -/
theorem elementarilyEquivalentOnTuples_empty_id_swap :
    Language.empty.ElementarilyEquivalentOnTuples (I := Fin 2) id (_root_.Equiv.swap 0 1) :=
  (ElementarilyEquivalentOnTuples.of_elementaryEmbedding
    ({ toEquiv := _root_.Equiv.swap 0 1 } : Fin 2 ≃[Language.empty] Fin 2).toElementaryEmbedding
    id).symm

/-- Over the empty language on a two-element carrier, the identity tuple and the transposition
$(0\;1)$ (`Equiv.swap`) are quantifier-free equivalent. -/
theorem qfEquivalentOnTuples_empty_id_swap :
    Language.empty.QFEquivalentOnTuples (I := Fin 2) id (_root_.Equiv.swap 0 1) :=
  elementarilyEquivalentOnTuples_empty_id_swap.qfEquivalentOnTuples

/-- Over the empty language on a two-element carrier, the constant tuple $(0, 0)$ and the identity
tuple $(0, 1)$ are not quantifier-free equivalent. -/
theorem not_qfEquivalentOnTuples_empty_const_zero_id :
    ¬ Language.empty.QFEquivalentOnTuples (fun _ : Fin 2 ↦ (0 : Fin 2)) id := by
  intro h
  let φ : Language.empty.Formula (Fin 2) :=
    (Term.var (Sum.inl 0)).bdEqual (Term.var (Sum.inl 1))
  have h01 : (0 : Fin 2) = 1 := (h φ (IsAtomic.equal _ _).isQF).mp rfl
  exact Fin.zero_ne_one h01

/-- Over the empty language on a two-element carrier, the constant tuple $(0, 0)$ and the identity
tuple $(0, 1)$ are not elementarily equivalent. -/
theorem not_elementarilyEquivalentOnTuples_empty_const_zero_id :
    ¬ Language.empty.ElementarilyEquivalentOnTuples (fun _ : Fin 2 ↦ (0 : Fin 2)) id :=
  fun h ↦ not_qfEquivalentOnTuples_empty_const_zero_id h.qfEquivalentOnTuples

/-- Non-vacuity witness: there exist a nontrivial structure and distinct tuples satisfying
`FirstOrder.Language.ElementarilyEquivalentOnTuples`. -/
theorem exists_nontrivial_elementarilyEquivalentOnTuples :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
      (I : Type) (a b : I → M), a ≠ b ∧ L.ElementarilyEquivalentOnTuples a b := by
  refine ⟨Language.empty, Fin 2, inferInstance, inferInstance, Fin 2, id, _root_.Equiv.swap 0 1,
    fun h ↦ ?_, elementarilyEquivalentOnTuples_empty_id_swap⟩
  exact Fin.zero_ne_one (congr_fun h 0)

/-- Non-vacuity witness: there exist a nontrivial structure and distinct tuples satisfying
`FirstOrder.Language.QFEquivalentOnTuples`. -/
theorem exists_nontrivial_qfEquivalentOnTuples :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
      (I : Type) (a b : I → M), a ≠ b ∧ L.QFEquivalentOnTuples a b := by
  obtain ⟨L, M, hnt, s, I, a, b, hne, hab⟩ := exists_nontrivial_elementarilyEquivalentOnTuples
  exact ⟨L, M, hnt, s, I, a, b, hne, hab.qfEquivalentOnTuples⟩

/-- Non-tautology witness: over the empty language on a two-element carrier, the constant tuple
$(0, 0)$ and the identity tuple $(0, 1)$ are not quantifier-free equivalent. -/
theorem exists_nontrivial_not_qfEquivalentOnTuples :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
      (I : Type) (a b : I → M), ¬ L.QFEquivalentOnTuples a b :=
  ⟨Language.empty, Fin 2, inferInstance, inferInstance, Fin 2, fun _ ↦ 0, id,
    not_qfEquivalentOnTuples_empty_const_zero_id⟩

/-- Non-tautology witness: over the empty language on a two-element carrier, the constant tuple
$(0, 0)$ and the identity tuple $(0, 1)$ are not elementarily equivalent. -/
theorem exists_nontrivial_not_elementarilyEquivalentOnTuples :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
      (I : Type) (a b : I → M), ¬ L.ElementarilyEquivalentOnTuples a b := by
  obtain ⟨L, M, hnt, s, I, a, b, hnot⟩ := exists_nontrivial_not_qfEquivalentOnTuples
  exact ⟨L, M, hnt, s, I, a, b, fun h ↦ hnot h.qfEquivalentOnTuples⟩

end EmptyWitnesses

end FirstOrder.Language

end TupleEquivalence

section BoundedFormulaMapFreeVar

universe u v w w'

namespace FirstOrder.Language

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Map the free variables of a bounded formula along $g : \alpha \to \beta$, preserving the
bound-variable arity $n$. -/
def BoundedFormula.mapFreeVar {α β : Type*} (g : α → β) :
    ∀ {n : ℕ}, L.BoundedFormula α n → L.BoundedFormula β n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (t₁.relabel (Sum.map g id)) (t₂.relabel (Sum.map g id))
  | _, .rel R ts => .rel R (fun i ↦ (ts i).relabel (Sum.map g id))
  | _, .imp f₁ f₂ => (f₁.mapFreeVar g).imp (f₂.mapFreeVar g)
  | _, .all f => (f.mapFreeVar g).all

/-- `BoundedFormula.mapFreeVar` sends `⊥` to `⊥`. -/
@[simp, grind =]
lemma BoundedFormula.mapFreeVar_bot {α β : Type*} (g : α → β) {n : ℕ} :
    (⊥ : L.BoundedFormula α n).mapFreeVar g = ⊥ :=
  rfl

/-- `BoundedFormula.mapFreeVar` commutes with implication `imp`. -/
@[simp, grind =]
lemma BoundedFormula.mapFreeVar_imp {α β : Type*} (g : α → β) {n : ℕ}
    (f₁ f₂ : L.BoundedFormula α n) :
    (f₁.imp f₂).mapFreeVar g = (f₁.mapFreeVar g).imp (f₂.mapFreeVar g) :=
  rfl

/-- `BoundedFormula.mapFreeVar` commutes with universal quantification `all`. -/
@[simp, grind =]
lemma BoundedFormula.mapFreeVar_all {α β : Type*} (g : α → β) {n : ℕ}
    (f : L.BoundedFormula α (n + 1)) :
    f.all.mapFreeVar g = (f.mapFreeVar g).all :=
  rfl

/-- Realizing a bounded formula after relabeling free variables along $g : \alpha \to \beta$ is
equivalent to realizing the original bounded formula against the precomposed assignment
$v \circ g$. -/
@[simp, grind =]
lemma BoundedFormula.realize_mapFreeVar {α β : Type*} (g : α → β) {n : ℕ}
    (φ : L.BoundedFormula α n) (v : β → N) (xs : Fin n → N) :
    (φ.mapFreeVar g).Realize v xs ↔ φ.Realize (v ∘ g) xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp [BoundedFormula.mapFreeVar, BoundedFormula.Realize, Term.realize_relabel,
      Sum.elim_comp_map]
  | rel R ts =>
    simp [BoundedFormula.mapFreeVar, BoundedFormula.Realize, Term.realize_relabel,
      Sum.elim_comp_map]
  | imp f₁ f₂ ih₁ ih₂ =>
    simp [BoundedFormula.Realize, ih₁, ih₂]
  | all f ih =>
    simp [BoundedFormula.Realize, ih]

/-- On formulas ($n = 0$), `FirstOrder.Language.BoundedFormula.mapFreeVar` coincides with
`FirstOrder.Language.Formula.relabel`. -/
@[simp]
theorem Formula.mapFreeVar_eq_relabel {α β : Type*} (g : α → β) (φ : L.Formula α) :
    BoundedFormula.mapFreeVar g φ = φ.relabel g := by
  have haux : ∀ m : ℕ, BoundedFormula.relabelAux (Sum.inl ∘ g : α → β ⊕ Fin 0) m =
      Sum.map g (Fin.natAdd 0) := by
    intro m
    ext x
    cases x <;> simp [BoundedFormula.relabelAux]
  have hcast : ∀ {k : ℕ} (ψ : L.BoundedFormula α k),
      (ψ.relabel (Sum.inl ∘ g) : L.BoundedFormula β (0 + k)) =
        (ψ.mapFreeVar g).castLE (ge_of_eq (zero_add k)) := by
    intro k ψ
    simp only [BoundedFormula.relabel, haux]
    induction ψ with
    | falsum => rfl
    | equal =>
      simp [BoundedFormula.mapFreeVar, Fin.natAdd_zero, Fin.castLE_of_eq,
        BoundedFormula.mapTermRel]
    | rel =>
      simp only [BoundedFormula.mapFreeVar, Fin.natAdd_zero,
        BoundedFormula.mapTermRel, BoundedFormula.castLE]
      congr 1
      ext i
      simp [Fin.castLE_of_eq, Term.relabel_relabel, Sum.map_comp_map]
    | imp _ _ ih1 ih2 => simp_all [BoundedFormula.mapTermRel]
    | all _ ih3 => simp_all [BoundedFormula.mapTermRel]
  simpa [Formula.relabel] using (hcast φ).symm

variable (L) in
/-- Disjunction $\bigvee_{i < k} (x_0 = v_i)$ as a bounded formula in $k$ free variables and $1$
bound variable. -/
def existsEqFin : ∀ k : ℕ, L.BoundedFormula (Fin k) 1
  | 0 => ⊥
  | k + 1 =>
    ((Term.var (Sum.inr 0)).bdEqual (Term.var (Sum.inl 0))) ⊔
      ((existsEqFin k).mapFreeVar Fin.succ)

/-- At arity `0`, `existsEqFin L 0` is `⊥`. -/
@[simp, grind =]
lemma existsEqFin_zero : existsEqFin L 0 = ⊥ :=
  rfl

/-- Recursive step for `FirstOrder.Language.existsEqFin` at `k + 1`. -/
@[simp, grind =]
lemma existsEqFin_succ (k : ℕ) :
    existsEqFin L (k + 1) =
      ((Term.var (Sum.inr 0)).bdEqual (Term.var (Sum.inl 0))) ⊔
        ((existsEqFin L k).mapFreeVar Fin.succ) :=
  rfl

/-- The bounded formula `FirstOrder.Language.existsEqFin` at arity $k$ is realized by a
free-variable assignment $v$ and unary bound-variable tuple $x$ if and only if $x_0 = v_i$ for
some $i < k$. -/
@[simp, grind =]
lemma realize_existsEqFin :
    ∀ {k : ℕ} (v : Fin k → N) (xs : Fin 1 → N),
      (existsEqFin L k).Realize v xs ↔ ∃ i : Fin k, xs 0 = v i
  | 0, _, _ => by simp
  | _ + 1, v, xs => by
    simp only [existsEqFin_succ, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
      Term.realize_var, Sum.elim_inr, Sum.elim_inl, BoundedFormula.realize_mapFreeVar,
      realize_existsEqFin]
    exact (Fin.exists_fin_succ (P := fun i ↦ xs 0 = v i)).symm

/-- Any elementary embedding out of a finite $L$-structure is surjective. -/
theorem ElementaryEmbedding.surjective_of_finite [Finite M] (e : M ↪ₑ[L] N) :
    Function.Surjective e := by
  cases nonempty_fintype M
  let k := Fintype.card M
  let v : Fin k → M := (Fintype.equivFin M).symm
  let φ : L.Formula (Fin k) := (existsEqFin L k).all
  have hM : φ.Realize v := by
    simp only [Formula.Realize, φ, BoundedFormula.realize_all, realize_existsEqFin]
    intro x
    refine ⟨Fintype.equivFin M x, ?_⟩
    simp [v, Fin.snoc]
  have hN : φ.Realize (e ∘ v) := (e.map_formula φ v).mpr hM
  simp only [Formula.Realize, φ, BoundedFormula.realize_all, realize_existsEqFin,
    Function.comp_apply] at hN
  intro y
  obtain ⟨i, hi⟩ := hN y
  refine ⟨v i, ?_⟩
  simpa [Fin.snoc] using hi.symm

end FirstOrder.Language

end BoundedFormulaMapFreeVar
