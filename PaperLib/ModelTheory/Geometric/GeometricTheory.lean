module

public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Quotients
public import Mathlib.ModelTheory.DirectLimit
public import TauCeti.ModelTheory.Infinitary.Syntax
public import TauCeti.ModelTheory.Infinitary.Semantics
public import TauCeti.ModelTheory.Algebra.Group.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Order

import Mathlib.Tactic.FinCases

/-!
# Infinitary Geometric Logic, Geometric Sequents, and Filtered Colimits

This module develops the syntax, semantics, homomorphism preservation, and directed-colimit
preservation theorem for infinitary geometric logic over arbitrary first-order languages `L`
under standard Lean axioms:

1. **Bounded geometric formulas (`FirstOrder.Language.GeometricFormula`)**: inductive syntax
   built from `⊤`, `⊥`, equality atoms, relational atoms, binary conjunctions `⊓`, infinitary
   disjunctions `iSup` over a branching carrier `ι`, and existential quantification `ex`, together
   with derived finite `Finset` conjunctions `iInfFinset`, reindexed disjunctions `iSupAlong`,
   iterated existential quantifiers `exFin` and `exs`, bound-variable relabeling `mapBound`,
   variable lifting `liftAt`, arity weakening `castLE`, and the semantic embedding
   `toBoundedFormulaInf` into `FirstOrder.Language.BoundedFormulaInf`.
2. **Semantics and forward homomorphism preservation**: realization `GeometricFormula.Realize`,
   `@[simp, grind =]` realization laws, `realize_toBoundedFormulaInf`, forward preservation along
   arbitrary `L`-homomorphisms `GeometricFormula.realize_hom`, and invariance under
   `L`-equivalences.
3. **Geometric sequents, theories, and axiomatizability**: universe-polymorphic `GeometricSequent`,
   `GeometricSequent.Realize`, `GeometricSequent.realize_equiv`, `GeometricTheory`,
   `GeometricTheory.Realize`, and `IsGeometricAxiomatizable`.
4. **Directed colimits of `L`-structures along arbitrary homomorphisms and preservation**:
   quotient colimit `HomDirectLimit` of a directed family `(M : I → Type w')` equipped with
   `L`-homomorphisms `f : ∀ i j : I, i ≤ j → M i →[L] M j` and Mathlib's
   `DirectedSystem M fun i j h ↦ f i j h` over nonempty directed preorders, canonical
   `L.Structure` via `FirstOrder.Language.Prestructure`, cocone homomorphisms
   `HomDirectLimit.cocone`, the finite-stage reflection theorem
   `GeometricFormula.realize_homDirectLimit_iff`, and colimit closure
   `GeometricTheory.realize_homDirectLimit` and `IsGeometricAxiomatizable.homDirectLimit`.
5. **Concrete witnesses in `FirstOrder.Language.group`**: countable geometric axiomatizability
   and directed-colimit closure of torsion-free abelian groups and torsion groups, contrasted with
   failure of directed-colimit closure (and non-axiomatizability) for bounded-exponent groups,
   finite groups (via `∏_{k < m} ZMod 2`), and cyclic groups (via `ℤ` under dyadic scaling).

## Main declarations

- `FirstOrder.Language.GeometricFormula`, `FirstOrder.Language.GeometricFormula.iInfFinset`,
  `FirstOrder.Language.GeometricFormula.iSupAlong`, `FirstOrder.Language.GeometricFormula.exFin`,
  `FirstOrder.Language.GeometricFormula.liftAt`,
  `FirstOrder.Language.GeometricFormula.toBoundedFormulaInf`,
  `FirstOrder.Language.GeometricFormula.realize_toBoundedFormulaInf`,
  `FirstOrder.Language.GeometricFormula.realize_hom`.
- `FirstOrder.Language.GeometricSequent`, `FirstOrder.Language.GeometricSequent.Realize`,
  `FirstOrder.Language.GeometricSequent.realize_equiv`, `FirstOrder.Language.GeometricTheory`,
  `FirstOrder.Language.GeometricTheory.Realize`, `FirstOrder.Language.IsGeometricAxiomatizable`.
- `FirstOrder.Language.HomDirectLimit`, `FirstOrder.Language.HomDirectLimit.cocone`,
  `FirstOrder.Language.GeometricFormula.realize_homDirectLimit_iff`,
  `FirstOrder.Language.GeometricTheory.realize_homDirectLimit`,
  `FirstOrder.Language.IsGeometricAxiomatizable.homDirectLimit`,
  `FirstOrder.Language.IsGeometricAxiomatizable.homDirectLimit_small`.
-/

@[expose] public section

universe u v u' uι uκ w w'

namespace FirstOrder

namespace Language

/-! ### 1. Syntax and Derived Combinators of Infinitary Geometric Formulas -/

section Syntax

variable (L : Language.{u, v})

/-- A bounded infinitary geometric formula over `L` with disjunction branching carrier `ι`,
free variables indexed by `α`, and `n` bound-variable slots. -/
inductive GeometricFormula (ι : Type uι) (α : Type u') : ℕ → Type (max u v u' uι) where
  /-- Truth constant `⊤`. -/
  | top {n} : GeometricFormula ι α n
  /-- Falsity constant `⊥`. -/
  | bot {n} : GeometricFormula ι α n
  /-- Atomic equality `t₁ = t₂` of `L`-terms. -/
  | equal {n} (t₁ t₂ : L.Term (α ⊕ Fin n)) : GeometricFormula ι α n
  /-- Atomic relation application `R(t₀, …, t_{l - 1})`. -/
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
      GeometricFormula ι α n
  /-- Binary conjunction `φ ⊓ ψ`. -/
  | inf {n} (φ ψ : GeometricFormula ι α n) : GeometricFormula ι α n
  /-- Infinitary disjunction over the branching carrier `ι`. -/
  | iSup {n} (φs : ι → GeometricFormula ι α n) : GeometricFormula ι α n
  /-- Existential quantification over the last bound-variable slot. -/
  | ex {n} (φ : GeometricFormula ι α (n + 1)) : GeometricFormula ι α n

variable {L} {ι : Type uι} {α : Type u'} {n : ℕ}

namespace GeometricFormula

instance : Top (L.GeometricFormula ι α n) := ⟨.top⟩

instance : Bot (L.GeometricFormula ι α n) := ⟨.bot⟩

instance : Min (L.GeometricFormula ι α n) := ⟨.inf⟩

instance : Inhabited (L.GeometricFormula ι α n) := ⟨⊤⟩

theorem top_eq : (.top : L.GeometricFormula ι α n) = ⊤ := rfl

theorem bot_eq : (.bot : L.GeometricFormula ι α n) = ⊥ := rfl

theorem inf_eq (φ ψ : L.GeometricFormula ι α n) : φ.inf ψ = φ ⊓ ψ := rfl

/-- Finite conjunction of bounded geometric formulas over a `Finset`. -/
noncomputable def iInfFinset {κ : Type uκ} (s : Finset κ)
    (φs : κ → L.GeometricFormula ι α n) : L.GeometricFormula ι α n :=
  (s.toList.map φs).foldr (· ⊓ ·) ⊤

/-- Infinitary disjunction over `κ` embedded into `ι` along `f : κ → ι`. -/
noncomputable def iSupAlong {κ : Type uκ} (f : κ → ι)
    (φs : κ → L.GeometricFormula ι α n) : L.GeometricFormula ι α n := by
  classical
  exact .iSup fun i : ι ↦ if h : ∃ k : κ, f k = i then φs (Classical.choose h) else ⊥

/-- Iterated existential quantification over the last `k` bound-variable slots. -/
def exFin : ∀ {n : ℕ} (k : ℕ), L.GeometricFormula ι α (n + k) → L.GeometricFormula ι α n
  | _, 0, φ => φ
  | _, k + 1, φ => exFin k φ.ex

@[simp] theorem exFin_zero (φ : L.GeometricFormula ι α (n + 0)) : exFin 0 φ = φ := rfl

@[simp] theorem exFin_succ {k : ℕ} (φ : L.GeometricFormula ι α (n + (k + 1))) :
    exFin (k + 1) φ = exFin k φ.ex := rfl

/-- Full existential closure of all `n` bound-variable slots. -/
def exs : ∀ {n : ℕ}, L.GeometricFormula ι α n → L.GeometricFormula ι α 0
  | 0, φ => φ
  | _ + 1, φ => exs φ.ex

@[simp] theorem exs_zero (φ : L.GeometricFormula ι α 0) : φ.exs = φ := rfl

@[simp] theorem exs_succ (φ : L.GeometricFormula ι α (n + 1)) : φ.exs = φ.ex.exs := rfl

/-- Relabels the bound-variable slots of a bounded geometric formula along `f : Fin m → Fin n`. -/
def mapBound : ∀ {m n : ℕ}, (Fin m → Fin n) → L.GeometricFormula ι α m →
    L.GeometricFormula ι α n
  | _, _, _, .top => .top
  | _, _, _, .bot => .bot
  | _, _, f, .equal t₁ t₂ => .equal (t₁.relabel (Sum.map id f)) (t₂.relabel (Sum.map id f))
  | _, _, f, .rel R ts => .rel R fun i ↦ (ts i).relabel (Sum.map id f)
  | _, _, f, .inf φ ψ => .inf (mapBound f φ) (mapBound f ψ)
  | _, _, f, .iSup φs => .iSup fun i ↦ mapBound f (φs i)
  | _, n, f, .ex φ => .ex (mapBound (Fin.snoc (Fin.castSucc ∘ f) (Fin.last n)) φ)

/-- Raises all bound-variable indices greater than or equal to `m` by `n'`. -/
def liftAt {n : ℕ} (n' m : ℕ) (φ : L.GeometricFormula ι α n) : L.GeometricFormula ι α (n + n') :=
  φ.mapBound fun i ↦ if (i : ℕ) < m then Fin.castAdd n' i else Fin.addNat i n'

/-- Weakens bound-variable arity along `m ≤ n`. -/
def castLE {m n : ℕ} (h : m ≤ n) (φ : L.GeometricFormula ι α m) : L.GeometricFormula ι α n :=
  φ.mapBound (Fin.castLE h)

/-- Embeds a bounded geometric formula into `FirstOrder.Language.BoundedFormulaInf`. -/
def toBoundedFormulaInf : ∀ {n}, L.GeometricFormula ι α n → L.BoundedFormulaInf ι α n
  | _, .top => ⊤
  | _, .bot => ⊥
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel R ts => .rel R ts
  | _, .inf φ ψ => φ.toBoundedFormulaInf ⊓ ψ.toBoundedFormulaInf
  | _, .iSup φs => .iSup fun i ↦ (φs i).toBoundedFormulaInf
  | _, .ex φ => φ.toBoundedFormulaInf.ex

end GeometricFormula

end Syntax

/-! ### 2. Semantics, Embedding, and Forward Homomorphism Preservation -/

namespace GeometricFormula

variable {L : Language.{u, v}} {ι : Type uι} {α : Type u'} {n : ℕ}

/-- Realization of a bounded geometric formula in an `L`-structure `M`. -/
def Realize {M : Type w} [L.Structure M] :
    ∀ {n}, L.GeometricFormula ι α n → (α → M) → (Fin n → M) → Prop
  | _, .top, _, _ => True
  | _, .bot, _, _ => False
  | _, .equal t₁ t₂, v, xs => t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
  | _, .rel R ts, v, xs => Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs)
  | _, .inf φ ψ, v, xs => Realize φ v xs ∧ Realize ψ v xs
  | _, .iSup φs, v, xs => ∃ i, Realize (φs i) v xs
  | _, .ex φ, v, xs => ∃ y : M, Realize φ v (Fin.snoc xs y)

section FixedStructure

variable {M : Type w} [L.Structure M] {v : α → M} {xs : Fin n → M}

@[simp, grind =] theorem realize_top :
    (⊤ : L.GeometricFormula ι α n).Realize v xs ↔ True := Iff.rfl

@[simp, grind =] theorem realize_bot :
    (⊥ : L.GeometricFormula ι α n).Realize v xs ↔ False := Iff.rfl

@[simp, grind =] theorem realize_equal {t₁ t₂ : L.Term (α ⊕ Fin n)} :
    (equal t₁ t₂ : L.GeometricFormula ι α n).Realize v xs ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) := Iff.rfl

@[simp, grind =] theorem realize_rel {l : ℕ} {R : L.Relations l}
    {ts : Fin l → L.Term (α ⊕ Fin n)} :
    (rel R ts : L.GeometricFormula ι α n).Realize v xs ↔
      Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs) := Iff.rfl

@[simp, grind =] theorem realize_inf {φ ψ : L.GeometricFormula ι α n} :
    (φ ⊓ ψ).Realize v xs ↔ φ.Realize v xs ∧ ψ.Realize v xs := Iff.rfl

@[simp, grind =] theorem realize_iSup {φs : ι → L.GeometricFormula ι α n} :
    (iSup φs).Realize v xs ↔ ∃ i, (φs i).Realize v xs := Iff.rfl

@[simp, grind =] theorem realize_ex {φ : L.GeometricFormula ι α (n + 1)} :
    φ.ex.Realize v xs ↔ ∃ y : M, φ.Realize v (Fin.snoc xs y) := Iff.rfl

private theorem realize_foldr_inf {κ : Type uκ} (l : List κ) (φs : κ → L.GeometricFormula ι α n) :
    ((l.map φs).foldr (· ⊓ ·) ⊤).Realize v xs ↔ ∀ k ∈ l, (φs k).Realize v xs := by
  induction l with | nil => simp | cons k l ih => simp [ih]

/-- Realization of a finite conjunction `iInfFinset s φs`. -/
@[simp, grind =]
theorem realize_iInfFinset {κ : Type uκ} (s : Finset κ) (φs : κ → L.GeometricFormula ι α n) :
    (iInfFinset s φs).Realize v xs ↔ ∀ k ∈ s, (φs k).Realize v xs := by
  rw [iInfFinset, realize_foldr_inf]; simp only [Finset.mem_toList]

/-- Realization of `iSupAlong f φs` whenever `f`-fibers agree semantically. -/
theorem realize_iSupAlong_of_compat {κ : Type uκ} {f : κ → ι}
    (φs : κ → L.GeometricFormula ι α n)
    (hcompat : ∀ k₁ k₂, f k₁ = f k₂ → ((φs k₁).Realize v xs ↔ (φs k₂).Realize v xs)) :
    (iSupAlong f φs).Realize v xs ↔ ∃ k, (φs k).Realize v xs := by
  classical
  rw [iSupAlong, realize_iSup]; constructor
  · rintro ⟨i, hi⟩; split_ifs at hi with h
    · exact ⟨Classical.choose h, hi⟩
    · simp only [realize_bot] at hi
  · rintro ⟨k, hk⟩; have h : ∃ k', f k' = f k := ⟨k, rfl⟩
    exact ⟨f k, by rw [dite_eq_left h]; exact (hcompat _ _ (Classical.choose_spec h)).2 hk⟩

/-- Realization of a reindexed disjunction `iSupAlong f φs` for an injective index map `f`. -/
@[simp, grind =]
theorem realize_iSupAlong {κ : Type uκ} {f : κ → ι} (hf : Function.Injective f)
    (φs : κ → L.GeometricFormula ι α n) :
    (iSupAlong f φs).Realize v xs ↔ ∃ k, (φs k).Realize v xs :=
  realize_iSupAlong_of_compat φs fun _ _ h ↦ by rw [hf h]

/-- Realization of iterated existential quantification `exFin k φ`. -/
@[simp, grind =]
theorem realize_exFin {k : ℕ} {φ : L.GeometricFormula ι α (n + k)} :
    (exFin k φ).Realize v xs ↔ ∃ ys : Fin k → M, φ.Realize v (Fin.append xs ys) := by
  induction k with
  | zero => simp [Fin.append_right_nil xs _ rfl, Unique.exists_iff]
  | succ k ih =>
    simp only [exFin_succ, ih, realize_ex, ← Fin.append_snoc]
    exact ⟨fun ⟨ys, y, h⟩ ↦ ⟨_, h⟩,
      fun ⟨ys, h⟩ ↦ ⟨Fin.init ys, ys (Fin.last k), by rwa [Fin.snoc_init_self]⟩⟩

/-- Realization of full existential closure `φ.exs`. -/
@[simp, grind =]
theorem realize_exs {φ : L.GeometricFormula ι α n} {v : α → M} {xs : Fin 0 → M} :
    φ.exs.Realize v xs ↔ ∃ ys : Fin n → M, φ.Realize v ys := by
  induction n with
  | zero => rw [exs_zero]; exact ⟨fun h ↦ ⟨xs, h⟩, fun ⟨ys, h⟩ ↦ Subsingleton.elim ys xs ▸ h⟩
  | succ n ih =>
    simp only [exs_succ, ih, realize_ex]
    exact ⟨fun ⟨ys, y, h⟩ ↦ ⟨_, h⟩,
      fun ⟨ys, h⟩ ↦ ⟨Fin.init ys, ys (Fin.last n), by rwa [Fin.snoc_init_self]⟩⟩

private theorem snoc_comp_extend {m k : ℕ} (f : Fin m → Fin k) (xs : Fin k → M) (y : M) :
    Fin.snoc xs y ∘ Fin.snoc (Fin.castSucc ∘ f) (Fin.last k) = Fin.snoc (xs ∘ f) y := by
  funext i; induction i using Fin.lastCases <;> simp

/-- Realization of bound-variable relabeling `mapBound f φ`. -/
@[simp, grind =]
theorem realize_mapBound :
    ∀ {m n : ℕ} (f : Fin m → Fin n) (φ : L.GeometricFormula ι α m) (v : α → M)
      (xs : Fin n → M), (mapBound f φ).Realize v xs ↔ φ.Realize v (xs ∘ f) := by
  intro m n f φ; induction φ generalizing n with
  | top | bot => intro v xs; simp [mapBound, top_eq, bot_eq]
  | equal | rel =>
    intro v xs; simp only [mapBound, realize_equal, realize_rel, Term.realize_relabel,
      Sum.elim_comp_map]; rfl
  | inf _ _ ihφ ihψ => intro v xs; simp only [mapBound, inf_eq, realize_inf, ihφ, ihψ]
  | iSup _ ih => intro v xs; simp only [mapBound, realize_iSup, ih]
  | ex _ ih => intro v xs; simp only [mapBound, realize_ex, ih, snoc_comp_extend]

/-- Realization of bound-variable lifting `φ.liftAt n' m`. -/
@[simp, grind =]
theorem realize_liftAt {n n' m : ℕ}
    (φ : L.GeometricFormula ι α n) (v : α → M) (xs : Fin (n + n') → M) :
    (φ.liftAt n' m).Realize v xs ↔
      φ.Realize v (xs ∘ fun i : Fin n ↦
        if (i : ℕ) < m then Fin.castAdd n' i else Fin.addNat i n') :=
  realize_mapBound _ φ v xs

/-- Realization of bound-variable lifting at the outer binder depth `n`. -/
theorem realize_liftAt_self {n n' : ℕ}
    (φ : L.GeometricFormula ι α n) (v : α → M) (xs : Fin (n + n') → M) :
    (φ.liftAt n' n).Realize v xs ↔ φ.Realize v (xs ∘ Fin.castAdd n') := by
  rw [realize_liftAt]; simp

/-- Realization of arity weakening `φ.castLE h`. -/
@[simp, grind =]
theorem realize_castLE {m n : ℕ} (h : m ≤ n)
    (φ : L.GeometricFormula ι α m) (v : α → M) (xs : Fin n → M) :
    (φ.castLE h).Realize v xs ↔ φ.Realize v (xs ∘ Fin.castLE h) :=
  realize_mapBound _ φ v xs

/-- The embedding `toBoundedFormulaInf` preserves realization in every `L`-structure. -/
@[simp, grind =]
theorem realize_toBoundedFormulaInf :
    ∀ {n} (φ : L.GeometricFormula ι α n) (v : α → M) (xs : Fin n → M),
      φ.toBoundedFormulaInf.Realize v xs ↔ φ.Realize v xs := by
  intro n φ; induction φ with
  | top | bot | equal | rel => intro v xs; simp [toBoundedFormulaInf, top_eq, bot_eq]
  | inf _ _ ihφ ihψ =>
    intro v xs
    simp only [toBoundedFormulaInf, inf_eq, BoundedFormulaInf.realize_inf, realize_inf, ihφ, ihψ]
  | iSup _ ih =>
    intro v xs; simp only [toBoundedFormulaInf, BoundedFormulaInf.realize_iSup, realize_iSup, ih]
  | ex _ ih =>
    intro v xs; simp only [toBoundedFormulaInf, BoundedFormulaInf.realize_ex, realize_ex, ih]

end FixedStructure

/-- Forward preservation of bounded geometric formulas along arbitrary `L`-homomorphisms. -/
theorem realize_hom {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {n : ℕ} {φ : L.GeometricFormula ι α n} (f : M →[L] N) {v : α → M} {xs : Fin n → M}
    (h : φ.Realize v xs) : φ.Realize (f ∘ v) (f ∘ xs) := by
  induction φ with
  | top => trivial
  | bot => exact h
  | equal t₁ t₂ =>
    simp only [realize_equal] at h ⊢
    rw [← Sum.comp_elim, HomClass.realize_term, HomClass.realize_term, h]
  | rel R ts =>
    rw [realize_rel] at h ⊢
    convert HomClass.map_rel f R (fun i ↦ (ts i).realize (Sum.elim v xs)) h using 1
    funext i; rw [Function.comp_apply, ← HomClass.realize_term, Sum.comp_elim]
  | inf _ _ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | iSup _ ih => obtain ⟨i, hi⟩ := h; exact ⟨i, ih i hi⟩
  | ex _ ih => obtain ⟨y, hy⟩ := h; exact ⟨f y, by simpa only [Fin.comp_snoc] using ih hy⟩

/-- Invariance of bounded geometric formula realization under `L`-equivalences. -/
@[simp]
theorem realize_equiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {n : ℕ} (e : M ≃[L] N) (φ : L.GeometricFormula ι α n) (v : α → M) (xs : Fin n → M) :
    φ.Realize (e ∘ v) (e ∘ xs) ↔ φ.Realize v xs := by
  refine ⟨fun h ↦ ?_, fun h ↦ realize_hom e.toHom h⟩
  have h' := realize_hom e.symm.toHom h
  have hv : e.symm ∘ e ∘ v = v := funext fun x ↦ e.symm_apply_apply (v x)
  have hxs : e.symm ∘ e ∘ xs = xs := funext fun i ↦ e.symm_apply_apply (xs i)
  rwa [Equiv.coe_toHom, hv, hxs] at h'

end GeometricFormula

/-! ### 3. Geometric Sequents, Geometric Theories, and Axiomatizable Classes -/

/-- A geometric sequent `∀ x₀ ... x_{arity - 1}, lhs → rhs` over `L` with disjunction branching
carrier `ι`. -/
structure GeometricSequent (L : Language.{u, v}) (ι : Type uι) : Type (max u v uι) where
  /-- Number of universally quantified variables in the sequent context. -/
  arity : ℕ
  /-- Antecedent bounded geometric formula of the sequent. -/
  lhs : L.GeometricFormula ι Empty arity
  /-- Consequent bounded geometric formula of the sequent. -/
  rhs : L.GeometricFormula ι Empty arity

namespace GeometricSequent

variable {L : Language.{u, v}} {ι : Type uι}

/-- Realization of a geometric sequent in an `L`-structure `M`. -/
def Realize (s : L.GeometricSequent ι) (M : Type w) [L.Structure M] : Prop :=
  ∀ xs : Fin s.arity → M, s.lhs.Realize Empty.elim xs → s.rhs.Realize Empty.elim xs

theorem realize_def (s : L.GeometricSequent ι) (M : Type w) [L.Structure M] :
    s.Realize M =
      (∀ xs : Fin s.arity → M, s.lhs.Realize Empty.elim xs → s.rhs.Realize Empty.elim xs) := rfl

@[grind =]
theorem realize_iff (s : L.GeometricSequent ι) (M : Type w) [L.Structure M] :
    s.Realize M ↔
      ∀ xs : Fin s.arity → M, s.lhs.Realize Empty.elim xs → s.rhs.Realize Empty.elim xs := Iff.rfl

/-- Invariance of geometric sequent realization under `L`-equivalences. -/
theorem realize_equiv (s : L.GeometricSequent ι) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) : s.Realize M ↔ s.Realize N := by
  simp only [realize_iff]; constructor
  · intro hM ys hys
    have hcomp : e ∘ (e.symm ∘ ys) = ys := funext fun i ↦ e.apply_symm_apply (ys i)
    have h1 : s.lhs.Realize Empty.elim (e.symm ∘ ys) := by
      rw [← GeometricFormula.realize_equiv e]
      simpa only [Subsingleton.elim (e ∘ Empty.elim) Empty.elim, hcomp] using hys
    simpa only [Equiv.coe_toHom, Subsingleton.elim (e ∘ Empty.elim) Empty.elim, hcomp] using
      GeometricFormula.realize_hom e.toHom (hM (e.symm ∘ ys) h1)
  · intro hN xs hxs
    have h1 : s.lhs.Realize Empty.elim (e ∘ xs) := by
      simpa only [Equiv.coe_toHom, Subsingleton.elim (e ∘ Empty.elim) Empty.elim] using
        GeometricFormula.realize_hom e.toHom hxs
    rw [← GeometricFormula.realize_equiv e]
    simpa only [Subsingleton.elim (e ∘ Empty.elim) Empty.elim] using hN (e ∘ xs) h1

end GeometricSequent

/-- An infinitary geometric theory over `L` with disjunction branching carrier `ι`. -/
abbrev GeometricTheory (L : Language.{u, v}) (ι : Type uι) : Type (max u v uι) :=
  Set (L.GeometricSequent ι)

namespace GeometricTheory

variable {L : Language.{u, v}} {ι : Type uι}

/-- Realization of a geometric theory in an `L`-structure `M`. -/
def Realize (T : L.GeometricTheory ι) (M : Type w) [L.Structure M] : Prop :=
  ∀ s ∈ T, s.Realize M

theorem realize_def (T : L.GeometricTheory ι) (M : Type w) [L.Structure M] :
    T.Realize M = (∀ s ∈ T, s.Realize M) := rfl

@[grind =]
theorem realize_iff (T : L.GeometricTheory ι) (M : Type w) [L.Structure M] :
    T.Realize M ↔ ∀ s ∈ T, s.Realize M := Iff.rfl

/-- Invariance of geometric theory realization under `L`-equivalences. -/
theorem realize_equiv (T : L.GeometricTheory ι) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) : T.Realize M ↔ T.Realize N :=
  forall₂_congr fun s _ ↦ s.realize_equiv e

end GeometricTheory

/-- A class `C` of `L`-structures in universe `w` is geometrically axiomatizable over `ι` if
there exists an `L.GeometricTheory ι` whose models in universe `w` are precisely the members
of `C`. -/
def IsGeometricAxiomatizable (L : Language.{u, v}) (ι : Type uι)
    (C : ∀ (M : Type w) [L.Structure M], Prop) : Prop :=
  ∃ T : L.GeometricTheory ι, ∀ (M : Type w) [L.Structure M], C M ↔ T.Realize M

/-! ### 4. Directed Colimits Along Homomorphisms and Colimit Preservation -/

section HomDirectLimitSection

variable {L : Language.{u, v}} {I : Type w} [Preorder I]
variable {M : I → Type w'} [∀ i, L.Structure (M i)]
variable (f : ∀ i j : I, i ≤ j → M i →[L] M j)

namespace HomDirectLimit

/-- Transports a family of staged elements `x : β → Σ i, M i` to a common upper bound stage `i`. -/
def unify {β : Type*} (x : β → Σ i, M i) (i : I)
    (hi : i ∈ upperBounds (Set.range (fun a ↦ (x a).1))) (a : β) : M i :=
  f (x a).1 i (hi ⟨a, rfl⟩) (x a).2

private theorem comp_unify [DirectedSystem M fun i j h ↦ f i j h]
    {β : Type*} (x : β → Σ i, M i) {i j : I} (hij : i ≤ j)
    (hi : i ∈ upperBounds (Set.range (fun a ↦ (x a).1))) :
    f i j hij ∘ unify f x i hi = unify f x j (fun _ hk ↦ le_trans (hi hk) hij) := by
  ext a; exact DirectedSystem.map_map f _ hij _

variable [DirectedSystem M fun i j h ↦ f i j h] [IsDirectedOrder I]

/-- Equivalence relation on `Σ i, M i` identifying elements equal at some common upper stage. -/
@[instance_reducible]
def setoid : Setoid (Σ i, M i) where
  r x y := ∃ (k : I) (hxk : x.1 ≤ k) (hyk : y.1 ≤ k), f x.1 k hxk x.2 = f y.1 k hyk y.2
  iseqv :=
    ⟨fun x ↦ ⟨x.1, le_rfl, le_rfl, rfl⟩, fun ⟨k, hxk, hyk, h⟩ ↦ ⟨k, hyk, hxk, h.symm⟩,
     fun ⟨k₁, hxk₁, hyk₁, h₁⟩ ⟨k₂, hyk₂, hzk₂, h₂⟩ ↦ by
       obtain ⟨k, hk₁, hk₂⟩ := directed_of (· ≤ ·) k₁ k₂
       refine ⟨k, hxk₁.trans hk₁, hzk₂.trans hk₂, ?_⟩
       rw [← DirectedSystem.map_map f hxk₁ hk₁, h₁, DirectedSystem.map_map f hyk₁ hk₁,
         ← DirectedSystem.map_map f hzk₂ hk₂, ← h₂, DirectedSystem.map_map f hyk₂ hk₂]⟩

end HomDirectLimit

/-- The quotient colimit carrier of a directed system of `L`-structures and `L`-homomorphisms. -/
abbrev HomDirectLimit [DirectedSystem M fun i j h ↦ f i j h] [IsDirectedOrder I] :
    Type (max w w') :=
  Quotient (HomDirectLimit.setoid f)

namespace HomDirectLimit

variable [DirectedSystem M fun i j h ↦ f i j h] [IsDirectedOrder I]

private theorem exists_map_eq_of_forall_equiv :
    ∀ {n : ℕ} {i : I} (u v : Fin n → M i),
      (∀ a : Fin n, (setoid f).r ⟨i, u a⟩ ⟨i, v a⟩) →
      ∃ (m : I) (him : i ≤ m), ∀ a : Fin n, f i m him (u a) = f i m him (v a)
  | 0, i, _, _, _ => ⟨i, le_rfl, fun a ↦ a.elim0⟩
  | n + 1, i, u, v, huv => by
    obtain ⟨m₁, him₁, hm₁⟩ := exists_map_eq_of_forall_equiv
      (fun a : Fin n ↦ u a.castSucc) (fun a : Fin n ↦ v a.castSucc) (fun a ↦ huv a.castSucc)
    obtain ⟨k, hik₁, hik₂, hk⟩ := huv (Fin.last n)
    obtain ⟨m, hm₁m, hkm⟩ := directed_of (· ≤ ·) m₁ k
    refine ⟨m, him₁.trans hm₁m, fun a ↦ ?_⟩
    induction a using Fin.lastCases with
    | last => rw [← DirectedSystem.map_map f hik₁ hkm, hk, DirectedSystem.map_map f hik₂ hkm]
    | cast j => rw [← DirectedSystem.map_map f him₁ hm₁m, hm₁ j, DirectedSystem.map_map f him₁ hm₁m]

variable [Nonempty I]

private theorem exists_unify_eq {n : ℕ} {x y : Fin n → Σ i, M i}
    (hxy : ∀ a : Fin n, (setoid f).r (x a) (y a)) :
    ∃ (i : I) (hx : i ∈ upperBounds (Set.range (fun a ↦ (x a).1)))
      (hy : i ∈ upperBounds (Set.range (fun a ↦ (y a).1))),
      unify f x i hx = unify f y i hy := by
  obtain ⟨i₀, hi₀⟩ := Finite.bddAbove_range (Sum.elim (fun a ↦ (x a).1) (fun a ↦ (y a).1))
  have hx₀ : i₀ ∈ upperBounds (Set.range (fun a ↦ (x a).1)) :=
    fun _ ⟨a, ha⟩ ↦ ha ▸ hi₀ ⟨Sum.inl a, rfl⟩
  have hy₀ : i₀ ∈ upperBounds (Set.range (fun a ↦ (y a).1)) :=
    fun _ ⟨a, ha⟩ ↦ ha ▸ hi₀ ⟨Sum.inr a, rfl⟩
  have huv : ∀ a : Fin n, (setoid f).r ⟨i₀, unify f x i₀ hx₀ a⟩ ⟨i₀, unify f y i₀ hy₀ a⟩ := by
    intro a; obtain ⟨k, hxk, hyk, hk⟩ := hxy a
    obtain ⟨m, hi₀m, hkm⟩ := directed_of (· ≤ ·) i₀ k
    refine ⟨m, hi₀m, hi₀m, ?_⟩
    simp only [unify, DirectedSystem.map_map f]
    rw [← DirectedSystem.map_map f hxk hkm, hk, DirectedSystem.map_map f hyk hkm]
  obtain ⟨m, him, hm⟩ := exists_map_eq_of_forall_equiv f _ _ huv
  refine ⟨m, fun _ h ↦ le_trans (hx₀ h) him, fun _ h ↦ le_trans (hy₀ h) him, funext fun a ↦ ?_⟩
  rw [← comp_unify f x him hx₀, ← comp_unify f y him hy₀]; exact hm a

/-- Auxiliary `L.Structure` on `Σ i, M i` evaluating symbols at a chosen upper bound stage. -/
@[instance_reducible]
noncomputable def sigmaStructure : L.Structure (Σ i, M i) where
  funMap {n} fn x :=
    let h := Finite.bddAbove_range (fun a : Fin n ↦ (x a).1)
    ⟨Classical.choose h, Structure.funMap fn (unify f x _ (Classical.choose_spec h))⟩
  RelMap {_n} R x :=
    ∃ (i : I) (hi : i ∈ upperBounds (Set.range (fun a ↦ (x a).1))),
      Structure.RelMap R (unify f x i hi)

private theorem funMap_equiv_unify {_n : ℕ} (fn : L.Functions _n) (x : Fin _n → Σ i, M i)
    (i : I) (hi : i ∈ upperBounds (Set.range (fun a ↦ (x a).1))) :
    (setoid f).r (@Structure.funMap _ _ (sigmaStructure f) _n fn x)
      ⟨i, Structure.funMap fn (unify f x i hi)⟩ := by
  let j := Classical.choose (Finite.bddAbove_range (fun a : Fin _n ↦ (x a).1))
  have hj := Classical.choose_spec (Finite.bddAbove_range (fun a : Fin _n ↦ (x a).1))
  obtain ⟨k, hjk, hik⟩ := directed_of (· ≤ ·) j i
  refine ⟨k, hjk, hik, ?_⟩
  change f j k hjk (Structure.funMap fn (unify f x j hj)) =
    f i k hik (Structure.funMap fn (unify f x i hi))
  rw [(f j k hjk).map_fun, (f i k hik).map_fun, comp_unify f x hjk hj, comp_unify f x hik hi]

/-- Prestructure on `Σ i, M i` compatible with `HomDirectLimit.setoid`. -/
@[instance_reducible]
noncomputable def prestructure : L.Prestructure (setoid f) where
  toStructure := sigmaStructure f
  fun_equiv {n} {fn} x y hxy := by
    obtain ⟨i, hx, hy, h⟩ := exists_unify_eq f hxy
    refine (setoid f).iseqv.trans (funMap_equiv_unify f fn x i hx)
      ((setoid f).iseqv.trans ?_ ((setoid f).iseqv.symm (funMap_equiv_unify f fn y i hy)))
    rw [h]
  rel_equiv {n} {R} x y hxy := by
    obtain ⟨i, hx, hy, h⟩ := exists_unify_eq f hxy
    apply propext; constructor
    · rintro ⟨i₁, hi₁, hrel⟩; obtain ⟨m, hi₁m, him⟩ := directed_of (· ≤ ·) i₁ i
      have hm_rel : Structure.RelMap R (unify f x m (fun _ hk ↦ le_trans (hi₁ hk) hi₁m)) := by
        rw [← comp_unify f x hi₁m hi₁]; exact (f i₁ m hi₁m).map_rel R _ hrel
      rw [← comp_unify f x him hx, h, comp_unify f y him hy] at hm_rel; exact ⟨m, _, hm_rel⟩
    · rintro ⟨i₁, hi₁, hrel⟩; obtain ⟨m, hi₁m, him⟩ := directed_of (· ≤ ·) i₁ i
      have hm_rel : Structure.RelMap R (unify f y m (fun _ hk ↦ le_trans (hi₁ hk) hi₁m)) := by
        rw [← comp_unify f y hi₁m hi₁]; exact (f i₁ m hi₁m).map_rel R _ hrel
      rw [← comp_unify f y him hy, ← h, comp_unify f x him hx] at hm_rel; exact ⟨m, _, hm_rel⟩

/-- Canonical `L.Structure` on `HomDirectLimit f`. -/
noncomputable instance instStructure : L.Structure (HomDirectLimit f) :=
  @Language.quotientStructure L (Σ i, M i) (setoid f) (prestructure f)

/-- Canonical cocone `L`-homomorphism from stage `i` into `HomDirectLimit f`. -/
def cocone (i : I) : M i →[L] HomDirectLimit f where
  toFun x := Quotient.mk (setoid f) ⟨i, x⟩
  map_fun' {n} fn x := by
    change Quotient.mk (setoid f) ⟨i, Structure.funMap fn x⟩ =
      @Structure.funMap L (HomDirectLimit f)
        (@Language.quotientStructure L (Σ i, M i) (setoid f) (prestructure f))
        n fn (fun a ↦ Quotient.mk (setoid f) ⟨i, x a⟩)
    rw [@Language.funMap_quotient_mk' L (Σ i, M i) (setoid f) (prestructure f) n fn
      (fun a ↦ ⟨i, x a⟩), Quotient.eq]
    have hi : i ∈ upperBounds (Set.range (fun a : Fin n ↦ (⟨i, x a⟩ : Σ k, M k).1)) :=
      fun _ ⟨_, ha⟩ ↦ ha ▸ le_rfl
    have hunif : unify f (fun a : Fin n ↦ ⟨i, x a⟩) i hi = x := by
      ext a; exact DirectedSystem.map_self f (x a)
    have heq := funMap_equiv_unify f fn (fun a ↦ ⟨i, x a⟩) i hi
    rw [hunif] at heq; exact (setoid f).iseqv.symm heq
  map_rel' {n} R x hx := by
    change @Structure.RelMap L (HomDirectLimit f)
      (@Language.quotientStructure L (Σ i, M i) (setoid f) (prestructure f))
      n R (fun a ↦ Quotient.mk (setoid f) ⟨i, x a⟩)
    rw [@Language.relMap_quotient_mk' L (Σ i, M i) (setoid f) (prestructure f) n R
      (fun a ↦ ⟨i, x a⟩)]
    have hi : i ∈ upperBounds (Set.range (fun a : Fin n ↦ (⟨i, x a⟩ : Σ k, M k).1)) :=
      fun _ ⟨_, ha⟩ ↦ ha ▸ le_rfl
    refine ⟨i, hi, ?_⟩
    have hunif : unify f (fun a : Fin n ↦ ⟨i, x a⟩) i hi = x := by
      ext a; exact DirectedSystem.map_self f (x a)
    rw [hunif]; exact hx

@[simp]
theorem cocone_apply (i : I) (x : M i) :
    cocone f i x = Quotient.mk (setoid f) ⟨i, x⟩ := rfl

/-- Cocone compatibility with transition maps: `cocone f j (f i j hij x) = cocone f i x`. -/
theorem cocone_comp_map {i j : I} (hij : i ≤ j) (x : M i) :
    cocone f j (f i j hij x) = cocone f i x := by
  rw [cocone_apply, cocone_apply, Quotient.eq]
  exact ⟨j, le_rfl, hij, DirectedSystem.map_self f (f i j hij x)⟩

/-- Every element of `HomDirectLimit f` is in the image of `cocone f i` for some stage `i`. -/
theorem exists_cocone_eq (z : HomDirectLimit f) : ∃ (i : I) (x : M i), cocone f i x = z := by
  induction z using Quotient.inductionOn with | _ p => exact ⟨p.1, p.2, rfl⟩

/-- Every finite tuple in `HomDirectLimit f` lifts to a tuple at a common stage `i`. -/
theorem exists_cocone_tuple {n : ℕ} (xs : Fin n → HomDirectLimit f) :
    ∃ (i : I) (ys : Fin n → M i), xs = cocone f i ∘ ys := by
  obtain ⟨i, hi⟩ := Finite.bddAbove_range (fun a : Fin n ↦ (xs a).out.1)
  refine ⟨i, fun a ↦ f (xs a).out.1 i (hi ⟨a, rfl⟩) (xs a).out.2, ?_⟩
  ext a; rw [Function.comp_apply, cocone_comp_map]; exact (Quotient.out_eq (xs a)).symm

/-- Equality of cocone images holds iff the elements become equal at a common later stage. -/
theorem cocone_eq_iff (i : I) (x y : M i) :
    cocone f i x = cocone f i y ↔ ∃ (j : I) (hij : i ≤ j), f i j hij x = f i j hij y := by
  rw [cocone_apply, cocone_apply, Quotient.eq]
  exact ⟨fun ⟨j, hij₁, _, h⟩ ↦ ⟨j, hij₁, h⟩, fun ⟨j, hij, h⟩ ↦ ⟨j, hij, hij, h⟩⟩

/-- Relational atoms on cocone images hold iff they hold at some later stage. -/
theorem relMap_cocone_iff {n : ℕ} (R : L.Relations n) (i : I) (x : Fin n → M i) :
    Structure.RelMap R (cocone f i ∘ x) ↔
      ∃ (j : I) (hij : i ≤ j), Structure.RelMap R (f i j hij ∘ x) := by
  change @Structure.RelMap L (HomDirectLimit f)
      (@Language.quotientStructure L (Σ i, M i) (setoid f) (prestructure f))
      n R (fun a ↦ Quotient.mk (setoid f) ⟨i, x a⟩) ↔ _
  rw [@Language.relMap_quotient_mk' L (Σ i, M i) (setoid f) (prestructure f) n R
    (fun a ↦ ⟨i, x a⟩)]
  constructor
  · rintro ⟨k, hk, hrel⟩; obtain ⟨j, hij, hkj⟩ := directed_of (· ≤ ·) i k
    refine ⟨j, hij, ?_⟩
    have hrel' := (f k j hkj).map_rel R _ hrel
    rw [comp_unify f (fun a ↦ ⟨i, x a⟩) hkj hk] at hrel'
    have hunif : unify f (fun a : Fin n ↦ ⟨i, x a⟩) j
        (fun _ h ↦ le_trans (hk h) hkj) = f i j hij ∘ x := by ext a; rfl
    rwa [hunif] at hrel'
  · rintro ⟨j, hij, hrel⟩
    have hj : j ∈ upperBounds (Set.range (fun a : Fin n ↦ (⟨i, x a⟩ : Σ k, M k).1)) :=
      fun _ ⟨_, ha⟩ ↦ ha ▸ hij
    have hunif : unify f (fun a : Fin n ↦ ⟨i, x a⟩) j hj = f i j hij ∘ x := by ext a; rfl
    exact ⟨j, hj, hunif ▸ hrel⟩

end HomDirectLimit

namespace GeometricFormula

/-- **Directed-colimit reflection and preservation**: a bounded geometric formula holds in
`HomDirectLimit f` under cocone valuations from stage `i` if and only if it holds at some stage
`j ≥ i` under the transition homomorphisms `f i j hij`. -/
theorem realize_homDirectLimit_iff [DirectedSystem M fun i j h ↦ f i j h]
    [IsDirectedOrder I] [Nonempty I] {ι : Type uι} {α : Type u'} {n : ℕ}
    (φ : L.GeometricFormula ι α n) (i : I) (v : α → M i) (xs : Fin n → M i) :
    φ.Realize (HomDirectLimit.cocone f i ∘ v) (HomDirectLimit.cocone f i ∘ xs) ↔
      ∃ (j : I) (hij : i ≤ j), φ.Realize (f i j hij ∘ v) (f i j hij ∘ xs) := by
  constructor
  · induction φ generalizing i with
    | top => intro _; exact ⟨i, le_rfl, trivial⟩
    | bot => intro h; exact False.elim h
    | equal t₁ t₂ =>
      intro h; simp only [realize_equal, ← Sum.comp_elim, HomClass.realize_term] at h ⊢
      exact (HomDirectLimit.cocone_eq_iff f i _ _).1 h
    | rel R ts =>
      intro h; simp only [realize_rel] at h ⊢
      have h1 : Structure.RelMap R
          (HomDirectLimit.cocone f i ∘ fun a ↦ (ts a).realize (Sum.elim v xs)) := by
        convert h using 1; funext a
        rw [Function.comp_apply, ← HomClass.realize_term, Sum.comp_elim]
      obtain ⟨j, hij, hj⟩ := (HomDirectLimit.relMap_cocone_iff f R i _).1 h1
      refine ⟨j, hij, ?_⟩
      convert hj using 1; funext a
      rw [Function.comp_apply, ← HomClass.realize_term, Sum.comp_elim]
    | inf _ _ ihφ ihψ =>
      intro h
      obtain ⟨j₁, hij₁, h₁⟩ := ihφ i v xs h.1; obtain ⟨j₂, hij₂, h₂⟩ := ihψ i v xs h.2
      obtain ⟨j, hj₁j, hj₂j⟩ := directed_of (· ≤ ·) j₁ j₂
      refine ⟨j, hij₁.trans hj₁j, ?_⟩
      have h₁' := realize_hom (f j₁ j hj₁j) h₁; have h₂' := realize_hom (f j₂ j hj₂j) h₂
      have hc₁ : f j₁ j hj₁j ∘ f i j₁ hij₁ = f i j (hij₁.trans hj₁j) :=
        funext fun z ↦ DirectedSystem.map_map f hij₁ hj₁j z
      have hc₂ : f j₂ j hj₂j ∘ f i j₂ hij₂ = f i j (hij₁.trans hj₁j) :=
        funext fun z ↦ DirectedSystem.map_map f hij₂ hj₂j z
      rw [← Function.comp_assoc, hc₁, ← Function.comp_assoc, hc₁] at h₁'
      rw [← Function.comp_assoc, hc₂, ← Function.comp_assoc, hc₂] at h₂'
      exact ⟨h₁', h₂'⟩
    | iSup _ ih =>
      intro h; rw [realize_iSup] at h
      obtain ⟨k, hk⟩ := h; obtain ⟨j, hij, hj⟩ := ih k i v xs hk; exact ⟨j, hij, k, hj⟩
    | ex _ ih =>
      intro h; rw [realize_ex] at h
      obtain ⟨y, hy⟩ := h; obtain ⟨i', y', rfl⟩ := HomDirectLimit.exists_cocone_eq f y
      obtain ⟨k, hik, hi'k⟩ := directed_of (· ≤ ·) i i'
      have hcoc_i : HomDirectLimit.cocone f i = HomDirectLimit.cocone f k ∘ f i k hik :=
        funext fun z ↦ (HomDirectLimit.cocone_comp_map f hik z).symm
      have hcoc_y : HomDirectLimit.cocone f i' y' = HomDirectLimit.cocone f k (f i' k hi'k y') :=
        (HomDirectLimit.cocone_comp_map f hi'k y').symm
      rw [hcoc_i, hcoc_y, Function.comp_assoc, Function.comp_assoc, ← Fin.comp_snoc] at hy
      obtain ⟨j, hkj, hj⟩ := ih k (f i k hik ∘ v) (Fin.snoc (f i k hik ∘ xs) (f i' k hi'k y')) hy
      refine ⟨j, hik.trans hkj, f i' j (hi'k.trans hkj) y', ?_⟩
      have hc : f k j hkj ∘ f i k hik = f i j (hik.trans hkj) :=
        funext fun z ↦ DirectedSystem.map_map f hik hkj z
      rw [← Function.comp_assoc, hc, Fin.comp_snoc, ← Function.comp_assoc, hc,
        DirectedSystem.map_map f hi'k hkj] at hj
      exact hj
  · rintro ⟨j, hij, hj⟩
    have hcoc := realize_hom (HomDirectLimit.cocone f j) hj
    have hcomp : HomDirectLimit.cocone f j ∘ f i j hij = HomDirectLimit.cocone f i :=
      funext fun z ↦ HomDirectLimit.cocone_comp_map f hij z
    rwa [← Function.comp_assoc, hcomp, ← Function.comp_assoc, hcomp] at hcoc

/-- Specialization of `realize_homDirectLimit_iff` to formulas with no free variables. -/
theorem realize_homDirectLimit_empty_iff [DirectedSystem M fun i j h ↦ f i j h]
    [IsDirectedOrder I] [Nonempty I] {ι : Type uι} {n : ℕ}
    (φ : L.GeometricFormula ι Empty n) (i : I) (xs : Fin n → M i) :
    φ.Realize Empty.elim (HomDirectLimit.cocone f i ∘ xs) ↔
      ∃ (j : I) (hij : i ≤ j), φ.Realize Empty.elim (f i j hij ∘ xs) := by
  have h := realize_homDirectLimit_iff f φ i Empty.elim xs
  simpa only [Subsingleton.elim (HomDirectLimit.cocone f i ∘ Empty.elim) Empty.elim,
    Subsingleton.elim (f _ _ _ ∘ Empty.elim) Empty.elim] using h

end GeometricFormula

end HomDirectLimitSection

/-- Every geometric theory is preserved under directed colimits along arbitrary
`L`-homomorphisms across arbitrary universes. -/
theorem GeometricTheory.realize_homDirectLimit {L : Language.{u, v}} {ι : Type uι}
    (T : L.GeometricTheory ι) {I : Type w} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {M : I → Type w'} [∀ i, L.Structure (M i)] (f : ∀ i j : I, i ≤ j → M i →[L] M j)
    [DirectedSystem M fun i j h ↦ f i j h] (hM : ∀ i, T.Realize (M i)) :
    T.Realize (HomDirectLimit f) := by
  intro s hs xs hlhs
  obtain ⟨i, ys, rfl⟩ := HomDirectLimit.exists_cocone_tuple f xs
  obtain ⟨j, hij, hj⟩ := (GeometricFormula.realize_homDirectLimit_empty_iff f s.lhs i ys).1 hlhs
  exact (GeometricFormula.realize_homDirectLimit_empty_iff f s.rhs i ys).2
    ⟨j, hij, hM j s hs (f i j hij ∘ ys) hj⟩

/-- Any class of `L`-structures in universe `w` axiomatized by a geometric theory is closed under
`Type w`-indexed directed colimits along arbitrary `L`-homomorphisms (since `HomDirectLimit f`
lives in `Type (max wI w)`, direct membership in `C : ∀ (M : Type w) [L.Structure M], Prop`
requires `I : Type w` or `I : Type 0`; for general `[Small.{w} I]`, see `homDirectLimit_small`). -/
theorem IsGeometricAxiomatizable.homDirectLimit {L : Language.{u, v}} {ι : Type uι}
    {C : ∀ (M : Type w) [L.Structure M], Prop} (hC : IsGeometricAxiomatizable L ι C)
    {I : Type w} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {M : I → Type w} [∀ i, L.Structure (M i)] (f : ∀ i j : I, i ≤ j → M i →[L] M j)
    [DirectedSystem M fun i j h ↦ f i j h] (hM : ∀ i, C (M i)) :
    C (HomDirectLimit f) := by
  obtain ⟨T, hT⟩ := hC
  exact (hT (HomDirectLimit f)).2 (T.realize_homDirectLimit f fun i ↦ (hT (M i)).1 (hM i))

/-- Closure of a geometrically axiomatizable class under `Type 0`-indexed directed colimits. -/
theorem IsGeometricAxiomatizable.homDirectLimit₀ {L : Language.{u, v}} {ι : Type uι}
    {C : ∀ (M : Type w) [L.Structure M], Prop} (hC : IsGeometricAxiomatizable L ι C)
    {I : Type 0} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {M : I → Type w} [∀ i, L.Structure (M i)] (f : ∀ i j : I, i ≤ j → M i →[L] M j)
    [DirectedSystem M fun i j h ↦ f i j h] (hM : ∀ i, C (M i)) :
    C (HomDirectLimit f) := by
  obtain ⟨T, hT⟩ := hC
  exact (hT (HomDirectLimit f)).2 (T.realize_homDirectLimit f fun i ↦ (hT (M i)).1 (hM i))

/-- Closure of a geometrically axiomatizable class in universe `w` under directed colimits along
any `w`-small index preorder `I : Type w'`, yielding an `L`-equivalent representative in
`Type w`. -/
theorem IsGeometricAxiomatizable.homDirectLimit_small {L : Language.{u, v}} {ι : Type uι}
    {C : ∀ (M : Type w) [L.Structure M], Prop} (hC : IsGeometricAxiomatizable L ι C)
    {I : Type w'} [Small.{w} I] [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {M : I → Type w} [∀ i, L.Structure (M i)] (f : ∀ i j : I, i ≤ j → M i →[L] M j)
    [DirectedSystem M fun i j h ↦ f i j h] (hM : ∀ i, C (M i)) :
    ∃ (N : Type w) (_ : L.Structure N), Nonempty (N ≃[L] HomDirectLimit f) ∧ C N := by
  obtain ⟨T, hT⟩ := hC
  have : Small.{w} (HomDirectLimit f) := small_of_surjective Quotient.mk_surjective
  let e₀ := equivShrink (HomDirectLimit f)
  let _ : L.Structure (Shrink.{w} (HomDirectLimit f)) := e₀.inducedStructure
  let e : Shrink.{w} (HomDirectLimit f) ≃[L] HomDirectLimit f := e₀.inducedStructureEquiv.symm
  refine ⟨Shrink.{w} (HomDirectLimit f), inferInstance, ⟨e⟩, ?_⟩
  exact (hT _).2 ((T.realize_equiv e).2 (T.realize_homDirectLimit f fun i ↦ (hT _).1 (hM i)))

/-- Contrapositive criterion: a class `C` failing closure under a `Type 0`-indexed directed
colimit is not geometrically axiomatizable over any branching carrier `ι`. -/
theorem IsGeometricAxiomatizable.not_of_not_homDirectLimit₀ {L : Language.{u, v}} {ι : Type uι}
    {C : ∀ (M : Type w) [L.Structure M], Prop}
    {I : Type 0} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {M : I → Type w} [∀ i, L.Structure (M i)] (f : ∀ i j : I, i ≤ j → M i →[L] M j)
    [DirectedSystem M fun i j h ↦ f i j h] (hM : ∀ i, C (M i))
    (hcol : ¬ C (HomDirectLimit f)) : ¬ IsGeometricAxiomatizable L ι C :=
  fun hC ↦ hcol (hC.homDirectLimit₀ f hM)

/-! ### 5. Concrete Positive and Negative Witnesses in `FirstOrder.Language.group` -/

section GroupWitnesses

open TauCeti.Group

/-- Term representing the `k`-fold product `t * ... * t` in `FirstOrder.Language.group`. -/
def groupPowTerm {α : Type*} (t : Language.group.Term α) : ℕ → Language.group.Term α
  | 0 => 1
  | k + 1 => groupPowTerm t k * t

@[simp]
theorem realize_groupPowTerm {G : Type*} [Monoid G] [Inv G] {α : Type*}
    (v : α → G) (t : Language.group.Term α) (k : ℕ) :
    @Language.Term.realize Language.group G (structureOfGroup G) α v (groupPowTerm t k) =
      (@Language.Term.realize Language.group G (structureOfGroup G) α v t) ^ k := by
  induction k with
  | zero => rw [groupPowTerm, pow_zero, realize_one]
  | succ k ih => rw [groupPowTerm, pow_succ, realize_mul, ih]

private theorem one_eq_oneOfStructure {G : Type*} {S : Language.group.Structure G}
    {o : One G} {i : Inv G} {m : Mul G} (h : @structureOfGroup G o i m = S) :
    @One.one G o = @One.one G (@oneOfStructure G S) := by
  let _ : Language.group.Structure G := S
  have h1 : @Language.Structure.funMap Language.group G
      (@structureOfGroup G o i m) 0 oneFunc ![] = Structure.funMap oneFunc (![] : Fin 0 → G) := by
    rw [h]
  rw [← oneOfStructure_one G] at h1
  exact (@funMap_one G o i m ![]).symm.trans h1

private theorem mul_eq_mulOfStructure {G : Type*} {S : Language.group.Structure G}
    {o : One G} {i : Inv G} {m : Mul G} (h : @structureOfGroup G o i m = S) (x y : G) :
    @Mul.mul G m x y = @Mul.mul G (@mulOfStructure G S) x y := by
  let _ : Language.group.Structure G := S
  let v : Fin 2 → G := ![x, y]
  have h2 : @Language.Structure.funMap Language.group G
      (@structureOfGroup G o i m) 2 mulFunc v = Structure.funMap mulFunc v := by rw [h]
  rw [← mulOfStructure_mul G x y] at h2
  exact (@funMap_mul G o i m v).symm.trans h2

private theorem groupLanguageHom_map_one {G₁ G₂ : Type*} [One G₁] [Inv G₁] [Mul G₁]
    {S₂ : Language.group.Structure G₂}
    (φ : @Language.Hom Language.group G₁ G₂ (structureOfGroup G₁) S₂) :
    φ 1 = @One.one G₂ (@oneOfStructure G₂ S₂) := by
  let _ : Language.group.Structure G₁ := structureOfGroup G₁
  let _ : Language.group.Structure G₂ := S₂
  let u : Fin 0 → G₁ := ![]
  have h := φ.map_fun oneFunc u
  have hone₁ : @Language.Structure.funMap Language.group G₁
      (structureOfGroup G₁) 0 oneFunc u = 1 := @funMap_one G₁ _ _ _ u
  rw [hone₁] at h
  have hu : ⇑φ ∘ u = ![] := Subsingleton.elim _ _
  exact h.trans (hu ▸ (@oneOfStructure_one G₂ S₂).symm)

private theorem groupLanguageHom_map_mul {G₁ G₂ : Type*} [One G₁] [Inv G₁] [Mul G₁]
    {S₂ : Language.group.Structure G₂}
    (φ : @Language.Hom Language.group G₁ G₂ (structureOfGroup G₁) S₂) (x y : G₁) :
    φ (x * y) = @Mul.mul G₂ (@mulOfStructure G₂ S₂) (φ x) (φ y) := by
  let _ : Language.group.Structure G₁ := structureOfGroup G₁
  let _ : Language.group.Structure G₂ := S₂
  let v : Fin 2 → G₁ := ![x, y]
  have h := φ.map_fun mulFunc v
  have hmul₁ : @Language.Structure.funMap Language.group G₁
      (structureOfGroup G₁) 2 mulFunc v = x * y := @funMap_mul G₁ _ _ _ v
  rw [hmul₁] at h
  have hv : ⇑φ ∘ v = ![φ x, φ y] := by ext i; fin_cases i <;> rfl
  exact h.trans (hv ▸ (@mulOfStructure_mul G₂ S₂ (φ x) (φ y)).symm)

private abbrev groupAssocSequent : Language.group.GeometricSequent ℕ :=
  ⟨3, ⊤, .equal ((&0 * &1) * &2) (&0 * (&1 * &2))⟩

private abbrev groupOneMulSequent : Language.group.GeometricSequent ℕ :=
  ⟨1, ⊤, .equal ((1 : Language.group.Term _) * &0) &0⟩

private abbrev groupInvMulSequent : Language.group.GeometricSequent ℕ :=
  ⟨1, ⊤, .equal ((&0 : Language.group.Term _)⁻¹ * &0) 1⟩

private abbrev groupCommSequent : Language.group.GeometricSequent ℕ :=
  ⟨2, ⊤, .equal (&0 * &1) (&1 * &0)⟩

private abbrev torsionFreeSequent (k : ℕ) : Language.group.GeometricSequent ℕ :=
  ⟨1, .equal (groupPowTerm (&0) (k + 1)) 1, .equal (&0) 1⟩

private abbrev torsionSequent : Language.group.GeometricSequent ℕ :=
  ⟨1, ⊤, .iSup fun k : ℕ ↦ .equal (groupPowTerm (&0) (k + 1)) 1⟩

/-- Countable geometric theory axiomatizing torsion-free abelian groups in `Language.group`. -/
@[no_expose]
def torsionFreeAbelianGroupTheory : GeometricTheory Language.group ℕ :=
  {groupAssocSequent, groupOneMulSequent, groupInvMulSequent, groupCommSequent} ∪
    Set.range torsionFreeSequent

/-- The geometric theory `torsionFreeAbelianGroupTheory` is countable. -/
theorem countable_torsionFreeAbelianGroupTheory : torsionFreeAbelianGroupTheory.Countable :=
  Set.Countable.union (((Set.countable_singleton _).insert _).insert _ |>.insert _)
    (Set.countable_range torsionFreeSequent)

/-- Countable geometric theory axiomatizing torsion (periodic) groups in `Language.group`. -/
@[no_expose]
def torsionGroupTheory : GeometricTheory Language.group ℕ :=
  {groupAssocSequent, groupOneMulSequent, groupInvMulSequent, torsionSequent}

/-- The geometric theory `torsionGroupTheory` is countable. -/
theorem countable_torsionGroupTheory : torsionGroupTheory.Countable :=
  (((Set.countable_singleton _).insert _).insert _).insert _

/-- Class of `Language.group`-structures forming a torsion-free abelian group. -/
def IsTorsionFreeAbelianGroup (M : Type w) [Language.group.Structure M] : Prop :=
  ∃ (_ : CommGroup M), structureOfGroup M = ‹Language.group.Structure M› ∧
    ∀ (x : M) (n : ℕ), 0 < n → x ^ n = 1 → x = 1

/-- Class of `Language.group`-structures forming a torsion group (`∀ x, ∃ n > 0, x^n = 1`). -/
def IsTorsionGroup (M : Type w) [Language.group.Structure M] : Prop :=
  ∃ (_ : Group M), structureOfGroup M = ‹Language.group.Structure M› ∧
    ∀ x : M, ∃ n : ℕ, 0 < n ∧ x ^ n = 1

/-- Class of `Language.group`-structures forming a group of bounded exponent. -/
def IsBoundedExponentGroup (M : Type w) [Language.group.Structure M] : Prop :=
  ∃ (_ : Group M), structureOfGroup M = ‹Language.group.Structure M› ∧
    ∃ n : ℕ, 0 < n ∧ ∀ x : M, x ^ n = 1

/-- Class of `Language.group`-structures that are finite groups. -/
def IsFiniteGroup (M : Type w) [Language.group.Structure M] : Prop :=
  ∃ (_ : Group M), structureOfGroup M = ‹Language.group.Structure M› ∧ Finite M

/-- Class of `Language.group`-structures that are cyclic groups. -/
def IsCyclicGroup (M : Type w) [Language.group.Structure M] : Prop :=
  ∃ (_ : Group M), structureOfGroup M = ‹Language.group.Structure M› ∧
    ∃ g : M, ∀ x : M, ∃ z : ℤ, x = g ^ z

private theorem group_of_sequents (M : Type w) [Language.group.Structure M]
    (hass : groupAssocSequent.Realize M) (hone : groupOneMulSequent.Realize M)
    (hinv : groupInvMulSequent.Realize M) :
    ∃ (g : Group M),
      @structureOfGroup M g.toOne g.toInv g.toMul = ‹Language.group.Structure M› := by
  let _ : One M := oneOfStructure M
  let _ : Inv M := invOfStructure M
  let _ : Mul M := mulOfStructure M
  rw [← structureOfGroup_ofStructure M] at hass hone hinv
  refine ⟨Group.ofLeftAxioms (fun x y z ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_),
    structureOfGroup_ofStructure M⟩
  · simpa using hass ![x, y, z] trivial
  · simpa using hone ![x] trivial
  · simpa using hinv ![x] trivial

private theorem isTorsionFreeAbelianGroup_iff_realize (M : Type w) [Language.group.Structure M] :
    IsTorsionFreeAbelianGroup M ↔ torsionFreeAbelianGroupTheory.Realize M := by
  constructor
  · rintro ⟨cg, heq, htf⟩; let _ : CommGroup M := cg; rw [← heq]; intro s hs
    simp only [torsionFreeAbelianGroupTheory, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_range] at hs
    rcases hs with (rfl | rfl | rfl | rfl) | ⟨k, rfl⟩
    · intro xs _; simp [mul_assoc]
    · intro xs _; simp
    · intro xs _; simp
    · intro xs _; simp [mul_comm]
    · intro xs hxs
      simp only [GeometricFormula.realize_equal, realize_groupPowTerm, realize_one] at hxs ⊢
      exact htf _ (k + 1) (Nat.succ_pos k) hxs
  · intro hM
    obtain ⟨g, heq⟩ := group_of_sequents M (hM _ (by simp [torsionFreeAbelianGroupTheory]))
      (hM _ (by simp [torsionFreeAbelianGroupTheory]))
      (hM _ (by simp [torsionFreeAbelianGroupTheory]))
    let _ : Group M := g
    have hmul_comm : ∀ x y : M, x * y = y * x := by
      intro x y
      have h := hM groupCommSequent (by simp [torsionFreeAbelianGroupTheory]) ![x, y] trivial
      rw [← heq] at h; simpa using h
    refine ⟨{ g with mul_comm := hmul_comm }, heq, fun x n hn hpow ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have htf := hM (torsionFreeSequent k) (Set.mem_union_right _ (Set.mem_range_self k)) ![x]
    rw [← heq] at htf
    simp only [GeometricFormula.realize_equal, realize_groupPowTerm, realize_one] at htf
    exact htf hpow

/-- **Positive witness 1**: Torsion-free abelian groups are axiomatizable by the countable
geometric theory `torsionFreeAbelianGroupTheory` in every universe `w`. -/
theorem isGeometricAxiomatizable_torsionFreeAbelianGroup :
    IsGeometricAxiomatizable Language.group ℕ IsTorsionFreeAbelianGroup.{w} :=
  ⟨torsionFreeAbelianGroupTheory, isTorsionFreeAbelianGroup_iff_realize⟩

/-- Torsion-free abelian groups are closed under directed colimits along `L`-homomorphisms
across independent index and stage universes. -/
theorem isTorsionFreeAbelianGroup_homDirectLimit {I : Type w} [Preorder I] [IsDirectedOrder I]
    [Nonempty I] {M : I → Type w'} [∀ i, Language.group.Structure (M i)]
    (f : ∀ i j : I, i ≤ j → M i →[Language.group] M j) [DirectedSystem M fun i j h ↦ f i j h]
    (hM : ∀ i, IsTorsionFreeAbelianGroup (M i)) : IsTorsionFreeAbelianGroup (HomDirectLimit f) :=
  (isTorsionFreeAbelianGroup_iff_realize (HomDirectLimit f)).2
    (torsionFreeAbelianGroupTheory.realize_homDirectLimit f
      fun i ↦ (isTorsionFreeAbelianGroup_iff_realize (M i)).1 (hM i))

/-- Concrete model witness: `Multiplicative ℤ` is a torsion-free abelian group. -/
theorem isTorsionFreeAbelianGroup_multiplicative_int :
    @IsTorsionFreeAbelianGroup (Multiplicative ℤ) (structureOfGroup (Multiplicative ℤ)) := by
  refine ⟨inferInstance, rfl, fun x n hn hpow ↦ ?_⟩
  have h1 := congrArg Multiplicative.toAdd hpow
  simp only [toAdd_pow, toAdd_one, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero] at h1
  rcases h1 with rfl | hx
  · omega
  · exact Multiplicative.toAdd.injective hx

private theorem group_sq_eq_mul {M : Type*} (g : Group M) (x : M) :
    @HPow.hPow M ℕ M (@instHPow M ℕ (@NPow.toPow M g.toNPow)) x 2 =
      @Mul.mul M g.toMul x x := by
  let _ := g; exact sq x

/-- Concrete non-model witness: `Multiplicative (ZMod 2)` is not torsion-free. -/
theorem not_isTorsionFreeAbelianGroup_multiplicative_zmod2 :
    ¬ @IsTorsionFreeAbelianGroup (Multiplicative (ZMod 2))
        (structureOfGroup (Multiplicative (ZMod 2))) := by
  rintro ⟨inst, heq, htf⟩
  have h1 := one_eq_oneOfStructure heq; have hmul := mul_eq_mulOfStructure heq
  let x : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have h1_std : @One.one (Multiplicative (ZMod 2))
      (@oneOfStructure (Multiplicative (ZMod 2)) (structureOfGroup (Multiplicative (ZMod 2)))) =
      (1 : Multiplicative (ZMod 2)) :=
    (one_eq_oneOfStructure (rfl : structureOfGroup (Multiplicative (ZMod 2)) = _)).symm
  have hmul_std : @Mul.mul (Multiplicative (ZMod 2))
      (@mulOfStructure (Multiplicative (ZMod 2)) (structureOfGroup (Multiplicative (ZMod 2))))
      x x = x * x :=
    (mul_eq_mulOfStructure (rfl : structureOfGroup (Multiplicative (ZMod 2)) = _) x x).symm
  have hx2 := group_sq_eq_mul inst.toGroup x
  rw [hmul x x, hmul_std, (by decide : x * x = 1), ← h1_std, ← h1] at hx2
  exact absurd ((htf x 2 (by decide) hx2).trans (h1.trans h1_std)) (by decide)

private theorem isTorsionGroup_iff_realize (M : Type w) [Language.group.Structure M] :
    IsTorsionGroup M ↔ torsionGroupTheory.Realize M := by
  constructor
  · rintro ⟨g, heq, htor⟩; let _ : Group M := g; rw [← heq]; intro s hs
    simp only [torsionGroupTheory, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · intro xs _; simp [mul_assoc]
    · intro xs _; simp
    · intro xs _; simp
    · intro xs _; obtain ⟨n, hn, hpow⟩ := htor (xs 0)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simp only [GeometricFormula.realize_iSup, GeometricFormula.realize_equal,
        realize_groupPowTerm, realize_one]
      exact ⟨k, hpow⟩
  · intro hM
    obtain ⟨g, heq⟩ := group_of_sequents M (hM _ (by simp [torsionGroupTheory]))
      (hM _ (by simp [torsionGroupTheory])) (hM _ (by simp [torsionGroupTheory]))
    let _ : Group M := g; refine ⟨g, heq, fun x ↦ ?_⟩
    have htor := hM torsionSequent (by simp [torsionGroupTheory]) ![x] trivial
    rw [← heq] at htor
    simp only [GeometricFormula.realize_iSup, GeometricFormula.realize_equal,
      realize_groupPowTerm, realize_one] at htor
    obtain ⟨k, hk⟩ := htor; exact ⟨k + 1, Nat.succ_pos k, hk⟩

/-- **Positive witness 2**: Torsion (periodic) groups (`∀ x, ∃ n > 0, x^n = 1`) are axiomatizable
by the countable infinitary geometric theory `torsionGroupTheory` via `iSup` in every universe
`w`. -/
theorem isGeometricAxiomatizable_torsionGroup :
    IsGeometricAxiomatizable Language.group ℕ IsTorsionGroup.{w} :=
  ⟨torsionGroupTheory, isTorsionGroup_iff_realize⟩

/-- Torsion groups are closed under directed colimits along `L`-homomorphisms across independent
index and stage universes. -/
theorem isTorsionGroup_homDirectLimit {I : Type w} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {M : I → Type w'} [∀ i, Language.group.Structure (M i)]
    (f : ∀ i j : I, i ≤ j → M i →[Language.group] M j) [DirectedSystem M fun i j h ↦ f i j h]
    (hM : ∀ i, IsTorsionGroup (M i)) : IsTorsionGroup (HomDirectLimit f) :=
  (isTorsionGroup_iff_realize (HomDirectLimit f)).2
    (torsionGroupTheory.realize_homDirectLimit f
      fun i ↦ (isTorsionGroup_iff_realize (M i)).1 (hM i))

/-- Concrete model witness: `Multiplicative (ZMod 2)` is a torsion group. -/
theorem isTorsionGroup_multiplicative_zmod2 :
    @IsTorsionGroup (Multiplicative (ZMod 2)) (structureOfGroup (Multiplicative (ZMod 2))) :=
  ⟨inferInstance, rfl, fun _ ↦ ⟨2, by decide, by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_pow, toAdd_one, nsmul_eq_mul]
    exact mul_eq_zero_of_left (by decide : ((2 : ℕ) : ZMod 2) = 0) _⟩⟩

/-- Finite-support sequences in `∀ k : ℕ, G k` vanishing from stage `m` onward. -/
abbrev BoundedSupportSeq (G : ℕ → Type w) [∀ k, One (G k)] (m : ℕ) : Type w :=
  {f : ∀ k : ℕ, G k // ∀ k, m ≤ k → f k = 1}

namespace BoundedSupportSeq

variable {G : ℕ → Type w} [∀ k, CommGroup (G k)]

/-- Commutative group instance on `BoundedSupportSeq G m`. -/
scoped instance instCommGroupBoundedSupportSeq (m : ℕ) :
    CommGroup (BoundedSupportSeq G m) where
  one := ⟨fun _ ↦ 1, fun _ _ ↦ rfl⟩
  mul f g := ⟨fun k ↦ f.1 k * g.1 k, fun k hk ↦ by simp [f.2 k hk, g.2 k hk]⟩
  inv f := ⟨fun k ↦ (f.1 k)⁻¹, fun k hk ↦ by simp [f.2 k hk]⟩
  mul_assoc f g h := Subtype.ext (funext fun k ↦ mul_assoc _ _ _)
  one_mul f := Subtype.ext (funext fun k ↦ one_mul _)
  mul_one f := Subtype.ext (funext fun k ↦ mul_one _)
  inv_mul_cancel f := Subtype.ext (funext fun k ↦ inv_mul_cancel _)
  mul_comm f g := Subtype.ext (funext fun k ↦ mul_comm _ _)

@[simp] theorem coe_one (m k : ℕ) : (1 : BoundedSupportSeq G m).1 k = 1 := rfl

@[simp] theorem coe_mul (m : ℕ) (f g : BoundedSupportSeq G m) (k : ℕ) :
    (f * g).1 k = f.1 k * g.1 k := rfl

@[simp] theorem coe_pow (m : ℕ) (f : BoundedSupportSeq G m) (n k : ℕ) :
    (f ^ n).1 k = (f.1 k) ^ n := by
  induction n with | zero => simp | succ n ih => simp [pow_succ, ih]

/-- Inclusion of `BoundedSupportSeq G m` into `BoundedSupportSeq G n` for `m ≤ n`. -/
def incl {m n : ℕ} (hmn : m ≤ n) : BoundedSupportSeq G m →* BoundedSupportSeq G n where
  toFun f := ⟨f.1, fun k hk ↦ f.2 k (hmn.trans hk)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Language-homomorphism transition map for `BoundedSupportSeq G`. -/
abbrev inclHom (G : ℕ → Type w) [∀ k, CommGroup (G k)] (m n : ℕ) (hmn : m ≤ n) :
    @Language.Hom Language.group (BoundedSupportSeq G m) (BoundedSupportSeq G n)
      (structureOfGroup (BoundedSupportSeq G m)) (structureOfGroup (BoundedSupportSeq G n)) :=
  (incl hmn).groupLanguageHom

scoped instance instDirectedSystemBoundedSupportSeq :
    DirectedSystem (BoundedSupportSeq G) (fun m n h ↦ inclHom G m n h) where
  map_self m x := by simp only [inclHom, MonoidHom.groupLanguageHom_apply]; rfl
  map_map {k j i} hij hjk x := by simp only [inclHom, MonoidHom.groupLanguageHom_apply]; rfl

/-- Coordinate evaluation out of the colimit of `BoundedSupportSeq.inclHom G`. -/
def evalCoord (k : ℕ) :
    @HomDirectLimit Language.group ℕ _ (BoundedSupportSeq G)
      (fun m ↦ structureOfGroup (BoundedSupportSeq G m)) (inclHom G) _ _ → G k :=
  Quotient.lift (fun x : Σ m, BoundedSupportSeq G m ↦ x.2.1 k) fun x y ⟨m, hxm, hym, hm⟩ ↦ by
    simp only [inclHom, MonoidHom.groupLanguageHom_apply] at hm
    exact congrArg (fun f : BoundedSupportSeq G m ↦ f.1 k) hm

theorem evalCoord_cocone (k m : ℕ) (f : BoundedSupportSeq G m) :
    evalCoord k (@HomDirectLimit.cocone Language.group ℕ _ (BoundedSupportSeq G)
      (fun r ↦ structureOfGroup (BoundedSupportSeq G r)) (inclHom G) _ _ _ m f) = f.1 k := rfl

/-- Single-coordinate sequence supported at `k`. -/
def singleSeq (k : ℕ) (a : G k) : BoundedSupportSeq G (k + 1) :=
  ⟨fun j ↦ if h : j = k then h ▸ a else 1, fun _ hj ↦ dite_eq_right (by omega)⟩

@[simp]
theorem singleSeq_self (k : ℕ) (a : G k) : (singleSeq k a).1 k = a := by simp [singleSeq]

end BoundedSupportSeq

section BoundedSupportWitnesses

open scoped BoundedSupportSeq

private theorem zmod_succ_pow_eq_one (k n : ℕ) (hdvd : (k + 2) ∣ n)
    (x : Multiplicative (ZMod (k + 2))) : x ^ n = 1 := by
  apply Multiplicative.toAdd.injective
  simp only [toAdd_pow, toAdd_one, nsmul_eq_mul]
  rw [(ZMod.natCast_eq_zero_iff n (k + 2)).2 hdvd, zero_mul]

/-- Every stage `BoundedSupportSeq (fun k ↦ ULift.{w} (Multiplicative (ZMod (k + 2)))) m` has
bounded exponent `∏ k < m, (k + 2)`. -/
theorem isBoundedExponent_zmodSuccSeq (m : ℕ) :
    @IsBoundedExponentGroup
      (BoundedSupportSeq (fun k ↦ ULift.{w} (Multiplicative (ZMod (k + 2)))) m)
      (structureOfGroup
        (BoundedSupportSeq (fun k ↦ ULift.{w} (Multiplicative (ZMod (k + 2)))) m)) := by
  refine ⟨inferInstance, rfl, ∏ k ∈ Finset.range m, (k + 2),
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ ↦ Nat.succ_ne_zero _), fun f ↦ ?_⟩
  refine Subtype.ext (funext fun k ↦ ?_)
  rw [BoundedSupportSeq.coe_pow, BoundedSupportSeq.coe_one]
  by_cases hk : k < m
  · apply ULift.ext; rw [ULift.pow_down, ULift.one_down]
    exact zmod_succ_pow_eq_one k _
      (Finset.dvd_prod_of_mem (fun j ↦ j + 2) (Finset.mem_range.2 hk)) (f.1 k).down
  · rw [f.2 k (Nat.le_of_not_lt hk), one_pow]

/-- **Negative witness 1**: Bounded-exponent groups (`∃ n > 0, ∀ x, x^n = 1`) are not closed
under directed colimits and hence are not geometrically axiomatizable over any branching carrier
`ι : Type uι` in any model universe `w`. -/
theorem not_isGeometricAxiomatizable_boundedExponentGroup (ι : Type uι) :
    ¬ IsGeometricAxiomatizable Language.group ι IsBoundedExponentGroup.{w} := by
  let G := fun k : ℕ ↦ ULift.{w} (Multiplicative (ZMod (k + 2)))
  let _ : ∀ m, Language.group.Structure (BoundedSupportSeq G m) :=
    fun m ↦ structureOfGroup (BoundedSupportSeq G m)
  refine IsGeometricAxiomatizable.not_of_not_homDirectLimit₀ (I := ℕ)
    (M := BoundedSupportSeq G) (BoundedSupportSeq.inclHom G) isBoundedExponent_zmodSuccSeq ?_
  rintro ⟨g, heq, n, hn, hpow⟩
  let _ : Group (HomDirectLimit (BoundedSupportSeq.inclHom G)) := g
  have h1 := one_eq_oneOfStructure heq; have hmul := mul_eq_mulOfStructure heq
  let coc := HomDirectLimit.cocone (BoundedSupportSeq.inclHom G)
  have h1_eq : (1 : HomDirectLimit (BoundedSupportSeq.inclHom G)) =
      coc 0 (1 : BoundedSupportSeq G 0) :=
    h1.trans (groupLanguageHom_map_one (coc 0)).symm
  have hcoc_pow : ∀ (m : ℕ) (f : BoundedSupportSeq G m) (r : ℕ),
      (coc m f) ^ r = coc m (f ^ r) := by
    intro m f r; induction r with
    | zero =>
      rw [pow_zero, pow_zero, h1_eq,
        ← HomDirectLimit.cocone_comp_map (BoundedSupportSeq.inclHom G) (Nat.zero_le m)]
      refine congrArg (coc m) ?_
      simp only [BoundedSupportSeq.inclHom, MonoidHom.groupLanguageHom_apply, map_one]
    | succ r ih =>
      rw [pow_succ, pow_succ, ih]
      exact (hmul _ _).trans (groupLanguageHom_map_mul (coc m) (f ^ r) f).symm
  let a : G n := ULift.up (Multiplicative.ofAdd (1 : ZMod (n + 2)))
  have hx := hpow (coc (n + 1) (BoundedSupportSeq.singleSeq n a))
  rw [hcoc_pow, h1_eq,
    ← HomDirectLimit.cocone_comp_map (BoundedSupportSeq.inclHom G) (Nat.zero_le (n + 1))] at hx
  have hcoord : BoundedSupportSeq.evalCoord n
      (coc (n + 1) ((BoundedSupportSeq.singleSeq n a) ^ n)) =
      BoundedSupportSeq.evalCoord n
        (coc (n + 1) (BoundedSupportSeq.inclHom G 0 (n + 1) (Nat.zero_le (n + 1)) 1)) :=
    congrArg (BoundedSupportSeq.evalCoord n) hx
  rw [BoundedSupportSeq.evalCoord_cocone, BoundedSupportSeq.evalCoord_cocone] at hcoord
  simp only [BoundedSupportSeq.inclHom, MonoidHom.groupLanguageHom_apply, BoundedSupportSeq.incl,
    MonoidHom.coe_mk, OneHom.coe_mk, BoundedSupportSeq.coe_pow, BoundedSupportSeq.singleSeq_self,
    BoundedSupportSeq.coe_one] at hcoord
  have hdown : (Multiplicative.ofAdd (1 : ZMod (n + 2))) ^ n = 1 := by
    have h0 := congrArg (fun x : G n ↦ x.down) hcoord
    rw [ULift.pow_down, ULift.one_down] at h0
    exact h0
  have hadd : Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ZMod (n + 2))) ^ n) = 0 :=
    congrArg Multiplicative.toAdd hdown
  simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one] at hadd
  have hdvd : (n + 2) ∣ n := (ZMod.natCast_eq_zero_iff n (n + 2)).1 hadd
  have hle : n + 2 ≤ n := Nat.le_of_dvd hn hdvd; omega

/-- Every stage `BoundedSupportSeq (fun _ ↦ ULift.{w} (Multiplicative (ZMod 2))) m`
(isomorphic to `∏_{k < m} ZMod 2`) is finite. -/
theorem isFiniteGroup_zmodTwoSeq (m : ℕ) :
    @IsFiniteGroup (BoundedSupportSeq (fun _ ↦ ULift.{w} (Multiplicative (ZMod 2))) m)
      (structureOfGroup
        (BoundedSupportSeq (fun _ ↦ ULift.{w} (Multiplicative (ZMod 2))) m)) := by
  have : Finite (ULift.{w} (Multiplicative (ZMod 2))) :=
    Finite.of_equiv (ZMod 2) (Multiplicative.ofAdd.trans Equiv.ulift.symm)
  refine ⟨inferInstance, rfl, ?_⟩
  have hinj : Function.Injective (fun (f : BoundedSupportSeq
      (fun _ ↦ ULift.{w} (Multiplicative (ZMod 2))) m) (k : Fin m) ↦ f.1 k.1) := by
    intro f g hfg; refine Subtype.ext (funext fun k ↦ ?_)
    by_cases hk : k < m
    · exact congrFun hfg ⟨k, hk⟩
    · rw [f.2 k (Nat.le_of_not_lt hk), g.2 k (Nat.le_of_not_lt hk)]
  exact Finite.of_injective _ hinj

/-- **Negative witness 2**: Finite groups (witnessed by `∏_{k < m} ZMod 2`) are not closed
under directed colimits and hence are not geometrically axiomatizable over any branching carrier
`ι : Type uι` in any model universe `w`. -/
theorem not_isGeometricAxiomatizable_finiteGroup (ι : Type uι) :
    ¬ IsGeometricAxiomatizable Language.group ι IsFiniteGroup.{w} := by
  let G := fun _ : ℕ ↦ ULift.{w} (Multiplicative (ZMod 2))
  let _ : ∀ m, Language.group.Structure (BoundedSupportSeq G m) :=
    fun m ↦ structureOfGroup (BoundedSupportSeq G m)
  refine IsGeometricAxiomatizable.not_of_not_homDirectLimit₀ (I := ℕ)
    (M := BoundedSupportSeq G) (BoundedSupportSeq.inclHom G) isFiniteGroup_zmodTwoSeq ?_
  rintro ⟨_, _, hfin⟩
  let seq : ℕ → HomDirectLimit (BoundedSupportSeq.inclHom G) := fun k ↦
    HomDirectLimit.cocone (BoundedSupportSeq.inclHom G) (k + 1)
      (BoundedSupportSeq.singleSeq k (ULift.up (Multiplicative.ofAdd (1 : ZMod 2))))
  have hinj : Function.Injective seq := by
    intro k₁ k₂ hseq; by_contra hne
    have hcoord := congrArg (BoundedSupportSeq.evalCoord k₁) hseq
    dsimp only [seq] at hcoord
    rw [BoundedSupportSeq.evalCoord_cocone, BoundedSupportSeq.evalCoord_cocone,
      BoundedSupportSeq.singleSeq_self] at hcoord
    have hzero : (BoundedSupportSeq.singleSeq (G := G) k₂
        (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)))).1 k₁ = 1 := dite_eq_right hne
    rw [hzero] at hcoord
    have h10 : (1 : ZMod 2) = 0 := by
      have h0 := congrArg (fun x : G k₁ ↦ Multiplicative.toAdd x.down) hcoord
      simp only [ULift.one_down, toAdd_one, toAdd_ofAdd] at h0
      exact h0
    exact absurd h10 (by decide)
  exact @not_finite ℕ _ (Finite.of_injective seq hinj)

end BoundedSupportWitnesses

private def dyadicHom (m n : ℕ) :
    ULift.{w} (Multiplicative ℤ) →* ULift.{w} (Multiplicative ℤ) where
  toFun x := ULift.up (Multiplicative.ofAdd ((2 : ℤ) ^ (n - m) * Multiplicative.toAdd x.down))
  map_one' := by simp; rfl
  map_mul' x y := by apply ULift.ext; simp [mul_add]

private abbrev DyadicStage (_ : ℕ) : Type w := ULift.{w} (Multiplicative ℤ)

private local instance instStructureDyadicStage (m : ℕ) :
    Language.group.Structure (DyadicStage.{w} m) :=
  structureOfGroup (ULift.{w} (Multiplicative ℤ))

private abbrev dyadicLangHom (m n : ℕ) (_ : m ≤ n) :
    DyadicStage.{w} m →[Language.group] DyadicStage.{w} n :=
  (dyadicHom m n).groupLanguageHom

private local instance instDirectedSystemDyadicLangHom :
    DirectedSystem DyadicStage.{w} (fun m n h ↦ dyadicLangHom m n h) where
  map_self m x := by
    apply ULift.ext
    simp only [dyadicLangHom, MonoidHom.groupLanguageHom_apply, dyadicHom, MonoidHom.coe_mk,
      OneHom.coe_mk, Nat.sub_self, pow_zero, one_mul, ofAdd_toAdd]
  map_map {k j i} hij hjk x := by
    apply ULift.ext; apply Multiplicative.toAdd.injective
    simp only [dyadicLangHom, MonoidHom.groupLanguageHom_apply, dyadicHom, MonoidHom.coe_mk,
      OneHom.coe_mk, toAdd_ofAdd]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_sub_cancel hjk hij]

private theorem dyadicLangHom_apply {m n : ℕ} (hmn : m ≤ n)
    (x : ULift.{w} (Multiplicative ℤ)) :
    dyadicLangHom m n hmn x =
      ULift.up (Multiplicative.ofAdd ((2 : ℤ) ^ (n - m) * Multiplicative.toAdd x.down)) :=
  (MonoidHom.groupLanguageHom_apply (dyadicHom m n) x).trans rfl

private theorem isCyclicGroup_multiplicative_int :
    @IsCyclicGroup (ULift.{w} (Multiplicative ℤ))
      (structureOfGroup (ULift.{w} (Multiplicative ℤ))) := by
  refine ⟨inferInstance, rfl, ULift.up (Multiplicative.ofAdd 1),
    fun x ↦ ⟨Multiplicative.toAdd x.down, ?_⟩⟩
  apply ULift.ext; apply Multiplicative.toAdd.injective
  have hz : ((ULift.up (Multiplicative.ofAdd (1 : ℤ))) ^
      Multiplicative.toAdd x.down).down =
      (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd x.down :=
    map_zpow (MulEquiv.ulift : ULift.{w} (Multiplicative ℤ) ≃* Multiplicative ℤ) _ _
  rw [hz, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one]

/-- **Negative witness 3**: Cyclic groups are not closed under directed colimits (witnessed by
`Multiplicative ℤ` under dyadic scaling `x ↦ 2^(n - m) x`, whose colimit `ℤ[1/2]` is
2-divisible) and hence are not geometrically axiomatizable over any branching carrier
`ι : Type uι` in any model universe `w`. -/
theorem not_isGeometricAxiomatizable_cyclicGroup (ι : Type uι) :
    ¬ IsGeometricAxiomatizable Language.group ι IsCyclicGroup.{w} := by
  refine IsGeometricAxiomatizable.not_of_not_homDirectLimit₀ (I := ℕ)
    (M := DyadicStage.{w}) dyadicLangHom (fun _ ↦ isCyclicGroup_multiplicative_int) ?_
  rintro ⟨g, heq, gen, hgen⟩
  let _ : Group (HomDirectLimit dyadicLangHom) := g
  have h1 := one_eq_oneOfStructure heq; have hmul := mul_eq_mulOfStructure heq
  let coc := HomDirectLimit.cocone dyadicLangHom
  have h1_eq : (1 : HomDirectLimit dyadicLangHom) =
      coc 0 (ULift.up (Multiplicative.ofAdd 0)) :=
    h1.trans (groupLanguageHom_map_one (coc 0)).symm
  have hdiv2 : ∀ y : HomDirectLimit dyadicLangHom,
      ∃ x : HomDirectLimit dyadicLangHom, x * x = y := by
    intro y; obtain ⟨m, a, rfl⟩ := HomDirectLimit.exists_cocone_eq dyadicLangHom y
    refine ⟨coc (m + 1) a, (hmul _ _).trans ?_⟩
    rw [← groupLanguageHom_map_mul (coc (m + 1)) a a,
      ← HomDirectLimit.cocone_comp_map dyadicLangHom (Nat.le_succ m) a, dyadicLangHom_apply]
    refine congrArg (coc (m + 1)) (ULift.ext (Multiplicative.toAdd.injective ?_))
    simp [two_mul]
  have hcoc_pow : ∀ (m : ℕ) (a : ULift.{w} (Multiplicative ℤ)) (r : ℕ),
      (coc m a) ^ r =
        coc m (ULift.up (Multiplicative.ofAdd ((r : ℤ) * Multiplicative.toAdd a.down))) := by
    intro m a r; induction r with
    | zero =>
      rw [pow_zero, h1_eq, ← HomDirectLimit.cocone_comp_map dyadicLangHom (Nat.zero_le m),
        dyadicLangHom_apply]
      simp; rfl
    | succ r ihr =>
      rw [pow_succ, ihr]; refine (hmul _ _).trans ?_
      rw [← groupLanguageHom_map_mul (coc m)]
      refine congrArg (coc m) (ULift.ext (Multiplicative.toAdd.injective ?_))
      simp [toAdd_mul, Nat.cast_succ, add_mul]
  obtain ⟨m, a, ha⟩ := HomDirectLimit.exists_cocone_eq dyadicLangHom gen
  have ha0 : Multiplicative.toAdd a.down ≠ 0 := by
    intro ha0
    have ha1 : a = ULift.up (Multiplicative.ofAdd 0) :=
      ULift.ext (Multiplicative.toAdd.injective ha0)
    have hgen1 : gen = 1 := by
      rw [← ha, ha1, h1_eq, ← HomDirectLimit.cocone_comp_map dyadicLangHom (Nat.zero_le m),
        dyadicLangHom_apply]
      simp
    obtain ⟨w, hw⟩ := hgen (coc 0 (ULift.up (Multiplicative.ofAdd 1)))
    rw [hgen1, one_zpow, h1_eq, HomDirectLimit.cocone_eq_iff] at hw
    obtain ⟨j, _, hj⟩ := hw; rw [dyadicLangHom_apply, dyadicLangHom_apply] at hj
    have hadd := congrArg (fun x : DyadicStage.{w} j ↦ Multiplicative.toAdd x.down) hj
    simp only [toAdd_ofAdd, mul_one, mul_zero] at hadd
    exact pow_ne_zero j (by decide) hadd
  obtain ⟨x, hx⟩ := hdiv2 gen; obtain ⟨z, rfl⟩ := hgen x
  rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
  · have hpow : gen ^ (2 * k) = gen := by
      calc gen ^ (2 * k) = gen ^ k * gen ^ k := by rw [two_mul, pow_add]
        _ = gen ^ (k : ℤ) * gen ^ (k : ℤ) := by rw [zpow_natCast]
        _ = gen := hx
    rw [← ha, hcoc_pow, HomDirectLimit.cocone_eq_iff] at hpow
    obtain ⟨j, _, hj⟩ := hpow; rw [dyadicLangHom_apply, dyadicLangHom_apply] at hj
    have hadd := congrArg (fun x : DyadicStage.{w} j ↦ Multiplicative.toAdd x.down) hj
    simp only [toAdd_ofAdd] at hadd
    have hadd' : (2 : ℤ) ^ (j - m) * (Multiplicative.toAdd a.down * ((2 * k : ℕ) : ℤ)) =
        (2 : ℤ) ^ (j - m) * (Multiplicative.toAdd a.down * 1) := by
      simpa [mul_comm, mul_one] using hadd
    have hcancel := mul_left_cancel₀ ha0
      (mul_left_cancel₀ (pow_ne_zero (j - m) (by decide : (2 : ℤ) ≠ 0)) hadd')
    omega
  · have h2k : gen ^ (2 * k) = gen ^ k * gen ^ k := by rw [two_mul, pow_add]
    have hmul_step := congrArg₂ (· * ·) h2k hx.symm
    have hpow : gen ^ (2 * k + 1) = 1 := by
      calc gen ^ (2 * k + 1) = gen ^ (2 * k) * gen := pow_succ _ _
        _ = (gen ^ k * gen ^ k) * (gen ^ (-(k : ℤ)) * gen ^ (-(k : ℤ))) := hmul_step
        _ = gen ^ k * (gen ^ k * gen ^ (-(k : ℤ))) * gen ^ (-(k : ℤ)) := by simp only [mul_assoc]
        _ = 1 := by rw [← zpow_natCast, zpow_neg, mul_inv_cancel, mul_one, mul_inv_cancel]
    rw [← ha, hcoc_pow, h1_eq, ← HomDirectLimit.cocone_comp_map dyadicLangHom (Nat.zero_le m),
      HomDirectLimit.cocone_eq_iff] at hpow
    obtain ⟨j, _, hj⟩ := hpow
    rw [dyadicLangHom_apply, dyadicLangHom_apply, dyadicLangHom_apply] at hj
    have hadd : (2 : ℤ) ^ (j - m) * (((2 * k + 1 : ℕ) : ℤ) * Multiplicative.toAdd a.down) = 0 := by
      simpa using congrArg (fun x : DyadicStage.{w} j ↦ Multiplicative.toAdd x.down) hj
    rcases mul_eq_zero.1 hadd with h2 | hka
    · exact pow_ne_zero (j - m) (by decide) h2
    · rcases mul_eq_zero.1 hka with hk | ha'
      · omega
      · exact ha0 ha'

end GroupWitnesses

end Language

end FirstOrder
