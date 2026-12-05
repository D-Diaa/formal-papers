module

public import PaperLib.CategoryTheory.CategoricalLogic.CoherentMakkaiKripkeJoyal.CoherentDeligneCompleteness
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

import Mathlib.Tactic.FinCases

/-!
# The Syntactic Coherent Category of a Coherent Theory

For any first-order language `L` and coherent theory `T`, this module constructs the syntactic
coherent category `SyntacticCoherentCat T` whose objects are coherent formulas in finite variable
contexts and whose morphisms are `T`-provable equivalence classes of `T`-provably functional
formulas, together with term-tuple morphisms, monomorphic subobject inclusions, initial and
terminal objects, finite syntactic powers of the generic sort, and substitution/conjunction
pullbacks. Proved under standard Lean axioms.

## Main definitions

* `PaperLib.Logic.KripkeJoyalGentzenBuchi.IsFunctional`: `T`-provable functionality of a formula
  between two coherent contexts.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.SyntacticCoherentCat`: the syntactic coherent category
  `𝒞_T` with `Category` instance `SyntacticCoherentCat.instCategory`.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.SyntacticCoherentCat.termTupleHom`, `inclHom`,
  `subIncl`, `projHom`, `termHom`, `substHom`, `exProjHom`, `graphProj₁`, `graphProj₂`:
  canonical morphisms in `SyntacticCoherentCat T`.

## Main results

* `PaperLib.Logic.KripkeJoyalGentzenBuchi.SyntacticCoherentCat.mono_inclHom`, `inclHom_factors_iff`:
  canonical inclusions are monic and characterize subobject factorization.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.SyntacticCoherentCat.isInitialBot`,
  `isTerminalPow0`, `isLimitPowCtxFan`, `isPullback_subst`, `isPullback_and`:
  initial objects, terminal object, finite powers of the generic sort, and substitution/conjunction
  pullbacks in `SyntacticCoherentCat T`.

## References

* P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Vol. 2, Section D1.4,
  Oxford University Press, 2002.
* M. Makkai and G. E. Reyes, *First Order Categorical Logic*, Lecture Notes in Mathematics 611,
  Springer, 1977.
-/

public section

namespace PaperLib.Logic.KripkeJoyalGentzenBuchi

open FirstOrder FirstOrder.Language CategoryTheory CategoryTheory.Limits

universe w' w v u

/-! ### 1. Syntactic Combinators and Functional Formulas -/

section SyntacticCombinators

variable {L : FirstOrder.Language.{u, v}} {T : CoherentTheory L}

lemma term_subst_var' {α : Type*} (t : L.Term α) : t.subst Term.var = t := by
  induction t with | var => rfl | func _ _ ih => simp [ih]

lemma term_relabel_eq_subst' {α β : Type*} (ρ : α → β) (t : L.Term α) :
    t.relabel ρ = t.subst (Term.var ∘ ρ) := by
  induction t with | var => rfl | func _ _ ih => simp [ih]

lemma term_subst_subst' {α β γ : Type*} (σ : α → L.Term β) (τ : β → L.Term γ)
    (t : L.Term α) : (t.subst σ).subst τ = t.subst (fun i ↦ (σ i).subst τ) := by
  induction t with | var => rfl | func _ _ ih => simp [ih]

lemma term_subst_relabel' {α β γ : Type*} (ρ : α → β) (σ : β → L.Term γ)
    (t : L.Term α) : (t.relabel ρ).subst σ = t.subst (σ ∘ ρ) := by
  rw [term_relabel_eq_subst', term_subst_subst']; rfl

lemma term_relabel_subst' {α β γ : Type*} (σ : α → L.Term β) (ρ : β → γ)
    (t : L.Term α) : (t.subst σ).relabel ρ = t.subst (fun i ↦ (σ i).relabel ρ) := by
  rw [term_relabel_eq_subst', term_subst_subst']; congr 1; funext i
  exact (term_relabel_eq_subst' ρ (σ i)).symm

@[simp] theorem relabel_top {m n : ℕ} (ρ : Fin m → Fin n) :
    (CoherentFormula.top : CoherentFormula L m).relabel ρ = .top := rfl

@[simp] theorem relabel_bot {m n : ℕ} (ρ : Fin m → Fin n) :
    (CoherentFormula.bot : CoherentFormula L m).relabel ρ = .bot := rfl

@[simp] theorem relabel_and {m n : ℕ} (ρ : Fin m → Fin n) (φ ψ : CoherentFormula L m) :
    (CoherentFormula.and φ ψ).relabel ρ = .and (φ.relabel ρ) (ψ.relabel ρ) := rfl

@[simp] theorem relabel_or {m n : ℕ} (ρ : Fin m → Fin n) (φ ψ : CoherentFormula L m) :
    (CoherentFormula.or φ ψ).relabel ρ = .or (φ.relabel ρ) (ψ.relabel ρ) := rfl

/-- Coordinatewise equality formula `⋀ᵢ (σ₁ i = σ₂ i)` for two `k`-tuples of terms. -/
@[expose] def eqVec {r k : ℕ} (σ₁ σ₂ : Fin k → L.Term (Fin r)) : CoherentFormula L r :=
  CoherentFormula.bigAnd fun i ↦ .eq (σ₁ i) (σ₂ i)

theorem eqVec_eq_bigAnd {r k : ℕ} (σ₁ σ₂ : Fin k → L.Term (Fin r)) :
    eqVec σ₁ σ₂ = CoherentFormula.bigAnd fun i ↦ .eq (σ₁ i) (σ₂ i) := rfl

@[simp] theorem subst_eqVec {m n k : ℕ} (τ : Fin m → L.Term (Fin n))
    (σ₁ σ₂ : Fin k → L.Term (Fin m)) :
    (eqVec σ₁ σ₂).subst τ =
      eqVec (fun i ↦ (σ₁ i).subst τ) (fun i ↦ (σ₂ i).subst τ) := by
  simp [eqVec, CoherentFormula.subst_bigAnd]

@[simp] theorem relabel_eqVec {m n k : ℕ} (ρ : Fin m → Fin n)
    (σ₁ σ₂ : Fin k → L.Term (Fin m)) :
    (eqVec σ₁ σ₂).relabel ρ =
      eqVec (fun i ↦ (σ₁ i).relabel ρ) (fun i ↦ (σ₂ i).relabel ρ) := by
  simp only [CoherentFormula.relabel_def, subst_eqVec]
  congr 1 <;> funext i <;> exact (term_relabel_eq_subst' ρ _).symm

theorem eqVec_refl {r k : ℕ} (χ : CoherentFormula L r) (σ : Fin k → L.Term (Fin r)) :
    CoherentProvable T χ (eqVec σ σ) :=
  CoherentProvable.bigAnd_intro fun i ↦ CoherentProvable.eq_refl' χ (σ i)

theorem eqVec_symm {r k : ℕ} (σ₁ σ₂ : Fin k → L.Term (Fin r)) :
    CoherentProvable T (eqVec σ₁ σ₂) (eqVec σ₂ σ₁) :=
  CoherentProvable.bigAnd_intro fun i ↦
    .trans (CoherentProvable.bigAnd_elim _ i) (.eq_symm _ _)

theorem eqVec_trans {r k : ℕ} (σ₁ σ₂ σ₃ : Fin k → L.Term (Fin r)) :
    CoherentProvable T (.and (eqVec σ₁ σ₂) (eqVec σ₂ σ₃)) (eqVec σ₁ σ₃) :=
  CoherentProvable.bigAnd_intro fun i ↦
    .trans (.and_mono (CoherentProvable.bigAnd_elim _ i) (CoherentProvable.bigAnd_elim _ i))
      (.eq_trans _ _ _)

theorem eqVec_congr {m n : ℕ} (σ₁ σ₂ : Fin m → L.Term (Fin n)) (φ : CoherentFormula L m) :
    CoherentProvable T (.and (eqVec σ₁ σ₂) (φ.subst σ₁)) (φ.subst σ₂) :=
  CoherentProvable.subst_congr σ₁ σ₂ (fun i ↦ CoherentProvable.bigAnd_elim _ i) φ

theorem eqVec_relabel_congr {m n : ℕ} (ρ₁ ρ₂ : Fin m → Fin n) (φ : CoherentFormula L m) :
    CoherentProvable T
      (.and (eqVec (fun i ↦ (.var (ρ₁ i) : L.Term (Fin n))) (fun i ↦ .var (ρ₂ i)))
        (φ.relabel ρ₁))
      (φ.relabel ρ₂) :=
  eqVec_congr (Term.var ∘ ρ₁) (Term.var ∘ ρ₂) φ

@[simp] theorem subst_exMany {m m' k : ℕ} (σ : Fin m → L.Term (Fin m'))
    (φ : CoherentFormula L (m + k)) :
    (CoherentFormula.exMany k φ).subst σ =
      CoherentFormula.exMany k (φ.subst
        (CoherentFormula.joinVec (fun i ↦ (σ i).relabel (Fin.castAdd k))
          (fun j ↦ .var (Fin.natAdd m' j)))) := by
  induction k generalizing m m' with
  | zero =>
    have h0 : CoherentFormula.joinVec (fun i ↦ (σ i).relabel (Fin.castAdd 0))
        (fun j : Fin 0 ↦ Term.var (Fin.natAdd m' j)) = σ := by
      refine funext fun i ↦ ?_
      have hc := CoherentFormula.joinVec_castAdd (m := m) (n := 0)
        (fun i ↦ (σ i).relabel (Fin.castAdd 0)) (fun j ↦ .var (Fin.natAdd m' j)) i
      simpa [Fin.castAdd] using hc
    simp only [CoherentFormula.exMany_zero, h0]
  | succ k ih =>
    simp only [CoherentFormula.exMany_succ, ih, CoherentFormula.subst_ex]
    congr 1; congr 1; congr 1
    refine CoherentFormula.joinVec_ext (m := m) (n := k + 1) (fun i ↦ ?_) (fun j ↦ ?_)
    · rw [CoherentFormula.joinVec_castAdd]
      change CoherentFormula.liftSubst _ (Fin.castSucc (Fin.castAdd k i)) = _
      simp only [CoherentFormula.liftSubst_castSucc,
        CoherentFormula.joinVec_castAdd, Term.relabel_relabel]
      rfl
    · refine Fin.lastCases ?_ (fun r ↦ ?_) j
      · rw [CoherentFormula.joinVec_natAdd,
          show (Fin.natAdd m (Fin.last k) : Fin (m + k + 1)) = Fin.last (m + k) from
            Fin.ext (by simp)]
        simp
      · rw [CoherentFormula.joinVec_natAdd,
          show (Fin.natAdd m r.castSucc : Fin (m + k + 1)) = (Fin.natAdd m r).castSucc from
            Fin.ext (by simp)]
        simp only [CoherentFormula.liftSubst_castSucc, CoherentFormula.joinVec_natAdd,
          Term.relabel]
        exact congrArg Term.var (Fin.ext (by simp))

@[simp] theorem relabel_exMany {m m' k : ℕ} (ρ : Fin m → Fin m')
    (φ : CoherentFormula L (m + k)) :
    (CoherentFormula.exMany k φ).relabel ρ =
      CoherentFormula.exMany k
        (φ.relabel (CoherentFormula.joinVec (Fin.castAdd k ∘ ρ) (Fin.natAdd m'))) := by
  simp only [CoherentFormula.relabel_def, subst_exMany]
  congr 2
  exact CoherentFormula.joinVec_ext (fun _ ↦ by simp) (fun _ ↦ by simp)

theorem exMany_intro_relabel {m k : ℕ} (ρ : Fin k → Fin m) (φ : CoherentFormula L (m + k)) :
    CoherentProvable T (φ.relabel (CoherentFormula.joinVec id ρ)) (CoherentFormula.exMany k φ) := by
  have h := CoherentProvable.exMany_intro (T := T) (Term.var ∘ ρ) φ
  rwa [show CoherentFormula.joinVec (Term.var : Fin m → L.Term (Fin m)) (Term.var ∘ ρ) =
      Term.var ∘ CoherentFormula.joinVec id ρ from
    CoherentFormula.joinVec_ext (fun _ ↦ by simp) (fun _ ↦ by simp)] at h

/-- Relabeling map swapping two trailing blocks of sizes `k₁` and `k₂`. -/
@[expose] def swapTrailing (m k₁ k₂ : ℕ) : Fin ((m + k₁) + k₂) → Fin ((m + k₂) + k₁) :=
  CoherentFormula.joinVec
    (CoherentFormula.joinVec (Fin.castAdd k₁ ∘ Fin.castAdd k₂) (Fin.natAdd (m + k₂)))
    (Fin.castAdd k₁ ∘ Fin.natAdd m)

theorem exMany_comm {m k₁ k₂ : ℕ} (φ : CoherentFormula L ((m + k₁) + k₂)) :
    CoherentProvable T
      (CoherentFormula.exMany k₁ (CoherentFormula.exMany k₂ φ))
      (CoherentFormula.exMany k₂
        (CoherentFormula.exMany k₁ (φ.relabel (swapTrailing m k₁ k₂)))) := by
  refine CoherentProvable.exMany_elim (CoherentProvable.exMany_elim ?_)
  rw [relabel_exMany, relabel_exMany]
  let ρ₂ : Fin k₂ → Fin ((m + k₁) + k₂) := Fin.natAdd (m + k₁)
  let ρ₁ : Fin k₁ → Fin ((m + k₁) + k₂) := Fin.castAdd k₂ ∘ Fin.natAdd m
  refine .trans ?_ (exMany_intro_relabel (T := T) ρ₂ _)
  rw [relabel_exMany, relabel_exMany, relabel_exMany]
  refine .trans ?_ (exMany_intro_relabel (T := T) ρ₁ _)
  simp only [CoherentFormula.relabel_relabel]
  have hid :
      CoherentFormula.joinVec id ρ₁ ∘
      CoherentFormula.joinVec (Fin.castAdd k₁ ∘ CoherentFormula.joinVec id ρ₂)
        (Fin.natAdd (m + k₁ + k₂)) ∘
      CoherentFormula.joinVec
        (Fin.castAdd k₁ ∘ CoherentFormula.joinVec (Fin.castAdd k₂ ∘ Fin.castAdd k₂)
          (Fin.natAdd (m + k₁ + k₂)))
        (Fin.natAdd (m + k₁ + k₂ + k₂)) ∘
      CoherentFormula.joinVec
        (Fin.castAdd k₁ ∘ CoherentFormula.joinVec (Fin.castAdd k₂ ∘ Fin.castAdd k₁)
          (Fin.natAdd (m + k₁)))
        (Fin.natAdd (m + k₁ + k₂)) ∘
      swapTrailing m k₁ k₂ = id := by
    refine CoherentFormula.joinVec_ext (m := m + k₁) (n := k₂) (fun a ↦ ?_) (fun b ↦ ?_)
    · refine Fin.addCases (m := m) (n := k₁) (fun i ↦ ?_) (fun j ↦ ?_) a
      · simp [swapTrailing, ρ₁, ρ₂]
      · simp [swapTrailing, ρ₁, ρ₂]
    · simp [swapTrailing, ρ₁, ρ₂]
  rw [hid, CoherentFormula.relabel_id]; exact .refl φ

/-- Provable bi-entailment `φ ⊣⊢_T ψ`. -/
@[expose] def CoherentEquiv (T : CoherentTheory L) {n : ℕ} (φ ψ : CoherentFormula L n) : Prop :=
  CoherentProvable T φ ψ ∧ CoherentProvable T ψ φ

theorem coherentEquiv_def {n : ℕ} (φ ψ : CoherentFormula L n) :
    CoherentEquiv T φ ψ ↔ CoherentProvable T φ ψ ∧ CoherentProvable T ψ φ := Iff.rfl

/-- A formula `θ` in `m + n` variables is `T`-provably functional from `φ` to `ψ` when it implies
`φ(x) ∧ ψ(y)`, is total on `φ`, and is single-valued. -/
structure IsFunctional (T : CoherentTheory L) {m n : ℕ}
    (φ : CoherentFormula L m) (ψ : CoherentFormula L n)
    (θ : CoherentFormula L (m + n)) : Prop where
  dom_cod : CoherentProvable T θ
    (.and (φ.relabel (Fin.castAdd n)) (ψ.relabel (Fin.natAdd m)))
  total : CoherentProvable T φ (CoherentFormula.exMany n θ)
  single_valued : CoherentProvable T
    (.and (θ.relabel (Fin.castAdd n))
      (θ.relabel (CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd n) (Fin.natAdd (m + n)))))
    (eqVec (fun j : Fin n ↦ .var (Fin.castAdd n (Fin.natAdd m j)))
      (fun j : Fin n ↦ .var (Fin.natAdd (m + n) j)))

theorem IsFunctional.of_equiv {m n : ℕ} {φ : CoherentFormula L m} {ψ : CoherentFormula L n}
    {θ₁ θ₂ : CoherentFormula L (m + n)} (h : IsFunctional T φ ψ θ₁)
    (heq : CoherentEquiv T θ₁ θ₂) : IsFunctional T φ ψ θ₂ where
  dom_cod := .trans heq.2 h.dom_cod
  total := .trans h.total (CoherentProvable.exMany_mono heq.1)
  single_valued := .trans (.and_mono (.relabel _ heq.2) (.relabel _ heq.2)) h.single_valued

end SyntacticCombinators

/-! ### 2. The Syntactic Coherent Category `SyntacticCoherentCat T` -/

/-- Objects of the syntactic coherent category of a coherent theory `T`: a context arity paired
with a coherent formula in that context. -/
@[ext]
structure SyntacticCoherentCat {L : FirstOrder.Language.{u, v}} (T : CoherentTheory L) :
    Type max u v where
  /-- Number of free variables in the formula context. -/
  arity : ℕ
  /-- Defining coherent formula in `arity` free variables. -/
  formula : CoherentFormula L arity

namespace SyntacticCoherentCat

variable {L : FirstOrder.Language.{u, v}} {T : CoherentTheory L}

/-- A representative of a morphism `A ⟶ B` in `SyntacticCoherentCat T`. -/
abbrev FunctionalRep (T : CoherentTheory L) (A B : SyntacticCoherentCat T) : Type max u v :=
  { θ : CoherentFormula L (A.arity + B.arity) // IsFunctional T A.formula B.formula θ }

/-- Equivalence relation of `T`-provable bi-entailment on functional formulas. -/
@[expose] def functionalSetoid (T : CoherentTheory L) (A B : SyntacticCoherentCat T) :
    Setoid (FunctionalRep T A B) where
  r θ₁ θ₂ := CoherentEquiv T θ₁.1 θ₂.1
  iseqv := ⟨fun θ ↦ ⟨.refl θ.1, .refl θ.1⟩, fun h ↦ ⟨h.2, h.1⟩,
    fun h₁ h₂ ↦ ⟨.trans h₁.1 h₂.1, .trans h₂.2 h₁.2⟩⟩

/-- Morphisms in `SyntacticCoherentCat T`: functional formulas quotiented by `T`-provable
bi-entailment. -/
@[expose] def Hom (A B : SyntacticCoherentCat T) : Type max u v :=
  Quotient (functionalSetoid T A B)

/-- Identity functional formula `φ(x) ∧ x = y`. -/
@[expose] def idFormula {m : ℕ} (φ : CoherentFormula L m) : CoherentFormula L (m + m) :=
  .and (φ.relabel (Fin.castAdd m))
    (eqVec (fun i : Fin m ↦ .var (Fin.castAdd m i)) (fun i : Fin m ↦ .var (Fin.natAdd m i)))

theorem idFormula_eq_and_eqVec {m : ℕ} (φ : CoherentFormula L m) :
    idFormula φ = .and (φ.relabel (Fin.castAdd m))
      (eqVec (fun i : Fin m ↦ .var (Fin.castAdd m i))
        (fun i : Fin m ↦ .var (Fin.natAdd m i))) := rfl

theorem isFunctional_idFormula {m : ℕ} (φ : CoherentFormula L m) :
    IsFunctional T φ φ (idFormula φ) where
  dom_cod := by
    refine .and_intro (.and_elim_left _ _) ?_
    exact .trans (.and_comm _ _)
      (eqVec_relabel_congr (Fin.castAdd m) (Fin.natAdd m) φ)
  total := by
    have h := exMany_intro_relabel (T := T) (id : Fin m → Fin m) (idFormula φ)
    simp only [idFormula, relabel_and, CoherentFormula.relabel_relabel, relabel_eqVec,
      Term.relabel] at h
    have h1 : (CoherentFormula.joinVec id id ∘ Fin.castAdd m) = id :=
      funext fun i ↦ CoherentFormula.joinVec_castAdd id id i
    have h2 : (fun i : Fin m ↦ (Term.var (CoherentFormula.joinVec id id (Fin.castAdd m i)) :
        L.Term (Fin m))) = Term.var :=
      funext fun i ↦ congrArg Term.var (CoherentFormula.joinVec_castAdd id id i)
    have h3 : (fun i : Fin m ↦ (Term.var (CoherentFormula.joinVec id id (Fin.natAdd m i)) :
        L.Term (Fin m))) = Term.var :=
      funext fun i ↦ congrArg Term.var (CoherentFormula.joinVec_natAdd id id i)
    rw [h1, CoherentFormula.relabel_id, h2, h3] at h
    exact .trans (.and_intro (.refl φ) (eqVec_refl φ Term.var)) h
  single_valued := by
    have h1 : CoherentProvable T ((idFormula φ).relabel (Fin.castAdd m))
        (eqVec (fun i : Fin m ↦ .var (Fin.castAdd m (Fin.castAdd m i)))
          (fun i : Fin m ↦ .var (Fin.castAdd m (Fin.natAdd m i)))) := by
      simp only [idFormula, relabel_and, relabel_eqVec, Term.relabel]
      exact .and_elim_right _ _
    have h2 : CoherentProvable T
        ((idFormula φ).relabel
          (CoherentFormula.joinVec (Fin.castAdd m ∘ Fin.castAdd m) (Fin.natAdd (m + m))))
        (eqVec (fun i : Fin m ↦ .var (Fin.castAdd m (Fin.castAdd m i)))
          (fun i : Fin m ↦ .var (Fin.natAdd (m + m) i))) := by
      simp only [idFormula, relabel_and, relabel_eqVec, Term.relabel,
        CoherentFormula.joinVec_castAdd, CoherentFormula.joinVec_natAdd, Function.comp_apply]
      exact .and_elim_right _ _
    exact .trans (.and_mono (.trans h1 (eqVec_symm _ _)) h2) (eqVec_trans _ _ _)

/-- Composition functional formula `∃ y, θ₁(x, y) ∧ θ₂(y, z)`. -/
@[expose] def compFormula {m n k : ℕ}
    (θ₁ : CoherentFormula L (m + n)) (θ₂ : CoherentFormula L (n + k)) :
    CoherentFormula L (m + k) :=
  CoherentFormula.exMany n (.and
    (θ₁.relabel (CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd k) (Fin.natAdd (m + k))))
    (θ₂.relabel (CoherentFormula.joinVec (Fin.natAdd (m + k)) (Fin.castAdd n ∘ Fin.natAdd m))))

private lemma single_valued_relabel {m n r : ℕ} {φ : CoherentFormula L m}
    {ψ : CoherentFormula L n} {θ : CoherentFormula L (m + n)}
    (h : IsFunctional T φ ψ θ) (rx : Fin m → Fin r) (ry₁ ry₂ : Fin n → Fin r) :
    CoherentProvable T
      (.and (θ.relabel (CoherentFormula.joinVec rx ry₁))
        (θ.relabel (CoherentFormula.joinVec rx ry₂)))
      (eqVec (fun j ↦ (.var (ry₁ j) : L.Term (Fin r))) (fun j ↦ .var (ry₂ j))) := by
  let ρ : Fin ((m + n) + n) → Fin r :=
    CoherentFormula.joinVec (CoherentFormula.joinVec rx ry₁) ry₂
  have hs := CoherentProvable.relabel ρ h.single_valued
  simp only [relabel_and, CoherentFormula.relabel_relabel, relabel_eqVec, Term.relabel] at hs
  have h1 : ρ ∘ Fin.castAdd n = CoherentFormula.joinVec rx ry₁ :=
    CoherentFormula.joinVec_ext (fun _ ↦ by simp [ρ]) (fun _ ↦ by simp [ρ])
  have h2 : ρ ∘ CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd n) (Fin.natAdd (m + n)) =
      CoherentFormula.joinVec rx ry₂ :=
    CoherentFormula.joinVec_ext (fun _ ↦ by simp [ρ]) (fun _ ↦ by simp [ρ])
  have h3 : (fun j : Fin n ↦ (Term.var (ρ (Fin.castAdd n (Fin.natAdd m j))) : L.Term (Fin r))) =
      fun j ↦ .var (ry₁ j) := funext fun _ ↦ by simp [ρ]
  have h4 : (fun j : Fin n ↦ (Term.var (ρ (Fin.natAdd (m + n) j)) : L.Term (Fin r))) =
      fun j ↦ .var (ry₂ j) := funext fun _ ↦ by simp [ρ]
  rwa [h1, h2, h3, h4] at hs

theorem isFunctional_compFormula {m n k : ℕ} {φ : CoherentFormula L m}
    {ψ : CoherentFormula L n} {χ : CoherentFormula L k}
    {θ₁ : CoherentFormula L (m + n)} {θ₂ : CoherentFormula L (n + k)}
    (h₁ : IsFunctional T φ ψ θ₁) (h₂ : IsFunctional T ψ χ θ₂) :
    IsFunctional T φ χ (compFormula θ₁ θ₂) where
  dom_cod := by
    refine CoherentProvable.exMany_elim ?_
    simp only [relabel_and, CoherentFormula.relabel_relabel]
    refine .and_intro ?_ ?_
    · have hd := CoherentProvable.relabel
        (CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd k) (Fin.natAdd (m + k))) h₁.dom_cod
      simp only [relabel_and, CoherentFormula.relabel_relabel] at hd
      refine .trans (.and_elim_left _ _) (.trans hd (.trans (.and_elim_left _ _) ?_))
      have h : CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd k) (Fin.natAdd (m + k)) ∘
          Fin.castAdd n = Fin.castAdd n ∘ Fin.castAdd k := funext fun _ ↦ by simp
      rw [h]; exact .refl _
    · have hd := CoherentProvable.relabel
        (CoherentFormula.joinVec (Fin.natAdd (m + k)) (Fin.castAdd n ∘ Fin.natAdd m)) h₂.dom_cod
      simp only [relabel_and, CoherentFormula.relabel_relabel] at hd
      refine .trans (.and_elim_right _ _) (.trans hd (.trans (.and_elim_right _ _) ?_))
      have h : CoherentFormula.joinVec (Fin.natAdd (m + k)) (Fin.castAdd n ∘ Fin.natAdd m) ∘
          Fin.natAdd n = Fin.castAdd n ∘ Fin.natAdd m := funext fun _ ↦ by simp
      rw [h]; exact .refl _
  total := by
    refine .trans h₁.total ?_
    have hstep : CoherentProvable T θ₁
        (CoherentFormula.exMany k (.and (θ₁.relabel (Fin.castAdd k))
          (θ₂.relabel (CoherentFormula.joinVec (Fin.castAdd k ∘ Fin.natAdd m)
            (Fin.natAdd (m + n)))))) := by
      have hψ := CoherentProvable.trans h₁.dom_cod (.and_elim_right _ _)
      have htot := CoherentProvable.relabel (Fin.natAdd m) h₂.total
      rw [relabel_exMany] at htot
      exact .trans (.and_intro (.refl θ₁) (.trans hψ htot))
        (CoherentProvable.exMany_frobenius_right θ₁ _)
    refine .trans (CoherentProvable.exMany_mono hstep) ?_
    refine .trans (exMany_comm _) (CoherentProvable.exMany_mono (CoherentProvable.exMany_mono ?_))
    simp only [relabel_and, CoherentFormula.relabel_relabel]
    refine .and_mono ?_ ?_
    · convert CoherentProvable.refl _ using 2
      exact CoherentFormula.joinVec_ext (fun _ ↦ by simp [swapTrailing])
        (fun _ ↦ by simp [swapTrailing])
    · convert CoherentProvable.refl _ using 2
      exact CoherentFormula.joinVec_ext (fun _ ↦ by simp [swapTrailing])
        (fun _ ↦ by simp [swapTrailing])
  single_valued := by
    rw [compFormula, relabel_exMany, relabel_exMany]
    refine .trans (CoherentProvable.exMany_frobenius _ _) (CoherentProvable.exMany_elim ?_)
    rw [relabel_exMany]
    refine .trans (CoherentProvable.exMany_frobenius_right _ _) (CoherentProvable.exMany_elim ?_)
    simp only [relabel_and, CoherentFormula.relabel_relabel, relabel_eqVec, Term.relabel]
    let rx : Fin m → Fin (((m + k) + k + n) + n) :=
      Fin.castAdd n ∘ Fin.castAdd n ∘ Fin.castAdd k ∘ Fin.castAdd k
    let rz₁ : Fin k → Fin (((m + k) + k + n) + n) :=
      Fin.castAdd n ∘ Fin.castAdd n ∘ Fin.castAdd k ∘ Fin.natAdd m
    let rz₂ : Fin k → Fin (((m + k) + k + n) + n) :=
      Fin.castAdd n ∘ Fin.castAdd n ∘ Fin.natAdd (m + k)
    let ry₁ : Fin n → Fin (((m + k) + k + n) + n) :=
      Fin.castAdd n ∘ Fin.natAdd ((m + k) + k)
    let ry₂ : Fin n → Fin (((m + k) + k + n) + n) :=
      Fin.natAdd (((m + k) + k) + n)
    refine .trans (.and_intro ?_ ?_) (single_valued_relabel h₂ ry₁ rz₁ rz₂)
    · refine .trans (.and_elim_left _ _) (.trans (.and_elim_right _ _) ?_)
      convert CoherentProvable.refl _ using 2
      exact CoherentFormula.joinVec_ext (fun _ ↦ by simp [ry₁, rz₁]) (fun _ ↦ by simp [ry₁, rz₁])
    · refine .trans (.and_intro ?_ ?_)
        (eqVec_relabel_congr (CoherentFormula.joinVec ry₂ rz₂)
          (CoherentFormula.joinVec ry₁ rz₂) θ₂)
      · refine CoherentProvable.bigAnd_intro fun idx ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) idx
        · simp only [CoherentFormula.joinVec_castAdd]
          refine .trans (.trans (.trans (.and_intro ?_ ?_) (single_valued_relabel h₁ rx ry₁ ry₂))
            (eqVec_symm _ _)) (CoherentProvable.bigAnd_elim _ j)
          · refine .trans (.and_elim_left _ _) (.trans (.and_elim_left _ _) ?_)
            convert CoherentProvable.refl _ using 2
            exact CoherentFormula.joinVec_ext (fun _ ↦ by simp [rx, ry₁])
              (fun _ ↦ by simp [rx, ry₁])
          · refine .trans (.and_elim_right _ _) (.trans (.and_elim_left _ _) ?_)
            convert CoherentProvable.refl _ using 2
            exact CoherentFormula.joinVec_ext (fun _ ↦ by simp [rx, ry₂])
              (fun _ ↦ by simp [rx, ry₂])
        · simp only [CoherentFormula.joinVec_natAdd]
          exact CoherentProvable.eq_refl' _ _
      · refine .trans (.and_elim_right _ _) (.trans (.and_elim_right _ _) ?_)
        convert CoherentProvable.refl _ using 2
        exact CoherentFormula.joinVec_ext (fun _ ↦ by simp [ry₂, rz₂]) (fun _ ↦ by simp [ry₂, rz₂])

theorem compFormula_congr {m n k : ℕ}
    {θ₁ θ₁' : CoherentFormula L (m + n)} {θ₂ θ₂' : CoherentFormula L (n + k)}
    (h₁ : CoherentEquiv T θ₁ θ₁') (h₂ : CoherentEquiv T θ₂ θ₂') :
    CoherentEquiv T (compFormula θ₁ θ₂) (compFormula θ₁' θ₂') :=
  ⟨CoherentProvable.exMany_mono (.and_mono (.relabel _ h₁.1) (.relabel _ h₂.1)),
   CoherentProvable.exMany_mono (.and_mono (.relabel _ h₁.2) (.relabel _ h₂.2))⟩

theorem compFormula_id_left {m n : ℕ} {φ : CoherentFormula L m} {ψ : CoherentFormula L n}
    {θ : CoherentFormula L (m + n)} (h : IsFunctional T φ ψ θ) :
    CoherentEquiv T (compFormula (idFormula φ) θ) θ := by
  constructor
  · refine CoherentProvable.exMany_elim ?_
    have heq : CoherentProvable T
        ((idFormula φ).relabel
          (CoherentFormula.joinVec (Fin.castAdd m ∘ Fin.castAdd n) (Fin.natAdd (m + n))))
        (eqVec (fun i ↦ (.var (Fin.castAdd m (Fin.castAdd n i)) : L.Term _))
          (fun i ↦ .var (Fin.natAdd (m + n) i))) := by
      simp only [idFormula, relabel_and, relabel_eqVec, Term.relabel,
        CoherentFormula.joinVec_castAdd, CoherentFormula.joinVec_natAdd, Function.comp_apply]
      exact .and_elim_right _ _
    refine .trans (.and_intro ?_ (.and_elim_right _ _)) (eqVec_relabel_congr _ _ θ)
    refine CoherentProvable.bigAnd_intro fun idx ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [CoherentFormula.joinVec_castAdd]
      exact .trans (.and_elim_left _ _) (.trans (.trans heq (eqVec_symm _ _))
        (CoherentProvable.bigAnd_elim _ i))
    · simp only [CoherentFormula.joinVec_natAdd, Function.comp_apply]
      exact CoherentProvable.eq_refl' _ _
  · refine .trans ?_ (exMany_intro_relabel (T := T) (Fin.castAdd n : Fin m → Fin (m + n)) _)
    simp only [idFormula, relabel_and, CoherentFormula.relabel_relabel, relabel_eqVec,
      Term.relabel, CoherentFormula.joinVec_castAdd, CoherentFormula.joinVec_natAdd,
      Function.comp_apply, id_eq]
    refine .and_intro (.and_intro ?_ ?_) ?_
    · refine .trans (.trans h.dom_cod (.and_elim_left _ _)) ?_
      convert CoherentProvable.refl _ using 2
      funext i; simp
    · exact eqVec_refl θ _
    · have hid : CoherentFormula.joinVec id (Fin.castAdd n) ∘
          CoherentFormula.joinVec (Fin.natAdd (m + n)) (Fin.castAdd m ∘ Fin.natAdd m) = id :=
        CoherentFormula.joinVec_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
      rw [hid, CoherentFormula.relabel_id]; exact .refl θ

theorem compFormula_id_right {m n : ℕ} {φ : CoherentFormula L m} {ψ : CoherentFormula L n}
    {θ : CoherentFormula L (m + n)} (h : IsFunctional T φ ψ θ) :
    CoherentEquiv T (compFormula θ (idFormula ψ)) θ := by
  constructor
  · refine CoherentProvable.exMany_elim ?_
    have heq : CoherentProvable T
        ((idFormula ψ).relabel
          (CoherentFormula.joinVec (Fin.natAdd (m + n)) (Fin.castAdd n ∘ Fin.natAdd m)))
        (eqVec (fun j ↦ (.var (Fin.natAdd (m + n) j) : L.Term _))
          (fun j ↦ .var (Fin.castAdd n (Fin.natAdd m j)))) := by
      simp only [idFormula, relabel_and, relabel_eqVec, Term.relabel,
        CoherentFormula.joinVec_castAdd, CoherentFormula.joinVec_natAdd, Function.comp_apply]
      exact .and_elim_right _ _
    refine .trans (.and_intro ?_ (.and_elim_left _ _)) (eqVec_relabel_congr _ _ θ)
    refine CoherentProvable.bigAnd_intro fun idx ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [CoherentFormula.joinVec_castAdd, Function.comp_apply]
      exact CoherentProvable.eq_refl' _ _
    · simp only [CoherentFormula.joinVec_natAdd]
      exact .trans (.and_elim_right _ _) (.trans heq (CoherentProvable.bigAnd_elim _ j))
  · refine .trans ?_ (exMany_intro_relabel (T := T) (Fin.natAdd m : Fin n → Fin (m + n)) _)
    simp only [idFormula, relabel_and, CoherentFormula.relabel_relabel, relabel_eqVec,
      Term.relabel, CoherentFormula.joinVec_castAdd, CoherentFormula.joinVec_natAdd,
      Function.comp_apply, id_eq]
    refine .and_intro ?_ (.and_intro ?_ ?_)
    · have hid : CoherentFormula.joinVec id (Fin.natAdd m) ∘
          CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd n) (Fin.natAdd (m + n)) = id :=
        CoherentFormula.joinVec_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
      rw [hid, CoherentFormula.relabel_id]; exact .refl θ
    · refine .trans (.trans h.dom_cod (.and_elim_right _ _)) ?_
      convert CoherentProvable.refl _ using 2
      funext j; simp
    · exact eqVec_refl θ _

theorem compFormula_assoc {m n k r : ℕ}
    (θ₁ : CoherentFormula L (m + n)) (θ₂ : CoherentFormula L (n + k))
    (θ₃ : CoherentFormula L (k + r)) :
    CoherentEquiv T (compFormula (compFormula θ₁ θ₂) θ₃)
      (compFormula θ₁ (compFormula θ₂ θ₃)) := by
  constructor
  · refine CoherentProvable.exMany_elim ?_
    rw [compFormula, relabel_exMany]
    refine .trans (CoherentProvable.exMany_frobenius _ _) (CoherentProvable.exMany_elim ?_)
    rw [compFormula, relabel_exMany, relabel_exMany]
    let ρy : Fin n → Fin (((m + r) + k) + n) := Fin.natAdd ((m + r) + k)
    let ρz : Fin k → Fin (((m + r) + k) + n) := Fin.castAdd n ∘ Fin.natAdd (m + r)
    refine .trans ?_ (exMany_intro_relabel (T := T) ρy _)
    simp only [relabel_and, CoherentFormula.relabel_relabel, compFormula, relabel_exMany]
    refine .and_intro ?_ ?_
    · refine .trans (.and_elim_left _ _) (.trans (.and_elim_left _ _) ?_)
      convert CoherentProvable.refl _ using 2
      exact CoherentFormula.joinVec_ext (fun _ ↦ by simp [ρy]) (fun _ ↦ by simp [ρy])
    · refine .trans ?_ (exMany_intro_relabel (T := T) ρz _)
      simp only [relabel_and, CoherentFormula.relabel_relabel]
      refine .and_intro ?_ ?_
      · refine .trans (.and_elim_left _ _) (.trans (.and_elim_right _ _) ?_)
        convert CoherentProvable.refl _ using 2
        exact CoherentFormula.joinVec_ext (fun _ ↦ by simp [ρy, ρz]) (fun _ ↦ by simp [ρy, ρz])
      · refine .trans (.and_elim_right _ _) ?_
        convert CoherentProvable.refl _ using 2
        exact CoherentFormula.joinVec_ext (fun _ ↦ by simp [ρz]) (fun _ ↦ by simp [ρz])
  · refine CoherentProvable.exMany_elim ?_
    rw [compFormula, relabel_exMany]
    refine .trans (CoherentProvable.exMany_frobenius_right _ _) (CoherentProvable.exMany_elim ?_)
    rw [compFormula, relabel_exMany, relabel_exMany]
    let ρz : Fin k → Fin (((m + r) + n) + k) := Fin.natAdd ((m + r) + n)
    let ρy : Fin n → Fin (((m + r) + n) + k) := Fin.castAdd k ∘ Fin.natAdd (m + r)
    refine .trans ?_ (exMany_intro_relabel (T := T) ρz _)
    simp only [relabel_and, CoherentFormula.relabel_relabel, compFormula, relabel_exMany]
    refine .and_intro ?_ ?_
    · refine .trans ?_ (exMany_intro_relabel (T := T) ρy _)
      simp only [relabel_and, CoherentFormula.relabel_relabel]
      refine .and_intro ?_ ?_
      · refine .trans (.and_elim_left _ _) ?_
        convert CoherentProvable.refl _ using 2
        exact CoherentFormula.joinVec_ext (fun _ ↦ by simp [ρy]) (fun _ ↦ by simp [ρy])
      · refine .trans (.and_elim_right _ _) (.trans (.and_elim_left _ _) ?_)
        convert CoherentProvable.refl _ using 2
        exact CoherentFormula.joinVec_ext (fun _ ↦ by simp [ρy, ρz]) (fun _ ↦ by simp [ρy, ρz])
    · refine .trans (.and_elim_right _ _) (.trans (.and_elim_right _ _) ?_)
      convert CoherentProvable.refl _ using 2
      exact CoherentFormula.joinVec_ext (fun _ ↦ by simp [ρz]) (fun _ ↦ by simp [ρz])

/-- Category instance on `SyntacticCoherentCat T`. -/
instance instCategory : Category.{max u v} (SyntacticCoherentCat T) where
  Hom := Hom
  id A := Quotient.mk _ ⟨idFormula A.formula, isFunctional_idFormula A.formula⟩
  comp := Quotient.lift₂
    (fun f g ↦ Quotient.mk _ ⟨compFormula f.1 g.1, isFunctional_compFormula f.2 g.2⟩)
    (fun _ _ _ _ hf hg ↦ Quotient.sound (compFormula_congr hf hg))
  id_comp f := Quotient.inductionOn f fun rep ↦
    Quotient.sound (compFormula_id_left rep.2)
  comp_id f := Quotient.inductionOn f fun rep ↦
    Quotient.sound (compFormula_id_right rep.2)
  assoc f g h := Quotient.inductionOn₃ f g h fun rf rg rh ↦
    Quotient.sound (compFormula_assoc rf.1 rg.1 rh.1)

/-- Construct a morphism in `SyntacticCoherentCat T` from a provably functional formula. -/
@[expose] def mkHom {A B : SyntacticCoherentCat T} (θ : CoherentFormula L (A.arity + B.arity))
    (h : IsFunctional T A.formula B.formula θ) : A ⟶ B :=
  Quotient.mk _ ⟨θ, h⟩

theorem mkHom_eq_iff {A B : SyntacticCoherentCat T}
    {θ₁ θ₂ : CoherentFormula L (A.arity + B.arity)}
    (h₁ : IsFunctional T A.formula B.formula θ₁)
    (h₂ : IsFunctional T A.formula B.formula θ₂) :
    mkHom θ₁ h₁ = mkHom θ₂ h₂ ↔ CoherentEquiv T θ₁ θ₂ :=
  Quotient.eq

theorem mkHom_comp {A B C : SyntacticCoherentCat T}
    {θ₁ : CoherentFormula L (A.arity + B.arity)} {θ₂ : CoherentFormula L (B.arity + C.arity)}
    (h₁ : IsFunctional T A.formula B.formula θ₁)
    (h₂ : IsFunctional T B.formula C.formula θ₂) :
    mkHom θ₁ h₁ ≫ mkHom θ₂ h₂ =
      mkHom (compFormula θ₁ θ₂) (isFunctional_compFormula h₁ h₂) := rfl

/-! #### Canonical Morphisms, Initial and Terminal Objects, Powers, and Pullbacks -/

/-- Functional formula `φ(x) ∧ σ(x) = y` for a term tuple `σ : Fin n → L.Term (Fin m)`. -/
@[expose] def termTupleFormula {m n : ℕ} (φ : CoherentFormula L m)
    (σ : Fin n → L.Term (Fin m)) : CoherentFormula L (m + n) :=
  .and (φ.relabel (Fin.castAdd n))
    (eqVec (fun j : Fin n ↦ (σ j).relabel (Fin.castAdd n))
      (fun j : Fin n ↦ .var (Fin.natAdd m j)))

theorem isFunctional_termTupleFormula {m n : ℕ} {φ : CoherentFormula L m}
    {ψ : CoherentFormula L n} (σ : Fin n → L.Term (Fin m))
    (h : CoherentProvable T φ (ψ.subst σ)) :
    IsFunctional T φ ψ (termTupleFormula φ σ) where
  dom_cod := by
    refine .and_intro (.and_elim_left _ _) ?_
    have hψ : CoherentProvable T (φ.relabel (Fin.castAdd n))
        (ψ.subst fun j ↦ (σ j).relabel (Fin.castAdd n)) := by
      have h1 := CoherentProvable.relabel (Fin.castAdd n) h
      simp only [CoherentFormula.relabel_def, CoherentFormula.subst_subst] at h1
      have h2 : (fun j : Fin n ↦ (σ j).subst (Term.var ∘ Fin.castAdd n)) =
          fun j ↦ (σ j).relabel (Fin.castAdd n) :=
        funext fun j ↦ (term_relabel_eq_subst' (Fin.castAdd n) (σ j)).symm
      rw [h2] at h1; exact h1
    exact .trans (.and_intro (.and_elim_right _ _) (.trans (.and_elim_left _ _) hψ))
      (eqVec_congr _ _ ψ)
  total := by
    have h1 := CoherentProvable.exMany_intro (T := T) σ (termTupleFormula φ σ)
    have hsub : (termTupleFormula φ σ).subst (CoherentFormula.joinVec Term.var σ) =
        .and φ (eqVec σ σ) := by
      simp only [termTupleFormula, CoherentFormula.subst_and, CoherentFormula.relabel_def,
        CoherentFormula.subst_subst, subst_eqVec]
      congr 1
      · convert CoherentFormula.subst_var φ using 2; funext i; simp [Term.subst]
      · congr 1
        · funext j; rw [term_subst_relabel']
          convert term_subst_var' (σ j) using 2; funext i; simp
        · funext j; simp [Term.subst]
    rw [hsub] at h1
    exact .trans (.and_intro (.refl φ) (eqVec_refl φ σ)) h1
  single_valued := by
    have h1 : CoherentProvable T ((termTupleFormula φ σ).relabel (Fin.castAdd n))
        (eqVec (fun j : Fin n ↦ (σ j).relabel (Fin.castAdd n ∘ Fin.castAdd n))
          (fun j : Fin n ↦ .var (Fin.castAdd n (Fin.natAdd m j)))) := by
      simp only [termTupleFormula, relabel_and, relabel_eqVec, Term.relabel_relabel, Term.relabel]
      exact .and_elim_right _ _
    have h2 : CoherentProvable T
        ((termTupleFormula φ σ).relabel
          (CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd n) (Fin.natAdd (m + n))))
        (eqVec (fun j : Fin n ↦ (σ j).relabel (Fin.castAdd n ∘ Fin.castAdd n))
          (fun j : Fin n ↦ .var (Fin.natAdd (m + n) j))) := by
      simp only [termTupleFormula, relabel_and, relabel_eqVec, Term.relabel_relabel, Term.relabel]
      have hl : (fun j : Fin n ↦ (σ j).relabel
          (CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd n) (Fin.natAdd (m + n)) ∘
            Fin.castAdd n)) =
          fun j ↦ (σ j).relabel (Fin.castAdd n ∘ Fin.castAdd n) := by
        funext j; congr 1; funext i; simp
      rw [hl]
      simpa [CoherentFormula.joinVec_natAdd] using
        CoherentProvable.and_elim_right (T := T)
          (φ.relabel (CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd n)
            (Fin.natAdd (m + n)) ∘ Fin.castAdd n))
          (eqVec (fun j ↦ (σ j).relabel (Fin.castAdd n ∘ Fin.castAdd n))
            (fun j ↦ .var (Fin.natAdd (m + n) j)))
    exact .trans (.and_mono (.trans h1 (eqVec_symm _ _)) h2) (eqVec_trans _ _ _)

/-- Morphism defined by a term tuple `σ : Fin n → L.Term (Fin m)`. -/
@[expose] def termTupleHom {m n : ℕ} {φ : CoherentFormula L m} {ψ : CoherentFormula L n}
    (σ : Fin n → L.Term (Fin m)) (h : CoherentProvable T φ (ψ.subst σ)) :
    (⟨m, φ⟩ : SyntacticCoherentCat T) ⟶ ⟨n, ψ⟩ :=
  mkHom (termTupleFormula φ σ) (isFunctional_termTupleFormula σ h)

theorem termTupleHom_eq_mkHom {m n : ℕ} {φ : CoherentFormula L m} {ψ : CoherentFormula L n}
    (σ : Fin n → L.Term (Fin m)) (h : CoherentProvable T φ (ψ.subst σ)) :
    termTupleHom (T := T) σ h =
      mkHom (termTupleFormula φ σ) (isFunctional_termTupleFormula σ h) := rfl

theorem compFormula_termTuple_left {m n k : ℕ} {φ : CoherentFormula L m}
    (σ : Fin n → L.Term (Fin m)) (θ : CoherentFormula L (n + k)) :
    CoherentEquiv T (compFormula (termTupleFormula φ σ) θ)
      (.and (φ.relabel (Fin.castAdd k))
        (θ.subst (CoherentFormula.joinVec
          (fun i ↦ (σ i).relabel (Fin.castAdd k)) (fun j ↦ .var (Fin.natAdd m j))))) := by
  constructor
  · refine CoherentProvable.exMany_elim ?_
    simp only [termTupleFormula, relabel_and, CoherentFormula.relabel_relabel, relabel_eqVec,
      Term.relabel_relabel, Term.relabel]
    have hl : (CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd k) (Fin.natAdd (m + k)) ∘
        Fin.castAdd n) = Fin.castAdd n ∘ Fin.castAdd k := funext fun _ ↦ by simp
    rw [hl]
    refine .and_intro (.trans (.and_elim_left _ _) (.and_elim_left _ _)) ?_
    have hrhs : (θ.subst (CoherentFormula.joinVec
        (fun i ↦ (σ i).relabel (Fin.castAdd k)) (fun j ↦ .var (Fin.natAdd m j)))).relabel
        (Fin.castAdd n) =
      θ.subst (CoherentFormula.joinVec
        (fun i ↦ (σ i).relabel (Fin.castAdd n ∘ Fin.castAdd k))
        (fun j ↦ .var (Fin.castAdd n (Fin.natAdd m j)))) := by
      rw [CoherentFormula.relabel_def, CoherentFormula.subst_subst]
      congr 1; refine CoherentFormula.joinVec_ext (fun i ↦ ?_) (fun j ↦ ?_)
      · simp only [CoherentFormula.joinVec_castAdd]
        rw [← term_relabel_eq_subst', Term.relabel_relabel]
      · simp [Term.subst]
    rw [hrhs]
    refine .trans (.and_intro ?_ (.and_elim_right _ _)) (eqVec_congr _ _ θ)
    refine CoherentProvable.bigAnd_intro fun idx ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [Function.comp_apply, CoherentFormula.joinVec_castAdd]
      refine .trans (.and_elim_left _ _) (.trans (.and_elim_right _ _)
        (.trans (eqVec_symm _ _) ?_))
      simpa [eqVec, CoherentFormula.joinVec_natAdd] using
        CoherentProvable.bigAnd_elim (T := T)
          (fun r : Fin n ↦ CoherentFormula.eq
            (.var (CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd k)
              (Fin.natAdd (m + k)) (Fin.natAdd m r)))
            ((σ r).relabel (Fin.castAdd n ∘ Fin.castAdd k))) i
    · simp only [Function.comp_apply, CoherentFormula.joinVec_natAdd]
      exact CoherentProvable.eq_refl' _ _
  · refine .trans ?_ (CoherentProvable.exMany_intro (T := T)
      (fun i : Fin n ↦ (σ i).relabel (Fin.castAdd k)) _)
    simp only [termTupleFormula, CoherentFormula.subst_and, CoherentFormula.relabel_def,
      CoherentFormula.subst_subst, subst_eqVec]
    refine .and_intro (.and_intro ?_ ?_) ?_
    · refine .trans (.and_elim_left _ _) ?_
      convert CoherentProvable.refl _ using 2
      funext i; simp [Term.subst]
    · have h1 : (fun j : Fin n ↦ (((σ j).relabel (Fin.castAdd n)).subst
          (Term.var ∘ CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd k)
            (Fin.natAdd (m + k)))).subst
          (CoherentFormula.joinVec Term.var fun i ↦ (σ i).relabel (Fin.castAdd k))) =
        fun j ↦ (σ j).relabel (Fin.castAdd k) := by
        funext j; rw [term_subst_relabel', term_subst_subst']
        exact (by simpa [Term.subst, Function.comp_def] using
          (term_relabel_eq_subst' (Fin.castAdd k) (σ j)).symm)
      have h2 : (fun j : Fin n ↦
          ((Term.var (Fin.natAdd m j)).subst
            (Term.var ∘ CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd k)
              (Fin.natAdd (m + k)))).subst
          (CoherentFormula.joinVec Term.var fun i ↦ (σ i).relabel (Fin.castAdd k))) =
        fun j ↦ (σ j).relabel (Fin.castAdd k) := by
        funext j; simp [Term.subst]
      rw [h1, h2]; exact eqVec_refl _ _
    · refine .trans (.and_elim_right _ _) ?_
      convert CoherentProvable.refl _ using 2
      exact CoherentFormula.joinVec_ext (fun _ ↦ by simp [Term.subst])
        (fun _ ↦ by simp [Term.subst])

theorem termTupleHom_comp {m n k : ℕ} {φ : CoherentFormula L m} {ψ : CoherentFormula L n}
    {χ : CoherentFormula L k} (σ : Fin n → L.Term (Fin m)) (τ : Fin k → L.Term (Fin n))
    (h₁ : CoherentProvable T φ (ψ.subst σ)) (h₂ : CoherentProvable T ψ (χ.subst τ)) :
    termTupleHom σ h₁ ≫ termTupleHom τ h₂ =
      termTupleHom (fun j ↦ (τ j).subst σ)
        (.trans h₁ (by simpa [CoherentFormula.subst_subst] using CoherentProvable.subst σ h₂)) := by
  rw [termTupleHom, termTupleHom, termTupleHom, mkHom_comp, mkHom_eq_iff]
  have hc := compFormula_termTuple_left (T := T) (φ := φ) σ (termTupleFormula ψ τ)
  have hterm : ∀ j : Fin k,
      ((τ j).relabel (Fin.castAdd k)).subst (CoherentFormula.joinVec
        (fun i ↦ (σ i).relabel (Fin.castAdd k)) (fun r ↦ .var (Fin.natAdd m r))) =
      ((τ j).subst σ).relabel (Fin.castAdd k) := fun j ↦ by
    rw [term_subst_relabel', term_relabel_subst']; congr 1; funext i; simp
  refine ⟨.trans hc.1 ?_, .trans ?_ hc.2⟩
  · simp only [termTupleFormula, CoherentFormula.subst_and, CoherentFormula.relabel_def,
      CoherentFormula.subst_subst, subst_eqVec, hterm]
    refine .and_intro (.and_elim_left _ _) (.trans (.and_elim_right _ _) (.trans
      (.and_elim_right _ _) ?_))
    convert CoherentProvable.refl _ using 2
    funext j; simp [Term.subst]
  · simp only [termTupleFormula, CoherentFormula.subst_and, CoherentFormula.relabel_def,
      CoherentFormula.subst_subst, subst_eqVec, hterm]
    refine .and_intro (.and_elim_left _ _) (.and_intro ?_ ?_)
    · have hψ := CoherentProvable.relabel (Fin.castAdd k) h₁
      simp only [CoherentFormula.relabel_def, CoherentFormula.subst_subst] at hψ
      refine .trans (.and_elim_left _ _) (.trans hψ ?_)
      convert CoherentProvable.refl _ using 2
      funext i; simp [Term.subst, term_relabel_eq_subst']
    · refine .trans (.and_elim_right _ _) ?_
      convert CoherentProvable.refl _ using 2
      funext j; simp [Term.subst]

/-- The generic sort `⟨1, ⊤⟩` in `SyntacticCoherentCat T`. -/
abbrev sortObj : SyntacticCoherentCat T := ⟨1, .top⟩

/-- The `n`-fold syntactic power `⟨n, ⊤⟩` in `SyntacticCoherentCat T`. -/
abbrev powCtx (n : ℕ) : SyntacticCoherentCat T := ⟨n, .top⟩

/-- Canonical inclusion monomorphism `⟨n, φ⟩ ⟶ ⟨n, ψ⟩` induced by `φ ⊢_T ψ`. -/
@[expose] def inclHom {n : ℕ} {φ ψ : CoherentFormula L n} (h : CoherentProvable T φ ψ) :
    (⟨n, φ⟩ : SyntacticCoherentCat T) ⟶ ⟨n, ψ⟩ :=
  termTupleHom Term.var (by rwa [CoherentFormula.subst_var])

/-- Canonical subobject inclusion `⟨n, φ⟩ ⟶ ⟨n, ⊤⟩`. -/
abbrev subIncl {n : ℕ} (φ : CoherentFormula L n) :
    (⟨n, φ⟩ : SyntacticCoherentCat T) ⟶ powCtx n :=
  inclHom (.top_intro φ)

/-- Coordinate projection `⟨n, ⊤⟩ ⟶ ⟨1, ⊤⟩` onto coordinate `i : Fin n`. -/
@[expose] def projHom {n : ℕ} (i : Fin n) : powCtx (T := T) n ⟶ sortObj :=
  termTupleHom (fun _ ↦ .var i) (.top_intro _)

/-- Term morphism `⟨n, ⊤⟩ ⟶ ⟨1, ⊤⟩` induced by `t : L.Term (Fin n)`. -/
@[expose] def termHom {n : ℕ} (t : L.Term (Fin n)) : powCtx (T := T) n ⟶ sortObj :=
  termTupleHom (fun _ ↦ t) (.top_intro _)

/-- Substitution morphism `⟨n, ⊤⟩ ⟶ ⟨m, ⊤⟩` induced by `σ : Fin m → L.Term (Fin n)`. -/
@[expose] def substHom {m n : ℕ} (σ : Fin m → L.Term (Fin n)) :
    powCtx (T := T) n ⟶ powCtx m :=
  termTupleHom σ (.top_intro _)

/-- Existential projection `⟨n + 1, φ⟩ ⟶ ⟨n, ∃ xₙ, φ⟩`. -/
@[expose] def exProjHom {n : ℕ} (φ : CoherentFormula L (n + 1)) :
    (⟨n + 1, φ⟩ : SyntacticCoherentCat T) ⟶ ⟨n, .ex φ⟩ :=
  termTupleHom (Term.var ∘ Fin.castSucc) (CoherentProvable.ex_weaken φ)

/-- First projection from the graph object `⟨m + n, θ⟩` of a functional formula `θ`. -/
@[expose] def graphProj₁ {A B : SyntacticCoherentCat T}
    {θ : CoherentFormula L (A.arity + B.arity)} (h : IsFunctional T A.formula B.formula θ) :
    (⟨A.arity + B.arity, θ⟩ : SyntacticCoherentCat T) ⟶ A :=
  termTupleHom (Term.var ∘ Fin.castAdd B.arity) (.trans h.dom_cod (.and_elim_left _ _))

theorem graphProj₁_eq_termTupleHom {A B : SyntacticCoherentCat T}
    {θ : CoherentFormula L (A.arity + B.arity)} (h : IsFunctional T A.formula B.formula θ) :
    graphProj₁ h =
      termTupleHom (Term.var ∘ Fin.castAdd B.arity) (.trans h.dom_cod (.and_elim_left _ _)) := rfl

/-- Second projection from the graph object `⟨m + n, θ⟩` of a functional formula `θ`. -/
@[expose] def graphProj₂ {A B : SyntacticCoherentCat T}
    {θ : CoherentFormula L (A.arity + B.arity)} (h : IsFunctional T A.formula B.formula θ) :
    (⟨A.arity + B.arity, θ⟩ : SyntacticCoherentCat T) ⟶ B :=
  termTupleHom (Term.var ∘ Fin.natAdd A.arity) (.trans h.dom_cod (.and_elim_right _ _))

theorem graphProj₂_eq_termTupleHom {A B : SyntacticCoherentCat T}
    {θ : CoherentFormula L (A.arity + B.arity)} (h : IsFunctional T A.formula B.formula θ) :
    graphProj₂ h =
      termTupleHom (Term.var ∘ Fin.natAdd A.arity) (.trans h.dom_cod (.and_elim_right _ _)) := rfl

@[simp] theorem inclHom_comp {n : ℕ} {φ ψ χ : CoherentFormula L n}
    (h₁ : CoherentProvable T φ ψ) (h₂ : CoherentProvable T ψ χ) :
    inclHom h₁ ≫ inclHom h₂ = inclHom (.trans h₁ h₂) := by
  simpa [inclHom] using termTupleHom_comp (T := T) Term.var Term.var
    (by rwa [CoherentFormula.subst_var]) (by rwa [CoherentFormula.subst_var])

@[simp] theorem inclHom_id {n : ℕ} (φ : CoherentFormula L n) :
    inclHom (T := T) (.refl φ) = 𝟙 (⟨n, φ⟩ : SyntacticCoherentCat T) := by
  rw [inclHom, termTupleHom, show (𝟙 (⟨n, φ⟩ : SyntacticCoherentCat T)) =
    mkHom (idFormula φ) (isFunctional_idFormula φ) from rfl, mkHom_eq_iff]
  exact ⟨.refl _, .refl _⟩

theorem comp_inclHom {A : SyntacticCoherentCat T} {n : ℕ} {φ ψ : CoherentFormula L n}
    {θ : CoherentFormula L (A.arity + n)} (hf : IsFunctional T A.formula φ θ)
    (h : CoherentProvable T φ ψ) :
    mkHom θ hf ≫ inclHom h =
      mkHom θ ⟨.trans hf.dom_cod (.and_mono (.refl _) (.relabel _ h)),
        hf.total, hf.single_valued⟩ := by
  rw [inclHom, termTupleHom, mkHom_comp, mkHom_eq_iff]
  exact compFormula_id_right hf

instance mono_inclHom {n : ℕ} {φ ψ : CoherentFormula L n} (h : CoherentProvable T φ ψ) :
    Mono (inclHom (T := T) h) where
  right_cancellation {Z} f g hfg := by
    induction f, g using Quotient.inductionOn₂ with
    | h rf rg =>
      change mkHom rf.1 rf.2 ≫ inclHom h = mkHom rg.1 rg.2 ≫ inclHom h at hfg
      rw [comp_inclHom, comp_inclHom, mkHom_eq_iff] at hfg
      exact Quotient.sound hfg

theorem inclHom_factors_iff {A : SyntacticCoherentCat T} {n : ℕ} {φ ψ : CoherentFormula L n}
    {θ : CoherentFormula L (A.arity + n)} (hf : IsFunctional T A.formula ψ θ)
    (h : CoherentProvable T φ ψ) :
    (∃ u : A ⟶ ⟨n, φ⟩, u ≫ inclHom h = mkHom θ hf) ↔
      CoherentProvable T θ (φ.relabel (Fin.natAdd A.arity)) := by
  constructor
  · rintro ⟨u, hu⟩
    induction u using Quotient.inductionOn with
    | h ru =>
      change mkHom ru.1 ru.2 ≫ inclHom h = mkHom θ hf at hu
      rw [comp_inclHom, mkHom_eq_iff] at hu
      exact .trans hu.2 (.trans ru.2.dom_cod (.and_elim_right _ _))
  · intro hφ
    have hf' : IsFunctional T A.formula φ θ :=
      ⟨.and_intro (.trans hf.dom_cod (.and_elim_left _ _)) hφ, hf.total, hf.single_valued⟩
    exact ⟨mkHom θ hf', comp_inclHom hf' h⟩

theorem graphProj₁_comp_mkHom {A B : SyntacticCoherentCat T}
    {θ : CoherentFormula L (A.arity + B.arity)} (h : IsFunctional T A.formula B.formula θ) :
    graphProj₁ h ≫ mkHom θ h = graphProj₂ h := by
  rw [graphProj₁, graphProj₂, termTupleHom, termTupleHom, mkHom_comp, mkHom_eq_iff]
  have hc := compFormula_termTuple_left (T := T) (φ := θ) (Term.var ∘ Fin.castAdd B.arity) θ
  refine ⟨.trans hc.1 ?_, .trans ?_ hc.2⟩
  · refine .and_intro (.and_elim_left _ _) ?_
    have hs := single_valued_relabel h (Fin.castAdd B.arity ∘ Fin.castAdd B.arity)
      (Fin.castAdd B.arity ∘ Fin.natAdd A.arity) (Fin.natAdd (A.arity + B.arity))
    refine .trans (.and_intro ?_ ?_) hs
    · refine .trans (.and_elim_left _ _) ?_
      convert CoherentProvable.refl _ using 2
      exact CoherentFormula.joinVec_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
    · refine .trans (.and_elim_right _ _) ?_
      rw [CoherentFormula.relabel_def]
      have hsub : (CoherentFormula.joinVec
          (fun i ↦ Term.relabel (Fin.castAdd B.arity) ((Term.var ∘ Fin.castAdd B.arity) i))
          (fun j ↦ (Term.var (Fin.natAdd (A.arity + B.arity) j) : L.Term _))) =
        Term.var ∘ CoherentFormula.joinVec (Fin.castAdd B.arity ∘ Fin.castAdd B.arity)
          (Fin.natAdd (A.arity + B.arity)) :=
        CoherentFormula.joinVec_ext (fun _ ↦ by simp [Term.relabel]) (fun _ ↦ by simp)
      rw [hsub]; exact .refl _
  · refine .and_intro (.and_elim_left _ _) ?_
    have hvec : CoherentProvable T (termTupleFormula θ (Term.var ∘ Fin.natAdd A.arity))
        (eqVec (Term.var ∘ Fin.castAdd B.arity)
          (CoherentFormula.joinVec
            (fun i ↦ ((Term.var ∘ Fin.castAdd B.arity) i).relabel (Fin.castAdd B.arity))
            (fun j ↦ .var (Fin.natAdd (A.arity + B.arity) j)))) :=
      CoherentProvable.bigAnd_intro fun idx ↦ Fin.addCases
        (fun i ↦ by simp only [Function.comp_apply, CoherentFormula.joinVec_castAdd, Term.relabel]
                    exact CoherentProvable.eq_refl' _ _)
        (fun j ↦ by simp only [Function.comp_apply, CoherentFormula.joinVec_natAdd]
                    exact .trans (.and_elim_right _ _) (CoherentProvable.bigAnd_elim _ j)) idx
    exact .trans (.and_intro hvec (.and_elim_left _ _)) (eqVec_congr _ _ θ)

/-- Every `⟨n, ⊥⟩` is an initial object in `SyntacticCoherentCat T`. -/
def isInitialBot (n : ℕ) : IsInitial (⟨n, .bot⟩ : SyntacticCoherentCat T) :=
  IsInitial.ofUniqueHom
    (fun B ↦ mkHom .bot ⟨.bot_elim _, .bot_elim _, .trans (.and_elim_left _ _) (.bot_elim _)⟩)
    (fun B f ↦ by
      induction f using Quotient.inductionOn with
      | h rf =>
        exact Quotient.sound ⟨.trans rf.2.dom_cod (.and_elim_left _ _), .bot_elim _⟩)

/-- `⟨0, ⊤⟩` is a terminal object in `SyntacticCoherentCat T`. -/
def isTerminalPow0 : IsTerminal (powCtx (T := T) 0) :=
  IsTerminal.ofUniqueHom
    (fun A ↦ termTupleHom Fin.elim0 (.top_intro _))
    (fun A f ↦ by
      induction f using Quotient.inductionOn with
      | h rf =>
        refine Quotient.sound ⟨.and_intro (.trans rf.2.dom_cod (.and_elim_left _ _))
          (.top_intro _), .trans (.and_elim_left _ _) ?_⟩
        have htot : CoherentProvable T A.formula rf.1 := rf.2.total
        have hrel : A.formula.relabel (Fin.castAdd 0) = A.formula := by
          rw [show (Fin.castAdd 0 : Fin A.arity → Fin (A.arity + 0)) = id from funext fun _ ↦ rfl]
          exact CoherentFormula.relabel_id A.formula
        rwa [hrel])

instance instHasTerminal : HasTerminal (SyntacticCoherentCat T) :=
  isTerminalPow0.hasTerminal

/-- Canonical fan witnessing that `powCtx n = ⟨n, ⊤⟩` is the `n`-fold product of `sortObj`. -/
@[expose] def powCtxFan (T : CoherentTheory L) (n : ℕ) : Fan (fun _ : Fin n ↦ sortObj (T := T)) :=
  Fan.mk (powCtx n) (fun i ↦ projHom i)

private lemma pair_functional {A : SyntacticCoherentCat T} {n : ℕ}
    (fs : Fin n → (A ⟶ sortObj)) :
    ∃ (θ : CoherentFormula L (A.arity + n)) (h : IsFunctional T A.formula .top θ),
      ∀ i : Fin n, mkHom θ h ≫ projHom i = fs i := by
  choose reps hreps using fun i ↦ Quotient.exists_rep (fs i)
  let ρi (i : Fin n) : Fin (A.arity + 1) → Fin (A.arity + n) :=
    CoherentFormula.joinVec (Fin.castAdd n) (fun _ ↦ Fin.natAdd A.arity i)
  let θ : CoherentFormula L (A.arity + n) :=
    .and (A.formula.relabel (Fin.castAdd n))
      (CoherentFormula.bigAnd fun i ↦ (reps i).1.relabel (ρi i))
  have hθ : IsFunctional T A.formula .top θ := by
    refine ⟨.and_intro (.and_elim_left _ _) (.top_intro _), ?_, ?_⟩
    · have htot : ∀ k (hk : k ≤ n),
          CoherentProvable T A.formula
            (CoherentFormula.exMany k (.and (A.formula.relabel (Fin.castAdd k))
              (CoherentFormula.bigAnd fun i : Fin k ↦
                (reps ⟨i.1, lt_of_lt_of_le i.2 hk⟩).1.relabel
                  (CoherentFormula.joinVec (Fin.castAdd k) (fun _ ↦ Fin.natAdd A.arity i))))) := by
        intro k hk
        induction k with
        | zero =>
          simp only [CoherentFormula.exMany_zero, CoherentFormula.bigAnd_zero]
          refine .and_intro ?_ (.top_intro _)
          rw [show (Fin.castAdd 0 : Fin A.arity → Fin (A.arity + 0)) = id from funext fun _ ↦ rfl,
            CoherentFormula.relabel_id]
          exact .refl _
        | succ k ih =>
          have hprev := ih (Nat.le_of_succ_le hk)
          have hlast := (reps ⟨k, hk⟩).2.total
          refine .trans hprev (CoherentProvable.exMany_mono ?_)
          have hlast' := CoherentProvable.relabel (Fin.castAdd k) hlast
          rw [relabel_exMany] at hlast'
          refine .trans (.and_intro (.refl _) (.trans (.and_elim_left _ _) hlast')) ?_
          refine .trans (CoherentProvable.exMany_frobenius_right _ _) ?_
          refine CoherentProvable.exMany_mono ?_
          simp only [relabel_and, CoherentFormula.relabel_relabel, CoherentFormula.relabel_bigAnd]
          refine .and_intro ?_ (.and_intro ?_ ?_)
          · refine .trans (.and_elim_left _ _) (.trans (.and_elim_left _ _) ?_)
            have h1 : (Fin.castAdd 1 ∘ Fin.castAdd k : Fin A.arity → Fin (A.arity + (k + 1))) =
                Fin.castAdd (k + 1) :=
              funext fun _ ↦ Fin.ext rfl
            rw [h1]; exact .refl _
          · refine .trans (.and_elim_left _ _) (.trans (.and_elim_right _ _) ?_)
            refine CoherentProvable.bigAnd_intro fun i ↦
              .trans (CoherentProvable.bigAnd_elim _ i) ?_
            have h2 : Fin.castAdd 1 ∘ CoherentFormula.joinVec (Fin.castAdd k)
                (fun _ : Fin 1 ↦ Fin.natAdd A.arity i) =
                CoherentFormula.joinVec (Fin.castAdd (k + 1))
                  (fun _ : Fin 1 ↦ Fin.natAdd A.arity i.castSucc) :=
              CoherentFormula.joinVec_ext (fun _ ↦ Fin.ext (by simp))
                (fun _ ↦ Fin.ext (by simp))
            rw [h2]; exact .refl _
          · refine .trans (.and_elim_right _ _) ?_
            have h3 : CoherentFormula.joinVec (Fin.castAdd 1 ∘ Fin.castAdd k)
                (Fin.natAdd (A.arity + k)) =
                CoherentFormula.joinVec (Fin.castAdd (k + 1))
                  (fun _ : Fin 1 ↦ Fin.natAdd A.arity (Fin.last k)) :=
              CoherentFormula.joinVec_ext (fun _ ↦ Fin.ext (by simp))
                (fun j ↦ by fin_cases j; exact Fin.ext (by simp))
            rw [h3]; exact .refl _
      exact htot n le_rfl
    · refine CoherentProvable.bigAnd_intro fun i ↦ ?_
      have hs := single_valued_relabel (reps i).2
        (Fin.castAdd n ∘ Fin.castAdd n)
        (fun _ ↦ Fin.castAdd n (Fin.natAdd A.arity i))
        (fun _ ↦ Fin.natAdd (A.arity + n) i)
      refine .trans (.and_intro ?_ ?_) (.trans hs (CoherentProvable.bigAnd_elim _ (0 : Fin 1)))
      · refine .trans (.and_elim_left _ _) ?_
        simp only [θ, relabel_and, CoherentFormula.relabel_bigAnd, CoherentFormula.relabel_relabel]
        refine .trans (.and_elim_right _ _) (.trans (CoherentProvable.bigAnd_elim _ i) ?_)
        convert CoherentProvable.refl _ using 2
        exact CoherentFormula.joinVec_ext (fun _ ↦ by simp [ρi]) (fun _ ↦ by simp [ρi])
      · refine .trans (.and_elim_right _ _) ?_
        simp only [θ, relabel_and, CoherentFormula.relabel_bigAnd, CoherentFormula.relabel_relabel]
        refine .trans (.and_elim_right _ _) (.trans (CoherentProvable.bigAnd_elim _ i) ?_)
        convert CoherentProvable.refl _ using 2
        exact CoherentFormula.joinVec_ext (fun _ ↦ by simp [ρi]) (fun _ ↦ by simp [ρi])
  refine ⟨θ, hθ, fun i ↦ ?_⟩
  rw [← hreps i]
  change mkHom θ hθ ≫ projHom i = mkHom (reps i).1 (reps i).2
  change mkHom (compFormula θ (termTupleFormula .top (fun _ : Fin 1 ↦ .var i))) _ =
    mkHom (reps i).1 (reps i).2
  rw [mkHom_eq_iff]
  constructor
  · refine CoherentProvable.exMany_elim ?_
    refine .trans (.and_intro ?_ ?_)
      (eqVec_relabel_congr
        (CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd 1)
          (fun _ : Fin 1 ↦ Fin.natAdd (A.arity + 1) i))
        (Fin.castAdd n) (reps i).1)
    · refine CoherentProvable.bigAnd_intro fun idx ↦ Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
      · simp only [CoherentFormula.joinVec_castAdd, Function.comp_apply]
        exact CoherentProvable.eq_refl' _ _
      · fin_cases b
        simp only [CoherentFormula.joinVec_natAdd]
        refine .trans (.and_elim_right _ _) ?_
        simp only [termTupleFormula, relabel_and, relabel_eqVec, Term.relabel,
          CoherentFormula.joinVec_castAdd, CoherentFormula.joinVec_natAdd, Function.comp_apply]
        exact .trans (.and_elim_right _ _) (CoherentProvable.bigAnd_elim _ (0 : Fin 1))
    · refine .trans (.and_elim_left _ _) ?_
      simp only [θ, relabel_and, CoherentFormula.relabel_bigAnd, CoherentFormula.relabel_relabel]
      refine .trans (.and_elim_right _ _) (.trans (CoherentProvable.bigAnd_elim _ i) ?_)
      convert CoherentProvable.refl _ using 2
      exact CoherentFormula.joinVec_ext (fun _ ↦ by simp [ρi]) (fun _ ↦ by simp [ρi])
  · have htot := CoherentProvable.relabel (Fin.castAdd 1) hθ.total
    rw [relabel_exMany] at htot
    refine .trans (.and_intro (.refl _) (.trans (.trans (reps i).2.dom_cod (.and_elim_left _ _))
      htot)) (.trans (CoherentProvable.exMany_frobenius_right _ _)
        (CoherentProvable.exMany_mono ?_))
    refine .and_intro (.and_elim_right _ _) ?_
    simp only [termTupleFormula, relabel_and, relabel_eqVec, Term.relabel,
      CoherentFormula.joinVec_castAdd, CoherentFormula.joinVec_natAdd, Function.comp_apply]
    refine .and_intro (.top_intro _) (CoherentProvable.bigAnd_intro fun b ↦ ?_)
    fin_cases b
    have hs := single_valued_relabel (reps i).2
      (Fin.castAdd n ∘ Fin.castAdd 1)
      (fun _ ↦ Fin.natAdd (A.arity + 1) i)
      (fun _ ↦ Fin.castAdd n (Fin.natAdd A.arity 0))
    refine .trans (.and_intro ?_ ?_) (.trans hs (CoherentProvable.bigAnd_elim _ (0 : Fin 1)))
    · refine .trans (.and_elim_right _ _) ?_
      simp only [θ, relabel_and, CoherentFormula.relabel_bigAnd, CoherentFormula.relabel_relabel]
      refine .trans (.and_elim_right _ _) (.trans (CoherentProvable.bigAnd_elim _ i) ?_)
      convert CoherentProvable.refl _ using 2
      exact CoherentFormula.joinVec_ext (fun _ ↦ by simp [ρi]) (fun _ ↦ by simp [ρi])
    · refine .trans (.and_elim_left _ _) ?_
      convert CoherentProvable.refl _ using 2
      exact CoherentFormula.joinVec_ext (fun _ ↦ by simp)
        (fun j ↦ by fin_cases j; simp)

/-- `powCtx n = ⟨n, ⊤⟩` is the `n`-fold categorical product of `sortObj = ⟨1, ⊤⟩`. -/
noncomputable def isLimitPowCtxFan (T : CoherentTheory L) (n : ℕ) : IsLimit (powCtxFan T n) :=
  Fan.IsLimit.mk (powCtxFan T n)
    (fun s ↦ (pair_functional (fun i ↦ s.proj i)).choose_spec.choose |> fun h ↦
      mkHom (pair_functional (fun i ↦ s.proj i)).choose h)
    (fun s i ↦ (pair_functional (fun i ↦ s.proj i)).choose_spec.choose_spec i)
    (fun s m hm ↦ by
      have hm_eq : ∀ i, m ≫ projHom i =
          mkHom (pair_functional (fun i ↦ s.proj i)).choose
            (pair_functional (fun i ↦ s.proj i)).choose_spec.choose ≫ projHom i :=
        fun i ↦ by
          change m ≫ (powCtxFan T n).proj i = _
          rw [hm i, (pair_functional (fun i ↦ s.proj i)).choose_spec.choose_spec i]
      induction m using Quotient.inductionOn with
      | h rm =>
        refine Quotient.sound ?_
        let θ' := (pair_functional (fun i ↦ s.proj i)).choose
        let hθ' := (pair_functional (fun i ↦ s.proj i)).choose_spec.choose
        have hcomp : ∀ i : Fin n,
            CoherentEquiv T (compFormula rm.1 (termTupleFormula .top (fun _ : Fin 1 ↦ .var i)))
              (compFormula θ' (termTupleFormula .top (fun _ : Fin 1 ↦ .var i))) := fun i ↦
          (mkHom_eq_iff _ _).mp (hm_eq i)
        have hproj_eq : ∀ (f : CoherentFormula L (s.pt.arity + n)) (i : Fin n),
            CoherentProvable T f
              ((compFormula f (termTupleFormula .top (fun _ : Fin 1 ↦ .var i))).relabel
                (CoherentFormula.joinVec (Fin.castAdd n) (fun _ ↦ Fin.natAdd s.pt.arity i))) := by
          intro f i
          rw [compFormula, relabel_exMany]
          refine .trans ?_ (exMany_intro_relabel (T := T) (Fin.natAdd s.pt.arity) _)
          simp only [termTupleFormula, relabel_and, CoherentFormula.relabel_relabel, relabel_eqVec,
            Term.relabel]
          refine .and_intro ?_
            (.and_intro (.top_intro _) (CoherentProvable.bigAnd_intro fun b ↦ ?_))
          · have hid : CoherentFormula.joinVec id (Fin.natAdd s.pt.arity) ∘
                CoherentFormula.joinVec
                  (Fin.castAdd n ∘ CoherentFormula.joinVec (Fin.castAdd n)
                    (fun _ ↦ Fin.natAdd s.pt.arity i))
                  (Fin.natAdd (s.pt.arity + n)) ∘
                CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd 1)
                  (Fin.natAdd (s.pt.arity + 1)) = id :=
              CoherentFormula.joinVec_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
            rw [hid, CoherentFormula.relabel_id]; exact .refl f
          · fin_cases b
            simp only [Function.comp_apply, CoherentFormula.joinVec_castAdd,
              CoherentFormula.joinVec_natAdd, id_eq]
            exact CoherentProvable.eq_refl' _ _
        have hdir : ∀ {f g : CoherentFormula L (s.pt.arity + n)},
            IsFunctional T s.pt.formula .top f → IsFunctional T s.pt.formula .top g →
            (∀ i, CoherentProvable T
              (compFormula f (termTupleFormula .top (fun _ : Fin 1 ↦ .var i)))
              (compFormula g (termTupleFormula .top (fun _ : Fin 1 ↦ .var i)))) →
            CoherentProvable T f g := by
          intro f g hf hg hfg
          have htot := CoherentProvable.relabel (Fin.castAdd n) hg.total
          rw [relabel_exMany] at htot
          refine .trans (.and_intro (.refl f)
              (.trans (.trans hf.dom_cod (.and_elim_left _ _)) htot))
            (.trans (CoherentProvable.exMany_frobenius_right f _) (CoherentProvable.exMany_elim ?_))
          refine .trans (.and_intro ?_ (.and_elim_right _ _)) (eqVec_relabel_congr _ _ g)
          refine CoherentProvable.bigAnd_intro fun idx ↦ Fin.addCases (fun a ↦ ?_) (fun i ↦ ?_) idx
          · simp only [CoherentFormula.joinVec_castAdd, Function.comp_apply]
            exact CoherentProvable.eq_refl' _ _
          · simp only [CoherentFormula.joinVec_natAdd]
            have h1 := CoherentProvable.relabel (Fin.castAdd n)
              (.trans (hproj_eq f i) (.relabel _ (hfg i)))
            rw [compFormula, relabel_exMany, relabel_exMany] at h1
            refine .trans (.and_intro (.and_elim_right _ _)
                (.trans (.and_elim_left _ _) h1))
              (.trans (CoherentProvable.exMany_frobenius_right _ _)
                (CoherentProvable.exMany_elim ?_))
            have hs := single_valued_relabel hg
              (Fin.castAdd n ∘ Fin.castAdd n ∘ Fin.castAdd n)
              (Fin.castAdd n ∘ Fin.natAdd (s.pt.arity + n))
              (Fin.natAdd ((s.pt.arity + n) + n))
            refine .trans (.and_intro ?_ ?_)
              (.eq_trans _ (.var (Fin.natAdd ((s.pt.arity + n) + n) i)) _)
            · refine .trans (.trans (.and_intro ?_ ?_) hs) (CoherentProvable.bigAnd_elim _ i)
              · refine .trans (.and_elim_left _ _) ?_
                rw [CoherentFormula.relabel_relabel]
                have hgl : Fin.castAdd n ∘ CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd n)
                    (Fin.natAdd (s.pt.arity + n)) =
                    CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd n ∘ Fin.castAdd n)
                      (Fin.castAdd n ∘ Fin.natAdd (s.pt.arity + n)) :=
                  CoherentFormula.joinVec_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
                rw [hgl]; exact .refl _
              · refine .trans (.and_elim_right _ _) ?_
                simp only [relabel_and, CoherentFormula.relabel_relabel]
                refine .trans (.and_elim_left _ _) ?_
                have hgr : CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd n)
                    (Fin.natAdd (s.pt.arity + n + n)) ∘
                    CoherentFormula.joinVec
                      (Fin.castAdd n ∘ CoherentFormula.joinVec (Fin.castAdd n)
                        (fun _ ↦ Fin.natAdd s.pt.arity i))
                      (Fin.natAdd (s.pt.arity + n)) ∘
                    CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd 1)
                      (Fin.natAdd (s.pt.arity + 1)) =
                    CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd n ∘ Fin.castAdd n)
                      (Fin.natAdd (s.pt.arity + n + n)) :=
                  CoherentFormula.joinVec_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
                rw [hgr]; exact .refl _
            · refine .trans (.and_elim_right _ _) ?_
              simp only [termTupleFormula, relabel_and, CoherentFormula.relabel_relabel,
                relabel_eqVec, Term.relabel]
              refine .trans (.and_elim_right _ _) (.trans (.and_elim_right _ _) ?_)
              simpa [eqVec, CoherentFormula.joinVec_castAdd, CoherentFormula.joinVec_natAdd] using
                CoherentProvable.bigAnd_elim (T := T)
                  (fun _ : Fin 1 ↦ CoherentFormula.eq
                    (.var (Fin.natAdd ((s.pt.arity + n) + n) i))
                    (.var (Fin.castAdd n (Fin.castAdd n (Fin.natAdd s.pt.arity i))))) (0 : Fin 1)
        exact ⟨hdir rm.2 hθ' (fun i ↦ (hcomp i).1), hdir hθ' rm.2 (fun i ↦ (hcomp i).2)⟩)

/-- Canonical pullback square expressing `φ.subst σ` as the pullback of `φ` along `substHom σ`. -/
theorem isPullback_subst (T : CoherentTheory L) {m n : ℕ} (φ : CoherentFormula L m)
    (σ : Fin m → L.Term (Fin n)) :
    IsPullback (termTupleHom (T := T) σ (.refl (φ.subst σ))) (subIncl (T := T) (φ.subst σ))
      (subIncl (T := T) φ) (substHom (T := T) σ) := by
  have hw : termTupleHom (T := T) σ (.refl (φ.subst σ)) ≫ subIncl φ =
      subIncl (φ.subst σ) ≫ substHom σ := by
    have h1 := termTupleHom_comp (T := T) (φ := φ.subst σ) (ψ := φ) (χ := .top)
      σ Term.var (.refl _) (.top_intro _)
    have h2 := termTupleHom_comp (T := T) (φ := φ.subst σ) (ψ := .top) (χ := .top)
      Term.var σ (.top_intro _) (.top_intro _)
    change termTupleHom σ (.refl _) ≫ termTupleHom Term.var _ =
      termTupleHom Term.var _ ≫ termTupleHom σ _
    rw [h1, h2]
    have hL : (fun j : Fin m ↦ (Term.var j).subst σ) = σ := funext fun _ ↦ rfl
    have hR : (fun j : Fin m ↦ (σ j).subst Term.var) = σ := funext fun j ↦ term_subst_var' (σ j)
    simp only [hL, hR]
  have hfac : ∀ s : PullbackCone (subIncl (T := T) φ) (substHom (T := T) σ),
      CoherentProvable T (Quot.out s.snd).1
        ((φ.subst σ).relabel (Fin.natAdd s.pt.arity)) := fun s ↦ by
    have hs := s.condition
    have h1out : mkHom (Quot.out s.fst).1 (Quot.out s.fst).2 = s.fst := Quotient.out_eq s.fst
    have h2out : mkHom (Quot.out s.snd).1 (Quot.out s.snd).2 = s.snd := Quotient.out_eq s.snd
    rw [← h1out, ← h2out] at hs
    change mkHom (Quot.out s.fst).1 (Quot.out s.fst).2 ≫ inclHom (.top_intro φ) =
      mkHom (Quot.out s.snd).1 (Quot.out s.snd).2 ≫ mkHom (termTupleFormula .top σ) _ at hs
    rw [comp_inclHom, mkHom_comp, mkHom_eq_iff] at hs
    have hphi : CoherentProvable T
        (compFormula (Quot.out s.snd).1 (termTupleFormula .top σ))
        (φ.relabel (Fin.natAdd s.pt.arity)) :=
      .trans hs.2 (.trans (Quot.out s.fst).2.dom_cod (.and_elim_right _ _))
    let τ : Fin (s.pt.arity + m) → L.Term (Fin (s.pt.arity + n)) :=
      CoherentFormula.joinVec (fun a ↦ .var (Fin.castAdd n a))
        (fun i ↦ (σ i).relabel (Fin.natAdd s.pt.arity))
    have hphi_sub := CoherentProvable.subst τ hphi
    have hright : (φ.relabel (Fin.natAdd s.pt.arity)).subst τ =
        (φ.subst σ).relabel (Fin.natAdd s.pt.arity) := by
      rw [CoherentFormula.relabel_def, CoherentFormula.subst_subst, CoherentFormula.relabel_def,
        CoherentFormula.subst_subst]
      congr 1; funext i; simp [τ, Term.subst, term_relabel_eq_subst']
    rw [hright] at hphi_sub
    refine .trans ?_ hphi_sub
    rw [compFormula, subst_exMany]
    refine .trans ?_ (CoherentProvable.exMany_intro (T := T)
      (fun j : Fin n ↦ .var (Fin.natAdd s.pt.arity j)) _)
    simp only [termTupleFormula, CoherentFormula.subst_and, CoherentFormula.subst_top,
      CoherentFormula.relabel_def, CoherentFormula.subst_subst, subst_eqVec]
    refine .and_intro ?_ (.and_intro (.top_intro _) ?_)
    · have hid : (fun idx : Fin (s.pt.arity + n) ↦
          (((Term.var ∘ CoherentFormula.joinVec (Fin.castAdd n ∘ Fin.castAdd m)
            (Fin.natAdd (s.pt.arity + m))) idx).subst
            (CoherentFormula.joinVec (fun a ↦ (τ a).relabel (Fin.castAdd n))
              (fun j ↦ .var (Fin.natAdd (s.pt.arity + n) j)))).subst
            (CoherentFormula.joinVec Term.var fun j ↦ .var (Fin.natAdd s.pt.arity j))) =
          Term.var :=
        CoherentFormula.joinVec_ext (fun _ ↦ by simp [τ, Term.subst])
          (fun _ ↦ by simp [τ, Term.subst])
      rw [hid, CoherentFormula.subst_var]; exact .refl _
    · have hL : (fun i : Fin m ↦ (((σ i).relabel (Fin.castAdd m)).subst
          (Term.var ∘ CoherentFormula.joinVec (Fin.natAdd (s.pt.arity + m))
            (Fin.castAdd n ∘ Fin.natAdd s.pt.arity))).subst
          (CoherentFormula.joinVec (fun a ↦ (τ a).relabel (Fin.castAdd n))
            (fun j ↦ .var (Fin.natAdd (s.pt.arity + n) j))) |>.subst
          (CoherentFormula.joinVec Term.var fun j ↦ .var (Fin.natAdd s.pt.arity j))) =
        fun i ↦ (σ i).relabel (Fin.natAdd s.pt.arity) := by
        funext i
        rw [term_subst_relabel', term_subst_subst', term_subst_subst']
        simpa [Term.subst, Function.comp_def] using
          (term_relabel_eq_subst' (Fin.natAdd s.pt.arity) (σ i)).symm
      have hR : (fun i : Fin m ↦ (((Term.var (Fin.natAdd n i)).subst
          (Term.var ∘ CoherentFormula.joinVec (Fin.natAdd (s.pt.arity + m))
            (Fin.castAdd n ∘ Fin.natAdd s.pt.arity))).subst
          (CoherentFormula.joinVec (fun a ↦ (τ a).relabel (Fin.castAdd n))
            (fun j ↦ .var (Fin.natAdd (s.pt.arity + n) j)))).subst
          (CoherentFormula.joinVec Term.var fun j ↦ .var (Fin.natAdd s.pt.arity j))) =
        fun i ↦ (σ i).relabel (Fin.natAdd s.pt.arity) := by
        funext i; simp only [Term.subst, Function.comp_apply, CoherentFormula.joinVec_natAdd,
          CoherentFormula.joinVec_castAdd, τ]
        rw [term_subst_relabel']
        have hvar : (CoherentFormula.joinVec (Term.var : Fin (s.pt.arity + n) → L.Term _)
            fun j ↦ .var (Fin.natAdd s.pt.arity j)) ∘ Fin.castAdd n = Term.var :=
          funext fun _ ↦ by simp
        rw [hvar, term_subst_var']
      rw [hL, hR]; exact eqVec_refl _ _
  let lift : ∀ s : PullbackCone (subIncl (T := T) φ) (substHom (T := T) σ),
      s.pt ⟶ ⟨n, φ.subst σ⟩ := fun s ↦
    mkHom (Quot.out s.snd).1
      ⟨.and_intro (.trans (Quot.out s.snd).2.dom_cod (.and_elim_left _ _)) (hfac s),
        (Quot.out s.snd).2.total, (Quot.out s.snd).2.single_valued⟩
  have hlift_snd : ∀ s, lift s ≫ subIncl (φ.subst σ) = s.snd := fun s ↦ by
    dsimp [lift]; rw [comp_inclHom]; exact Quotient.out_eq s.snd
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw lift
    (fun s ↦ by
      apply (cancel_mono (subIncl φ)).mp
      rw [Category.assoc, hw, ← Category.assoc, hlift_snd, ← s.condition])
    hlift_snd
    (fun s u _ hu₂ ↦ by
      apply (cancel_mono (subIncl (φ.subst σ))).mp
      rw [hu₂, hlift_snd]))

/-- Canonical pullback square for conjunction `φ ∧ ψ` as the meet of `φ` and `ψ` over `⟨n, ⊤⟩`. -/
theorem isPullback_and (T : CoherentTheory L) {n : ℕ} (φ ψ : CoherentFormula L n) :
    IsPullback (inclHom (T := T) (.and_elim_left φ ψ)) (inclHom (T := T) (.and_elim_right φ ψ))
      (subIncl (T := T) φ) (subIncl (T := T) ψ) := by
  have hw : inclHom (T := T) (.and_elim_left φ ψ) ≫ subIncl φ =
      inclHom (.and_elim_right φ ψ) ≫ subIncl ψ := by
    rw [inclHom_comp, inclHom_comp]
  have h12 : ∀ s : PullbackCone (subIncl (T := T) φ) (subIncl (T := T) ψ),
      CoherentProvable T (Quot.out s.fst).1
        ((CoherentFormula.and φ ψ).relabel (Fin.natAdd s.pt.arity)) := fun s ↦ by
    have hs := s.condition
    have h1out : mkHom (Quot.out s.fst).1 (Quot.out s.fst).2 = s.fst := Quotient.out_eq s.fst
    have h2out : mkHom (Quot.out s.snd).1 (Quot.out s.snd).2 = s.snd := Quotient.out_eq s.snd
    rw [← h1out, ← h2out] at hs
    change mkHom (Quot.out s.fst).1 (Quot.out s.fst).2 ≫ inclHom (.top_intro φ) =
      mkHom (Quot.out s.snd).1 (Quot.out s.snd).2 ≫ inclHom (.top_intro ψ) at hs
    rw [comp_inclHom, comp_inclHom, mkHom_eq_iff] at hs
    exact .and_intro (.trans (Quot.out s.fst).2.dom_cod (.and_elim_right _ _))
      (.trans hs.1 (.trans (Quot.out s.snd).2.dom_cod (.and_elim_right _ _)))
  let lift : ∀ s : PullbackCone (subIncl (T := T) φ) (subIncl (T := T) ψ),
      s.pt ⟶ ⟨n, .and φ ψ⟩ := fun s ↦
    mkHom (Quot.out s.fst).1
      ⟨.and_intro (.trans (Quot.out s.fst).2.dom_cod (.and_elim_left _ _)) (h12 s),
        (Quot.out s.fst).2.total, (Quot.out s.fst).2.single_valued⟩
  have hlift_fst : ∀ s, lift s ≫ inclHom (.and_elim_left φ ψ) = s.fst := fun s ↦ by
    dsimp [lift]; rw [comp_inclHom]; exact Quotient.out_eq s.fst
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw lift hlift_fst
    (fun s ↦ by
      apply (cancel_mono (subIncl ψ)).mp
      rw [Category.assoc, ← hw, ← Category.assoc, hlift_fst, s.condition])
    (fun s u hu₁ _ ↦ by
      apply (cancel_mono (inclHom (T := T) (.and_elim_left φ ψ))).mp
      rw [hu₁, hlift_fst]))

lemma eqVec_def {r k : ℕ} (σ₁ σ₂ : Fin k → L.Term (Fin r)) :
    eqVec σ₁ σ₂ = CoherentFormula.bigAnd (fun i : Fin k ↦ CoherentFormula.eq (σ₁ i) (σ₂ i)) := rfl

lemma compFormula_def {m n k : ℕ} (θ₁ : CoherentFormula L (m + n))
    (θ₂ : CoherentFormula L (n + k)) :
    compFormula θ₁ θ₂ = CoherentFormula.exMany n
      (.and (θ₁.relabel (CoherentFormula.joinVec
          (Fin.castAdd n ∘ Fin.castAdd k) (Fin.natAdd (m + k))))
        (θ₂.relabel (CoherentFormula.joinVec
          (Fin.natAdd (m + k)) (Fin.castAdd n ∘ Fin.natAdd m)))) := rfl

lemma termTupleFormula_def {m n : ℕ} (φ : CoherentFormula L m) (ts : Fin n → L.Term (Fin m)) :
    termTupleFormula φ ts = .and (φ.relabel (Fin.castAdd n))
      (eqVec (fun j : Fin n ↦ (ts j).relabel (Fin.castAdd n))
        (fun j : Fin n ↦ .var (Fin.natAdd m j))) := rfl

lemma termTupleHom_def {m n : ℕ} {φ : CoherentFormula L m} {ψ : CoherentFormula L n}
    (ts : Fin n → L.Term (Fin m)) (h : CoherentProvable T φ (ψ.subst ts)) :
    termTupleHom (T := T) ts h =
      mkHom (termTupleFormula φ ts) (isFunctional_termTupleFormula ts h) := rfl

lemma inclHom_def {n : ℕ} {φ ψ : CoherentFormula L n} (h : CoherentProvable T φ ψ) :
    inclHom (T := T) h = termTupleHom Term.var (by rwa [CoherentFormula.subst_var]) := rfl

lemma subIncl_def {n : ℕ} (φ : CoherentFormula L n) :
    subIncl (T := T) φ = inclHom (.top_intro φ) := rfl

lemma projHom_def {n : ℕ} (i : Fin n) :
    projHom (T := T) i = termTupleHom (fun _ ↦ .var i) (.top_intro _) := rfl

lemma termHom_def {n : ℕ} (t : L.Term (Fin n)) :
    termHom (T := T) t = termTupleHom (fun _ ↦ t) (.top_intro _) := rfl

lemma substHom_def {m n : ℕ} (σ : Fin m → L.Term (Fin n)) :
    substHom (T := T) σ = termTupleHom σ (.top_intro _) := rfl

lemma exProjHom_def {n : ℕ} (φ : CoherentFormula L (n + 1)) :
    exProjHom (T := T) φ = termTupleHom (Term.var ∘ Fin.castSucc) (CoherentProvable.ex_weaken φ) :=
  rfl

@[simp] theorem termHom_var {n : ℕ} (i : Fin n) :
    termHom (T := T) (.var i) = projHom (T := T) i := rfl

@[simp] theorem substHom_comp_projHom {m n : ℕ} (σ : Fin m → L.Term (Fin n)) (i : Fin m) :
    substHom (T := T) σ ≫ projHom i = termHom (T := T) (σ i) := by
  refine (termTupleHom_comp (T := T) (φ := .top) (ψ := .top) (χ := .top)
    σ (fun _ : Fin 1 ↦ .var i) (.top_intro _) (.top_intro _)).trans ?_
  rfl

@[simp] theorem substHom_comp_termHom {m n : ℕ} (σ : Fin m → L.Term (Fin n))
    (t : L.Term (Fin m)) :
    substHom (T := T) σ ≫ termHom t = termHom (T := T) (t.subst σ) :=
  termTupleHom_comp (T := T) (φ := .top) (ψ := .top) (χ := .top)
    σ (fun _ : Fin 1 ↦ t) (.top_intro _) (.top_intro _)

theorem subIncl_comp_substHom_castSucc {n : ℕ} (φ : CoherentFormula L (n + 1)) :
    subIncl (T := T) φ ≫ substHom (Term.var ∘ Fin.castSucc) =
      exProjHom φ ≫ subIncl (.ex φ) := by
  have h1 := termTupleHom_comp (T := T) (φ := φ) (ψ := .top) (χ := .top)
    Term.var (Term.var ∘ Fin.castSucc) (.top_intro _) (.top_intro _)
  have h2 := termTupleHom_comp (T := T) (φ := φ) (ψ := .ex φ) (χ := .top)
    (Term.var ∘ Fin.castSucc) Term.var (CoherentProvable.ex_weaken φ) (.top_intro _)
  exact h1.trans h2.symm

end SyntacticCoherentCat

end PaperLib.Logic.KripkeJoyalGentzenBuchi
