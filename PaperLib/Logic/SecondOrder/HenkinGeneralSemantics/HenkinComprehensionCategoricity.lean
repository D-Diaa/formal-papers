module

public import PaperLib.Logic.SecondOrder.Syntax
public import PaperLib.ModelTheory.MultiSorted.SingleSortedEquiv.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

import PaperLib.ModelTheory.MultiSorted.Basic
import PaperLib.ModelTheory.MultiSorted.Closure
import PaperLib.ModelTheory.MultiSorted.Compactness
import PaperLib.ModelTheory.MultiSorted.WithConstants
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.CompleteField
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Basic.Countable.Defs
import Mathlib.Basic.Countable.Small
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Small.Basic
import Mathlib.Logic.Small.List
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases

/-! # Second-Order Logic: Henkin Semantics, Comprehension, Categoricity, and Compactness
Full and Henkin semantics for second-order logic, Dedekind categoricity for `PA₂`, real continuum
categoricity for `RCOF₂`, faithful multi-sorted translation with extensionality and comprehension,
Henkin compactness, downward Löwenheim–Skolem, countable non-standard models, and non-compactness
of full semantics. Proved under standard Lean axioms. -/

public section
universe u v w w₁ w₂ z₁ z₂
namespace Logic.KleeneGirardHenkin
open FirstOrder FirstOrder.MSLanguage
open scoped FirstOrder.Language FirstOrder.MSLanguage

/-! ### 1. Second-Order Syntax, Full Semantics, and Henkin General Semantics -/
/-- Sorts indexing bound variables in second-order logic: individuals and `k`-ary relations. -/
inductive SOSort : Type
  /-- First-order individual sort. -/ | ind
  /-- Second-order `k`-ary relation sort. -/ | rel (k : ℕ)
  deriving DecidableEq
/-- `SOSort` is countable via the equivalence with `Option ℕ`. -/
instance instCountableSOSort : Countable SOSort :=
  Countable.of_equiv (Option ℕ) ⟨fun | none => .ind | some k => .rel k,
    fun | .ind => none | .rel k => some k, fun o ↦ by cases o <;> rfl, fun s ↦ by cases s <;> rfl⟩
/-- Intrinsically scoped second-order bounded formulas over `L : FirstOrder.Language`. -/
inductive SOBoundedFormula (L : Language.{u, v}) (α : Type z₁)
    (β : ℕ → Type z₂) : List SOSort → Type (max u v z₁ z₂)
  /-- Falsehood `⊥`. -/ | falsum {Γ} : SOBoundedFormula L α β Γ
  /-- Equality. -/ | equal {Γ} (t₁ t₂ : L.Term (α ⊕ BVar Γ .ind)) : SOBoundedFormula L α β Γ
  /-- Relation. -/ | rel {Γ k} (R : L.Relations k)
      (ts : Fin k → L.Term (α ⊕ BVar Γ .ind)) : SOBoundedFormula L α β Γ
  /-- Second-order predicate application. -/ | predApp {Γ} (k : ℕ) (X : β k ⊕ BVar Γ (.rel k))
      (ts : Fin k → L.Term (α ⊕ BVar Γ .ind)) : SOBoundedFormula L α β Γ
  /-- Implication. -/ | imp {Γ} (φ₁ φ₂ : SOBoundedFormula L α β Γ) : SOBoundedFormula L α β Γ
  /-- First-order `∀₁`. -/ | all₁ {Γ} (φ : SOBoundedFormula L α β (.ind :: Γ)) :
      SOBoundedFormula L α β Γ
  /-- Second-order `∀₂`. -/ | all₂ {Γ} (k : ℕ) (φ : SOBoundedFormula L α β (.rel k :: Γ)) :
      SOBoundedFormula L α β Γ
/-- Second-order formulas with empty bound context. -/
abbrev SOFormula (L : Language.{u, v}) (α : Type z₁) (β : ℕ → Type z₂) := SOBoundedFormula L α β []
/-- Closed second-order sentences over `L`. -/
abbrev SOSentence (L : Language.{u, v}) := SOFormula L Empty (fun _ ↦ Empty)
/-- Second-order theories over `L`: sets of `L`-sentences. -/
abbrev SOTheory (L : Language.{u, v}) := Set (SOSentence L)
namespace SOBoundedFormula
variable {L : Language.{u, v}} {α : Type z₁} {β : ℕ → Type z₂} {Γ : List SOSort}
/-- Negation `¬φ`. -/ @[expose] def not (φ : SOBoundedFormula L α β Γ) := φ.imp .falsum
/-- Truth `⊤`. -/ @[expose] def top : SOBoundedFormula L α β Γ := not .falsum
/-- Conjunction `φ ∧ ψ`. -/ @[expose] def and (φ ψ : SOBoundedFormula L α β Γ) := (φ.imp ψ.not).not
/-- Disjunction `φ ∨ ψ`. -/ @[expose] def or (φ ψ : SOBoundedFormula L α β Γ) := φ.not.imp ψ
/-- Biconditional `φ ↔ ψ`. -/ @[expose] def iff (φ ψ : SOBoundedFormula L α β Γ) :=
  (φ.imp ψ).and (ψ.imp φ)
/-- Existential `∃₁`. -/ @[expose] def ex₁ (φ : SOBoundedFormula L α β (.ind :: Γ)) :=
  φ.not.all₁.not
/-- Second-order `∃₂`. -/ @[expose] def ex₂ (k : ℕ) (φ : SOBoundedFormula L α β (.rel k :: Γ)) :=
  (all₂ k φ.not).not
/-- Semantic carrier associated to each sort over an individual universe `M`. -/
abbrev FullSortCarrier (M : Type w) : SOSort → Type w | .ind => M | .rel k => Set (Fin k → M)
/-- Evaluation of a second-order formula under admissible `k`-ary relation domains `relDom`. -/
@[expose] def RealizeH {M : Type w} [L.Structure M] (relDom : ∀ k : ℕ, Set (Set (Fin k → M))) :
    ∀ {Γ : List SOSort}, SOBoundedFormula L α β Γ → (α → M) → (∀ k, β k → Set (Fin k → M)) →
      (∀ ⦃s : SOSort⦄, BVar Γ s → FullSortCarrier M s) → Prop
  | _, .falsum, _, _, _ => False
  | _, .equal t₁ t₂, v, _, xs => t₁.realize (Sum.elim v (fun (u : BVar _ .ind) ↦ xs u)) =
      t₂.realize (Sum.elim v (fun (u : BVar _ .ind) ↦ xs u))
  | _, .rel R ts, v, _, xs => Language.Structure.RelMap R
      (fun i ↦ (ts i).realize (Sum.elim v (fun (u : BVar _ .ind) ↦ xs u)))
  | _, .predApp k X ts, v, V, xs =>
      (fun i ↦ (ts i).realize (Sum.elim v (fun (u : BVar _ .ind) ↦ xs u))) ∈
        Sum.elim (V k) (fun (u : BVar _ (.rel k)) ↦ xs u) X
  | _, .imp φ₁ φ₂, v, V, xs => φ₁.RealizeH relDom v V xs → φ₂.RealizeH relDom v V xs
  | _, .all₁ φ, v, V, xs =>
      ∀ x : M, φ.RealizeH relDom v V (BVar.cons (M := FullSortCarrier M) (s₀ := .ind) x xs)
  | _, .all₂ k φ, v, V, xs =>
      ∀ R ∈ relDom k,
        φ.RealizeH relDom v V (BVar.cons (M := FullSortCarrier M) (s₀ := .rel k) R xs)
variable {M : Type w} [L.Structure M] (D : ∀ k, Set (Set (Fin k → M)))
  (v : α → M) (V : ∀ k, β k → Set (Fin k → M)) (xs : ∀ ⦃s⦄, BVar Γ s → FullSortCarrier M s)
  (φ ψ : SOBoundedFormula L α β Γ)
/-- Satisfaction of `falsum`. -/ @[simp, grind =] theorem realizeH_falsum :
    (falsum : SOBoundedFormula L α β Γ).RealizeH D v V xs ↔ False := Iff.rfl
/-- Satisfaction of `equal`. -/ @[simp, grind =] theorem realizeH_equal
    (t₁ t₂ : L.Term (α ⊕ BVar Γ .ind)) : (equal t₁ t₂ : SOBoundedFormula L α β Γ).RealizeH D v V xs
      ↔ t₁.realize (Sum.elim v (fun (u : BVar Γ .ind) ↦ xs u)) =
        t₂.realize (Sum.elim v (fun (u : BVar Γ .ind) ↦ xs u)) := Iff.rfl
/-- Satisfaction of `rel`. -/ @[simp, grind =] theorem realizeH_rel {k : ℕ} (R : L.Relations k)
    (ts : Fin k → L.Term (α ⊕ BVar Γ .ind)) : (rel R ts : SOBoundedFormula L α β Γ).RealizeH D v V
      xs ↔ Language.Structure.RelMap R
        (fun i ↦ (ts i).realize (Sum.elim v (fun (u : BVar Γ .ind) ↦ xs u))) := Iff.rfl
/-- Satisfaction of `predApp`. -/ @[simp, grind =] theorem realizeH_predApp (k : ℕ)
    (X : β k ⊕ BVar Γ (.rel k)) (ts : Fin k → L.Term (α ⊕ BVar Γ .ind)) :
    (predApp k X ts : SOBoundedFormula L α β Γ).RealizeH D v V xs ↔
      (fun i ↦ (ts i).realize (Sum.elim v (fun (u : BVar Γ .ind) ↦ xs u))) ∈
        Sum.elim (V k) (fun (u : BVar Γ (.rel k)) ↦ xs u) X := Iff.rfl
/-- Satisfaction of `imp`. -/ @[simp, grind =] theorem realizeH_imp :
    (φ.imp ψ).RealizeH D v V xs ↔ (φ.RealizeH D v V xs → ψ.RealizeH D v V xs) := Iff.rfl
/-- Satisfaction of `all₁`. -/ @[simp, grind =] theorem realize_all₁
    (θ : SOBoundedFormula L α β (.ind :: Γ)) : θ.all₁.RealizeH D v V xs ↔
      ∀ x : M, θ.RealizeH D v V (BVar.cons (M := FullSortCarrier M) (s₀ := .ind) x xs) := Iff.rfl
/-- Satisfaction of `all₂`. -/ @[simp, grind =] theorem realize_all₂ (k : ℕ)
    (θ : SOBoundedFormula L α β (.rel k :: Γ)) : (all₂ k θ).RealizeH D v V xs ↔
      ∀ R ∈ D k, θ.RealizeH D v V (BVar.cons (M := FullSortCarrier M) (s₀ := .rel k) R xs) :=
  Iff.rfl
/-- Satisfaction of `not`. -/ @[simp, grind =] theorem realizeH_not :
    φ.not.RealizeH D v V xs ↔ ¬ φ.RealizeH D v V xs := Iff.rfl
/-- Satisfaction of `top`. -/ @[simp, grind =] theorem realizeH_top :
    (top : SOBoundedFormula L α β Γ).RealizeH D v V xs ↔ True := by simp [top, not]
/-- Satisfaction of `and`. -/ @[simp, grind =] theorem realizeH_and :
    (φ.and ψ).RealizeH D v V xs ↔ φ.RealizeH D v V xs ∧ ψ.RealizeH D v V xs := by simp [and]
/-- Satisfaction of `or`. -/ @[simp, grind =] theorem realizeH_or :
    (φ.or ψ).RealizeH D v V xs ↔ φ.RealizeH D v V xs ∨ ψ.RealizeH D v V xs := by simp [or]; tauto
/-- Satisfaction of `iff`. -/ @[simp, grind =] theorem realizeH_iff :
    (φ.iff ψ).RealizeH D v V xs ↔ (φ.RealizeH D v V xs ↔ ψ.RealizeH D v V xs) := by
  simp [iff, iff_iff_implies_and_implies]
/-- Satisfaction of `ex₁`. -/ @[simp, grind =] theorem realize_ex₁
    (θ : SOBoundedFormula L α β (.ind :: Γ)) : θ.ex₁.RealizeH D v V xs ↔
      ∃ x : M, θ.RealizeH D v V (BVar.cons (M := FullSortCarrier M) (s₀ := .ind) x xs) := by
  simp [ex₁]
/-- Satisfaction of `ex₂`. -/ @[simp, grind =] theorem realize_ex₂ (k : ℕ)
    (θ : SOBoundedFormula L α β (.rel k :: Γ)) : (ex₂ k θ).RealizeH D v V xs ↔
      ∃ R ∈ D k, θ.RealizeH D v V (BVar.cons (M := FullSortCarrier M) (s₀ := .rel k) R xs) := by
  simp [ex₂]
end SOBoundedFormula
/-- Valuation on `List.replicate k SOSort.ind` built from a `k`-tuple `t : Fin k → M`. -/
@[expose] def bvarOfFinInd {M : Type w} : ∀ {k : ℕ}, (Fin k → M) →
    ∀ (s : SOSort), BVar (List.replicate k SOSort.ind) s → SOBoundedFormula.FullSortCarrier M s
  | 0, _, _, u => nomatch u | _ + 1, t, _, .zero => t 0
  | _ + 1, t, _, .succ u => bvarOfFinInd (Fin.tail t) _ u
/-- A full second-order `L`-structure on `M`, with `k`-ary quantifiers over `Set (Fin k → M)`. -/
structure FullSOStructure (L : Language.{u, v}) (M : Type w) : Type (max u v w) where
  /-- Underlying first-order `L`-structure on `M`. -/ toStructure : L.Structure M
/-- Full second-order satisfaction of a sentence `Φ : SOSentence L`. -/
@[expose] def FullSOStructure.ModelsSentence {L : Language.{u, v}} {M : Type w}
    (S : FullSOStructure L M) (Φ : SOSentence L) : Prop :=
  @SOBoundedFormula.RealizeH L Empty (fun _ ↦ Empty) M S.toStructure
    (fun _ ↦ Set.univ) [] Φ Empty.elim (fun _ ↦ Empty.elim) BVar.elimNil
/-- Full second-order satisfaction of a theory `T`. -/ @[expose] def FullSOStructure.ModelsTheory
    {L : Language.{u, v}} {M : Type w} (S : FullSOStructure L M) (T : SOTheory L) : Prop :=
  ∀ Φ ∈ T, S.ModelsSentence Φ
/-- Unfolding of `FullSOStructure.ModelsTheory`. -/
theorem FullSOStructure.modelsTheory_iff {L : Language.{u, v}} {M : Type w}
    (S : FullSOStructure L M) (T : SOTheory L) :
    S.ModelsTheory T ↔ ∀ Φ ∈ T, S.ModelsSentence Φ := Iff.rfl
private def relTermOf {sig : PaperLib.RelModelTheory.RelSignature.{u}} {α : Type z₁} {n : ℕ} {Γ}
    (v : Fin n → BVar Γ SOSort.ind) : Empty ⊕ (α ⊕ Fin n) →
      (PaperLib.RelLanguage.relLanguageWithConst sig Empty).Term (α ⊕ BVar Γ SOSort.ind)
  | .inl e => e.elim | .inr (.inl a) => .var (.inl a) | .inr (.inr i) => .var (.inr (v i))
private def relSOToSOBoundedFormula {sig : PaperLib.RelModelTheory.RelSignature.{u}} {α : Type z₁} :
    ∀ {n : ℕ} {sig' : PaperLib.RelModelTheory.RelSignature.{u}} {Γ : List SOSort},
      (Fin n → BVar Γ SOSort.ind) → (f : sig'.Pred → sig.Pred ⊕ Σ k, BVar Γ (SOSort.rel k)) →
      (∀ P, Sum.casesOn (f P) (fun Q ↦ sig.arity Q = sig'.arity P) (fun p ↦ p.1 = sig'.arity P)) →
      RelModelTheory.SO.BoundedFormula Empty α sig' n →
      SOBoundedFormula (PaperLib.RelLanguage.relLanguageWithConst sig Empty) α (fun _ ↦ Empty) Γ
  | _, _, _, _, _, _, .falsum => .falsum | _, _, _, _, _, _, .top _ => .top
  | _, _, _, v, _, _, .equal t₁ t₂ => .equal (relTermOf v t₁) (relTermOf v t₂)
  | _, _, _, v, f, hf, .rel P ts => match hP : f P with
      | .inl Q => .rel (k := sig.arity Q) (Sum.inl (PaperLib.RelLanguage.RelSym.pred Q))
          (fun i ↦ relTermOf v (ts (Fin.cast (by simpa [hP] using hf P) i)))
      | .inr ⟨k, u⟩ => .predApp k (.inr u)
          (fun i ↦ relTermOf v (ts (Fin.cast (by simpa [hP] using hf P) i)))
  | _, _, _, v, f, hf, .imp φ₁ φ₂ =>
      (relSOToSOBoundedFormula v f hf φ₁).imp (relSOToSOBoundedFormula v f hf φ₂)
  | _, _, _, v, f, hf, .all φ => (relSOToSOBoundedFormula (Fin.snoc (fun i ↦ .succ (v i)) .zero)
      (fun P ↦ Sum.map id (fun ⟨k, u⟩ ↦ ⟨k, .succ u⟩) (f P))
      (fun P ↦ by cases hP : f P <;> simpa [hP] using hf P) φ).all₁
  | _, _, Γ, v, f, hf, .allRel r φ =>
      .all₂ r (relSOToSOBoundedFormula (Γ := SOSort.rel r :: Γ) (fun i ↦ .succ (v i))
        (Sum.elim (fun P ↦ Sum.map id (fun ⟨k, u⟩ ↦ ⟨k, .succ u⟩) (f P)) (fun _ ↦ .inr ⟨r, .zero⟩))
        (fun P ↦ by cases P with
          | inr _ => rfl | inl P₀ => cases hP : f P₀ <;> simpa [hP] using hf P₀) φ)
/-- Bridge embedding `RelModelTheory.SO.Sentence sig Empty` into `SOSentence`. -/
def relSOSentenceToSO {sig : PaperLib.RelModelTheory.RelSignature.{u}}
    (Φ : RelModelTheory.SO.Sentence sig Empty) :
    SOSentence (PaperLib.RelLanguage.relLanguageWithConst sig Empty) :=
  relSOToSOBoundedFormula (Γ := []) Fin.elim0 (fun P ↦ .inl P) (fun _ ↦ rfl) Φ
/-- A **Henkin (general) second-order `L`-structure** on `M` with admissible predicate domains
`relDom k ⊆ Set (Fin k → M)` satisfying the **Full Parametric Comprehension Schema**. -/
@[ext] structure HenkinSecondOrderStructure (L : FirstOrder.Language.{u, v}) (M : Type w) :
    Type (max u v w) where
  /-- Underlying first-order `L`-structure on `M`. -/ toStructure : L.Structure M
  /-- Admissible `k`-ary relation domains `D_k ⊆ 𝒫(M^k)`. -/
  relDom : (k : ℕ) → Set (Set (Fin k → M))
  /-- Full Parametric Comprehension Schema for all second-order formulas with parameters. -/
  comprehension : ∀ (k : ℕ) (Γ : List SOSort)
      (φ : SOBoundedFormula L Empty (fun _ ↦ Empty) (List.replicate k SOSort.ind ++ Γ))
      (ps : ∀ s : SOSort, BVar Γ s → SOBoundedFormula.FullSortCarrier M s),
      (∀ (m : ℕ) (u : BVar Γ (SOSort.rel m)), ps (SOSort.rel m) u ∈ relDom m) →
      { t : Fin k → M | @SOBoundedFormula.RealizeH L Empty (fun _ ↦ Empty) M toStructure relDom _ φ
          Empty.elim (fun _ ↦ Empty.elim)
          (fun ⦃s⦄ u ↦ BVar.appendVals (bvarOfFinInd t) ps s u) } ∈ relDom k
section HenkinAPI
variable {L : Language.{u, v}} {M : Type w} (H : HenkinSecondOrderStructure L M)
  (S : FullSOStructure L M) (Φ : SOSentence L) (T : SOTheory L)
/-- Henkin sentence satisfaction. -/ @[expose] def HenkinSecondOrderStructure.ModelsSentence :
    Prop := @SOBoundedFormula.RealizeH L Empty (fun _ ↦ Empty) M H.toStructure H.relDom [] Φ
      Empty.elim (fun _ ↦ Empty.elim) BVar.elimNil
/-- Henkin satisfaction of a theory `T`. -/ @[expose] def HenkinSecondOrderStructure.ModelsTheory :
    Prop := ∀ Ψ ∈ T, H.ModelsSentence Ψ
/-- Unfolding of `HenkinSecondOrderStructure.ModelsTheory`. -/
theorem HenkinSecondOrderStructure.modelsTheory_iff :
    H.ModelsTheory T ↔ ∀ Ψ ∈ T, H.ModelsSentence Ψ :=
  Iff.rfl
/-- Full structure viewed as a Henkin structure (`relDom k = univ`). -/ @[expose] def
    HenkinSecondOrderStructure.ofFull : HenkinSecondOrderStructure L M :=
  ⟨S.toStructure, fun _ ↦ Set.univ, fun _ _ _ _ _ ↦ Set.mem_univ _⟩
/-- Coercion from full to Henkin preserves sentence satisfaction. -/ @[simp, grind =] theorem
    fullSOStructure_toHenkin :
    (HenkinSecondOrderStructure.ofFull S).ModelsSentence Φ ↔ S.ModelsSentence Φ := Iff.rfl
/-- Coercion from full to Henkin preserves theory satisfaction. -/ @[grind =] theorem
    fullSOStructure_toHenkin_theory :
    (HenkinSecondOrderStructure.ofFull S).ModelsTheory T ↔ S.ModelsTheory T := Iff.rfl
/-- Explicit comprehension specification lemma for a `HenkinSecondOrderStructure`. -/
theorem henkin_comprehension_spec (k : ℕ) (Γ : List SOSort)
    (φ : SOBoundedFormula L Empty (fun _ ↦ Empty) (List.replicate k SOSort.ind ++ Γ))
    (ps : ∀ s : SOSort, BVar Γ s → SOBoundedFormula.FullSortCarrier M s)
    (hps : ∀ (m : ℕ) (u : BVar Γ (SOSort.rel m)), ps (SOSort.rel m) u ∈ H.relDom m) :
    ∃ R ∈ H.relDom k, ∀ t : Fin k → M,
      t ∈ R ↔ @SOBoundedFormula.RealizeH L Empty (fun _ ↦ Empty) M H.toStructure H.relDom _ φ
        Empty.elim (fun _ ↦ Empty.elim) (fun ⦃s⦄ u ↦ BVar.appendVals (bvarOfFinInd t) ps s u) :=
  ⟨_, H.comprehension k Γ φ ps hps, fun _ ↦ Iff.rfl⟩
/-- **Second-Order Axiom of Choice** for a Henkin structure `H`. -/
def HasSecondOrderChoice : Prop :=
  ∀ (k : ℕ) (R : Set (Fin (k + 1) → M)), R ∈ H.relDom (k + 1) →
    (∀ x : Fin k → M, ∃ y : M, Fin.snoc x y ∈ R) →
    ∃ F ∈ H.relDom (k + 1), F ⊆ R ∧ ∀ x : Fin k → M, ∃! y : M, Fin.snoc x y ∈ F
/-- Every full second-order structure satisfies the Second-Order Axiom of Choice. -/
theorem fullSOStructure_hasSecondOrderChoice :
    HasSecondOrderChoice (HenkinSecondOrderStructure.ofFull S) := fun k R _ htot ↦ by
  classical
  let f (x : Fin k → M) := Classical.choose (htot x)
  exact ⟨{ t | t (Fin.last k) = f (Fin.init t) }, Set.mem_univ _,
    fun t ht ↦ by rw [← Fin.snoc_init_self t, ht]; exact Classical.choose_spec (htot _),
    fun x ↦ ⟨f x, by simp [Fin.snoc_last, Fin.init_snoc],
      fun y hy ↦ by simpa [Fin.snoc_last, Fin.init_snoc] using hy⟩⟩
end HenkinAPI
/-! ### 2. Second-Order Peano Arithmetic (`PA₂`) and Dedekind Categoricity -/
/-- First-order signature `{0, S}` of second-order Peano arithmetic. -/
@[expose] def peanoSOLang : FirstOrder.Language.{0, 0} :=
  ⟨fun | 0 => Unit | 1 => Unit | _ + 2 => Empty, fun _ ↦ Empty⟩
/-- Interpretation of `0` in a `peanoSOLang`-structure `M`. -/
@[expose] def peanoZero (M : Type w) [peanoSOLang.Structure M] : M :=
  FirstOrder.Language.Structure.funMap (L := peanoSOLang) (n := 0) () Fin.elim0
/-- Interpretation of `S` in a `peanoSOLang`-structure `M`. -/
@[expose] def peanoSucc (M : Type w) [peanoSOLang.Structure M] (x : M) : M :=
  FirstOrder.Language.Structure.funMap (L := peanoSOLang) (n := 1) () ![x]
/-- Standard numeral `S^n(0)` in any `peanoSOLang`-structure `M`. -/
@[expose] def peanoNumeral (M : Type w) [peanoSOLang.Structure M] : ℕ → M
  | 0 => peanoZero M | n + 1 => peanoSucc M (peanoNumeral M n)
/-- Canonical `peanoSOLang`-structure on `ℕ` with `0` and `Nat.succ`. -/
@[instance_reducible] def natPeanoStructure : peanoSOLang.Structure ℕ :=
  ⟨fun {n} f x ↦ match n, f with | 0, () => 0 | 1, () => Nat.succ (x 0) | _ + 2, f => f.elim,
   fun {_} r _ ↦ r.elim⟩
private abbrev pZero {Γ} : peanoSOLang.Term (Empty ⊕ BVar Γ SOSort.ind) := .func (l :=
    0) () Fin.elim0
private abbrev pSucc {Γ} (t : peanoSOLang.Term (Empty ⊕ BVar Γ SOSort.ind)) :=
  FirstOrder.Language.Term.func (l := 1) () ![t]
/-- Axiom `∀₁ x, S(x) ≠ 0` of `PA₂`. -/
def pa2ZeroNotSucc : SOSentence peanoSOLang :=
    .all₁ (.not (.equal (pSucc (.var (.inr .zero))) pZero))
/-- Axiom `∀₁ x, ∀₁ y, S(x) = S(y) → x = y` of `PA₂`. -/
def pa2SuccInj : SOSentence peanoSOLang :=
  .all₁ (.all₁ (.imp (.equal (pSucc (.var (.inr (.succ .zero)))) (pSucc (.var (.inr .zero))))
    (.equal (.var (.inr (.succ .zero))) (.var (.inr .zero)))))
/-- Single second-order induction axiom of `PA₂`. -/
def pa2Induction : SOSentence peanoSOLang :=
  .all₂ 1 (.imp (.predApp 1 (.inr .zero) ![pZero]) (.imp
    (.all₁ (.imp (.predApp 1 (.inr (.succ .zero)) ![.var (.inr .zero)])
      (.predApp 1 (.inr (.succ .zero)) ![pSucc (.var (.inr .zero))])))
    (.all₁ (.predApp 1 (.inr (.succ .zero)) ![.var (.inr .zero)]))))
/-- The three-axiom second-order Peano arithmetic theory `PA₂`. -/
def pa2Theory : SOTheory peanoSOLang := {pa2ZeroNotSucc, pa2SuccInj, pa2Induction}
private lemma realize_pZero {M : Type w} [peanoSOLang.Structure M] {Γ}
    (v : Empty ⊕ BVar Γ SOSort.ind → M) : pZero.realize v = peanoZero M :=
  congrArg (FirstOrder.Language.Structure.funMap (L := peanoSOLang) (n := 0) ())
    (funext fun i ↦ i.elim0)
private lemma realize_pSucc {M : Type w} [peanoSOLang.Structure M] {Γ}
    (v : Empty ⊕ BVar Γ SOSort.ind → M) (t : peanoSOLang.Term (Empty ⊕ BVar Γ SOSort.ind)) :
    (pSucc t).realize v = peanoSucc M (t.realize v) :=
  congrArg (FirstOrder.Language.Structure.funMap (L := peanoSOLang) (n := 1) ())
    (funext fun i ↦ by fin_cases i; rfl)
private lemma realize_sing {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M] {Γ}
    (t : L.Term (Empty ⊕ BVar Γ SOSort.ind)) (v : Empty ⊕ BVar Γ SOSort.ind → M) :
    (fun i : Fin 1 ↦ (![t] i).realize v) = ![t.realize v] := funext fun i ↦ by fin_cases i; rfl
/-- Exact semantic characterization of Henkin models of `PA₂`. -/
theorem modelsHenkin_pa2Theory_iff {M : Type w} (H : HenkinSecondOrderStructure peanoSOLang M) :
    H.ModelsTheory pa2Theory ↔
      (∀ x : M, @peanoSucc M H.toStructure x ≠ @peanoZero M H.toStructure) ∧
      Function.Injective (@peanoSucc M H.toStructure) ∧
      (∀ P ∈ H.relDom 1, ![@peanoZero M H.toStructure] ∈ P →
        (∀ x : M, ![x] ∈ P → ![@peanoSucc M H.toStructure x] ∈ P) → ∀ x : M, ![x] ∈ P) := by
  let _ : peanoSOLang.Structure M := H.toStructure
  simp only [HenkinSecondOrderStructure.modelsTheory_iff, pa2Theory, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, HenkinSecondOrderStructure.ModelsSentence,
    pa2ZeroNotSucc, pa2SuccInj, pa2Induction, SOBoundedFormula.realize_all₁,
    SOBoundedFormula.realize_all₂, SOBoundedFormula.realizeH_not, SOBoundedFormula.realizeH_imp,
    SOBoundedFormula.realizeH_equal, SOBoundedFormula.realizeH_predApp, realize_sing,
    realize_pSucc, realize_pZero]; rfl
/-- Exact semantic characterization of full second-order models of `PA₂`. -/
theorem modelsFull_pa2Theory_iff {M : Type w} (S : FullSOStructure peanoSOLang M) :
    S.ModelsTheory pa2Theory ↔
      (∀ x : M, @peanoSucc M S.toStructure x ≠ @peanoZero M S.toStructure) ∧
      Function.Injective (@peanoSucc M S.toStructure) ∧
      (∀ P : Set M, @peanoZero M S.toStructure ∈ P →
        (∀ x : M, x ∈ P → @peanoSucc M S.toStructure x ∈ P) → ∀ x : M, x ∈ P) := by
  rw [← fullSOStructure_toHenkin_theory, modelsHenkin_pa2Theory_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h P h0 hs ↦ h { t | t 0 ∈ P } (Set.mem_univ _) h0 hs,
     fun h P _ h0 hs x ↦ h { x | ![x] ∈ P } h0 hs x⟩
/-- Any Henkin model of `PA₂` satisfies induction for every admissible subset `P : Set M`. -/
theorem henkin_pa2_induction {M : Type w} (H : HenkinSecondOrderStructure peanoSOLang M)
    (hPA : H.ModelsTheory pa2Theory) (P : Set M)
    (hP : { t : Fin 1 → M | t 0 ∈ P } ∈ H.relDom 1) (h0 : @peanoZero M H.toStructure ∈ P)
    (hs : ∀ x : M, x ∈ P → @peanoSucc M H.toStructure x ∈ P) : ∀ x : M, x ∈ P :=
  ((modelsHenkin_pa2Theory_iff H).mp hPA).2.2 { t | t 0 ∈ P } hP h0 hs
/-- Every full second-order model of `PA₂` is uniquely isomorphic to `(ℕ, 0, Nat.succ)`. -/
theorem fullPeanoSecondOrder_unique_iso_nat {M : Type w} (S : FullSOStructure peanoSOLang M)
    (hPA : S.ModelsTheory pa2Theory) :
    ∃! e : ℕ ≃ M, e 0 = @peanoZero M S.toStructure ∧
      ∀ n : ℕ, e (n + 1) = @peanoSucc M S.toStructure (e n) := by
  let _ : peanoSOLang.Structure M := S.toStructure
  obtain ⟨hzero, hinj, hind⟩ := (modelsFull_pa2Theory_iff S).mp hPA
  have hsurj : Function.Surjective (peanoNumeral M) := fun x ↦
    hind (Set.range (peanoNumeral M)) ⟨0, rfl⟩ (fun _ ⟨n, hn⟩ ↦ ⟨n + 1, hn ▸ rfl⟩) x
  have hnum_inj : Function.Injective (peanoNumeral M) := fun m ↦ by
    induction m with
    | zero => rintro (_ | _) h; exacts [rfl, absurd h.symm (hzero _)]
    | succ _ ih => rintro (_ | _) h; exacts [absurd h (hzero _), congrArg Nat.succ (ih (hinj h))]
  refine ⟨Equiv.ofBijective (peanoNumeral M) ⟨hnum_inj, hsurj⟩, ⟨rfl, fun _ ↦ rfl⟩,
    fun e ⟨he0, hes⟩ ↦ Equiv.ext fun n ↦ ?_⟩
  induction n with | zero => exact he0 | succ k ih => rw [hes k, ih]; rfl
/-- **Dedekind's Second-Order Categoricity Theorem**: any two full models of `PA₂` are uniquely
isomorphic as `(0, S)`-structures. -/
theorem fullPeanoSecondOrder_categorical_iso {M₁ : Type w₁} {M₂ : Type w₂}
    (S₁ : FullSOStructure peanoSOLang M₁) (S₂ : FullSOStructure peanoSOLang M₂)
    (h₁ : S₁.ModelsTheory pa2Theory) (h₂ : S₂.ModelsTheory pa2Theory) :
    ∃! f : M₁ ≃ M₂, f (@peanoZero M₁ S₁.toStructure) = @peanoZero M₂ S₂.toStructure ∧
      ∀ x : M₁, f (@peanoSucc M₁ S₁.toStructure x) = @peanoSucc M₂ S₂.toStructure (f x) := by
  let _ : peanoSOLang.Structure M₁ := S₁.toStructure
  let _ : peanoSOLang.Structure M₂ := S₂.toStructure
  obtain ⟨e₁, ⟨he₁0, he₁s⟩, _⟩ := fullPeanoSecondOrder_unique_iso_nat S₁ h₁
  obtain ⟨e₂, ⟨he₂0, he₂s⟩, he₂u⟩ := fullPeanoSecondOrder_unique_iso_nat S₂ h₂
  refine ⟨e₁.symm.trans e₂, ⟨by simp [← he₁0, he₂0], fun x ↦ ?_⟩, fun f ⟨hf0, hfs⟩ ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := e₁.surjective x; simp [← he₁s n, he₂s n]
  · have hc := he₂u (e₁.trans f) ⟨by simp [he₁0, hf0], fun n ↦ by simp [he₁s n, hfs]⟩
    ext x; simpa using Equiv.congr_fun hc (e₁.symm x)
/-- `(ℕ, 0, Nat.succ)` is a full second-order model of `PA₂`. -/
theorem nat_fullPA2_witness :
    (⟨natPeanoStructure⟩ : FullSOStructure peanoSOLang ℕ).ModelsTheory pa2Theory :=
  (modelsFull_pa2Theory_iff _).mpr ⟨Nat.succ_ne_zero, fun _ _ ↦ Nat.succ.inj, fun _ ↦ Nat.rec⟩
/-! ### 3. Second-Order Real Continuum (`RCOF₂`) and Categoricity of `ℝ` -/
/-- First-order signature `{0, 1, +, *, ≤}` of ordered fields for `RCOF₂`. -/
@[expose] def orderedFieldSOLang : Language.{0, 0} :=
  ⟨fun | 0 => Fin 2 | 2 => Fin 2 | _ => Empty, fun | 2 => Unit | _ => Empty⟩
/-- Interpretation of `0` in an `orderedFieldSOLang`-structure `F`. -/
@[expose] def ofZero (F : Type w) [orderedFieldSOLang.Structure F] : F :=
  FirstOrder.Language.Structure.funMap (L := orderedFieldSOLang) (n := 0) (0 : Fin 2) Fin.elim0
/-- Interpretation of `1` in an `orderedFieldSOLang`-structure `F`. -/
@[expose] def ofOne (F : Type w) [orderedFieldSOLang.Structure F] : F :=
  FirstOrder.Language.Structure.funMap (L := orderedFieldSOLang) (n := 0) (1 : Fin 2) Fin.elim0
/-- Interpretation of `+` in an `orderedFieldSOLang`-structure `F`. -/
@[expose] def ofAdd (F : Type w) [orderedFieldSOLang.Structure F] (x y : F) : F :=
  FirstOrder.Language.Structure.funMap (L := orderedFieldSOLang) (n := 2) (0 : Fin 2) ![x, y]
/-- Interpretation of `*` in an `orderedFieldSOLang`-structure `F`. -/
@[expose] def ofMul (F : Type w) [orderedFieldSOLang.Structure F] (x y : F) : F :=
  FirstOrder.Language.Structure.funMap (L := orderedFieldSOLang) (n := 2) (1 : Fin 2) ![x, y]
/-- Interpretation of `≤` in an `orderedFieldSOLang`-structure `F`. -/
@[expose] def ofLe (F : Type w) [orderedFieldSOLang.Structure F] (x y : F) : Prop :=
  FirstOrder.Language.Structure.RelMap (L := orderedFieldSOLang) (n := 2) () ![x, y]
/-- Canonical `orderedFieldSOLang`-structure on any linearly ordered field `F`. -/
@[instance_reducible] def orderedFieldStructureOfField (F : Type w) [Field F] [LinearOrder F] :
    orderedFieldSOLang.Structure F :=
  ⟨fun {n} f x ↦ match n, f with
    | 0, ⟨0, _⟩ => 0 | 0, ⟨1, _⟩ => 1 | 2, ⟨0, _⟩ => x 0 + x 1 | 2, ⟨1, _⟩ => x 0 * x 1
    | 1, f => f.elim | _ + 3, f => f.elim,
   fun {n} r x ↦ match n, r with
    | 2, () => x 0 ≤ x 1 | 0, r => r.elim | 1, r => r.elim | _ + 3, r => r.elim⟩
private abbrev ofT (Γ) := orderedFieldSOLang.Term (Empty ⊕ BVar Γ SOSort.ind)
private abbrev of0 {Γ} : ofT Γ := .func (l := 0) (0 : Fin 2) Fin.elim0
private abbrev of1 {Γ} : ofT Γ := .func (l := 0) (1 : Fin 2) Fin.elim0
private abbrev ofA {Γ} (t₁ t₂ : ofT Γ) : ofT Γ := .func (l := 2) (0 : Fin 2) ![t₁, t₂]
private abbrev ofM {Γ} (t₁ t₂ : ofT Γ) : ofT Γ := .func (l := 2) (1 : Fin 2) ![t₁, t₂]
private abbrev ofL {Γ} (t₁ t₂ : ofT Γ) :
    SOBoundedFormula orderedFieldSOLang Empty (fun _ ↦ Empty) Γ := .rel (k := 2) () ![t₁, t₂]
private abbrev v0 {Γ} : ofT (SOSort.ind :: Γ) := .var (.inr .zero)
private abbrev v1 {Γ s} : ofT (s :: SOSort.ind :: Γ) := .var (.inr (.succ .zero))
private abbrev v2 {Γ s₁ s₂} : ofT (s₁ :: s₂ :: SOSort.ind :: Γ) := .var (.inr (.succ (.succ .zero)))
/-- First-order axioms of a linearly ordered field in `orderedFieldSOLang`. -/
def orderedFieldAxioms : SOTheory orderedFieldSOLang :=
  { .all₁ (.all₁ (.all₁ (.equal (ofA (ofA v2 v1) v0) (ofA v2 (ofA v1 v0))))),
    .all₁ (.all₁ (.equal (ofA v1 v0) (ofA v0 v1))),
    .all₁ (.equal (ofA of0 v0) v0), .all₁ (.ex₁ (.equal (ofA v1 v0) of0)),
    .all₁ (.all₁ (.all₁ (.equal (ofM (ofM v2 v1) v0) (ofM v2 (ofM v1 v0))))),
    .all₁ (.all₁ (.equal (ofM v1 v0) (ofM v0 v1))), .all₁ (.equal (ofM of1 v0) v0),
    .all₁ (.all₁ (.all₁ (.equal (ofM v2 (ofA v1 v0)) (ofA (ofM v2 v1) (ofM v2 v0))))),
    .not (.equal of0 of1), .all₁ (.imp (.not (.equal v0 of0)) (.ex₁ (.equal (ofM v1 v0) of1))),
    .all₁ (ofL v0 v0), .all₁ (.all₁ (.imp (.and (ofL v1 v0) (ofL v0 v1)) (.equal v1 v0))),
    .all₁ (.all₁ (.all₁ (.imp (.and (ofL v2 v1) (ofL v1 v0)) (ofL v2 v0)))),
    .all₁ (.all₁ (.or (ofL v1 v0) (ofL v0 v1))),
    .all₁ (.all₁ (.all₁ (.imp (ofL v2 v1) (ofL (ofA v2 v0) (ofA v1 v0))))),
    .all₁ (.all₁ (.imp (.and (ofL of0 v1) (ofL of0 v0)) (ofL of0 (ofM v1 v0)))) }
/-- Second-order Dedekind completeness axiom of `RCOF₂`. -/
def rcof2DedekindComplete : SOSentence orderedFieldSOLang :=
  .all₂ 1 (.imp (.ex₁ (.predApp 1 (.inr (.succ .zero)) ![v0])) (.imp
    (.ex₁ (.all₁ (.imp (.predApp 1 (.inr (.succ (.succ .zero))) ![v0]) (ofL v0 v1))))
    (.ex₁ (.and (.all₁ (.imp (.predApp 1 (.inr (.succ (.succ .zero))) ![v0]) (ofL v0 v1)))
      (.all₁ (.imp (.all₁ (.imp (.predApp 1 (.inr (.succ (.succ (.succ .zero)))) ![v0])
        (ofL v0 v1))) (ofL v1 v0)))))))
/-- Second-order theory `RCOF₂` of Dedekind-complete ordered fields. -/
def rcof2Theory : SOTheory orderedFieldSOLang := insert rcof2DedekindComplete orderedFieldAxioms
private lemma realize_of0 {F : Type w} [orderedFieldSOLang.Structure F] {Γ}
    (v : Empty ⊕ BVar Γ SOSort.ind → F) : of0.realize v = ofZero F :=
  congrArg (Language.Structure.funMap (L := orderedFieldSOLang) (n := 0) (0 : Fin 2))
    (funext fun i ↦ i.elim0)
private lemma realize_of1 {F : Type w} [orderedFieldSOLang.Structure F] {Γ}
    (v : Empty ⊕ BVar Γ SOSort.ind → F) : of1.realize v = ofOne F :=
  congrArg (Language.Structure.funMap (L := orderedFieldSOLang) (n := 0) (1 : Fin 2))
    (funext fun i ↦ i.elim0)
private lemma realize_ofA {F : Type w} [orderedFieldSOLang.Structure F] {Γ}
    (v : Empty ⊕ BVar Γ SOSort.ind → F) (t₁ t₂ : ofT Γ) :
    (ofA t₁ t₂).realize v = ofAdd F (t₁.realize v) (t₂.realize v) :=
  congrArg (Language.Structure.funMap (L := orderedFieldSOLang) (n := 2) (0 : Fin 2))
    (funext fun i ↦ by fin_cases i <;> rfl)
private lemma realize_ofM {F : Type w} [orderedFieldSOLang.Structure F] {Γ}
    (v : Empty ⊕ BVar Γ SOSort.ind → F) (t₁ t₂ : ofT Γ) :
    (ofM t₁ t₂).realize v = ofMul F (t₁.realize v) (t₂.realize v) :=
  congrArg (Language.Structure.funMap (L := orderedFieldSOLang) (n := 2) (1 : Fin 2))
    (funext fun i ↦ by fin_cases i <;> rfl)
private lemma realizeH_ofL {F : Type w} [orderedFieldSOLang.Structure F] {Γ}
    (D : ∀ k, Set (Set (Fin k → F))) (v : Empty → F) (V : ∀ k, Empty → Set (Fin k → F))
    (xs : ∀ ⦃s⦄, BVar Γ s → SOBoundedFormula.FullSortCarrier F s) (t₁ t₂ : ofT Γ) :
    (ofL t₁ t₂).RealizeH D v V xs ↔
      ofLe F (t₁.realize (Sum.elim v (fun (u : BVar Γ .ind) ↦ xs u)))
        (t₂.realize (Sum.elim v (fun (u : BVar Γ .ind) ↦ xs u))) :=
  iff_of_eq <| congrArg (Language.Structure.RelMap (L := orderedFieldSOLang) (n := 2) ())
    (funext fun i ↦ by fin_cases i <;> rfl)
private lemma modelsFull_orderedFieldAxioms_iff {F : Type w}
    (S : FullSOStructure orderedFieldSOLang F) :
    S.ModelsTheory orderedFieldAxioms ↔ let _ := S.toStructure
      (∀ x y z : F, ofAdd F (ofAdd F x y) z = ofAdd F x (ofAdd F y z)) ∧
      (∀ x y : F, ofAdd F x y = ofAdd F y x) ∧ (∀ x : F, ofAdd F (ofZero F) x = x) ∧
      (∀ x : F, ∃ y : F, ofAdd F x y = ofZero F) ∧
      (∀ x y z : F, ofMul F (ofMul F x y) z = ofMul F x (ofMul F y z)) ∧
      (∀ x y : F, ofMul F x y = ofMul F y x) ∧ (∀ x : F, ofMul F (ofOne F) x = x) ∧
      (∀ x y z : F, ofMul F x (ofAdd F y z) = ofAdd F (ofMul F x y) (ofMul F x z)) ∧
      ofZero F ≠ ofOne F ∧ (∀ x : F, x ≠ ofZero F → ∃ y : F, ofMul F x y = ofOne F) ∧
      (∀ x : F, ofLe F x x) ∧ (∀ x y : F, ofLe F x y → ofLe F y x → x = y) ∧
      (∀ x y z : F, ofLe F x y → ofLe F y z → ofLe F x z) ∧
      (∀ x y : F, ofLe F x y ∨ ofLe F y x) ∧
      (∀ x y z : F, ofLe F x y → ofLe F (ofAdd F x z) (ofAdd F y z)) ∧
      (∀ x y : F, ofLe F (ofZero F) x → ofLe F (ofZero F) y →
        ofLe F (ofZero F) (ofMul F x y)) := by
  let _ : orderedFieldSOLang.Structure F := S.toStructure
  simp only [FullSOStructure.modelsTheory_iff, orderedFieldAxioms, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, FullSOStructure.ModelsSentence,
    SOBoundedFormula.realize_all₁, SOBoundedFormula.realize_ex₁, SOBoundedFormula.realizeH_imp,
    SOBoundedFormula.realizeH_not, SOBoundedFormula.realizeH_and, SOBoundedFormula.realizeH_or,
    SOBoundedFormula.realizeH_equal, realizeH_ofL, realize_ofA, realize_ofM, realize_of0,
    realize_of1, Language.Term.realize_var, Sum.elim_inr, BVar.cons_zero, BVar.cons_succ, and_imp]
/-- Any full model of `rcof2Theory` satisfies the sixteen first-order `orderedFieldAxioms`. -/
theorem models_orderedFieldAxioms_of_rcof2 {F : Type w} {S : FullSOStructure orderedFieldSOLang F}
    (h : S.ModelsTheory rcof2Theory) : S.ModelsTheory orderedFieldAxioms :=
  fun _ hΦ ↦ h _ (Set.mem_insert_of_mem _ hΦ)
/-- On any linearly ordered field `F`, full satisfaction of `RCOF₂` is equivalent to Dedekind
completeness (`∀ X : Set F, X.Nonempty → BddAbove X → ∃ s, IsLUB X s`). -/
theorem modelsFull_rcof2Theory_iff (F : Type w) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (⟨orderedFieldStructureOfField F⟩ : FullSOStructure _ F).ModelsTheory rcof2Theory ↔
      ∀ X : Set F, X.Nonempty → BddAbove X → ∃ s : F, IsLUB X s := by
  let _ : orderedFieldSOLang.Structure F := orderedFieldStructureOfField F
  have hax : (⟨orderedFieldStructureOfField F⟩ : FullSOStructure _ F).ModelsTheory
      orderedFieldAxioms :=
    (modelsFull_orderedFieldAxioms_iff _).mpr ⟨add_assoc, add_comm, zero_add,
      fun a ↦ ⟨-a, add_neg_cancel a⟩, mul_assoc, mul_comm, one_mul, mul_add, zero_ne_one,
      fun a ha ↦ ⟨a⁻¹, mul_inv_cancel₀ ha⟩, le_refl, fun _ _ ↦ le_antisymm,
      fun _ _ _ ↦ le_trans, le_total, fun _ _ _ h ↦ add_le_add h le_rfl, fun _ _ ↦ mul_nonneg⟩
  rw [rcof2Theory, FullSOStructure.modelsTheory_iff]
  simp only [Set.mem_insert_iff, forall_eq_or_imp, FullSOStructure.ModelsSentence,
    rcof2DedekindComplete, SOBoundedFormula.realize_all₂, Set.mem_univ, true_implies,
    SOBoundedFormula.realizeH_imp, SOBoundedFormula.realize_ex₁, SOBoundedFormula.realize_all₁,
    SOBoundedFormula.realizeH_and, SOBoundedFormula.realizeH_predApp, realizeH_ofL, realize_sing,
    Language.Term.realize_var, Sum.elim_inr, BVar.cons_zero, BVar.cons_succ]
  exact ⟨fun h X hne ⟨u, hu⟩ ↦ let ⟨s, h1, h2⟩ := h.1 { t | t 0 ∈ X } hne ⟨u, fun _ hx ↦ hu hx⟩
      ⟨s, h1, fun _ hy ↦ h2 _ hy⟩,
    fun h ↦ ⟨fun P hne ⟨u, hu⟩ ↦ let ⟨s, h1, h2⟩ := h { x | ![x] ∈ P } hne ⟨u, fun _ hx ↦ hu _ hx⟩
        ⟨s, fun _ hx ↦ h1 hx, fun _ hy ↦ h2 hy⟩, hax⟩⟩
open scoped Pointwise in
@[instance_reducible]
private noncomputable def conditionallyCompleteLinearOrderOfDedekind {F : Type w}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (hded : ∀ X : Set F, X.Nonempty → BddAbove X → ∃ s : F, IsLUB X s) :
    ConditionallyCompleteLinearOrder F := by
  classical
  let sSupFn (s : Set F) :=
    if h : s.Nonempty ∧ BddAbove s then Classical.choose (hded s h.1 h.2) else 0
  have hisLUB : ∀ s : Set F, s.Nonempty → BddAbove s → IsLUB s (sSupFn s) := fun s h1 h2 ↦ by
    simp only [sSupFn, dite_eq_left (And.intro h1 h2)]; exact Classical.choose_spec (hded s h1 h2)
  exact { (inferInstance : LinearOrder F), (inferInstance : Lattice F) with
    sSup := sSupFn, sInf := fun s ↦ -sSupFn (-s), isLUB_csSup := hisLUB
    isGLB_csInf := fun s h1 h2 ↦ by rw [← isLUB_neg', neg_neg]; exact hisLUB (-s) h1.neg h2.neg
    csSup_of_not_bddAbove := fun s hs ↦ by simp [sSupFn, hs]
    csInf_of_not_bddBelow := fun s hs ↦ by
      simp only [sSupFn, Set.neg_empty, Set.not_nonempty_empty, false_and, ↓reduceDIte,
        dite_eq_right (fun h : (-s).Nonempty ∧ BddAbove (-s) ↦ hs (bddAbove_neg.mp h.2)),
        neg_zero] }
/-- Induced `Field` structure on any full model `S` of `orderedFieldAxioms`. -/
@[instance_reducible] noncomputable def fullRCOF2Field {F : Type w}
    (S : FullSOStructure orderedFieldSOLang F) (h : S.ModelsTheory orderedFieldAxioms) :
    Field F :=
  let _ := S.toStructure; have hax := (modelsFull_orderedFieldAxioms_iff S).mp h
  let _ : Zero F := ⟨ofZero F⟩; let _ : One F := ⟨ofOne F⟩
  let _ : Add F := ⟨ofAdd F⟩; let _ : Mul F := ⟨ofMul F⟩
  let _ : Neg F := ⟨fun x ↦ Classical.choose (hax.2.2.2.1 x)⟩
  let _ : CommRing F := CommRing.ofMinimalAxioms hax.1 hax.2.2.1
    (fun x ↦ (hax.2.1 (-x) x).trans (Classical.choose_spec (hax.2.2.2.1 x)))
    hax.2.2.2.2.1 hax.2.2.2.2.2.1 hax.2.2.2.2.2.2.1 hax.2.2.2.2.2.2.2.1
  have _ : Nontrivial F := ⟨⟨0, 1, hax.2.2.2.2.2.2.2.2.1⟩⟩
  Field.ofIsUnitOrEqZero fun a ↦ by
    by_cases ha : a = 0
    · exact .inr ha
    · obtain ⟨b, hb⟩ := hax.2.2.2.2.2.2.2.2.2.1 a ha; have hab : a * b = 1 := hb
      exact .inl ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, rfl⟩
/-- Induced `LinearOrder` structure on any full model `S` of `orderedFieldAxioms`. -/
@[instance_reducible] noncomputable def fullRCOF2LinearOrder {F : Type w}
    (S : FullSOStructure orderedFieldSOLang F) (h : S.ModelsTheory orderedFieldAxioms) :
    LinearOrder F :=
  let _ := S.toStructure; have hax := (modelsFull_orderedFieldAxioms_iff S).mp h
  let _ : LE F := ⟨ofLe F⟩
  { le := ofLe F, le_refl := hax.2.2.2.2.2.2.2.2.2.2.1
    le_trans := @hax.2.2.2.2.2.2.2.2.2.2.2.2.1, le_antisymm := @hax.2.2.2.2.2.2.2.2.2.2.2.1
    le_total := hax.2.2.2.2.2.2.2.2.2.2.2.2.2.1, toDecidableLE := Classical.decRel (ofLe F) }
/-- Any full model `S` of `orderedFieldAxioms` is a strict ordered ring under its induced field
and linear order structures. -/
theorem fullRCOF2_isStrictOrderedRing {F : Type w}
    (S : FullSOStructure orderedFieldSOLang F) (h : S.ModelsTheory orderedFieldAxioms) :
    @IsStrictOrderedRing F (fullRCOF2Field S h).toSemiring
      (fullRCOF2LinearOrder S h).toPartialOrder := by
  let _ := S.toStructure; let _ := fullRCOF2Field S h; let _ := fullRCOF2LinearOrder S h
  have hax := (modelsFull_orderedFieldAxioms_iff S).mp h
  have _ : IsOrderedAddMonoid F :=
    { add_le_add_left := fun a b hab c ↦ hax.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b c hab }
  have _ : ZeroLEOneClass F := ⟨by
    by_contra h01
    have hneg : (0 : F) ≤ -1 := by simpa using add_le_add_right (le_of_not_ge h01) (-1)
    have hsq : (0 : F) ≤ (-1 : F) * (-1) := hax.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (-1) (-1) hneg hneg
    rw [neg_mul_neg, one_mul] at hsq; exact h01 hsq⟩
  have _ : IsOrderedRing F := IsOrderedRing.of_mul_nonneg hax.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact IsOrderedRing.toIsStrictOrderedRing F
private lemma fullRCOF2_dedekind {F : Type w} (S : FullSOStructure orderedFieldSOLang F)
    (h : S.ModelsTheory rcof2Theory) :
    let _ := fullRCOF2LinearOrder S (models_orderedFieldAxioms_of_rcof2 h)
    ∀ X : Set F, X.Nonempty → BddAbove X → ∃ s : F, IsLUB X s := by
  dsimp only; let _ := S.toStructure
  let _ := fullRCOF2LinearOrder S (models_orderedFieldAxioms_of_rcof2 h)
  intro X hne ⟨u, hu⟩; have hded := h rcof2DedekindComplete (Set.mem_insert _ _)
  simp only [FullSOStructure.ModelsSentence, rcof2DedekindComplete, SOBoundedFormula.realize_all₂,
    Set.mem_univ, true_implies, SOBoundedFormula.realizeH_imp, SOBoundedFormula.realize_ex₁,
    SOBoundedFormula.realize_all₁, SOBoundedFormula.realizeH_and, SOBoundedFormula.realizeH_predApp,
    realizeH_ofL, realize_sing, Language.Term.realize_var, Sum.elim_inr, BVar.cons_zero,
    BVar.cons_succ] at hded
  obtain ⟨s, h1, h2⟩ := hded { t | t 0 ∈ X } hne ⟨u, fun _ hx ↦ hu hx⟩
  exact ⟨s, h1, fun _ hy ↦ h2 _ hy⟩
/-- **Second-Order Categoricity of the Real Continuum**: any two full models `S₁`, `S₂` of `RCOF₂`
carry canonical ordered-field structures matching `(0, 1, +, *, ≤)` that are Archimedean, uniquely
isomorphic as ordered rings, and uniquely isomorphic to `ℝ`. -/
theorem fullRealSecondOrder_archimedeanComplete_categorical {F₁ : Type w₁} {F₂ : Type w₂}
    (S₁ : FullSOStructure orderedFieldSOLang F₁) (S₂ : FullSOStructure orderedFieldSOLang F₂)
    (h₁ : S₁.ModelsTheory rcof2Theory) (h₂ : S₂.ModelsTheory rcof2Theory) :
    let _ := S₁.toStructure; let _ := S₂.toStructure
    let h1 := models_orderedFieldAxioms_of_rcof2 h₁; let h2 := models_orderedFieldAxioms_of_rcof2 h₂
    let _ := fullRCOF2Field S₁ h1; let _ := fullRCOF2LinearOrder S₁ h1
    let _ := fullRCOF2_isStrictOrderedRing S₁ h1; let _ := fullRCOF2Field S₂ h2
    let _ := fullRCOF2LinearOrder S₂ h2; let _ := fullRCOF2_isStrictOrderedRing S₂ h2
    Archimedean F₁ ∧ Archimedean F₂ ∧ (∃! _f : F₁ ≃+*o F₂, True) ∧ (∃! _g : F₁ ≃+*o ℝ, True) ∧
    (∃! f : F₁ ≃ F₂,
      f (@ofZero F₁ S₁.toStructure) = @ofZero F₂ S₂.toStructure ∧
      f (@ofOne F₁ S₁.toStructure) = @ofOne F₂ S₂.toStructure ∧
      (∀ x y, f (@ofAdd F₁ S₁.toStructure x y) = @ofAdd F₂ S₂.toStructure (f x) (f y)) ∧
      (∀ x y, f (@ofMul F₁ S₁.toStructure x y) = @ofMul F₂ S₂.toStructure (f x) (f y)) ∧
      (∀ x y, @ofLe F₁ S₁.toStructure x y ↔ @ofLe F₂ S₂.toStructure (f x) (f y))) ∧
    (∃! g : F₁ ≃ ℝ,
      g (@ofZero F₁ S₁.toStructure) = 0 ∧ g (@ofOne F₁ S₁.toStructure) = 1 ∧
      (∀ x y, g (@ofAdd F₁ S₁.toStructure x y) = g x + g y) ∧
      (∀ x y, g (@ofMul F₁ S₁.toStructure x y) = g x * g y) ∧
      (∀ x y, @ofLe F₁ S₁.toStructure x y ↔ g x ≤ g y)) := by
  dsimp only; let _ := S₁.toStructure; let _ := S₂.toStructure
  let h1 := models_orderedFieldAxioms_of_rcof2 h₁; let h2 := models_orderedFieldAxioms_of_rcof2 h₂
  let _ := fullRCOF2Field S₁ h1; let _ := fullRCOF2LinearOrder S₁ h1
  let _ := fullRCOF2_isStrictOrderedRing S₁ h1; let _ := fullRCOF2Field S₂ h2
  let _ := fullRCOF2LinearOrder S₂ h2; let _ := fullRCOF2_isStrictOrderedRing S₂ h2
  let _ := conditionallyCompleteLinearOrderOfDedekind (fullRCOF2_dedekind S₁ h₁)
  let _ := conditionallyCompleteLinearOrderOfDedekind (fullRCOF2_dedekind S₂ h₂)
  open scoped ConditionallyCompleteLinearOrderedField in
  refine ⟨inferInstance, inferInstance, ⟨default, trivial, fun f _ ↦ Unique.eq_default f⟩,
    ⟨default, trivial, fun g _ ↦ Unique.eq_default g⟩, ?_, ?_⟩
  · let f₀ : F₁ ≃+*o F₂ := default
    exact ⟨f₀.toRingEquiv.toEquiv, ⟨map_zero f₀, map_one f₀, fun _ _ ↦ map_add f₀ _ _,
      fun _ _ ↦ map_mul f₀ _ _, fun _ _ ↦ f₀.map_le_map_iff'.symm⟩,
      fun f ⟨_, _, hadd, hmul, hle⟩ ↦ congrArg (fun e : F₁ ≃+*o F₂ ↦ e.toRingEquiv.toEquiv)
        (Unique.eq_default (⟨⟨f, hmul, hadd⟩, fun {x y} ↦ (hle x y).symm⟩ : F₁ ≃+*o F₂))⟩
  · let g₀ : F₁ ≃+*o ℝ := default
    exact ⟨g₀.toRingEquiv.toEquiv, ⟨map_zero g₀, map_one g₀, fun _ _ ↦ map_add g₀ _ _,
      fun _ _ ↦ map_mul g₀ _ _, fun _ _ ↦ g₀.map_le_map_iff'.symm⟩,
      fun g ⟨_, _, hadd, hmul, hle⟩ ↦ congrArg (fun e : F₁ ≃+*o ℝ ↦ e.toRingEquiv.toEquiv)
        (Unique.eq_default (⟨⟨g, hmul, hadd⟩, fun {x y} ↦ (hle x y).symm⟩ : F₁ ≃+*o ℝ))⟩
/-- `ℝ` is a full second-order model of `RCOF₂`. -/
theorem real_fullRCOF2_witness :
    (⟨orderedFieldStructureOfField ℝ⟩ : FullSOStructure _ ℝ).ModelsTheory rcof2Theory :=
  (modelsFull_rcof2Theory_iff ℝ).mpr fun X h1 h2 ↦ ⟨sSup X, isLUB_csSup h1 h2⟩
/-! ### 4. Multi-Sorted Translation, Henkin Compactness, Löwenheim–Skolem, and Non-Compactness -/
/-- Function symbols of the multi-sorted Henkin translation of `L`. -/
inductive HenkinMSFunc (L : Language.{u, v}) : (n : ℕ) → (Fin n → SOSort) → SOSort → Type u
  /-- Lift of a first-order function symbol. -/ | ofFO {n : ℕ} (f : L.Functions n) :
      HenkinMSFunc L n (fun _ ↦ .ind) .ind
/-- Relation symbols of the multi-sorted Henkin translation of `L`. -/
inductive HenkinMSRel (L : Language.{u, v}) : (n : ℕ) → (Fin n → SOSort) → Type v
  /-- Lift of a first-order relation symbol. -/ | ofFO {n : ℕ} (R : L.Relations n) :
      HenkinMSRel L n (fun _ ↦ .ind)
  /-- Membership predicate `∈_k(X, x₀, …, x_{k-1})`. -/
  | mem (k : ℕ) : HenkinMSRel L (k + 1) (Fin.cons (α := fun _ ↦ SOSort) (.rel k) (fun _ ↦ .ind))
/-- Multi-sorted first-order language associated to second-order logic over `L`. -/
@[expose] def henkinMSLanguage (L : Language.{u, v}) : MSLanguage.{u, v, 0} SOSort :=
  ⟨HenkinMSFunc L, HenkinMSRel L⟩
/-- Sort-indexed free-variable family associated to `(α, β)`. -/
abbrev soVarToMS (α : Type z₁) (β : ℕ → Type z₂) : SOSort → Type (max z₁ z₂)
  | .ind => ULift.{z₂} α | .rel k => ULift.{z₁} (β k)
private def memTuple {N : SOSort → Type w} {k : ℕ} (r : N (.rel k)) (t : Fin k → N .ind) :
    ∀ i : Fin (k + 1), N (Fin.cons (α := fun _ ↦ SOSort) (.rel k) (fun _ ↦ .ind) i) := Fin.cases r t
private def memTermTuple {L : Language.{u, v}} {α : SOSort → Type*} {k : ℕ}
    (r : (henkinMSLanguage L).MSTerm α (.rel k)) (ts : Fin k → (henkinMSLanguage L).MSTerm α .ind) :
    ∀ i : Fin (k + 1), (henkinMSLanguage L).MSTerm α
      (Fin.cons (α := fun _ ↦ SOSort) (.rel k) (fun _ ↦ .ind) i) := Fin.cases r ts
/-- Translate a first-order `L`-term into a multi-sorted term of sort `SOSort.ind`. -/
def translateTerm {L : Language.{u, v}} {α : Type z₁} {β : ℕ → Type z₂} {Γ} :
    L.Term (α ⊕ BVar Γ SOSort.ind) →
      (henkinMSLanguage L).MSTerm (fun s ↦ soVarToMS α β s ⊕ BVar Γ s) SOSort.ind
  | .var (.inl a) => .var (.inl (ULift.up a)) | .var (.inr u) => .var (.inr u)
  | .func f ts => .func (.ofFO f) (fun i ↦ translateTerm (ts i))
/-- Faithful syntactic translation from second-order bounded formulas to multi-sorted formulas. -/
def translateBoundedFormula {L : Language.{u, v}} {α : Type z₁} {β : ℕ → Type z₂} :
    ∀ {Γ}, SOBoundedFormula L α β Γ → (henkinMSLanguage L).MSBoundedFormula (soVarToMS α β) Γ
  | _, .falsum => .falsum | _, .equal t₁ t₂ => .equal (translateTerm t₁) (translateTerm t₂)
  | _, .rel R ts => .rel (.ofFO R) (fun i ↦ translateTerm (ts i))
  | _, .predApp k X ts =>
      .rel (.mem k) (memTermTuple (.var (X.map ULift.up id)) (fun i ↦ translateTerm (ts i)))
  | _, .imp φ₁ φ₂ => (translateBoundedFormula φ₁).imp (translateBoundedFormula φ₂)
  | _, .all₁ φ => (translateBoundedFormula φ).all .ind
  | _, .all₂ k φ => (translateBoundedFormula φ).all (.rel k)
/-- Translate a closed second-order sentence `SOSentence L` to a multi-sorted sentence. -/
def translateSentence {L : Language.{u, v}} (Φ : SOSentence L) : (henkinMSLanguage L).MSSentence :=
  (translateBoundedFormula Φ).mapVars fun ⦃s⦄ x ↦ match x with
    | .inl a => match s with | .ind => Empty.elim a.down | .rel _ => Empty.elim a.down
    | .inr u => .inr u
/-- Translate a second-order theory `T : SOTheory L` to a multi-sorted theory. -/
def translateTheory {L : Language.{u, v}} (T : SOTheory L) : (henkinMSLanguage L).MSTheory :=
  translateSentence '' T
private def msAllClose {S : Type*} {L : MSLanguage S} {α : S → Type*} :
    ∀ {Γ : List S}, L.MSBoundedFormula α Γ → L.MSFormula α
  | [], φ => φ | s :: _, φ => msAllClose (φ.all s)
private lemma realize_msAllClose {S : Type*} {L : MSLanguage S} {M : S → Type*} [L.MSStructure M]
    {α : S → Type*} : ∀ {Γ : List S} (φ : L.MSBoundedFormula α Γ) (v : ∀ s, α s → M s),
      (msAllClose φ).Realize v ↔ ∀ ys : ∀ s, BVar Γ s → M s, φ.Realize v (fun ⦃s⦄ u ↦ ys s u)
  | [], φ, v => ⟨fun h _ ↦ Eq.mp (congrArg (φ.Realize v) (BVar.eq_elimNil _).symm) h,
      fun h ↦ h (fun _ u ↦ nomatch u)⟩
  | s₀ :: _, φ, v => by
    simp only [msAllClose, realize_msAllClose, MSBoundedFormula.realize_all]
    exact ⟨fun h ys ↦ Eq.mp (congrArg (φ.Realize v) (by funext r u; cases u <;> rfl))
        (h (fun r w ↦ ys r (.succ w)) (ys s₀ .zero)),
      fun h ys a ↦ Eq.mp (congrArg (φ.Realize v) (by funext r u; cases u <;> rfl))
        (h (fun r u ↦ BVar.cons a (fun ⦃t⦄ w ↦ ys t w) u))⟩
private def memPairFormula (L : FirstOrder.Language.{u, v}) {k : ℕ} {Γ : List SOSort}
    (bR : BVar Γ (SOSort.rel k)) :
    (henkinMSLanguage L).MSBoundedFormula (fun _ ↦ Empty) (List.replicate k SOSort.ind ++ Γ) :=
  .rel (.mem k) (memTermTuple (α := fun s ↦ Empty ⊕ BVar (List.replicate k SOSort.ind ++ Γ) s)
    (.var (.inr (BVar.inrAppend (List.replicate k SOSort.ind) bR)))
    (fun i ↦ .var (.inr (BVar.inlAppend (finToBVarReplicate SOSort.ind i)))))
/-- Multi-sorted extensionality axiom for `k`-ary relations. -/
def extAxiom (L : FirstOrder.Language.{u, v}) (k : ℕ) : (henkinMSLanguage L).MSSentence :=
  let p : List SOSort := [SOSort.rel k, SOSort.rel k]
  ((((memPairFormula L (BVar.zero (Γ := [SOSort.rel k])) ⇔
      memPairFormula L (BVar.succ (s' := SOSort.rel k) BVar.zero)).alls
        (List.replicate k SOSort.ind)) ⟹
      .equal (.var (.inr (BVar.zero : BVar p (SOSort.rel k))))
        (.var (.inr (BVar.succ BVar.zero : BVar p (SOSort.rel k))))).all (.rel k)).all (.rel k)
private def bvarSkipRel : ∀ (Δ : List SOSort) {Γ : List SOSort} (k : ℕ) {s : SOSort},
    BVar (Δ ++ Γ) s → BVar (Δ ++ (SOSort.rel k :: Γ)) s
  | [], _, _, _, u => .succ u | _ :: _, _, _, _, .zero => .zero
  | _ :: Δ, _, k, _, .succ w => .succ (bvarSkipRel Δ k w)
/-- Multi-sorted parametric comprehension axiom for a `k`-ary formula `φ` with parameters `Γ`. -/
def comprehensionAxiom (L : FirstOrder.Language.{u, v}) (k : ℕ) (Γ : List SOSort)
    (φ : SOBoundedFormula L Empty (fun _ ↦ Empty) (List.replicate k SOSort.ind ++ Γ)) :
    (henkinMSLanguage L).MSSentence :=
  let Δ := List.replicate k SOSort.ind
  msAllClose (MSBoundedFormula.ex (SOSort.rel k) ((memPairFormula L (BVar.zero (Γ := Γ)) ⇔
    ((translateBoundedFormula φ).mapVars fun ⦃s⦄ x ↦ match x with
      | .inl a => match s with | .ind => Empty.elim a.down | .rel _ => Empty.elim a.down
      | .inr u => .inr (bvarSkipRel Δ k u))).alls Δ))
/-- The multi-sorted Henkin background theory (extensionality + full parametric comprehension). -/
def henkinAxioms (L : FirstOrder.Language.{u, v}) : (henkinMSLanguage L).MSTheory :=
  Set.range (extAxiom L) ∪ { σ | ∃ k Γ φ, σ = comprehensionAxiom L k Γ φ }
section MSTranslation
variable {L : FirstOrder.Language.{u, v}}
/-- Multi-sorted carrier of a Henkin structure `H`. -/
abbrev HenkinSecondOrderStructure.SortCarrier {M : Type w} (H : HenkinSecondOrderStructure L M) :
    SOSort → Type w | .ind => M | .rel k => ↥(H.relDom k)
/-- Canonical multi-sorted `(henkinMSLanguage L)`-structure associated to `H`. -/
@[instance_reducible] def HenkinSecondOrderStructure.toMSStructure {M : Type w}
    (H : HenkinSecondOrderStructure L M) : (henkinMSLanguage L).MSStructure H.SortCarrier :=
  ⟨fun | .ofFO g, xs => @FirstOrder.Language.Structure.funMap L M H.toStructure _ g xs,
   fun | .ofFO R => { xs | @FirstOrder.Language.Structure.RelMap L M H.toStructure _ R xs }
       | .mem k => { xs | (fun i : Fin k ↦ xs i.succ) ∈ (xs 0).1 }⟩
/-- Free-variable valuation on `soVarToMS α β` built from `(v, V)`. -/
def msFreeVal {α : Type z₁} {β : ℕ → Type z₂} {N : SOSort → Type w}
    (v : α → N SOSort.ind) (V : ∀ k, β k → N (SOSort.rel k)) : ∀ s, soVarToMS α β s → N s
  | .ind, a => v a.down | .rel k, b => V k b.down
section WithMS
variable {N : SOSort → Type w} [(henkinMSLanguage L).MSStructure N]
/-- Extension map sending `r : N (.rel k)` to its subset of `k`-tuples over `N .ind`. -/
def msExtMap (k : ℕ) (r : N (SOSort.rel k)) : Set (Fin k → N .ind) :=
  { t | memTuple r t ∈ MSStructure.relMap (L := henkinMSLanguage L) (HenkinMSRel.mem k) }
/-- Underlying first-order `L`-structure on `N .ind` extracted from a multi-sorted structure `N`. -/
@[instance_reducible] def msToFOStructure (N : SOSort → Type w)
    [(henkinMSLanguage L).MSStructure N] : L.Structure (N .ind) :=
  ⟨fun f xs ↦ MSStructure.funMap (L := henkinMSLanguage L) (HenkinMSFunc.ofFO f) xs,
   fun R xs ↦ xs ∈ MSStructure.relMap (L := henkinMSLanguage L) (HenkinMSRel.ofFO R)⟩
/-- Sort-wise evaluation projection sending `N s` into `FullSortCarrier (N .ind) s`. -/
def msSortVal : ∀ {s : SOSort}, N s → SOBoundedFormula.FullSortCarrier (N .ind) s
  | .ind, x => x | .rel k, r => msExtMap (L := L) k r
private lemma realize_translateTerm_ofMS {α : Type z₁} {β : ℕ → Type z₂} {Γ : List SOSort}
    (v : α → N .ind) (V : ∀ k, β k → N (.rel k)) (xs : ∀ ⦃s⦄, BVar Γ s → N s)
    (t : L.Term (α ⊕ BVar Γ .ind)) :
    MSTerm.realize (L := henkinMSLanguage L)
        (fun s x ↦ Sum.elim (msFreeVal v V s) (fun u ↦ xs u) x) (translateTerm (β := β) t) =
      @FirstOrder.Language.Term.realize L (N .ind) (msToFOStructure N) _
        (Sum.elim v (fun (u : BVar Γ .ind) ↦ xs u)) t := by
  let _ : L.Structure (N .ind) := msToFOStructure N
  induction t with
  | var x => rcases x with _ | _ <;> rfl
  | func f _ ih => exact congrArg (FirstOrder.Language.Structure.funMap f) (funext ih)
/-- Semantic soundness and completeness of `translateBoundedFormula` on any `N`. -/
theorem realize_translateBoundedFormula_ofMS {α : Type z₁} {β : ℕ → Type z₂} {Γ : List SOSort}
    (φ : SOBoundedFormula L α β Γ) (v : α → N .ind) (V : ∀ k, β k → N (.rel k))
    (xs : ∀ ⦃s⦄, BVar Γ s → N s) :
    MSBoundedFormula.Realize (L := henkinMSLanguage L) (translateBoundedFormula φ)
        (msFreeVal v V) xs ↔
      @SOBoundedFormula.RealizeH L α β (N .ind) (msToFOStructure N)
        (fun k ↦ Set.range (msExtMap (L := L) (N := N) k)) Γ φ
        v (fun k b ↦ msExtMap (L := L) k (V k b)) (fun ⦃_⦄ u ↦ msSortVal (L := L) (xs u)) := by
  let _ : L.Structure (N .ind) := msToFOStructure N
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    rw [translateBoundedFormula, MSBoundedFormula.realize_equal, realize_translateTerm_ofMS,
      realize_translateTerm_ofMS]; rfl
  | rel R ts =>
    exact (MSBoundedFormula.realize_rel (L := henkinMSLanguage L) (HenkinMSRel.ofFO R) _).trans
      (by simp only [realize_translateTerm_ofMS]; rfl)
  | predApp k X ts =>
    refine (MSBoundedFormula.realize_rel (L := henkinMSLanguage L) (HenkinMSRel.mem k) _).trans ?_
    rw [show (fun i ↦ (memTermTuple (L := L) (.var (X.map ULift.up id))
        (fun j ↦ translateTerm (β := β) (ts j)) i).realize _) =
        memTuple (Sum.elim (V k) (fun u ↦ xs u) X)
          (fun i ↦ (ts i).realize (Sum.elim v (fun (u : BVar _ SOSort.ind) ↦ xs u))) from
      funext fun i ↦ Fin.cases (by cases X <;> rfl) (fun j ↦ realize_translateTerm_ofMS v V xs _) i]
    cases X <;> rfl
  | imp _ _ ih₁ ih₂ =>
    simp only [translateBoundedFormula, MSBoundedFormula.realize_imp, SOBoundedFormula.realizeH_imp,
      ih₁, ih₂]
  | all₁ _ ih =>
    simp only [translateBoundedFormula, MSBoundedFormula.realize_all, SOBoundedFormula.realize_all₁]
    exact forall_congr' fun x ↦ by
      simpa only [show (fun ⦃_⦄ u ↦ msSortVal (L := L) (BVar.cons x xs u)) =
        BVar.cons (M := SOBoundedFormula.FullSortCarrier (N .ind)) (s₀ := .ind) x
          (fun ⦃_⦄ u ↦ msSortVal (L := L) (xs u)) from by funext _ u; cases u <;> rfl]
        using ih (BVar.cons x xs)
  | all₂ k _ ih =>
    simp only [translateBoundedFormula, MSBoundedFormula.realize_all, SOBoundedFormula.realize_all₂]
    have hf (r : N (.rel k)) : (fun ⦃_⦄ u ↦ msSortVal (L := L) (BVar.cons r xs u)) =
        BVar.cons (M := SOBoundedFormula.FullSortCarrier (N .ind)) (s₀ := .rel k)
          (msExtMap (L := L) k r) (fun ⦃_⦄ u ↦ msSortVal (L := L) (xs u)) := by
      funext _ u; cases u <;> rfl
    exact ⟨fun h R ⟨r, hr⟩ ↦ hr ▸ by simpa only [hf r] using (ih (BVar.cons r xs)).mp (h r),
      fun h r ↦ (ih (BVar.cons r xs)).mpr (by simpa only [hf r] using h _ ⟨r, rfl⟩)⟩
private lemma realize_translateSentence_ofMS (Φ : SOSentence L) : (N ⊨ translateSentence Φ) ↔
    @SOBoundedFormula.RealizeH L Empty (fun _ ↦ Empty) (N .ind) (msToFOStructure N)
      (fun k ↦ Set.range (msExtMap (L := L) (N := N) k)) [] Φ
      Empty.elim (fun _ ↦ Empty.elim) BVar.elimNil := by
  change MSBoundedFormula.Realize (translateSentence Φ) (fun _ ↦ Empty.elim) BVar.elimNil ↔ _
  rw [translateSentence, MSBoundedFormula.realize_mapVars]
  have h := realize_translateBoundedFormula_ofMS (L := L) (N := N) Φ Empty.elim (fun _ e ↦ e.elim)
    BVar.elimNil
  rw [show (fun k (b : Empty) ↦ msExtMap (L := L) (N := N) k b.elim) = fun _ ↦ Empty.elim from by
    funext _ b; exact b.elim, show (fun ⦃_⦄ (u : BVar ([] : List SOSort) _) ↦
    msSortVal (L := L) (N := N) (BVar.elimNil u)) = BVar.elimNil from by funext _ u; cases u] at h
  exact (Eq.to_iff (congrArg₂ (MSBoundedFormula.Realize (translateBoundedFormula Φ))
    (by funext s a; cases s <;> exact Empty.elim a.down) (BVar.eq_elimNil _))).trans h
private lemma appendVals_bvarSkipRel : ∀ {Δ Γ : List SOSort} (k : ℕ) (R : N (.rel k))
    (xs : ∀ s, BVar Δ s → N s) (ps : ∀ s, BVar Γ s → N s) {s} (u : BVar (Δ ++ Γ) s),
    BVar.appendVals xs (fun _ w ↦ BVar.cons R (fun ⦃t⦄ z ↦ ps t z) w) s (bvarSkipRel Δ k u) =
      BVar.appendVals xs ps s u
  | [], _, _, _, _, _, _, _ => rfl | _ :: _, _, _, _, _, _, _, .zero => rfl
  | _ :: _, _, k, R, xs, ps, _, .succ w =>
      appendVals_bvarSkipRel k R (fun r z ↦ xs r (.succ z)) ps w
private lemma appendVals_msSortVal {Γ : List SOSort} (qs : ∀ s, BVar Γ s → N s)
    (ps : ∀ s, BVar Γ s → SOBoundedFormula.FullSortCarrier (N .ind) s)
    (hqs : ∀ s u, msSortVal (L := L) (qs s u) = ps s u) :
    ∀ {k : ℕ} (xs : ∀ s, BVar (List.replicate k SOSort.ind) s → N s) (t : Fin k → N .ind),
      (∀ i, xs .ind (finToBVarReplicate SOSort.ind i) = t i) →
      ∀ {s} (u : BVar (List.replicate k SOSort.ind ++ Γ) s),
      msSortVal (L := L) (BVar.appendVals xs qs s u) = BVar.appendVals (bvarOfFinInd t) ps s u
  | 0, _, _, _, s, u => hqs s u | _ + 1, _, _, ht, _, .zero => ht 0
  | _ + 1, xs, t, ht, _, .succ w =>
      appendVals_msSortVal qs ps hqs (fun r z ↦ xs r (.succ z)) (Fin.tail t) (fun i ↦ ht i.succ) w
private lemma realize_memPairFormula {k : ℕ} {Γ : List SOSort} (bR : BVar Γ (SOSort.rel k))
    (xs : ∀ s, BVar (List.replicate k SOSort.ind) s → N s) (ys : ∀ s, BVar Γ s → N s) :
    MSBoundedFormula.Realize (L := henkinMSLanguage L) (memPairFormula L bR)
      (fun _ ↦ Empty.elim) (fun ⦃s⦄ u ↦ BVar.appendVals xs ys s u) ↔
    (fun i : Fin k ↦ xs .ind (finToBVarReplicate SOSort.ind i)) ∈
      msExtMap (L := L) k (ys (SOSort.rel k) bR) := by
  refine (MSBoundedFormula.realize_rel (L := henkinMSLanguage L) (HenkinMSRel.mem k) _).trans ?_
  rw [show (fun i ↦ (memTermTuple (L := L)
      (α := fun s ↦ Empty ⊕ BVar (List.replicate k SOSort.ind ++ Γ) s)
      (.var (.inr (BVar.inrAppend (List.replicate k SOSort.ind) bR)))
      (fun j ↦ .var (.inr (BVar.inlAppend (finToBVarReplicate SOSort.ind j)))) i).realize
        (fun s x ↦ Sum.elim Empty.elim (fun u ↦ BVar.appendVals xs ys s u) x)) =
      memTuple (ys (SOSort.rel k) bR) (fun i ↦ xs .ind (finToBVarReplicate SOSort.ind i)) from
    funext fun i ↦ Fin.cases (BVar.appendVals_inrAppend (List.replicate k SOSort.ind) xs ys bR)
      (fun j ↦ BVar.appendVals_inlAppend xs ys (finToBVarReplicate SOSort.ind j)) i]; rfl
private lemma realize_extAxiom_iff (k : ℕ) :
    (N ⊨ extAxiom L k) ↔ Function.Injective (msExtMap (L := L) (N := N) k) := by
  change MSBoundedFormula.Realize (extAxiom L k) (fun _ ↦ Empty.elim) BVar.elimNil ↔ _
  simp only [extAxiom, MSBoundedFormula.realize_all, MSBoundedFormula.realize_imp,
    MSBoundedFormula.realize_equal, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero,
    BVar.cons_succ, MSBoundedFormula.realize_alls, MSBoundedFormula.realize_iff]
  refine ⟨fun h r₁ r₂ heq ↦ h r₂ r₁ fun xs ↦ ?_, fun h X Y hXY ↦ (h (Set.ext fun t ↦ ?_)).symm⟩
  · exact (realize_memPairFormula (L := L) (bR := BVar.zero (Γ := [SOSort.rel k])) xs
      (fun _ w ↦ BVar.cons r₁ (BVar.cons r₂ BVar.elimNil) w)).trans ((Set.ext_iff.mp heq _).trans
        (realize_memPairFormula (L := L) (bR := .succ .zero) xs
          (fun _ w ↦ BVar.cons r₁ (BVar.cons r₂ BVar.elimNil) w)).symm)
  · simpa [funext (bvarReplicateVal_finToBVarReplicate (α := N) t)] using
      ((realize_memPairFormula (L := L) (bR := BVar.zero) (bvarReplicateVal t)
        (fun _ w ↦ BVar.cons Y (BVar.cons X BVar.elimNil) w)).symm.trans ((hXY _).trans
        (realize_memPairFormula (L := L) (bR := .succ .zero) (bvarReplicateVal t)
          (fun _ w ↦ BVar.cons Y (BVar.cons X BVar.elimNil) w)))).symm
private lemma realize_comp_rhs {k : ℕ} {Γ : List SOSort}
    (φ : SOBoundedFormula L Empty (fun _ ↦ Empty) (List.replicate k SOSort.ind ++ Γ))
    {f : ∀ s, soVarToMS Empty (fun _ ↦ Empty) s → N s} (r : N (.rel k))
    (xs : ∀ s, BVar (List.replicate k SOSort.ind) s → N s) (qs : ∀ s, BVar Γ s → N s)
    (t : Fin k → N .ind) (ht : ∀ i, xs .ind (finToBVarReplicate SOSort.ind i) = t i)
    (ps : ∀ s, BVar Γ s → SOBoundedFormula.FullSortCarrier (N .ind) s)
    (hqs : ∀ s u, msSortVal (L := L) (qs s u) = ps s u) {D : ∀ m, Set (Set (Fin m → N .ind))}
    (hdom : (fun m ↦ Set.range (msExtMap (L := L) (N := N) m)) = D) :
    MSBoundedFormula.Realize (L := henkinMSLanguage L) (translateBoundedFormula φ) f
        (fun ⦃s⦄ u ↦ BVar.appendVals xs (fun _ w ↦ BVar.cons r (fun ⦃q⦄ z ↦ qs q z) w) s
          (bvarSkipRel (List.replicate k SOSort.ind) k u)) ↔
      @SOBoundedFormula.RealizeH L Empty (fun _ ↦ Empty) (N .ind) (msToFOStructure N) D _ φ
        Empty.elim (fun _ ↦ Empty.elim) (fun ⦃s⦄ u ↦ BVar.appendVals (bvarOfFinInd t) ps s u) := by
  have hR := realize_translateBoundedFormula_ofMS (L := L) (N := N) φ Empty.elim (fun _ e ↦ e.elim)
    (fun ⦃s⦄ u ↦ BVar.appendVals xs qs s u)
  rw [hdom, show (fun m (b : Empty) ↦ msExtMap (L := L) (N := N) m b.elim) = fun _ ↦ Empty.elim
    from by funext _ b; exact b.elim,
    funext fun _ ↦ funext (appendVals_msSortVal qs ps hqs xs t ht)] at hR
  exact (Eq.to_iff (congrArg₂ (MSBoundedFormula.Realize (translateBoundedFormula φ))
    (by funext s a; cases s <;> exact Empty.elim a.down)
    (by funext s u; exact appendVals_bvarSkipRel k r xs qs u))).trans hR
end WithMS
private lemma range_msExtMap_toMSStructure {M : Type w} (H : HenkinSecondOrderStructure L M)
    (k : ℕ) : Set.range (@msExtMap L H.SortCarrier H.toMSStructure k) = H.relDom k :=
  Set.ext fun R ↦ ⟨fun ⟨S, hS⟩ ↦ hS ▸ S.2, fun hR ↦ ⟨⟨R, hR⟩, Set.ext fun _ ↦ Iff.rfl⟩⟩
/-- `H.toMSStructure` satisfies `translateSentence Φ` iff `H` satisfies `Φ`. -/
@[simp] theorem toMSStructure_models_translateSentence_iff {M : Type w}
    (H : HenkinSecondOrderStructure L M) (Φ : SOSentence L) :
    @MSSentence.Realize SOSort (henkinMSLanguage L) H.SortCarrier H.toMSStructure
        (translateSentence Φ) ↔ H.ModelsSentence Φ := by
  let _ : (henkinMSLanguage L).MSStructure H.SortCarrier := H.toMSStructure
  rw [realize_translateSentence_ofMS, funext (range_msExtMap_toMSStructure H)]; rfl
/-- Every Henkin structure's multi-sorted representation satisfies `henkinAxioms L`. -/
theorem toMSStructure_models_henkinAxioms {M : Type w} (H : HenkinSecondOrderStructure L M) :
    @MSTheory.Models SOSort (henkinMSLanguage L) H.SortCarrier H.toMSStructure
      (henkinAxioms L) := by
  let _ : (henkinMSLanguage L).MSStructure H.SortCarrier := H.toMSStructure
  rintro σ (⟨k, rfl⟩ | ⟨k, Γ, φ, rfl⟩)
  · exact (realize_extAxiom_iff k).mpr fun _ _ h ↦ Subtype.ext (Set.ext fun t ↦ Set.ext_iff.mp h t)
  · change MSFormula.Realize (comprehensionAxiom L k Γ φ) (fun _ ↦ Empty.elim)
    rw [comprehensionAxiom, realize_msAllClose]; intro ps
    have hRmem := H.comprehension k Γ φ (fun r w ↦ msSortVal (L := L) (ps r w))
      fun m u ↦ (ps (.rel m) u).2
    simp only [MSBoundedFormula.realize_ex, MSBoundedFormula.realize_alls,
      MSBoundedFormula.realize_iff, MSBoundedFormula.realize_mapVars]
    refine ⟨⟨_, hRmem⟩, fun xs ↦ (realize_memPairFormula (L := L) (N := H.SortCarrier)
      (bR := BVar.zero (Γ := Γ)) xs (fun _ w ↦ BVar.cons (M := H.SortCarrier) (s₀ := .rel k)
        ⟨_, hRmem⟩ (fun ⦃q⦄ z ↦ ps q z) w)).trans
      (realize_comp_rhs (L := L) (N := H.SortCarrier) φ ⟨_, hRmem⟩ xs ps
        (fun i ↦ xs .ind (finToBVarReplicate SOSort.ind i)) (fun _ ↦ rfl) _ (fun _ _ ↦ rfl)
        (funext (range_msExtMap_toMSStructure H))).symm⟩
/-- Construct a Henkin structure on `N .ind` from any multi-sorted model of `henkinAxioms L`. -/
def HenkinSecondOrderStructure.ofMSStructure (N : SOSort → Type w)
    [(henkinMSLanguage L).MSStructure N] (hN : N ⊨ henkinAxioms L) :
    HenkinSecondOrderStructure L (N .ind) where
  toStructure := msToFOStructure N
  relDom k := Set.range (msExtMap (L := L) (N := N) k)
  comprehension k Γ φ ps hps := by
    choose qs hqs using (fun s (u : BVar Γ s) ↦ match s with
      | .ind => ⟨ps .ind u, rfl⟩ | .rel m => hps m u :
      ∀ s (u : BVar Γ s), ∃ y : N s, msSortVal (L := L) y = ps s u)
    have hq := (realize_msAllClose _ _).mp (hN _ (Or.inr ⟨k, Γ, φ, rfl⟩)) qs
    simp only [MSBoundedFormula.realize_ex, MSBoundedFormula.realize_alls,
      MSBoundedFormula.realize_iff, MSBoundedFormula.realize_mapVars] at hq
    obtain ⟨r, hr⟩ := hq; refine ⟨r, Set.ext fun t ↦ ?_⟩
    have hL := realize_memPairFormula (L := L) (N := N) (bR := BVar.zero (Γ := Γ))
      (bvarReplicateVal t) (fun _ w ↦ BVar.cons r (fun ⦃p⦄ z ↦ qs p z) w)
    rw [funext (bvarReplicateVal_finToBVarReplicate (α := N) t)] at hL
    exact hL.symm.trans ((hr (bvarReplicateVal t)).trans (realize_comp_rhs (L := L) (N := N) φ r
      (bvarReplicateVal t) qs t (bvarReplicateVal_finToBVarReplicate t) ps hqs rfl))
/-- Semantic completeness of the multi-sorted translation. -/
@[simp] theorem ofMSStructure_modelsSentence_iff (N : SOSort → Type w)
    [(henkinMSLanguage L).MSStructure N] (hN : N ⊨ henkinAxioms L) (Φ : SOSentence L) :
    (HenkinSecondOrderStructure.ofMSStructure N hN).ModelsSentence Φ ↔
      N ⊨ translateSentence Φ := (realize_translateSentence_ofMS (L := L) (N := N) Φ).symm
/-- Canonical isomorphism `N ≃ (ofMSStructure N hN).toMSStructure` for models of `henkinAxioms`. -/
noncomputable def equivToMSStructureOfMSStructure (N : SOSort → Type w)
    [(henkinMSLanguage L).MSStructure N] (hN : N ⊨ henkinAxioms L) :
    @FirstOrder.MSLanguage.Equiv SOSort (henkinMSLanguage L) N
      (HenkinSecondOrderStructure.ofMSStructure N hN).SortCarrier _
      (HenkinSecondOrderStructure.ofMSStructure N hN).toMSStructure := by
  let H := HenkinSecondOrderStructure.ofMSStructure N hN
  let _ : (henkinMSLanguage L).MSStructure H.SortCarrier := H.toMSStructure
  have hbij (k : ℕ) : Function.Bijective (fun r : N (.rel k) ↦
      (⟨msExtMap k r, ⟨r, rfl⟩⟩ : H.SortCarrier (.rel k))) :=
    ⟨fun _ _ h ↦ (realize_extAxiom_iff k).mp (hN _ (Or.inl ⟨k, rfl⟩)) (congrArg Subtype.val h),
     fun ⟨_, r, hr⟩ ↦ ⟨r, Subtype.ext hr⟩⟩
  refine ⟨fun | .ind => _root_.Equiv.refl _ | .rel k => _root_.Equiv.ofBijective _ (hbij k),
    fun {_ _ _} f _ ↦ by cases f; rfl, fun {_ _} r x ↦ ?_⟩
  cases r with
  | ofFO _ => rfl
  | mem k =>
    change memTuple (x 0) (fun i : Fin k ↦ x i.succ) ∈
      MSStructure.relMap (L := henkinMSLanguage L) (HenkinMSRel.mem k) ↔ _
    rw [show memTuple (x 0) (fun i : Fin k ↦ x i.succ) = x from
      funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i]
/-- A second-order theory `T` is Henkin-satisfiable if it admits a model in `Type (max u v)`. -/
def IsHenkinSatisfiable (T : SOTheory L) : Prop :=
  ∃ (M : Type (max u v)) (H : HenkinSecondOrderStructure L M), H.ModelsTheory T
/-- Soundness and completeness of the multi-sorted translation at the level of satisfiability. -/
theorem isHenkinSatisfiable_iff_msSatisfiable (T : SOTheory L) :
    IsHenkinSatisfiable T ↔ (henkinAxioms L ∪ translateTheory T).IsSatisfiable :=
  ⟨fun ⟨_, H, hM⟩ ↦ ⟨H.SortCarrier, H.toMSStructure, fun σ hσ ↦ hσ.elim
      (toMSStructure_models_henkinAxioms H σ)
      (fun ⟨Φ, hΦ, h⟩ ↦ h ▸ (toMSStructure_models_translateSentence_iff H Φ).mpr (hM Φ hΦ))⟩,
   fun ⟨N, instN, hN⟩ ↦ by
     let _ : (henkinMSLanguage L).MSStructure N := instN
     exact ⟨N .ind, HenkinSecondOrderStructure.ofMSStructure N (fun _ h ↦ hN _ (Or.inl h)),
       fun Φ hΦ ↦ (ofMSStructure_modelsSentence_iff N _ Φ).mpr (hN _ (Or.inr ⟨Φ, hΦ, rfl⟩))⟩⟩
/-- **Henkin Compactness Theorem**: `T` has a Henkin model iff every finite subset does. -/
theorem henkin_compactness (T : SOTheory L) :
    IsHenkinSatisfiable T ↔
      ∀ F : Finset (SOSentence L), (F : SOTheory L) ⊆ T → IsHenkinSatisfiable (F : SOTheory L) := by
  refine ⟨fun ⟨M, H, hM⟩ F hFT ↦ ⟨M, H, fun Φ hΦ ↦ hM Φ (hFT hΦ)⟩, fun hfin ↦ ?_⟩
  rw [isHenkinSatisfiable_iff_msSatisfiable, MSTheory.isSatisfiable_iff_isFinitelySatisfiable]
  intro G hG; classical
  let S : Finset (SOSentence L) := Finset.univ.biUnion fun σ : G ↦
    if h : ∃ Φ ∈ T, translateSentence Φ = σ.1 then {Classical.choose h} else ∅
  obtain ⟨M, H, hM⟩ := hfin S fun Φ hΦ ↦ by
    obtain ⟨σ, hσ⟩ := Finset.mem_biUnion.mp hΦ; split_ifs at hσ with h
    · exact (Finset.mem_singleton.mp hσ.2) ▸ (Classical.choose_spec h).1
    · exact absurd hσ.2 (Finset.notMem_empty _)
  refine ⟨H.SortCarrier, H.toMSStructure, fun σ hσ ↦ ?_⟩
  rcases hG hσ with hAx | ⟨Φ, hΦ, rfl⟩
  · exact toMSStructure_models_henkinAxioms H σ hAx
  · have hm : ∃ Ψ ∈ T, translateSentence Ψ = translateSentence Φ := ⟨Φ, hΦ, rfl⟩
    rw [← (Classical.choose_spec hm).2]
    exact (toMSStructure_models_translateSentence_iff H _).mpr (hM _ (Finset.mem_biUnion.mpr
      ⟨⟨_, hσ⟩, Finset.mem_univ _, by rw [dite_eq_left hm]; exact Finset.mem_singleton_self _⟩))
end MSTranslation
/-! #### Countable Multi-Sorted Downward Löwenheim–Skolem -/
private lemma countable_of_depth {α : Type*} (d : α → ℕ)
    (h : ∀ n, Countable { x : α // d x ≤ n }) : Countable α :=
  have _ := h
  Function.Injective.countable (f := fun x : α ↦ (⟨d x, ⟨x, le_refl _⟩⟩ : Σ n, { y // d y ≤ n }))
    fun _ _ h ↦ congrArg (fun p : Σ n, { y : α // d y ≤ n } ↦ p.2.1) h
private def msTermDepth {S : Type*} {L : MSLanguage S} {α : S → Type*} : ∀ {s : S}, L.MSTerm α s → ℕ
  | _, .var _ => 1 | _, .func _ ts => 1 + Finset.univ.sup fun i ↦ msTermDepth (ts i)
private lemma countable_msTerm {S : Type*} {L : MSLanguage S} {α : S → Type*}
    [Countable S] [∀ n σ s, Countable (L.Functions n σ s)] [∀ s, Countable (α s)] (s : S) :
    Countable (L.MSTerm α s) := by
  refine countable_of_depth msTermDepth fun d ↦ ?_; induction d generalizing s with
  | zero => exact ⟨⟨fun ⟨t, h⟩ ↦ by cases t <;> simp [msTermDepth] at h,
      fun ⟨t, h⟩ ↦ by cases t <;> simp [msTermDepth] at h⟩⟩
  | succ d ih =>
    have _ := ih
    let enc : { t : L.MSTerm α s // msTermDepth t ≤ d + 1 } → α s ⊕
        Σ (n : ℕ) (σ : Fin n → S) (_ : L.Functions n σ s),
          ∀ i, { u : L.MSTerm α (σ i) // msTermDepth u ≤ d } := fun ⟨t, ht⟩ ↦ match t, ht with
      | .var a, _ => .inl a
      | .func fn ts, ht => .inr ⟨_, _, fn, fun i ↦ ⟨ts i, by
          have := Finset.le_sup (f := fun j ↦ msTermDepth (ts j)) (Finset.mem_univ i)
          simp only [msTermDepth] at ht; omega⟩⟩
    refine Function.Injective.countable (f := enc) fun ⟨t₁, _⟩ ⟨t₂, _⟩ ht ↦ Subtype.ext <| by
      cases t₁ <;> cases t₂
      · exact congrArg MSTerm.var (Sum.inl.inj ht)
      case func.func =>
        rcases Sigma.mk.inj_iff.mp (Sum.inr.inj ht) with ⟨rfl, h⟩
        rcases Sigma.mk.inj_iff.mp (eq_of_heq h) with ⟨rfl, h⟩
        rcases Sigma.mk.inj_iff.mp (eq_of_heq h) with ⟨rfl, h⟩
        exact congrArg (MSTerm.func _) (funext fun i ↦ congrArg Subtype.val <|
          congrFun (eq_of_heq h) i)
      all_goals exact nomatch ht
private lemma countable_bvar {S : Type*} (Δ : List S) (s : S) : Countable (BVar Δ s) :=
  Function.Injective.countable (f := fun u : BVar Δ s ↦ BVar.sigmaToFin ⟨s, u⟩) fun _ _ h ↦
    eq_of_heq (Sigma.mk.inj_iff.mp ((BVar.sigmaEquivFin Δ).injective h)).2
private def msBFDepth {S : Type*} {L : MSLanguage S} {α : S → Type*} :
    ∀ {Γ : List S}, L.MSBoundedFormula α Γ → ℕ
  | _, .falsum => 1 | _, .equal _ _ => 1 | _, .rel _ _ => 1
  | _, .imp φ₁ φ₂ => 1 + max (msBFDepth φ₁) (msBFDepth φ₂) | _, .all _ φ => 1 + msBFDepth φ
private lemma countable_msBoundedFormula {S : Type*} {L : MSLanguage S} {α : S → Type*}
    [Countable S] [∀ n σ s, Countable (L.Functions n σ s)] [∀ n σ, Countable (L.Relations n σ)]
    [∀ s, Countable (α s)] (Γ : List S) : Countable (L.MSBoundedFormula α Γ) := by
  have _ := countable_bvar (S := S)
  have _ (Δ : List S) s : Countable (L.MSTerm (fun r ↦ α r ⊕ BVar Δ r) s) := countable_msTerm s
  refine countable_of_depth msBFDepth fun d ↦ ?_; induction d generalizing Γ with
  | zero => exact ⟨⟨fun ⟨φ, h⟩ ↦ by cases φ <;> simp [msBFDepth] at h,
      fun ⟨φ, h⟩ ↦ by cases φ <;> simp [msBFDepth] at h⟩⟩
  | succ d ih =>
    have _ := ih; let T s := L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s
    let B Δ := { ψ : L.MSBoundedFormula α Δ // msBFDepth ψ ≤ d }
    let enc : { φ : L.MSBoundedFormula α Γ // msBFDepth φ ≤ d + 1 } →
        (Unit ⊕ (Σ s, T s × T s) ⊕ (Σ (n : ℕ) (σ : Fin n → S), L.Relations n σ × ∀ i, T (σ i))) ⊕
        (B Γ × B Γ) ⊕ (Σ s, B (s :: Γ)) := fun ⟨φ, hφ⟩ ↦ match φ, hφ with
      | .falsum, _ => .inl (.inl ()) | .equal t₁ t₂, _ => .inl (.inr (.inl ⟨_, t₁, t₂⟩))
      | .rel R ts, _ => .inl (.inr (.inr ⟨_, _, R, ts⟩))
      | .imp ψ₁ ψ₂, hφ => .inr (.inl (⟨ψ₁, by simp [msBFDepth] at hφ; omega⟩,
          ⟨ψ₂, by simp [msBFDepth] at hφ; omega⟩))
      | .all s ψ, hφ => .inr (.inr ⟨s, ⟨ψ, by simp [msBFDepth] at hφ; omega⟩⟩)
    refine Function.Injective.countable (f := enc) fun ⟨φ₁, _⟩ ⟨φ₂, _⟩ hφ ↦ Subtype.ext <| by
      cases φ₁ <;> cases φ₂
      · rfl
      case equal.equal =>
        rcases Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj hφ))) with ⟨rfl, hp⟩
        rcases Prod.mk.inj (eq_of_heq hp) with ⟨rfl, rfl⟩; rfl
      case rel.rel =>
        rcases Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj hφ))) with ⟨rfl, h⟩
        rcases Sigma.mk.inj_iff.mp (eq_of_heq h) with ⟨rfl, h⟩
        rcases Prod.mk.inj (eq_of_heq h) with ⟨rfl, rfl⟩; rfl
      case imp.imp =>
        rcases Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hφ)) with ⟨h₁, h₂⟩
        exact congrArg₂ MSBoundedFormula.imp (congrArg Subtype.val h₁) (congrArg Subtype.val h₂)
      case all.all =>
        rcases Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj hφ)) with ⟨rfl, hψ⟩
        exact congrArg (MSBoundedFormula.all _) (congrArg Subtype.val (eq_of_heq hψ))
      all_goals exact nomatch hφ
private theorem exists_countable_elementarySubstructure {S : Type*} {L : MSLanguage S}
    [Countable S] [∀ n σ s, Countable (L.Functions n σ s)] [∀ n σ, Countable (L.Relations n σ)]
    (M : S → Type*) [L.MSStructure M] :
    ∃ E : L.ElementarySubstructure M, ∀ s, Countable (E.Carrier s) := by
  let skW (X : ∀ s, Set (M s)) (s₀ : S) : Set (M s₀) := Set.range fun p :
      { q : Σ (Δ : List S) (_ : L.MSBoundedFormula (BVar Δ) [s₀]), (∀ r, BVar Δ r → ↥(X r)) //
        ∃ b : M s₀, q.2.1.Realize (fun r u ↦ (q.2.2 r u).1) (BVar.cons b BVar.elimNil) } ↦
    Classical.choose p.2
  let skNext (Y : ∀ s, Set (M s)) := Substructure.closure L (fun s ↦ Y s ∪ skW Y s)
  let seq : ℕ → ∀ s, Set (M s) := fun n ↦ Nat.rec (fun _ ↦ ∅) (fun _ Y ↦ (skNext Y).carrier) n
  have hstep n : seq n ≤ seq (n + 1) := fun s _ hx ↦ Substructure.le_closure _ s (.inl hx)
  have hmono : Monotone seq := monotone_nat_of_le_succ hstep
  have hcnt_seq : ∀ n s, Countable ↥(seq n s) := fun n ↦ by
    induction n with
    | zero => exact fun s ↦ inferInstanceAs (Countable ↥(∅ : Set (M s)))
    | succ k ih =>
      intro s; have _ := countable_bvar (S := S)
      have _ (Δ : List S) s₀ := countable_msBoundedFormula (L := L) (α := BVar Δ) [s₀]
      have _ (Δ : List S) : Countable (∀ r, BVar Δ r → ↥(seq k r)) :=
        Function.Injective.countable (f := fun (v : ∀ r, BVar Δ r → ↥(seq k r)) (i : Fin Δ.length)
          ↦ (⟨(BVar.finToSigma Δ i).1, v _ (BVar.finToSigma Δ i).2⟩ : Σ r, ↥(seq k r)))
          fun _ _ hv ↦ funext fun r ↦ funext fun u ↦ by
            have hi := congrFun hv (BVar.sigmaToFin ⟨r, u⟩)
            have hl : BVar.finToSigma Δ (BVar.sigmaToFin ⟨r, u⟩) = ⟨r, u⟩ :=
              (BVar.sigmaEquivFin Δ).left_inv ⟨r, u⟩
            dsimp only at hi; rw [hl] at hi; exact eq_of_heq (Sigma.mk.inj_iff.mp hi).2
      have _ (r : S) : Countable ↥(seq k r ∪ skW (seq k) r) :=
        ((Set.countable_coe_iff.mp (ih r)).union (Set.countable_range _)).to_subtype
      have _ := countable_msTerm (L := L) (α := fun r ↦ ↥(seq k r ∪ skW (seq k) r)) s
      change Countable ↥((skNext (seq k)).carrier s)
      rw [Substructure.carrier_closure_eq_range_term]; exact (Set.countable_range _).to_subtype
  refine ⟨ElementarySubstructure.ofExists ⟨fun s ↦ ⋃ n : ℕ, seq n s, fun {k σ _} fn xs hxs ↦ by
      choose ns hns using fun i ↦ Set.mem_iUnion.mp (hxs i)
      exact Set.mem_iUnion.mpr ⟨(Finset.univ : Finset (Fin k)).sup ns + 1,
        (skNext (seq _)).fun_mem fn xs fun i ↦
          hstep _ (σ i) (hmono (Finset.le_sup (Finset.mem_univ i)) (σ i) (hns i))⟩⟩
    fun s₀ {Δ} φ v h ↦ by
      choose ns hns using fun p : Σ r, BVar Δ r ↦ Set.mem_iUnion.mp (v p.1 p.2).2
      let N := (Finset.univ : Finset (Fin Δ.length)).sup (fun i ↦ ns (BVar.finToSigma Δ i))
      have hvN r (u : BVar Δ r) : (v r u).1 ∈ seq N r := hmono ((BVar.sigmaEquivFin Δ).left_inv
        ⟨r, u⟩ ▸ Finset.le_sup (f := fun i ↦ ns (BVar.finToSigma Δ i))
          (Finset.mem_univ (BVar.sigmaToFin ⟨r, u⟩))) r (hns ⟨r, u⟩)
      exact ⟨Classical.choose h, Set.mem_iUnion.mpr ⟨N + 1, Substructure.le_closure _ s₀
        (.inr ⟨⟨⟨Δ, φ, fun r u ↦ ⟨(v r u).1, hvN r u⟩⟩, h⟩, rfl⟩)⟩, Classical.choose_spec h⟩,
    fun s ↦ (Set.countable_iUnion fun n ↦ Set.countable_coe_iff.mp (hcnt_seq n s)).to_subtype⟩
/-- **Henkin Downward Löwenheim–Skolem Theorem**: every Henkin-satisfiable second-order theory
over a countable language `L` admits a countable Henkin model. -/
theorem henkin_downward_lowenheim_skolem {L : FirstOrder.Language.{u, v}}
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    {T : SOTheory L} {M₀ : Type w} (H₀ : HenkinSecondOrderStructure L M₀)
    (hM₀ : H₀.ModelsTheory T) :
    ∃ (M : Type (max u v)) (H : HenkinSecondOrderStructure L M),
      Countable M ∧ (∀ k : ℕ, Countable (H.relDom k)) ∧ H.ModelsTheory T := by
  let _ : (henkinMSLanguage L).MSStructure H₀.SortCarrier := H₀.toMSStructure
  have _ n σ s : Countable ((henkinMSLanguage L).Functions n σ s) := Function.Injective.countable
    (f := fun f : HenkinMSFunc L n σ s ↦ (match f with | .ofFO g => ⟨_, g⟩ : Σ m, L.Functions m))
    fun f₁ f₂ hf ↦ by cases f₁; cases f₂; exact congrArg _ (eq_of_heq (Sigma.mk.inj_iff.mp hf).2)
  have _ : Countable (Σ (m : ℕ) (τ : Fin m → SOSort), HenkinMSRel L m τ) :=
    Function.Injective.countable (f := fun (⟨_, _, r⟩ : Σ (m : ℕ) (τ : Fin m → SOSort),
        HenkinMSRel L m τ) ↦ (match r with | .ofFO R => .inl ⟨_, R⟩ | .mem k => .inr k :
          (Σ m, L.Relations m) ⊕ ℕ)) fun ⟨_, _, r₁⟩ ⟨_, _, r₂⟩ hr ↦ by
      cases r₁ <;> cases r₂
      · rcases Sigma.mk.inj_iff.mp (Sum.inl.inj hr) with ⟨rfl, hR⟩; cases eq_of_heq hR; rfl
      case mem.mem => cases Sum.inr.inj hr; rfl
      all_goals exact nomatch hr
  have _ n σ : Countable ((henkinMSLanguage L).Relations n σ) := Function.Injective.countable
    (f := fun r : HenkinMSRel L n σ ↦ (⟨n, σ, r⟩ : Σ m τ, HenkinMSRel L m τ))
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2
  obtain ⟨E, hEcnt⟩ :=
    exists_countable_elementarySubstructure (L := henkinMSLanguage L) H₀.SortCarrier
  let N s := have _ := hEcnt s; ULift.{max u v} (Shrink.{0} (E.Carrier s))
  let eN s : E.Carrier s ≃ N s :=
    have _ := hEcnt s; (equivShrink.{0} (E.Carrier s)).trans _root_.Equiv.ulift.symm
  let _ := FirstOrder.MSLanguage.Equiv.inducedStructure (L := henkinMSLanguage L) eN
  let isoN := FirstOrder.MSLanguage.Equiv.ofEquiv (L := henkinMSLanguage L) eN
  refine ⟨N .ind, HenkinSecondOrderStructure.ofMSStructure N (fun σ hσ ↦
      (isoN.realize_sentence σ).mp
        ((E.subtype.map_sentence σ).mpr (toMSStructure_models_henkinAxioms H₀ σ hσ))),
    have _ := hEcnt .ind; Countable.of_equiv _ (eN .ind), fun k ↦ by
      have _ := hEcnt (.rel k); have _ := Countable.of_equiv _ (eN (.rel k))
      exact (Set.countable_range (msExtMap (L := L) (N := N) k)).to_subtype,
    fun Φ hΦ ↦ (ofMSStructure_modelsSentence_iff N _ Φ).mpr <| (isoN.realize_sentence _).mp
      ((E.subtype.map_sentence _).mpr ((toMSStructure_models_translateSentence_iff H₀ Φ).mpr
        (hM₀ Φ hΦ)))⟩
/-! #### Countable Non-Standard Henkin Models of `PA₂` and `RCOF₂` -/
private def soOnLHom {L L' : FirstOrder.Language.{u, v}} (ϕ : L →ᴸ L') {α β} :
    ∀ {Γ}, SOBoundedFormula L α β Γ → SOBoundedFormula L' α β Γ
  | _, .falsum => .falsum | _, .equal t₁ t₂ => .equal (ϕ.onTerm t₁) (ϕ.onTerm t₂)
  | _, .rel R ts => .rel (ϕ.onRelation R) (fun i ↦ ϕ.onTerm (ts i))
  | _, .predApp k X ts => .predApp k X (fun i ↦ ϕ.onTerm (ts i))
  | _, .imp φ₁ φ₂ => (soOnLHom ϕ φ₁).imp (soOnLHom ϕ φ₂)
  | _, .all₁ φ => (soOnLHom ϕ φ).all₁ | _, .all₂ k φ => (soOnLHom ϕ φ).all₂ k
open SOBoundedFormula in
private lemma realize_soOnLHom {L L' : Language.{u, v}} (ϕ : L →ᴸ L') {M : Type w}
    {sL : L.Structure M} {sL' : L'.Structure M} [@Language.LHom.IsExpansionOn L L' ϕ M sL sL']
    {α β} (D : ∀ k, Set (Set (Fin k → M))) (v : α → M) (V : ∀ k, β k → Set (Fin k → M)) :
    ∀ {Γ} (φ : SOBoundedFormula L α β Γ) (xs : ∀ ⦃s⦄, BVar Γ s → FullSortCarrier M s),
      @RealizeH L' α β M sL' D Γ (soOnLHom ϕ φ) v V xs ↔ @RealizeH L α β M sL D Γ φ v V xs := by
  let _ : L.Structure M := sL; let _ : L'.Structure M := sL'
  intro Γ φ; induction φ with
  | falsum => exact fun _ ↦ Iff.rfl
  | equal _ _ => exact fun _ ↦ by simp only [soOnLHom, realizeH_equal, ϕ.realize_onTerm]
  | rel _ _ => exact fun _ ↦ by simp only [soOnLHom, realizeH_rel, ϕ.realize_onTerm,
    ϕ.map_onRelation]
  | predApp _ _ _ => exact fun _ ↦ by simp only [soOnLHom, realizeH_predApp, ϕ.realize_onTerm]
  | imp _ _ ih₁ ih₂ => exact fun xs ↦ imp_congr (ih₁ xs) (ih₂ xs)
  | all₁ _ ih => exact fun xs ↦ forall_congr' fun _ ↦ ih _
  | all₂ _ _ ih => exact fun xs ↦ forall_congr' fun _ ↦ imp_congr Iff.rfl (ih _)
private def pNumTerm : ℕ → peanoSOLang.Term (Empty ⊕ BVar ([] : List SOSort) SOSort.ind)
  | 0 => pZero | n + 1 => pSucc (pNumTerm n)
private lemma realize_pNumTerm {M : Type w} [peanoSOLang.Structure M]
    (v : Empty ⊕ BVar ([] : List SOSort) SOSort.ind → M) :
    ∀ n, (pNumTerm n).realize v = peanoNumeral M n
  | 0 => realize_pZero v | n + 1 => by rw [pNumTerm, realize_pSucc, realize_pNumTerm]; rfl
/-- Unconditional witness: a **countable non-standard Henkin model** of `PA₂` with an element
distinct from every standard numeral `S^n(0)`. -/
theorem countable_nonstandard_henkin_PA2_witness :
    ∃ (M : Type) (H : HenkinSecondOrderStructure peanoSOLang M),
      Countable M ∧ (∀ k : ℕ, Countable (H.relDom k)) ∧ H.ModelsTheory pa2Theory ∧
      ∃ c : M, ∀ n : ℕ, c ≠ @peanoNumeral M H.toStructure n := by
  let Lc : FirstOrder.Language.{0, 0} :=
    ⟨fun | 0 => Bool | 1 => Unit | _ + 2 => Empty, fun _ ↦ Empty⟩
  let ϕ : peanoSOLang →ᴸ Lc :=
    ⟨fun {n} f ↦ match n, f with | 0, () => false | 1, () => () | _ + 2, f => f.elim,
     fun {_} r ↦ r.elim⟩
  let natC (c : ℕ) : Lc.Structure ℕ :=
    ⟨fun {n} f x ↦ match n, f with
      | 0, false => 0 | 0, true => c | 1, () => Nat.succ (x 0) | _ + 2, f => f.elim,
     fun {_} r _ ↦ r.elim⟩
  let neNum (n : ℕ) : SOSentence Lc := .not (.equal (.func (l :=
    0) true Fin.elim0) (ϕ.onTerm (pNumTerm n)))
  let T : SOTheory Lc := (soOnLHom ϕ '' pa2Theory) ∪ Set.range neNum
  have hexp (c : ℕ) : @FirstOrder.Language.LHom.IsExpansionOn peanoSOLang Lc ϕ ℕ
      natPeanoStructure (natC c) :=
    @FirstOrder.Language.LHom.IsExpansionOn.mk peanoSOLang Lc ϕ ℕ natPeanoStructure (natC c)
      (fun {n} f _ ↦ match n, f with | 0, () => rfl | 1, () => rfl | _ + 2, f => f.elim)
      (fun {_} r _ ↦ r.elim)
  have hreal (c n : ℕ) : @FullSOStructure.ModelsSentence Lc ℕ ⟨natC c⟩ (neNum n) ↔ c ≠ n := by
    let _ : peanoSOLang.Structure ℕ := natPeanoStructure; let _ : Lc.Structure ℕ := natC c
    have _ : ϕ.IsExpansionOn ℕ := hexp c
    have hnat : ∀ m : ℕ, peanoNumeral ℕ m = m := Nat.rec rfl fun _ ↦ congrArg Nat.succ
    simp only [FullSOStructure.ModelsSentence, neNum, SOBoundedFormula.realizeH_not,
      SOBoundedFormula.realizeH_equal, ϕ.realize_onTerm, realize_pNumTerm, hnat]; rfl
  have hne_inj : Function.Injective neNum := fun m n heq ↦ by
    by_contra hne; exact (hreal n n).mp (heq ▸ (hreal n m).mpr (Ne.symm hne)) rfl
  obtain ⟨M₀, H₀, hM₀⟩ : IsHenkinSatisfiable T := (henkin_compactness T).mpr fun F hFT ↦ by
    classical
    let idx (Φ : SOSentence Lc) := if h : ∃ n, neNum n = Φ then Classical.choose h else 0
    let N : ℕ := 1 + F.sup idx
    let _ : peanoSOLang.Structure ℕ := natPeanoStructure; let _ : Lc.Structure ℕ := natC N
    have _ : ϕ.IsExpansionOn ℕ := hexp N
    refine ⟨ℕ, HenkinSecondOrderStructure.ofFull ⟨natC N⟩, fun Φ hΦ ↦ ?_⟩
    rw [fullSOStructure_toHenkin]; rcases hFT hΦ with ⟨Ψ, hΨ, rfl⟩ | ⟨n, rfl⟩
    · exact (realize_soOnLHom ϕ _ _ _ Ψ _).mpr (nat_fullPA2_witness Ψ hΨ)
    · have hm : ∃ m, neNum m = neNum n := ⟨n, rfl⟩
      have hs : n ≤ F.sup idx := by
        simpa [idx, dite_eq_left hm, hne_inj (Classical.choose_spec hm)] using
          Finset.le_sup (f := idx) hΦ
      exact (hreal N n).mpr (Nat.ne_of_gt (by omega))
  have _ : ∀ n, Countable (Lc.Functions n) := fun
    | 0 => inferInstanceAs (Countable Bool) | 1 => inferInstanceAs (Countable Unit)
    | _ + 2 => inferInstanceAs (Countable Empty)
  have _ : ∀ n, Countable (Lc.Relations n) := fun _ ↦ inferInstanceAs (Countable Empty)
  obtain ⟨M, H, hMcnt, hDcnt, hM⟩ := henkin_downward_lowenheim_skolem H₀ hM₀
  let _ : Lc.Structure M := H.toStructure; let _ : peanoSOLang.Structure M := ϕ.reduct M
  have _ : ϕ.IsExpansionOn M := FirstOrder.Language.LHom.isExpansionOn_reduct ϕ M
  refine ⟨M, ⟨ϕ.reduct M, H.relDom, fun k Γ φ ps hps ↦ by
    convert H.comprehension k Γ (soOnLHom ϕ φ) ps hps using 1
    ext t; exact (realize_soOnLHom ϕ H.relDom _ _ φ _).symm⟩,
    hMcnt, hDcnt, fun Ψ hΨ ↦ (realize_soOnLHom ϕ _ _ _ Ψ _).mp (hM _ (Or.inl ⟨Ψ, hΨ, rfl⟩)),
    FirstOrder.Language.Structure.funMap (L := Lc) (n := 0) true Fin.elim0, fun n heq ↦ ?_⟩
  have hne := hM (neNum n) (Or.inr ⟨n, rfl⟩)
  simp only [HenkinSecondOrderStructure.ModelsSentence, neNum, SOBoundedFormula.realizeH_not,
    SOBoundedFormula.realizeH_equal, ϕ.realize_onTerm, realize_pNumTerm] at hne
  exact hne (Eq.trans (congrArg (FirstOrder.Language.Structure.funMap (L := Lc) (n := 0) true)
    (funext fun i ↦ i.elim0)) heq)
/-- Countable Henkin model of `RCOF₂` via `real_fullRCOF2_witness` and downward Löwenheim–Skolem. -/
theorem countable_henkin_RCOF2_witness :
    ∃ (F : Type) (H : HenkinSecondOrderStructure orderedFieldSOLang F),
      Countable F ∧ (∀ k : ℕ, Countable (H.relDom k)) ∧ H.ModelsTheory rcof2Theory := by
  have _ : ∀ n, Countable (orderedFieldSOLang.Functions n) := fun
    | 0 | 2 => inferInstanceAs (Countable (Fin 2)) | 1 | _ + 3 => inferInstanceAs (Countable Empty)
  have _ : ∀ n, Countable (orderedFieldSOLang.Relations n) := fun
    | 2 => inferInstanceAs (Countable Unit) | 0 | 1 | _ + 3 => inferInstanceAs (Countable Empty)
  exact henkin_downward_lowenheim_skolem
    (HenkinSecondOrderStructure.ofFull ⟨orderedFieldStructureOfField ℝ⟩)
    ((fullSOStructure_toHenkin_theory _ _).mpr real_fullRCOF2_witness)
/-! #### Non-Compactness of Full Second-Order Semantics -/
/-- Second-order Dedekind-finiteness sentence over `FirstOrder.Language.empty`. -/
def finiteSentence : SOSentence Language.empty :=
  let u0 {Γ} : Language.empty.Term (Empty ⊕ BVar (SOSort.ind :: Γ) SOSort.ind) := .var (.inr .zero)
  let u1 {Γ s} : Language.empty.Term (Empty ⊕ BVar (s :: SOSort.ind :: Γ) SOSort.ind) :=
    .var (.inr (.succ .zero))
  let u2 {Γ s₁ s₂} : Language.empty.Term (Empty ⊕ BVar (s₁ :: s₂ :: SOSort.ind :: Γ) SOSort.ind) :=
    .var (.inr (.succ (.succ .zero)))
  let r2 : BVar [SOSort.ind, SOSort.ind, SOSort.rel 2] (SOSort.rel 2) := .succ (.succ .zero)
  .all₂ 2 (.imp (.and (.all₁ (.ex₁ (.predApp 2 (.inr r2) ![u1, u0])))
    (.and (.all₁ (.all₁ (.all₁ (.imp (.and (.predApp 2 (.inr (.succ r2)) ![u2, u1])
        (.predApp 2 (.inr (.succ r2)) ![u2, u0])) (.equal u1 u0)))))
      (.all₁ (.all₁ (.all₁ (.imp (.and (.predApp 2 (.inr (.succ r2)) ![u2, u0])
        (.predApp 2 (.inr (.succ r2)) ![u1, u0])) (.equal u2 u1)))))))
    (.all₁ (.ex₁ (.predApp 2 (.inr r2) ![u0, u1]))))
private def soExList {L : Language.{u, v}} :
    ∀ {k : ℕ}, SOBoundedFormula L Empty (fun _ ↦ Empty) (List.replicate k SOSort.ind) → SOSentence L
  | 0, φ => φ | _ + 1, φ => soExList φ.ex₁
private lemma realize_soExList {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (D : ∀ k, Set (Set (Fin k → M))) :
    ∀ {k : ℕ} (φ : SOBoundedFormula L Empty (fun _ ↦ Empty) (List.replicate k SOSort.ind)),
      (soExList φ).RealizeH D Empty.elim (fun _ ↦ Empty.elim) BVar.elimNil ↔
        ∃ t : Fin k → M, φ.RealizeH D Empty.elim (fun _ ↦ Empty.elim)
          (fun ⦃s⦄ u ↦ bvarOfFinInd t s u)
  | 0, φ => ⟨fun h ↦ ⟨Fin.elim0, Eq.mp (congrArg _ (by funext _ u; cases u)) h⟩,
      fun ⟨_, h⟩ ↦ Eq.mp (congrArg _ (by funext _ u; cases u)) h⟩
  | _ + 1, φ => by
    rw [soExList, realize_soExList]; simp only [SOBoundedFormula.realize_ex₁]
    exact ⟨fun ⟨t, x, hx⟩ ↦ ⟨Fin.cons x t, Eq.mp (congrArg _ (by funext _ u; cases u <;> rfl)) hx⟩,
      fun ⟨t, ht⟩ ↦ ⟨Fin.tail t, t 0, Eq.mp (congrArg _ (by funext _ u; cases u <;> rfl)) ht⟩⟩
private def conjList {L : Language.{u, v}} {Γ} :
    List (SOBoundedFormula L Empty (fun _ ↦ Empty) Γ) → SOBoundedFormula L Empty (fun _ ↦ Empty) Γ
  | [] => .top | φ :: ps => φ.and (conjList ps)
private lemma realize_conjList {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (D : ∀ k, Set (Set (Fin k → M))) {Γ}
    (xs : ∀ ⦃s⦄, BVar Γ s → SOBoundedFormula.FullSortCarrier M s)
    (l : List (SOBoundedFormula L Empty (fun _ ↦ Empty) Γ)) :
    (conjList l).RealizeH D Empty.elim (fun _ ↦ Empty.elim) xs ↔
      ∀ φ ∈ l, φ.RealizeH D Empty.elim (fun _ ↦ Empty.elim) xs := by
  induction l with | nil => simp [conjList] | cons _ _ ih => simp [conjList, ih]
/-- Sentence expressing that the domain has at least `n` distinct elements. -/
def atLeastNSentence (n : ℕ) : SOSentence Language.empty :=
  soExList (conjList ((List.finRange n).flatMap fun i ↦
    ((List.finRange n).filter (i ≠ ·)).map fun j ↦
      SOBoundedFormula.not (.equal (.var (.inr (finToBVarReplicate SOSort.ind i)))
        (.var (.inr (finToBVarReplicate SOSort.ind j))))))
/-- Canonical `FirstOrder.Language.empty`-structure on any type `M`. -/
def emptySOStructure (M : Type w) : FullSOStructure Language.empty M :=
  ⟨⟨fun f _ ↦ f.elim, fun r _ ↦ r.elim⟩⟩
/-- Full second-order satisfaction of `finiteSentence` characterizes finiteness of `M`. -/
theorem modelsFull_finiteSentence_iff (M : Type w) :
    (emptySOStructure M).ModelsSentence finiteSentence ↔ Finite M := by
  let _ : Language.empty.Structure M := (emptySOStructure M).toStructure
  have hpair : ∀ {Γ} (t₁ t₂ : Language.empty.Term (Empty ⊕ BVar Γ SOSort.ind))
      (v : Empty ⊕ BVar Γ SOSort.ind → M),
      (fun i : Fin 2 ↦ (![t₁, t₂] i).realize v) = ![t₁.realize v, t₂.realize v] :=
    fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl
  simp only [FullSOStructure.ModelsSentence, finiteSentence, SOBoundedFormula.realize_all₂,
    Set.mem_univ, true_implies, SOBoundedFormula.realizeH_imp, SOBoundedFormula.realizeH_and,
    SOBoundedFormula.realize_all₁, SOBoundedFormula.realize_ex₁, SOBoundedFormula.realizeH_predApp,
    SOBoundedFormula.realizeH_equal, hpair, Language.Term.realize_var]
  constructor
  · intro h; by_contra hinf; have _ : Infinite M := not_finite_iff_infinite.mp hinf
    let ι : ℕ ↪ M := Infinite.natEmbedding M; classical
    let f (x : M) := if hx : ∃ n, ι n = x then ι (Classical.choose hx + 1) else x
    have hf_inj : Function.Injective f := fun x₁ x₂ hfx ↦ by
      by_cases h1 : ∃ n, ι n = x₁ <;> by_cases h2 : ∃ n, ι n = x₂
      · simp only [f, dite_eq_left h1, dite_eq_left h2] at hfx
        rw [← Classical.choose_spec h1, ← Classical.choose_spec h2, Nat.succ.inj (ι.injective hfx)]
      · simp only [f, dite_eq_left h1, dite_eq_right h2] at hfx; exact absurd ⟨_, hfx⟩ h2
      · simp only [f, dite_eq_right h1, dite_eq_left h2] at hfx; exact absurd ⟨_, hfx.symm⟩ h1
      · simpa [f, dite_eq_right h1, dite_eq_right h2] using hfx
    obtain ⟨x, hx⟩ := h { t | f (t 0) = t 1 } ⟨fun x ↦ ⟨f x, rfl⟩,
      fun _ _ _ ⟨h1, h2⟩ ↦ h1.symm.trans h2, fun _ _ _ ⟨h1, h2⟩ ↦ hf_inj (h1.trans h2.symm)⟩ (ι 0)
    change f x = ι 0 at hx; by_cases h1 : ∃ n, ι n = x
    · simp only [f, dite_eq_left h1] at hx; exact Nat.succ_ne_zero _ (ι.injective hx)
    · simp only [f, dite_eq_right h1] at hx; exact h1 ⟨0, hx.symm⟩
  · intro _ R ⟨htot, _, hinj⟩; classical
    let _ : Fintype M := Fintype.ofFinite M; let f (x : M) := Classical.choose (htot x)
    have hm (x : M) : ![x, f x] ∈ R := Classical.choose_spec (htot x)
    have hs : Function.Surjective f := Finite.injective_iff_surjective.mp
      fun x₁ x₂ heq ↦ hinj x₁ x₂ (f x₁) ⟨hm x₁, heq ▸ hm x₂⟩
    intro y; obtain ⟨x, rfl⟩ := hs y; exact ⟨x, hm x⟩
/-- Full second-order satisfaction of `atLeastNSentence n` holds iff `Nonempty (Fin n ↪ M)`. -/
theorem modelsFull_atLeastNSentence_iff (M : Type w) (n : ℕ) :
    (emptySOStructure M).ModelsSentence (atLeastNSentence n) ↔ Nonempty (Fin n ↪ M) := by
  let _ : Language.empty.Structure M := (emptySOStructure M).toStructure
  have hb : ∀ {k : ℕ} (t : Fin k → M) (i : Fin k),
      bvarOfFinInd t SOSort.ind (finToBVarReplicate SOSort.ind i) = t i := fun {k} ↦ by
    induction k with
    | zero => exact fun _ i ↦ i.elim0
    | succ _ ih => exact fun t i ↦ Fin.cases rfl (fun j ↦ ih (Fin.tail t) j) i
  rw [FullSOStructure.ModelsSentence, atLeastNSentence, realize_soExList]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨⟨t, fun i j hij ↦ ?_⟩⟩, fun ⟨e⟩ ↦ ⟨e, ?_⟩⟩
  · rw [realize_conjList] at ht; by_contra hne
    exact (ht (SOBoundedFormula.not (.equal (.var (.inr (finToBVarReplicate SOSort.ind i)))
      (.var (.inr (finToBVarReplicate SOSort.ind j))))) (by
        simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq]; exact ⟨i, j, hne, rfl⟩)) (by simpa [hb] using hij)
  · rw [realize_conjList]; intro φ hφ
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hφ
    rcases hφ with ⟨i, j, hne, rfl⟩; simpa [hb] using fun h ↦ hne (e.injective h)
/-- Unconditional witness: `Fin (n + 1)` models `finiteSentence` and `atLeastNSentence k`. -/
theorem fin_fullModel_witness (n : ℕ) :
    (emptySOStructure (Fin (n + 1))).ModelsSentence finiteSentence ∧
      ∀ k ≤ n + 1, (emptySOStructure (Fin (n + 1))).ModelsSentence (atLeastNSentence k) :=
  ⟨(modelsFull_finiteSentence_iff _).mpr inferInstance, fun _ hk ↦
    (modelsFull_atLeastNSentence_iff _ _).mpr ⟨⟨Fin.castLE hk, Fin.castLE_injective hk⟩⟩⟩
/-- **Non-Compactness of Full Second-Order Semantics**: `insert finiteSentence (range atLeastN)`
is finitely satisfiable in full semantics, yet admits no full model in any universe. -/
theorem fullSecondOrder_not_compact :
    let T : SOTheory Language.empty := insert finiteSentence (Set.range atLeastNSentence)
    (∀ F : Finset (SOSentence Language.empty), (F : SOTheory Language.empty) ⊆ T →
        ∃ (n : ℕ), (emptySOStructure (Fin (n + 1))).ModelsTheory (F : SOTheory _)) ∧
      ¬ ∃ (M : Type w) (S : FullSOStructure Language.empty M), S.ModelsTheory T := by
  intro T
  have hat_le m k (heq : atLeastNSentence m = atLeastNSentence k) : k ≤ m := by
    obtain ⟨e⟩ := (modelsFull_atLeastNSentence_iff (Fin m) k).mp
      (heq ▸ (modelsFull_atLeastNSentence_iff (Fin m) m).mpr ⟨Function.Embedding.refl _⟩)
    simpa using Fintype.card_le_of_injective e e.injective
  refine ⟨fun F hFT ↦ ?_, fun ⟨M, S, hM⟩ ↦ ?_⟩
  · classical
    let idx (Φ : SOSentence _) := if h : ∃ k, atLeastNSentence k = Φ then Classical.choose h else 0
    refine ⟨F.sup idx, fun Φ hΦ ↦ ?_⟩; rcases hFT hΦ with rfl | ⟨k, rfl⟩
    · exact (fin_fullModel_witness _).1
    · have hm : ∃ m, atLeastNSentence m = atLeastNSentence k := ⟨k, rfl⟩
      exact (fin_fullModel_witness _).2 k (Nat.le_succ_of_le <| le_trans
        (hat_le _ _ (Classical.choose_spec hm))
        (by simpa [idx, dite_eq_left hm] using Finset.le_sup (f := idx) hΦ))
  · have hS : S = emptySOStructure M := by
      cases S with | mk st => congr 1; cases st; congr 1 <;> (funext _ x; exact x.elim)
    subst hS; have _ : Finite M := (modelsFull_finiteSentence_iff M).mp (hM _ (Set.mem_insert _ _))
    let _ : Fintype M := Fintype.ofFinite M
    obtain ⟨e⟩ := (modelsFull_atLeastNSentence_iff M (Fintype.card M + 1)).mp
      (hM _ (Set.mem_insert_of_mem _ ⟨_, rfl⟩))
    have hc := Fintype.card_le_of_injective e e.injective; simp only [Fintype.card_fin] at hc; omega
end Logic.KleeneGirardHenkin
end
