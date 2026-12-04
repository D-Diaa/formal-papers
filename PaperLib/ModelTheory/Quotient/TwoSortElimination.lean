module

public import PaperLib.ModelTheory.Quotient.TwoSortQuotient

import PaperLib.ModelTheory.Interpretation.CoordinateInterpretation
import PaperLib.ModelTheory.Interpretation.InterpretationBridges
import PaperLib.ModelTheory.Interpretation.InterpretationComposition
import PaperLib.ModelTheory.Interpretation.ParameterizedInterpretation
import PaperLib.ModelTheory.Interpretation.SyntacticInterpretation
import PaperLib.ModelTheory.MultiSorted.Basic
import PaperLib.ModelTheory.MultiSorted.Defs
import PaperLib.ModelTheory.MultiSorted.FragmentBridge
import PaperLib.ModelTheory.MultiSorted.SingleSortedEquiv.Basic
import PaperLib.ModelTheory.MultiSorted.Syntax
import PaperLib.ModelTheory.MultiSorted.SyntacticFragment
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Syntactic Elimination of Definable Quotient Sorts and Elementary Interpretation Transfer

This module establishes syntactic elimination of the definable quotient sort for
`twoSortQuotLang L₂ L₁ d` relative to `twoSortQuotTheory S T₂` (`elimTwoSortSentence` and
`realize_elimTwoSortSentence_iff`), translating every two-sorted sentence into an equivalent
single-sorted base sentence over `L₂`. It also proves elementary transfer for `d`-dimensional
syntactic interpretations (`syntacticInterpretationD_interprets_quotient_of_models_completeTheory`):
whenever `S : L₂.SyntacticInterpretationD L₁ d` interprets a nonempty `L₁`-structure `N₀` inside
`M₀`, every model `M ⊨ L₂.completeTheory M₀` interprets a nonempty quotient `L₁`-structure via `S`.
All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.ModelTheory.Quotient.elimTwoSortSentence`: syntactic translation from
  `(twoSortQuotLang L₂ L₁ d).MSSentence` to `(MSLanguage.ofSingleSorted L₂).MSSentence`.
- `PaperLib.ModelTheory.Quotient.realize_elimTwoSortSentence_iff`: exact semantic equivalence
  of `elimTwoSortSentence S ψ` and `ψ` across every model of `twoSortQuotTheory S T₂`.
- `PaperLib.ModelTheory.Quotient.`
  `syntacticInterpretationD_interprets_quotient_of_models_completeTheory`:
  elementary transfer of `d`-dimensional syntactic interpretations across models of
  `L₂.completeTheory M₀`.
-/

public section

namespace PaperLib.ModelTheory.Quotient

universe u₁ v₁ u₂ v₂ w z₁ w₁ w₂

/-! ### 1. Syntactic Elimination of the Quotient Sort -/


section SortElimination

open FirstOrder FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage


private lemma cast_realize_msTerm {S : Type*} {L : MSLanguage S} {M : S → Type*}
    [L.MSStructure M] {α : S → Type*} (v : ∀ s, α s → M s) {s₁ s₂ : S} (h : s₁ = s₂)
    (t : L.MSTerm α s₁) :
    (cast (congrArg (L.MSTerm α) h) t).realize v = cast (congrArg M h) (t.realize v) := by
  cases h; rfl

private abbrev ElimVar (d : ℕ) (α : Bool → Type z₁) (Γ : List Bool) : Type z₁ :=
  (α false ⊕ BVar Γ false) ⊕ ((α true ⊕ BVar Γ true) × Fin d)

private def elimFalseTermAux {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    {α : Bool → Type z₁} {Γ : List Bool} :
    ∀ {s : Bool}, (twoSortQuotLang L₂ L₁ d).MSTerm (fun r ↦ α r ⊕ BVar Γ r) s →
      s = false → L₂.Term (α false ⊕ BVar Γ false)
  | false, .var x, _ => FirstOrder.Language.Term.var x
  | true, .var _, h => Bool.noConfusion h
  | false, .func (.base f) ts, _ =>
    FirstOrder.Language.Term.func f (fun i ↦ elimFalseTermAux (ts i) rfl)
  | true, .func (.quot _) _, h => Bool.noConfusion h

private def elimFalseTerm {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    {α : Bool → Type z₁} {Γ : List Bool}
    (t : (twoSortQuotLang L₂ L₁ d).MSTerm (fun r ↦ α r ⊕ BVar Γ r) false) :
    L₂.Term (α false ⊕ BVar Γ false) :=
  elimFalseTermAux t rfl

private lemma realize_elimFalseTermAux {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    {M : Bool → Type w} [(twoSortQuotLang L₂ L₁ d).MSStructure M]
    {α : Bool → Type z₁} {Γ : List Bool} (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    ∀ {s : Bool} (t : (twoSortQuotLang L₂ L₁ d).MSTerm (fun r ↦ α r ⊕ BVar Γ r) s)
      (hs : s = false),
      @FirstOrder.Language.Term.realize L₂ (M false) (twoSortBaseStructure L₂ L₁ d M)
          _ (Sum.elim (v false) (@xs false)) (elimFalseTermAux t hs) =
        cast (congrArg M hs) (t.realize (fun s ↦ Sum.elim (v s) (@xs s)))
  | false, .var _, _ => rfl
  | true, .var _, h => Bool.noConfusion h
  | false, .func (.base f) ts, _ => by
    change MSStructure.funMap (L := twoSortQuotLang L₂ L₁ d) (TwoSortFunc.base f)
        (fun i ↦ @FirstOrder.Language.Term.realize L₂ (M false) (twoSortBaseStructure L₂ L₁ d M)
          _ (Sum.elim (v false) (@xs false)) (elimFalseTermAux (ts i) rfl)) =
      MSStructure.funMap (L := twoSortQuotLang L₂ L₁ d) (TwoSortFunc.base f)
        (fun i ↦ (ts i).realize (fun s ↦ Sum.elim (v s) (@xs s)))
    exact congrArg (MSStructure.funMap (L := twoSortQuotLang L₂ L₁ d) (TwoSortFunc.base f))
      (funext fun i ↦ realize_elimFalseTermAux v xs (ts i) rfl)
  | true, .func (.quot _) _, h => Bool.noConfusion h

private lemma realize_elimFalseTerm {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    {M : Bool → Type w} [(twoSortQuotLang L₂ L₁ d).MSStructure M]
    {α : Bool → Type z₁} {Γ : List Bool} (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s)
    (t : (twoSortQuotLang L₂ L₁ d).MSTerm (fun r ↦ α r ⊕ BVar Γ r) false) :
    @FirstOrder.Language.Term.realize L₂ (M false) (twoSortBaseStructure L₂ L₁ d M)
        _ (Sum.elim (v false) (@xs false)) (elimFalseTerm t) =
      t.realize (fun s ↦ Sum.elim (v s) (@xs s)) :=
  realize_elimFalseTermAux v xs t rfl

private noncomputable def elimTrueTermGraphAux {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁,
    v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) {α : Bool → Type z₁} {Γ : List Bool} :
    ∀ {s : Bool}, (twoSortQuotLang L₂ L₁ d).MSTerm (fun r ↦ α r ⊕ BVar Γ r) s →
      s = true → L₂.Formula (ElimVar d α Γ ⊕ Fin d)
  | false, .var _, h => Bool.noConfusion h
  | true, .var u, _ =>
    FirstOrder.Language.Formula.relabel
      (fun p : Fin 2 × Fin d ↦ Fin.cases (Sum.inl (Sum.inr (u, p.2))) (fun _ ↦ Sum.inr p.2) p.1)
      S.eqFormula
  | false, .func (.base _) _, h => Bool.noConfusion h
  | true, .func (.quot (n := m) f) ts, _ =>
    ((FirstOrder.Language.Formula.iInf fun i : Fin m ↦
        FirstOrder.Language.Formula.relabel (fun j : Fin d ↦ Sum.inr (i, j)) S.domFormula ⊓
          FirstOrder.Language.Formula.relabel
            (Sum.elim (Sum.inl ∘ Sum.inl) (fun j : Fin d ↦ Sum.inr (i, j)))
            (elimTrueTermGraphAux S (ts i) rfl)) ⊓
      FirstOrder.Language.Formula.relabel
        (fun p : (Fin m ⊕ Fin 1) × Fin d ↦
          Sum.elim (fun i : Fin m ↦ Sum.inr (i, p.2))
            (fun _ : Fin 1 ↦ Sum.inl (Sum.inr p.2)) p.1)
        (S.funFormula f)).iExs (Fin m × Fin d)

private noncomputable def elimTrueTermGraph {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁,
    v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) {α : Bool → Type z₁} {Γ : List Bool}
    (t : (twoSortQuotLang L₂ L₁ d).MSTerm (fun r ↦ α r ⊕ BVar Γ r) true) :
    L₂.Formula (ElimVar d α Γ ⊕ Fin d) :=
  elimTrueTermGraphAux S t rfl

private lemma realize_elimTrueTermGraphAux {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    {S : L₂.SyntacticInterpretationD L₁ d} {T₂ : L₂.Theory}
    {M : MSStruct (twoSortQuotLang L₂ L₁ d)} (hM : M.Models (twoSortQuotTheory S T₂))
    {α : Bool → Type z₁} {Γ : List Bool} (v : ∀ s, α s → M.carrier s)
    (xs : ∀ ⦃s⦄, BVar Γ s → M.carrier s)
    (rep : (α true ⊕ BVar Γ true) → Fin d → M.carrier false)
    (hrep : ∀ u, projCons (rep u) (Sum.elim (v true) (@xs true) u) ∈
      MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj) :
    ∀ {s : Bool} (t : (twoSortQuotLang L₂ L₁ d).MSTerm (fun r ↦ α r ⊕ BVar Γ r) s)
      (hs : s = true) (yv : Fin d → M.carrier false) (q_y : M.carrier true),
      projCons yv q_y ∈ MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj →
      let _ := twoSortBaseStructure L₂ L₁ d M.carrier
      (elimTrueTermGraphAux S t hs).Realize
          (Sum.elim (Sum.elim (Sum.elim (v false) (@xs false))
            (fun p : (α true ⊕ BVar Γ true) × Fin d ↦ rep p.1 p.2)) yv) ↔
        cast (congrArg M.carrier hs) (t.realize (fun s ↦ Sum.elim (v s) (@xs s))) = q_y
  | false, .var _, h, _, _, _ => Bool.noConfusion h
  | true, .var u, _, yv, q_y, hy => by
    let _ := twoSortBaseStructure L₂ L₁ d M.carrier
    obtain ⟨_, _, _, _, heq, _, _⟩ := (models_twoSortQuotTheory_iff S T₂ M).mp hM
    simp only [elimTrueTermGraphAux, FirstOrder.Language.Formula.realize_relabel,
      MSTerm.realize_var]
    have hcomp :
        (Sum.elim (Sum.elim (Sum.elim (v false) (@xs false))
          (fun p : (α true ⊕ BVar Γ true) × Fin d ↦ rep p.1 p.2)) yv ∘
          fun p : Fin 2 × Fin d ↦
            Fin.cases (Sum.inl (Sum.inr (u, p.2))) (fun _ ↦ Sum.inr p.2) p.1) =
        Function.uncurry (Fin.cases (rep u) (fun _ ↦ yv)) := by
      ext ⟨i, _⟩; exact Fin.cases rfl (fun k ↦ by cases Subsingleton.elim k 0; rfl) i
    rw [FirstOrder.Language.Formula.Realize, hcomp]
    exact (heq (rep u) yv _ q_y (hrep u) hy).symm
  | false, .func (.base _) _, h, _, _, _ => Bool.noConfusion h
  | true, .func (.quot (n := m) f) ts, _, yv, q_y, hy => by
    let _ := twoSortBaseStructure L₂ L₁ d M.carrier
    let _ := twoSortQuotStructure L₂ L₁ d M.carrier
    obtain ⟨_, _, htot, hsurj, _, hfun, _⟩ := (models_twoSortQuotTheory_iff S T₂ M).mp hM
    simp only [elimTrueTermGraphAux, FirstOrder.Language.Formula.realize_iExs,
      FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_iInf,
      FirstOrder.Language.Formula.realize_relabel]
    have h1 (w : Fin m × Fin d → M.carrier false) (i : Fin m) :
        (Sum.elim (Sum.elim (Sum.elim (Sum.elim (v false) (@xs false))
          (fun p : (α true ⊕ BVar Γ true) × Fin d ↦ rep p.1 p.2)) yv)
          w ∘ Sum.elim (Sum.inl ∘ Sum.inl) (fun j ↦ Sum.inr (i, j))) =
        Sum.elim (Sum.elim (Sum.elim (v false) (@xs false))
          (fun p : (α true ⊕ BVar Γ true) × Fin d ↦ rep p.1 p.2))
          (fun j ↦ w (i, j)) := by ext (_ | _) <;> rfl
    have h2 (w : Fin m × Fin d → M.carrier false) :
        (Sum.elim (Sum.elim (Sum.elim (Sum.elim (v false) (@xs false))
          (fun p : (α true ⊕ BVar Γ true) × Fin d ↦ rep p.1 p.2)) yv)
          w ∘ fun p : (Fin m ⊕ Fin 1) × Fin d ↦
            Sum.elim (fun i ↦ Sum.inr (i, p.2)) (fun _ ↦ Sum.inl (Sum.inr p.2)) p.1) =
        Function.uncurry (Sum.elim (fun i j ↦ w (i, j)) (fun _ ↦ yv)) := by
      ext ⟨p, _⟩; cases p with | inl _ => rfl | inr k => cases Subsingleton.elim k 0; rfl
    refine ⟨fun ⟨w, hw1, hw2⟩ ↦ ?_, fun hval ↦ ?_⟩
    · have hdom_w : ∀ i : Fin m,
          S.domFormula.Realize (fun j ↦ w (i, j)) default := fun i ↦ by
        simpa [FirstOrder.Language.Formula.Realize, Function.comp_def] using (hw1 i).1
      choose q hq using fun i : Fin m ↦ htot (fun j ↦ w (i, j)) (hdom_w i)
      have hts : (fun i ↦ (ts i).realize (fun s ↦ Sum.elim (v s) (@xs s))) = q :=
        funext fun i ↦ (realize_elimTrueTermGraphAux hM v xs rep hrep (ts i) rfl
          (fun j ↦ w (i, j)) (q i) (hq i)).mp
          (by have := (hw1 i).2; rwa [h1 w i] at this)
      rw [FirstOrder.Language.Formula.Realize, h2 w] at hw2
      change FirstOrder.Language.Structure.funMap f _ = q_y
      rw [hts]; exact (hfun f (fun i j ↦ w (i, j)) yv q q_y hq hy).mpr hw2
    · choose w hw_dom hw_proj using fun i : Fin m ↦
        hsurj ((ts i).realize (fun s ↦ Sum.elim (v s) (@xs s)))
      refine ⟨fun p ↦ w p.1 p.2, fun i ↦ ⟨by
          simpa [FirstOrder.Language.Formula.Realize, Function.comp_def] using hw_dom i, ?_⟩, ?_⟩
      · rw [h1 _ i]
        exact (realize_elimTrueTermGraphAux hM v xs rep hrep (ts i) rfl (w i) _ (hw_proj i)).mpr rfl
      · rw [FirstOrder.Language.Formula.Realize, h2 _]
        exact (hfun f w yv (fun i ↦ (ts i).realize (fun s ↦ Sum.elim (v s) (@xs s)))
          q_y hw_proj hy).mp hval

private lemma realize_elimTrueTermGraph {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    {S : L₂.SyntacticInterpretationD L₁ d} {T₂ : L₂.Theory}
    {M : MSStruct (twoSortQuotLang L₂ L₁ d)} (hM : M.Models (twoSortQuotTheory S T₂))
    {α : Bool → Type z₁} {Γ : List Bool} (v : ∀ s, α s → M.carrier s)
    (xs : ∀ ⦃s⦄, BVar Γ s → M.carrier s)
    (rep : (α true ⊕ BVar Γ true) → Fin d → M.carrier false)
    (hrep : ∀ u, projCons (rep u) (Sum.elim (v true) (@xs true) u) ∈
      MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj)
    (t : (twoSortQuotLang L₂ L₁ d).MSTerm (fun r ↦ α r ⊕ BVar Γ r) true)
    (yv : Fin d → M.carrier false) (q_y : M.carrier true)
    (hy : projCons yv q_y ∈ MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj) :
    let _ := twoSortBaseStructure L₂ L₁ d M.carrier
    (elimTrueTermGraph S t).Realize
        (Sum.elim (Sum.elim (Sum.elim (v false) (@xs false))
          (fun p : (α true ⊕ BVar Γ true) × Fin d ↦ rep p.1 p.2)) yv) ↔
      t.realize (fun s ↦ Sum.elim (v s) (@xs s)) = q_y :=
  realize_elimTrueTermGraphAux hM v xs rep hrep t rfl yv q_y hy

private def liftElimFalse {d : ℕ} {α : Bool → Type z₁} {Γ : List Bool} :
    ElimVar d α (false :: Γ) → ElimVar d α Γ ⊕ Unit
  | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl (Sum.inl a))
  | Sum.inl (Sum.inr .zero) => Sum.inr ()
  | Sum.inl (Sum.inr (.succ u)) => Sum.inl (Sum.inl (Sum.inr u))
  | Sum.inr (Sum.inl a, j) => Sum.inl (Sum.inr (Sum.inl a, j))
  | Sum.inr (Sum.inr (.succ u), j) => Sum.inl (Sum.inr (Sum.inr u, j))

private def liftElimTrue {d : ℕ} {α : Bool → Type z₁} {Γ : List Bool} :
    ElimVar d α (true :: Γ) → ElimVar d α Γ ⊕ Fin d
  | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl (Sum.inl a))
  | Sum.inl (Sum.inr (.succ u)) => Sum.inl (Sum.inl (Sum.inr u))
  | Sum.inr (Sum.inl a, j) => Sum.inl (Sum.inr (Sum.inl a, j))
  | Sum.inr (Sum.inr .zero, j) => Sum.inr j
  | Sum.inr (Sum.inr (.succ u), j) => Sum.inl (Sum.inr (Sum.inr u, j))

private noncomputable def elimTwoSortBoundedFormula {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁,
    v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) {α : Bool → Type z₁} :
    ∀ {Γ : List Bool}, (twoSortQuotLang L₂ L₁ d).MSBoundedFormula α Γ →
      L₂.Formula (ElimVar d α Γ)
  | _, .falsum => ⊥
  | _, .equal (s := false) t₁ t₂ =>
    FirstOrder.Language.Formula.relabel Sum.inl
      ((elimFalseTerm t₁).equal (elimFalseTerm t₂))
  | _, .equal (s := true) t₁ t₂ =>
    FirstOrder.Language.Formula.iExs (Fin d)
      (FirstOrder.Language.Formula.relabel Sum.inr S.domFormula ⊓
        (elimTrueTermGraph S t₁ ⊓ elimTrueTermGraph S t₂))
  | _, .rel (.base r) ts =>
    FirstOrder.Language.Formula.relabel Sum.inl
      (FirstOrder.Language.Relations.formula r (fun i ↦ elimFalseTerm (ts i)))
  | _, .rel (.quot (n := m) r) ts =>
    FirstOrder.Language.Formula.iExs (Fin m × Fin d)
      ((FirstOrder.Language.Formula.iInf fun i : Fin m ↦
          FirstOrder.Language.Formula.relabel (fun j : Fin d ↦ Sum.inr (i, j)) S.domFormula ⊓
            FirstOrder.Language.Formula.relabel
              (Sum.elim Sum.inl (fun j : Fin d ↦ Sum.inr (i, j)))
              (elimTrueTermGraph S (ts i))) ⊓
        FirstOrder.Language.Formula.relabel Sum.inr (S.relFormula r))
  | _, .rel .proj ts =>
    let tArgs : Fin d → L₂.Term (ElimVar d α _) :=
      fun i ↦ (elimFalseTerm (projInit ts i)).relabel Sum.inl
    let tQ := projLast ts
    S.domFormula.subst tArgs ⊓
      FirstOrder.Language.Formula.iExs (Fin d)
        (FirstOrder.Language.Formula.relabel Sum.inr S.domFormula ⊓ elimTrueTermGraph S tQ ⊓
          S.eqFormula.subst (fun p : Fin 2 × Fin d ↦
            Fin.cases ((tArgs p.2).relabel Sum.inl)
              (fun _ ↦ FirstOrder.Language.Term.var (Sum.inr p.2)) p.1))
  | _, .imp φ₁ φ₂ =>
    (elimTwoSortBoundedFormula S φ₁).imp (elimTwoSortBoundedFormula S φ₂)
  | _, .all false θ =>
    FirstOrder.Language.Formula.iAlls Unit
      (FirstOrder.Language.Formula.relabel liftElimFalse (elimTwoSortBoundedFormula S θ))
  | _, .all true θ =>
    FirstOrder.Language.Formula.iAlls (Fin d)
      ((FirstOrder.Language.Formula.relabel Sum.inr S.domFormula).imp
        (FirstOrder.Language.Formula.relabel liftElimTrue (elimTwoSortBoundedFormula S θ)))

private lemma realize_elimTwoSortBoundedFormula {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁,
    v₁}} {d : ℕ}
    {S : L₂.SyntacticInterpretationD L₁ d} {T₂ : L₂.Theory}
    {M : MSStruct (twoSortQuotLang L₂ L₁ d)} (hM : M.Models (twoSortQuotTheory S T₂))
    {α : Bool → Type z₁} :
    ∀ {Γ : List Bool} (φ : (twoSortQuotLang L₂ L₁ d).MSBoundedFormula α Γ)
      (v : ∀ s, α s → M.carrier s) (xs : ∀ ⦃s⦄, BVar Γ s → M.carrier s)
      (rep : (α true ⊕ BVar Γ true) → Fin d → M.carrier false),
      (∀ u, projCons (rep u) (Sum.elim (v true) (@xs true) u) ∈
        MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj) →
      let _ := twoSortBaseStructure L₂ L₁ d M.carrier
      (elimTwoSortBoundedFormula S φ).Realize
          (Sum.elim (Sum.elim (v false) (@xs false))
            (fun p : (α true ⊕ BVar Γ true) × Fin d ↦ rep p.1 p.2)) ↔
        φ.Realize v xs := by
  let _ := twoSortBaseStructure L₂ L₁ d M.carrier
  let _ := twoSortQuotStructure L₂ L₁ d M.carrier
  obtain ⟨_, hdom, htot, hsurj, heq, _, hrel⟩ := (models_twoSortQuotTheory_iff S T₂ M).mp hM
  intro Γ φ; induction φ with
  | falsum => intro _ _ _ _; rfl
  | @equal Γ s t₁ t₂ =>
    intro v xs rep hrep
    cases s with
    | false =>
      dsimp only [elimTwoSortBoundedFormula]
      rw [FirstOrder.Language.Formula.realize_relabel,
        FirstOrder.Language.Formula.Realize, FirstOrder.Language.Term.equal,
        FirstOrder.Language.BoundedFormula.realize_bdEqual, MSBoundedFormula.realize_equal]
      simp only [FirstOrder.Language.Term.realize_relabel]
      have hsub :
          (Sum.elim (Sum.elim (Sum.elim (v false) (@xs false))
              (fun p : (α true ⊕ BVar Γ true) × Fin d ↦ rep p.1 p.2) ∘ Sum.inl)
            (default : Fin 0 → M.carrier false) ∘ Sum.inl) =
          Sum.elim (v false) (@xs false) := rfl
      rw [hsub, realize_elimFalseTerm, realize_elimFalseTerm]
    | true =>
      simp only [elimTwoSortBoundedFormula, FirstOrder.Language.Formula.realize_iExs,
        FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_relabel,
        MSBoundedFormula.realize_equal]
      refine ⟨fun ⟨yv, hyd, ht₁, ht₂⟩ ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨q_y, hqy⟩ := htot yv
          (by simpa [FirstOrder.Language.Formula.Realize, Function.comp_def] using hyd)
        exact ((realize_elimTrueTermGraph hM v xs rep hrep t₁ yv q_y hqy).mp ht₁).trans
          ((realize_elimTrueTermGraph hM v xs rep hrep t₂ yv q_y hqy).mp ht₂).symm
      · obtain ⟨yv, hyd, hqy⟩ := hsurj (t₁.realize (fun s ↦ Sum.elim (v s) (@xs s)))
        refine ⟨yv,
          by simpa [FirstOrder.Language.Formula.Realize, Function.comp_def] using hyd,
          (realize_elimTrueTermGraph hM v xs rep hrep t₁ yv _ hqy).mpr rfl,
          (realize_elimTrueTermGraph hM v xs rep hrep t₂ yv _ hqy).mpr h.symm⟩
  | @rel Γ n σ R ts =>
    intro v xs rep hrep
    cases R with
    | base r =>
      dsimp only [elimTwoSortBoundedFormula]
      rw [FirstOrder.Language.Formula.realize_relabel,
        FirstOrder.Language.Formula.Realize, FirstOrder.Language.Relations.formula,
        FirstOrder.Language.Relations.boundedFormula]
      change FirstOrder.Language.Structure.RelMap r _ ↔
        (fun i ↦ (ts i).realize (fun s ↦ Sum.elim (v s) (@xs s))) ∈
          MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) (TwoSortRel.base r)
      simp only [FirstOrder.Language.Term.realize_relabel]
      have hsub :
          (Sum.elim (Sum.elim (Sum.elim (v false) (@xs false))
              (fun p : (α true ⊕ BVar Γ true) × Fin d ↦ rep p.1 p.2) ∘ Sum.inl)
            (default : Fin 0 → M.carrier false) ∘ Sum.inl) =
          Sum.elim (v false) (@xs false) := rfl
      simp_rw [hsub, realize_elimFalseTerm]; rfl
    | quot r =>
      simp only [elimTwoSortBoundedFormula, FirstOrder.Language.Formula.realize_iExs,
        FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_iInf,
        FirstOrder.Language.Formula.realize_relabel]
      have h1 (w : Fin n × Fin d → M.carrier false) (i : Fin n) :
          (Sum.elim (Sum.elim (Sum.elim (v false) (@xs false))
              (fun p : (α true ⊕ BVar Γ true) × Fin d ↦ rep p.1 p.2)) w ∘
            Sum.elim Sum.inl (fun j ↦ Sum.inr (i, j))) =
          Sum.elim (Sum.elim (Sum.elim (v false) (@xs false))
              (fun p : (α true ⊕ BVar Γ true) × Fin d ↦ rep p.1 p.2))
            (fun j ↦ w (i, j)) := by ext (_ | _) <;> rfl
      refine ⟨fun ⟨w, hw1, hw2⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hdom_w : ∀ i : Fin n, S.domFormula.Realize (fun j ↦ w (i, j)) default := fun i ↦ by
          simpa [FirstOrder.Language.Formula.Realize, Function.comp_def] using (hw1 i).1
        choose q hq using fun i : Fin n ↦ htot (fun j ↦ w (i, j)) (hdom_w i)
        have hts : (fun i ↦ (ts i).realize (fun s ↦ Sum.elim (v s) (@xs s))) = q :=
          funext fun i ↦ (realize_elimTrueTermGraph hM v xs rep hrep (ts i) _ (q i) (hq i)).mp
            (by have := (hw1 i).2; rwa [h1 w i] at this)
        change (fun i ↦ (ts i).realize _) ∈
          MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) (TwoSortRel.quot r)
        rw [hts]
        have hw2' : (S.relFormula r).Realize (Function.uncurry (fun i j ↦ w (i, j))) default := by
          have heq_w : (Sum.elim (Sum.elim (Sum.elim (v false) (@xs false))
              (fun p : (α true ⊕ BVar Γ true) × Fin d ↦ rep p.1 p.2)) w ∘ Sum.inr) =
              Function.uncurry (fun i j ↦ w (i, j)) := by ext ⟨i, j⟩; rfl
          rwa [FirstOrder.Language.Formula.Realize, heq_w] at hw2
        exact (hrel r (fun i j ↦ w (i, j)) q hq).mpr hw2'
      · choose w hw_dom hw_proj using fun i : Fin n ↦
          hsurj ((ts i).realize (fun s ↦ Sum.elim (v s) (@xs s)))
        refine ⟨fun p ↦ w p.1 p.2, fun i ↦ ⟨by
          simpa [FirstOrder.Language.Formula.Realize, Function.comp_def] using hw_dom i, ?_⟩, ?_⟩
        · rw [h1 _ i]
          exact (realize_elimTrueTermGraph hM v xs rep hrep (ts i) (w i) _ (hw_proj i)).mpr rfl
        · have heq_w : (Sum.elim (Sum.elim (Sum.elim (v false) (@xs false))
              (fun p : (α true ⊕ BVar Γ true) × Fin d ↦ rep p.1 p.2))
              (fun p : Fin n × Fin d ↦ w p.1 p.2) ∘ Sum.inr) =
              Function.uncurry w := by ext ⟨i, j⟩; rfl
          rw [FirstOrder.Language.Formula.Realize, heq_w]
          exact (hrel r w _ hw_proj).mp h
    | proj =>
      simp only [elimTwoSortBoundedFormula, FirstOrder.Language.Formula.realize_inf,
        FirstOrder.Language.Formula.realize_iExs, FirstOrder.Language.Formula.realize_relabel]
      let xv : Fin d → M.carrier false := fun i ↦ (projInit ts i).realize
        (fun s ↦ Sum.elim (v s) (@xs s))
      have hargs (i : Fin d) :
          ((elimFalseTerm (projInit ts i)).relabel Sum.inl).realize
            (Sum.elim (Sum.elim (v false) (@xs false))
              (fun p : (α true ⊕ BVar Γ true) × Fin d ↦ rep p.1 p.2)) = xv i := by
        simp only [FirstOrder.Language.Term.realize_relabel]
        exact realize_elimFalseTerm v xs (projInit ts i)
      have hargs2 (yv : Fin d → M.carrier false) :
          (fun p : Fin 2 × Fin d ↦
            (Fin.cases (motive := fun _ ↦ L₂.Term _)
              ((elimFalseTerm (projInit ts p.2)).relabel Sum.inl |>.relabel Sum.inl)
              (fun _ ↦ FirstOrder.Language.Term.var (Sum.inr p.2)) p.1).realize
              (Sum.elim (Sum.elim (Sum.elim (v false) (@xs false))
                (fun p : (α true ⊕ BVar Γ true) × Fin d ↦ rep p.1 p.2)) yv)) =
          Function.uncurry (Fin.cases xv (fun _ ↦ yv)) := by
        ext ⟨i, j⟩
        refine Fin.cases ?_ (fun k ↦ by cases Subsingleton.elim k 0; rfl) i
        dsimp only [Fin.cases_zero]
        rw [FirstOrder.Language.Term.realize_relabel]
        exact hargs j
      have hxv_eq : (fun i ↦ (ts i).realize (fun s ↦ Sum.elim (v s) (@xs s))) =
          projCons xv ((projLast ts).realize (fun s ↦ Sum.elim (v s) (@xs s))) := by
        rw [← projCons_projInit_projLast
          (fun i ↦ (ts i).realize (fun s ↦ Sum.elim (v s) (@xs s)))]
        congr 1
        · funext i
          dsimp only [xv]
          rw [projInit_apply, projInit_apply]
          exact (cast_realize_msTerm _
            (Fin.snoc_castSucc (α := fun _ ↦ Bool) true (fun _ ↦ false) i) _).symm
        · rw [projLast_def, projLast_def]
          exact (cast_realize_msTerm _
            (Fin.snoc_last (α := fun _ ↦ Bool) true (fun _ ↦ false)) _).symm
      change _ ↔ (fun i ↦ (ts i).realize (fun s ↦ Sum.elim (v s) (@xs s))) ∈
        MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj
      rw [hxv_eq]
      refine ⟨fun ⟨hxdom, ⟨yv, ⟨hyd, hyq⟩, hxy⟩⟩ ↦ ?_, fun hpr ↦ ?_⟩
      · rw [FirstOrder.Language.Formula.Realize,
          FirstOrder.Language.BoundedFormula.realize_subst] at hxdom hxy
        simp_rw [hargs] at hxdom
        simp_rw [hargs2 yv] at hxy
        obtain ⟨q', hq'⟩ := htot xv hxdom
        obtain ⟨q_y, hqy⟩ := htot yv
          (by simpa [FirstOrder.Language.Formula.Realize, Function.comp_def] using hyd)
        have hqeq : (projLast ts).realize (fun s ↦ Sum.elim (v s) (@xs s)) = q_y :=
          (realize_elimTrueTermGraph hM v xs rep hrep (projLast ts) yv q_y hqy).mp hyq
        have hq'eq : q' = q_y := (heq xv yv q' q_y hq' hqy).mpr hxy
        rwa [hqeq, ← hq'eq]
      · have hxdom := hdom xv _ hpr
        refine ⟨?_, ⟨xv, ⟨by
          simpa [FirstOrder.Language.Formula.Realize, Function.comp_def] using hxdom, ?_⟩, ?_⟩⟩
        · rw [FirstOrder.Language.Formula.Realize,
            FirstOrder.Language.BoundedFormula.realize_subst]
          simpa only [hargs] using hxdom
        · exact (realize_elimTrueTermGraph hM v xs rep hrep (projLast ts) xv _ hpr).mpr rfl
        · rw [FirstOrder.Language.Formula.Realize,
            FirstOrder.Language.BoundedFormula.realize_subst]
          simpa only [hargs2 xv] using (heq xv xv _ _ hpr hpr).mp rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro v xs rep hrep
    simp only [elimTwoSortBoundedFormula, FirstOrder.Language.Formula.realize_imp,
      MSBoundedFormula.realize_imp, ih₁ v xs rep hrep, ih₂ v xs rep hrep]
  | @all Γ s₀ θ ih =>
    intro v xs rep hrep
    cases s₀ with
    | false =>
      simp only [elimTwoSortBoundedFormula, FirstOrder.Language.Formula.realize_iAlls,
        FirstOrder.Language.Formula.realize_relabel, MSBoundedFormula.realize_all]
      refine ⟨fun h a ↦ ?_, fun h u ↦ ?_⟩
      · have ha := h (fun _ ↦ a)
        have hcomp :
            (Sum.elim (Sum.elim (Sum.elim (v false) (@xs false))
                (fun p : (α true ⊕ BVar Γ true) × Fin d ↦ rep p.1 p.2))
                (fun _ ↦ a) ∘ liftElimFalse) =
              Sum.elim (Sum.elim (v false) (@BVar.cons _ _ _ _ a xs false))
                (fun p ↦ rep (Sum.elim Sum.inl (fun u ↦ match u with | .succ w => Sum.inr w) p.1)
                  p.2) := by
          ext x; rcases x with (a₀ | (z | w)) | ⟨a₀ | (z | w), j⟩ <;> rfl
        rw [hcomp] at ha
        refine (ih v (BVar.cons a xs)
          (fun u ↦ rep (u.elim Sum.inl fun w ↦ match w with | .succ w' => Sum.inr w'))
          (fun u ↦ ?_)).mp ha
        rcases u with a₀ | (_ | w) <;> exact hrep _
      · have hu := h (u ())
        have hcomp :
            (Sum.elim (Sum.elim (Sum.elim (v false) (@xs false))
                (fun p : (α true ⊕ BVar Γ true) × Fin d ↦ rep p.1 p.2)) u ∘
                liftElimFalse) =
              Sum.elim (Sum.elim (v false) (@BVar.cons _ _ _ _ (u ()) xs false))
                (fun p ↦ rep (Sum.elim Sum.inl (fun w ↦ match w with | .succ w' => Sum.inr w') p.1)
                  p.2) := by
          ext x; rcases x with (a₀ | (z | w)) | ⟨a₀ | (z | w), j⟩ <;> rfl
        rw [hcomp]
        refine (ih v (BVar.cons (u ()) xs)
          (fun u ↦ rep (u.elim Sum.inl fun w ↦ match w with | .succ w' => Sum.inr w'))
          (fun w ↦ ?_)).mpr hu
        rcases w with a₀ | (_ | w') <;> exact hrep _
    | true =>
      simp only [elimTwoSortBoundedFormula, FirstOrder.Language.Formula.realize_iAlls,
        FirstOrder.Language.Formula.realize_imp, FirstOrder.Language.Formula.realize_relabel,
        MSBoundedFormula.realize_all]
      refine ⟨fun h q ↦ ?_, fun h yv hyd ↦ ?_⟩
      · obtain ⟨yv, hyd, hqy⟩ := hsurj q
        have hy := h yv
          (by simpa [FirstOrder.Language.Formula.Realize, Function.comp_def] using hyd)
        let rep' : (α true ⊕ BVar (true :: Γ) true) → Fin d → M.carrier false :=
          fun u ↦ match u with
            | Sum.inl a => rep (Sum.inl a)
            | Sum.inr .zero => yv
            | Sum.inr (.succ w) => rep (Sum.inr w)
        have hrep' : ∀ u, projCons (rep' u) (Sum.elim (v true) (@BVar.cons _ _ _ _ q xs true) u) ∈
            MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj := by
          rintro (a | (_ | w))
          · exact hrep (Sum.inl a)
          · exact hqy
          · exact hrep (Sum.inr w)
        have hcomp :
            (Sum.elim (Sum.elim (Sum.elim (v false) (@xs false))
              (fun p : (α true ⊕ BVar Γ true) × Fin d ↦ rep p.1 p.2)) yv ∘
                liftElimTrue) =
              Sum.elim (Sum.elim (v false) (@BVar.cons _ _ _ _ q xs false))
                (fun p ↦ rep' p.1 p.2) := by
          ext x; rcases x with (a | (_ | w)) | ⟨a | (_ | w), j⟩ <;> rfl
        rw [hcomp] at hy
        exact (ih v (BVar.cons q xs) rep' hrep').mp hy
      · obtain ⟨q, hqy⟩ := htot yv
          (by simpa [FirstOrder.Language.Formula.Realize, Function.comp_def] using hyd)
        let rep' : (α true ⊕ BVar (true :: Γ) true) → Fin d → M.carrier false :=
          fun u ↦ match u with
            | Sum.inl a => rep (Sum.inl a)
            | Sum.inr .zero => yv
            | Sum.inr (.succ w) => rep (Sum.inr w)
        have hrep' : ∀ u, projCons (rep' u) (Sum.elim (v true) (@BVar.cons _ _ _ _ q xs true) u) ∈
            MSStructure.relMap (L := twoSortQuotLang L₂ L₁ d) TwoSortRel.proj := by
          rintro (a | (_ | w))
          · exact hrep (Sum.inl a)
          · exact hqy
          · exact hrep (Sum.inr w)
        have hcomp :
            (Sum.elim (Sum.elim (Sum.elim (v false) (@xs false))
          (fun p : (α true ⊕ BVar Γ true) × Fin d ↦ rep p.1 p.2)) yv ∘
                liftElimTrue) =
              Sum.elim (Sum.elim (v false) (@BVar.cons _ _ _ _ q xs false))
                (fun p ↦ rep' p.1 p.2) := by
          ext x; rcases x with (a | (_ | w)) | ⟨a | (_ | w), j⟩ <;> rfl
        rw [hcomp]
        exact (ih v (BVar.cons q xs) rep' hrep').mpr (h q)

/-- Syntactic elimination translating any `(twoSortQuotLang L₂ L₁ d).MSSentence` to an
equivalent `(MSLanguage.ofSingleSorted L₂).MSSentence` relative to `twoSortQuotTheory S T₂`. -/
noncomputable def elimTwoSortSentence {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d)
    (ψ : (twoSortQuotLang L₂ L₁ d).MSSentence) :
    (MSLanguage.ofSingleSorted L₂).MSSentence :=
  MSSentence.equivSingleSorted.symm
    (FirstOrder.Language.Formula.relabel
      (fun x ↦ by
        rcases x with (e | u) | ⟨e | u, _⟩ <;> first | exact Empty.elim e | exact nomatch u)
      (elimTwoSortBoundedFormula S ψ))

/-- Exact semantic equivalence of `elimTwoSortSentence S ψ` and `ψ` in every model `M`
of `twoSortQuotTheory S T₂`. -/
theorem realize_elimTwoSortSentence_iff {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) (T₂ : L₂.Theory)
    (M : MSStruct (twoSortQuotLang L₂ L₁ d)) (hM : M.Models (twoSortQuotTheory S T₂))
    (ψ : (twoSortQuotLang L₂ L₁ d).MSSentence) :
    @MSSentence.Realize Unit (MSLanguage.ofSingleSorted L₂) (fun _ ↦ M.carrier false)
        (MSStructure.ofSingleSorted (twoSortBaseStructure L₂ L₁ d M.carrier))
        (elimTwoSortSentence S ψ) ↔
      M.Realize ψ := by
  let _ := twoSortBaseStructure L₂ L₁ d M.carrier
  let _ := MSStructure.ofSingleSorted (twoSortBaseStructure L₂ L₁ d M.carrier)
  rw [elimTwoSortSentence, ← MSSentence.realize_equivSingleSorted, Equiv.apply_symm_apply,
    FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.realize_relabel]
  let rep0 : (Empty ⊕ BVar [] true) → Fin d → M.carrier false :=
    fun u ↦ by rcases u with e | u <;> first | exact Empty.elim e | exact nomatch u
  have hreal := realize_elimTwoSortBoundedFormula hM ψ (fun _ ↦ Empty.elim) BVar.elimNil rep0
    (fun u ↦ by rcases u with e | u <;> first | exact Empty.elim e | exact nomatch u)
  have hsub :
      (default ∘ fun x : ElimVar d (fun _ ↦ Empty) [] ↦
        (by rcases x with (e | u) | ⟨e | u, _⟩ <;> first | exact Empty.elim e | exact nomatch u :
          Empty)) =
      Sum.elim (Sum.elim Empty.elim (@BVar.elimNil _ M.carrier false))
        (fun p : (Empty ⊕ BVar [] true) × Fin d ↦ rep0 p.1 p.2) := by
    ext x; rcases x with (e | u) | ⟨e | u, _⟩ <;> first | exact Empty.elim e | exact nomatch u
  exact (iff_of_eq (congrArg
    (fun u ↦ (elimTwoSortBoundedFormula S ψ).Realize u) hsub)).trans hreal

end SortElimination

/-! ### 2. Elementary Transfer of `d`-Dimensional Syntactic Interpretations -/

section ElementaryTransfer

open FirstOrder FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage


private noncomputable def domNonemptySentence {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁,
    v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) : L₂.Sentence :=
  FirstOrder.Language.Formula.iExs (Fin d)
    (FirstOrder.Language.Formula.relabel Sum.inr S.domFormula)

private noncomputable def eqReflSentence {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) : L₂.Sentence :=
  FirstOrder.Language.Formula.iAlls (Fin d)
    ((FirstOrder.Language.Formula.relabel Sum.inr S.domFormula).imp
      (FirstOrder.Language.Formula.relabel
        (fun p : Fin 2 × Fin d ↦ Sum.inr p.2) S.eqFormula))

private noncomputable def eqSymmSentence {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) : L₂.Sentence :=
  FirstOrder.Language.Formula.iAlls (Fin 2 × Fin d)
    (((FirstOrder.Language.Formula.relabel (fun j ↦ Sum.inr ((0 : Fin 2), j)) S.domFormula ⊓
        FirstOrder.Language.Formula.relabel (fun j ↦ Sum.inr ((1 : Fin 2), j)) S.domFormula) ⊓
        FirstOrder.Language.Formula.relabel Sum.inr S.eqFormula).imp
      (FirstOrder.Language.Formula.relabel
        (fun p : Fin 2 × Fin d ↦
          Fin.cases (Sum.inr ((1 : Fin 2), p.2)) (fun _ ↦ Sum.inr ((0 : Fin 2), p.2)) p.1)
        S.eqFormula))

private noncomputable def eqTransSentence {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) : L₂.Sentence :=
  FirstOrder.Language.Formula.iAlls (Fin 3 × Fin d)
    ((((FirstOrder.Language.Formula.relabel (fun j ↦ Sum.inr ((0 : Fin 3), j)) S.domFormula ⊓
          FirstOrder.Language.Formula.relabel (fun j ↦ Sum.inr ((1 : Fin 3), j)) S.domFormula ⊓
          FirstOrder.Language.Formula.relabel (fun j ↦ Sum.inr ((2 : Fin 3), j)) S.domFormula) ⊓
        FirstOrder.Language.Formula.relabel (fun p : Fin 2 × Fin d ↦
          Fin.cases (Sum.inr ((0 : Fin 3), p.2)) (fun _ ↦ Sum.inr ((1 : Fin 3), p.2)) p.1)
          S.eqFormula) ⊓
        FirstOrder.Language.Formula.relabel (fun p : Fin 2 × Fin d ↦
          Fin.cases (Sum.inr ((1 : Fin 3), p.2)) (fun _ ↦ Sum.inr ((2 : Fin 3), p.2)) p.1)
          S.eqFormula).imp
      (FirstOrder.Language.Formula.relabel (fun p : Fin 2 × Fin d ↦
        Fin.cases (Sum.inr ((0 : Fin 3), p.2)) (fun _ ↦ Sum.inr ((2 : Fin 3), p.2)) p.1)
        S.eqFormula))

private noncomputable def funTotSentence {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) {m : ℕ} (f : L₁.Functions m) : L₂.Sentence :=
  FirstOrder.Language.Formula.iAlls (Fin m × Fin d)
    ((FirstOrder.Language.Formula.iInf fun i : Fin m ↦
        FirstOrder.Language.Formula.relabel (fun j ↦ Sum.inr (i, j)) S.domFormula).imp
      (FirstOrder.Language.Formula.iExs (Fin d)
        (FirstOrder.Language.Formula.relabel Sum.inr S.domFormula ⊓
          FirstOrder.Language.Formula.relabel
            (fun p : (Fin m ⊕ Fin 1) × Fin d ↦
              Sum.elim (fun i ↦ Sum.inl (Sum.inr (i, p.2)))
                (fun _ ↦ Sum.inr p.2) p.1)
            (S.funFormula f))))

private noncomputable def funCongSentence {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) {m : ℕ} (f : L₁.Functions m) : L₂.Sentence :=
  let V := ((Fin m × Fin d) ⊕ (Fin m × Fin d)) ⊕ (Fin d ⊕ Fin d)
  let doms :=
    (FirstOrder.Language.Formula.iInf fun i : Fin m ↦
      FirstOrder.Language.Formula.relabel
        (fun j ↦ Sum.inr (Sum.inl (Sum.inl (i, j)))) S.domFormula) ⊓
    (FirstOrder.Language.Formula.iInf fun i : Fin m ↦
      FirstOrder.Language.Formula.relabel
        (fun j ↦ Sum.inr (Sum.inl (Sum.inr (i, j)))) S.domFormula) ⊓
    FirstOrder.Language.Formula.relabel (fun j ↦ Sum.inr (Sum.inr (Sum.inl j))) S.domFormula ⊓
    FirstOrder.Language.Formula.relabel (fun j ↦ Sum.inr (Sum.inr (Sum.inr j))) S.domFormula
  let eqZ := FirstOrder.Language.Formula.iInf fun i : Fin m ↦
    FirstOrder.Language.Formula.relabel (fun p : Fin 2 × Fin d ↦
      Fin.cases (Sum.inr (Sum.inl (Sum.inl (i, p.2))))
        (fun _ ↦ Sum.inr (Sum.inl (Sum.inr (i, p.2)))) p.1) S.eqFormula
  let fg1 := FirstOrder.Language.Formula.relabel (fun p : (Fin m ⊕ Fin 1) × Fin d ↦
    Sum.elim (fun i ↦ Sum.inr (Sum.inl (Sum.inl (i, p.2))))
      (fun _ ↦ Sum.inr (Sum.inr (Sum.inl p.2))) p.1) (S.funFormula f)
  let fg2 := FirstOrder.Language.Formula.relabel (fun p : (Fin m ⊕ Fin 1) × Fin d ↦
    Sum.elim (fun i ↦ Sum.inr (Sum.inl (Sum.inr (i, p.2))))
      (fun _ ↦ Sum.inr (Sum.inr (Sum.inr p.2))) p.1) (S.funFormula f)
  let eqY := FirstOrder.Language.Formula.relabel (fun p : Fin 2 × Fin d ↦
    Fin.cases (Sum.inr (Sum.inr (Sum.inl p.2)))
      (fun _ ↦ Sum.inr (Sum.inr (Sum.inr p.2))) p.1) S.eqFormula
  FirstOrder.Language.Formula.iAlls V (((doms ⊓ eqZ ⊓ fg1) ⊓ fg2).imp eqY)

private noncomputable def funWellDefSentence {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁,
    v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) {m : ℕ} (f : L₁.Functions m) : L₂.Sentence :=
  let V := (Fin m × Fin d) ⊕ (Fin d ⊕ Fin d)
  let doms :=
    (FirstOrder.Language.Formula.iInf fun i : Fin m ↦
      FirstOrder.Language.Formula.relabel (fun j ↦ Sum.inr (Sum.inl (i, j))) S.domFormula) ⊓
    FirstOrder.Language.Formula.relabel (fun j ↦ Sum.inr (Sum.inr (Sum.inl j))) S.domFormula ⊓
    FirstOrder.Language.Formula.relabel (fun j ↦ Sum.inr (Sum.inr (Sum.inr j))) S.domFormula
  let eqY := FirstOrder.Language.Formula.relabel (fun p : Fin 2 × Fin d ↦
    Fin.cases (Sum.inr (Sum.inr (Sum.inl p.2)))
      (fun _ ↦ Sum.inr (Sum.inr (Sum.inr p.2))) p.1) S.eqFormula
  let fg1 := FirstOrder.Language.Formula.relabel (fun p : (Fin m ⊕ Fin 1) × Fin d ↦
    Sum.elim (fun i ↦ Sum.inr (Sum.inl (i, p.2)))
      (fun _ ↦ Sum.inr (Sum.inr (Sum.inl p.2))) p.1) (S.funFormula f)
  let fg2 := FirstOrder.Language.Formula.relabel (fun p : (Fin m ⊕ Fin 1) × Fin d ↦
    Sum.elim (fun i ↦ Sum.inr (Sum.inl (i, p.2)))
      (fun _ ↦ Sum.inr (Sum.inr (Sum.inr p.2))) p.1) (S.funFormula f)
  FirstOrder.Language.Formula.iAlls V ((doms ⊓ eqY ⊓ fg1).imp fg2)

private noncomputable def relCongSentence {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ}
    (S : L₂.SyntacticInterpretationD L₁ d) {m : ℕ} (R : L₁.Relations m) : L₂.Sentence :=
  let V := (Fin m × Fin d) ⊕ (Fin m × Fin d)
  let doms :=
    (FirstOrder.Language.Formula.iInf fun i : Fin m ↦
      FirstOrder.Language.Formula.relabel (fun j ↦ Sum.inr (Sum.inl (i, j))) S.domFormula) ⊓
    (FirstOrder.Language.Formula.iInf fun i : Fin m ↦
      FirstOrder.Language.Formula.relabel (fun j ↦ Sum.inr (Sum.inr (i, j))) S.domFormula)
  let eqZ := FirstOrder.Language.Formula.iInf fun i : Fin m ↦
    FirstOrder.Language.Formula.relabel (fun p : Fin 2 × Fin d ↦
      Fin.cases (Sum.inr (Sum.inl (i, p.2)))
        (fun _ ↦ Sum.inr (Sum.inr (i, p.2))) p.1) S.eqFormula
  let r1 := FirstOrder.Language.Formula.relabel
    (fun p : Fin m × Fin d ↦ Sum.inr (Sum.inl p)) (S.relFormula R)
  let r2 := FirstOrder.Language.Formula.relabel
    (fun p : Fin m × Fin d ↦ Sum.inr (Sum.inr p)) (S.relFormula R)
  FirstOrder.Language.Formula.iAlls V ((doms ⊓ eqZ ⊓ r1).imp r2)

/-- If `S : L₂.SyntacticInterpretationD L₁ d` interprets a nonempty `L₁`-structure `N₀` inside
`M₀`, then every `M ⊨ L₂.completeTheory M₀` interprets a nonempty quotient `L₁`-structure via
`S`. -/
theorem syntacticInterpretationD_interprets_quotient_of_models_completeTheory
    {L₂ : Language.{u₂, v₂}} {L₁ : Language.{u₁, v₁}} {d : ℕ} (S : L₂.SyntacticInterpretationD L₁ d)
    {M₀ : Type w₁} {N₀ : Type w₂} {M : Type w}
    [FirstOrder.Language.Structure L₂ M₀] [FirstOrder.Language.Structure L₁ N₀] [Nonempty N₀]
    [FirstOrder.Language.Structure L₂ M]
    {π₀ : (Fin d → M₀) → N₀} (hS₀ : S.Interprets M₀ N₀ π₀)
    (hM : FirstOrder.Language.Theory.Model M (L₂.completeTheory M₀)) :
    ∃ (N : Type w) (_ : FirstOrder.Language.Structure L₁ N) (_ : Nonempty N)
      (π : (Fin d → M) → N), S.Interprets M N π := by
  classical
  have hmem : ∀ φ : L₂.Sentence, FirstOrder.Language.Sentence.Realize M₀ φ →
      FirstOrder.Language.Sentence.Realize M φ := fun φ hφ ↦
    FirstOrder.Language.Theory.realize_sentence_of_mem (L₂.completeTheory M₀) hφ
  have hDomNe : ∃ x : Fin d → M, x ∈ S.domSet M := by
    have h0 : FirstOrder.Language.Sentence.Realize M₀ (domNonemptySentence S) := by
      simp only [domNonemptySentence, FirstOrder.Language.Sentence.Realize,
        FirstOrder.Language.Formula.realize_iExs, FirstOrder.Language.Formula.realize_relabel]
      obtain ⟨b⟩ := ‹Nonempty N₀›
      obtain ⟨x, hx, _⟩ := hS₀.surjOn_dom b
      exact ⟨x, (S.mem_domSet_iff x).mp hx⟩
    have h1 := hmem _ h0
    simp only [domNonemptySentence, FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.realize_iExs, FirstOrder.Language.Formula.realize_relabel] at h1
    exact h1
  have hRefl : ∀ x ∈ S.domSet M,
      S.eqFormula.Realize (Function.uncurry (Fin.cases x (fun _ ↦ x))) default := by
    have h0 : FirstOrder.Language.Sentence.Realize M₀ (eqReflSentence S) := by
      simp only [eqReflSentence, FirstOrder.Language.Sentence.Realize,
        FirstOrder.Language.Formula.realize_iAlls, FirstOrder.Language.Formula.realize_imp,
        FirstOrder.Language.Formula.realize_relabel]
      intro x hx
      have hc : (Sum.elim (default : Empty → M₀) x ∘ fun p : Fin 2 × Fin d ↦ Sum.inr p.2) =
          Function.uncurry (Fin.cases x (fun _ ↦ x)) := by
        ext ⟨i, _⟩; exact Fin.cases rfl (fun k ↦ by cases Subsingleton.elim k 0; rfl) i
      rw [FirstOrder.Language.Formula.Realize, hc]
      exact (hS₀.eqFormula_iff hx hx).mpr rfl
    have h1 := hmem _ h0
    simp only [eqReflSentence, FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.realize_iAlls, FirstOrder.Language.Formula.realize_imp,
      FirstOrder.Language.Formula.realize_relabel] at h1
    intro x hx
    have hc : (Sum.elim (default : Empty → M) x ∘ fun p : Fin 2 × Fin d ↦ Sum.inr p.2) =
        Function.uncurry (Fin.cases x (fun _ ↦ x)) := by
      ext ⟨i, _⟩; exact Fin.cases rfl (fun k ↦ by cases Subsingleton.elim k 0; rfl) i
    simpa only [FirstOrder.Language.Formula.Realize, hc] using h1 x hx
  have hSymm : ∀ {x y : Fin d → M}, x ∈ S.domSet M → y ∈ S.domSet M →
      S.eqFormula.Realize (Function.uncurry (Fin.cases x (fun _ ↦ y))) default →
      S.eqFormula.Realize (Function.uncurry (Fin.cases y (fun _ ↦ x))) default := by
    have h0 : FirstOrder.Language.Sentence.Realize M₀ (eqSymmSentence S) := by
      simp only [eqSymmSentence, FirstOrder.Language.Sentence.Realize,
        FirstOrder.Language.Formula.realize_iAlls, FirstOrder.Language.Formula.realize_imp,
        FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_relabel]
      rintro xy ⟨⟨hx, hy⟩, hxy⟩
      have hs₁ : (Sum.elim (default : Empty → M₀) xy ∘ Sum.inr) =
          Function.uncurry (Fin.cases (fun j ↦ xy (0, j)) (fun _ j ↦ xy (1, j))) := by
        ext ⟨i, _⟩; exact Fin.cases rfl (fun k ↦ by cases Subsingleton.elim k 0; rfl) i
      have hs₂ : (Sum.elim (default : Empty → M₀) xy ∘ fun p : Fin 2 × Fin d ↦
          Fin.cases (Sum.inr ((1 : Fin 2), p.2)) (fun _ ↦ Sum.inr ((0 : Fin 2), p.2)) p.1) =
          Function.uncurry (Fin.cases (fun j ↦ xy (1, j)) (fun _ j ↦ xy (0, j))) := by
        ext ⟨i, _⟩; exact Fin.cases rfl (fun k ↦ by cases Subsingleton.elim k 0; rfl) i
      rw [FirstOrder.Language.Formula.Realize, hs₁] at hxy
      rw [FirstOrder.Language.Formula.Realize, hs₂]
      exact (hS₀.eqFormula_iff hy hx).mpr ((hS₀.eqFormula_iff hx hy).mp hxy).symm
    have h1 := hmem _ h0
    simp only [eqSymmSentence, FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.realize_iAlls, FirstOrder.Language.Formula.realize_imp,
      FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_relabel] at h1
    intro x y hx hy hxy
    have hs₁ : (Sum.elim (default : Empty → M) (fun p : Fin 2 × Fin d ↦
        Fin.cases x (fun _ ↦ y) p.1 p.2) ∘ Sum.inr) =
        Function.uncurry (Fin.cases x (fun _ ↦ y)) := by
      ext ⟨i, _⟩; exact Fin.cases rfl (fun k ↦ by cases Subsingleton.elim k 0; rfl) i
    have hs₂ : (Sum.elim (default : Empty → M) (fun p : Fin 2 × Fin d ↦
        Fin.cases x (fun _ ↦ y) p.1 p.2) ∘ fun p : Fin 2 × Fin d ↦
        Fin.cases (Sum.inr ((1 : Fin 2), p.2)) (fun _ ↦ Sum.inr ((0 : Fin 2), p.2)) p.1) =
        Function.uncurry (Fin.cases y (fun _ ↦ x)) := by
      ext ⟨i, _⟩; exact Fin.cases rfl (fun k ↦ by cases Subsingleton.elim k 0; rfl) i
    have hres := h1 (fun p ↦ Fin.cases x (fun _ ↦ y) p.1 p.2)
      ⟨⟨by simpa [FirstOrder.Language.Formula.Realize, Function.comp_def]
            using (S.mem_domSet_iff x).mp hx,
        by
          have hy' : (Sum.elim (default : Empty → M)
              (fun p : Fin 2 × Fin d ↦ Fin.cases x (fun _ ↦ y) p.1 p.2) ∘
              fun j : Fin d ↦ Sum.inr ((1 : Fin 2), j)) = y := funext fun _ ↦ rfl
          rw [FirstOrder.Language.Formula.Realize, hy']
          exact (S.mem_domSet_iff y).mp hy⟩,
        by rw [FirstOrder.Language.Formula.Realize, hs₁]; exact hxy⟩
    rwa [FirstOrder.Language.Formula.Realize, hs₂] at hres
  have hTrans : ∀ {x y z : Fin d → M}, x ∈ S.domSet M → y ∈ S.domSet M → z ∈ S.domSet M →
      S.eqFormula.Realize (Function.uncurry (Fin.cases x (fun _ ↦ y))) default →
      S.eqFormula.Realize (Function.uncurry (Fin.cases y (fun _ ↦ z))) default →
      S.eqFormula.Realize (Function.uncurry (Fin.cases x (fun _ ↦ z))) default := by
    have h0 : FirstOrder.Language.Sentence.Realize M₀ (eqTransSentence S) := by
      simp only [eqTransSentence, FirstOrder.Language.Sentence.Realize,
        FirstOrder.Language.Formula.realize_iAlls, FirstOrder.Language.Formula.realize_imp,
        FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_relabel]
      rintro xyz ⟨⟨⟨⟨hx, hy⟩, hz⟩, hxy⟩, hyz⟩
      have hs (a b : Fin 3) : (Sum.elim (default : Empty → M₀) xyz ∘ fun p : Fin 2 × Fin d ↦
          Fin.cases (Sum.inr (a, p.2)) (fun _ ↦ Sum.inr (b, p.2)) p.1) =
          Function.uncurry (Fin.cases (fun j ↦ xyz (a, j)) (fun _ j ↦ xyz (b, j))) := by
        ext ⟨i, _⟩; exact Fin.cases rfl (fun k ↦ by cases Subsingleton.elim k 0; rfl) i
      rw [FirstOrder.Language.Formula.Realize, hs 0 1] at hxy
      rw [FirstOrder.Language.Formula.Realize, hs 1 2] at hyz
      rw [FirstOrder.Language.Formula.Realize, hs 0 2]
      exact (hS₀.eqFormula_iff hx hz).mpr
        (((hS₀.eqFormula_iff hx hy).mp hxy).trans ((hS₀.eqFormula_iff hy hz).mp hyz))
    have h1 := hmem _ h0
    simp only [eqTransSentence, FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.realize_iAlls, FirstOrder.Language.Formula.realize_imp,
      FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_relabel] at h1
    intro x y z hx hy hz hxy hyz
    let xyz : Fin 3 × Fin d → M := fun p ↦ ![x, y, z] p.1 p.2
    have hs (a b : Fin 3) : (Sum.elim (default : Empty → M) xyz ∘ fun p : Fin 2 × Fin d ↦
        Fin.cases (Sum.inr (a, p.2)) (fun _ ↦ Sum.inr (b, p.2)) p.1) =
        Function.uncurry (Fin.cases (![x, y, z] a) (fun _ ↦ ![x, y, z] b)) := by
      ext ⟨i, _⟩; exact Fin.cases rfl (fun k ↦ by cases Subsingleton.elim k 0; rfl) i
    have hres := h1 xyz ⟨⟨⟨⟨hx, hy⟩, hz⟩,
      by rw [FirstOrder.Language.Formula.Realize, hs 0 1]; exact hxy⟩,
      by rw [FirstOrder.Language.Formula.Realize, hs 1 2]; exact hyz⟩
    rwa [FirstOrder.Language.Formula.Realize, hs 0 2] at hres
  let QSetoid : Setoid (S.domSet M) :=
    { r := fun x y ↦ S.eqFormula.Realize (Function.uncurry (Fin.cases x.1 (fun _ ↦ y.1))) default
      iseqv := ⟨fun x ↦ hRefl x.1 x.2, fun {x y} h ↦ hSymm x.2 y.2 h,
        fun {x y z} h₁ h₂ ↦ hTrans x.2 y.2 z.2 h₁ h₂⟩ }
  let Q := Quotient QSetoid
  have hQne : Nonempty Q := ⟨Quotient.mk QSetoid ⟨hDomNe.choose, hDomNe.choose_spec⟩⟩
  have hFunTot : ∀ {m : ℕ} (f : L₁.Functions m) (zs : Fin m → Fin d → M),
      (∀ i, zs i ∈ S.domSet M) →
      ∃ y ∈ S.domSet M,
        (S.funFormula f).Realize (Function.uncurry (Sum.elim zs (fun _ ↦ y))) default := by
    intro m f
    have h0 : FirstOrder.Language.Sentence.Realize M₀ (funTotSentence S f) := by
      simp only [funTotSentence, FirstOrder.Language.Sentence.Realize,
        FirstOrder.Language.Formula.realize_iAlls, FirstOrder.Language.Formula.realize_imp,
        FirstOrder.Language.Formula.realize_iInf, FirstOrder.Language.Formula.realize_iExs,
        FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_relabel]
      intro zs hzs
      obtain ⟨y, hy, hyEq⟩ := hS₀.surjOn_dom
        (FirstOrder.Language.Structure.funMap f (fun i ↦ π₀ fun j ↦ zs (i, j)))
      refine ⟨y, hy, ?_⟩
      have hsub : (Sum.elim (Sum.elim (default : Empty → M₀) zs) y ∘
          fun p : (Fin m ⊕ Fin 1) × Fin d ↦
            Sum.elim (fun i ↦ Sum.inl (Sum.inr (i, p.2))) (fun _ ↦ Sum.inr p.2) p.1) =
          Function.uncurry (Sum.elim (fun i j ↦ zs (i, j)) (fun _ ↦ y)) := by
        ext ⟨p, _⟩; cases p with | inl _ => rfl | inr k => cases Subsingleton.elim k 0; rfl
      rw [FirstOrder.Language.Formula.Realize, hsub]
      exact (hS₀.funFormula_iff f (fun i j ↦ zs (i, j)) y hzs hy).mpr hyEq.symm
    have h1 := hmem _ h0
    simp only [funTotSentence, FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.realize_iAlls, FirstOrder.Language.Formula.realize_imp,
      FirstOrder.Language.Formula.realize_iInf, FirstOrder.Language.Formula.realize_iExs,
      FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_relabel] at h1
    intro zs hzs
    obtain ⟨y, hy, hfy⟩ := h1 (fun p ↦ zs p.1 p.2) hzs
    have hsub : (Sum.elim (Sum.elim (default : Empty → M) (fun p : Fin m × Fin d ↦ zs p.1 p.2)) y ∘
        fun p : (Fin m ⊕ Fin 1) × Fin d ↦
          Sum.elim (fun i ↦ Sum.inl (Sum.inr (i, p.2))) (fun _ ↦ Sum.inr p.2) p.1) =
        Function.uncurry (Sum.elim zs (fun _ ↦ y)) := by
      ext ⟨p, _⟩; cases p with | inl _ => rfl | inr k => cases Subsingleton.elim k 0; rfl
    rw [FirstOrder.Language.Formula.Realize, hsub] at hfy
    exact ⟨y, hy, hfy⟩
  have hFunCong : ∀ {m : ℕ} (f : L₁.Functions m) (z₁ z₂ : Fin m → Fin d → M)
      (y₁ y₂ : Fin d → M),
      (∀ i, z₁ i ∈ S.domSet M) → (∀ i, z₂ i ∈ S.domSet M) →
      y₁ ∈ S.domSet M → y₂ ∈ S.domSet M →
      (∀ i, S.eqFormula.Realize (Function.uncurry (Fin.cases (z₁ i) (fun _ ↦ z₂ i))) default) →
      (S.funFormula f).Realize (Function.uncurry (Sum.elim z₁ (fun _ ↦ y₁))) default →
      (S.funFormula f).Realize (Function.uncurry (Sum.elim z₂ (fun _ ↦ y₂))) default →
      S.eqFormula.Realize (Function.uncurry (Fin.cases y₁ (fun _ ↦ y₂))) default := by
    intro m f
    have h0 : FirstOrder.Language.Sentence.Realize M₀ (funCongSentence S f) := by
      simp only [funCongSentence, FirstOrder.Language.Sentence.Realize,
        FirstOrder.Language.Formula.realize_iAlls, FirstOrder.Language.Formula.realize_imp,
        FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_iInf,
        FirstOrder.Language.Formula.realize_relabel]
      rintro v ⟨⟨⟨⟨⟨⟨hz₁, hz₂⟩, hy₁⟩, hy₂⟩, heqZ⟩, hfg₁⟩, hfg₂⟩
      let z₁ : Fin m → Fin d → M₀ := fun i j ↦ v (Sum.inl (Sum.inl (i, j)))
      let z₂ : Fin m → Fin d → M₀ := fun i j ↦ v (Sum.inl (Sum.inr (i, j)))
      let y₁ : Fin d → M₀ := fun j ↦ v (Sum.inr (Sum.inl j))
      let y₂ : Fin d → M₀ := fun j ↦ v (Sum.inr (Sum.inr j))
      have hpz : π₀ ∘ z₁ = π₀ ∘ z₂ := funext fun i ↦ by
        have hi := heqZ i
        have hs : (Sum.elim (default : Empty → M₀) v ∘ fun p : Fin 2 × Fin d ↦
            Fin.cases (Sum.inr (Sum.inl (Sum.inl (i, p.2))))
              (fun _ ↦ Sum.inr (Sum.inl (Sum.inr (i, p.2)))) p.1) =
            Function.uncurry (Fin.cases (z₁ i) (fun _ ↦ z₂ i)) := by
          ext ⟨k, _⟩; exact Fin.cases rfl (fun r ↦ by cases Subsingleton.elim r 0; rfl) k
        rw [FirstOrder.Language.Formula.Realize, hs] at hi
        exact (hS₀.eqFormula_iff (hz₁ i) (hz₂ i)).mp hi
      have hs1 : (Sum.elim (default : Empty → M₀) v ∘ fun p : (Fin m ⊕ Fin 1) × Fin d ↦
          Sum.elim (fun i ↦ Sum.inr (Sum.inl (Sum.inl (i, p.2))))
            (fun _ ↦ Sum.inr (Sum.inr (Sum.inl p.2))) p.1) =
          Function.uncurry (Sum.elim z₁ (fun _ ↦ y₁)) := by
        ext ⟨p, _⟩; cases p with | inl _ => rfl | inr k => cases Subsingleton.elim k 0; rfl
      have hs2 : (Sum.elim (default : Empty → M₀) v ∘ fun p : (Fin m ⊕ Fin 1) × Fin d ↦
          Sum.elim (fun i ↦ Sum.inr (Sum.inl (Sum.inr (i, p.2))))
            (fun _ ↦ Sum.inr (Sum.inr (Sum.inr p.2))) p.1) =
          Function.uncurry (Sum.elim z₂ (fun _ ↦ y₂)) := by
        ext ⟨p, _⟩; cases p with | inl _ => rfl | inr k => cases Subsingleton.elim k 0; rfl
      have hsy : (Sum.elim (default : Empty → M₀) v ∘ fun p : Fin 2 × Fin d ↦
          Fin.cases (Sum.inr (Sum.inr (Sum.inl p.2)))
            (fun _ ↦ Sum.inr (Sum.inr (Sum.inr p.2))) p.1) =
          Function.uncurry (Fin.cases y₁ (fun _ ↦ y₂)) := by
        ext ⟨k, _⟩; exact Fin.cases rfl (fun r ↦ by cases Subsingleton.elim r 0; rfl) k
      rw [FirstOrder.Language.Formula.Realize, hs1] at hfg₁
      rw [FirstOrder.Language.Formula.Realize, hs2] at hfg₂
      rw [FirstOrder.Language.Formula.Realize, hsy]
      have hy₁eq := (hS₀.funFormula_iff f z₁ y₁ hz₁ hy₁).mp hfg₁
      have hy₂eq := (hS₀.funFormula_iff f z₂ y₂ hz₂ hy₂).mp hfg₂
      exact (hS₀.eqFormula_iff hy₁ hy₂).mpr (hy₁eq.symm.trans (by rw [hpz]; exact hy₂eq))
    have h1 := hmem _ h0
    simp only [funCongSentence, FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.realize_iAlls, FirstOrder.Language.Formula.realize_imp,
      FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_iInf,
      FirstOrder.Language.Formula.realize_relabel] at h1
    intro z₁ z₂ y₁ y₂ hz₁ hz₂ hy₁ hy₂ heqZ hfg₁ hfg₂
    let v : ((Fin m × Fin d) ⊕ (Fin m × Fin d)) ⊕ (Fin d ⊕ Fin d) → M :=
      Sum.elim (Sum.elim (fun p ↦ z₁ p.1 p.2) (fun p ↦ z₂ p.1 p.2)) (Sum.elim y₁ y₂)
    have hsZ (i : Fin m) : (Sum.elim (default : Empty → M) v ∘ fun p : Fin 2 × Fin d ↦
        Fin.cases (Sum.inr (Sum.inl (Sum.inl (i, p.2))))
          (fun _ ↦ Sum.inr (Sum.inl (Sum.inr (i, p.2)))) p.1) =
        Function.uncurry (Fin.cases (z₁ i) (fun _ ↦ z₂ i)) := by
      ext ⟨k, _⟩; exact Fin.cases rfl (fun r ↦ by cases Subsingleton.elim r 0; rfl) k
    have hs1 : (Sum.elim (default : Empty → M) v ∘ fun p : (Fin m ⊕ Fin 1) × Fin d ↦
        Sum.elim (fun i ↦ Sum.inr (Sum.inl (Sum.inl (i, p.2))))
          (fun _ ↦ Sum.inr (Sum.inr (Sum.inl p.2))) p.1) =
        Function.uncurry (Sum.elim z₁ (fun _ ↦ y₁)) := by
      ext ⟨p, _⟩; cases p with | inl _ => rfl | inr k => cases Subsingleton.elim k 0; rfl
    have hs2 : (Sum.elim (default : Empty → M) v ∘ fun p : (Fin m ⊕ Fin 1) × Fin d ↦
        Sum.elim (fun i ↦ Sum.inr (Sum.inl (Sum.inr (i, p.2))))
          (fun _ ↦ Sum.inr (Sum.inr (Sum.inr p.2))) p.1) =
        Function.uncurry (Sum.elim z₂ (fun _ ↦ y₂)) := by
      ext ⟨p, _⟩; cases p with | inl _ => rfl | inr k => cases Subsingleton.elim k 0; rfl
    have hsy : (Sum.elim (default : Empty → M) v ∘ fun p : Fin 2 × Fin d ↦
        Fin.cases (Sum.inr (Sum.inr (Sum.inl p.2)))
          (fun _ ↦ Sum.inr (Sum.inr (Sum.inr p.2))) p.1) =
        Function.uncurry (Fin.cases y₁ (fun _ ↦ y₂)) := by
      ext ⟨k, _⟩; exact Fin.cases rfl (fun r ↦ by cases Subsingleton.elim r 0; rfl) k
    have hres := h1 v ⟨⟨⟨⟨⟨⟨hz₁, hz₂⟩, hy₁⟩, hy₂⟩,
      fun i ↦ by rw [FirstOrder.Language.Formula.Realize, hsZ i]; exact heqZ i⟩,
      by rw [FirstOrder.Language.Formula.Realize, hs1]; exact hfg₁⟩,
      by rw [FirstOrder.Language.Formula.Realize, hs2]; exact hfg₂⟩
    rwa [FirstOrder.Language.Formula.Realize, hsy] at hres
  have hFunWD : ∀ {m : ℕ} (f : L₁.Functions m) (z : Fin m → Fin d → M) (y₁ y₂ : Fin d → M),
      (∀ i, z i ∈ S.domSet M) → y₁ ∈ S.domSet M → y₂ ∈ S.domSet M →
      S.eqFormula.Realize (Function.uncurry (Fin.cases y₁ (fun _ ↦ y₂))) default →
      (S.funFormula f).Realize (Function.uncurry (Sum.elim z (fun _ ↦ y₁))) default →
      (S.funFormula f).Realize (Function.uncurry (Sum.elim z (fun _ ↦ y₂))) default := by
    intro m f
    have h0 : FirstOrder.Language.Sentence.Realize M₀ (funWellDefSentence S f) := by
      simp only [funWellDefSentence, FirstOrder.Language.Sentence.Realize,
        FirstOrder.Language.Formula.realize_iAlls, FirstOrder.Language.Formula.realize_imp,
        FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_iInf,
        FirstOrder.Language.Formula.realize_relabel]
      rintro v ⟨⟨⟨⟨hz, hy₁⟩, hy₂⟩, heqY⟩, hfg₁⟩
      let z : Fin m → Fin d → M₀ := fun i j ↦ v (Sum.inl (i, j))
      let y₁ : Fin d → M₀ := fun j ↦ v (Sum.inr (Sum.inl j))
      let y₂ : Fin d → M₀ := fun j ↦ v (Sum.inr (Sum.inr j))
      have hsy : (Sum.elim (default : Empty → M₀) v ∘ fun p : Fin 2 × Fin d ↦
          Fin.cases (Sum.inr (Sum.inr (Sum.inl p.2)))
            (fun _ ↦ Sum.inr (Sum.inr (Sum.inr p.2))) p.1) =
          Function.uncurry (Fin.cases y₁ (fun _ ↦ y₂)) := by
        ext ⟨k, _⟩; exact Fin.cases rfl (fun r ↦ by cases Subsingleton.elim r 0; rfl) k
      have hs1 : (Sum.elim (default : Empty → M₀) v ∘ fun p : (Fin m ⊕ Fin 1) × Fin d ↦
          Sum.elim (fun i ↦ Sum.inr (Sum.inl (i, p.2)))
            (fun _ ↦ Sum.inr (Sum.inr (Sum.inl p.2))) p.1) =
          Function.uncurry (Sum.elim z (fun _ ↦ y₁)) := by
        ext ⟨p, _⟩; cases p with | inl _ => rfl | inr k => cases Subsingleton.elim k 0; rfl
      have hs2 : (Sum.elim (default : Empty → M₀) v ∘ fun p : (Fin m ⊕ Fin 1) × Fin d ↦
          Sum.elim (fun i ↦ Sum.inr (Sum.inl (i, p.2)))
            (fun _ ↦ Sum.inr (Sum.inr (Sum.inr p.2))) p.1) =
          Function.uncurry (Sum.elim z (fun _ ↦ y₂)) := by
        ext ⟨p, _⟩; cases p with | inl _ => rfl | inr k => cases Subsingleton.elim k 0; rfl
      rw [FirstOrder.Language.Formula.Realize, hsy] at heqY
      rw [FirstOrder.Language.Formula.Realize, hs1] at hfg₁
      rw [FirstOrder.Language.Formula.Realize, hs2]
      exact (hS₀.funFormula_iff f z y₂ hz hy₂).mpr
        (((hS₀.funFormula_iff f z y₁ hz hy₁).mp hfg₁).trans ((hS₀.eqFormula_iff hy₁ hy₂).mp heqY))
    have h1 := hmem _ h0
    simp only [funWellDefSentence, FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.realize_iAlls, FirstOrder.Language.Formula.realize_imp,
      FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_iInf,
      FirstOrder.Language.Formula.realize_relabel] at h1
    intro z y₁ y₂ hz hy₁ hy₂ heqY hfg₁
    let v : (Fin m × Fin d) ⊕ (Fin d ⊕ Fin d) → M :=
      Sum.elim (fun p ↦ z p.1 p.2) (Sum.elim y₁ y₂)
    have hsy : (Sum.elim (default : Empty → M) v ∘ fun p : Fin 2 × Fin d ↦
        Fin.cases (Sum.inr (Sum.inr (Sum.inl p.2)))
          (fun _ ↦ Sum.inr (Sum.inr (Sum.inr p.2))) p.1) =
        Function.uncurry (Fin.cases y₁ (fun _ ↦ y₂)) := by
      ext ⟨k, _⟩; exact Fin.cases rfl (fun r ↦ by cases Subsingleton.elim r 0; rfl) k
    have hs1 : (Sum.elim (default : Empty → M) v ∘ fun p : (Fin m ⊕ Fin 1) × Fin d ↦
        Sum.elim (fun i ↦ Sum.inr (Sum.inl (i, p.2)))
          (fun _ ↦ Sum.inr (Sum.inr (Sum.inl p.2))) p.1) =
        Function.uncurry (Sum.elim z (fun _ ↦ y₁)) := by
      ext ⟨p, _⟩; cases p with | inl _ => rfl | inr k => cases Subsingleton.elim k 0; rfl
    have hs2 : (Sum.elim (default : Empty → M) v ∘ fun p : (Fin m ⊕ Fin 1) × Fin d ↦
        Sum.elim (fun i ↦ Sum.inr (Sum.inl (i, p.2)))
          (fun _ ↦ Sum.inr (Sum.inr (Sum.inr p.2))) p.1) =
        Function.uncurry (Sum.elim z (fun _ ↦ y₂)) := by
      ext ⟨p, _⟩; cases p with | inl _ => rfl | inr k => cases Subsingleton.elim k 0; rfl
    have hres := h1 v ⟨⟨⟨⟨hz, hy₁⟩, hy₂⟩,
      by rw [FirstOrder.Language.Formula.Realize, hsy]; exact heqY⟩,
      by rw [FirstOrder.Language.Formula.Realize, hs1]; exact hfg₁⟩
    rwa [FirstOrder.Language.Formula.Realize, hs2] at hres
  have hRelCong : ∀ {m : ℕ} (R : L₁.Relations m) (z₁ z₂ : Fin m → Fin d → M),
      (∀ i, z₁ i ∈ S.domSet M) → (∀ i, z₂ i ∈ S.domSet M) →
      (∀ i, S.eqFormula.Realize (Function.uncurry (Fin.cases (z₁ i) (fun _ ↦ z₂ i))) default) →
      (S.relFormula R).Realize (Function.uncurry z₁) default →
      (S.relFormula R).Realize (Function.uncurry z₂) default := by
    intro m R
    have h0 : FirstOrder.Language.Sentence.Realize M₀ (relCongSentence S R) := by
      simp only [relCongSentence, FirstOrder.Language.Sentence.Realize,
        FirstOrder.Language.Formula.realize_iAlls, FirstOrder.Language.Formula.realize_imp,
        FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_iInf,
        FirstOrder.Language.Formula.realize_relabel]
      rintro v ⟨⟨⟨hz₁, hz₂⟩, heqZ⟩, hr₁⟩
      let z₁ : Fin m → Fin d → M₀ := fun i j ↦ v (Sum.inl (i, j))
      let z₂ : Fin m → Fin d → M₀ := fun i j ↦ v (Sum.inr (i, j))
      have hpz : π₀ ∘ z₁ = π₀ ∘ z₂ := funext fun i ↦ by
        have hi := heqZ i
        have hs : (Sum.elim (default : Empty → M₀) v ∘ fun p : Fin 2 × Fin d ↦
            Fin.cases (Sum.inr (Sum.inl (i, p.2))) (fun _ ↦ Sum.inr (Sum.inr (i, p.2))) p.1) =
            Function.uncurry (Fin.cases (z₁ i) (fun _ ↦ z₂ i)) := by
          ext ⟨k, _⟩; exact Fin.cases rfl (fun r ↦ by cases Subsingleton.elim r 0; rfl) k
        rw [FirstOrder.Language.Formula.Realize, hs] at hi
        exact (hS₀.eqFormula_iff (hz₁ i) (hz₂ i)).mp hi
      exact (hS₀.relFormula_iff R z₂ hz₂).mpr (hpz ▸ (hS₀.relFormula_iff R z₁ hz₁).mp hr₁)
    have h1 := hmem _ h0
    simp only [relCongSentence, FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.realize_iAlls, FirstOrder.Language.Formula.realize_imp,
      FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_iInf,
      FirstOrder.Language.Formula.realize_relabel] at h1
    intro z₁ z₂ hz₁ hz₂ heqZ hr₁
    let v : (Fin m × Fin d) ⊕ (Fin m × Fin d) → M :=
      Sum.elim (fun p ↦ z₁ p.1 p.2) (fun p ↦ z₂ p.1 p.2)
    have hsZ (i : Fin m) : (Sum.elim (default : Empty → M) v ∘ fun p : Fin 2 × Fin d ↦
        Fin.cases (Sum.inr (Sum.inl (i, p.2))) (fun _ ↦ Sum.inr (Sum.inr (i, p.2))) p.1) =
        Function.uncurry (Fin.cases (z₁ i) (fun _ ↦ z₂ i)) := by
      ext ⟨k, _⟩; exact Fin.cases rfl (fun r ↦ by cases Subsingleton.elim r 0; rfl) k
    exact h1 v ⟨⟨⟨hz₁, hz₂⟩,
      fun i ↦ by rw [FirstOrder.Language.Formula.Realize, hsZ i]; exact heqZ i⟩, hr₁⟩
  let instQ : L₁.Structure Q :=
    { funMap := fun {m} f qs ↦
        let h := hFunTot f (fun i ↦ (Quotient.out (qs i)).1) (fun i ↦ (Quotient.out (qs i)).2)
        Quotient.mk QSetoid ⟨h.choose, h.choose_spec.1⟩
      RelMap := fun {m} R qs ↦
        (S.relFormula R).Realize (Function.uncurry (fun i ↦ (Quotient.out (qs i)).1)) default }
  let π : (Fin d → M) → Q := fun x ↦
    if hx : x ∈ S.domSet M then Quotient.mk QSetoid ⟨x, hx⟩
    else Quotient.mk QSetoid ⟨hDomNe.choose, hDomNe.choose_spec⟩
  have hπ (x : Fin d → M) (hx : x ∈ S.domSet M) : π x = Quotient.mk QSetoid ⟨x, hx⟩ := by
    simp only [π, hx, ↓reduceDIte]
  refine ⟨Q, instQ, hQne, π, ?_⟩
  refine ⟨fun q ↦ ?_, fun {x y} hx hy ↦ ?_, fun {m} f zs y hzs hy ↦ ?_, fun {m} R zs hzs ↦ ?_⟩
  · refine Quotient.inductionOn (motive := fun q : Q ↦ ∃ x ∈ S.domSet M, π x = q) q fun x ↦
      ⟨x.1, x.2, hπ x.1 x.2⟩
  · rw [hπ x hx, hπ y hy, Quotient.eq]
    rfl
  · let outZ : Fin m → Fin d → M := fun i ↦ (Quotient.out (π (zs i))).1
    have houtZdom (i : Fin m) : outZ i ∈ S.domSet M := (Quotient.out (π (zs i))).2
    have houtZeq (i : Fin m) :
        S.eqFormula.Realize (Function.uncurry (Fin.cases (outZ i) (fun _ ↦ zs i))) default := by
      have hq : Quotient.mk QSetoid (Quotient.out (π (zs i))) =
          Quotient.mk QSetoid ⟨zs i, hzs i⟩ := by
        rw [Quotient.out_eq, hπ (zs i) (hzs i)]
      exact Quotient.exact hq
    let h := hFunTot f outZ houtZdom
    let yc := h.choose
    have hyc_dom : yc ∈ S.domSet M := h.choose_spec.1
    have hyc_fg :
        (S.funFormula f).Realize (Function.uncurry (Sum.elim outZ (fun _ ↦ yc))) default :=
      h.choose_spec.2
    change (S.funFormula f).Realize (Function.uncurry (Sum.elim zs (fun _ ↦ y))) default ↔
      Quotient.mk QSetoid ⟨yc, hyc_dom⟩ = π y
    rw [hπ y hy, Quotient.eq]
    constructor
    · intro hfg
      exact hFunCong f outZ zs yc y houtZdom hzs hyc_dom hy houtZeq hyc_fg hfg
    · intro heqY
      obtain ⟨y0, hy0, hfg0⟩ := hFunTot f zs hzs
      have hycy0 : S.eqFormula.Realize (Function.uncurry (Fin.cases yc (fun _ ↦ y0))) default :=
        hFunCong f outZ zs yc y0 houtZdom hzs hyc_dom hy0 houtZeq hyc_fg hfg0
      have hy0y : S.eqFormula.Realize (Function.uncurry (Fin.cases y0 (fun _ ↦ y))) default :=
        hTrans hy0 hyc_dom hy (hSymm hyc_dom hy0 hycy0) heqY
      exact hFunWD f zs y0 y hzs hy0 hy hy0y hfg0
  · let outZ : Fin m → Fin d → M := fun i ↦ (Quotient.out (π (zs i))).1
    have houtZdom (i : Fin m) : outZ i ∈ S.domSet M := (Quotient.out (π (zs i))).2
    have houtZeq (i : Fin m) :
        S.eqFormula.Realize (Function.uncurry (Fin.cases (outZ i) (fun _ ↦ zs i))) default := by
      have hq : Quotient.mk QSetoid (Quotient.out (π (zs i))) =
          Quotient.mk QSetoid ⟨zs i, hzs i⟩ := by
        rw [Quotient.out_eq, hπ (zs i) (hzs i)]
      exact Quotient.exact hq
    exact ⟨fun hr ↦ hRelCong R zs outZ hzs houtZdom
        (fun i ↦ hSymm (houtZdom i) (hzs i) (houtZeq i)) hr,
      fun hr ↦ hRelCong R outZ zs houtZdom hzs houtZeq hr⟩

end ElementaryTransfer


end PaperLib.ModelTheory.Quotient
