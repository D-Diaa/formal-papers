module

public import PaperLib.ModelTheory.AbstractElementary.ShelahPresentationHanf.ShelahPresentation
public import PaperLib.ModelTheory.AbstractElementary.Universality
public import Mathlib.SetTheory.Cardinal.Aleph

import PaperLib.SetTheory.Cardinal.ErdosRado
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Init
import Mathlib.Logic.Encodable.Basic
import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.DirectLimit
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.ElementarySubstructures
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Order
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Skolem
import Mathlib.ModelTheory.Substructures
import Mathlib.SetTheory.Cardinal.Cofinality.Basic
import Mathlib.SetTheory.Cardinal.Cofinality.Enum
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Principal
import TauCeti.ModelTheory.Substructures
import TauCeti.ModelTheory.Substructures.Cardinality

/-!
# Iterated Skolemization, Morley's Omitting Types Hanf Number, and Shelah's AEC Hanf Number

Formalizes:
1. Full iterated Skolemization (`SkolemLang`, `skolemLHom`, `skolemTheory`, `skolemExpansion`,
   `skolemSubstructure_isElementary`, `skolemSubstructure_reduct_isElementary`,
   `card_skolemLang_le`) and Ehrenfeucht–Mostowski Skolem hull existence (`skolemHull`).
2. Morley's omitting-types Hanf numbers at $\beth_{\omega_1}$
   (`morleyOmittingTypes_bethOmega1_hanf`) and $\beth_{(2^\lambda)^+}$
   (`morleyOmittingTypes_hanf_general`) via iterated Erdős–Rado partition arrows.
3. Shelah's Hanf number theorem for Abstract Elementary Classes (`shelahHanfNumber_aec`),
   combining Shelah's Presentation Theorem (`aecPresentation_reductOmittingTypes`) with
   Morley's omitting-types Hanf number.

All results are proved under standard Lean axioms.
-/

public section

open Cardinal FirstOrder Order Set

namespace ModelTheory.AECHanfRadoSelection

open FirstOrder.Language PaperLib.FirstOrder.Language PaperLib.FirstOrder.Language.StructureClass

universe u v w w'

/-! ### 3. Iterated Skolemization, Blueprints, and Morley–Shelah Hanf Numbers -/

section MorleyShelahHanf

private def skolemStage (L : Language.{u, v}) : ℕ → Language.{max u v, v}
  | 0 => ⟨fun n ↦ ULift.{v} (L.Functions n), L.Relations⟩
  | n + 1 => (skolemStage L n).sum (skolemStage L n).skolem₁

/-- Full iterated Skolemization language over `L`, adding Skolem functions across all finite
stages built with `FirstOrder.Language.skolem₁`. -/
def SkolemLang (L : Language.{u, v}) : Language.{max u v, v} where
  Functions k := ULift.{v} (L.Functions k) ⊕ (Σ n : ℕ, (skolemStage L n).skolem₁.Functions k)
  Relations := L.Relations

/-- `SkolemLang L` preserves the relation symbols of `L`. -/
@[simp] theorem skolemLang_relations (L : Language.{u, v}) (k : ℕ) :
    (SkolemLang L).Relations k = L.Relations k := Eq.symm rfl

/-- Canonical embedding from `L` into `SkolemLang L`. -/
def skolemLHom (L : Language.{u, v}) : L →ᴸ SkolemLang L :=
  ⟨fun {_} f ↦ Sum.inl ⟨f⟩, fun {_} r ↦ r⟩

/-- `skolemLHom L` is injective on function and relation symbols. -/
theorem skolemLHom_injective (L : Language.{u, v}) : (skolemLHom L).Injective :=
  ⟨fun {_} _ _ h ↦ ULift.up.inj (Sum.inl.inj h), fun {_} _ _ h ↦ h⟩

/-- `skolemLHom L` is injective on function symbols. -/
@[simp] theorem skolemLHom_onFunction_inj {L : Language.{u, v}} {k : ℕ}
    {f g : L.Functions k} :
    (skolemLHom L).onFunction f = (skolemLHom L).onFunction g ↔ f = g :=
  ⟨fun h ↦ (skolemLHom_injective L).onFunction h, congrArg _⟩

/-- `skolemLHom L` is injective on relation symbols. -/
@[simp] theorem skolemLHom_onRelation_inj {L : Language.{u, v}} {k : ℕ}
    {r s : L.Relations k} :
    (skolemLHom L).onRelation r = (skolemLHom L).onRelation s ↔ r = s :=
  ⟨fun h ↦ (skolemLHom_injective L).onRelation h, congrArg _⟩

private def skolemStageToFull (L : Language.{u, v}) : ∀ n : ℕ, skolemStage L n →ᴸ SkolemLang L
  | 0 => ⟨fun {_} f ↦ Sum.inl f, fun {_} r ↦ r⟩
  | n + 1 => (skolemStageToFull L n).sumElim
      ⟨fun {_} φ ↦ Sum.inr ⟨n, φ⟩, fun {_} r ↦ Empty.elim r⟩

private def skolemStageCast (L : Language.{u, v}) {a b : ℕ} (h : a = b) :
    skolemStage L a →ᴸ skolemStage L b := by subst h; exact LHom.id _

private def skolemStageAdd (L : Language.{u, v}) (m : ℕ) :
    ∀ d : ℕ, skolemStage L m →ᴸ skolemStage L (m + d)
  | 0 => LHom.id _
  | d + 1 => LHom.sumInl.comp (skolemStageAdd L m d)

private def skolemStageLe (L : Language.{u, v}) {m n : ℕ} (h : m ≤ n) :
    skolemStage L m →ᴸ skolemStage L n :=
  (skolemStageCast L (Nat.add_sub_of_le h)).comp (skolemStageAdd L m (n - m))

private lemma skolemStageToFull_comp_add (L : Language.{u, v}) (m : ℕ) : ∀ d : ℕ,
    (skolemStageToFull L (m + d)).comp (skolemStageAdd L m d) = skolemStageToFull L m
  | 0 => LHom.comp_id _
  | d + 1 => by
    change ((skolemStageToFull L (m + d)).sumElim _).comp (LHom.sumInl.comp _) = _
    rw [← LHom.comp_assoc, LHom.sumElim_comp_inl, skolemStageToFull_comp_add]

private lemma skolemStageToFull_comp_le (L : Language.{u, v}) {m n : ℕ} (h : m ≤ n) :
    (skolemStageToFull L n).comp (skolemStageLe L h) = skolemStageToFull L m := by
  rw [skolemStageLe, ← LHom.comp_assoc]
  have hcast : ∀ {a b : ℕ} (hab : a = b),
      (skolemStageToFull L b).comp (skolemStageCast L hab) = skolemStageToFull L a := by
    intro a b hab; subst hab; exact LHom.comp_id _
  rw [hcast, skolemStageToFull_comp_add]

private lemma comp_onTerm_apply {L₁ L₂ L₃ : Language} (g : L₂ →ᴸ L₃) (f : L₁ →ᴸ L₂) {α : Type*}
    (t : L₁.Term α) : g.onTerm (f.onTerm t) = (g.comp f).onTerm t := by
  rw [← Function.comp_apply (f := g.onTerm), ← LHom.comp_onTerm]

private lemma comp_onBF_apply {L₁ L₂ L₃ : Language} (g : L₂ →ᴸ L₃) (f : L₁ →ᴸ L₂) {α : Type*}
    {k : ℕ} (φ : L₁.BoundedFormula α k) :
    g.onBoundedFormula (f.onBoundedFormula φ) = (g.comp f).onBoundedFormula φ := by
  rw [← Function.comp_apply (f := g.onBoundedFormula), ← LHom.comp_onBoundedFormula]

private lemma exists_stage_term (L : Language.{u, v}) {β : Type*} :
    ∀ t : (SkolemLang L).Term β,
      ∃ m : ℕ, ∃ t₀ : (skolemStage L m).Term β, (skolemStageToFull L m).onTerm t₀ = t
  | .var x => ⟨0, .var x, rfl⟩
  | .func (l := l) fn ts => by
    classical
    choose ms t₀s hts using fun i ↦ exists_stage_term L (ts i)
    let M₀ := Finset.univ.sup ms; have hm (i : Fin l) : ms i ≤ M₀ :=
      Finset.le_sup (Finset.mem_univ i)
    rcases fn with f | ⟨n, φ⟩
    · refine ⟨M₀, .func ((skolemStageLe L (Nat.zero_le M₀)).onFunction f)
        fun i ↦ (skolemStageLe L (hm i)).onTerm (t₀s i), ?_⟩
      change Term.func (((skolemStageToFull L M₀).comp
        (skolemStageLe L (Nat.zero_le M₀))).onFunction f)
        (fun i ↦ (skolemStageToFull L M₀).onTerm ((skolemStageLe L (hm i)).onTerm (t₀s i))) = _
      rw [skolemStageToFull_comp_le]
      exact congrArg (Term.func (L := SkolemLang L) (Sum.inl f)) (funext fun i ↦ by
        rw [comp_onTerm_apply, skolemStageToFull_comp_le, hts i])
    · let M := max M₀ (n + 1)
      refine ⟨M, .func ((skolemStageLe L (le_max_right M₀ (n + 1))).onFunction
        (LHom.sumInr.onFunction φ))
        fun i ↦ (skolemStageLe L ((hm i).trans (le_max_left _ _))).onTerm (t₀s i), ?_⟩
      change Term.func (((skolemStageToFull L M).comp
        (skolemStageLe L (le_max_right M₀ (n + 1)))).onFunction _)
        (fun i ↦ (skolemStageToFull L M).onTerm _) = _
      rw [skolemStageToFull_comp_le]
      exact congrArg (Term.func (L := SkolemLang L) (Sum.inr ⟨n, φ⟩)) (funext fun i ↦ by
        rw [comp_onTerm_apply, skolemStageToFull_comp_le, hts i])

private lemma exists_stage_boundedFormula (L : Language.{u, v}) {α : Type*} :
    ∀ {k : ℕ} (ψ : (SkolemLang L).BoundedFormula α k),
      ∃ m : ℕ, ∃ ψ₀ : (skolemStage L m).BoundedFormula α k,
        (skolemStageToFull L m).onBoundedFormula ψ₀ = ψ
  | _, .falsum => ⟨0, .falsum, rfl⟩
  | _, .equal t₁ t₂ => by
    obtain ⟨m₁, u₁, hu₁⟩ := exists_stage_term L t₁; obtain ⟨m₂, u₂, hu₂⟩ := exists_stage_term L t₂
    refine ⟨max m₁ m₂, .equal ((skolemStageLe L (le_max_left _ _)).onTerm u₁)
      ((skolemStageLe L (le_max_right _ _)).onTerm u₂), ?_⟩
    change BoundedFormula.equal ((skolemStageToFull L (max m₁ m₂)).onTerm _)
      ((skolemStageToFull L (max m₁ m₂)).onTerm _) = _
    rw [comp_onTerm_apply, skolemStageToFull_comp_le, hu₁,
      comp_onTerm_apply, skolemStageToFull_comp_le, hu₂]
  | _, .rel (l := l) R ts => by
    classical
    choose ms t₀s hts using fun i ↦ exists_stage_term L (ts i)
    let m := Finset.univ.sup ms
    refine ⟨m, .rel ((skolemStageLe L (Nat.zero_le m)).onRelation R)
      fun (i : Fin l) ↦ (skolemStageLe L (Finset.le_sup (Finset.mem_univ i))).onTerm (t₀s i), ?_⟩
    change BoundedFormula.rel (((skolemStageToFull L m).comp
      (skolemStageLe L (Nat.zero_le m))).onRelation R)
      (fun i ↦ (skolemStageToFull L m).onTerm _) = _
    rw [skolemStageToFull_comp_le]
    exact congrArg (BoundedFormula.rel R) (funext fun i ↦ by
      rw [comp_onTerm_apply, skolemStageToFull_comp_le, hts i])
  | _, .imp ψ₁ ψ₂ => by
    obtain ⟨m₁, φ₁, h₁⟩ := exists_stage_boundedFormula L ψ₁
    obtain ⟨m₂, φ₂, h₂⟩ := exists_stage_boundedFormula L ψ₂
    refine ⟨max m₁ m₂, .imp ((skolemStageLe L (le_max_left _ _)).onBoundedFormula φ₁)
      ((skolemStageLe L (le_max_right _ _)).onBoundedFormula φ₂), ?_⟩
    change BoundedFormula.imp ((skolemStageToFull L (max m₁ m₂)).onBoundedFormula _)
      ((skolemStageToFull L (max m₁ m₂)).onBoundedFormula _) = _
    rw [comp_onBF_apply, skolemStageToFull_comp_le, h₁,
      comp_onBF_apply, skolemStageToFull_comp_le, h₂]
  | _, .all ψ => by
    obtain ⟨m, φ, h⟩ := exists_stage_boundedFormula L ψ
    exact ⟨m, .all φ, by simp [LHom.onBoundedFormula, h]⟩

private abbrev skolemFun {L : Language.{u, v}} (n k : ℕ)
    (φ : (skolemStage L n).BoundedFormula Empty (k + 1)) : (SkolemLang L).Functions k :=
  Sum.inr ⟨n, φ⟩

/-- The first-order theory of full iterated Skolem axioms in `SkolemLang L`. -/
def skolemTheory (L : Language.{u, v}) : (SkolemLang L).Theory :=
  { σ | ∃ (n k : ℕ) (φ : (skolemStage L n).BoundedFormula Empty (k + 1)),
    let φ' := (skolemStageToFull L n).onBoundedFormula φ
    let eqZ : (SkolemLang L).BoundedFormula Empty (k + 2) :=
      (Term.var (Sum.inr (Fin.last (k + 1)))).bdEqual
        (Term.func (skolemFun n k φ) fun i ↦ Term.var (Sum.inr (Fin.castSucc (Fin.castSucc i))))
    σ = ((φ'.liftAt 1 (k + 1)).imp (eqZ.imp (φ'.liftAt 1 k))).alls }

@[instance_reducible] private noncomputable def skolemStageStructure (L : Language.{u, v})
    (M : Type w) [Nonempty M] [L.Structure M] : ∀ n : ℕ, (skolemStage L n).Structure M
  | 0 => ⟨fun {_} f x ↦ @Structure.funMap L M _ _ f.down x,
          fun {_} r x ↦ @Structure.RelMap L M _ _ r x⟩
  | n + 1 => @Language.sumStructure _ _ M (skolemStageStructure L M n)
      (@skolem₁Structure (skolemStage L n) M _ (skolemStageStructure L M n))

/-- Standard Skolem expansion of any nonempty `L`-structure `M` to `SkolemLang L`. -/
@[instance_reducible] noncomputable def skolemExpansion (L : Language.{u, v}) (M : Type w)
    [Nonempty M] [L.Structure M] : (SkolemLang L).Structure M where
  funMap {k} fn x := match fn with
    | Sum.inl ⟨f⟩ => @Structure.funMap L M _ k f x
    | Sum.inr ⟨n, φ⟩ => @Structure.funMap (skolemStage L n).skolem₁ M
        (@skolem₁Structure (skolemStage L n) M _ (skolemStageStructure L M n)) k φ x
  RelMap {k} r x := @Structure.RelMap L M _ k r x

/-- `skolemExpansion` expands the underlying `L`-structure along `skolemLHom L`. -/
theorem skolemExpansion_isExpansionOn (L : Language.{u, v}) (M : Type w)
    [Nonempty M] [L.Structure M] :
    @LHom.IsExpansionOn L (SkolemLang L) (skolemLHom L) M _ (skolemExpansion L M) :=
  let _ := skolemExpansion L M; ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- On function symbols embedded from `L`, `skolemExpansion L M` agrees with `M`. -/
@[simp] theorem skolemExpansion_funMap_onFunction (L : Language.{u, v}) (M : Type w)
    [Nonempty M] [L.Structure M] {k : ℕ} (f : L.Functions k) (x : Fin k → M) :
    @Structure.funMap (SkolemLang L) M (skolemExpansion L M) k
      ((skolemLHom L).onFunction f) x = Structure.funMap f x :=
  (skolemExpansion_isExpansionOn L M).map_onFunction f x

/-- On relation symbols embedded from `L`, `skolemExpansion L M` agrees with `M`. -/
@[simp] theorem skolemExpansion_relMap_onRelation (L : Language.{u, v}) (M : Type w)
    [Nonempty M] [L.Structure M] {k : ℕ} (r : L.Relations k) (x : Fin k → M) :
    @Structure.RelMap (SkolemLang L) M (skolemExpansion L M) k
      ((skolemLHom L).onRelation r) x ↔ Structure.RelMap r x := Iff.rfl

private lemma skolemStageToFull_isExpansionOn (L : Language.{u, v}) (M : Type w)
    [Nonempty M] [L.Structure M] : ∀ n : ℕ,
    @LHom.IsExpansionOn (skolemStage L n) (SkolemLang L) (skolemStageToFull L n) M
      (skolemStageStructure L M n) (skolemExpansion L M)
  | 0 => let _ := skolemStageStructure L M 0; let _ := skolemExpansion L M
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | n + 1 => by
    let _ := skolemStageStructure L M n
    let _ := @skolem₁Structure (skolemStage L n) M _ (skolemStageStructure L M n)
    let _ := skolemExpansion L M; have := skolemStageToFull_isExpansionOn L M n
    have hR : @LHom.IsExpansionOn (skolemStage L n).skolem₁ (SkolemLang L)
        ⟨fun {_} φ ↦ Sum.inr ⟨n, φ⟩, fun {_} r ↦ Empty.elim r⟩ M _ (skolemExpansion L M) :=
      ⟨fun _ _ ↦ rfl, fun {_} r _ ↦ Empty.elim r⟩
    exact LHom.sumElim_isExpansionOn (skolemStageToFull L n) _ M

private lemma realize_skolem_axiom {L : Language.{u, v}} {M : Type w}
    [S : (SkolemLang L).Structure M] {n k : ℕ}
    {φ : (skolemStage L n).BoundedFormula Empty (k + 1)}
    (hax : @Sentence.Realize (SkolemLang L) M S
      (((skolemStageToFull L n).onBoundedFormula φ |>.liftAt 1 (k + 1)).imp
        (((Term.var (Sum.inr (Fin.last (k + 1)))).bdEqual
          (Term.func (skolemFun n k φ) fun i ↦
            Term.var (Sum.inr (Fin.castSucc (Fin.castSucc i))))).imp
          ((skolemStageToFull L n).onBoundedFormula φ |>.liftAt 1 k))).alls)
    (x : Fin k → M) (y : M) :
    @BoundedFormula.Realize (SkolemLang L) M S Empty (k + 1)
      ((skolemStageToFull L n).onBoundedFormula φ) Empty.elim (Fin.snoc x y) →
      @BoundedFormula.Realize (SkolemLang L) M S Empty (k + 1)
        ((skolemStageToFull L n).onBoundedFormula φ) Empty.elim
        (Fin.snoc x (@Structure.funMap (SkolemLang L) M S k (skolemFun n k φ) x)) := by
  intro hy; let fval := @Structure.funMap (SkolemLang L) M S k (skolemFun n k φ) x
  let xs : Fin (k + 2) → M := Fin.snoc (Fin.snoc x y) fval
  have hspec := (BoundedFormula.realize_alls.mp hax) xs
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, Term.realize_var,
    Term.realize_func, Sum.elim_inr] at hspec
  have hc1 : (xs ∘ fun i : Fin (k + 1) ↦ if (i : ℕ) < k + 1 then i.castSucc else i.succ) =
      Fin.snoc x y := by
    ext i; rw [Function.comp_apply, ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h]
    exact Fin.snoc_castSucc _ _ _
  have hc2 : (xs ∘ fun i : Fin (k + 1) ↦ if (i : ℕ) < k then i.castSucc else i.succ) =
      Fin.snoc x fval := by
    ext i; refine Fin.lastCases (by simp [xs]) (fun j ↦ by simp [j.isLt, xs, Fin.snoc_castSucc]) i
  have heq : xs (Fin.last (k + 1)) = @Structure.funMap (SkolemLang L) M S k (skolemFun n k φ)
      fun i ↦ xs (Fin.castSucc (Fin.castSucc i)) := by
    have hx : (fun i : Fin k ↦ xs i.castSucc.castSucc) = x :=
      funext fun i ↦ by simp [xs, Fin.snoc_castSucc]
    rw [hx]; simp [xs, fval]
  have hd : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  rw [BoundedFormula.realize_liftAt_one (m := k) (n := k + 1) (Nat.le_succ k), hc2,
    BoundedFormula.realize_liftAt_one le_rfl, hc1, hd] at hspec
  exact hspec hy heq

/-- `skolemExpansion L M` models `skolemTheory L`. -/
theorem skolemExpansion_models_skolemTheory (L : Language.{u, v}) (M : Type w)
    [Nonempty M] [L.Structure M] :
    @Theory.Model (SkolemLang L) M (skolemExpansion L M) (skolemTheory L) := by
  let _ := skolemExpansion L M
  refine ⟨fun σ ⟨n, k, φ, hσ⟩ ↦ ?_⟩; subst hσ
  let _ := skolemStageStructure L M n; have hexp := skolemStageToFull_isExpansionOn L M n
  rw [Sentence.Realize, BoundedFormula.realize_alls]; intro xs
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, Term.realize_var,
    Term.realize_func, Sum.elim_inr, BoundedFormula.realize_liftAt_one (m := k + 1) le_rfl,
    BoundedFormula.realize_liftAt_one (m := k) (Nat.le_succ k)]
  have h1 : (xs ∘ fun i : Fin (k + 1) ↦ if (i : ℕ) < k + 1 then i.castSucc else i.succ) =
      xs ∘ Fin.castSucc := by
    ext i; rw [Function.comp_apply, ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h]; rfl
  rw [h1, LHom.realize_onBoundedFormula, LHom.realize_onBoundedFormula]; intro hφ heq
  have hwit : ∃ a : M, @BoundedFormula.Realize (skolemStage L n) M (skolemStageStructure L M n)
      Empty (k + 1) φ default (Fin.snoc (fun i ↦ xs i.castSucc.castSucc) a) :=
    ⟨xs (Fin.last k).castSucc, by
      convert hφ using 2; ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i⟩
  have hspec := Classical.epsilon_spec hwit
  have hfun : @Structure.funMap (SkolemLang L) M (skolemExpansion L M) k (skolemFun n k φ)
      (fun i ↦ xs i.castSucc.castSucc) = Classical.epsilon fun a ↦
        @BoundedFormula.Realize (skolemStage L n) M (skolemStageStructure L M n) Empty (k + 1) φ
          default (Fin.snoc (fun i ↦ xs i.castSucc.castSucc) a) := rfl
  convert hspec using 2
  refine funext fun i ↦ Fin.lastCases ?_ (fun j ↦ by simp [j.isLt]) i
  simp [← hfun, ← heq]

/-- For every language `L`, `skolemTheory L` is satisfiable. -/
theorem skolemTheory_isSatisfiable (L : Language.{u, v}) : (skolemTheory L).IsSatisfiable := by
  let _ : L.Structure PUnit.{1} := ⟨fun _ _ ↦ PUnit.unit, fun _ _ ↦ False⟩
  let _ : (SkolemLang L).Structure PUnit.{1} := skolemExpansion L PUnit.{1}
  exact (skolemExpansion_models_skolemTheory L PUnit.{1}).isSatisfiable

/-- Every `SkolemLang L`-substructure of a model of `skolemTheory L` is elementary. -/
theorem skolemSubstructure_isElementary {L : Language.{u, v}} {M : Type w}
    (S₀ : (SkolemLang L).Structure M) (hM : @Theory.Model (SkolemLang L) M S₀ (skolemTheory L))
    (S : @Language.Substructure (SkolemLang L) M S₀) :
    @Substructure.IsElementary (SkolemLang L) M S₀ S := by
  let _ := S₀
  refine S.isElementary_of_exists fun k ψ x a ha ↦ ?_
  obtain ⟨n, φ, rfl⟩ := exists_stage_boundedFormula L ψ
  refine ⟨⟨S₀.funMap (skolemFun n k φ) (Subtype.val ∘ x),
    S.fun_mem (skolemFun n k φ) (Subtype.val ∘ x) fun i ↦ (x i).2⟩, ?_⟩
  rw [show (default : Empty → M) = Empty.elim from Subsingleton.elim _ _] at ha ⊢
  exact realize_skolem_axiom (hM.realize_of_mem _ ⟨n, k, φ, rfl⟩) (Subtype.val ∘ x) a ha

/-- The `L`-reduct of any `SkolemLang L`-substructure of a model of `skolemTheory L` is an
elementary `L`-substructure. -/
theorem skolemSubstructure_reduct_isElementary {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (S₀ : (SkolemLang L).Structure M)
    (hexp : @LHom.IsExpansionOn L (SkolemLang L) (skolemLHom L) M _ S₀)
    (hM : @Theory.Model (SkolemLang L) M S₀ (skolemTheory L))
    (S : @Language.Substructure (SkolemLang L) M S₀) :
    ((skolemLHom L).substructureReduct S).IsElementary := by
  let _ := S₀
  refine ((skolemLHom L).substructureReduct S).isElementary_of_exists fun n φ x a ha ↦ ?_
  let to0 : L →ᴸ skolemStage L 0 := ⟨fun {_} f ↦ ⟨f⟩, fun {_} r ↦ r⟩
  let φ₀ := to0.onBoundedFormula φ
  have hφ : (skolemLHom L).onBoundedFormula φ = (skolemStageToFull L 0).onBoundedFormula φ₀ := by
    rw [comp_onBF_apply]; rfl
  have ha' : ((skolemStageToFull L 0).onBoundedFormula φ₀).Realize Empty.elim
      (Fin.snoc (Subtype.val ∘ x) a) := by
    rw [← hφ, LHom.realize_onBoundedFormula (skolemLHom L)]
    simpa [show (Empty.elim : Empty → M) = default from Subsingleton.elim _ _] using ha
  refine ⟨⟨S₀.funMap (skolemFun 0 n φ₀) (Subtype.val ∘ x),
    (LHom.mem_substructureReduct (skolemLHom L)).mpr
      (S.fun_mem (skolemFun 0 n φ₀) (Subtype.val ∘ x) fun i ↦ (x i).2)⟩, ?_⟩
  have hb := realize_skolem_axiom (hM.realize_of_mem _ ⟨0, n, φ₀, rfl⟩) (Subtype.val ∘ x) a ha'
  rw [← hφ, LHom.realize_onBoundedFormula (skolemLHom L)] at hb
  simpa [show (default : Empty → _) = Empty.elim from Subsingleton.elim _ _] using hb

private lemma card_skolemStage_le (L : Language.{u, v}) :
    ∀ n : ℕ, (skolemStage L n).card ≤ max ℵ₀ L.card
  | 0 => by
    rw [Language.card_eq_card_functions_add_card_relations,
      Language.card_eq_card_functions_add_card_relations]
    have h1 : (Cardinal.sum fun l ↦
        Cardinal.lift.{v, max u v} #((skolemStage L 0).Functions l)) =
        Cardinal.sum fun l ↦ Cardinal.lift.{v, u} #(L.Functions l) :=
      congrArg Cardinal.sum (funext fun l ↦ by
        rw [skolemStage, Cardinal.mk_uLift]; exact @Cardinal.lift_id'.{v, u} _)
    have h2 : (Cardinal.sum fun l ↦
        Cardinal.lift.{max u v, v} #((skolemStage L 0).Relations l)) =
        Cardinal.sum fun l ↦ Cardinal.lift.{u, v} #(L.Relations l) :=
      congrArg Cardinal.sum (funext fun l ↦ congrFun (@Cardinal.lift_umax.{v, u}) _)
    rw [h1, h2]; exact le_max_of_le_right le_rfl
  | n + 1 => by
    have ih := card_skolemStage_le L n
    rw [Language.card_eq_card_functions_add_card_relations (L := skolemStage L (n + 1))]
    have h1 : (Cardinal.sum fun l ↦
        Cardinal.lift.{v, max u v} #((skolemStage L (n + 1)).Functions l)) ≤ max ℵ₀ L.card := by
      simp only [fun l ↦ @Cardinal.lift_id'.{v, u} #((skolemStage L (n + 1)).Functions l),
        ← Cardinal.mk_sigma]
      exact card_functions_sum_skolem₁_le.trans (max_le (le_max_left _ _) ih)
    have h2 : (Cardinal.sum fun l ↦
        Cardinal.lift.{max u v, v} #((skolemStage L (n + 1)).Relations l)) ≤ max ℵ₀ L.card := by
      have hrel (l : ℕ) : #((skolemStage L (n + 1)).Relations l) =
          #((skolemStage L n).Relations l) :=
        Cardinal.mk_congr ⟨fun r ↦ r.elim id Empty.elim, Sum.inl,
          fun | Sum.inl _ => rfl | Sum.inr e => e.elim, fun _ ↦ rfl⟩
      simp only [hrel]
      exact (le_add_self.trans_eq
        (Language.card_eq_card_functions_add_card_relations (L := skolemStage L n)).symm).trans ih
    exact (add_le_add h1 h2).trans (by rw [Cardinal.add_eq_self (le_max_left ℵ₀ L.card)])

/-- Cardinality of `SkolemLang L` is bounded by `max ℵ₀ L.card`. -/
theorem card_skolemLang_le (L : Language.{u, v}) : (SkolemLang L).card ≤ max ℵ₀ L.card := by
  rw [Language.card_eq_card_functions_add_card_relations (L := SkolemLang L)]
  have h1 : (Cardinal.sum fun l ↦
      Cardinal.lift.{v, max u v} #((SkolemLang L).Functions l)) ≤ max ℵ₀ L.card := by
    simp only [fun l ↦ @Cardinal.lift_id'.{v, u} #((SkolemLang L).Functions l), ← Cardinal.mk_sigma]
    let e : (Σ k, (SkolemLang L).Functions k) ≃
        (Σ k, ULift.{v} (L.Functions k)) ⊕
          (Σ n : ℕ, Σ k : ℕ, (skolemStage L n).skolem₁.Functions k) :=
      { toFun := fun | ⟨k, Sum.inl f⟩ => Sum.inl ⟨k, f⟩
                     | ⟨k, Sum.inr ⟨n, φ⟩⟩ => Sum.inr ⟨n, k, φ⟩
        invFun := fun | Sum.inl ⟨k, f⟩ => ⟨k, Sum.inl f⟩
                      | Sum.inr ⟨n, k, φ⟩ => ⟨k, Sum.inr ⟨n, φ⟩⟩
        left_inv := fun ⟨_, fn⟩ ↦ by cases fn <;> rfl
        right_inv := fun | Sum.inl _ => rfl | Sum.inr _ => rfl }
    rw [Cardinal.mk_congr e, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    have hL : #(Σ k, ULift.{v} (L.Functions k)) ≤ max ℵ₀ L.card := by
      rw [Cardinal.mk_sigma]; simp only [Cardinal.mk_uLift]
      exact (le_self_add.trans_eq
        (Language.card_eq_card_functions_add_card_relations (L :=
          L)).symm).trans (le_max_right ℵ₀ _)
    have hS (n : ℕ) : #(Σ k, (skolemStage L n).skolem₁.Functions k) ≤ max ℵ₀ L.card :=
      (Cardinal.mk_le_of_injective (f := fun p : (Σ k, (skolemStage L n).skolem₁.Functions k) ↦
          (⟨p.1, Sum.inr p.2⟩ : Σ k, (skolemStage L (n + 1)).Functions k))
        fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl).trans
        (card_functions_sum_skolem₁_le.trans (max_le (le_max_left _ _) (card_skolemStage_le L n)))
    have hSum : #(Σ n : ℕ, Σ k : ℕ, (skolemStage L n).skolem₁.Functions k) ≤ max ℵ₀ L.card := by
      rw [Cardinal.mk_sigma]; refine (Cardinal.sum_le_sum _ _ hS).trans ?_
      rw [Cardinal.sum_const, Cardinal.mk_nat, Cardinal.lift_aleph0,
        @Cardinal.lift_id'.{0, max u v} (max ℵ₀ L.card)]
      exact (Cardinal.mul_eq_right (le_max_left ℵ₀ L.card) (le_max_left _ _)
        Cardinal.aleph0_ne_zero).le
    exact (add_le_add hL hSum).trans (by rw [Cardinal.add_eq_self (le_max_left ℵ₀ L.card)])
  have h2 : (Cardinal.sum fun l ↦
      Cardinal.lift.{max u v, v} #((SkolemLang L).Relations l)) ≤ max ℵ₀ L.card := by
    rw [congrArg Cardinal.sum (funext fun l ↦ congrFun (@Cardinal.lift_umax.{v, u}) _)]
    exact (le_add_self.trans_eq
      (Language.card_eq_card_functions_add_card_relations (L := L)).symm).trans
      (le_max_right ℵ₀ L.card)
  exact (add_le_add h1 h2).trans (by rw [Cardinal.add_eq_self (le_max_left ℵ₀ L.card)])

/-- Substitutes a tuple of `m`-variable terms into an `n`-ary bounded formula without free
variables. -/
def substTermFormula {L' : Language} {n m : ℕ} (φ : L'.BoundedFormula Empty n)
    (ts : Fin n → L'.Term (Empty ⊕ Fin m)) : L'.BoundedFormula Empty m :=
  (φ.toFormula.subst (Sum.elim Empty.elim ts)).relabel id

/-- Definitional unfolding of `substTermFormula`. -/
theorem substTermFormula_def {L' : Language} {n m : ℕ} (φ : L'.BoundedFormula Empty n)
    (ts : Fin n → L'.Term (Empty ⊕ Fin m)) :
    substTermFormula φ ts = (φ.toFormula.subst (Sum.elim Empty.elim ts)).relabel id :=
  Eq.symm rfl

/-- Substituting terms into `⊥` yields `⊥`. -/
@[simp] theorem substTermFormula_falsum {L' : Language} {n m : ℕ}
    (ts : Fin n → L'.Term (Empty ⊕ Fin m)) :
    substTermFormula (BoundedFormula.falsum : L'.BoundedFormula Empty n) ts =
      BoundedFormula.falsum := by
  rw [substTermFormula_def]; rfl

/-- Semantic evaluation of `substTermFormula`: substituting terms commutes with realization. -/
@[simp] theorem realize_substTermFormula {L' : Language} {M : Type w} [L'.Structure M]
    {n m : ℕ} (φ : L'.BoundedFormula Empty n) (ts : Fin n → L'.Term (Empty ⊕ Fin m))
    (xs : Fin m → M) :
    (substTermFormula φ ts).Realize Empty.elim xs ↔
      φ.Realize Empty.elim (fun i ↦ (ts i).realize (Sum.elim Empty.elim xs)) := by
  rw [substTermFormula, BoundedFormula.realize_relabel, BoundedFormula.realize_subst,
    show (fun a : Empty ⊕ Fin n ↦
        (Sum.elim Empty.elim ts a).realize (Sum.elim Empty.elim (xs ∘ Fin.castAdd 0) ∘ id)) =
      Sum.elim Empty.elim (fun i ↦ (ts i).realize (Sum.elim Empty.elim xs)) from by
      ext (e | i)
      · exact e.elim
      · exact congrArg (fun v ↦ (ts i).realize v)
          (funext fun | Sum.inl e => e.elim | Sum.inr _ => rfl),
    show xs ∘ Fin.natAdd m = Fin.elim0 from Subsingleton.elim _ _]
  exact φ.realize_toFormula _

private noncomputable def termSupport {L' : Language} {I : Type w'} [DecidableEq I] :
    L'.Term I → Finset I
  | .var i => {i}
  | .func _ ts => Finset.univ.biUnion fun j ↦ termSupport (ts j)

private lemma term_factor_finset {L' : Language} {I : Type w'} [LinearOrder I] [DecidableEq I]
    {s : Finset I} (e : Fin s.card ≃o s) :
    ∀ (t : L'.Term I), termSupport t ⊆ s →
      ∃ t' : L'.Term (Empty ⊕ Fin s.card), ∀ {M : Type*} [L'.Structure M] (con : I → M),
        t'.realize (Sum.elim Empty.elim (con ∘ fun j ↦ (e j).1)) = t.realize con
  | .var i, hi => ⟨.var (Sum.inr (e.symm ⟨i, hi (Finset.mem_singleton_self i)⟩)),
      fun con ↦ by simp [Term.realize_var]⟩
  | .func _ ts, hs => by
    choose t's ht's using fun j ↦ term_factor_finset e (ts j)
      fun x hx ↦ hs (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩)
    exact ⟨.func _ t's, fun con ↦ by simp only [Term.realize_func]; congr; ext j; exact ht's j con⟩

/-- **Ehrenfeucht–Mostowski Skolem Hull Existence**: given a linear order `I` and a blueprint
`bp` whose finite fragments are realized injectively in models of `T ∪ skolemTheory L` and which
contains a negated instantiation for every `(p ∈ Γ, ts)`, there is a model `N` of `T` omitting
`Γ` of cardinality between `#I` and `max ℵ₀ (#I + L.card)`. -/
theorem skolemHull {L : Language.{u, v}} (T : L.Theory)
    (Γ : Set (Σ n : ℕ, Set (L.BoundedFormula Empty n)))
    (I : Type w') [LinearOrder I] (bp : ∀ n : ℕ, Set ((SkolemLang L).BoundedFormula Empty n))
    (hfin : ∀ (s : Finset I) (F : Finset (Σ k : ℕ,
        { f : Fin k → I // StrictMono f } × (SkolemLang L).BoundedFormula Empty k)),
      (∀ e ∈ F, e.2.2 ∈ bp e.1 ∧ Set.range e.2.1.1 ⊆ (s : Set I)) →
      ∃ (M : Type w) (_ : Nonempty M) (_ : L.Structure M) (S : (SkolemLang L).Structure M),
        @LHom.IsExpansionOn L (SkolemLang L) (skolemLHom L) M _ S ∧ M ⊨ T ∧
        @Theory.Model (SkolemLang L) M S (skolemTheory L) ∧
        ∃ g : s → M, Function.Injective g ∧ ∀ e ∈ F, ∀ hsub : Set.range e.2.1.1 ⊆ (s : Set I),
          @BoundedFormula.Realize (SkolemLang L) M S Empty e.1 e.2.2 Empty.elim
            (fun j ↦ g ⟨e.2.1.1 j, hsub ⟨j, rfl⟩⟩))
    (homit : ∀ p ∈ Γ, ∀ (n : ℕ) (ts : Fin p.1 → (SkolemLang L).Term (Empty ⊕ Fin n)),
      ∃ ψ ∈ p.2, (substTermFormula ((skolemLHom L).onBoundedFormula ψ) ts).not ∈ bp n) :
    ∃ (N : Type (max u v w')) (_ : L.Structure N),
      N ⊨ T ∧ OmitsTypeFamily N Γ ∧ Cardinal.lift.{max u v} #I ≤ #N ∧
        #N ≤ max ℵ₀ (Cardinal.lift.{max u v} #I + Cardinal.lift.{w'} L.card) := by
  classical
  let L' := SkolemLang L; let LI := L'[[I]]
  let bpTh : LI.Theory := { σ | ∃ (n : ℕ) (f : Fin n → I) (_ : StrictMono f)
    (φ : L'.BoundedFormula Empty n), φ ∈ bp n ∧
      σ = Formula.equivSentence (φ.toFormula.relabel (Sum.elim Empty.elim f)) }
  let Θ : LI.Theory := (L'.lhomWithConstants I).onTheory
    ((skolemLHom L).onTheory T ∪ skolemTheory L) ∪ L'.distinctConstantsTheory Set.univ ∪ bpTh
  have hsat : Θ.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro Θ₀ hΘ₀
    have hdc (σ : LI.Sentence) (h : σ ∈ L'.distinctConstantsTheory Set.univ) :
        ∃ t : Finset I, σ ∈ L'.distinctConstantsTheory (t : Set I) := by
      rw [distinctConstantsTheory_eq_iUnion, Set.mem_iUnion] at h; obtain ⟨t, ht⟩ := h
      exact ⟨t.map ⟨Subtype.val, Subtype.val_injective⟩, by simpa [Set.coe_eq_subtype] using ht⟩
    let ts₀ : Finset (Finset I) := Θ₀.attach.image fun σ ↦
      if h : ∃ t : Finset I, σ.1 ∈ L'.distinctConstantsTheory (t : Set I) then h.choose else ∅
    let bpPred (σ : LI.Sentence) : Prop :=
      ∃ e : Σ k : ℕ, { f : Fin k → I // StrictMono f } × L'.BoundedFormula Empty k,
        e.2.2 ∈ bp e.1 ∧
          σ = Formula.equivSentence (e.2.2.toFormula.relabel (Sum.elim Empty.elim e.2.1.1))
    let S_bp := Θ₀.filter bpPred; have hbp_mem (σ : ↥S_bp) : bpPred σ.1 :=
      (Finset.mem_filter.mp σ.2).2
    let F := S_bp.attach.image fun σ ↦ Classical.choose (hbp_mem σ)
    let s : Finset I := ts₀.biUnion id ∪ F.biUnion fun e ↦ Finset.univ.image e.2.1.1
    have hF_prop : ∀ e ∈ F, e.2.2 ∈ bp e.1 ∧ Set.range e.2.1.1 ⊆ (s : Set I) := fun e he ↦ by
      rw [Finset.mem_image] at he; obtain ⟨σ, _, rfl⟩ := he
      refine ⟨(Classical.choose_spec (hbp_mem σ)).1, fun x ⟨j, hj⟩ ↦ hj ▸ Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _
          (Finset.mem_attach _ σ), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩))⟩
    obtain ⟨M, _, instL, S, _, hMT, hMS, g, hg_inj, hg_real⟩ := hfin s F hF_prop
    let gAll : I → M := fun i ↦ if hi : i ∈ s then g ⟨i, hi⟩ else Classical.arbitrary M
    let _ := instL; let _ := S; let _ : (constantsOn I).Structure M := constantsOn.structure gAll
    have hMod : @Theory.Model LI M (@Language.withConstantsStructure L' M S I _) (Θ₀ : LI.Theory)
      := ⟨fun σ hσ ↦ by
      rcases hΘ₀ hσ with (hT | hD) | hB
      · exact (((L'.lhomWithConstants I).onTheory_model _).mpr
          (Theory.Model.union ((skolemLHom L).onTheory_model T |>.mpr hMT) hMS)).realize_of_mem _ hT
      · obtain ⟨t, ht⟩ := hdc σ hD
        have hex : ∃ t : Finset I, σ ∈ L'.distinctConstantsTheory (t : Set I) := ⟨t, ht⟩
        have hsub : (hex.choose : Set I) ⊆ s := fun i hi ↦ Finset.mem_coe.mpr
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨hex.choose, Finset.mem_image.mpr
            ⟨⟨σ, hσ⟩, Finset.mem_attach _ _, by split_ifs with h' <;> [rfl; exact absurd hex h']⟩,
              hi⟩))
        have hinj : Set.InjOn (fun i : I ↦ (L'.con i : M)) (s : Set I) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
          change gAll i₁ = gAll i₂ at heq; dsimp only [gAll] at heq
          split_ifs at heq with h1 h2
          · exact congrArg Subtype.val (hg_inj heq)
          · exact absurd (Finset.mem_coe.mp hi₂) h2
          · exact absurd (Finset.mem_coe.mp hi₁) h1
          · exact absurd (Finset.mem_coe.mp hi₁) h1
        exact ((model_distinctConstantsTheory L' (s : Set I)).mpr hinj).realize_of_mem _
          (distinctConstantsTheory_mono hsub hex.choose_spec)
      · rcases hB with ⟨n, f, hf, φ, hφ, rfl⟩
        let σ' : ↥S_bp := ⟨_, Finset.mem_filter.mpr ⟨hσ, ⟨⟨n, ⟨f, hf⟩, φ⟩, hφ, rfl⟩⟩⟩
        let e' := Classical.choose (hbp_mem σ')
        have he'_in : e' ∈ F := Finset.mem_image_of_mem _ (Finset.mem_attach _ σ')
        change M ⊨ σ'.1
        rw [(Classical.choose_spec (hbp_mem σ')).2,
          Formula.realize_equivSentence, Formula.realize_relabel, BoundedFormula.realize_toFormula]
        convert hg_real e' he'_in (hF_prop e' he'_in).2 using 2
        change gAll _ = _; dsimp only [gAll]; split_ifs with hj
        · rfl
        · exact absurd (Finset.mem_coe.mp ((hF_prop e' he'_in).2 ⟨_, rfl⟩)) hj⟩
    exact Theory.Model.isSatisfiable M
  let N_big := hsat.some.Carrier; let _ : L'.Structure N_big :=
    (L'.lhomWithConstants I).reduct N_big
  have hMod : N_big ⊨ Θ := Theory.ModelType.is_model hsat.some
  have hT_sk : N_big ⊨ (skolemLHom L).onTheory T ∪ skolemTheory L :=
    ((L'.lhomWithConstants I).onTheory_model _).mp
      (Theory.Model.mono hMod (Set.subset_union_left.trans Set.subset_union_left))
  have hD_big : N_big ⊨ L'.distinctConstantsTheory Set.univ :=
    Theory.Model.mono hMod (Set.subset_union_right.trans Set.subset_union_left)
  have hB_big : N_big ⊨ bpTh := Theory.Model.mono hMod Set.subset_union_right
  let con : I → N_big := fun i ↦ (L'.con i : N_big)
  have hcon_inj : Function.Injective con := fun i₁ i₂ h ↦
    (model_distinctConstantsTheory L' Set.univ).mp hD_big (Set.mem_univ i₁) (Set.mem_univ i₂) h
  let S_hull : L'.Substructure N_big := Substructure.closure L' (Set.range con)
  let E_hull : L'.ElementarySubstructure N_big :=
    ⟨S_hull, skolemSubstructure_isElementary _ (Theory.Model.mono hT_sk Set.subset_union_right)
      S_hull⟩
  let _ : L.Structure E_hull := (skolemLHom L).reduct E_hull
  have hE_T : E_hull ⊨ T := ((skolemLHom L).onTheory_model T).mp
    (@ElementarySubstructure.theory_model L' N_big _ _
      (Theory.Model.mono hT_sk Set.subset_union_left) E_hull)
  have hE_omit : OmitsTypeFamily E_hull Γ :=
    (omitsTypeFamily_iff E_hull Γ).mpr fun p hp ↦
      (omitsFirstOrderType_iff E_hull p.2).mpr fun a ↦ by
    have ha_mem : ∀ i : Fin p.1, ∃ t : L'.Term I, t.realize con = (a i).1 := fun i ↦ by
      obtain ⟨t₀, ht₀⟩ := Substructure.mem_closure_iff_exists_term.mp (a i).2
      refine ⟨t₀.relabel fun v ↦ (Set.mem_range.mp v.2).choose, ?_⟩
      rw [Term.realize_relabel, ← ht₀]; congr; ext v; exact (Set.mem_range.mp v.2).choose_spec
    choose ts_I hts_I using ha_mem
    let s : Finset I := Finset.univ.biUnion fun i ↦ termSupport (ts_I i)
    let eo : Fin s.card ≃o s := s.orderIsoOfFin rfl
    choose ts hts using fun i ↦ term_factor_finset eo (ts_I i)
      (Finset.subset_biUnion_of_mem (fun k ↦ termSupport (ts_I k)) (Finset.mem_univ i))
    obtain ⟨ψ, hψ_mem, hψ_bp⟩ := homit p hp s.card ts
    refine ⟨ψ, hψ_mem, fun hreal ↦ ?_⟩
    have hreal_big : @BoundedFormula.Realize L' N_big _ Empty p.1
        ((skolemLHom L).onBoundedFormula ψ) Empty.elim (fun i ↦ (a i).1) := by
      have h1 := (E_hull.subtype.map_boundedFormula ((skolemLHom L).onBoundedFormula ψ)
        Empty.elim a).mpr ((LHom.realize_onBoundedFormula (skolemLHom L) ψ).mpr hreal)
      rwa [show (⇑E_hull.subtype ∘ Empty.elim : Empty → N_big) = Empty.elim from
        funext fun e ↦ e.elim] at h1
    have hsub_real := hB_big.realize_of_mem _
      ⟨s.card, fun j ↦ (eo j).1, fun _ _ h ↦ Subtype.coe_lt_coe.mpr (eo.strictMono h),
        _, hψ_bp, rfl⟩
    rw [Formula.realize_equivSentence, Formula.realize_relabel, BoundedFormula.realize_toFormula,
      BoundedFormula.realize_not, show (((fun a ↦ (L'.con a : N_big)) ∘
        Sum.elim Empty.elim fun j ↦ (eo j).1) ∘ Sum.inl) = Empty.elim from
          funext fun e ↦ e.elim, realize_substTermFormula] at hsub_real
    exact hsub_real (by
      rwa [show (((fun a ↦ (L'.con a : N_big)) ∘ Sum.elim Empty.elim fun j ↦ (eo j).1) ∘
          Sum.inr) = con ∘ fun j ↦ (eo j).1 from rfl,
        show (fun i ↦ (ts i).realize (Sum.elim Empty.elim (con ∘ fun j ↦ (eo j).1))) =
          fun i ↦ (a i).1 from funext fun i ↦ (hts i con).trans (hts_I i)])
  have hcard_lo : Cardinal.lift.{max u v} #I ≤ #E_hull := by
    have hinj := Cardinal.lift_mk_le'.mpr
      ⟨⟨fun i ↦ (⟨con i, Substructure.subset_closure ⟨i, rfl⟩⟩ : ↥E_hull),
        fun _ _ h ↦ hcon_inj (congrArg Subtype.val h)⟩⟩
    rwa [congrFun (@Cardinal.lift_umax.{w', max u v}) #I,
      @Cardinal.lift_id'.{w', max u v} #E_hull] at hinj
  refine ⟨E_hull, inferInstance, hE_T, hE_omit, hcard_lo, ?_⟩
  let κ : Cardinal.{max u v w'} := max ℵ₀ (Cardinal.lift.{max u v} #I + Cardinal.lift.{w'} L.card)
  have hF : Cardinal.lift.{max u v w'} #(Σ k, L'.Functions k) ≤ κ := by
    have h1 : #(Σ k, L'.Functions k) ≤ max ℵ₀ L.card := by
      rw [Cardinal.mk_sigma, show (Cardinal.sum fun l ↦ #(L'.Functions l)) =
          Cardinal.sum fun l ↦ Cardinal.lift.{v, max u v} #(L'.Functions l) from
            congrArg Cardinal.sum (funext fun l ↦ (@Cardinal.lift_id'.{v, u} _).symm)]
      exact (le_self_add.trans_eq
        (Language.card_eq_card_functions_add_card_relations (L := L')).symm).trans
        (card_skolemLang_le L)
    have h2 := Cardinal.lift_le.{w'}.mpr h1
    rw [Cardinal.lift_max, Cardinal.lift_aleph0,
      ← congrFun (@Cardinal.lift_umax.{max u v, w'}) _] at h2
    exact h2.trans (max_le (le_max_left _ _) (le_max_of_le_right le_add_self))
  have hS : Cardinal.lift.{max u v} #(Set.range con) ≤ κ := by
    have hr := Cardinal.mk_range_le_lift (f := con)
    rw [@Cardinal.lift_id'.{w', max u v} #(Set.range con),
      congrFun (@Cardinal.lift_umax.{w', max u v}) #I] at hr
    rw [@Cardinal.lift_id'.{max u v, w'} #(Set.range con)]
    exact hr.trans (le_self_add.trans (le_max_right _ _))
  have hcl := Substructure.lift_mk_closure_le (L := L') (M := N_big) (κ := κ)
    (le_max_left _ _) hF hS
  rwa [@Cardinal.lift_id'.{max u v, w'} #↥S_hull] at hcl

private lemma regular_pigeonhole_lift {c_top μ : Cardinal.{w}} (hc : c_top.IsRegular)
    (hμ : μ < c_top) {C : Type w'} (hC : Cardinal.lift.{w} #C ≤ Cardinal.lift.{w'} μ)
    (f : c_top.ord.ToType → C) : ∃ y : C, ∀ β, ∃ γ, β ≤ γ ∧ f γ = y := by
  have hle : Cardinal.lift.{w} #C ≤ Cardinal.lift.{w'} #(μ.out) := by rwa [Cardinal.mk_out]
  obtain ⟨eC⟩ := Cardinal.lift_mk_le'.mp hle
  let S : μ.out → Set c_top.ord.ToType := fun z ↦ { β | eC (f β) = z }
  have hne : ¬ ∀ z : μ.out, ∃ β₀, ∀ γ, β₀ ≤ γ → eC (f γ) ≠ z := fun h ↦ by
    choose β₀ hβ₀ using h
    have hlt (z : μ.out) : #(S z) < c_top :=
      (Cardinal.mk_le_mk_of_subset (s := S z) (t := Set.Iio (β₀ z)) fun γ hγ ↦
        lt_of_not_ge fun hge ↦ hβ₀ z γ hge hγ).trans_lt
          ((Cardinal.mk_Iio_lt (β₀ z) (by simp)).trans_eq (by simp))
    have hU :=
      (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hc (by rwa [Cardinal.mk_out])).mpr hlt
    rw [Set.eq_univ_iff_forall.mpr fun β ↦ Set.mem_iUnion.mpr ⟨eC (f β), rfl⟩, Cardinal.mk_univ,
      Cardinal.mk_ord_toType] at hU; exact lt_irrefl _ hU
  push Not at hne; obtain ⟨z, hz⟩ := hne
  have hne_ord : Nonempty c_top.ord.ToType := Cardinal.mk_ne_zero_iff.mp (by simp [hc.ne_zero])
  obtain ⟨γ₀, -, hγ₀⟩ := hz hne_ord.some
  exact ⟨f γ₀, fun β ↦ let ⟨γ, hβγ, hγz⟩ := hz β; ⟨γ, hβγ, eC.injective (hγz.trans hγ₀.symm)⟩⟩

private lemma beth_add_nat (ξ : Ordinal.{w}) : ∀ n : ℕ, ℶ_ (ξ + n) = Cardinal.bethFrom (ℶ_ ξ) n
  | 0 => by simp [Cardinal.bethFrom_zero]
  | n + 1 => by
    rw [Nat.cast_succ, ← add_assoc, Cardinal.beth_add_one, Cardinal.bethFrom_add_one, beth_add_nat]

private lemma add_nat_lt_of_isSuccLimit {a b : Ordinal.{w}} (hb : Order.IsSuccLimit b)
    (ha : a < b) : ∀ n : ℕ, a + n < b
  | 0 => by simpa using ha
  | n + 1 => by
    rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]
    exact hb.succ_lt (add_nat_lt_of_isSuccLimit hb ha n)

private lemma erdosRado_step {c_top μ : Cardinal.{w}} (hc : c_top.IsRegular) (hμ_inf : ℵ₀ ≤ μ)
    (hμ : μ < c_top) (α₀ : c_top.ord.ToType) (hα₀ : μ ≤ ℶ_ (Ordinal.ToType.mk.symm α₀).1)
    {M : Type w} (H : c_top.ord.ToType → Set M)
    (hH : ∀ β, α₀ ≤ β → ℶ_ (Ordinal.ToType.mk.symm β).1 ≤ #(H β)) (k : ℕ) {C : Type w'}
    (hC : Cardinal.lift.{w} #C ≤ Cardinal.lift.{w'} μ) (col : {s : Finset M // s.card = k} → C) :
    ∃ (cStar : C) (H' : c_top.ord.ToType → Set M),
      (∀ β, α₀ ≤ β → ∃ γ, α₀ ≤ γ ∧ H' β ⊆ H γ) ∧
      (∀ β, α₀ ≤ β → ℶ_ (Ordinal.ToType.mk.symm β).1 ≤ #(H' β)) ∧
      (∀ β, α₀ ≤ β → ∀ s : Finset M, ∀ hs : s.card = k,
        (s : Set M) ⊆ H' β → col ⟨s, hs⟩ = cStar) := by
  classical
  have hH₀_inf : (H α₀).Infinite := Set.infinite_coe_iff.mp
    ((Cardinal.infinite_iff (α := ↥(H α₀))).mpr (hμ_inf.trans (hα₀.trans (hH α₀ le_rfl))))
  obtain ⟨t_init, _, ht_init⟩ := hH₀_inf.exists_subset_card_eq k
  let _ : Nonempty C := ⟨col ⟨t_init, ht_init⟩⟩
  rcases k with _ | n
  · exact ⟨col ⟨∅, Finset.card_empty⟩, H, fun β hβ ↦ ⟨β, hβ, Subset.rfl⟩, hH,
      fun β _ s hs _ ↦ by obtain rfl := Finset.card_eq_zero.mp hs; rfl⟩
  · have hc_lim := Cardinal.isSuccLimit_ord hc.aleph0_le
    have hstep (β : c_top.ord.ToType) (hβ : α₀ ≤ β) : ∃ (col_C : C) (S : Set M)
        (γ : c_top.ord.ToType), α₀ ≤ γ ∧ S ⊆ H γ ∧ ℶ_ (Ordinal.ToType.mk.symm β).1 ≤ #S ∧
        ∀ s : Finset M, ∀ hs : s.card = n + 1, (s : Set M) ⊆ S → col ⟨s, hs⟩ = col_C := by
      let ξ := (Ordinal.ToType.mk.symm β).1
      have hμθ : μ ≤ ℶ_ ξ :=
        hα₀.trans (Cardinal.beth_le_beth.mpr (Ordinal.ToType.mk.symm.monotone hβ))
      have hθ : ℵ₀ ≤ ℶ_ ξ := hμ_inf.trans hμθ
      let γ := Ordinal.ToType.mk
        ⟨ξ + (n + 1 : ℕ), add_nat_lt_of_isSuccLimit hc_lim (Ordinal.ToType.mk.symm β).2 (n + 1)⟩
      have hβγ : β ≤ γ := (Ordinal.ToType.mk.symm.le_iff_le).mp <| by
        dsimp only [γ]; rw [OrderIso.symm_apply_apply]; exact Subtype.mk_le_mk.mpr le_self_add
      have hγ_card : ℶ_ (ξ + (n + 1 : ℕ)) ≤ #(H γ) := by simpa [γ] using hH γ (hβ.trans hβγ)
      let κ₁ := Order.succ (Cardinal.bethFrom (ℶ_ ξ) n)
      have hκ₁_le : κ₁ ≤ #(H γ) := (Order.succ_le_of_lt <| by
        rw [← beth_add_nat ξ n, Nat.cast_succ, ← add_assoc, Cardinal.beth_add_one]
        exact Cardinal.cantor _).trans hγ_card
      obtain ⟨eX⟩ := (Cardinal.le_def κ₁.out ↥(H γ)).mp (by rw [Cardinal.mk_out]; exact hκ₁_le)
      obtain ⟨eC⟩ := Cardinal.lift_mk_le'.mp
        (by rw [Cardinal.mk_out]; exact hC.trans (Cardinal.lift_le.mpr hμθ) :
          Cardinal.lift.{w} #C ≤ Cardinal.lift.{w'} #((ℶ_ ξ).out))
      let embX : κ₁.out ↪ M := ⟨fun x ↦ (eX x).1, Subtype.val_injective.comp eX.injective⟩
      let c' : {s : Finset κ₁.out // s.card = n + 1} → (ℶ_ ξ).out :=
        fun s ↦ eC (col ⟨s.1.map embX, by simp [s.2]⟩)
      obtain ⟨S₀, hS₀_card, hS₀_mono⟩ := Cardinal.cardPartitionArrow_bethFrom_succ hθ n
        κ₁.out (Cardinal.mk_out κ₁) (ℶ_ ξ).out (Cardinal.mk_out (ℶ_ ξ)) c'
      obtain ⟨col0, hcol0⟩ := Set.isMonochromatic_iff.mp hS₀_mono
      have hS₀_inf : S₀.Infinite := Set.infinite_coe_iff.mp
        ((Cardinal.infinite_iff (α := ↥S₀)).mpr (hS₀_card.symm ▸ hθ.trans (Order.le_succ _)))
      obtain ⟨u₀, hu₀_sub, hu₀_card⟩ := hS₀_inf.exists_subset_card_eq (n + 1)
      let col_C := col ⟨u₀.map embX, by simp [hu₀_card]⟩
      have hcol_eq : eC col_C = col0 := hcol0 ⟨u₀, hu₀_card⟩ hu₀_sub
      refine ⟨col_C, embX '' S₀, γ, hβ.trans hβγ, fun x ⟨y, _, hy⟩ ↦ hy ▸ (eX y).2,
        (by rw [Cardinal.mk_image_eq embX.injective, hS₀_card]; exact Order.le_succ _),
        fun s hs hsS ↦ ?_⟩
      have heq_map : ∃ u : Finset κ₁.out, (u : Set κ₁.out) ⊆ S₀ ∧ u.map embX = s := by
        choose g hgS hg_eq using fun x : s ↦ hsS x.2
        have hg_inj : Function.Injective g :=
          fun x₁ x₂ h ↦ Subtype.ext <| by rw [← hg_eq x₁, ← hg_eq x₂, h]
        refine ⟨s.attach.map ⟨g, hg_inj⟩, fun y hy ↦ ?_, Finset.ext fun z ↦ ?_⟩
        · obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy); exact hgS x
        · simp only [Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨y, ⟨x, hxy⟩, hyz⟩ ↦ hyz ▸ hxy ▸ (hg_eq x).symm ▸ x.2,
            fun hz ↦ ⟨g ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, hg_eq ⟨z, hz⟩⟩⟩
      obtain ⟨u, huS, rfl⟩ := heq_map
      exact eC.injective ((hcol0 ⟨u, by simpa using hs⟩ huS).trans hcol_eq.symm)
    let f : c_top.ord.ToType → C :=
      fun β ↦ if h : α₀ ≤ β then (hstep β h).choose else Classical.arbitrary C
    obtain ⟨cStar, hcStar⟩ := regular_pigeonhole_lift hc hμ hC f
    let pick (β) := (hcStar β).choose
    have hpick_le (β) : β ≤ pick β := (hcStar β).choose_spec.1
    let hpick_ge (β) (h : α₀ ≤ β) : α₀ ≤ pick β := h.trans (hpick_le β)
    let H' : c_top.ord.ToType → Set M :=
      fun β ↦ if h : α₀ ≤ β then (hstep (pick β) (hpick_ge β h)).choose_spec.choose else ∅
    refine ⟨cStar, H', fun β hβ ↦ ?_, fun β hβ ↦ ?_, fun β hβ s hs hsS ↦ ?_⟩
    · dsimp only [H']; rw [dite_eq_left_of_eq_true (eq_true hβ)]
      obtain ⟨γ, hγ, hsub, _, _⟩ := (hstep (pick β) (hpick_ge β hβ)).choose_spec.choose_spec
      exact ⟨γ, hγ, hsub⟩
    · dsimp only [H']; rw [dite_eq_left_of_eq_true (eq_true hβ)]
      obtain ⟨_, _, _, hcard, _⟩ := (hstep (pick β) (hpick_ge β hβ)).choose_spec.choose_spec
      exact (Cardinal.beth_le_beth.mpr (Ordinal.ToType.mk.symm.monotone (hpick_le β))).trans hcard
    · dsimp only [H'] at hsS; rw [dite_eq_left_of_eq_true (eq_true hβ)] at hsS
      obtain ⟨_, _, _, _, hmon⟩ := (hstep (pick β) (hpick_ge β hβ)).choose_spec.choose_spec
      have hfc : (hstep (pick β) (hpick_ge β hβ)).choose = cStar := by
        have := (hcStar β).choose_spec.2; dsimp only [f] at this
        rwa [dite_eq_left_of_eq_true (eq_true (hpick_ge β hβ))] at this
      exact (hmon s hs hsS).trans hfc

private lemma erdosRado_nat_seq {c_top μ : Cardinal.{w}} (hc : c_top.IsRegular) (hμ_inf : ℵ₀ ≤ μ)
    (hμ : μ < c_top) (α₀ : c_top.ord.ToType) (hα₀ : μ ≤ ℶ_ (Ordinal.ToType.mk.symm α₀).1)
    {M : Type w} (H₀ : c_top.ord.ToType → Set M)
    (hH₀ : ∀ β, α₀ ≤ β → ℶ_ (Ordinal.ToType.mk.symm β).1 ≤ #(H₀ β))
    (k : ℕ → ℕ) (C : ℕ → Type w') (hC : ∀ m, Cardinal.lift.{w} #(C m) ≤ Cardinal.lift.{w'} μ)
    (col : ∀ m, {s : Finset M // s.card = k m} → C m) :
    ∃ (cStar : ∀ m, C m) (H : ℕ → c_top.ord.ToType → Set M),
      (∀ m β, α₀ ≤ β → ∃ γ, α₀ ≤ γ ∧ H (m + 1) β ⊆ H m γ) ∧
      (∀ m β, α₀ ≤ β → ℶ_ (Ordinal.ToType.mk.symm β).1 ≤ #(H m β)) ∧
      (∀ m β, α₀ ≤ β → ∀ s : Finset M, ∀ hs : s.card = k m,
        (s : Set M) ⊆ H (m + 1) β → col m ⟨s, hs⟩ = cStar m) := by
  let R (m : ℕ) := { H : c_top.ord.ToType → Set M //
    ∀ β, α₀ ≤ β → ℶ_ (Ordinal.ToType.mk.symm β).1 ≤ #(H β) }
  let step (m : ℕ) (H : R m) : Σ' (c : C m) (H' : R (m + 1)),
      (∀ β, α₀ ≤ β → ∃ γ, α₀ ≤ γ ∧ H'.1 β ⊆ H.1 γ) ∧
      (∀ β, α₀ ≤ β → ∀ s : Finset M, ∀ hs : s.card = k m,
        (s : Set M) ⊆ H'.1 β → col m ⟨s, hs⟩ = c) := by
    have ex := erdosRado_step hc hμ_inf hμ α₀ hα₀ H.1 H.2 (k m) (hC m) (col m)
    exact ⟨ex.choose, ⟨ex.choose_spec.choose, ex.choose_spec.choose_spec.2.1⟩,
      ex.choose_spec.choose_spec.1, ex.choose_spec.choose_spec.2.2⟩
  let seq : ∀ m, R m := Nat.rec ⟨H₀, hH₀⟩ fun m prev ↦ (step m prev).2.1
  exact ⟨fun m ↦ (step m (seq m)).1, fun m ↦ (seq m).1,
    fun m ↦ (step m (seq m)).2.2.1, fun m ↦ (seq m).2, fun m ↦ (step m (seq m)).2.2.2⟩

private lemma erdosRado_seq_mono {c_top : Cardinal.{w}} {α₀ : c_top.ord.ToType} {M : Type w}
    (H : ℕ → c_top.ord.ToType → Set M)
    (hstep : ∀ m β, α₀ ≤ β → ∃ γ, α₀ ≤ γ ∧ H (m + 1) β ⊆ H m γ)
    {j m : ℕ} (hjm : j ≤ m) : ∀ β, α₀ ≤ β → ∃ γ, α₀ ≤ γ ∧ H m β ⊆ H j γ := by
  induction hjm with
  | refl => exact fun β hβ ↦ ⟨β, hβ, Subset.rfl⟩
  | step _ ih =>
    intro β hβ; obtain ⟨γ₁, hγ₁, hsub₁⟩ := hstep _ β hβ
    obtain ⟨γ₂, hγ₂, hsub₂⟩ := ih γ₁ hγ₁; exact ⟨γ₂, hγ₂, hsub₁.trans hsub₂⟩

private lemma erdosRado_hull_embed {c_top μ : Cardinal.{w}} {α₀ : c_top.ord.ToType}
    (hμ_inf : ℵ₀ ≤ μ) (hα₀ : μ ≤ ℶ_ (Ordinal.ToType.mk.symm α₀).1)
    {M : Type w} [LinearOrder M] (H : ℕ → c_top.ord.ToType → Set M)
    (hH_step : ∀ m β, α₀ ≤ β → ∃ γ, α₀ ≤ γ ∧ H (m + 1) β ⊆ H m γ)
    (hH_card : ∀ m β, α₀ ≤ β → ℶ_ (Ordinal.ToType.mk.symm β).1 ≤ #(H m β))
    {I : Type*} [LinearOrder I] (s : Finset I) (K : ℕ) :
    ∃ g : s → M, Function.Injective g ∧ ∀ {k m : ℕ} (f : Fin k → I) (_ : StrictMono f)
      (hsub : Set.range f ⊆ (s : Set I)), m + 1 ≤ K → ∃ γ, α₀ ≤ γ ∧ ∃ (t : Finset M)
        (ht : t.card = k), (t : Set M) ⊆ H (m + 1) γ ∧
          (fun j ↦ g ⟨f j, hsub ⟨j, rfl⟩⟩) = t.orderEmbOfFin ht := by
  classical
  have hK_inf : (H K α₀).Infinite := Set.infinite_coe_iff.mp
    ((Cardinal.infinite_iff (α := ↥(H K α₀))).mpr (hμ_inf.trans (hα₀.trans (hH_card K α₀ le_rfl))))
  obtain ⟨t₀, ht₀_sub, ht₀_card⟩ := hK_inf.exists_subset_card_eq s.card
  let eo_s := (s.orderIsoOfFin rfl).symm; let eo_t := t₀.orderIsoOfFin ht₀_card
  let g : s → M := fun x ↦ (eo_t (eo_s x)).1
  refine ⟨g, fun x₁ x₂ h ↦ eo_s.injective (eo_t.injective (Subtype.ext h)),
    fun {k m} f hf hsub hm ↦ ?_⟩
  let f_e : Fin k → M := fun j ↦ g ⟨f j, hsub ⟨j, rfl⟩⟩
  have hf_mono : StrictMono f_e := fun j₁ j₂ h ↦ eo_t.strictMono (eo_s.strictMono (hf h))
  let t_e : Finset M := Finset.univ.image f_e
  have hte_card : t_e.card = k := by
    rw [Finset.card_image_of_injective _ hf_mono.injective, Finset.card_fin]
  have hfe_eq : f_e = t_e.orderEmbOfFin hte_card := Finset.orderEmbOfFin_unique hte_card
    (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)) hf_mono
  obtain ⟨γ, hγ, hH_sub⟩ := erdosRado_seq_mono H hH_step hm α₀ le_rfl
  exact ⟨γ, hγ, t_e, hte_card, fun x hx ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact hH_sub (ht₀_sub (eo_t (eo_s ⟨f j, hsub ⟨j, rfl⟩⟩)).2), hfe_eq⟩

private lemma shrink_hull_model {L : Language.{u, v}} (T : L.Theory)
    (Γ : Set (Σ n : ℕ, Set (L.BoundedFormula Empty n))) {N₀ : Type (max u v w')}
    [L.Structure N₀] (hT : N₀ ⊨ T) (hOmit : OmitsTypeFamily N₀ Γ) (κ' : Cardinal.{w'})
    (hlo : Cardinal.lift.{max u v} κ' ≤ #N₀) (hhi : #N₀ ≤ Cardinal.lift.{max u v} κ') :
    ∃ (N : Type w') (_ : L.Structure N), N ⊨ T ∧ OmitsTypeFamily N Γ ∧ κ' ≤ #N := by
  have hle : Cardinal.lift.{w', max u v w'} #N₀ ≤ Cardinal.lift.{max u v w', w'} #(κ'.out) := by
    rw [Cardinal.lift_id'.{w', max u v}, Cardinal.mk_out,
      congrFun (@Cardinal.lift_umax.{w', max u v}) κ']; exact hhi
  obtain ⟨f⟩ := Cardinal.lift_mk_le'.mp hle
  have : Small.{w'} N₀ := small_of_injective f.injective
  let N := Shrink.{w'} N₀; let e := equivShrink.{w'} N₀
  let _ : L.Structure N := e.inducedStructure; let eqv := e.inducedStructureEquiv (L := L)
  have hTN : N ⊨ T := (eqv.toElementaryEmbedding.theory_model_iff T).mp hT
  have hON : OmitsTypeFamily N Γ :=
    (omitsTypeFamily_iff N Γ).mpr fun p hp ↦ (omitsFirstOrderType_iff N p.2).mpr fun a ↦ by
    obtain ⟨φ, hφ, hnr⟩ :=
      (omitsFirstOrderType_iff N₀ p.2).mp ((omitsTypeFamily_iff N₀ Γ).mp hOmit p hp)
        (fun i ↦ e.symm (a i))
    refine ⟨φ, hφ, fun hr ↦ hnr ?_⟩
    have h1 := (StrongHomClass.realize_boundedFormula eqv φ (v := Empty.elim)
      (xs := fun i ↦ e.symm (a i))).mp
    rw [show (⇑eqv ∘ Empty.elim : Empty → N) = Empty.elim from funext fun x ↦ x.elim,
      show (⇑eqv ∘ fun i ↦ e.symm (a i)) = a from funext fun i ↦ e.apply_symm_apply (a i)] at h1
    exact h1 hr
  have h_eq : #N₀ = Cardinal.lift.{max u v w', w'} #N := by
    rw [← Cardinal.lift_id'.{w', max u v} #N₀]; exact Cardinal.lift_mk_eq'.{max u v w', w'}.mpr ⟨e⟩
  have hlo' : Cardinal.lift.{max u v} κ' ≤ Cardinal.lift.{max u v w', w'} #N := hlo.trans_eq h_eq
  rw [congrFun (@Cardinal.lift_umax.{w', max u v}) #N] at hlo'
  exact ⟨N, inferInstance, hTN, hON, Cardinal.lift_le.{max u v}.mp hlo'⟩

/-- **Morley's Omitting Types Hanf Number (Countable Language)**: if a countable language $L$,
an $L$-theory $T$, and a countable type family $\Gamma$ admit a model $M \models T$ omitting
$\Gamma$ of cardinality $\ge \beth_{\omega_1}$, then $T$ has arbitrarily large models omitting
$\Gamma$. -/
theorem morleyOmittingTypes_bethOmega1_hanf {L : Language.{u, v}} (hL : L.card ≤ ℵ₀)
    (T : L.Theory) (Γ : Set (Σ n : ℕ, Set (L.BoundedFormula Empty n))) (hΓ : #Γ ≤ ℵ₀)
    (M : Type w) [L.Structure M] (hMT : M ⊨ T) (hM_omit : OmitsTypeFamily M Γ)
    (hM_card : ℶ_ (ℵ₁ : Cardinal.{w}).ord ≤ #M) :
    ∀ κ : Cardinal.{w'}, ∃ (N : Type w') (_ : L.Structure N),
      N ⊨ T ∧ OmitsTypeFamily N Γ ∧ κ ≤ #N := by
  classical
  intro κ
  have hM_inf : ℵ₀ ≤ #M := (Cardinal.aleph0_le_beth _).trans hM_card
  let _ : Nonempty M := Cardinal.mk_ne_zero_iff.mp (Cardinal.aleph0_pos.trans_le hM_inf).ne'
  let _ := skolemExpansion L M; have := skolemExpansion_isExpansionOn L M
  let _ : LinearOrder M := linearOrderOfSTO WellOrderingRel
  let Q := (Σ k : ℕ, (SkolemLang L).BoundedFormula Empty k) ⊕
    (Σ (p : Γ) (k : ℕ), Fin p.1.1 → (SkolemLang L).Term (Empty ⊕ Fin k))
  have hsk_card : (SkolemLang L).card ≤ ℵ₀ := (card_skolemLang_le L).trans (max_le le_rfl hL)
  have hbf_cnt : Countable (Σ k : ℕ, (SkolemLang L).BoundedFormula Empty k) := by
    rw [← Cardinal.mk_le_aleph0_iff]; exact BoundedFormula.card_le.trans (by simp [hsk_card])
  have htm_cnt (k : ℕ) : Countable ((SkolemLang L).Term (Empty ⊕ Fin k)) := by
    rw [← Cardinal.mk_le_aleph0_iff]; refine Term.card_le.trans (max_le le_rfl ?_)
    have hfun : #(Σ i, (SkolemLang L).Functions i) ≤ ℵ₀ := by
      rw [Cardinal.mk_sigma, show (Cardinal.sum fun l ↦ #((SkolemLang L).Functions l)) =
          Cardinal.sum fun l ↦ Cardinal.lift.{v, max u v} #((SkolemLang L).Functions l) from
            congrArg Cardinal.sum (funext fun l ↦ (@Cardinal.lift_id'.{v, u} _).symm)]
      exact (le_self_add.trans_eq
        (Language.card_eq_card_functions_add_card_relations
          (L := SkolemLang L)).symm).trans hsk_card
    simp only [Cardinal.mk_sum, Cardinal.mk_empty, Cardinal.mk_fin, zero_add, Cardinal.lift_id']
    exact Cardinal.add_le_of_le le_rfl (by simp) hfun
  have : Countable Γ := Cardinal.mk_le_aleph0_iff.mp hΓ
  have : Countable Q := inferInstance; have : Nonempty Q := ⟨Sum.inl ⟨0, .falsum⟩⟩
  obtain ⟨enum, henum⟩ := _root_.exists_surjective_nat Q
  let C : Type (max u v) := Bool ⊕ (Σ r : ℕ, L.BoundedFormula Empty r)
  have hC : Cardinal.lift.{w} #C ≤ Cardinal.lift.{max u v} (ℵ₀ : Cardinal.{w}) := by
    have hbfL : #(Σ r : ℕ, L.BoundedFormula Empty r) ≤ ℵ₀ :=
      BoundedFormula.card_le.trans (by simp [hL])
    have hC0 : #C ≤ ℵ₀ := by
      dsimp only [C]; rw [Cardinal.mk_sum, Cardinal.mk_bool, Cardinal.lift_two, Cardinal.lift_id']
      exact Cardinal.add_le_of_le le_rfl (by simp) hbfL
    exact (Cardinal.lift_le.{w}.mpr hC0).trans (by simp)
  have hM_omit' : ∀ p ∈ Γ, ∀ a : Fin p.1 → M, ∃ φ ∈ p.2, ¬ φ.Realize Empty.elim a :=
    fun p hp ↦ (omitsFirstOrderType_iff M p.2).mp ((omitsTypeFamily_iff M Γ).mp hM_omit p hp)
  let arity : Q → ℕ := fun | Sum.inl ⟨k, _⟩ => k | Sum.inr ⟨_, k, _⟩ => k
  let colQ : ∀ q : Q, ∀ s : Finset M, s.card = arity q → C
    | Sum.inl ⟨_, φ⟩, s, hs => Sum.inl <| decide <|
        @BoundedFormula.Realize (SkolemLang L) M (skolemExpansion L M) Empty _ φ Empty.elim
          (s.orderEmbOfFin hs)
    | Sum.inr ⟨p, _, ts⟩, s, hs => Sum.inr ⟨p.1.1,
        (hM_omit' p.1 p.2 fun i ↦
          (ts i).realize (Sum.elim Empty.elim (s.orderEmbOfFin hs))).choose⟩
  let col : ∀ m : ℕ, {s : Finset M // s.card = arity (enum m)} → C :=
    fun m s ↦ colQ (enum m) s.1 s.2
  have hcolQ (m : ℕ) (q : Q) (hq : enum m = q) (s : Finset M) (hs : s.card = arity q) :
      col m ⟨s, by simpa [hq] using hs⟩ = colQ q s hs := by subst hq; rfl
  let α₀ : (ℵ₁ : Cardinal.{w}).ord.ToType :=
    Ordinal.ToType.mk ⟨0, Cardinal.isRegular_aleph_one.ord_pos⟩
  have hα₀ : (ℵ₀ : Cardinal.{w}) ≤ ℶ_ (Ordinal.ToType.mk.symm α₀).1 := by simp [α₀]
  have hH₀ (β : (ℵ₁ : Cardinal.{w}).ord.ToType) (_ : α₀ ≤ β) :
      ℶ_ (Ordinal.ToType.mk.symm β).1 ≤ #(Set.univ : Set M) := by
    rw [Cardinal.mk_univ]
    exact (Cardinal.beth_le_beth.mpr (Ordinal.ToType.mk.symm β).2.le).trans hM_card
  obtain ⟨cStar, H, hH_step, hH_card, hH_mono⟩ := erdosRado_nat_seq Cardinal.isRegular_aleph_one
    le_rfl Cardinal.aleph0_lt_aleph_one α₀ hα₀ (fun _ ↦ Set.univ) hH₀ (arity ∘ enum) (fun _ ↦ C)
    (fun _ ↦ hC) col
  let bp (n : ℕ) : Set ((SkolemLang L).BoundedFormula Empty n) :=
    { φ | (∃ m, enum m = Sum.inl ⟨n, φ⟩ ∧ cStar m = Sum.inl true) ∨
      ∃ (p : Γ) (ts : Fin p.1.1 → (SkolemLang L).Term (Empty ⊕ Fin n))
        (m : ℕ) (ψ : L.BoundedFormula Empty p.1.1),
        enum m = Sum.inr ⟨p, n, ts⟩ ∧ cStar m = Sum.inr ⟨p.1.1, ψ⟩ ∧ ψ ∈ p.1.2 ∧
          φ = (substTermFormula ((skolemLHom L).onBoundedFormula ψ) ts).not }
  let κ' : Cardinal.{w'} := max ℵ₀ κ; let I : Type w' := κ'.ord.ToType
  have hull := skolemHull T Γ I bp (fun s F hF ↦ ?_) (fun p hp n ts ↦ ?_)
  · obtain ⟨N₀, _, hTN, hON, hlo, hhi⟩ := hull; have hI : #I = κ' := Cardinal.mk_ord_toType κ'
    have hhi' : #N₀ ≤ Cardinal.lift.{max u v} κ' := hhi.trans <| by
      rw [hI]
      have h0 : (ℵ₀ : Cardinal.{max u v w'}) ≤ Cardinal.lift.{max u v} κ' := by
        simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{max u v}.mpr (le_max_left ℵ₀ κ)
      exact max_le h0 (Cardinal.add_le_of_le h0 le_rfl
        ((Cardinal.lift_le.{w'}.mpr hL).trans (by simpa only [Cardinal.lift_aleph0] using h0)))
    exact shrink_hull_model T Γ hTN hON κ' (hI ▸ hlo) hhi' |>.elim fun N ⟨_, h1, h2, h3⟩ ↦
      ⟨N, inferInstance, h1, h2, (le_max_right ℵ₀ κ).trans h3⟩
  · have hF_ex : ∀ e ∈ F, ∃ m : ℕ, arity (enum m) = e.1 ∧
        ∀ γ, α₀ ≤ γ → ∀ t : Finset M, ∀ ht : t.card = e.1, (t : Set M) ⊆ H (m + 1) γ →
          @BoundedFormula.Realize (SkolemLang L) M (skolemExpansion L M) Empty e.1 e.2.2 Empty.elim
            (t.orderEmbOfFin ht) := fun e he ↦ by
      rcases (hF e he).1 with ⟨m, hm, hc⟩ | ⟨p, ts, m, ψ, hm, hc, _, heq⟩
      · exact ⟨m, by simp [arity, hm], fun γ hγ t ht htH ↦ of_decide_eq_true
          (Sum.inl.inj ((hcolQ m _ hm t ht).symm.trans ((hH_mono m γ hγ t _ htH).trans hc)))⟩
      · refine ⟨m, by simp [arity, hm], fun γ hγ t ht htH ↦ ?_⟩
        have h1 := (hcolQ m _ hm t ht).symm.trans ((hH_mono m γ hγ t _ htH).trans hc)
        have h_spec := (hM_omit' p.1 p.2 fun i ↦ (ts i).realize
          (Sum.elim Empty.elim (t.orderEmbOfFin ht))).choose_spec.2
        have hψ : (hM_omit' p.1 p.2 _).choose = ψ :=
          eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h1)).2
        rw [heq, BoundedFormula.realize_not, realize_substTermFormula,
          LHom.realize_onBoundedFormula (skolemLHom L) ψ]
        exact fun hreal ↦ h_spec (hψ ▸ hreal)
    choose ms _ hms_real using hF_ex
    obtain ⟨g, hg_inj, hg_emb⟩ := erdosRado_hull_embed le_rfl hα₀ H hH_step hH_card s
      (F.attach.sup fun e ↦ ms e.1 e.2 + 1)
    refine ⟨M, inferInstance, inferInstance, skolemExpansion L M,
      skolemExpansion_isExpansionOn L M, hMT, skolemExpansion_models_skolemTheory L M, g, hg_inj,
      fun e he hsub ↦ ?_⟩
    obtain ⟨γ, hγ, t_e, hte_card, hte_sub, hfe_eq⟩ := hg_emb e.2.1.1 e.2.1.2 hsub
      (Finset.le_sup (f := fun x : F ↦ ms x.1 x.2 + 1) (Finset.mem_attach F ⟨e, he⟩))
    rw [hfe_eq]; exact hms_real e he γ hγ t_e hte_card hte_sub
  · obtain ⟨m, hm⟩ := henum (Sum.inr ⟨⟨p, hp⟩, n, ts⟩)
    have hM_inf' : (H (m + 1) α₀).Infinite := Set.infinite_coe_iff.mp
      ((Cardinal.infinite_iff (α := ↥(H (m + 1) α₀))).mpr
        (by simpa [α₀] using hH_card (m + 1) α₀ le_rfl))
    obtain ⟨t, ht_sub, ht_card⟩ := hM_inf'.exists_subset_card_eq n
    have hcol := (hcolQ m _ hm t ht_card).symm.trans (hH_mono m α₀ le_rfl t _ ht_sub)
    let ψ := (hM_omit' p hp fun i ↦ (ts i).realize (Sum.elim Empty.elim
      (t.orderEmbOfFin ht_card))).choose
    exact ⟨ψ, (hM_omit' p hp _).choose_spec.1,
      Or.inr ⟨⟨p, hp⟩, ts, m, ψ, hm, hcol.symm, (hM_omit' p hp _).choose_spec.1, rfl⟩⟩

/-- **Morley's Omitting Types Hanf Number (General Language)**: for any cardinal
$\lambda \ge \aleph_0$, language $L$ with $|L| \le \lambda$, $L$-theory $T$, and type family
$\Gamma$, if $T$ has a model $M$ omitting $\Gamma$ of size $\ge \beth_{(2^\lambda)^+}$, then $T$
has arbitrarily large models omitting $\Gamma$. -/
theorem morleyOmittingTypes_hanf_general {L : Language.{u, v}} {ls : Cardinal.{w}}
    (hls : ℵ₀ ≤ ls) (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} ls)
    (T : L.Theory) (Γ : Set (Σ n : ℕ, Set (L.BoundedFormula Empty n)))
    (M : Type w) [L.Structure M] (hMT : M ⊨ T) (hM_omit : OmitsTypeFamily M Γ)
    (hM_card : ℶ_ (Order.succ ((2 : Cardinal.{w}) ^ ls)).ord ≤ #M) :
    ∀ κ : Cardinal.{w}, ∃ (N : Type w) (_ : L.Structure N),
      N ⊨ T ∧ OmitsTypeFamily N Γ ∧ κ ≤ #N := by
  classical
  intro κ
  let μ : Cardinal.{w} := (2 : Cardinal.{w}) ^ ls; let c_top : Cardinal.{w} := Order.succ μ
  have hμ_inf : ℵ₀ ≤ μ := hls.trans (Cardinal.cantor ls).le
  have hc_reg : c_top.IsRegular := Cardinal.isRegular_succ hμ_inf
  have hμ_lt : μ < c_top := Order.lt_succ μ
  have hM_inf : ℵ₀ ≤ #M := (Cardinal.aleph0_le_beth _).trans hM_card
  let _ : Nonempty M := Cardinal.mk_ne_zero_iff.mp (Cardinal.aleph0_pos.trans_le hM_inf).ne'
  let _ := skolemExpansion L M; have := skolemExpansion_isExpansionOn L M
  let _ : LinearOrder M := linearOrderOfSTO WellOrderingRel
  let α₀ : c_top.ord.ToType := Ordinal.ToType.mk ⟨μ.ord, Cardinal.ord_lt_ord.mpr hμ_lt⟩
  have hα₀ : μ ≤ ℶ_ (Ordinal.ToType.mk.symm α₀).1 := by simpa [α₀] using Cardinal.le_beth_ord μ
  have hH₀ (β : c_top.ord.ToType) (_ : α₀ ≤ β) :
      ℶ_ (Ordinal.ToType.mk.symm β).1 ≤ #(Set.univ : Set M) := by
    rw [Cardinal.mk_univ]
    exact (Cardinal.beth_le_beth.mpr (Ordinal.ToType.mk.symm β).2.le).trans hM_card
  let C (k : ℕ) : Type (max u v) := Set ((SkolemLang L).BoundedFormula Empty k)
  have hls_inf : (ℵ₀ : Cardinal.{max u v w}) ≤ Cardinal.lift.{max u v} ls :=
    Cardinal.aleph0_le_lift.mpr hls
  have hsk_le : Cardinal.lift.{w} (SkolemLang L).card ≤ Cardinal.lift.{max u v} ls :=
    (Cardinal.lift_le.{w}.mpr (card_skolemLang_le L)).trans <| by
      rw [Cardinal.lift_max, Cardinal.lift_aleph0]; exact max_le hls_inf hL
  have hC (k : ℕ) : Cardinal.lift.{w} #(C k) ≤ Cardinal.lift.{max u v} μ := by
    have hbf : Cardinal.lift.{w} #((SkolemLang L).BoundedFormula Empty k) ≤
        Cardinal.lift.{max u v} ls := by
      have h1 : #((SkolemLang L).BoundedFormula Empty k) ≤
          #(Σ m : ℕ, (SkolemLang L).BoundedFormula Empty m) :=
        Cardinal.mk_le_of_injective (f := fun φ ↦ ⟨k, φ⟩) fun _ _ h ↦
          eq_of_heq (Sigma.mk.inj_iff.mp h).2
      refine (Cardinal.lift_le.{w}.mpr (h1.trans BoundedFormula.card_le)).trans ?_
      simp only [Cardinal.mk_empty, Cardinal.lift_zero, zero_add, Cardinal.lift_uzero,
        Cardinal.lift_max, Cardinal.lift_aleph0]
      exact max_le hls_inf hsk_le
    have h0 : #(C k) ≤ (2 : Cardinal.{max u v}) ^ #((SkolemLang L).BoundedFormula Empty k) := by
      rw [Cardinal.mk_set]
    have h0l := Cardinal.lift_le.{w}.mpr h0; rw [Cardinal.lift_power, Cardinal.lift_two] at h0l
    simpa [μ, Cardinal.lift_power] using h0l.trans (Cardinal.power_le_power_left two_ne_zero hbf)
  let col (k : ℕ) (s : {s : Finset M // s.card = k}) : C k :=
    { φ | @BoundedFormula.Realize (SkolemLang L) M (skolemExpansion L M) Empty k φ Empty.elim
      (s.1.orderEmbOfFin s.2) }
  obtain ⟨bp, H, hH_step, hH_card, hH_mono⟩ := erdosRado_nat_seq hc_reg hμ_inf hμ_lt α₀ hα₀
    (fun _ ↦ Set.univ) hH₀ id C hC col
  let κ' : Cardinal.{w} := max ls κ; let I : Type w := κ'.ord.ToType
  have hull := skolemHull T Γ I bp (fun s F hF ↦ ?_) (fun p hp n ts ↦ ?_)
  · obtain ⟨N₀, _, hTN, hON, hlo, hhi⟩ := hull; have hI : #I = κ' := Cardinal.mk_ord_toType κ'
    have hhi' : #N₀ ≤ Cardinal.lift.{max u v} κ' := hhi.trans <| by
      rw [hI]; have h0 : (ℵ₀ : Cardinal.{max u v w}) ≤ Cardinal.lift.{max u v} κ' :=
        Cardinal.aleph0_le_lift.mpr (hls.trans (le_max_left _ _))
      exact max_le h0 (Cardinal.add_le_of_le h0 le_rfl
        (hL.trans (Cardinal.lift_le.mpr (le_max_left _ _))))
    exact shrink_hull_model T Γ hTN hON κ' (hI ▸ hlo) hhi' |>.elim fun N ⟨_, h1, h2, h3⟩ ↦
      ⟨N, inferInstance, h1, h2, (le_max_right ls κ).trans h3⟩
  · obtain ⟨g, hg_inj, hg_emb⟩ := erdosRado_hull_embed hμ_inf hα₀ H hH_step hH_card s
      (F.attach.sup fun e ↦ e.1.1 + 1)
    refine ⟨M, inferInstance, inferInstance, skolemExpansion L M,
      skolemExpansion_isExpansionOn L M, hMT, skolemExpansion_models_skolemTheory L M, g, hg_inj,
      fun e he hsub ↦ ?_⟩
    obtain ⟨γ, hγ, t_e, hte_card, hte_sub, hfe_eq⟩ := hg_emb e.2.1.1 e.2.1.2 hsub
      (Finset.le_sup (f := fun x : F ↦ x.1.1 + 1) (Finset.mem_attach F ⟨e, he⟩))
    have hmem : e.2.2 ∈ col e.1 ⟨t_e, hte_card⟩ :=
      (hH_mono e.1 γ hγ t_e hte_card hte_sub).symm ▸ (hF e he).1
    rw [hfe_eq]; exact hmem
  · have hK_inf : (H (n + 1) α₀).Infinite := Set.infinite_coe_iff.mp
      ((Cardinal.infinite_iff (α := ↥(H (n + 1) α₀))).mpr
        (hμ_inf.trans (hα₀.trans (hH_card (n + 1) α₀ le_rfl))))
    obtain ⟨t, ht_sub, ht_card⟩ := hK_inf.exists_subset_card_eq n
    have hcol : col n ⟨t, ht_card⟩ = bp n := hH_mono n α₀ le_rfl t ht_card ht_sub
    obtain ⟨ψ, hψ_mem, hψ_nr⟩ :=
      (omitsFirstOrderType_iff M p.2).mp ((omitsTypeFamily_iff M Γ).mp hM_omit p hp)
        (fun i ↦ (ts i).realize (Sum.elim Empty.elim (t.orderEmbOfFin ht_card)))
    refine ⟨ψ, hψ_mem, ?_⟩; rw [← hcol]; change ¬ _
    rwa [realize_substTermFormula, LHom.realize_onBoundedFormula (skolemLHom L) ψ]

/-- **Shelah's Hanf Number Theorem for AECs**: any AEC $\mathfrak{k}$ with Löwenheim–Skolem–Tarski
number $\mathrm{ls} \ge \max(\aleph_0, |\mathcal{L}|)$ having a nonempty model of cardinality
$\ge \beth_{(2^{\mathrm{ls}})^+}$ has models of arbitrarily large cardinality. -/
theorem shelahHanfNumber_aec {L : Language.{u, v}} (𝔨 : StructureClass.{u, v, w} L)
    {ls : Cardinal.{w}} (hAEC : 𝔨.IsAEC ls) (hls : ℵ₀ ≤ ls)
    (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} ls)
    (M : Type w) [L.Structure M] (hM : 𝔨.Mem M) (hM_ne : Nonempty M)
    (hM_card : ℶ_ (Order.succ ((2 : Cardinal.{w}) ^ ls)).ord ≤ #M) :
    ∀ κ : Cardinal.{w}, ∃ (N : Type w) (_ : L.Structure N), 𝔨.Mem N ∧ κ ≤ #N := by
  classical
  let 𝔨p : StructureClass.{u, v, w} L :=
    { memSet := { p | let _ := p.2; 𝔨.Mem p.1 ∧ Nonempty p.1 }
      strongEmbSet := 𝔨.strongEmbSet
      mem_of_equiv := fun hN e ↦ ⟨𝔨.mem_of_equiv hN.1 e, hN.2.map e⟩
      isStrongEmb_equiv := fun hN e ↦ 𝔨.isStrongEmb_equiv hN.1 e
      isStrongEmb_comp := fun h1 h2 h3 ↦ 𝔨.isStrongEmb_comp h1.1 h2.1 h3.1 }
  have hAECp : 𝔨p.IsAEC ls :=
    ⟨fun {N} _ hN {S₁ S₂} hle h1 h2 ↦ hAEC.hasCoherence hN.1 hle ⟨h1.1.1, h1.2⟩ ⟨h2.1.1, h2.2⟩,
     ⟨fun {N} _ {ι} _ _ {S} hmono hmem hstr ↦
        let d₀ := Classical.arbitrary ι
        let h1 := hAEC.hasChainUnion.1 hmono (fun i ↦ (hmem i).1) hstr
        ⟨⟨h1.1, ⟨⟨(hmem d₀).2.some, (le_iSup S d₀) (hmem d₀).2.some.2⟩⟩⟩, h1.2⟩,
      fun {N} _ {ι} _ _ {S} hmono hN hstr ↦
        let d₀ := Classical.arbitrary ι
        let h2 := hAEC.hasChainUnion.2 hmono hN.1 fun i ↦ ⟨(hstr i).1.1, (hstr i).2⟩
        ⟨⟨h2.1, ⟨⟨(hstr d₀).1.2.some, (le_iSup S d₀) (hstr d₀).1.2.some.2⟩⟩⟩, h2.2⟩⟩,
     fun N _ hN A ↦ by
      by_cases hAne : A.Nonempty
      · obtain ⟨S, hAS, hstr, hcard⟩ := hAEC.hasLSNumber N hN.1 A
        exact ⟨S, hAS, ⟨⟨hstr.1, ⟨⟨hAne.some, hAS hAne.some_mem⟩⟩⟩, hstr.2⟩, hcard⟩
      · obtain ⟨S, hAS, hstr, hcard⟩ := hAEC.hasLSNumber N hN.1 {hN.2.some}
        exact ⟨S, fun x hx ↦ absurd ⟨x, hx⟩ hAne,
          ⟨⟨hstr.1, ⟨⟨hN.2.some, hAS rfl⟩⟩⟩, hstr.2⟩, hcard.trans (by
            rw [Cardinal.mk_singleton, max_eq_right (Cardinal.one_le_aleph0.trans hls)]
            exact le_max_right _ _)⟩⟩
  obtain ⟨L₁, ϕ, T₁, Γ, _, hL₁, _, _, hΓ_qf, hMem_iff, _⟩ :=
    aecPresentation_reductOmittingTypes 𝔨p hAECp hls hL (fun _ _ h ↦ h.2)
  obtain ⟨S₁, _, hMT₁, hOmit⟩ := (hMem_iff M).mp ⟨hM, hM_ne⟩
  intro κ
  have hL₁' : Cardinal.lift.{w} L₁.card ≤ Cardinal.lift.{max (max u w) v} ls := by
    rw [Cardinal.lift_id'.{w, max u v}, congrFun (@Cardinal.lift_umax.{w, max u v}) ls]; exact hL₁
  obtain ⟨N, instL₁, hNT₁, hNOmit, hN_card⟩ :=
    @morleyOmittingTypes_hanf_general L₁ ls hls hL₁' T₁ Γ M S₁ hMT₁
      ((@omitsQFTypeFamily_iff L₁ M S₁ Γ).mp hOmit).2 hM_card κ
  let _ : L₁.Structure N := instL₁; let _ : L.Structure N := ϕ.reduct N
  have hexp : @LHom.IsExpansionOn L L₁ ϕ N _ instL₁ := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  exact ⟨N, ϕ.reduct N,
    ((hMem_iff N).mpr ⟨instL₁, hexp, hNT₁,
      (@omitsQFTypeFamily_iff L₁ N instL₁ Γ).mpr ⟨hΓ_qf, hNOmit⟩⟩).1,
    hN_card⟩

/-- Concrete non-vacuity witness for iterated Skolemization: on `ℕ` in the empty language,
`skolemExpansion Language.empty ℕ` expands `Language.emptyStructure` along
`skolemLHom Language.empty` and models `skolemTheory Language.empty`. -/
theorem skolemExpansion_empty_models_witness :
    let _ : Language.empty.Structure ℕ := Language.emptyStructure
    @LHom.IsExpansionOn Language.empty (SkolemLang Language.empty)
      (skolemLHom Language.empty) ℕ _ (skolemExpansion Language.empty ℕ) ∧
    @Theory.Model (SkolemLang Language.empty) ℕ (skolemExpansion Language.empty ℕ)
      (skolemTheory Language.empty) := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  exact ⟨skolemExpansion_isExpansionOn Language.empty ℕ,
    skolemExpansion_models_skolemTheory Language.empty ℕ⟩

/-- Concrete non-vacuity witness for `morleyOmittingTypes_bethOmega1_hanf`: the theory of infinite
sets in `Language.empty` omitting the empty type family admits a model of size $\beth_{\omega_1}$
and hence models of arbitrarily large cardinality. -/
theorem morleyOmittingTypes_bethOmega1_empty_witness :
    ∀ κ : Cardinal.{w}, ∃ (N : Type w) (_ : Language.empty.Structure N),
      N ⊨ Language.empty.infiniteTheory ∧
        OmitsTypeFamily N (∅ : Set (Σ n : ℕ, Set (Language.empty.BoundedFormula Empty n))) ∧
        κ ≤ #N := by
  let M : Type w := (ℶ_ (ℵ₁ : Cardinal.{w}).ord).out
  let _ : Language.empty.Structure M := Language.emptyStructure
  have hM_card : ℶ_ (ℵ₁ : Cardinal.{w}).ord ≤ #M := (Cardinal.mk_out _).ge
  have hM_inf : Infinite M := Cardinal.infinite_iff.mpr ((Cardinal.aleph0_le_beth _).trans hM_card)
  have hMT : M ⊨ Language.empty.infiniteTheory :=
    (Language.model_infiniteTheory_iff Language.empty).mpr hM_inf
  have hM_omit :
      OmitsTypeFamily M (∅ : Set (Σ n : ℕ, Set (Language.empty.BoundedFormula Empty n))) :=
    ((omitsQFTypeFamily_iff M _).mp (omitsQFTypeFamily_empty M)).2
  exact morleyOmittingTypes_bethOmega1_hanf (by simp) Language.empty.infiniteTheory ∅ (by simp)
    M hMT hM_omit hM_card

/-- Concrete non-vacuity witness for `shelahHanfNumber_aec`: the elementary AEC of infinite sets
in `Language.empty` has Löwenheim–Skolem–Tarski number $\aleph_0$, admits a nonempty model of size
$\beth_{(2^{\aleph_0})^+}$, and therefore has models of arbitrarily large cardinality. -/
theorem shelahHanfNumber_empty_witness :
    let 𝔨 := StructureClass.ofTheoryElem.{0, 0, w} Language.empty.infiniteTheory
    𝔨.IsAEC (ℵ₀ : Cardinal.{w}) ∧
    ∀ κ : Cardinal.{w}, ∃ (N : Type w) (_ : Language.empty.Structure N),
      𝔨.Mem N ∧ κ ≤ #N := by
  let 𝔨 := StructureClass.ofTheoryElem.{0, 0, w} Language.empty.infiniteTheory
  have hL : Cardinal.lift.{w} Language.empty.card ≤ Cardinal.lift.{0} (ℵ₀ : Cardinal.{w}) := by
    simp
  have hAEC : 𝔨.IsAEC (ℵ₀ : Cardinal.{w}) :=
    StructureClass.isAEC_ofTheoryElem_of_card_le Language.empty.infiniteTheory le_rfl hL
  let M : Type w := (ℶ_ (Order.succ ((2 : Cardinal.{w}) ^ (ℵ₀ : Cardinal.{w}))).ord).out
  let _ : Language.empty.Structure M := Language.emptyStructure
  have hM_card : ℶ_ (Order.succ ((2 : Cardinal.{w}) ^ (ℵ₀ : Cardinal.{w}))).ord ≤ #M :=
    (Cardinal.mk_out _).ge
  have hM_inf : Infinite M := Cardinal.infinite_iff.mpr ((Cardinal.aleph0_le_beth _).trans hM_card)
  have hM : 𝔨.Mem M :=
    (StructureClass.ofTheoryElem_mem_iff Language.empty.infiniteTheory M).mpr
      ⟨inferInstance, (Language.model_infiniteTheory_iff Language.empty).mpr hM_inf⟩
  exact ⟨hAEC, shelahHanfNumber_aec 𝔨 hAEC le_rfl hL M hM inferInstance hM_card⟩

end MorleyShelahHanf

end ModelTheory.AECHanfRadoSelection
