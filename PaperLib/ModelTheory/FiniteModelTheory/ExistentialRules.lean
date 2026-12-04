module

public import PaperLib.ModelTheory.FiniteModelTheory.RelationalStructure
public import Mathlib.Data.ENat.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation

import Mathlib.Tactic.FinCases

/-!
# Existential Rules, Triggers, and the Skolem Chase

Formalizes existential rules (`RelModelTheory.ExistentialRule`), finite rulesets
(`RelModelTheory.Ruleset`), knowledge bases (`RelModelTheory.KnowledgeBase`), triggers and
first-order rule semantics (`RelModelTheory.Trigger`, `RelModelTheory.ExistentialRule.ModelsRule`),
Skolem nulls and trigger application (`RelModelTheory.SkolemNull`, `RelModelTheory.Trigger.apply`),
the breadth-first Skolem chase with universality and countability (`RelModelTheory.chaseStep`,
`RelModelTheory.chaseIter`, `RelModelTheory.skolemChase`, `RelModelTheory.skolemChaseKB`,
`RelModelTheory.skolemChaseKB_isUniversalModel`), finite-$w$ and finite-expansion rulesets
(`RelModelTheory.IsFiniteWSet`, `RelModelTheory.IsFES`, `RelModelTheory.Ruleset.IsDatalog.isFES`),
and concrete non-vacuity witnesses over `chainSig` and `singletonDatabase`.

## Main declarations

- `RelModelTheory.ExistentialRule`, `RelModelTheory.ExistentialRule.IsDatalog`,
  `RelModelTheory.ExistentialRule.IsSingleHeaded`,
  `RelModelTheory.ExistentialRule.IsFrontierOne`, `RelModelTheory.Trigger`,
  `RelModelTheory.Trigger.IsApplicable`, `RelModelTheory.Trigger.mapHom`.
- `RelModelTheory.ExistentialRule.exsK`, `RelModelTheory.ExistentialRule.atomFormula`,
  `RelModelTheory.ExistentialRule.toSentence`, `RelModelTheory.ExistentialRule.ModelsRule`,
  `RelModelTheory.ExistentialRule.modelsRule_iff`,
  `RelModelTheory.ExistentialRule.IsDatalog.modelsRule_iff`, `RelModelTheory.Ruleset`,
  `RelModelTheory.Ruleset.Models`, `RelModelTheory.KnowledgeBase`,
  `RelModelTheory.KnowledgeBase.Models`.
- `RelModelTheory.SkolemNull`, `RelModelTheory.SkolemNull.depth`,
  `RelModelTheory.SkolemNull.termDepth`, `RelModelTheory.SkolemNull.liftTerm`,
  `RelModelTheory.SkolemNull.liftInstance`, `RelModelTheory.SkolemNull.liftInstanceIso`,
  `RelModelTheory.SkolemNull.instCountableSkolemNull`, `RelModelTheory.Trigger.skolemMap`,
  `RelModelTheory.Trigger.headFacts`, `RelModelTheory.Trigger.apply`,
  `RelModelTheory.Trigger.apply_frontier_idem`.
- `RelModelTheory.chaseStep`, `RelModelTheory.chaseIter`, `RelModelTheory.skolemChase`,
  `RelModelTheory.skolemChaseKB`, `RelModelTheory.skolemChase_models_rules`,
  `RelModelTheory.skolemChase_models_kb`, `RelModelTheory.skolemChase_universal`,
  `RelModelTheory.skolemChaseKB_universal`, `RelModelTheory.skolemChase_isCountable`,
  `RelModelTheory.skolemChaseKB_isCountable`,
  `PaperLib.RelModelTheory.RelInstance.IsUniversalModel`,
  `RelModelTheory.skolemChaseKB_isUniversalModel`, `RelModelTheory.IsFiniteWSet`,
  `RelModelTheory.IsFES`, `RelModelTheory.Ruleset.IsDatalog.isFES`.
- Witnesses: `RelModelTheory.chainSerialRule`, `RelModelTheory.chainSerialRuleset`,
  `RelModelTheory.chainSerialTrigger₀`,
  `RelModelTheory.chainSerial_isApplicable_singletonDatabase`, `RelModelTheory.chainChaseElem`,
  `RelModelTheory.skolemChaseKB_chainSerial_models_kb`,
  `RelModelTheory.skolemChaseKB_chainSerial_isCountable`,
  `RelModelTheory.skolemChaseKB_chainSerial_not_isFinite`,
  `RelModelTheory.chainSerialRuleset_not_isFES`.
-/

public section
namespace RelModelTheory
open FirstOrder FirstOrder.Language PaperLib.RelModelTheory
open PaperLib.RelLanguage (RelSym relLanguage relLanguageWithConst relLanguageWithConst.topRel)
universe u v w w₁ w₂

private theorem relAtom_ext_map {sig : RelSignature.{u}} {T₁ T₂ : Type*} {f g : T₁ → T₂}
    {a : RelAtom sig T₁} (h : ∀ i, f (a.args i) = g (a.args i)) : a.map f = a.map g :=
  RelAtom.ext rfl (heq_of_eq (funext h))

/-! ### 1. Existential Rules, Rulesets, and Knowledge Bases -/
section RulesAndKnowledgeBases

/-- An existential rule `∀ x y, φ(x, y) → ∃ z, ψ(y, z)` over `sig` and `C`. -/
@[ext] structure ExistentialRule (sig : RelSignature.{u}) (C : Type v) : Type (max u v) where
  /-- Number of body-only universally quantified variables. -/ bVar : ℕ
  /-- Number of frontier variables shared between body and head. -/ frVar : ℕ
  /-- Number of existentially quantified head variables. -/ exVar : ℕ
  /-- Body atoms over constants, body-only variables, and frontier variables. -/
  body : Finset (RelAtom sig (C ⊕ (Fin bVar ⊕ Fin frVar)))
  /-- Head atoms over constants, frontier variables, and existential variables. -/
  head : Finset (RelAtom sig (C ⊕ (Fin frVar ⊕ Fin exVar)))

namespace ExistentialRule
variable {sig : RelSignature.{u}} {C : Type v} {N : Type w}
/-- An existential rule is *datalog* if `exVar = 0`. -/
def IsDatalog (ρ : ExistentialRule sig C) : Prop := ρ.exVar = 0
/-- Definitional unfolding of `ExistentialRule.IsDatalog`. -/
theorem isDatalog_def (ρ : ExistentialRule sig C) : ρ.IsDatalog = (ρ.exVar = 0) := by rfl
/-- Characterization of `ExistentialRule.IsDatalog`. -/
@[simp, grind =] theorem isDatalog_iff {ρ : ExistentialRule sig C} :
    ρ.IsDatalog ↔ ρ.exVar = 0 := Iff.rfl
/-- An existential rule is *single-headed* if its head has at most one atom. -/
def IsSingleHeaded (ρ : ExistentialRule sig C) : Prop := ρ.head.card ≤ 1
/-- Definitional unfolding of `ExistentialRule.IsSingleHeaded`. -/
theorem isSingleHeaded_def (ρ : ExistentialRule sig C) :
    ρ.IsSingleHeaded = (ρ.head.card ≤ 1) := by rfl
/-- Characterization of `ExistentialRule.IsSingleHeaded`. -/
@[simp, grind =] theorem isSingleHeaded_iff {ρ : ExistentialRule sig C} :
    ρ.IsSingleHeaded ↔ ρ.head.card ≤ 1 := Iff.rfl
/-- An existential rule is *frontier-one* if `frVar = 1`. -/
def IsFrontierOne (ρ : ExistentialRule sig C) : Prop := ρ.frVar = 1
/-- Definitional unfolding of `ExistentialRule.IsFrontierOne`. -/
theorem isFrontierOne_def (ρ : ExistentialRule sig C) :
    ρ.IsFrontierOne = (ρ.frVar = 1) := by rfl
/-- Characterization of `ExistentialRule.IsFrontierOne`. -/
@[simp, grind =] theorem isFrontierOne_iff {ρ : ExistentialRule sig C} :
    ρ.IsFrontierOne ↔ ρ.frVar = 1 := Iff.rfl
end ExistentialRule

/-- A trigger `(ρ, h)` matching `ρ.body` into relational instance `I`. -/
@[ext] structure Trigger {sig : RelSignature.{u}} {C : Type v} {N : Type w}
    (ρ : ExistentialRule sig C) (I : RelInstance sig C N) : Type (max u v w) where
  /-- Assignment of body-only variables into `I.domain`. -/ valB : Fin ρ.bVar → I.domain
  /-- Assignment of frontier variables into `I.domain`. -/ valF : Fin ρ.frVar → I.domain
  /-- Every body atom maps under `(valB, valF)` into `I.facts`. -/
  body_mem : ∀ a ∈ ρ.body,
    a.map (Sum.elim Sum.inl (Sum.elim (fun i ↦ (valB i).1) (fun j ↦ (valF j).1))) ∈ I.facts

namespace Trigger
variable {sig : RelSignature.{u}} {C : Type v} {N : Type w} {N₁ : Type w₁} {N₂ : Type w₂}
/-- Rule `ρ` is *applicable* to `I` if there exists a trigger `Trigger ρ I`. -/
def IsApplicable (ρ : ExistentialRule sig C) (I : RelInstance sig C N) : Prop :=
  Nonempty (Trigger ρ I)
/-- Definitional unfolding of `Trigger.IsApplicable`. -/
theorem isApplicable_def (ρ : ExistentialRule sig C) (I : RelInstance sig C N) :
    IsApplicable ρ I = Nonempty (Trigger ρ I) := by rfl
/-- Characterization of `Trigger.IsApplicable`. -/
@[simp, grind =] theorem isApplicable_iff {ρ : ExistentialRule sig C} {I : RelInstance sig C N} :
    IsApplicable ρ I ↔ Nonempty (Trigger ρ I) := Iff.rfl
/-- Push a trigger forward along a homomorphism `f : I.Hom J`. -/
def mapHom {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    {ρ : ExistentialRule sig C} (h : Trigger ρ I) (f : I.Hom J) : Trigger ρ J where
  valB i := f (h.valB i); valF j := f (h.valF j)
  body_mem a ha := by
    let σ := Sum.elim Sum.inl (Sum.elim (fun i ↦ (h.valB i).1) (fun j ↦ (h.valF j).1))
    have hb : a.map σ ∈ I.facts := h.body_mem a ha
    convert f.map_fact hb using 1; refine RelAtom.ext rfl (heq_of_eq (funext fun k ↦ ?_))
    have harg {t} (ht : t ∈ I.domain) (hq : t = (a.map σ).args k) :
        (f ⟨t, ht⟩).1 = (f ⟨(a.map σ).args k, I.mem_domain_of_mem_facts hb k⟩).1 :=
      congrArg (fun x : I.domain ↦ (f x).1) (Subtype.ext hq)
    change Sum.elim Sum.inl _ (a.args k) = _; rcases hk : a.args k with c | (i | j)
    · have h1 : (a.map σ).args k = Sum.inl c := by change σ (a.args k) = _; rw [hk]; rfl
      exact (f.map_const c (h1 ▸ I.mem_domain_of_mem_facts hb k)).symm.trans (harg _ h1.symm)
    · exact harg (h.valB i).2 (by change _ = σ (a.args k); rw [hk]; rfl)
    · exact harg (h.valF j).2 (by change _ = σ (a.args k); rw [hk]; rfl)
/-- Evaluation of `Trigger.mapHom` on body-only variables. -/
@[simp] theorem mapHom_valB {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    {ρ : ExistentialRule sig C} (h : Trigger ρ I) (f : I.Hom J) (i : Fin ρ.bVar) :
    (h.mapHom f).valB i = f (h.valB i) := by rfl
/-- Evaluation of `Trigger.mapHom` on frontier variables. -/
@[simp] theorem mapHom_valF {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    {ρ : ExistentialRule sig C} (h : Trigger ρ I) (f : I.Hom J) (j : Fin ρ.frVar) :
    (h.mapHom f).valF j = f (h.valF j) := by rfl
/-- Transport applicability forward along a homomorphism `f : I.Hom J`. -/
theorem IsApplicable.mapHom {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    {ρ : ExistentialRule sig C} (h : IsApplicable ρ I) (f : I.Hom J) :
    IsApplicable ρ J := ⟨h.some.mapHom f⟩
/-- Transport applicability forward along an instance inclusion `I ⊆ J`. -/
theorem IsApplicable.mono {I J : RelInstance sig C N} {ρ : ExistentialRule sig C}
    (hIJ : I ⊆ J) (h : IsApplicable ρ I) : IsApplicable ρ J :=
  h.mapHom (RelInstance.Hom.ofSubset hIJ)
end Trigger

namespace ExistentialRule
variable {sig : RelSignature.{u}} {C : Type v} {N : Type w}
/-- Existentially quantify the last `k` bound variables of a bounded formula. -/
def exsK {L : Language.{u, v}} {α : Type w} :
    ∀ {n : ℕ} (k : ℕ), L.BoundedFormula α (n + k) → L.BoundedFormula α n
  | _, 0, φ => φ | _, k + 1, φ => exsK k φ.ex
/-- Zero-variable base case of `ExistentialRule.exsK`. -/
@[simp] theorem exsK_zero {L : Language.{u, v}} {α : Type w} {n : ℕ}
    (φ : L.BoundedFormula α n) : exsK 0 φ = φ := by rfl
/-- Successor step of `ExistentialRule.exsK`. -/
@[simp] theorem exsK_succ {L : Language.{u, v}} {α : Type w} {n k : ℕ}
    (φ : L.BoundedFormula α (n + (k + 1))) : exsK (k + 1) φ = exsK k φ.ex := by rfl
/-- Encode a relational atom over `C ⊕ V` into `relLanguageWithConst sig C` via `varMap`. -/
def atomFormula {sig : RelSignature.{u}} {C : Type v} {V : Type*} {n : ℕ}
    (varMap : V → Fin n) (a : RelAtom sig (C ⊕ V)) :
    (relLanguageWithConst sig C).BoundedFormula Empty n :=
  BoundedFormula.rel (Sum.inl (RelSym.pred a.pred)) fun i ↦ match a.args i with
    | .inl c => Constants.term (Sum.inr c) | .inr x => Term.var (Sum.inr (varMap x))
/-- Definitional unfolding of `ExistentialRule.atomFormula`. -/
theorem atomFormula_def {sig : RelSignature.{u}} {C : Type v} {V : Type*} {n : ℕ}
    (varMap : V → Fin n) (a : RelAtom sig (C ⊕ V)) :
    atomFormula (sig := sig) (C := C) varMap a =
      BoundedFormula.rel (Sum.inl (RelSym.pred a.pred)) (fun i ↦ match a.args i with
        | .inl c => Constants.term (Sum.inr c)
        | .inr x => Term.var (Sum.inr (varMap x))) := by rfl

open PaperLib.RelLanguage.BoundedFormula (relativizeUnary relativizeUnary_all
  relativizeUnary_not relativizeUnary_imp realize_relativizeUnary_ex)

private theorem realize_relativizeUnary_alls {L : Language.{u, v}} {α : Type w} {M : Type*}
    [L.Structure M] (topRel : L.Relations 1) (v : α → M) : ∀ {n : ℕ} (φ : L.BoundedFormula α n),
    Formula.Realize (relativizeUnary topRel φ.alls) v ↔ ∀ xs : Fin n → M,
      (∀ i, Structure.RelMap topRel ![xs i]) → (relativizeUnary topRel φ).Realize v xs
  | 0, _ => ⟨fun h xs _ ↦ by simpa [Subsingleton.elim xs default, Formula.Realize,
      BoundedFormula.alls] using h, fun h ↦ h default fun i ↦ i.elim0⟩
  | n + 1, φ => by
    change Formula.Realize (relativizeUnary topRel φ.all.alls) v ↔ _
    rw [realize_relativizeUnary_alls topRel v φ.all]
    have hvar (ys : Fin n → M) (y : M) : (fun i : Fin 1 ↦ Term.realize (L := L)
        (Sum.elim v (Fin.snoc ys y)) (![Term.var (Sum.inr (Fin.last n))] i)) = ![y] :=
      funext fun i ↦ by fin_cases i; simp
    refine ⟨fun h xs htop ↦ ?_, fun h xs htop x hx ↦ ?_⟩
    · have hi := h (Fin.init xs) fun i ↦ htop i.castSucc
      rw [relativizeUnary_all, BoundedFormula.Realize] at hi
      have hx' := htop (Fin.last n); rw [← hvar (Fin.init xs) (xs (Fin.last n))] at hx'
      simpa [Fin.snoc_init_self] using hi (xs (Fin.last n)) hx'
    · change Structure.RelMap topRel _ at hx; rw [hvar xs x] at hx
      exact h (Fin.snoc xs x) (Fin.lastCases (by simpa using hx) (fun j ↦ by simpa using htop j))

private theorem append_snoc_eq {M : Type*} {n k : ℕ} (xs : Fin n → M) (zs : Fin k → M) (z : M) :
    Fin.snoc (Fin.append xs zs) z = Fin.append xs (Fin.snoc zs z) := funext <| Fin.lastCases
  (by rw [Fin.snoc_last, show Fin.last (n.add k) = Fin.natAdd n (Fin.last k)
      from Fin.ext (by simp), Fin.append_right, Fin.snoc_last])
  (Fin.addCases (fun a ↦ by rw [Fin.snoc_castSucc, Fin.append_left, show
      (Fin.castAdd k a).castSucc = Fin.castAdd (k + 1) a from Fin.ext rfl, Fin.append_left])
    (fun b ↦ by rw [Fin.snoc_castSucc, Fin.append_right, show (Fin.natAdd n b).castSucc =
      Fin.natAdd n b.castSucc from Fin.ext rfl, Fin.append_right, Fin.snoc_castSucc]))

private theorem realize_relativizeUnary_exsK {L : Language.{u, v}} {α : Type w} {M : Type*}
    [L.Structure M] (topRel : L.Relations 1) (v : α → M) : ∀ {n : ℕ} (k : ℕ)
    (φ : L.BoundedFormula α (n + k)) (xs : Fin n → M),
    (relativizeUnary topRel (exsK k φ)).Realize v xs ↔ ∃ zs : Fin k → M,
      (∀ i, Structure.RelMap topRel ![zs i]) ∧
        (relativizeUnary topRel φ).Realize v (Fin.append xs zs)
  | _, 0, _, xs =>
    have h0 (zs : Fin 0 → M) : Fin.append xs zs = xs :=
      funext fun i ↦ Fin.append_left xs zs ⟨i.1, i.2⟩
    ⟨fun h ↦ ⟨Fin.elim0, fun i ↦ i.elim0, (h0 _).symm ▸ h⟩, fun ⟨zs, _, h⟩ ↦ h0 zs ▸ h⟩
  | _, k + 1, φ, xs => by
    rw [exsK_succ, realize_relativizeUnary_exsK topRel v k φ.ex xs]; constructor
    · rintro ⟨zs, hzs, hex⟩; rw [realize_relativizeUnary_ex] at hex
      rcases hex with ⟨z, hz, _⟩; exact ⟨Fin.snoc zs z, Fin.lastCases (by simpa using hz)
        (fun j ↦ by simpa using hzs j), by rwa [← append_snoc_eq]⟩
    · rintro ⟨zs', hzs', _⟩; refine ⟨Fin.init zs', fun j ↦ hzs' j.castSucc, ?_⟩
      rw [realize_relativizeUnary_ex]
      exact ⟨zs' (Fin.last k), hzs' _, by rwa [append_snoc_eq, Fin.snoc_init_self]⟩

private theorem relativizeUnary_iInf {L : Language.{u, v}} {α β : Type*} [Finite β] {n : ℕ}
    (topRel : L.Relations 1) (f : β → L.BoundedFormula α n) :
    relativizeUnary topRel (BoundedFormula.iInf f) =
      BoundedFormula.iInf (fun b ↦ relativizeUnary topRel (f b)) := by
  have hfold : ∀ l : List (L.BoundedFormula α n), relativizeUnary topRel (l.foldr (· ⊓ ·) ⊤) =
      (l.map (relativizeUnary topRel)).foldr (· ⊓ ·) ⊤ := fun l ↦ by
    induction l with | nil => rfl | cons a t ih =>
      change relativizeUnary topRel ((a.imp (t.foldr (· ⊓ ·) ⊤).not).not) = _
      simp only [relativizeUnary_not, relativizeUnary_imp, ih]; rfl
  simp only [BoundedFormula.iInf, hfold, List.map_map]; rfl

private theorem eq_inl_of_const_eq_ofTerm {I : RelInstance sig C N} {t : C ⊕ N}
    (ht : t ∈ I.domain) {c : C} (heq : RelInstance.Carrier.const c = I.ofTerm t ht) :
    t = Sum.inl c := by
  rcases t with c' | n'
  · rw [RelInstance.ofTerm_inl, RelInstance.Carrier.const.injEq] at heq; exact congrArg _ heq.symm
  · simp at heq

private theorem realize_atomFormula_iff {V : Type*} {n : ℕ} (varMap : V → Fin n)
    (I : RelInstance sig C N) (v : Empty → I.Carrier) (val : V → I.domain)
    (xs : Fin n → I.Carrier) (hxs : ∀ x : V, xs (varMap x) = I.ofTerm (val x).1 (val x).2)
    (a : RelAtom sig (C ⊕ V)) : (atomFormula varMap a).Realize v xs ↔
      a.map (Sum.elim Sum.inl (fun x ↦ (val x).1)) ∈ I.facts := by
  dsimp [atomFormula, BoundedFormula.Realize]; rw [RelInstance.relMap_pred_iff]
  have hterm (k : Fin (sig.arity a.pred)) :
      Term.realize (L := relLanguageWithConst sig C) (Sum.elim v xs)
        (match a.args k with
          | .inl c => Constants.term (Sum.inr c)
          | .inr x => Term.var (Sum.inr (varMap x))) =
      match a.args k with
        | .inl c => .const c
        | .inr x => I.ofTerm (val x).1 (val x).2 := by
    cases a.args k with | inl c => simp | inr x => simp [hxs]
  refine ⟨fun ⟨t, ht, hxt⟩ ↦ ?_, fun hm ↦ ⟨_, hm, fun k ↦ by
      rw [hterm k]; cases ha : a.args k <;> simp [ha]⟩⟩
  have hteq : t = Sum.elim Sum.inl (fun x ↦ (val x).1) ∘ a.args := funext fun k ↦ by
    have hk := hxt k; rw [hterm k] at hk; dsimp; cases ha : a.args k with
    | inl c =>
      simp only [ha] at hk
      exact eq_inl_of_const_eq_ofTerm (I.mem_domain_of_mem_facts ht k) hk
    | inr x =>
      simp only [ha] at hk
      exact (congrArg Subtype.val (I.ofTerm_injective
        (a₁ := val x) (a₂ := ⟨t k, I.mem_domain_of_mem_facts ht k⟩) hk)).symm
  rwa [show a.map (Sum.elim Sum.inl fun x ↦ (val x).1) = ⟨a.pred, t⟩ from
    RelAtom.ext rfl (heq_of_eq hteq.symm)]

/-- First-order sentence over `relLanguageWithConst sig C` corresponding to `ρ`. -/
noncomputable def toSentence (ρ : ExistentialRule sig C) :
    (relLanguageWithConst sig C).Sentence :=
  BoundedFormula.alls ((BoundedFormula.iInf fun a : ρ.body ↦
      atomFormula (Sum.elim (Fin.castAdd ρ.frVar) (Fin.natAdd ρ.bVar)) a.1).imp
    (exsK ρ.exVar (BoundedFormula.iInf fun a : ρ.head ↦ atomFormula
      (Sum.elim (Fin.castAdd ρ.exVar ∘ Fin.natAdd ρ.bVar) (Fin.natAdd (ρ.bVar + ρ.frVar))) a.1)))
/-- Definitional unfolding of `ExistentialRule.toSentence`. -/
theorem toSentence_def (ρ : ExistentialRule sig C) :
    ρ.toSentence = BoundedFormula.alls ((BoundedFormula.iInf fun a : ρ.body ↦
        atomFormula (Sum.elim (Fin.castAdd ρ.frVar) (Fin.natAdd ρ.bVar)) a.1).imp
      (exsK ρ.exVar (BoundedFormula.iInf fun a : ρ.head ↦ atomFormula (Sum.elim
        (Fin.castAdd ρ.exVar ∘ Fin.natAdd ρ.bVar) (Fin.natAdd (ρ.bVar + ρ.frVar))) a.1))) := by
  rfl
/-- An instance `I` satisfies rule `ρ` (`ρ.ModelsRule I`) if `I` models `ρ.toSentence`. -/
def ModelsRule (ρ : ExistentialRule sig C) (I : RelInstance sig C N) : Prop :=
  I.ModelsSentence ρ.toSentence
/-- Definitional unfolding of `ExistentialRule.ModelsRule`. -/
theorem modelsRule_def (ρ : ExistentialRule sig C) (I : RelInstance sig C N) :
    ρ.ModelsRule I = I.ModelsSentence ρ.toSentence := by rfl

private theorem sum_elim_val {I : RelInstance sig C N} {A B : Type} (u : A → I.domain)
    (v : B → I.domain) : Sum.elim Sum.inl (fun x ↦ (Sum.elim u v x).1) =
      Sum.elim Sum.inl (Sum.elim (fun i ↦ (u i).1) (fun j ↦ (v j).1)) :=
  funext fun x ↦ by rcases x with _ | (_ | _) <;> rfl
private theorem relativizeUnary_atomFormula {V : Type*} {n : ℕ}
    (topRel : (relLanguageWithConst sig C).Relations 1) (varMap : V → Fin n)
    (a : RelAtom sig (C ⊕ V)) : relativizeUnary topRel (atomFormula (sig := sig) varMap a) =
      atomFormula (sig := sig) varMap a := rfl

/-- Trigger-extension characterization of `ExistentialRule.ModelsRule`. -/
@[simp] theorem modelsRule_iff {ρ : ExistentialRule sig C} {I : RelInstance sig C N} :
    ρ.ModelsRule I ↔ ∀ h : Trigger ρ I, ∃ valE : Fin ρ.exVar → I.domain, ∀ a ∈ ρ.head,
      a.map (Sum.elim Sum.inl (Sum.elim (fun j ↦ (h.valF j).1) (fun k ↦ (valE k).1))) ∈
        I.facts := by
  rw [modelsRule_def, RelInstance.modelsSentence_iff, toSentence_def,
    PaperLib.RelLanguage.Sentence.relativizeTop_def, Sentence.Realize, realize_relativizeUnary_alls]
  have hbm (u : Fin ρ.bVar → I.domain) (v : Fin ρ.frVar → I.domain) x :
      Fin.append (fun i ↦ I.ofTerm (u i).1 (u i).2) (fun j ↦ I.ofTerm (v j).1 (v j).2)
        (Sum.elim (Fin.castAdd ρ.frVar) (Fin.natAdd ρ.bVar) x) =
        I.ofTerm (Sum.elim u v x).1 (Sum.elim u v x).2 := by cases x <;> simp
  have hhm (u : Fin ρ.bVar → I.domain) (v : Fin ρ.frVar → I.domain) (w : Fin ρ.exVar → I.domain)
      x : Fin.append (Fin.append (fun i ↦ I.ofTerm (u i).1 (u i).2)
        (fun j ↦ I.ofTerm (v j).1 (v j).2)) (fun z ↦ I.ofTerm (w z).1 (w z).2)
        (Sum.elim (Fin.castAdd ρ.exVar ∘ Fin.natAdd ρ.bVar) (Fin.natAdd (ρ.bVar + ρ.frVar)) x) =
        I.ofTerm (Sum.elim v w x).1 (Sum.elim v w x).2 := by cases x <;> simp
  have htop_of (d : I.domain) : Structure.RelMap (relLanguageWithConst.topRel sig C)
      ![I.ofTerm d.1 d.2] := (RelInstance.relMap_top_iff I _).mpr
    ((RelInstance.Carrier.memDomain_iff_exists_ofTerm I _).mpr ⟨_, d.2, rfl⟩)
  constructor
  · intro hsat h
    let xs := Fin.append (fun i ↦ I.ofTerm (h.valB i).1 (h.valB i).2)
      (fun j ↦ I.ofTerm (h.valF j).1 (h.valF j).2)
    have htop : ∀ i, Structure.RelMap (relLanguageWithConst.topRel sig C) ![xs i] := Fin.addCases
      (fun a ↦ by simpa [xs] using htop_of (h.valB a))
      (fun b ↦ by simpa [xs] using htop_of (h.valF b))
    have hbody : (relativizeUnary (relLanguageWithConst.topRel sig C)
        (BoundedFormula.iInf fun a : ρ.body ↦ atomFormula (Sum.elim
          (Fin.castAdd ρ.frVar) (Fin.natAdd ρ.bVar)) a.1)).Realize default xs := by
      rw [relativizeUnary_iInf, BoundedFormula.realize_iInf]; rintro ⟨a, ha⟩
      rw [relativizeUnary_atomFormula]; exact (realize_atomFormula_iff _ I default
        (Sum.elim h.valB h.valF) xs (hbm h.valB h.valF) a).mpr
        (by rw [sum_elim_val]; exact h.body_mem a ha)
    obtain ⟨zs, hzs, hhead⟩ := (realize_relativizeUnary_exsK _ _ _ _ _).mp ((hsat xs htop) hbody)
    rw [relativizeUnary_iInf, BoundedFormula.realize_iInf] at hhead
    let valE : Fin ρ.exVar → I.domain := fun k ↦ I.topEquivDomain ⟨zs k, hzs k⟩
    refine ⟨valE, fun a ha ↦ ?_⟩
    have hz : zs = fun k ↦ I.ofTerm (valE k).1 (valE k).2 :=
      funext fun k ↦ (I.ofTerm_topEquivDomain ⟨zs k, hzs k⟩).symm
    rw [← sum_elim_val]; refine (realize_atomFormula_iff _ I default (Sum.elim h.valF valE) _
      (hhm h.valB h.valF valE) a).mp ?_
    have hhead_a := hhead ⟨a, ha⟩; rw [relativizeUnary_atomFormula] at hhead_a
    simpa [hz] using hhead_a
  · intro htrig xs htop hbody
    let valB : Fin ρ.bVar → I.domain := fun i ↦ I.topEquivDomain ⟨xs _, htop (Fin.castAdd _ i)⟩
    let valF : Fin ρ.frVar → I.domain := fun j ↦ I.topEquivDomain ⟨xs _, htop (Fin.natAdd _ j)⟩
    have hxs : xs = Fin.append (fun i ↦ I.ofTerm (valB i).1 (valB i).2)
        (fun j ↦ I.ofTerm (valF j).1 (valF j).2) :=
      funext <| Fin.addCases (fun i ↦ by simp [valB]) (fun j ↦ by simp [valF])
    rw [relativizeUnary_iInf, BoundedFormula.realize_iInf] at hbody
    obtain ⟨valE, hhead_mem⟩ := htrig ⟨valB, valF, fun a ha ↦ by
      have ha' := hbody ⟨a, ha⟩; rw [relativizeUnary_atomFormula, hxs] at ha'; rw [← sum_elim_val]
      exact (realize_atomFormula_iff _ I default (Sum.elim valB valF) _ (hbm valB valF) a).mp ha'⟩
    rw [realize_relativizeUnary_exsK]
    refine ⟨fun k ↦ I.ofTerm (valE k).1 (valE k).2, fun k ↦ htop_of (valE k), ?_⟩
    rw [relativizeUnary_iInf, BoundedFormula.realize_iInf, hxs]; rintro ⟨a, ha⟩
    rw [relativizeUnary_atomFormula]; exact (realize_atomFormula_iff _ I default
      (Sum.elim valF valE) _ (hhm valB valF valE) a).mpr
      (by rw [sum_elim_val]; exact hhead_mem a ha)

/-- Simplified satisfaction characterization for datalog rules (`ρ.IsDatalog`). -/
theorem IsDatalog.modelsRule_iff {ρ : ExistentialRule sig C} (hD : ρ.IsDatalog)
    {I : RelInstance sig C N} : ρ.ModelsRule I ↔ ∀ h : Trigger ρ I, ∀ a ∈ ρ.head,
      a.map (Sum.elim Sum.inl (Sum.elim (fun j ↦ (h.valF j).1)
        (fun k ↦ (Fin.elim0 (isDatalog_iff.mp hD ▸ k) : I.domain).1))) ∈ I.facts := by
  rw [ExistentialRule.modelsRule_iff]
  rcases ρ with ⟨b, f, e, bd, hd⟩; rw [isDatalog_iff] at hD; dsimp at hD; subst hD
  refine ⟨fun htr h a ha ↦ let ⟨_, hv⟩ := htr h; ?_, fun htr h ↦ ⟨Fin.elim0, fun a ha ↦ ?_⟩⟩
  · convert hv a ha using 2; funext x; rcases x with _ | (_ | k); exacts [rfl, rfl, k.elim0]
  · convert htr h a ha using 2
end ExistentialRule

/-- A ruleset is a finite set of existential rules over `(sig, C)`. -/
abbrev Ruleset (sig : RelSignature.{u}) (C : Type v) : Type (max u v) :=
  Finset (ExistentialRule sig C)

namespace Ruleset
variable {sig : RelSignature.{u}} {C : Type v} {N : Type w}
/-- An instance `I` models a ruleset `R` if `I` satisfies every rule `ρ ∈ R`. -/
def Models (R : Ruleset sig C) (I : RelInstance sig C N) : Prop := ∀ ρ ∈ R, ρ.ModelsRule I
/-- Definitional unfolding of `Ruleset.Models`. -/
theorem models_def (R : Ruleset sig C) (I : RelInstance sig C N) :
    Ruleset.Models R I = ∀ ρ ∈ R, ρ.ModelsRule I := by rfl
/-- Characterization of `Ruleset.Models`. -/
@[simp, grind =] theorem models_iff {R : Ruleset sig C} {I : RelInstance sig C N} :
    Ruleset.Models R I ↔ ∀ ρ ∈ R, ρ.ModelsRule I := Iff.rfl
end Ruleset

/-- A knowledge base `(db, rules)` pairing a finite database `db` with a ruleset `rules`. -/
@[ext] structure KnowledgeBase (sig : RelSignature.{u}) (C : Type v) : Type (max u v) where
  /-- Finite ground extensional database. -/ db : Database sig C
  /-- Finite set of existential rules. -/ rules : Ruleset sig C

namespace KnowledgeBase
variable {sig : RelSignature.{u}} {C : Type v} {N : Type w}
/-- An instance `I` models `K = (D, R)` iff `D ⊆ I` and `I` models `R`. -/
def Models (K : KnowledgeBase sig C) (I : RelInstance sig C N) : Prop :=
  K.db.toRelInstance N ⊆ I ∧ Ruleset.Models K.rules I
/-- Definitional unfolding of `KnowledgeBase.Models`. -/
theorem models_def (K : KnowledgeBase sig C) (I : RelInstance sig C N) :
    K.Models I = (K.db.toRelInstance N ⊆ I ∧ Ruleset.Models K.rules I) := by rfl
/-- Characterization of `KnowledgeBase.Models`. -/
@[simp, grind =] theorem models_iff {K : KnowledgeBase sig C} {I : RelInstance sig C N} :
    K.Models I ↔ K.db.toRelInstance N ⊆ I ∧ Ruleset.Models K.rules I := Iff.rfl
end KnowledgeBase
end RulesAndKnowledgeBases

/-! ### 2. Skolem Nulls and Trigger Application -/
section SkolemNullsAndTriggers

/-- Null terms generated by the Skolem chase over `(sig, C)` starting from base nulls `N`. -/
inductive SkolemNull (sig : RelSignature.{u}) (C : Type v) (N : Type w) : Type (max u v w)
  /-- A base null imported from `N`. -/ | base (n : N) : SkolemNull sig C N
  /-- A Skolem null labeled by rule `ρ`, frontier valuation `frontierVals`, and variable `z`. -/
  | skolem (ρ : ExistentialRule sig C) (frontierVals : Fin ρ.frVar → C ⊕ SkolemNull sig C N)
      (z : Fin ρ.exVar) : SkolemNull sig C N

namespace SkolemNull
variable {sig : RelSignature.{u}} {C : Type v} {N : Type w}
/-- Recursive tree depth of a Skolem null (`0` on `.base`). -/
noncomputable def depth : SkolemNull sig C N → ℕ :=
  SkolemNull.rec (motive_1 := fun _ ↦ ℕ) (motive_2 := fun _ ↦ ℕ)
    (fun _ ↦ 0) (fun _ _ _ ih ↦ 1 + Finset.univ.sup ih) (fun _ ↦ 0) (fun _ d ↦ d)
/-- Recursive tree depth of a term in `C ⊕ SkolemNull sig C N`. -/
noncomputable def termDepth : C ⊕ SkolemNull sig C N → ℕ | .inl _ => 0 | .inr s => s.depth
/-- Evaluation of `SkolemNull.termDepth` on constants. -/
@[simp] theorem termDepth_inl (c : C) : termDepth (sig := sig) (N := N) (.inl c) = 0 := by rfl
/-- Evaluation of `SkolemNull.termDepth` on Skolem nulls. -/
@[simp] theorem termDepth_inr (s : SkolemNull sig C N) :
    termDepth (sig := sig) (.inr s) = s.depth := by rfl
/-- Depth of `.base n` is `0`. -/
@[simp] theorem depth_base (n : N) : (base n : SkolemNull sig C N).depth = 0 := by rfl
/-- Depth of `.skolem ρ fv z` equals `1 + sup_j termDepth (fv j)`. -/
@[simp] theorem depth_skolem (ρ : ExistentialRule sig C)
    (fv : Fin ρ.frVar → C ⊕ SkolemNull sig C N) (z : Fin ρ.exVar) :
    (skolem ρ fv z).depth = 1 + Finset.univ.sup (fun j ↦ termDepth (fv j)) :=
  congrArg (1 + ·) (Finset.sup_congr rfl fun j _ ↦ by cases fv j <;> rfl)
/-- Every frontier argument has strictly smaller `termDepth` than the resulting Skolem null. -/
theorem termDepth_lt_skolem (ρ : ExistentialRule sig C)
    (fv : Fin ρ.frVar → C ⊕ SkolemNull sig C N) (z : Fin ρ.exVar) (j : Fin ρ.frVar) :
    termDepth (fv j) < (skolem ρ fv z).depth := by
  rw [depth_skolem, Nat.add_comm 1]
  exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i ↦ termDepth (fv i)) (Finset.mem_univ j))
/-- A frontier argument cannot equal the Skolem null built from it. -/
theorem arg_ne_skolem (ρ : ExistentialRule sig C) (fv : Fin ρ.frVar → C ⊕ SkolemNull sig C N)
    (z : Fin ρ.exVar) (j : Fin ρ.frVar) : fv j ≠ Sum.inr (skolem ρ fv z) := fun h ↦ by
  have := termDepth_lt_skolem ρ fv z j; rw [h, termDepth_inr] at this; exact lt_irrefl _ this

/-- Lift a term from `C ⊕ N` into `C ⊕ SkolemNull sig C N` via `SkolemNull.base`. -/
def liftTerm (sig : RelSignature.{u}) {C : Type v} {N : Type w} :
    C ⊕ N → C ⊕ SkolemNull sig C N := Sum.map id SkolemNull.base
/-- Definitional unfolding of `SkolemNull.liftTerm`. -/
theorem liftTerm_def (sig : RelSignature.{u}) {C : Type v} {N : Type w} :
    liftTerm sig (C := C) (N := N) = Sum.map id SkolemNull.base := by rfl
/-- `liftTerm` fixes constants. -/
@[simp] theorem liftTerm_inl (c : C) : liftTerm sig (N := N) (.inl c) = .inl c := by rfl
/-- `liftTerm` embeds base nulls via `SkolemNull.base`. -/
@[simp] theorem liftTerm_inr (n : N) : liftTerm sig (C := C) (.inr n) = .inr (.base n) := by rfl
/-- `SkolemNull.liftTerm` is injective. -/
theorem liftTerm_injective : Function.Injective (liftTerm sig (C := C) (N := N)) := by
  rintro (c₁ | n₁) (c₂ | n₂) h <;> simp_all

/-- Lift an instance over `N` to `SkolemNull sig C N` via `SkolemNull.liftTerm`. -/
def liftInstance (I : RelInstance sig C N) : RelInstance sig C (SkolemNull sig C N) where
  facts := RelAtom.map (liftTerm sig) '' I.facts
  domain := liftTerm sig '' I.domain
  mem_domain_of_mem_facts := by
    rintro _ ⟨a, ha, rfl⟩ i; exact ⟨_, I.mem_domain_of_mem_facts ha i, rfl⟩
/-- Definitional unfolding of `SkolemNull.liftInstance`. -/
theorem liftInstance_def (I : RelInstance sig C N) :
    liftInstance I = ⟨RelAtom.map (liftTerm sig) '' I.facts, liftTerm sig '' I.domain, by
      rintro _ ⟨a, ha, rfl⟩ i; exact ⟨_, I.mem_domain_of_mem_facts ha i, rfl⟩⟩ := by rfl
/-- Facts of `SkolemNull.liftInstance I`. -/
@[simp, grind =] theorem liftInstance_facts (I : RelInstance sig C N) :
    (liftInstance I).facts = RelAtom.map (liftTerm sig) '' I.facts := by rfl
/-- Domain of `SkolemNull.liftInstance I`. -/
@[simp, grind =] theorem liftInstance_domain (I : RelInstance sig C N) :
    (liftInstance I).domain = liftTerm sig '' I.domain := by rfl
/-- Fact membership in `SkolemNull.liftInstance I`. -/
theorem mem_liftInstance_facts_iff (I : RelInstance sig C N) {a : RelAtom sig (C ⊕ N)} :
    a.map (liftTerm sig) ∈ (liftInstance I).facts ↔ a ∈ I.facts := by
  rw [liftInstance_facts]; refine ⟨fun ⟨b, hb, hab⟩ ↦ ?_, fun ha ↦ ⟨a, ha, rfl⟩⟩
  rcases a with ⟨px, ax⟩; rcases b with ⟨py, ay⟩; cases (congrArg RelAtom.pred hab).symm
  exact (RelAtom.ext rfl (heq_of_eq (funext fun i ↦
    liftTerm_injective (congrFun (eq_of_heq (RelAtom.ext_iff.mp hab).2) i))) :
      RelAtom.mk px ay = ⟨px, ax⟩) ▸ hb
/-- `SkolemNull.liftInstance I` is canonically isomorphic to `I`. -/
noncomputable def liftInstanceIso (I : RelInstance sig C N) :
    RelInstance.Iso I (liftInstance I) :=
  let f : I.domain → (liftInstance I).domain := fun x ↦ ⟨liftTerm sig x.1, ⟨x.1, x.2, rfl⟩⟩
  let hb : Function.Bijective f := ⟨fun _ _ h ↦ Subtype.ext (liftTerm_injective
    (congrArg Subtype.val h)), fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  { toEquiv := Equiv.ofBijective f hb, map_const := fun _ _ ↦ rfl,
    inv_const := fun c hc ↦ by
      have hc' : Sum.inl c ∈ I.domain := by rcases hc with ⟨x, hx, heq⟩; cases x <;> simp_all
      exact congrArg Subtype.val ((Equiv.ofBijective f hb).symm_apply_eq.mpr rfl :
        (Equiv.ofBijective f hb).symm ⟨.inl c, hc⟩ = ⟨.inl c, hc'⟩),
    map_fact_iff := fun _ ↦ ⟨fun hm ↦ ⟨_, hm, rfl⟩, (mem_liftInstance_facts_iff I).mp⟩ }
/-- Forward value of `SkolemNull.liftInstanceIso` on domain elements. -/
@[simp] theorem liftInstanceIso_apply (I : RelInstance sig C N) (x : I.domain) :
    ((liftInstanceIso I).toEquiv x).1 = liftTerm sig x.1 := by rfl
/-- Forward domain-subtype evaluation of `SkolemNull.liftInstanceIso`. -/
theorem liftInstanceIso_toEquiv_apply (I : RelInstance sig C N) (x : I.domain) :
    (liftInstanceIso I).toEquiv x =
      ⟨liftTerm sig x.1, (liftInstance_domain I).symm ▸ ⟨x.1, x.2, rfl⟩⟩ := by
  ext; rfl
/-- Inverse evaluation of `SkolemNull.liftInstanceIso` on lifted domain elements. -/
@[simp] theorem liftInstanceIso_symm_apply (I : RelInstance sig C N) (x : I.domain) :
    (liftInstanceIso I).toEquiv.symm
      ⟨liftTerm sig x.1, (liftInstance_domain I).symm ▸ ⟨x.1, x.2, rfl⟩⟩ = x :=
  (liftInstanceIso I).toEquiv.symm_apply_apply x
/-- `SkolemNull.liftInstance I` contains no `.skolem` terms in its domain. -/
theorem liftInstance_noSkolem (I : RelInstance sig C N) (ρ : ExistentialRule sig C)
    (fv : Fin ρ.frVar → C ⊕ SkolemNull sig C N) (z : Fin ρ.exVar) :
    Sum.inr (skolem ρ fv z) ∉ (liftInstance I).domain := by rintro ⟨x | n, _, h⟩ <;> simp at h
/-- Any database instance over `SkolemNull sig C N` contains no `.skolem` terms in its domain. -/
theorem database_noSkolem (D : Database sig C) (ρ : ExistentialRule sig C)
    (fv : Fin ρ.frVar → C ⊕ SkolemNull sig C N) (z : Fin ρ.exVar) :
    Sum.inr (skolem ρ fv z) ∉ (D.toRelInstance (SkolemNull sig C N)).domain := by
  rintro ⟨a, ha, i, hi⟩; change a ∈ (D.toRelInstance _).facts at ha
  rw [Database.mem_toRelInstance_facts_iff] at ha; rcases ha with ⟨d, _, rfl⟩
  rw [RelAtom.toSum_args] at hi; cases hi

private theorem countable_relAtom {T : Type w} [Countable sig.Pred] [Countable T] :
    Countable (RelAtom sig T) := Function.Injective.countable
  (f := fun a : RelAtom sig T ↦ (⟨a.pred, a.args⟩ : Σ P : sig.Pred, Fin (sig.arity P) → T))
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    cases congrArg Sigma.fst h; exact RelAtom.ext rfl (Sigma.ext_iff.mp h).2

private theorem countable_existentialRule [Countable sig.Pred] [Countable C] :
    Countable (ExistentialRule sig C) :=
  let _ (n m : ℕ) : Countable (Finset (RelAtom sig (C ⊕ (Fin n ⊕ Fin m)))) :=
    let _ : Countable (RelAtom sig (C ⊕ (Fin n ⊕ Fin m))) := countable_relAtom; inferInstance
  Function.Injective.countable (f := fun ρ : ExistentialRule sig C ↦
      (⟨ρ.bVar, ρ.frVar, ρ.exVar, ρ.body, ρ.head⟩ : Σ b f e : ℕ,
        Finset (RelAtom sig (C ⊕ (Fin b ⊕ Fin f))) ×
        Finset (RelAtom sig (C ⊕ (Fin f ⊕ Fin e))))) fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h ↦ by
    obtain ⟨rfl, h1⟩ := Sigma.ext_iff.mp h; obtain ⟨rfl, h2⟩ := Sigma.ext_iff.mp (eq_of_heq h1)
    obtain ⟨rfl, h3⟩ := Sigma.ext_iff.mp (eq_of_heq h2)
    obtain ⟨hb, hd⟩ := Prod.ext_iff.mp (eq_of_heq h3)
    exact ExistentialRule.ext rfl rfl rfl (heq_of_eq hb) (heq_of_eq hd)

private noncomputable def restrictDepthArg (d : ℕ) : (t : C ⊕ SkolemNull sig C N) →
    termDepth t ≤ d → C ⊕ {y : SkolemNull sig C N // y.depth ≤ d}
  | .inl c, _ => .inl c | .inr y, hy => .inr ⟨y, hy⟩
private theorem restrictDepthArg_inj {d : ℕ} {t₁ t₂ : C ⊕ SkolemNull sig C N}
    {h₁ : termDepth t₁ ≤ d} {h₂ : termDepth t₂ ≤ d}
    (h : restrictDepthArg d t₁ h₁ = restrictDepthArg d t₂ h₂) : t₁ = t₂ := by
  cases t₁ <;> cases t₂ <;> dsimp [restrictDepthArg] at h; exacts
    [congrArg Sum.inl (Sum.inl.inj h), (by cases h), (by cases h),
     congrArg (Sum.inr ∘ Subtype.val) (Sum.inr.inj h)]

private theorem countable_depth_le [Countable sig.Pred] [Countable C] [Countable N] (d : ℕ) :
    Countable {s : SkolemNull sig C N // s.depth ≤ d} := by
  have : Countable (ExistentialRule sig C) := countable_existentialRule
  induction d with
  | zero =>
    refine Function.Injective.countable (f := fun ⟨s, hs⟩ ↦ match s, hs with
      | .base n, _ => n | .skolem _ _ _, hs => absurd hs (by rw [depth_skolem]; omega)) ?_
    rintro ⟨n1 | ⟨_, _, _⟩, hs1⟩ ⟨n2 | ⟨_, _, _⟩, hs2⟩ heq
    · subst heq; rfl
    all_goals rw [depth_skolem] at *; omega
  | succ d ih =>
    refine Function.Injective.countable (f := fun ⟨s, hs⟩ ↦ (match s, hs with
      | .base n, _ => .inl n
      | .skolem ρ fv z, _ => .inr ⟨ρ, (fun j ↦ restrictDepthArg d (fv j)
          (by have := termDepth_lt_skolem ρ fv z j; omega)), z⟩ :
      N ⊕ Σ (ρ : ExistentialRule sig C),
        (Fin ρ.frVar → C ⊕ {y : SkolemNull sig C N // y.depth ≤ d}) × Fin ρ.exVar)) ?_
    rintro ⟨n1 | ⟨ρ1, fv1, z1⟩, hs1⟩ ⟨n2 | ⟨ρ2, fv2, z2⟩, hs2⟩ heq <;> dsimp at heq
    · cases Sum.inl.inj heq; rfl
    · cases heq
    · cases heq
    · obtain ⟨rfl, hp⟩ := Sigma.ext_iff.mp (Sum.inr.inj heq)
      obtain ⟨hfv, hz⟩ := Prod.ext_iff.mp (eq_of_heq hp)
      have hfv_eq : fv1 = fv2 := funext fun j ↦ restrictDepthArg_inj (congrFun hfv j)
      subst hfv_eq; subst hz; rfl

/-- When predicate symbols, constants, and base nulls are countable, `SkolemNull sig C N` is
countable. -/
instance instCountableSkolemNull (sig : RelSignature.{u}) (C : Type v) (N : Type w)
    [Countable sig.Pred] [Countable C] [Countable N] :
    Countable (SkolemNull sig C N) :=
  have := countable_depth_le (sig := sig) (C := C) (N := N)
  Function.Injective.countable (f := fun s : SkolemNull sig C N ↦
    (⟨s.depth, ⟨s, le_rfl⟩⟩ : Σ d : ℕ, {s : SkolemNull sig C N // s.depth ≤ d}))
    fun _ _ h ↦ congrArg (fun p : Σ d : ℕ, {s : SkolemNull sig C N // s.depth ≤ d} ↦ p.2.1) h
end SkolemNull

namespace Trigger
variable {sig : RelSignature.{u}} {C : Type v} {N : Type w}
section
variable {ρ : ExistentialRule sig C} {I : RelInstance sig C (SkolemNull sig C N)}
/-- Head substitution extending `h.valF` by sending `z` to `SkolemNull.skolem ρ fv z`. -/
def skolemMap (h : Trigger ρ I) : C ⊕ (Fin ρ.frVar ⊕ Fin ρ.exVar) → C ⊕ SkolemNull sig C N :=
  Sum.elim Sum.inl (Sum.elim (fun j ↦ (h.valF j).1)
    (fun z ↦ Sum.inr (SkolemNull.skolem ρ (fun j ↦ (h.valF j).1) z)))
/-- Definitional unfolding of `Trigger.skolemMap`. -/
theorem skolemMap_def (h : Trigger ρ I) : h.skolemMap = Sum.elim Sum.inl
    (Sum.elim (fun j ↦ (h.valF j).1)
      (fun z ↦ Sum.inr (SkolemNull.skolem ρ (fun j ↦ (h.valF j).1) z))) := by rfl
/-- Evaluation of `Trigger.skolemMap` on constants. -/
@[simp] theorem skolemMap_inl (h : Trigger ρ I) (c : C) : h.skolemMap (.inl c) = .inl c := by rfl
/-- Evaluation of `Trigger.skolemMap` on frontier variables. -/
@[simp] theorem skolemMap_fr (h : Trigger ρ I) (j : Fin ρ.frVar) :
    h.skolemMap (.inr (.inl j)) = (h.valF j).1 := by rfl
/-- Evaluation of `Trigger.skolemMap` on existential variables. -/
@[simp] theorem skolemMap_ex (h : Trigger ρ I) (z : Fin ρ.exVar) :
    h.skolemMap (.inr (.inr z)) =
      Sum.inr (SkolemNull.skolem ρ (fun j ↦ (h.valF j).1) z) := by rfl
/-- Set of head atoms generated by applying trigger `h`. -/
def headFacts (h : Trigger ρ I) : Set (RelAtom sig (C ⊕ SkolemNull sig C N)) :=
  RelAtom.map h.skolemMap '' (ρ.head : Set (RelAtom sig (C ⊕ (Fin ρ.frVar ⊕ Fin ρ.exVar))))
/-- Definitional unfolding of `Trigger.headFacts`. -/
theorem headFacts_def (h : Trigger ρ I) : h.headFacts = RelAtom.map h.skolemMap ''
    (ρ.head : Set (RelAtom sig (C ⊕ (Fin ρ.frVar ⊕ Fin ρ.exVar)))) := by rfl
/-- Membership characterization for `Trigger.headFacts`. -/
@[simp, grind =] theorem mem_headFacts_iff (h : Trigger ρ I)
    {a : RelAtom sig (C ⊕ SkolemNull sig C N)} :
    a ∈ h.headFacts ↔ ∃ b ∈ ρ.head, b.map h.skolemMap = a := Set.mem_image _ _ _
/-- Apply trigger `h : Trigger ρ I`, adding `h.headFacts` and Skolem nulls for `Fin ρ.exVar`. -/
def apply (h : Trigger ρ I) : RelInstance sig C (SkolemNull sig C N) where
  facts := I.facts ∪ h.headFacts
  domain := I.domain ∪ RelInstance.activeDomainOfFacts h.headFacts ∪
    Set.range (fun z : Fin ρ.exVar ↦ Sum.inr (SkolemNull.skolem ρ (fun j ↦ (h.valF j).1) z))
  mem_domain_of_mem_facts := by
    rintro a (ha | ha) i
    exacts [Or.inl (Or.inl (I.mem_domain_of_mem_facts ha i)), Or.inl (Or.inr ⟨a, ha, i, rfl⟩)]
/-- Definitional unfolding of `Trigger.apply`. -/
theorem apply_def (h : Trigger ρ I) :
    h.apply = ⟨I.facts ∪ h.headFacts, I.domain ∪ RelInstance.activeDomainOfFacts h.headFacts ∪
        Set.range (fun z : Fin ρ.exVar ↦ Sum.inr (SkolemNull.skolem ρ (fun j ↦ (h.valF j).1) z)),
      by
        rintro a (ha | ha) i
        exacts [Or.inl (Or.inl (I.mem_domain_of_mem_facts ha i)),
          Or.inl (Or.inr ⟨a, ha, i, rfl⟩)]⟩ := by rfl
/-- Facts of `h.apply`. -/
@[simp, grind =] theorem apply_facts (h : Trigger ρ I) :
    h.apply.facts = I.facts ∪ h.headFacts := by rfl
/-- Domain of `h.apply`. -/
@[simp, grind =] theorem apply_domain (h : Trigger ρ I) :
    h.apply.domain = I.domain ∪ RelInstance.activeDomainOfFacts h.headFacts ∪
      Set.range (fun z : Fin ρ.exVar ↦
        Sum.inr (SkolemNull.skolem ρ (fun j ↦ (h.valF j).1) z)) := by rfl
/-- Every instance is contained in the result of applying a trigger to it. -/
theorem subset_apply (h : Trigger ρ I) : I ⊆ h.apply :=
  ⟨Set.subset_union_left, Set.Subset.trans Set.subset_union_left Set.subset_union_left⟩
/-- When every existential variable occurs in `ρ.head`, `h.apply = I ∪ ofFacts h.headFacts`. -/
theorem apply_eq_union_ofFacts (h : Trigger ρ I)
    (hused : ∀ z : Fin ρ.exVar, ∃ a ∈ ρ.head, ∃ i, a.args i = Sum.inr (Sum.inr z)) :
    h.apply = I ∪ RelInstance.ofFacts h.headFacts := by
  ext1; · rfl
  simp only [apply_domain, RelInstance.union_domain, RelInstance.ofFacts_domain]
  refine Set.Subset.antisymm ?_ Set.subset_union_left
  rintro t ((ht | ht) | ⟨z, rfl⟩); exacts [Or.inl ht, Or.inr ht,
    let ⟨a, ha, i, hi⟩ := hused z; Or.inr ⟨a.map h.skolemMap, ⟨a, ha, rfl⟩,
      Fin.cast (congrArg sig.arity (RelAtom.map_pred h.skolemMap a)).symm i,
      by change h.skolemMap (a.args i) = _; simp [hi]⟩]
/-- Frontier idempotency of Skolem trigger application. -/
theorem apply_frontier_idem (h : Trigger ρ I) (h' : Trigger ρ h.apply)
    (hf : (fun j ↦ (h'.valF j).1) = (fun j ↦ (h.valF j).1)) : h'.apply = h.apply := by
  have hm : h'.skolemMap = h.skolemMap := by simp only [skolemMap_def, hf]
  have hf' : h'.headFacts = h.headFacts := by simp only [headFacts_def, hm]
  ext1; · simp only [apply_facts, hf', Set.union_assoc, Set.union_self]
  · simp only [apply_domain, hf', hf, Set.ext_iff, Set.mem_union]; intro t; tauto
end
end Trigger
end SkolemNullsAndTriggers

/-! ### 3. Skolem Chase, Universal Models, and Finite-$w$ / Finite-Expansion Rulesets -/
section SkolemChase
variable {sig : RelSignature.{u}} {C : Type v} {N : Type w}
section
variable (I : RelInstance sig C (SkolemNull sig C N)) (R : Ruleset sig C)
/-- Parallel one-step Skolem chase `Ch₁(I, R)`. -/
def chaseStep : RelInstance sig C (SkolemNull sig C N) :=
  I ∪ RelInstance.sUnion { J | ∃ ρ ∈ R, ∃ h : Trigger ρ I, J = h.apply }
/-- Definitional unfolding of `chaseStep`. -/
theorem chaseStep_def : chaseStep I R =
    I ∪ RelInstance.sUnion { J | ∃ ρ ∈ R, ∃ h : Trigger ρ I, J = h.apply } := by rfl
/-- Membership characterization for `(chaseStep I R).facts`. -/
@[simp] theorem chaseStep_facts {a : RelAtom sig (C ⊕ SkolemNull sig C N)} :
    a ∈ (chaseStep I R).facts ↔ a ∈ I.facts ∨ ∃ ρ ∈ R, ∃ h : Trigger ρ I, a ∈ h.headFacts := by
  rw [chaseStep_def]; simp only [RelInstance.union_facts, RelInstance.sUnion_facts,
    Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro (h | ⟨_, ⟨ρ, hρ, h, rfl⟩, hI | hH⟩)
    · exact Or.inl h
    · exact Or.inl hI
    · exact Or.inr ⟨ρ, hρ, h, hH⟩
  · rintro (h | ⟨ρ, hρ, h, hH⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h.apply, ⟨ρ, hρ, h, rfl⟩, Or.inr hH⟩
/-- Membership characterization for `(chaseStep I R).domain`. -/
@[simp] theorem chaseStep_domain {t : C ⊕ SkolemNull sig C N} : (t ∈ (chaseStep I R).domain) ↔
    t ∈ I.domain ∨ ∃ ρ ∈ R, ∃ h : Trigger ρ I, t ∈ h.apply.domain := by
  rw [chaseStep_def]; simp only [RelInstance.union_domain, RelInstance.sUnion_domain,
    Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  exact ⟨by rintro (h | ⟨_, ⟨ρ, hρ, h, rfl⟩, hA⟩); exacts [Or.inl h, Or.inr ⟨ρ, hρ, h, hA⟩],
    by rintro (h | ⟨ρ, hρ, h, hA⟩); exacts [Or.inl h, Or.inr ⟨h.apply, ⟨ρ, hρ, h, rfl⟩, hA⟩]⟩
/-- `I` is contained in `chaseStep I R`. -/
theorem subset_chaseStep : I ⊆ chaseStep I R := (RelInstance.subset_iff).mpr
  ⟨fun _ ha ↦ (chaseStep_facts I R).mpr (Or.inl ha),
   fun _ ht ↦ (chaseStep_domain I R).mpr (Or.inl ht)⟩
end

/-- Every trigger application for `ρ ∈ R` in `I` is contained in `chaseStep I R`. -/
theorem Trigger.apply_subset_chaseStep {I : RelInstance sig C (SkolemNull sig C N)}
    {R : Ruleset sig C} {ρ : ExistentialRule sig C} (hρ : ρ ∈ R) (h : Trigger ρ I) :
    h.apply ⊆ chaseStep I R := (RelInstance.subset_iff).mpr
  ⟨fun _ ha ↦ ha.elim ((chaseStep_facts I R).mpr ∘ Or.inl)
     fun h2 ↦ (chaseStep_facts I R).mpr (Or.inr ⟨ρ, hρ, h, h2⟩),
   fun _ ht ↦ (chaseStep_domain I R).mpr (Or.inr ⟨ρ, hρ, h, ht⟩)⟩
/-- Monotonicity of `chaseStep` in the instance argument. -/
theorem chaseStep_mono {I J : RelInstance sig C (SkolemNull sig C N)} (hIJ : I ⊆ J)
    (R : Ruleset sig C) : chaseStep I R ⊆ chaseStep J R := by
  have hh {ρ} (h : Trigger ρ I) :
      h.headFacts = (h.mapHom (RelInstance.Hom.ofSubset hIJ)).headFacts := by
    simp [Trigger.headFacts_def, Trigger.skolemMap_def]
  rw [RelInstance.subset_iff]; constructor
  · rintro a ha; rw [chaseStep_facts] at ha ⊢
    rcases ha with haI | ⟨ρ, hρ, h, haH⟩; exacts
      [Or.inl (hIJ.1 haI), Or.inr ⟨ρ, hρ, h.mapHom (RelInstance.Hom.ofSubset hIJ), hh h ▸ haH⟩]
  · rintro t ht; rw [chaseStep_domain] at ht ⊢
    rcases ht with htI | ⟨ρ, hρ, h, htA⟩; · exact Or.inl (hIJ.2 htI)
    · let hJ := h.mapHom (RelInstance.Hom.ofSubset hIJ)
      refine Or.inr ⟨ρ, hρ, hJ, ?_⟩; simp only [Trigger.apply_domain, hh h] at htA ⊢
      rcases htA with (hx | hx) | hx; exacts
        [Or.inl (Or.inl (hIJ.2 hx)), Or.inl (Or.inr hx), Or.inr (by simpa [hJ] using hx)]
/-- Monotonicity of `chaseStep` in the ruleset argument. -/
theorem chaseStep_mono_ruleset (I : RelInstance sig C (SkolemNull sig C N))
    {R₁ R₂ : Ruleset sig C} (hR : R₁ ⊆ R₂) : chaseStep I R₁ ⊆ chaseStep I R₂ :=
  (RelInstance.subset_iff).mpr
    ⟨fun _ ha ↦ ((chaseStep_facts I R₁).mp ha).elim ((chaseStep_facts I R₂).mpr ∘ Or.inl)
       fun ⟨ρ, hρ, h, hH⟩ ↦ (chaseStep_facts I R₂).mpr (Or.inr ⟨ρ, hR hρ, h, hH⟩),
     fun _ ht ↦ ((chaseStep_domain I R₁).mp ht).elim ((chaseStep_domain I R₂).mpr ∘ Or.inl)
       fun ⟨ρ, hρ, h, hA⟩ ↦ (chaseStep_domain I R₂).mpr (Or.inr ⟨ρ, hR hρ, h, hA⟩)⟩

section
variable (I : RelInstance sig C (SkolemNull sig C N)) (R : Ruleset sig C)
/-- Breadth-first Skolem chase sequence `Chₖ(I, R)`. -/
def chaseIter : ℕ → RelInstance sig C (SkolemNull sig C N)
  | 0 => I | k + 1 => chaseStep (chaseIter k) R
/-- Base step `Ch₀(I, R) = I`. -/
@[simp, grind =] theorem chaseIter_zero : chaseIter I R 0 = I := by rfl
/-- Inductive step `Ch_{k+1}(I, R) = chaseStep (Ch_k(I, R)) R`. -/
@[simp, grind =] theorem chaseIter_succ (k : ℕ) :
    chaseIter I R (k + 1) = chaseStep (chaseIter I R k) R := by rfl
/-- Monotonicity of the chase sequence along `ℕ`. -/
theorem chaseIter_mono {k m : ℕ} (hkm : k ≤ m) : chaseIter I R k ⊆ chaseIter I R m := by
  induction m with
  | zero =>
    rw [Nat.le_zero.mp hkm]
    exact le_rfl (α := RelInstance sig C (SkolemNull sig C N))
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · exact le_rfl (α := RelInstance sig C (SkolemNull sig C N))
    · exact le_trans (α := RelInstance sig C (SkolemNull sig C N))
        (ih (Nat.lt_succ_iff.mp hlt)) (subset_chaseStep _ R)
end
/-- Monotonicity of `chaseIter` in both the instance and the ruleset. -/
theorem chaseIter_mono_both {I J : RelInstance sig C (SkolemNull sig C N)} (hIJ : I ⊆ J)
    {R₁ R₂ : Ruleset sig C} (hR : R₁ ⊆ R₂) (k : ℕ) : chaseIter I R₁ k ⊆ chaseIter J R₂ k := by
  induction k with | zero => exact hIJ | succ _ ih =>
    exact le_trans (α := RelInstance sig C (SkolemNull sig C N))
      (chaseStep_mono ih R₁) (chaseStep_mono_ruleset _ hR)

section
variable (I : RelInstance sig C (SkolemNull sig C N)) (R : Ruleset sig C)
/-- The Skolem chase `Ch_∞(I, R) = ⋃_{k ∈ ℕ} Ch_k(I, R)`. -/
def skolemChase : RelInstance sig C (SkolemNull sig C N) := RelInstance.iUnion (chaseIter I R)
/-- Definitional unfolding of `skolemChase`. -/
theorem skolemChase_def : skolemChase I R = RelInstance.iUnion (chaseIter I R) := by rfl
/-- Facts of `skolemChase I R`. -/
@[simp, grind =] theorem skolemChase_facts :
    (skolemChase I R).facts = ⋃ k, (chaseIter I R k).facts := by rfl
/-- Domain of `skolemChase I R`. -/
@[simp, grind =] theorem skolemChase_domain :
    (skolemChase I R).domain = ⋃ k, (chaseIter I R k).domain := by rfl
/-- Every finite chase stage is contained in `skolemChase I R`. -/
theorem chaseIter_subset_skolemChase (k : ℕ) : chaseIter I R k ⊆ skolemChase I R :=
  ⟨Set.subset_iUnion (fun m ↦ (chaseIter I R m).facts) k,
    Set.subset_iUnion (fun m ↦ (chaseIter I R m).domain) k⟩
/-- The starting instance is contained in `skolemChase I R`. -/
theorem subset_skolemChase : I ⊆ skolemChase I R := chaseIter_subset_skolemChase I R 0
end

/-- Monotonicity of `skolemChase` in both instance and ruleset. -/
theorem skolemChase_mono {I J : RelInstance sig C (SkolemNull sig C N)} (hIJ : I ⊆ J)
    {R₁ R₂ : Ruleset sig C} (hR : R₁ ⊆ R₂) : skolemChase I R₁ ⊆ skolemChase J R₂ :=
  (RelInstance.subset_iff).mpr
    ⟨fun _ ha ↦ (Set.mem_iUnion.mp (skolemChase_facts _ _ ▸ ha)).elim fun k hk ↦
      Set.mem_iUnion.mpr ⟨k, (chaseIter_mono_both hIJ hR k).1 hk⟩,
     fun _ ht ↦ (Set.mem_iUnion.mp (skolemChase_domain _ _ ▸ ht)).elim fun k hk ↦
      Set.mem_iUnion.mpr ⟨k, (chaseIter_mono_both hIJ hR k).2 hk⟩⟩
/-- The Skolem chase `Ch_∞(D, R)` of a finite ground database `D` under ruleset `R`. -/
def skolemChaseKB (D : Database sig C) (R : Ruleset sig C) :
    RelInstance sig C (SkolemNull sig C Empty) :=
  skolemChase (D.toRelInstance (SkolemNull sig C Empty)) R
/-- Definitional unfolding of `skolemChaseKB`. -/
theorem skolemChaseKB_def (D : Database sig C) (R : Ruleset sig C) :
    skolemChaseKB D R = skolemChase (D.toRelInstance (SkolemNull sig C Empty)) R := by rfl
/-- The database `D` is contained in `skolemChaseKB D R`. -/
theorem database_subset_skolemChaseKB (D : Database sig C) (R : Ruleset sig C) :
    D.toRelInstance (SkolemNull sig C Empty) ⊆ skolemChaseKB D R := subset_skolemChase _ R

private theorem finset_exists_monotone_bound {α : Type*} (s : Finset α) (P : α → ℕ → Prop)
    (hm : ∀ x ∈ s, ∀ {k m}, k ≤ m → P x k → P x m) (hx : ∀ x ∈ s, ∃ k, P x k) :
    ∃ K : ℕ, ∀ x ∈ s, P x K := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a s _ ih =>
    obtain ⟨k₁, hk₁⟩ := hx a (Finset.mem_insert_self a s)
    obtain ⟨k₂, hk₂⟩ := ih (fun x h _ _ hkm ↦ hm x (Finset.mem_insert_of_mem h) hkm)
      (fun x h ↦ hx x (Finset.mem_insert_of_mem h))
    exact ⟨max k₁ k₂, fun x h ↦ (Finset.mem_insert.mp h).elim
      (fun e ↦ e ▸ hm a (Finset.mem_insert_self a s) (le_max_left _ _) hk₁)
      (fun hs ↦ hm x (Finset.mem_insert_of_mem hs) (le_max_right _ _) (hk₂ x hs))⟩

private theorem trigger_skolemChase_factor (I : RelInstance sig C (SkolemNull sig C N))
    (R : Ruleset sig C) (ρ : ExistentialRule sig C) (h : Trigger ρ (skolemChase I R)) :
    ∃ (k : ℕ) (hk : Trigger ρ (chaseIter I R k)),
      (fun i ↦ (hk.valB i).1) = (fun i ↦ (h.valB i).1) ∧
      (fun j ↦ (hk.valF j).1) = (fun j ↦ (h.valF j).1) := by
  obtain ⟨kB, hkB⟩ := finset_exists_monotone_bound (Finset.univ : Finset (Fin ρ.bVar))
    (fun i k ↦ (h.valB i).1 ∈ (chaseIter I R k).domain)
    (fun _ _ _ _ hkm hm ↦ (chaseIter_mono I R hkm).2 hm)
    (fun i _ ↦ Set.mem_iUnion.mp (skolemChase_domain I R ▸ (h.valB i).2))
  obtain ⟨kF, hkF⟩ := finset_exists_monotone_bound (Finset.univ : Finset (Fin ρ.frVar))
    (fun j k ↦ (h.valF j).1 ∈ (chaseIter I R k).domain)
    (fun _ _ _ _ hkm hm ↦ (chaseIter_mono I R hkm).2 hm)
    (fun j _ ↦ Set.mem_iUnion.mp (skolemChase_domain I R ▸ (h.valF j).2))
  obtain ⟨kM, hkM⟩ := finset_exists_monotone_bound ρ.body
    (fun a k ↦ a.map (Sum.elim Sum.inl (Sum.elim (fun i ↦ (h.valB i).1)
      (fun j ↦ (h.valF j).1))) ∈ (chaseIter I R k).facts)
    (fun _ _ _ _ hkm hm ↦ (chaseIter_mono I R hkm).1 hm)
    (fun a ha ↦ by have hm := h.body_mem a ha; rwa [skolemChase_facts, Set.mem_iUnion] at hm)
  refine ⟨max kB (max kF kM), ⟨fun i ↦ ⟨_, (chaseIter_mono I R (le_max_left _ _)).2
      (hkB i (Finset.mem_univ i))⟩, fun j ↦ ⟨_, (chaseIter_mono I R ((le_max_left _ _).trans
        (le_max_right _ _))).2 (hkF j (Finset.mem_univ j))⟩, fun a ha ↦ (chaseIter_mono I R
      ((le_max_right _ _).trans (le_max_right _ _))).1 (hkM a ha)⟩, rfl, rfl⟩

/-- The Skolem chase `skolemChase I R` is always a model of `R`. -/
theorem skolemChase_models_rules (I : RelInstance sig C (SkolemNull sig C N))
    (R : Ruleset sig C) : Ruleset.Models R (skolemChase I R) := by
  rw [Ruleset.models_iff]; intro ρ hρ; rw [ExistentialRule.modelsRule_iff]; intro h
  obtain ⟨k, hk, _, hF⟩ := trigger_skolemChase_factor I R ρ h
  have hsub : hk.apply ⊆ skolemChase I R := le_trans (α := RelInstance sig C (SkolemNull sig C N))
    (Trigger.apply_subset_chaseStep hρ hk) (chaseIter_subset_skolemChase I R (k + 1))
  let valE : Fin ρ.exVar → (skolemChase I R).domain := fun z ↦
    ⟨Sum.inr (SkolemNull.skolem ρ (fun j ↦ (h.valF j).1) z),
      hsub.2 (by rw [Trigger.apply_domain]; exact Or.inr ⟨z, by simp [hF]⟩)⟩
  refine ⟨valE, fun a ha ↦ hsub.1 ?_⟩; rw [Trigger.apply_facts]
  refine Or.inr ⟨a, ha, relAtom_ext_map fun i ↦ ?_⟩
  cases a.args i with | inl => rfl | inr v => cases v <;> simp [Trigger.skolemMap, valE, hF]
/-- The Skolem chase `skolemChaseKB D R` is always a model of `(D, R)`. -/
theorem skolemChase_models_kb (D : Database sig C) (R : Ruleset sig C) :
    (KnowledgeBase.mk D R).Models (skolemChaseKB D R) :=
  ⟨database_subset_skolemChaseKB D R, skolemChase_models_rules _ R⟩

private def IsSkolemOrigin (I : RelInstance sig C (SkolemNull sig C N)) (R : Ruleset sig C)
    (k : ℕ) (t : C ⊕ SkolemNull sig C N) : Prop :=
  t ∈ I.domain ∨ (∃ c : C, t = .inl c) ∨
    ∃ (ρ : ExistentialRule sig C) (_ : ρ ∈ R) (fv : Fin ρ.frVar → C ⊕ SkolemNull sig C N)
      (z : Fin ρ.exVar), t = .inr (SkolemNull.skolem ρ fv z) ∧
      ∃ m < k, ∃ h : Trigger ρ (chaseIter I R m), (fun j ↦ (h.valF j).1) = fv

private theorem isSkolemOrigin_succ {I : RelInstance sig C (SkolemNull sig C N)}
    {R : Ruleset sig C} {k : ℕ} {t : C ⊕ SkolemNull sig C N} (h : IsSkolemOrigin I R k t) :
    IsSkolemOrigin I R (k + 1) t := by
  rcases h with h1 | h2 | ⟨ρ, hρ, fv, z, rfl, m, hm, tr⟩; exacts [Or.inl h1, Or.inr (Or.inl h2),
    Or.inr (Or.inr ⟨ρ, hρ, fv, z, rfl, m, Nat.lt_succ_of_lt hm, tr⟩)]

private theorem chaseIter_domain_mem_cases (I : RelInstance sig C (SkolemNull sig C N))
    (R : Ruleset sig C) :
    ∀ (k : ℕ) (t : C ⊕ SkolemNull sig C N), t ∈ (chaseIter I R k).domain → IsSkolemOrigin I R k t
  | 0, _, ht => Or.inl ht
  | k + 1, t, ht => by
    rw [chaseIter_succ, chaseStep_domain] at ht; rcases ht with htk | ⟨ρ, hρ, h, hta⟩
    · exact isSkolemOrigin_succ (chaseIter_domain_mem_cases I R k t htk)
    · rw [Trigger.apply_domain] at hta; rcases hta with (htk | ⟨_, ⟨b, _, rfl⟩, i, hai⟩) | ⟨z, rfl⟩
      · exact isSkolemOrigin_succ (chaseIter_domain_mem_cases I R k t htk)
      · let j0 := Fin.cast (congrArg sig.arity (RelAtom.map_pred h.skolemMap b)) i
        change h.skolemMap (b.args j0) = t at hai; cases hb : b.args j0 with
        | inl c => rw [hb, Trigger.skolemMap_inl] at hai; exact Or.inr (Or.inl ⟨c, hai.symm⟩)
        | inr v => cases v with
          | inl j => rw [hb, Trigger.skolemMap_fr] at hai; rw [← hai]
                     exact isSkolemOrigin_succ (chaseIter_domain_mem_cases I R k _ (h.valF j).2)
          | inr z => rw [hb, Trigger.skolemMap_ex] at hai
                     exact Or.inr (Or.inr ⟨ρ, hρ, _, z, hai.symm, k, Nat.lt_succ_self k, h, rfl⟩)
      · exact Or.inr (Or.inr ⟨ρ, hρ, _, z, rfl, k, Nat.lt_succ_self k, h, rfl⟩)

private theorem skolem_mem_chaseIter_earlier {I : RelInstance sig C (SkolemNull sig C N)}
    {R : Ruleset sig C} (hfresh : ∀ ρ ∈ R, ∀ fv z, Sum.inr (SkolemNull.skolem ρ fv z) ∉ I.domain)
    {k : ℕ} {ρ : ExistentialRule sig C} (hρ : ρ ∈ R)
    {fv : Fin ρ.frVar → C ⊕ SkolemNull sig C N} {z : Fin ρ.exVar}
    (hmem : Sum.inr (SkolemNull.skolem ρ fv z) ∈ (chaseIter I R k).domain) :
    ∃ m < k, ∃ h : Trigger ρ (chaseIter I R m), (fun j ↦ (h.valF j).1) = fv := by
  rcases chaseIter_domain_mem_cases I R k _ hmem with
      htI | ⟨_, hc⟩ | ⟨ρ', _, fv', _, hsk, m, hm, h'⟩
  · exact (hfresh ρ hρ fv z htI).elim
  · cases hc
  · simp only [Sum.inr.injEq, SkolemNull.skolem.injEq] at hsk
    rcases hsk with ⟨rfl, hfv, _⟩; exact ⟨m, hm, (eq_of_heq hfv) ▸ h'⟩

private noncomputable def skolemWitnessE {N' : Type*} {J : RelInstance sig C N'}
    (ρ : ExistentialRule sig C) (hMod : ρ.ModelsRule J) (fvJ : Fin ρ.frVar → J.domain)
    (hex : ∃ h : Trigger ρ J, (fun j ↦ (h.valF j).1) = fun j ↦ (fvJ j).1) :
    Fin ρ.exVar → J.domain :=
  Classical.choose (p := fun valE : Fin ρ.exVar → J.domain ↦ ∀ a ∈ ρ.head,
    a.map (Sum.elim Sum.inl (Sum.elim (fun j ↦ (fvJ j).1) (fun z ↦ (valE z).1))) ∈ J.facts) <| by
    obtain ⟨h, hf⟩ := hex; obtain ⟨valE, hva⟩ := (ExistentialRule.modelsRule_iff.mp hMod) h
    exact ⟨valE, fun a ha ↦ by simpa [hf] using hva a ha⟩

private theorem skolemWitnessE_spec {N' : Type*} {J : RelInstance sig C N'}
    (ρ : ExistentialRule sig C) (hMod : ρ.ModelsRule J) (fvJ : Fin ρ.frVar → J.domain)
    (hex : ∃ h : Trigger ρ J, (fun j ↦ (h.valF j).1) = fun j ↦ (fvJ j).1) :
    ∀ a ∈ ρ.head, a.map (Sum.elim Sum.inl (Sum.elim (fun j ↦ (fvJ j).1)
      (fun z ↦ (skolemWitnessE ρ hMod fvJ hex z).1))) ∈ J.facts :=
  Classical.choose_spec (p := fun valE : Fin ρ.exVar → J.domain ↦ ∀ a ∈ ρ.head,
    a.map (Sum.elim Sum.inl (Sum.elim (fun j ↦ (fvJ j).1) (fun z ↦ (valE z).1))) ∈ J.facts) _

private noncomputable def skolemExtend {N' : Type*}
    (I : RelInstance sig C (SkolemNull sig C N)) (R : Ruleset sig C) (J : RelInstance sig C N')
    (hJ : Ruleset.Models R J) (f : I.Hom J) (d₀ : J.domain) :
    ℕ → C ⊕ SkolemNull sig C N → J.domain :=
  let _ := Classical.propDecidable
  Nat.rec (fun t ↦ if ht : t ∈ I.domain then f ⟨t, ht⟩ else d₀)
    (fun k Fk t ↦ if t ∈ (chaseIter I R k).domain then Fk t else match t with
      | .inl c => if hc : Sum.inl c ∈ J.domain then ⟨.inl c, hc⟩ else d₀
      | .inr (.base _) => d₀
      | .inr (.skolem ρ fv z) =>
        if h : ρ ∈ R ∧ ∃ tr : Trigger ρ J, (fun j ↦ (tr.valF j).1) = fun j ↦ (Fk (fv j)).1
        then skolemWitnessE ρ (hJ ρ h.1) (fun j ↦ Fk (fv j)) h.2 z else d₀)

private theorem skolemExtend_zero {N' : Type*} {I : RelInstance sig C (SkolemNull sig C N)}
    {R : Ruleset sig C} {J : RelInstance sig C N'} (hJ : Ruleset.Models R J) (f : I.Hom J)
    (d₀ : J.domain) {t : C ⊕ SkolemNull sig C N} (ht : t ∈ I.domain) :
    skolemExtend I R J hJ f d₀ 0 t = f ⟨t, ht⟩ := by
  dsimp [skolemExtend]; rw [dite_eq_left_of_eq_true (eq_true ht)]

private theorem skolemExtend_step {N' : Type*} {I : RelInstance sig C (SkolemNull sig C N)}
    {R : Ruleset sig C} {J : RelInstance sig C N'} (hJ : Ruleset.Models R J) (f : I.Hom J)
    (d₀ : J.domain) (k : ℕ) {t : C ⊕ SkolemNull sig C N} (ht : t ∈ (chaseIter I R k).domain) :
    skolemExtend I R J hJ f d₀ (k + 1) t = skolemExtend I R J hJ f d₀ k t := by
  dsimp [skolemExtend]; rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]

private theorem skolemExtend_agree {N' : Type*} {I : RelInstance sig C (SkolemNull sig C N)}
    {R : Ruleset sig C} {J : RelInstance sig C N'} (hJ : Ruleset.Models R J) (f : I.Hom J)
    (d₀ : J.domain) {m k : ℕ} (hmk : m ≤ k) {t : C ⊕ SkolemNull sig C N}
    (ht : t ∈ (chaseIter I R m).domain) :
    skolemExtend I R J hJ f d₀ k t = skolemExtend I R J hJ f d₀ m t := by
  induction k with | zero => rw [Nat.le_zero.mp hmk] | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmk with rfl | hlt; exacts [rfl, (skolemExtend_step hJ f d₀ k
      ((chaseIter_mono I R (Nat.lt_succ_iff.mp hlt)).2 ht)).trans (ih (Nat.lt_succ_iff.mp hlt))]

private theorem skolemExtend_step_ind {N' : Type*}
    {I : RelInstance sig C (SkolemNull sig C N)} {R : Ruleset sig C} {J : RelInstance sig C N'}
    (hfresh : ∀ ρ ∈ R, ∀ fv z, Sum.inr (SkolemNull.skolem ρ fv z) ∉ I.domain)
    (hJ : Ruleset.Models R J) (f : I.Hom J) (d₀ : J.domain) (k : ℕ)
    (ihc : ∀ c : C, Sum.inl c ∈ (chaseIter I R k).domain →
      (skolemExtend I R J hJ f d₀ k (.inl c)).1 = .inl c)
    (ihf : ∀ {a}, a ∈ (chaseIter I R k).facts →
      a.map (fun t ↦ (skolemExtend I R J hJ f d₀ k t).1) ∈ J.facts) :
    (∀ c : C, Sum.inl c ∈ (chaseIter I R (k + 1)).domain →
      (skolemExtend I R J hJ f d₀ (k + 1) (.inl c)).1 = .inl c) ∧
    (∀ {a}, a ∈ (chaseIter I R (k + 1)).facts →
      a.map (fun t ↦ (skolemExtend I R J hJ f d₀ (k + 1) t).1) ∈ J.facts) := by
  classical
  let F := skolemExtend I R J hJ f d₀
  have hhead_earlier {ρ} (hρ : ρ ∈ R) (h : Trigger ρ (chaseIter I R k)) {b} (hb : b ∈ ρ.head)
      (hp : ∃ z₀, Sum.inr (SkolemNull.skolem ρ (fun j ↦ (h.valF j).1) z₀) ∈
        (chaseIter I R k).domain) : b.map h.skolemMap ∈ (chaseIter I R k).facts := by
    obtain ⟨_, hz₀⟩ := hp; obtain ⟨m, hm, htr, hfv⟩ := skolem_mem_chaseIter_earlier hfresh hρ hz₀
    refine (chaseIter_mono I R (Nat.succ_le_of_lt hm)).1 ?_; rw [chaseIter_succ, chaseStep_facts]
    exact Or.inr ⟨ρ, hρ, htr, b, hb, by simp [Trigger.skolemMap_def, hfv]⟩
  have hstep_head {ρ} (hρ : ρ ∈ R) (h : Trigger ρ (chaseIter I R k)) {b} (hb : b ∈ ρ.head)
      (hp : ∀ z₀, Sum.inr (SkolemNull.skolem ρ (fun j ↦ (h.valF j).1) z₀) ∉
        (chaseIter I R k).domain) :
      (b.map h.skolemMap).map (fun t ↦ (F (k + 1) t).1) ∈ J.facts ∧
        (∀ c i, (b.map h.skolemMap).args i = Sum.inl c → Sum.inl c ∈ J.domain) := by
    let trJ : Trigger ρ J := ⟨fun i ↦ F k (h.valB i).1, fun j ↦ F k (h.valF j).1, fun a ha ↦ by
      have hm := h.body_mem a ha; convert ihf hm using 1; rw [← RelAtom.map_comp]
      refine relAtom_ext_map fun i ↦ ?_; cases harg : a.args i with
      | inl c => exact (ihc c (by simpa [harg] using
          (chaseIter I R k).mem_domain_of_mem_facts hm i)).symm
      | inr v => cases v <;> rfl⟩
    have hsp := skolemWitnessE_spec ρ (hJ ρ hρ) (fun j ↦ F k (h.valF j).1) ⟨trJ, rfl⟩ b hb
    have hcm : ∀ c i, (b.map h.skolemMap).args i = Sum.inl c → Sum.inl c ∈ J.domain := by
      intro c i hci; let j0 := Fin.cast (congrArg sig.arity (RelAtom.map_pred h.skolemMap b)) i
      have hdm := J.mem_domain_of_mem_facts hsp
        (Fin.cast (congrArg sig.arity (RelAtom.map_pred _ b)).symm j0)
      change h.skolemMap (b.args j0) = Sum.inl c at hci
      change Sum.elim Sum.inl _ (b.args j0) ∈ J.domain at hdm; cases hba : b.args j0 with
      | inl c' => rw [hba] at hci hdm; exact (Sum.inl.inj hci) ▸ hdm
      | inr v =>
        rcases v with j | z
        · rw [hba, Trigger.skolemMap_fr] at hci
          exact (ihc c (hci ▸ (h.valF j).2)) ▸ (F k (.inl c)).2
        · rw [hba, Trigger.skolemMap_ex] at hci; cases hci
    refine ⟨?_, hcm⟩; convert hsp using 1; rw [← RelAtom.map_comp]
    refine relAtom_ext_map fun i ↦ ?_
    cases hbi : b.args i with
    | inl c =>
      simp only [Function.comp_apply, Trigger.skolemMap_inl, Sum.elim_inl]
      by_cases hck : Sum.inl c ∈ (chaseIter I R k).domain
      · dsimp only [F]; rw [skolemExtend_step hJ f d₀ k hck]; exact ihc c hck
      · have hcJ := hcm c (Fin.cast (congrArg sig.arity (RelAtom.map_pred _ b)).symm i)
          (by change h.skolemMap (b.args i) = Sum.inl c; simp [hbi])
        dsimp [F, skolemExtend]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hck), dite_eq_left_of_eq_true (eq_true hcJ)]
    | inr v =>
      rcases v with j | z
      · simp only [Function.comp_apply, Trigger.skolemMap_fr, Sum.elim_inr, Sum.elim_inl]
        dsimp only [F]; rw [skolemExtend_step hJ f d₀ k (h.valF j).2]
      · simp only [Function.comp_apply, Trigger.skolemMap_ex, Sum.elim_inr]
        dsimp [F, skolemExtend]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (hp z)),
          dite_eq_left_of_eq_true (eq_true ⟨hρ, ⟨trJ, rfl⟩⟩)]
  constructor
  · intro c hc; by_cases hck : Sum.inl c ∈ (chaseIter I R k).domain
    · rw [skolemExtend_step hJ f d₀ k hck]; exact ihc c hck
    · have hcJ : Sum.inl c ∈ J.domain := by
        rw [chaseIter_succ, chaseStep_domain] at hc; rcases hc with hc0 | ⟨ρ, hρ, h, hca⟩
        · exact absurd hc0 hck
        · rw [Trigger.apply_domain] at hca
          rcases hca with (hc0 | ⟨_, ⟨b, hb, rfl⟩, i, hai⟩) | ⟨_, hz⟩
          · exact absurd hc0 hck
          · by_cases hp : ∃ z₀, Sum.inr (SkolemNull.skolem ρ
                (fun j ↦ (h.valF j).1) z₀) ∈ (chaseIter I R k).domain
            · exact absurd (hai ▸ (chaseIter I R k).mem_domain_of_mem_facts
                (hhead_earlier hρ h hb hp) i) hck
            · push Not at hp; exact (hstep_head hρ h hb hp).2 c i hai
          · simp at hz
      dsimp [skolemExtend]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hck), dite_eq_left_of_eq_true (eq_true hcJ)]
  · intro a ha; by_cases hak : a ∈ (chaseIter I R k).facts
    · convert ihf hak using 1; exact relAtom_ext_map fun i ↦ congrArg Subtype.val
        (skolemExtend_step hJ f d₀ k ((chaseIter I R k).mem_domain_of_mem_facts hak i))
    · rw [chaseIter_succ, chaseStep_facts] at ha; rcases ha with ha0 | ⟨ρ, hρ, h, haH⟩
      · exact absurd ha0 hak
      · rcases (Trigger.mem_headFacts_iff h).mp haH with ⟨b, hb, rfl⟩
        by_cases hp : ∃ z₀, Sum.inr (SkolemNull.skolem ρ
            (fun j ↦ (h.valF j).1) z₀) ∈ (chaseIter I R k).domain
        · exact absurd (hhead_earlier hρ h hb hp) hak
        · push Not at hp; exact (hstep_head hρ h hb hp).1

private theorem skolemChase_universal_empty {N' : Type*}
    {I : RelInstance sig C (SkolemNull sig C N)} {R : Ruleset sig C} {J : RelInstance sig C N'}
    (hJne : ¬ J.domain.Nonempty) (f : I.Hom J) (hJ : Ruleset.Models R J) :
    ∃ g : (skolemChase I R).Hom J,
      ∀ x : I.domain, g ⟨x.1, (subset_skolemChase I R).2 x.2⟩ = f x := by
  have hempty : ∀ k : ℕ, (∀ t, t ∉ (chaseIter I R k).domain) ∧
      ∀ {a : RelAtom sig (C ⊕ SkolemNull sig C N)}, a ∈ (chaseIter I R k).facts →
        ∀ args : Fin (sig.arity a.pred) → C ⊕ N', ⟨a.pred, args⟩ ∈ J.facts := fun k ↦ by
    induction k with
    | zero =>
      have hd : ∀ t, t ∉ I.domain := fun t ht ↦ hJne ⟨_, (f ⟨t, ht⟩).2⟩
      refine ⟨hd, fun {a} ha args ↦ ?_⟩; convert f.map_fact ha using 1
      exact RelAtom.ext rfl (heq_of_eq (funext fun i ↦
        (hd _ (I.mem_domain_of_mem_facts ha i)).elim))
    | succ k ih =>
      rcases ih with ⟨ihd, ihf⟩
      let mkTr {ρ} (h : Trigger ρ (chaseIter I R k)) : Trigger ρ J :=
        ⟨fun i ↦ (ihd _ (h.valB i).2).elim, fun j ↦ (ihd _ (h.valF j).2).elim,
          fun a ha ↦ ihf (h.body_mem a ha) _⟩
      have hstep {ρ} (hρ : ρ ∈ R) (h : Trigger ρ (chaseIter I R k)) : ∀ t, t ∉ h.apply.domain := by
        intro t ht; obtain ⟨valE, hva⟩ := (ExistentialRule.modelsRule_iff.mp (hJ ρ hρ)) (mkTr h)
        rw [Trigger.apply_domain] at ht; rcases ht with (htk | ⟨a, ha, i, _⟩) | ⟨z, _⟩
        · exact ihd _ htk
        · rcases (Trigger.mem_headFacts_iff h).mp ha with ⟨b, hb, rfl⟩
          exact hJne ⟨_, J.mem_domain_of_mem_facts (hva b hb) i⟩
        · exact hJne ⟨_, (valE z).2⟩
      refine ⟨fun t ht ↦ ?_, fun {a} ha args ↦ ?_⟩
      · rw [chaseIter_succ, chaseStep_domain] at ht
        rcases ht with htk | ⟨ρ, hρ, h, hta⟩; exacts [ihd _ htk, hstep hρ h t hta]
      · rw [chaseIter_succ, chaseStep_facts] at ha
        rcases ha with hak | ⟨ρ, hρ, h, b, hb, rfl⟩; · exact ihf hak args
        · obtain ⟨_, hva⟩ := (ExistentialRule.modelsRule_iff.mp (hJ ρ hρ)) (mkTr h)
          have hm : b.map h.skolemMap ∈ h.apply.facts := by
            rw [Trigger.apply_facts]; exact Or.inr ⟨b, hb, rfl⟩
          convert hva b hb using 1; exact RelAtom.ext rfl (heq_of_eq (funext fun i ↦
            (hstep hρ h _ (h.apply.mem_domain_of_mem_facts hm i)).elim))
  have hdom : ∀ t, t ∉ (skolemChase I R).domain := fun t ht ↦
    (Set.mem_iUnion.mp (skolemChase_domain I R ▸ ht)).elim fun k hk ↦ (hempty k).1 t hk
  refine ⟨⟨fun x ↦ (hdom _ x.2).elim, fun c hc ↦ (hdom _ hc).elim, fun {a} ha ↦
    (Set.mem_iUnion.mp (skolemChase_facts I R ▸ ha)).elim fun k hk ↦ (hempty k).2 hk _⟩,
    fun x ↦ (hdom _ ((subset_skolemChase I R).2 x.2)).elim⟩

/-- Universal property of the Skolem chase: whenever `I` contains no `.skolem` nulls created by
`R`, any homomorphism `f : I.Hom J` into a model `J` of `R` extends to
`(skolemChase I R).Hom J`. -/
theorem skolemChase_universal {N' : Type*}
    {I : RelInstance sig C (SkolemNull sig C N)} {R : Ruleset sig C} {J : RelInstance sig C N'}
    (hfresh : ∀ ρ ∈ R, ∀ fv z, Sum.inr (SkolemNull.skolem ρ fv z) ∉ I.domain)
    (f : I.Hom J) (hJ : Ruleset.Models R J) :
    ∃ g : (skolemChase I R).Hom J,
      ∀ x : I.domain, g ⟨x.1, (subset_skolemChase I R).2 x.2⟩ = f x := by
  classical
  by_cases hJne : J.domain.Nonempty
  · let d₀ : J.domain := ⟨Classical.choose hJne, Classical.choose_spec hJne⟩
    let F := skolemExtend I R J hJ f d₀
    have hF : ∀ k : ℕ,
        (∀ c : C, Sum.inl c ∈ (chaseIter I R k).domain → (F k (.inl c)).1 = .inl c) ∧
        (∀ {a}, a ∈ (chaseIter I R k).facts → a.map (fun t ↦ (F k t).1) ∈ J.facts) := fun k ↦ by
      induction k with
      | zero =>
        refine ⟨fun c hc ↦ (congrArg Subtype.val (skolemExtend_zero hJ f d₀ hc)).trans
            (f.map_const c hc), fun {a} ha ↦ ?_⟩
        convert f.map_fact ha using 1; exact RelAtom.ext rfl (heq_of_eq (funext fun i ↦
          congrArg Subtype.val (skolemExtend_zero hJ f d₀ (I.mem_domain_of_mem_facts ha i))))
      | succ k ih => exact skolemExtend_step_ind hfresh hJ f d₀ k ih.1 ih.2
    have hpick (x : (skolemChase I R).domain) : ∃ k, x.1 ∈ (chaseIter I R k).domain :=
      Set.mem_iUnion.mp (skolemChase_domain I R ▸ x.2)
    let st (x : (skolemChase I R).domain) := Classical.choose (hpick x)
    have hst (x : (skolemChase I R).domain) := Classical.choose_spec (hpick x)
    have heq {k : ℕ} (x : (skolemChase I R).domain) (hx : x.1 ∈ (chaseIter I R k).domain) :
        F (st x) x.1 = F k x.1 :=
      (skolemExtend_agree hJ f d₀ (le_max_left (st x) _) (hst x)).symm.trans
        (skolemExtend_agree hJ f d₀ (le_max_right (st x) _) hx)
    refine ⟨⟨fun x ↦ F (st x) x.1, fun c hc ↦ (hF (st ⟨.inl c, hc⟩)).1 c (hst ⟨.inl c, hc⟩),
        fun {a} ha ↦ ?_⟩, fun x ↦ (heq (k := 0) ⟨x.1, (subset_skolemChase I R).2 x.2⟩ x.2).trans
      (skolemExtend_zero hJ f d₀ x.2)⟩
    rcases Set.mem_iUnion.mp (skolemChase_facts I R ▸ ha) with ⟨k, hak⟩
    convert (hF k).2 hak using 1; exact RelAtom.ext rfl (heq_of_eq (funext fun i ↦ congrArg
      Subtype.val (heq ⟨a.args i, (skolemChase I R).mem_domain_of_mem_facts ha i⟩
        ((chaseIter I R k).mem_domain_of_mem_facts hak i))))
  · exact skolemChase_universal_empty hJne f hJ

/-- Universal property of the Skolem chase for lifted instances `SkolemNull.liftInstance I`. -/
theorem skolemChase_liftInstance_universal {N' : Type*} {I : RelInstance sig C N}
    {R : Ruleset sig C} {J : RelInstance sig C N'} (f : I.Hom J) (hJ : Ruleset.Models R J) :
    ∃ g : (skolemChase (SkolemNull.liftInstance I) R).Hom J,
      ∀ x : I.domain, g ⟨SkolemNull.liftTerm sig x.1, (subset_skolemChase _ R).2
        (SkolemNull.liftInstance_domain I ▸ ⟨x.1, x.2, rfl⟩)⟩ = f x := by
  let f' : (SkolemNull.liftInstance I).Hom J := f.comp (SkolemNull.liftInstanceIso I).invHom
  obtain ⟨g, hg⟩ := skolemChase_universal
    (fun ρ _ fv z ↦ SkolemNull.liftInstance_noSkolem I ρ fv z) f' hJ
  refine ⟨g, fun x ↦ (hg ⟨_, SkolemNull.liftInstance_domain I ▸ ⟨x.1, x.2, rfl⟩⟩).trans ?_⟩
  simp only [f', RelInstance.Hom.comp_apply, RelInstance.Iso.invHom_apply]
  congr 1; exact (SkolemNull.liftInstanceIso I).toEquiv.symm_apply_eq.mpr rfl

/-- Universal property of `skolemChaseKB D R`: it maps homomorphically into every model of
`(D, R)`. -/
theorem skolemChaseKB_universal {N' : Type*} {D : Database sig C} {R : Ruleset sig C}
    {J : RelInstance sig C N'} (hJK : (KnowledgeBase.mk D R).Models J) :
    Nonempty ((skolemChaseKB D R).Hom J) := by
  have hdom : ∀ t ∈ (D.toRelInstance (SkolemNull sig C Empty)).domain,
      ∃ c : C, t = Sum.inl c ∧ Sum.inl c ∈ J.domain := by
    rintro _ ⟨a, ha, i, rfl⟩; change a ∈ (D.toRelInstance _).facts at ha
    rw [Database.mem_toRelInstance_facts_iff] at ha; rcases ha with ⟨d, hd, rfl⟩
    exact ⟨d.args i, rfl, J.mem_domain_of_mem_facts ((D.toRelInstance_subset_iff).mp hJK.1 d hd) i⟩
  let f : (D.toRelInstance (SkolemNull sig C Empty)).Hom J :=
    { toFun := fun x ↦
        ⟨Sum.inl (Classical.choose (hdom x.1 x.2)), (Classical.choose_spec (hdom x.1 x.2)).2⟩
      map_const := fun c hc ↦
        congrArg Sum.inl (Sum.inl.inj (Classical.choose_spec (hdom (Sum.inl c) hc)).1.symm)
      map_fact := fun {a} ha ↦ by
        change a ∈ (D.toRelInstance _).facts at ha; rw [Database.mem_toRelInstance_facts_iff] at ha
        rcases ha with ⟨d, hd, rfl⟩; convert (D.toRelInstance_subset_iff).mp hJK.1 d hd using 1
        refine RelAtom.ext rfl (heq_of_eq (funext fun i ↦ ?_))
        have hspec := (Classical.choose_spec (hdom ((d.toSum _).args i)
          ((D.toRelInstance _).mem_domain_of_mem_facts ha i))).1
        have harg : d.args i = Classical.choose (hdom ((d.toSum _).args i)
            ((D.toRelInstance _).mem_domain_of_mem_facts ha i)) :=
          Sum.inl.inj ((congrFun (RelAtom.toSum_args _ d) i).symm.trans hspec)
        exact (congrArg Sum.inl harg.symm).trans
          (congrFun (RelAtom.toSum_args N' d) i).symm }
  exact ⟨(skolemChase_universal
    (fun ρ _ fv z ↦ SkolemNull.database_noSkolem D ρ fv z) f hJK.2).choose⟩

/-- One chase step preserves countability of the domain. -/
theorem chaseStep_isCountable {I : RelInstance sig C (SkolemNull sig C N)} (R : Ruleset sig C)
    (hI : I.IsCountable) : (chaseStep I R).IsCountable := by
  classical
  have : Countable I.domain := hI.to_subtype
  let stepDom (ρ : ExistentialRule sig C) (fv : Fin ρ.frVar → I.domain) :=
    (⋃ a ∈ ρ.head, Set.range (a.map (Sum.elim Sum.inl (Sum.elim (fun j ↦ (fv j).1)
      (fun z ↦ Sum.inr (SkolemNull.skolem ρ (fun j ↦ (fv j).1) z))))).args) ∪
      Set.range (fun z : Fin ρ.exVar ↦ Sum.inr (SkolemNull.skolem ρ (fun j ↦ (fv j).1) z))
  have hsub : (chaseStep I R).domain ⊆
      I.domain ∪ ⋃ ρ ∈ R, ⋃ fv : Fin ρ.frVar → I.domain, stepDom ρ fv := fun t ht ↦ by
    rw [chaseStep_domain] at ht; rcases ht with htI | ⟨ρ, hρ, h, hta⟩; · exact Or.inl htI
    · rw [Trigger.apply_domain] at hta; rcases hta with (htI | ⟨_, ⟨b, hb, rfl⟩, i, rfl⟩) | ⟨z, rfl⟩
      exacts [Or.inl htI, Or.inr (Set.mem_biUnion hρ (Set.mem_iUnion.mpr
          ⟨h.valF, Or.inl (Set.mem_biUnion hb ⟨i, rfl⟩)⟩)),
        Or.inr (Set.mem_biUnion hρ (Set.mem_iUnion.mpr ⟨h.valF, Or.inr ⟨z, rfl⟩⟩))]
  rw [RelInstance.isCountable_iff] at hI ⊢
  exact (hI.union (R.finite_toSet.countable.biUnion fun ρ _ ↦ Set.countable_iUnion fun fv ↦
    (ρ.head.finite_toSet.countable.biUnion fun _ _ ↦ Set.countable_range _).union
      (Set.countable_range _))).mono hsub
/-- Every finite chase stage preserves countability of the domain. -/
theorem chaseIter_isCountable {I : RelInstance sig C (SkolemNull sig C N)} (R : Ruleset sig C)
    (hI : I.IsCountable) (k : ℕ) : (chaseIter I R k).IsCountable := by
  induction k with | zero => exact hI | succ _ ih => exact chaseStep_isCountable R ih
/-- The Skolem chase of any countable instance is countable. -/
theorem skolemChase_isCountable {I : RelInstance sig C (SkolemNull sig C N)} (R : Ruleset sig C)
    (hI : I.IsCountable) : (skolemChase I R).IsCountable :=
  RelInstance.IsCountable.iUnion (chaseIter_isCountable R hI)
/-- The Skolem chase `skolemChaseKB D R` of any finite database is countable. -/
theorem skolemChaseKB_isCountable (D : Database sig C) (R : Ruleset sig C) :
    (skolemChaseKB D R).IsCountable := skolemChase_isCountable R (D.toRelInstance_isCountable _)

end SkolemChase
end RelModelTheory

namespace PaperLib.RelModelTheory
open _root_.RelModelTheory

section
universe u v w
variable {sig : RelSignature.{u}} {C : Type v} {N : Type w}

/-- An instance `I` is a *universal model* of `K = (D, R)` if `K.Models I` and `I` maps
homomorphically into every model `J` of `K` with null type in `Type (max u v)`. -/
def RelInstance.IsUniversalModel (K : KnowledgeBase sig C) (I : RelInstance sig C N) : Prop :=
  K.Models I ∧ ∀ {N' : Type (max u v)} (J : RelInstance sig C N'), K.Models J → Nonempty (I.Hom J)
/-- Definitional unfolding of `RelInstance.IsUniversalModel`. -/
theorem RelInstance.isUniversalModel_def (K : KnowledgeBase sig C) (I : RelInstance sig C N) :
    I.IsUniversalModel K = (K.Models I ∧
      ∀ {N' : Type (max u v)} (J : RelInstance sig C N'), K.Models J → Nonempty (I.Hom J)) := by rfl
/-- Characterization of `RelInstance.IsUniversalModel`. -/
@[simp, grind =] theorem RelInstance.isUniversalModel_iff {K : KnowledgeBase sig C}
    {I : RelInstance sig C N} : I.IsUniversalModel K ↔ K.Models I ∧
      ∀ {N' : Type (max u v)} (J : RelInstance sig C N'), K.Models J → Nonempty (I.Hom J) := Iff.rfl
/-- Any universal model `I` of `K` maps homomorphically into every model `J` of `K`. -/
theorem RelInstance.IsUniversalModel.hom_of_models {K : KnowledgeBase sig C}
    {I : RelInstance sig C N} (hU : I.IsUniversalModel K) {N' : Type*}
    {J : RelInstance sig C N'} (hJ : K.Models J) : Nonempty (I.Hom J) := by
  obtain ⟨f⟩ := hU.2 (skolemChaseKB K.db K.rules) (skolemChase_models_kb K.db K.rules)
  obtain ⟨g⟩ := skolemChaseKB_universal hJ; exact ⟨g.comp f⟩

end
end PaperLib.RelModelTheory

namespace RelModelTheory
open FirstOrder FirstOrder.Language PaperLib.RelModelTheory
universe u v w w₁ w₂
section SkolemChase
variable {sig : RelSignature.{u}} {C : Type v} {N : Type w}

/-- `skolemChaseKB D R` is a universal model of `(D, R)`. -/
theorem skolemChaseKB_isUniversalModel (D : Database sig C) (R : Ruleset sig C) :
    (skolemChaseKB D R).IsUniversalModel ⟨D, R⟩ :=
  ⟨skolemChase_models_kb D R, fun _ hJ ↦ skolemChaseKB_universal hJ⟩

/-- A ruleset `R` is a *finite-$w$ set* for `w` if every `(D, R)` admits a countable universal
model `I` with `w I < ⊤`. -/
def IsFiniteWSet (R : Ruleset sig C) (w : RelInstance sig C (SkolemNull sig C Empty) → ℕ∞) : Prop :=
  ∀ D : Database sig C, ∃ I : RelInstance sig C (SkolemNull sig C Empty),
    I.IsCountable ∧ I.IsUniversalModel ⟨D, R⟩ ∧ w I < ⊤
/-- Definitional unfolding of `IsFiniteWSet`. -/
theorem isFiniteWSet_def (R : Ruleset sig C)
    (w : RelInstance sig C (SkolemNull sig C Empty) → ℕ∞) :
    IsFiniteWSet R w = (∀ D : Database sig C, ∃ I : RelInstance sig C (SkolemNull sig C Empty),
      I.IsCountable ∧ I.IsUniversalModel ⟨D, R⟩ ∧ w I < ⊤) := by rfl
/-- Characterization of `IsFiniteWSet`. -/
@[simp, grind =] theorem isFiniteWSet_iff {R : Ruleset sig C}
    {w : RelInstance sig C (SkolemNull sig C Empty) → ℕ∞} : IsFiniteWSet R w ↔
    ∀ D : Database sig C, ∃ I : RelInstance sig C (SkolemNull sig C Empty),
      I.IsCountable ∧ I.IsUniversalModel ⟨D, R⟩ ∧ w I < ⊤ := Iff.rfl
/-- A ruleset `R` is a *finite-expansion set* (`FES`) if it is finite-$w$ for domain card. -/
def IsFES (R : Ruleset sig C) : Prop := IsFiniteWSet R (fun I ↦ I.domain.encard)
/-- Definitional unfolding of `IsFES`. -/
theorem isFES_def (R : Ruleset sig C) : IsFES R = IsFiniteWSet R (fun I ↦ I.domain.encard) := by rfl
/-- Characterization of `IsFES` in terms of finite-domain universal models. -/
@[simp, grind =] theorem isFES_iff {R : Ruleset sig C} : IsFES R ↔ ∀ D : Database sig C,
    ∃ I : RelInstance sig C (SkolemNull sig C Empty),
      I.IsUniversalModel ⟨D, R⟩ ∧ I.domain.Finite := by
  simp only [IsFES, isFiniteWSet_iff, Set.encard_lt_top_iff]
  exact forall_congr' fun D ↦ exists_congr fun I ↦
    ⟨fun ⟨_, hU, hfin⟩ ↦ ⟨hU, hfin⟩, fun ⟨hU, hfin⟩ ↦ ⟨hfin.countable, hU, hfin⟩⟩

/-- Every datalog ruleset is a finite-expansion set (`IsFES`). -/
theorem Ruleset.IsDatalog.isFES {R : Ruleset sig C} (hR : ∀ ρ ∈ R, ρ.IsDatalog) : IsFES R := by
  classical
  rw [isFES_iff]; intro D; refine ⟨skolemChaseKB D R, skolemChaseKB_isUniversalModel D R, ?_⟩
  let bound : Set (C ⊕ SkolemNull sig C Empty) := (D.toRelInstance _).domain ∪
    ⋃ ρ ∈ R, ⋃ a ∈ ρ.head, ⋃ i, { t | ∃ c : C, a.args i = .inl c ∧ t = .inl c }
  have hfin : bound.Finite := (D.toRelInstance_isFinite _).2.union
    (R.finite_toSet.biUnion fun _ _ ↦ Finset.finite_toSet _ |>.biUnion fun _ _ ↦
      Set.finite_iUnion fun _ ↦ Set.Subsingleton.finite fun _ ⟨_, h1, h2⟩ _ ⟨_, h3, h4⟩ ↦
        h2.trans ((congrArg Sum.inl (Sum.inl.inj (h1.symm.trans h3))).trans h4.symm))
  have hsub : ∀ k, (chaseIter (D.toRelInstance (SkolemNull sig C Empty)) R k).domain ⊆ bound := by
    intro k; induction k with | zero => exact Set.subset_union_left | succ k ih =>
      intro t ht; rw [chaseIter_succ, chaseStep_domain] at ht
      rcases ht with htk | ⟨ρ, hρ, h, hta⟩; · exact ih htk
      · rw [Trigger.apply_domain] at hta; rcases hta with (htk | ⟨_, ⟨b, hb, rfl⟩, i, rfl⟩) | ⟨z, _⟩
        · exact ih htk
        · let j0 := Fin.cast (congrArg sig.arity (RelAtom.map_pred h.skolemMap b)) i
          change h.skolemMap (b.args j0) ∈ bound; cases hbi : b.args j0 with
          | inl c => rw [Trigger.skolemMap_inl]; exact Or.inr (Set.mem_biUnion hρ
              (Set.mem_biUnion hb (Set.mem_iUnion.mpr ⟨j0, ⟨c, hbi, rfl⟩⟩)))
          | inr v =>
            rcases v with j | z
            · rw [Trigger.skolemMap_fr]; exact ih (h.valF j).2
            · exact Fin.elim0 (finCongr (hR ρ hρ) z)
        · exact Fin.elim0 (finCongr (hR ρ hρ) z)
  exact hfin.subset fun _ ht ↦
    (Set.mem_iUnion.mp (skolemChase_domain _ R ▸ ht)).elim fun k hk ↦ hsub k hk
end SkolemChase

/-! ### 5. Concrete Non-Vacuity Witnesses -/
section Witnesses
/-- Seriality existential rule `∀ x, (∃ y, S(x, y))` over `chainSig` with constant type `C`. -/
@[expose, reducible] def chainSerialRule (C : Type v) : ExistentialRule chainSig C where
  bVar := 0; frVar := 1; exVar := 1; body := ∅
  head := {⟨(), ![Sum.inr (Sum.inl 0), Sum.inr (Sum.inr 0)]⟩}
/-- Definitional unfolding of `chainSerialRule`. -/
theorem chainSerialRule_def (C : Type v) : chainSerialRule C =
    { bVar := 0
      frVar := 1
      exVar := 1
      body := ∅
      head := {⟨(), ![Sum.inr (Sum.inl 0), Sum.inr (Sum.inr 0)]⟩} } := by rfl
/-- `chainSerialRule C` is single-headed. -/
theorem chainSerialRule_isSingleHeaded (C : Type v) : (chainSerialRule C).IsSingleHeaded := by
  simp [ExistentialRule.IsSingleHeaded, chainSerialRule]
/-- `chainSerialRule C` is frontier-one. -/
theorem chainSerialRule_isFrontierOne (C : Type v) : (chainSerialRule C).IsFrontierOne := by rfl
/-- `chainSerialRule C` is not datalog. -/
theorem chainSerialRule_not_isDatalog (C : Type v) : ¬ (chainSerialRule C).IsDatalog := by
  simp [ExistentialRule.IsDatalog]
/-- Singleton ruleset `{chainSerialRule C}`. -/
@[expose, reducible] def chainSerialRuleset (C : Type v) : Ruleset chainSig C := {chainSerialRule C}
/-- Definitional unfolding of `chainSerialRuleset`. -/
theorem chainSerialRuleset_def (C : Type v) : chainSerialRuleset C = {chainSerialRule C} := by rfl

/-- Initial trigger applying `chainSerialRule (Fin 2)` to constant `0` in `singletonDatabase`. -/
@[expose] def chainSerialTrigger₀ : Trigger (chainSerialRule (Fin 2))
    (singletonDatabase.toRelInstance (SkolemNull chainSig (Fin 2) Empty)) where
  valB := Fin.elim0
  valF _ := ⟨Sum.inl 0,
    ⟨(⟨(), ![0, 1]⟩ : RelAtom chainSig (Fin 2)).toSum (SkolemNull chainSig (Fin 2) Empty),
      (Database.mem_toRelInstance_facts_iff _ _).mpr ⟨_, Finset.mem_singleton_self _, rfl⟩,
      (0 : Fin 2), rfl⟩⟩
  body_mem _ ha := False.elim (Finset.notMem_empty _ ha)
/-- `chainSerialRule (Fin 2)` is applicable to `singletonDatabase`. -/
theorem chainSerial_isApplicable_singletonDatabase : Trigger.IsApplicable (chainSerialRule (Fin 2))
    (singletonDatabase.toRelInstance (SkolemNull chainSig (Fin 2) Empty)) :=
  ⟨chainSerialTrigger₀⟩

/-- Infinite sequence of terms `t₀ = 0`, `t_{n+1} = skolem (chainSerialRule (Fin 2)) ![t_n] 0`. -/
@[expose] def chainChaseElem : ℕ → Fin 2 ⊕ SkolemNull chainSig (Fin 2) Empty
  | 0 => Sum.inl 0
  | n + 1 =>
    Sum.inr (SkolemNull.skolem (chainSerialRule (Fin 2)) (fun _ ↦ chainChaseElem n) (0 : Fin 1))
/-- Base value `chainChaseElem 0 = Sum.inl 0`. -/
@[simp] theorem chainChaseElem_zero : chainChaseElem 0 = Sum.inl 0 := by rfl
/-- Step equation `chainChaseElem (n + 1)`. -/
@[simp] theorem chainChaseElem_succ (n : ℕ) : chainChaseElem (n + 1) = Sum.inr
    (SkolemNull.skolem (chainSerialRule (Fin 2)) (fun _ ↦ chainChaseElem n) (0 : Fin 1)) := by rfl
/-- Depth of `chainChaseElem n` equals `n`. -/
theorem chainChaseElem_termDepth (n : ℕ) : SkolemNull.termDepth (chainChaseElem n) = n := by
  induction n with | zero => rfl | succ n ih =>
    simp only [chainChaseElem_succ, SkolemNull.termDepth_inr, SkolemNull.depth_skolem, ih]
    rw [Finset.sup_const (Finset.univ_nonempty (α := Fin 1)) n]; omega
/-- `chainChaseElem` is injective. -/
theorem chainChaseElem_injective : Function.Injective chainChaseElem := fun _ _ h ↦ by
  have := congrArg SkolemNull.termDepth h; simpa [chainChaseElem_termDepth] using this

private theorem chainChaseElem_mem_chaseIter (n : ℕ) : chainChaseElem n ∈ (chaseIter
    (singletonDatabase.toRelInstance (SkolemNull chainSig (Fin 2) Empty))
    (chainSerialRuleset (Fin 2)) n).domain := by
  induction n with | zero => exact (chainSerialTrigger₀.valF (0 : Fin 1)).2 | succ k ih =>
    rw [chaseIter_succ, chaseStep_domain]
    exact Or.inr ⟨chainSerialRule (Fin 2), Finset.mem_singleton_self _, ⟨Fin.elim0,
      fun _ ↦ ⟨chainChaseElem k, ih⟩, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩,
      by rw [Trigger.apply_domain]; exact Or.inr ⟨(0 : Fin 1), rfl⟩⟩

/-- Every `chainChaseElem n` belongs to `(skolemChaseKB singletonDatabase _).domain`. -/
theorem chainChaseElem_mem_domain (n : ℕ) :
    chainChaseElem n ∈ (skolemChaseKB singletonDatabase (chainSerialRuleset (Fin 2))).domain :=
  (chaseIter_subset_skolemChase _ _ n).2 (chainChaseElem_mem_chaseIter n)
/-- Every chain edge `S(t_n, t_{n+1})` lies in `skolemChaseKB singletonDatabase _`. -/
theorem chainChase_fact_mem (n : ℕ) :
    (⟨(), ![chainChaseElem n, chainChaseElem (n + 1)]⟩ :
        RelAtom chainSig (Fin 2 ⊕ SkolemNull chainSig (Fin 2) Empty)) ∈
      (skolemChaseKB singletonDatabase (chainSerialRuleset (Fin 2))).facts := by
  refine (chaseIter_subset_skolemChase _ _ (n + 1)).1 ?_; rw [chaseIter_succ, chaseStep_facts]
  refine Or.inr ⟨chainSerialRule (Fin 2), Finset.mem_singleton_self _,
    ⟨Fin.elim0, fun _ ↦ ⟨chainChaseElem n, chainChaseElem_mem_chaseIter n⟩,
      fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩,
    ⟨(), ![Sum.inr (Sum.inl (0 : Fin 1)), Sum.inr (Sum.inr (0 : Fin 1))]⟩,
    Finset.mem_singleton_self _, ?_⟩
  rw [RelAtom.map_def]; exact RelAtom.ext rfl (heq_of_eq (funext fun i ↦ by fin_cases i <;> rfl))

/-- `skolemChaseKB singletonDatabase (chainSerialRuleset (Fin 2))` models the knowledge base. -/
theorem skolemChaseKB_chainSerial_models_kb :
    (KnowledgeBase.mk singletonDatabase (chainSerialRuleset (Fin 2))).Models
      (skolemChaseKB singletonDatabase (chainSerialRuleset (Fin 2))) := skolemChase_models_kb _ _
/-- `skolemChaseKB singletonDatabase (chainSerialRuleset (Fin 2))` is countable. -/
theorem skolemChaseKB_chainSerial_isCountable :
    (skolemChaseKB singletonDatabase (chainSerialRuleset (Fin 2))).IsCountable :=
  skolemChaseKB_isCountable _ _
/-- `skolemChaseKB singletonDatabase (chainSerialRuleset (Fin 2))` is infinite. -/
theorem skolemChaseKB_chainSerial_not_isFinite :
    ¬ (skolemChaseKB singletonDatabase (chainSerialRuleset (Fin 2))).IsFinite := fun hfin ↦
  (Set.infinite_range_of_injective chainChaseElem_injective)
    (hfin.2.subset (by rintro _ ⟨n, rfl⟩; exact chainChaseElem_mem_domain n))

private noncomputable def chainSkolemRank : SkolemNull chainSig (Fin 2) Empty → ℕ :=
  SkolemNull.rec (motive_1 := fun _ ↦ ℕ) (motive_2 := fun _ ↦ ℕ)
    (fun e ↦ Empty.elim e) (fun _ _ _ ih ↦ 2 + Finset.univ.sup ih) (fun c ↦ c.val) (fun _ d ↦ d)
private noncomputable def chainRank : Fin 2 ⊕ SkolemNull chainSig (Fin 2) Empty → ℕ
  | .inl c => c.val | .inr s => chainSkolemRank s
private theorem chainRank_lt_skolem (ρ : ExistentialRule chainSig (Fin 2))
    (fv : Fin ρ.frVar → Fin 2 ⊕ SkolemNull chainSig (Fin 2) Empty) (z : Fin ρ.exVar)
    (j : Fin ρ.frVar) : chainRank (fv j) < chainRank (Sum.inr (SkolemNull.skolem ρ fv z)) := by
  have hsk : chainSkolemRank (SkolemNull.skolem ρ fv z) =
      2 + Finset.univ.sup (fun i ↦ chainRank (fv i)) := by
    change 2 + Finset.univ.sup (fun i ↦ _) = _
    congr 1; exact Finset.sup_congr rfl fun i _ ↦ by cases fv i <;> rfl
  change chainRank (fv j) < chainSkolemRank (SkolemNull.skolem ρ fv z); rw [hsk]
  have := Finset.le_sup (f := fun i ↦ chainRank (fv i)) (Finset.mem_univ j); omega

/-- `chainSerialRuleset (Fin 2)` is not a finite-expansion set (`IsFES`). -/
theorem chainSerialRuleset_not_isFES : ¬ IsFES (chainSerialRuleset (Fin 2)) := by
  classical
  rw [isFES_iff]; push Not; refine ⟨singletonDatabase, fun I hU hfin ↦ ?_⟩
  let J := skolemChaseKB singletonDatabase (chainSerialRuleset (Fin 2))
  obtain ⟨g⟩ := hU.hom_of_models (skolemChase_models_kb _ _)
  have hrank_J : ∀ {a : RelAtom chainSig (Fin 2 ⊕ SkolemNull chainSig (Fin 2) Empty)},
      a ∈ J.facts → chainRank (a.args (Fin.cast (chainSig_arity a.pred).symm 0)) <
        chainRank (a.args (Fin.cast (chainSig_arity a.pred).symm 1)) := fun {a} ha ↦ by
    rcases Set.mem_iUnion.mp (skolemChase_facts _ _ ▸ ha) with ⟨k, hk⟩
    induction k with
    | zero =>
      change a ∈ (singletonDatabase.toRelInstance _).facts at hk
      rw [Database.mem_toRelInstance_facts_iff] at hk; rcases hk with ⟨d, hd, rfl⟩
      rcases Finset.mem_singleton.mp (show d ∈ ({⟨(), ![0, 1]⟩} : Finset _) from hd) with rfl
      decide
    | succ k ih =>
      rw [chaseIter_succ, chaseStep_facts] at hk; rcases hk with hak | ⟨ρ, hρ, h, haH⟩
      · exact ih hak
      · rw [chainSerialRuleset_def, Finset.mem_singleton] at hρ; subst hρ
        rw [Trigger.mem_headFacts_iff] at haH; rcases haH with ⟨b, hb, rfl⟩
        rw [Finset.mem_singleton.mp hb, RelAtom.map_args, Trigger.skolemMap_def]
        simpa using chainRank_lt_skolem (chainSerialRule (Fin 2)) (fun j ↦ (h.valF j).1) 0 0
  have hx0 : Sum.inl (0 : Fin 2) ∈ I.domain :=
    I.mem_domain_of_mem_facts ((singletonDatabase.toRelInstance_subset_iff).mp hU.1.1
      ⟨(), ![0, 1]⟩ (Finset.mem_singleton_self _)) (Fin.cast (chainSig_arity _).symm 0)
  have hnext_ex : ∀ x : I.domain, ∃ y : I.domain,
      (⟨(), ![x.1, y.1]⟩ : RelAtom chainSig _) ∈ I.facts := fun x ↦ by
    obtain ⟨valE, hva⟩ := (ExistentialRule.modelsRule_iff.mp
      (hU.1.2 (chainSerialRule (Fin 2)) (Finset.mem_singleton_self _)))
      ⟨Fin.elim0, fun _ ↦ x, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    refine ⟨valE (0 : Fin 1), ?_⟩; convert hva _ (Finset.mem_singleton_self _) using 1
    rw [RelAtom.map_def]; exact RelAtom.ext rfl (heq_of_eq (funext fun i ↦ by fin_cases i <;> rfl))
  let seq : ℕ → I.domain := Nat.rec ⟨Sum.inl 0, hx0⟩ (fun _ x ↦ Classical.choose (hnext_ex x))
  have hmono : StrictMono (fun n ↦ chainRank (g (seq n)).1) := strictMono_nat_of_lt_succ
    fun n ↦ hrank_J (g.map_fact (Classical.choose_spec (hnext_ex (seq n))))
  have hinj : Function.Injective seq := fun m n hmn ↦
    hmono.injective (congrArg (fun x ↦ chainRank (g x).1) hmn)
  have : Finite I.domain := hfin.to_subtype
  exact (Set.infinite_range_of_injective hinj) (Set.finite_univ.subset (Set.subset_univ _))

end Witnesses
end RelModelTheory
