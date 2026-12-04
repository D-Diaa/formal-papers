/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.ModelTheory.Quotients
public import PaperLib.Logic.TeamSemantics.InquisitiveSyntax

/-!
# Semantics of Inquisitive First-Order Logic

First-order information models, world-local structures and quotients, id-models, signature reducts,
world restrictions, term evaluation, support semantics, downward persistence, semantic entailment
and validity, deduction and import-export laws, and non-vacuity and separation witnesses for
inquisitive first-order logic ($\mathsf{InqBQ}$).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `FirstOrder.Inquisitive.InfoStructure`: first-order information models over a world set `W` and
  individual domain `D` with congruent world-local prestructures and world-invariant rigid function
  symbols.
* `FirstOrder.Inquisitive.InfoStructure.worldStruct`,
  `FirstOrder.Inquisitive.InfoStructure.worldPrestructure`,
  `FirstOrder.Inquisitive.InfoStructure.worldQuotient`,
  `FirstOrder.Inquisitive.InfoStructure.worldQuotientStruct`: world-local first-order structures
  and quotient structures `D / ~_w`.
* `FirstOrder.Inquisitive.InfoStructure.IsIdModel`,
  `FirstOrder.Inquisitive.InfoStructure.worldQuotientEquivOfIsIdModel`: id-models (where local
  identity coincides with equality) and the canonical quotient isomorphism `M_w / ~_w ≃ M_w`.
* `FirstOrder.Inquisitive.InfoStructure.reduct`,
  `FirstOrder.Inquisitive.InfoStructure.restrictWorld`,
  `FirstOrder.Inquisitive.InfoStructure.ofStructure`: signature reducts, world restrictions, and
  single-world embeddings of classical structures.
* `FirstOrder.Inquisitive.InfoStructure.evalTerm`,
  `FirstOrder.Inquisitive.InfoStructure.Supports`,
  `FirstOrder.Inquisitive.InfoStructure.SupportsFormula`,
  `FirstOrder.Inquisitive.InfoStructure.SupportsSentence`,
  `FirstOrder.Inquisitive.InfoStructure.SupportsModel`,
  `FirstOrder.Inquisitive.InfoStructure.SupportsWorld`: world-local term evaluation and inquisitive
  support semantics.
* `FirstOrder.Inquisitive.Entails`, `FirstOrder.Inquisitive.Valid`,
  `FirstOrder.Inquisitive.SentenceValid`, `FirstOrder.Inquisitive.FormulaEquiv`,
  `FirstOrder.Inquisitive.IdEntails`, `FirstOrder.Inquisitive.IdValid`,
  `FirstOrder.Inquisitive.IdSentenceValid`, `FirstOrder.Inquisitive.IdFormulaEquiv`: general and
  id-model semantic entailment, validity, and equivalence.

## Main results

* `FirstOrder.Inquisitive.InfoStructure.Supports.mono`, `FirstOrder.Inquisitive.supports_empty`:
  downward persistence and the empty-state property of support semantics.
* `FirstOrder.Inquisitive.supports_neg`, `FirstOrder.Inquisitive.supports_or`,
  `FirstOrder.Inquisitive.supports_ex`, `FirstOrder.Inquisitive.supports_neq`,
  `FirstOrder.Inquisitive.supports_qmark`, `FirstOrder.Inquisitive.supports_iff`,
  `FirstOrder.Inquisitive.supports_alls`, `FirstOrder.Inquisitive.supports_exsI`,
  `FirstOrder.Inquisitive.supports_foldr_and`: support clauses for derived connectives and
  quantifier closures.
* `FirstOrder.Inquisitive.supports_relabel`, `FirstOrder.Inquisitive.supports_castLE`,
  `FirstOrder.Inquisitive.supports_mapLHom_reduct`,
  `FirstOrder.Inquisitive.supports_restrictWorld_iff`: invariance of support under structural
  translations, signature reducts, and world restrictions.
* `FirstOrder.Inquisitive.entails_insert_iff_entails_imp`,
  `FirstOrder.Inquisitive.idEntails_insert_iff_idEntails_imp`,
  `FirstOrder.Inquisitive.imp_imp_equiv_and_imp`,
  `FirstOrder.Inquisitive.valid_imp_imp_iff_valid_and_imp`: deduction theorems and import-export
  laws.
* `FirstOrder.Inquisitive.not_sentenceValid_falsum`,
  `FirstOrder.Inquisitive.exists_nonIdModel_not_supportsModel_rigiditySentence`,
  `FirstOrder.Inquisitive.not_sentenceValid_rigiditySentence`: non-vacuity and separation between
  general information models and id-models.

## References

* I. Ciardelli and F. Roelofsen, *Inquisitive logic*, J. Philos. Log. (2011),
  `doi:10.1007/s10992-010-9142-6`, `Zbl 1214.03019`.
* G. Grilletti and I. Ciardelli, *Games and cardinalities in inquisitive first-order logic*,
  Rev. Symb. Log. (2021), `doi:10.1017/s1755020321000198`.
* I. Ciardelli and G. Grilletti, *Coherence in inquisitive first-order logic*,
  Ann. Pure Appl. Logic (2022), `doi:10.1016/j.apal.2022.103155`.
-/

public section

namespace FirstOrder.Inquisitive

open FirstOrder

universe u v u' v' w d

/-! ### 1. First-Order Information Models -/

/-- A first-order information model `M = (W, D, I, ~)` over world universe `W` and individual
domain `D` for an inquisitive signature `S`, packaging a `FirstOrder.Language.Prestructure` at
each world together with world-invariance for rigid function symbols. -/
structure InfoStructure (S : Signature.{u, v}) (W : Type w) (D : Type d) :
    Type (max u v w d) where
  /-- Local equivalence relation interpreting identity at each world. -/
  equiv : W → Setoid D
  /-- World-local first-order prestructure on `D` congruent with respect to `equiv w`. -/
  prestructure : ∀ w : W, S.toLanguage.Prestructure (equiv w)
  /-- Rigid function symbols have world-independent interpretations. -/
  rigid_fun : ∀ {n : ℕ} (f : S.toLanguage.Functions n), S.isRigid f = true →
    ∀ w₁ w₂ : W, (prestructure w₁).toStructure.funMap f = (prestructure w₂).toStructure.funMap f

namespace InfoStructure

section ModelStructure

variable {S : Signature.{u, v}} {S₁ : Signature.{u, v}} {S₂ : Signature.{u', v'}}
variable {W : Type w} {D : Type d}

/-- Interpretation of relation symbols at world `w`. -/
abbrev interpRel (M : InfoStructure S W D) (w : W) {n : ℕ}
    (R : S.toLanguage.Relations n) (xs : Fin n → D) : Prop :=
  (M.prestructure w).toStructure.RelMap R xs

/-- Interpretation of function symbols at world `w`. -/
abbrev interpFun (M : InfoStructure S W D) (w : W) {n : ℕ}
    (f : S.toLanguage.Functions n) (xs : Fin n → D) : D :=
  (M.prestructure w).toStructure.funMap f xs

/-- Congruence of relation interpretations with respect to `M.equiv w`. -/
theorem congr_rel (M : InfoStructure S W D) (w : W) {n : ℕ} (R : S.toLanguage.Relations n)
    (xs ys : Fin n → D) (h : ∀ i, (M.equiv w).r (xs i) (ys i)) :
    M.interpRel w R xs ↔ M.interpRel w R ys :=
  Iff.of_eq (@FirstOrder.Language.Prestructure.rel_equiv S.toLanguage D (M.equiv w)
    (M.prestructure w) n R xs ys h)

/-- Congruence of function interpretations with respect to `M.equiv w`. -/
theorem congr_fun (M : InfoStructure S W D) (w : W) {n : ℕ} (f : S.toLanguage.Functions n)
    (xs ys : Fin n → D) (h : ∀ i, (M.equiv w).r (xs i) (ys i)) :
    (M.equiv w).r (M.interpFun w f xs) (M.interpFun w f ys) :=
  @FirstOrder.Language.Prestructure.fun_equiv S.toLanguage D (M.equiv w)
    (M.prestructure w) n f xs ys h

/-- The first-order `S.toLanguage`-structure on `D` induced at world `w`. -/
@[expose, instance_reducible]
def worldStruct (M : InfoStructure S W D) (w : W) : S.toLanguage.Structure D :=
  (M.prestructure w).toStructure

theorem worldStruct_def (M : InfoStructure S W D) (w : W) :
    M.worldStruct w = (M.prestructure w).toStructure := rfl

@[simp] theorem worldStruct_funMap (M : InfoStructure S W D) (w : W) {n : ℕ}
    (f : S.toLanguage.Functions n) (xs : Fin n → D) :
    @FirstOrder.Language.Structure.funMap S.toLanguage D (M.worldStruct w) n f xs =
      M.interpFun w f xs := rfl

@[simp] theorem worldStruct_relMap (M : InfoStructure S W D) (w : W) {n : ℕ}
    (R : S.toLanguage.Relations n) (xs : Fin n → D) :
    @FirstOrder.Language.Structure.RelMap S.toLanguage D (M.worldStruct w) n R xs =
      M.interpRel w R xs := rfl

/-- The first-order prestructure on `D` relative to `M.equiv w`. -/
@[expose, instance_reducible]
def worldPrestructure (M : InfoStructure S W D) (w : W) :
    S.toLanguage.Prestructure (M.equiv w) :=
  M.prestructure w

theorem worldPrestructure_def (M : InfoStructure S W D) (w : W) :
    M.worldPrestructure w = M.prestructure w := rfl

/-- The quotient domain `D / ~_w` at world `w`. -/
@[expose, reducible]
def worldQuotient (M : InfoStructure S W D) (w : W) : Type d := Quotient (M.equiv w)

theorem worldQuotient_def (M : InfoStructure S W D) (w : W) :
    M.worldQuotient w = Quotient (M.equiv w) := rfl

instance instNonemptyWorldQuotient [Nonempty D] (M : InfoStructure S W D) (w : W) :
    Nonempty (M.worldQuotient w) := ⟨Quotient.mk (M.equiv w) (Classical.arbitrary D)⟩

/-- The induced quotient first-order structure on `M.worldQuotient w`. -/
@[expose, instance_reducible]
def worldQuotientStruct (M : InfoStructure S W D) (w : W) :
    S.toLanguage.Structure (M.worldQuotient w) :=
  @FirstOrder.Language.quotientStructure S.toLanguage D (M.equiv w) (M.worldPrestructure w)

theorem worldQuotientStruct_def (M : InfoStructure S W D) (w : W) :
    M.worldQuotientStruct w = @FirstOrder.Language.quotientStructure S.toLanguage D
      (M.equiv w) (M.worldPrestructure w) := rfl

@[simp] theorem worldQuotientStruct_relMap_mk (M : InfoStructure S W D) (w : W)
    {n : ℕ} (R : S.toLanguage.Relations n) (xs : Fin n → D) :
    @FirstOrder.Language.Structure.RelMap S.toLanguage (M.worldQuotient w)
        (M.worldQuotientStruct w) n R (fun i ↦ Quotient.mk (M.equiv w) (xs i)) ↔
      M.interpRel w R xs := by
  let := M.worldPrestructure w; exact FirstOrder.Language.relMap_quotient_mk' (M.equiv w) R xs

@[simp] theorem worldQuotientStruct_funMap_mk (M : InfoStructure S W D) (w : W)
    {n : ℕ} (f : S.toLanguage.Functions n) (xs : Fin n → D) :
    @FirstOrder.Language.Structure.funMap S.toLanguage (M.worldQuotient w)
        (M.worldQuotientStruct w) n f (fun i ↦ Quotient.mk (M.equiv w) (xs i)) =
      Quotient.mk (M.equiv w) (M.interpFun w f xs) := by
  let := M.worldPrestructure w; exact FirstOrder.Language.funMap_quotient_mk' (M.equiv w) f xs

/-- Predicate characterizing id-models, where equality is interpreted as true identity. -/
@[expose]
def IsIdModel (M : InfoStructure S W D) : Prop :=
  ∀ w (d₁ d₂ : D), (M.equiv w).r d₁ d₂ ↔ d₁ = d₂

theorem isIdModel_def (M : InfoStructure S W D) :
    M.IsIdModel ↔ ∀ w (d₁ d₂ : D), (M.equiv w).r d₁ d₂ ↔ d₁ = d₂ := Iff.rfl

/-- An information model is an id-model iff local identity implies true equality at every world. -/
theorem isIdModel_iff (M : InfoStructure S W D) :
    M.IsIdModel ↔ ∀ w (d₁ d₂ : D), (M.equiv w).r d₁ d₂ → d₁ = d₂ :=
  ⟨fun h w d₁ d₂ hr ↦ (h w d₁ d₂).mp hr,
    fun h w d₁ d₂ ↦ ⟨h w d₁ d₂, fun heq ↦ heq ▸ (M.equiv w).iseqv.refl d₁⟩⟩

/-- Construct `M.IsIdModel` from the implication `(M.equiv w).r d₁ d₂ → d₁ = d₂`. -/
theorem IsIdModel.of_eq {M : InfoStructure S W D}
    (h : ∀ w (d₁ d₂ : D), (M.equiv w).r d₁ d₂ → d₁ = d₂) : M.IsIdModel :=
  (isIdModel_iff M).mpr h

/-- In an id-model, local identity at world `w` coincides with equality. -/
theorem IsIdModel.r_iff {M : InfoStructure S W D} (h : M.IsIdModel)
    {w : W} {d₁ d₂ : D} : (M.equiv w).r d₁ d₂ ↔ d₁ = d₂ := h w d₁ d₂

/-- Explicit first-order structure isomorphism between `M.worldQuotient w` and `M.worldStruct w`
when `M` is an id-model. -/
@[expose]
def worldQuotientEquivOfIsIdModel (M : InfoStructure S W D) (hId : M.IsIdModel) (w : W) :
    @FirstOrder.Language.Equiv S.toLanguage (M.worldQuotient w) D
      (M.worldQuotientStruct w) (M.worldStruct w) :=
  @FirstOrder.Language.Equiv.mk S.toLanguage (M.worldQuotient w) D
    (M.worldQuotientStruct w) (M.worldStruct w)
    { toFun := @Quotient.lift D D (M.equiv w) id fun _ _ hr ↦ (hId w _ _).mp hr
      invFun := Quotient.mk (M.equiv w)
      left_inv := @Quotient.ind D (M.equiv w) _ fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    (fun {_} f x ↦ by
      have hx : x = fun i ↦ Quotient.mk (M.equiv w) (@Quotient.lift D D
          (M.equiv w) id (fun _ _ hr ↦ (hId w _ _).mp hr) (x i)) :=
        funext fun i ↦ by obtain ⟨d⟩ := x i; rfl
      conv_lhs => rw [hx, worldQuotientStruct_funMap_mk]
      rfl)
    (fun {_} R x ↦ by
      have hx : x = fun i ↦ Quotient.mk (M.equiv w) (@Quotient.lift D D
          (M.equiv w) id (fun _ _ hr ↦ (hId w _ _).mp hr) (x i)) :=
        funext fun i ↦ by obtain ⟨d⟩ := x i; rfl
      conv_rhs => rw [hx, worldQuotientStruct_relMap_mk]
      rfl)

@[simp] theorem worldQuotientEquivOfIsIdModel_apply_mk (M : InfoStructure S W D)
    (hId : M.IsIdModel) (w : W) (x : D) :
    M.worldQuotientEquivOfIsIdModel hId w (Quotient.mk (M.equiv w) x) = x := rfl

@[simp] theorem worldQuotientEquivOfIsIdModel_symm_apply (M : InfoStructure S W D)
    (hId : M.IsIdModel) (w : W) (x : D) :
    @FirstOrder.Language.Equiv.symm S.toLanguage (M.worldQuotient w) D
      (M.worldQuotientStruct w) (M.worldStruct w)
      (M.worldQuotientEquivOfIsIdModel hId w) x = Quotient.mk (M.equiv w) x := rfl

/-- Reduct of an information model along a rigidity-preserving signature morphism. -/
@[expose, reducible]
def reduct (M : InfoStructure S₂ W D) (σ : SigHom S₁ S₂) : InfoStructure S₁ W D where
  equiv := M.equiv
  prestructure w :=
    { toStructure :=
        { funMap := fun f xs ↦ M.interpFun w (σ.toLHom.onFunction f) xs
          RelMap := fun R xs ↦ M.interpRel w (σ.toLHom.onRelation R) xs }
      fun_equiv := fun {_ f} x y h ↦ M.congr_fun w (σ.toLHom.onFunction f) x y h
      rel_equiv := fun {_ R} x y h ↦ propext (M.congr_rel w (σ.toLHom.onRelation R) x y h) }
  rigid_fun {_} f hf w₁ w₂ := M.rigid_fun (σ.toLHom.onFunction f) (σ.map_rigid f hf) w₁ w₂

theorem reduct_def (M : InfoStructure S₂ W D) (σ : SigHom S₁ S₂) : M.reduct σ =
    { equiv := M.equiv
      prestructure := fun w ↦
        { toStructure :=
            { funMap := fun f xs ↦ M.interpFun w (σ.toLHom.onFunction f) xs
              RelMap := fun R xs ↦ M.interpRel w (σ.toLHom.onRelation R) xs }
          fun_equiv := fun {_ f} x y h ↦ M.congr_fun w (σ.toLHom.onFunction f) x y h
          rel_equiv := fun {_ R} x y h ↦ propext (M.congr_rel w (σ.toLHom.onRelation R) x y h) }
      rigid_fun := fun {_} f hf w₁ w₂ ↦
        M.rigid_fun (σ.toLHom.onFunction f) (σ.map_rigid f hf) w₁ w₂ } := rfl

/-- Taking a signature reduct preserves and reflects the id-model property. -/
@[simp] theorem isIdModel_reduct (M : InfoStructure S₂ W D) (σ : SigHom S₁ S₂) :
    (M.reduct σ).IsIdModel ↔ M.IsIdModel := Iff.rfl

@[simp] theorem reduct_interpRel (M : InfoStructure S₂ W D) (σ : SigHom S₁ S₂)
    (w : W) {n : ℕ} (R : S₁.toLanguage.Relations n) (xs : Fin n → D) :
    (M.reduct σ).interpRel w R xs = M.interpRel w (σ.toLHom.onRelation R) xs := rfl

@[simp] theorem reduct_interpFun (M : InfoStructure S₂ W D) (σ : SigHom S₁ S₂)
    (w : W) {n : ℕ} (f : S₁.toLanguage.Functions n) (xs : Fin n → D) :
    (M.reduct σ).interpFun w f xs = M.interpFun w (σ.toLHom.onFunction f) xs := rfl

@[simp] theorem reduct_equiv (M : InfoStructure S₂ W D) (σ : SigHom S₁ S₂) (w : W) :
    (M.reduct σ).equiv w = M.equiv w := rfl

/-- Restriction of an information model to a subset of worlds `W'`. -/
@[expose, reducible]
def restrictWorld (M : InfoStructure S W D) (W' : Set W) : InfoStructure S W' D where
  equiv w := M.equiv w.1
  prestructure w := M.prestructure w.1
  rigid_fun {_} f hf w₁ w₂ := M.rigid_fun f hf w₁.1 w₂.1

theorem restrictWorld_def (M : InfoStructure S W D) (W' : Set W) :
    M.restrictWorld W' =
      { equiv := fun w ↦ M.equiv w.1
        prestructure := fun w ↦ M.prestructure w.1
        rigid_fun := fun {_} f hf w₁ w₂ ↦ M.rigid_fun f hf w₁.1 w₂.1 } := rfl

/-- Restricting an id-model to a subset of worlds yields an id-model. -/
theorem isIdModel_restrictWorld (M : InfoStructure S W D) (W' : Set W)
    (hM : M.IsIdModel) : (M.restrictWorld W').IsIdModel := fun w ↦ hM w.1

@[simp] theorem restrictWorld_interpRel (M : InfoStructure S W D) (W' : Set W)
    (w : W') {n : ℕ} (R : S.toLanguage.Relations n) (xs : Fin n → D) :
    (M.restrictWorld W').interpRel w R xs = M.interpRel w.1 R xs := rfl

@[simp] theorem restrictWorld_interpFun (M : InfoStructure S W D) (W' : Set W)
    (w : W') {n : ℕ} (f : S.toLanguage.Functions n) (xs : Fin n → D) :
    (M.restrictWorld W').interpFun w f xs = M.interpFun w.1 f xs := rfl

@[simp] theorem restrictWorld_equiv (M : InfoStructure S W D) (W' : Set W)
    (w : W') : (M.restrictWorld W').equiv w = M.equiv w.1 := rfl

/-- Canonical single-world id-model built from a standard first-order `S.toLanguage`-structure. -/
@[expose, reducible]
def ofStructure (S : Signature.{u, v}) (D : Type d)
    [S.toLanguage.Structure D] : InfoStructure S (ULift.{w} PUnit) D where
  equiv _ := ⟨(· = ·), eq_equivalence⟩
  prestructure _ :=
    { toStructure := inferInstance
      fun_equiv := fun {_ _} _ _ h ↦ by have hxy := funext h; rw [hxy]
      rel_equiv := fun {_ _} _ _ h ↦ by have hxy := funext h; rw [hxy] }
  rigid_fun {_} _ _ _ _ := rfl

theorem ofStructure_def (S : Signature.{u, v}) (D : Type d)
    [S.toLanguage.Structure D] : ofStructure.{u, v, w, d} S D =
      { equiv := fun _ ↦ ⟨(· = ·), eq_equivalence⟩
        prestructure := fun _ ↦
          { toStructure := inferInstance
            fun_equiv := fun {_ _} _ _ h ↦ by have hxy := funext h; rw [hxy]
            rel_equiv := fun {_ _} _ _ h ↦ by have hxy := funext h; rw [hxy] }
        rigid_fun := fun {_} _ _ _ _ ↦ rfl } := rfl

/-- Every single-world information model induced by a classical structure is an id-model. -/
theorem ofStructure_isIdModel (S : Signature.{u, v}) (D : Type d)
    [S.toLanguage.Structure D] : (ofStructure.{u, v, w, d} S D).IsIdModel := fun _ _ _ ↦ Iff.rfl

end ModelStructure

/-! ### 2. Term Evaluation, Support Semantics, and Persistence -/

section Semantics

variable {S : Signature.{u, v}} {S₁ : Signature.{u, v}} {S₂ : Signature.{u', v'}}
variable {W : Type*} {D : Type*}

/-- Evaluates a term `t` in `M` at world `w` under free-variable assignment `g` and bound-variable
assignment `xs`. -/
@[expose]
def evalTerm (M : InfoStructure S W D) (w : W) {α : Type u'} {n : ℕ}
    (g : α → D) (xs : Fin n → D) (t : S.toLanguage.Term (α ⊕ Fin n)) : D :=
  @FirstOrder.Language.Term.realize S.toLanguage D (M.worldStruct w)
    (α ⊕ Fin n) (Sum.elim g xs) t

theorem evalTerm_def (M : InfoStructure S W D) (w : W) {α : Type u'} {n : ℕ}
    (g : α → D) (xs : Fin n → D) (t : S.toLanguage.Term (α ⊕ Fin n)) :
    M.evalTerm w g xs t = @FirstOrder.Language.Term.realize S.toLanguage D
      (M.worldStruct w) (α ⊕ Fin n) (Sum.elim g xs) t := rfl

@[simp] theorem evalTerm_var (M : InfoStructure S W D) (w : W) {α : Type u'} {n : ℕ}
    (g : α → D) (xs : Fin n → D) (x : α ⊕ Fin n) :
    M.evalTerm w g xs (FirstOrder.Language.Term.var x) = Sum.elim g xs x := rfl

@[simp] theorem evalTerm_func (M : InfoStructure S W D) (w : W) {α : Type u'} {n l : ℕ}
    (g : α → D) (xs : Fin n → D) (f : S.toLanguage.Functions l)
    (ts : Fin l → S.toLanguage.Term (α ⊕ Fin n)) :
    M.evalTerm w g xs (FirstOrder.Language.Term.func f ts) =
      M.interpFun w f fun i ↦ M.evalTerm w g xs (ts i) := rfl

/-- Evaluating a relabeled term composes the free- and bound-variable assignments. -/
@[simp] theorem evalTerm_relabel (M : InfoStructure S W D) (w : W) {α β : Type*} {m n : ℕ}
    (g : β → D) (xs : Fin n → D) (h₁ : α → β) (h₂ : Fin m → Fin n)
    (t : S.toLanguage.Term (α ⊕ Fin m)) :
    M.evalTerm w g xs (t.relabel (Sum.map h₁ h₂)) = M.evalTerm w (g ∘ h₁) (xs ∘ h₂) t := by
  let := M.worldStruct w
  simp only [evalTerm_def, FirstOrder.Language.Term.realize_relabel, Sum.elim_comp_map]

/-- Lifting a term over a fresh bound variable does not change its value under `Fin.snoc`. -/
@[simp] theorem evalTerm_liftTermFresh (M : InfoStructure S W D) (w : W) {α : Type u'} {n : ℕ}
    (g : α → D) (xs : Fin n → D) (d : D) (t : S.toLanguage.Term (α ⊕ Fin n)) :
    M.evalTerm w g (Fin.snoc xs d) (liftTermFresh t) = M.evalTerm w g xs t := by
  rw [liftTermFresh_def, evalTerm_relabel, Function.comp_id]; congr 1; funext i; simp

/-- Term evaluation commutes with translating a term along a signature morphism. -/
@[simp] theorem evalTerm_onTerm (M : InfoStructure S₂ W D) (σ : SigHom S₁ S₂) (w : W)
    {α : Type*} {n : ℕ} (g : α → D) (xs : Fin n → D) (t : S₁.toLanguage.Term (α ⊕ Fin n)) :
    M.evalTerm w g xs (σ.toLHom.onTerm t) = (M.reduct σ).evalTerm w g xs t := by
  induction t with
  | var => rfl
  | func f ts ih =>
    rw [FirstOrder.Language.LHom.onTerm, evalTerm_func, evalTerm_func, reduct_interpFun]
    exact congrArg (M.interpFun w (σ.toLHom.onFunction f)) (funext ih)

/-- Term evaluation in a world restriction agrees with evaluation in the ambient model. -/
@[simp] theorem evalTerm_restrictWorld (M : InfoStructure S W D) (W' : Set W)
    (w : W') {α : Type u'} {n : ℕ} (g : α → D)
    (xs : Fin n → D) (t : S.toLanguage.Term (α ⊕ Fin n)) :
    (M.restrictWorld W').evalTerm w g xs t = M.evalTerm w.1 g xs t := by
  induction t with | var => rfl | func _ _ ih => simp [ih]

/-- Pointwise equal free- and bound-variable assignments yield equal term values. -/
theorem evalTerm_congr_assign (M : InfoStructure S W D) (w : W) {α : Type u'} {n : ℕ}
    {g₁ g₂ : α → D} {xs₁ xs₂ : Fin n → D} (hg : ∀ a, g₁ a = g₂ a)
    (hxs : ∀ i, xs₁ i = xs₂ i) (t : S.toLanguage.Term (α ⊕ Fin n)) :
    M.evalTerm w g₁ xs₁ t = M.evalTerm w g₂ xs₂ t := by
  have h1 := funext hg; have h2 := funext hxs; subst h1 h2; rfl

/-- Pointwise `M.equiv w`-equivalent variable assignments yield `M.equiv w`-equivalent term
values. -/
theorem evalTerm_congr_equiv (M : InfoStructure S W D) (w : W) {α : Type u'} {n : ℕ}
    {g₁ g₂ : α → D} {xs₁ xs₂ : Fin n → D}
    (hg : ∀ a, (M.equiv w).r (g₁ a) (g₂ a)) (hxs : ∀ i, (M.equiv w).r (xs₁ i) (xs₂ i))
    (t : S.toLanguage.Term (α ⊕ Fin n)) :
    (M.equiv w).r (M.evalTerm w g₁ xs₁ t) (M.evalTerm w g₂ xs₂ t) := by
  induction t with
  | var x => cases x with | inl a => exact hg a | inr i => exact hxs i
  | func _ _ ih => exact M.congr_fun w _ _ _ fun i ↦ ih i

/-- Support relation `M, s ⊨_{g, xs} φ` at information state `s` in model `M`. -/
@[expose]
def Supports (M : InfoStructure S W D) (s : Set W) {α : Type u'} :
    ∀ {n : ℕ}, (α → D) → (Fin n → D) → BoundedFormula S α n → Prop
  | _, _, _, .falsum => s = ∅
  | _, g, xs, .equal t₁ t₂ => ∀ w ∈ s, (M.equiv w).r (M.evalTerm w g xs t₁) (M.evalTerm w g xs t₂)
  | _, g, xs, .rel R ts => ∀ w ∈ s, M.interpRel w R fun i ↦ M.evalTerm w g xs (ts i)
  | _, g, xs, .and φ ψ => M.Supports s g xs φ ∧ M.Supports s g xs ψ
  | _, g, xs, .lorI φ ψ => M.Supports s g xs φ ∨ M.Supports s g xs ψ
  | _, g, xs, .imp φ ψ => ∀ t ⊆ s, M.Supports t g xs φ → M.Supports t g xs ψ
  | _, g, xs, .all φ => ∀ d : D, M.Supports s g (Fin.snoc xs d) φ
  | _, g, xs, .exI φ => ∃ d : D, M.Supports s g (Fin.snoc xs d) φ

@[simp, grind =] theorem supports_falsum (M : InfoStructure S W D) (s : Set W) {α : Type u'}
    {n : ℕ} (g : α → D) (xs : Fin n → D) :
    M.Supports s g xs (.falsum : BoundedFormula S α n) ↔ s = ∅ := Iff.rfl

@[simp, grind =] theorem supports_equal (M : InfoStructure S W D) (s : Set W) {α : Type u'}
    {n : ℕ} (g : α → D) (xs : Fin n → D) (t₁ t₂ : S.toLanguage.Term (α ⊕ Fin n)) :
    M.Supports s g xs (BoundedFormula.equal t₁ t₂) ↔
      ∀ w ∈ s, (M.equiv w).r (M.evalTerm w g xs t₁) (M.evalTerm w g xs t₂) := Iff.rfl

@[simp, grind =] theorem supports_rel (M : InfoStructure S W D) (s : Set W) {α : Type u'}
    {n l : ℕ} (g : α → D) (xs : Fin n → D) (R : S.toLanguage.Relations l)
    (ts : Fin l → S.toLanguage.Term (α ⊕ Fin n)) :
    M.Supports s g xs (BoundedFormula.rel R ts) ↔
      ∀ w ∈ s, M.interpRel w R fun i ↦ M.evalTerm w g xs (ts i) := Iff.rfl

@[simp, grind =] theorem supports_and (M : InfoStructure S W D) (s : Set W) {α : Type u'}
    {n : ℕ} (g : α → D) (xs : Fin n → D) (φ ψ : BoundedFormula S α n) :
    M.Supports s g xs (φ.and ψ) ↔ M.Supports s g xs φ ∧ M.Supports s g xs ψ := Iff.rfl

@[simp, grind =] theorem supports_lorI (M : InfoStructure S W D) (s : Set W) {α : Type u'}
    {n : ℕ} (g : α → D) (xs : Fin n → D) (φ ψ : BoundedFormula S α n) :
    M.Supports s g xs (φ.lorI ψ) ↔ M.Supports s g xs φ ∨ M.Supports s g xs ψ := Iff.rfl

@[simp, grind =] theorem supports_imp (M : InfoStructure S W D) (s : Set W) {α : Type u'}
    {n : ℕ} (g : α → D) (xs : Fin n → D) (φ ψ : BoundedFormula S α n) :
    M.Supports s g xs (φ.imp ψ) ↔ ∀ t ⊆ s, M.Supports t g xs φ → M.Supports t g xs ψ := Iff.rfl

@[simp, grind =] theorem supports_all (M : InfoStructure S W D) (s : Set W) {α : Type u'}
    {n : ℕ} (g : α → D) (xs : Fin n → D) (φ : BoundedFormula S α (n + 1)) :
    M.Supports s g xs φ.all ↔ ∀ d : D, M.Supports s g (Fin.snoc xs d) φ := Iff.rfl

@[simp, grind =] theorem supports_exI (M : InfoStructure S W D) (s : Set W) {α : Type u'}
    {n : ℕ} (g : α → D) (xs : Fin n → D) (φ : BoundedFormula S α (n + 1)) :
    M.Supports s g xs φ.exI ↔ ∃ d : D, M.Supports s g (Fin.snoc xs d) φ := Iff.rfl

/-- Support of an open formula `φ : Formula S α` at state `s` under assignment `g`. -/
@[expose]
def SupportsFormula (M : InfoStructure S W D) (s : Set W) {α : Type u'}
    (g : α → D) (φ : Formula S α) : Prop := M.Supports s g finZeroElim φ

theorem supportsFormula_def (M : InfoStructure S W D) (s : Set W) {α : Type u'}
    (g : α → D) (φ : Formula S α) :
    M.SupportsFormula s g φ ↔ M.Supports s g finZeroElim φ := Iff.rfl

/-- Support of a closed sentence `φ : Sentence S` at state `s`. -/
@[expose]
def SupportsSentence (M : InfoStructure S W D) (s : Set W) (φ : Sentence S) : Prop :=
  M.SupportsFormula s Empty.elim φ

theorem supportsSentence_def (M : InfoStructure S W D) (s : Set W) (φ : Sentence S) :
    M.SupportsSentence s φ ↔ M.SupportsFormula s Empty.elim φ := Iff.rfl

/-- Support of a closed sentence `φ` across the full universe `W` of `M` (`M, W ⊨ φ`). -/
@[expose]
def SupportsModel (M : InfoStructure S W D) (φ : Sentence S) : Prop := M.SupportsSentence Set.univ φ

theorem supportsModel_def (M : InfoStructure S W D) (φ : Sentence S) :
    M.SupportsModel φ ↔ M.SupportsSentence Set.univ φ := Iff.rfl

/-- Truth at a world `w` defined as support at the singleton state `{w}` (`M, {w} ⊨ φ`). -/
@[expose]
def SupportsWorld (M : InfoStructure S W D) (w : W) {α : Type u'} {n : ℕ}
    (g : α → D) (xs : Fin n → D) (φ : BoundedFormula S α n) : Prop :=
  M.Supports {w} g xs φ

theorem supportsWorld_def (M : InfoStructure S W D) (w : W) {α : Type u'} {n : ℕ}
    (g : α → D) (xs : Fin n → D) (φ : BoundedFormula S α n) :
    M.SupportsWorld w g xs φ ↔ M.Supports {w} g xs φ := Iff.rfl

/-- Persistence of support under passing to sub-states `t ⊆ s`. -/
theorem Supports.mono {M : InfoStructure S W D} {s t : Set W} (hst : t ⊆ s)
    {α : Type u'} {n : ℕ} {g : α → D} {xs : Fin n → D}
    {φ : BoundedFormula S α n} (hs : M.Supports s g xs φ) : M.Supports t g xs φ := by
  induction φ generalizing t s with
  | falsum => simp only [supports_falsum] at hs ⊢; exact Set.subset_empty_iff.mp (hst.trans hs.le)
  | equal => exact fun w hw ↦ hs w (hst hw)
  | rel => exact fun w hw ↦ hs w (hst hw)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hst hs.1, ih₂ hst hs.2⟩
  | lorI _ _ ih₁ ih₂ => exact hs.elim (fun h ↦ Or.inl (ih₁ hst h)) (fun h ↦ Or.inr (ih₂ hst h))
  | imp _ _ _ _ => exact fun u hut hu ↦ hs u (hut.trans hst) hu
  | all _ ih => exact fun d ↦ ih hst (hs d)
  | exI _ ih => exact let ⟨d, hd⟩ := hs; ⟨d, ih hst hd⟩

end Semantics

end InfoStructure

section SupportLemmas

variable {S : Signature.{u, v}} {S₁ : Signature.{u, v}} {S₂ : Signature.{u', v'}}
variable {W : Type*} {D : Type*}

/-- The empty state supports every bounded formula when `D` is nonempty. -/
@[simp] theorem supports_empty [Nonempty D] (M : InfoStructure S W D) {α : Type u'} {n : ℕ}
    (g : α → D) (xs : Fin n → D) (φ : BoundedFormula S α n) :
    M.Supports ∅ g xs φ := by
  induction φ with
  | falsum => rfl
  | equal | rel => intro _ hw; exact False.elim hw
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ xs, ih₂ xs⟩
  | lorI _ _ ih₁ _ => exact Or.inl (ih₁ xs)
  | imp _ _ _ ih₂ => intro t ht _; rw [Set.subset_empty_iff.mp ht]; exact ih₂ xs
  | all _ ih => exact fun d ↦ ih (Fin.snoc xs d)
  | exI _ ih => obtain ⟨d⟩ := ‹Nonempty D›; exact ⟨d, ih (Fin.snoc xs d)⟩

/-- Support clause for negation `φ.neg`. -/
theorem supports_neg (M : InfoStructure S W D) (s : Set W) {α : Type u'} {n : ℕ}
    (g : α → D) (xs : Fin n → D) (φ : BoundedFormula S α n) :
    M.Supports s g xs φ.neg ↔ ∀ t ⊆ s, M.Supports t g xs φ → t = ∅ := by
  rw [BoundedFormula.neg_def, InfoStructure.supports_imp]; simp only [InfoStructure.supports_falsum]

/-- Every state supports `BoundedFormula.top`. -/
@[simp] theorem supports_top (M : InfoStructure S W D) (s : Set W) {α : Type u'} {n : ℕ}
    (g : α → D) (xs : Fin n → D) :
    M.Supports s g xs (BoundedFormula.top : BoundedFormula S α n) := by
  rw [BoundedFormula.top_def, supports_neg]; exact fun _ _ ht ↦ ht

/-- Support clause for classical disjunction `φ.or ψ`. -/
theorem supports_or (M : InfoStructure S W D) (s : Set W) {α : Type u'} {n : ℕ}
    (g : α → D) (xs : Fin n → D) (φ ψ : BoundedFormula S α n) :
    M.Supports s g xs (φ.or ψ) ↔
      ∀ t ⊆ s, M.Supports t g xs φ.neg → M.Supports t g xs ψ.neg → t = ∅ := by
  rw [BoundedFormula.or_def, supports_neg]; simp only [InfoStructure.supports_and, and_imp]

/-- Support clause for classical existential quantification `φ.ex`. -/
theorem supports_ex (M : InfoStructure S W D) (s : Set W) {α : Type u'} {n : ℕ}
    (g : α → D) (xs : Fin n → D) (φ : BoundedFormula S α (n + 1)) :
    M.Supports s g xs φ.ex ↔
      ∀ t ⊆ s, (∀ d : D, M.Supports t g (Fin.snoc xs d) φ.neg) → t = ∅ := by
  rw [BoundedFormula.ex_def, supports_neg]; simp only [InfoStructure.supports_all]

/-- Support clause for negated identity `BoundedFormula.neq t₁ t₂`. -/
theorem supports_neq (M : InfoStructure S W D) (s : Set W) {α : Type u'} {n : ℕ}
    (g : α → D) (xs : Fin n → D) (t₁ t₂ : S.toLanguage.Term (α ⊕ Fin n)) :
    M.Supports s g xs (BoundedFormula.neq t₁ t₂) ↔
      ∀ w ∈ s, ¬ (M.equiv w).r (M.evalTerm w g xs t₁) (M.evalTerm w g xs t₂) := by
  rw [BoundedFormula.neq_def, supports_neg]
  refine ⟨fun h w hw hr ↦ Set.singleton_ne_empty w
    (h {w} (Set.singleton_subset_iff.mpr hw) fun _ hu ↦ (Set.mem_singleton_iff.mp hu) ▸ hr),
    fun h t ht hsub ↦ Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ h w (ht hw) (hsub w hw)⟩

/-- Support clause for the question operator `φ.qmark`. -/
theorem supports_qmark (M : InfoStructure S W D) (s : Set W) {α : Type u'} {n : ℕ}
    (g : α → D) (xs : Fin n → D) (φ : BoundedFormula S α n) :
    M.Supports s g xs φ.qmark ↔ M.Supports s g xs φ ∨ M.Supports s g xs φ.neg := by
  rw [BoundedFormula.qmark_def, InfoStructure.supports_lorI]

/-- Support clause for inquisitive biconditional `φ.iff ψ`. -/
theorem supports_iff (M : InfoStructure S W D) (s : Set W) {α : Type u'} {n : ℕ}
    (g : α → D) (xs : Fin n → D) (φ ψ : BoundedFormula S α n) :
    M.Supports s g xs (φ.iff ψ) ↔ ∀ t ⊆ s, M.Supports t g xs φ ↔ M.Supports t g xs ψ := by
  rw [BoundedFormula.iff_def, InfoStructure.supports_and, InfoStructure.supports_imp,
    InfoStructure.supports_imp]
  exact ⟨fun ⟨h₁, h₂⟩ t ht ↦ ⟨h₁ t ht, h₂ t ht⟩,
    fun h ↦ ⟨fun t ht ↦ (h t ht).mp, fun t ht ↦ (h t ht).mpr⟩⟩

/-- Support clause for universal closure `φ.alls`. -/
@[simp] theorem supports_alls (M : InfoStructure S W D) (s : Set W) {α : Type u'} {n : ℕ}
    (g : α → D) (φ : BoundedFormula S α n) :
    M.SupportsFormula s g φ.alls ↔ ∀ xs : Fin n → D, M.Supports s g xs φ := by
  induction n with
  | zero =>
    rw [BoundedFormula.alls_zero, InfoStructure.supportsFormula_def]
    exact ⟨fun h xs ↦ Subsingleton.elim finZeroElim xs ▸ h, fun h ↦ h finZeroElim⟩
  | succ n ih =>
    rw [BoundedFormula.alls_succ, ih]; simp only [InfoStructure.supports_all]
    exact ⟨fun h xs ↦ Fin.snoc_init_self xs ▸ h (Fin.init xs) (xs (Fin.last n)),
      fun h xs d ↦ h (Fin.snoc xs d)⟩

/-- Support clause for inquisitive existential closure `φ.exsI`. -/
@[simp] theorem supports_exsI (M : InfoStructure S W D) (s : Set W) {α : Type u'} {n : ℕ}
    (g : α → D) (φ : BoundedFormula S α n) :
    M.SupportsFormula s g φ.exsI ↔ ∃ xs : Fin n → D, M.Supports s g xs φ := by
  induction n with
  | zero =>
    rw [BoundedFormula.exsI_zero, InfoStructure.supportsFormula_def]
    exact ⟨fun h ↦ ⟨finZeroElim, h⟩, fun ⟨xs, h⟩ ↦ Subsingleton.elim xs finZeroElim ▸ h⟩
  | succ n ih =>
    rw [BoundedFormula.exsI_succ, ih]; simp only [InfoStructure.supports_exI]
    refine ⟨fun ⟨xs, d, h⟩ ↦ ⟨Fin.snoc xs d, h⟩, fun ⟨xs, h⟩ ↦ ⟨Fin.init xs, xs (Fin.last n), ?_⟩⟩
    rwa [Fin.snoc_init_self]

/-- Support clause for a finite conjunction folded with `BoundedFormula.and`. -/
@[simp] theorem supports_foldr_and (M : InfoStructure S W D) (s : Set W) {α : Type u'} {n : ℕ}
    (g : α → D) (xs : Fin n → D) (fs : List (BoundedFormula S α n)) :
    M.Supports s g xs (fs.foldr BoundedFormula.and BoundedFormula.top) ↔
      ∀ φ ∈ fs, M.Supports s g xs φ := by
  induction fs with | nil => simp | cons φ fs ih => simp [ih]

/-- Support of a closed sentence is independent of the empty variable assignments. -/
theorem supports_sentence_assign_irrel (M : InfoStructure S W D) (s : Set W)
    (g₁ g₂ : Empty → D) (xs₁ xs₂ : Fin 0 → D) (φ : Sentence S) :
    M.Supports s g₁ xs₁ φ ↔ M.Supports s g₂ xs₂ φ := by
  have hg := Subsingleton.elim g₁ g₂; have hxs := Subsingleton.elim xs₁ xs₂; subst hg hxs; rfl

/-- Support of a relabeled formula composes the free-variable assignment with the relabeling. -/
theorem supports_relabel (M : InfoStructure S W D) (s : Set W) {α β : Type*} {n : ℕ}
    (f : α → β) (g : β → D) (xs : Fin n → D) (φ : BoundedFormula S α n) :
    M.Supports s g xs (φ.relabel f) ↔ M.Supports s (g ∘ f) xs φ := by
  induction φ generalizing s with
  | falsum | equal | rel => simp [Function.comp_id]
  | and _ _ ih₁ ih₂ | lorI _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.relabel_imp, InfoStructure.supports_imp]
    exact forall₂_congr fun t _ ↦ imp_congr (ih₁ t xs) (ih₂ t xs)
  | all _ ih =>
    simp only [BoundedFormula.relabel_all, InfoStructure.supports_all]
    exact forall_congr' fun d ↦ ih s (Fin.snoc xs d)
  | exI _ ih =>
    simp only [BoundedFormula.relabel_exI, InfoStructure.supports_exI]
    exact exists_congr fun d ↦ ih s (Fin.snoc xs d)

/-- Relabeling a closed sentence into any free-variable context preserves support. -/
theorem supports_relabel_empty_elim (M : InfoStructure S W D) (s : Set W) {α : Type u'}
    (g : α → D) (φ : Sentence S) :
    M.SupportsFormula s g (φ.relabel Empty.elim) ↔ M.SupportsSentence s φ := by
  rw [InfoStructure.supportsFormula_def, supports_relabel, InfoStructure.supportsSentence_def,
    InfoStructure.supportsFormula_def]
  exact supports_sentence_assign_irrel M s _ _ _ _ φ

/-- Support is invariant under casting equal bound-variable arities. -/
theorem supports_castLE {m n : ℕ} (h : m = n) {h' : m ≤ n} (M : InfoStructure S W D) (s : Set W)
    {α : Type u'} (g : α → D) (xs : Fin n → D) (φ : BoundedFormula S α m) :
    M.Supports s g xs (φ.castLE h') ↔ M.Supports s g (xs ∘ Fin.cast h) φ := by
  subst h; simp only [BoundedFormula.castLE_rfl, Fin.cast_refl, Function.comp_id]

/-- Support commutes with translating formulas along a signature morphism and taking reducts. -/
theorem supports_mapLHom_reduct (M : InfoStructure S₂ W D) (σ : SigHom S₁ S₂)
    (s : Set W) {α : Type*} {n : ℕ} (g : α → D) (xs : Fin n → D)
    (φ : BoundedFormula S₁ α n) :
    M.Supports s g xs (φ.mapLHom σ.toLHom) ↔ (M.reduct σ).Supports s g xs φ := by
  induction φ generalizing s with
  | falsum | equal | rel => simp
  | and _ _ ih₁ ih₂ | lorI _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.mapLHom_imp, InfoStructure.supports_imp]
    exact forall₂_congr fun t _ ↦ imp_congr (ih₁ t xs) (ih₂ t xs)
  | all _ ih =>
    simp only [BoundedFormula.mapLHom_all, InfoStructure.supports_all]
    exact forall_congr' fun d ↦ ih s (Fin.snoc xs d)
  | exI _ ih =>
    simp only [BoundedFormula.mapLHom_exI, InfoStructure.supports_exI]
    exact exists_congr fun d ↦ ih s (Fin.snoc xs d)

/-- Support in a world restriction `M.restrictWorld W'` agrees with support in `M` on the image
state. -/
theorem supports_restrictWorld_iff (M : InfoStructure S W D) (W' : Set W)
    (s : Set W') {α : Type u'} {n : ℕ}
    (g : α → D) (xs : Fin n → D) (φ : BoundedFormula S α n) :
    (M.restrictWorld W').Supports s g xs φ ↔
      M.Supports ((Subtype.val : W' → W) '' s) g xs φ := by
  induction φ generalizing s with
  | falsum | equal | rel => simp
  | and _ _ ih₁ ih₂ | lorI _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ =>
    simp only [InfoStructure.supports_imp]
    refine ⟨fun h u hu hφ ↦ ?_,
      fun h t ht hφ ↦ (ih₂ t xs).mpr (h _ (Set.image_mono ht) ((ih₁ t xs).mp hφ))⟩
    let t : Set W' := Subtype.val ⁻¹' u
    have ht_sub : t ⊆ s := by
      rintro w hw; rcases hu hw with ⟨w', hw', hww'⟩; exact Subtype.val_injective hww' ▸ hw'
    have himg : Subtype.val '' t = u := Set.image_preimage_eq_of_subset fun x hx ↦
      let ⟨w', _, hw'⟩ := hu hx; hw' ▸ Set.mem_range.mpr ⟨w', rfl⟩
    rw [← himg] at hφ ⊢
    exact (ih₂ t xs).mp (h t ht_sub ((ih₁ t xs).mpr hφ))
  | all _ ih =>
    simp only [InfoStructure.supports_all]; exact forall_congr' fun d ↦ ih s (Fin.snoc xs d)
  | exI _ ih =>
    simp only [InfoStructure.supports_exI]; exact exists_congr fun d ↦ ih s (Fin.snoc xs d)

end SupportLemmas

/-! ### 3. Entailment, Validity, and Equivalence -/

section Logic

/-- Semantic entailment `Φ ⊨ ψ` over all nonempty information models, states, and assignments. -/
@[expose]
def Entails (S : Signature.{u, v}) (α : Type u')
    (Φ : Set (Formula S α)) (ψ : Formula S α) : Prop :=
  ∀ (W : Type w) (D : Type d) [Nonempty W] [Nonempty D] (M : InfoStructure S W D)
    (s : Set W) (g : α → D), (∀ φ ∈ Φ, M.SupportsFormula s g φ) → M.SupportsFormula s g ψ

theorem entails_def (S : Signature.{u, v}) (α : Type u') (Φ : Set (Formula S α))
    (ψ : Formula S α) : Entails.{u, v, u', w, d} S α Φ ψ ↔
      ∀ (W : Type w) (D : Type d) [Nonempty W] [Nonempty D] (M : InfoStructure S W D)
        (s : Set W) (g : α → D),
        (∀ φ ∈ Φ, M.SupportsFormula s g φ) → M.SupportsFormula s g ψ := Iff.rfl

/-- Semantic validity `⊨ φ` of a formula across all nonempty information models, states, and
assignments. -/
@[expose]
def Valid (S : Signature.{u, v}) {α : Type u'} (φ : Formula S α) : Prop :=
  ∀ (W : Type w) (D : Type d) [Nonempty W] [Nonempty D] (M : InfoStructure S W D)
    (s : Set W) (g : α → D), M.SupportsFormula s g φ

theorem valid_def (S : Signature.{u, v}) {α : Type u'} (φ : Formula S α) :
    Valid.{u, v, u', w, d} S φ ↔
      ∀ (W : Type w) (D : Type d) [Nonempty W] [Nonempty D] (M : InfoStructure S W D)
        (s : Set W) (g : α → D), M.SupportsFormula s g φ := Iff.rfl

/-- Semantic validity `⊨ φ` of a sentence across all nonempty information models and states. -/
@[expose]
def SentenceValid (S : Signature.{u, v}) (φ : Sentence S) : Prop :=
  ∀ (W : Type w) (D : Type d) [Nonempty W] [Nonempty D] (M : InfoStructure S W D)
    (s : Set W), M.SupportsSentence s φ

theorem sentenceValid_def (S : Signature.{u, v}) (φ : Sentence S) :
    SentenceValid.{u, v, w, d} S φ ↔
      ∀ (W : Type w) (D : Type d) [Nonempty W] [Nonempty D] (M : InfoStructure S W D)
        (s : Set W), M.SupportsSentence s φ := Iff.rfl

/-- Sentence validity coincides with formula validity over the empty free-variable type. -/
theorem sentenceValid_iff (S : Signature.{u, v}) (φ : Sentence S) :
    SentenceValid.{u, v, w, d} S φ ↔ Valid.{u, v, 0, w, d} S φ :=
  ⟨fun h W D _ _ M s g ↦ (Subsingleton.elim g Empty.elim) ▸ h W D M s,
    fun h W D _ _ M s ↦ h W D M s Empty.elim⟩

/-- Semantic equivalence `φ ≡ ψ` across all nonempty information models, states, and assignments.
-/
@[expose]
def FormulaEquiv (S : Signature.{u, v}) {α : Type u'} (φ ψ : Formula S α) : Prop :=
  ∀ (W : Type w) (D : Type d) [Nonempty W] [Nonempty D] (M : InfoStructure S W D)
    (s : Set W) (g : α → D), M.SupportsFormula s g φ ↔ M.SupportsFormula s g ψ

theorem formulaEquiv_def (S : Signature.{u, v}) {α : Type u'} (φ ψ : Formula S α) :
    FormulaEquiv.{u, v, u', w, d} S φ ψ ↔
      ∀ (W : Type w) (D : Type d) [Nonempty W] [Nonempty D] (M : InfoStructure S W D)
        (s : Set W) (g : α → D), M.SupportsFormula s g φ ↔ M.SupportsFormula s g ψ := Iff.rfl

/-- Semantic id-entailment `Φ ⊨_id ψ` restricted to nonempty id-models. -/
@[expose]
def IdEntails (S : Signature.{u, v}) (α : Type u')
    (Φ : Set (Formula S α)) (ψ : Formula S α) : Prop :=
  ∀ (W : Type w) (D : Type d) [Nonempty W] [Nonempty D] (M : InfoStructure S W D),
    M.IsIdModel → ∀ (s : Set W) (g : α → D),
      (∀ φ ∈ Φ, M.SupportsFormula s g φ) → M.SupportsFormula s g ψ

theorem idEntails_def (S : Signature.{u, v}) (α : Type u') (Φ : Set (Formula S α))
    (ψ : Formula S α) : IdEntails.{u, v, u', w, d} S α Φ ψ ↔
      ∀ (W : Type w) (D : Type d) [Nonempty W] [Nonempty D] (M : InfoStructure S W D),
        M.IsIdModel → ∀ (s : Set W) (g : α → D),
          (∀ φ ∈ Φ, M.SupportsFormula s g φ) → M.SupportsFormula s g ψ := Iff.rfl

/-- Semantic id-validity `⊨_id φ` of a formula restricted to nonempty id-models. -/
@[expose]
def IdValid (S : Signature.{u, v}) {α : Type u'} (φ : Formula S α) : Prop :=
  ∀ (W : Type w) (D : Type d) [Nonempty W] [Nonempty D] (M : InfoStructure S W D),
    M.IsIdModel → ∀ (s : Set W) (g : α → D), M.SupportsFormula s g φ

theorem idValid_def (S : Signature.{u, v}) {α : Type u'} (φ : Formula S α) :
    IdValid.{u, v, u', w, d} S φ ↔
      ∀ (W : Type w) (D : Type d) [Nonempty W] [Nonempty D] (M : InfoStructure S W D),
        M.IsIdModel → ∀ (s : Set W) (g : α → D), M.SupportsFormula s g φ := Iff.rfl

/-- Semantic id-validity `⊨_id φ` of a sentence restricted to nonempty id-models. -/
@[expose]
def IdSentenceValid (S : Signature.{u, v}) (φ : Sentence S) : Prop :=
  ∀ (W : Type w) (D : Type d) [Nonempty W] [Nonempty D] (M : InfoStructure S W D),
    M.IsIdModel → ∀ (s : Set W), M.SupportsSentence s φ

theorem idSentenceValid_def (S : Signature.{u, v}) (φ : Sentence S) :
    IdSentenceValid.{u, v, w, d} S φ ↔
      ∀ (W : Type w) (D : Type d) [Nonempty W] [Nonempty D] (M : InfoStructure S W D),
        M.IsIdModel → ∀ (s : Set W), M.SupportsSentence s φ := Iff.rfl

/-- Sentence id-validity coincides with formula id-validity over the empty free-variable type. -/
theorem idSentenceValid_iff (S : Signature.{u, v}) (φ : Sentence S) :
    IdSentenceValid.{u, v, w, d} S φ ↔ IdValid.{u, v, 0, w, d} S φ :=
  ⟨fun h W D _ _ M hM s g ↦ (Subsingleton.elim g Empty.elim) ▸ h W D M hM s,
    fun h W D _ _ M hM s ↦ h W D M hM s Empty.elim⟩

/-- Semantic equivalence `φ ≡_id ψ` restricted to nonempty id-models. -/
@[expose]
def IdFormulaEquiv (S : Signature.{u, v}) {α : Type u'} (φ ψ : Formula S α) : Prop :=
  ∀ (W : Type w) (D : Type d) [Nonempty W] [Nonempty D] (M : InfoStructure S W D),
    M.IsIdModel → ∀ (s : Set W) (g : α → D), M.SupportsFormula s g φ ↔ M.SupportsFormula s g ψ

theorem idFormulaEquiv_def (S : Signature.{u, v}) {α : Type u'} (φ ψ : Formula S α) :
    IdFormulaEquiv.{u, v, u', w, d} S φ ψ ↔
      ∀ (W : Type w) (D : Type d) [Nonempty W] [Nonempty D] (M : InfoStructure S W D),
        M.IsIdModel → ∀ (s : Set W) (g : α → D),
          M.SupportsFormula s g φ ↔ M.SupportsFormula s g ψ := Iff.rfl

/-- Deduction theorem for general entailment. -/
theorem entails_insert_iff_entails_imp (S : Signature.{u, v}) (α : Type u')
    (Φ : Set (Formula S α)) (φ ψ : Formula S α) :
    Entails.{u, v, u', w, d} S α (insert φ Φ) ψ ↔
      Entails.{u, v, u', w, d} S α Φ (φ.imp ψ) := by
  refine ⟨fun h W D _ _ M s g hΦ t ht hφ ↦ h W D M t g fun χ hχ ↦ ?_,
    fun h W D _ _ M s g hΦ ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp hχ with rfl | hχΦ
    · exact hφ
    · exact InfoStructure.Supports.mono ht (hΦ χ hχΦ)
  · exact h W D M s g (fun χ hχ ↦ hΦ χ (Set.mem_insert_of_mem φ hχ)) s Set.Subset.rfl
      (hΦ φ (Set.mem_insert φ Φ))

/-- Deduction theorem for id-entailment. -/
theorem idEntails_insert_iff_idEntails_imp (S : Signature.{u, v}) (α : Type u')
    (Φ : Set (Formula S α)) (φ ψ : Formula S α) :
    IdEntails.{u, v, u', w, d} S α (insert φ Φ) ψ ↔
      IdEntails.{u, v, u', w, d} S α Φ (φ.imp ψ) := by
  refine ⟨fun h W D _ _ M hM s g hΦ t ht hφ ↦ h W D M hM t g fun χ hχ ↦ ?_,
    fun h W D _ _ M hM s g hΦ ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp hχ with rfl | hχΦ
    · exact hφ
    · exact InfoStructure.Supports.mono ht (hΦ χ hχΦ)
  · exact h W D M hM s g (fun χ hχ ↦ hΦ χ (Set.mem_insert_of_mem φ hχ)) s Set.Subset.rfl
      (hΦ φ (Set.mem_insert φ Φ))

/-- Import-export equivalence `(φ → (ψ → χ)) ≡ ((φ ∧ ψ) → χ)`. -/
theorem imp_imp_equiv_and_imp (S : Signature.{u, v}) {α : Type u'} (φ ψ χ : Formula S α) :
    FormulaEquiv.{u, v, u', w, d} S (φ.imp (ψ.imp χ)) ((φ.and ψ).imp χ) := by
  intro W D _ _ M s g
  simp only [InfoStructure.supportsFormula_def, InfoStructure.supports_imp,
    InfoStructure.supports_and]
  exact ⟨fun h t ht ⟨hφ, hψ⟩ ↦ h t ht hφ t Set.Subset.rfl hψ,
    fun h t ht hφ u hut hψ ↦ h u (hut.trans ht) ⟨InfoStructure.Supports.mono hut hφ, hψ⟩⟩

/-- Import-export validity equivalence `⊨ (φ → (ψ → χ)) ↔ ⊨ ((φ ∧ ψ) → χ)`. -/
theorem valid_imp_imp_iff_valid_and_imp (S : Signature.{u, v}) {α : Type u'}
    (φ ψ χ : Formula S α) :
    Valid.{u, v, u', w, d} S (φ.imp (ψ.imp χ)) ↔ Valid.{u, v, u', w, d} S ((φ.and ψ).imp χ) :=
  ⟨fun h W D _ _ M s g ↦ (imp_imp_equiv_and_imp S φ ψ χ W D M s g).mp (h W D M s g),
    fun h W D _ _ M s g ↦ (imp_imp_equiv_and_imp S φ ψ χ W D M s g).mpr (h W D M s g)⟩

end Logic

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

private def trivialInfoStructure (S : Signature.{u, v}) :
    InfoStructure.{u, v, w, d} S (ULift.{w} PUnit) (ULift.{d} PUnit) where
  equiv _ := ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩
  prestructure _ :=
    { toStructure :=
        { funMap := fun _ _ ↦ ⟨PUnit.unit⟩
          RelMap := fun _ _ ↦ True }
      fun_equiv := fun {_ _} _ _ _ ↦ trivial
      rel_equiv := fun {_ _} _ _ _ ↦ rfl }
  rigid_fun {_} _ _ _ _ := rfl

@[reducible]
private def twoWorldNonIdModel (S : Signature.{u, v}) : InfoStructure.{u, v, 0, 0} S Bool Bool where
  equiv w := if w then ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩
    else ⟨(· = ·), eq_equivalence⟩
  prestructure w :=
    { toStructure :=
        { funMap := fun _ _ ↦ false
          RelMap := fun _ _ ↦ True }
      fun_equiv := fun {_ _} _ _ _ ↦ by cases w <;> simp
      rel_equiv := fun {_ _} _ _ _ ↦ rfl }
  rigid_fun {_} _ _ _ _ := rfl

/-- Falsum is not valid across all information models and states. -/
theorem not_sentenceValid_falsum (S : Signature.{u, v}) :
    ¬ SentenceValid.{u, v, w, d} S .falsum := by
  intro h
  have hsupp := h (ULift.{w} PUnit) (ULift.{d} PUnit) (trivialInfoStructure.{u, v, w, d} S) Set.univ
  rw [InfoStructure.supportsSentence_def, InfoStructure.supportsFormula_def,
    InfoStructure.supports_falsum] at hsupp
  exact Set.univ_nonempty.ne_empty hsupp

/-- There exists a concrete two-world `Bool`-domain non-id information model refuting the
rigidity-of-identity sentence $\rho$. -/
theorem exists_nonIdModel_not_supportsModel_rigiditySentence (S : Signature.{u, v}) :
    ∃ (M : InfoStructure.{u, v, 0, 0} S Bool Bool),
      ¬ M.IsIdModel ∧ ¬ M.SupportsModel (rigiditySentence S) := by
  refine ⟨twoWorldNonIdModel S, fun hId ↦ ?_, ?_⟩
  · exact Bool.false_ne_true ((hId true false true).mp (by simp))
  intro hsupp
  rw [InfoStructure.supportsModel_def, InfoStructure.supportsSentence_def,
    InfoStructure.supportsFormula_def, rigiditySentence_def] at hsupp
  simp only [InfoStructure.supports_all] at hsupp
  have h12 := hsupp false true
  rw [supports_qmark, InfoStructure.supports_equal, supports_neg] at h12
  rcases h12 with hpos | hneg
  · have h0 := hpos false (Set.mem_univ false)
    simp only [InfoStructure.evalTerm_var, Sum.elim_inr, twoWorldNonIdModel] at h0
    exact Bool.false_ne_true h0
  · have hemp : ({true} : Set Bool) = ∅ :=
      hneg {true} (Set.singleton_subset_iff.mpr (Set.mem_univ true)) fun w hw ↦ by
        rw [Set.mem_singleton_iff.mp hw]; simp [twoWorldNonIdModel]
    exact Set.singleton_ne_empty true hemp

/-- The rigidity-of-identity sentence $\rho$ is not valid across general information models. -/
theorem not_sentenceValid_rigiditySentence (S : Signature.{u, v}) :
    ¬ SentenceValid.{u, v, 0, 0} S (rigiditySentence S) := by
  rcases exists_nonIdModel_not_supportsModel_rigiditySentence S with ⟨M, _, hnot⟩
  exact fun hvalid ↦ hnot (hvalid Bool Bool M Set.univ)

end Witnesses

end FirstOrder.Inquisitive
