module

public import PaperLib.ModelTheory.Classification.Distal

import PaperLib.ModelTheory.Classification.Forking
import PaperLib.ModelTheory.Saturation.OmegaTypeChain
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Strong Honest Definitions in Saturated Pair Extensions of Distal Theories

This module constructs the expanded first-order pair language `pairExtLang` naming a tuple of
parameters `a₀ : Fin p → M` and a distinguished `q`-ary predicate `B ⊆ (Fin q → M)`, together with
its canonical inclusion `pairExtHom`, expansion constructor `pairExtStructure`, and elementary
reduct transport. Using a three-model elementary tower `(M₀, B₀) ≺ (N, B*) ≺ (N', B**)` built by
two applications of the omega-chain type-realizing elementary extension and a global
`B₀`-finitely-satisfiable coheir Morley sequence `I₁ + d* + I₂` contradicting
`FirstOrder.Language.IsDistalIn`, it establishes Simon's strong honest definition theorem in an
elementary extension of any pair `(M₀, B₀)` modeling a distal theory under standard Lean axioms.

## Main definitions

- `PaperLib.FirstOrder.Language.pairExtLang`, `PaperLib.FirstOrder.Language.pairExtHom`,
  `PaperLib.FirstOrder.Language.pairExtHom_injective`,
  `PaperLib.FirstOrder.Language.pairExtConst`, `PaperLib.FirstOrder.Language.pairExtRel`:
  universe-preserving expansion of `L` by `p` constants and one `q`-ary relation symbol.
- `PaperLib.FirstOrder.Language.pairExtPred`, `PaperLib.FirstOrder.Language.pairExtPred_def`,
  `PaperLib.FirstOrder.Language.mem_pairExtPred_iff`,
  `PaperLib.FirstOrder.Language.pairExtParam`, `PaperLib.FirstOrder.Language.pairExtParam_def`,
  `PaperLib.FirstOrder.Language.pairExtParam_apply`: interpretation of the distinguished `q`-ary
  predicate and `p`-tuple of constants.
- `PaperLib.FirstOrder.Language.pairExtStructure`,
  `PaperLib.FirstOrder.Language.pairExtHom_isExpansionOn_pairExtStructure`,
  `PaperLib.FirstOrder.Language.pairExtHom_reduct_pairExtStructure`,
  `PaperLib.FirstOrder.Language.pairExtPred_pairExtStructure`,
  `PaperLib.FirstOrder.Language.pairExtParam_pairExtStructure`: canonical pair expansion of an
  `L`-structure.
- `PaperLib.FirstOrder.Language.pairExtReductEmbedding`,
  `PaperLib.FirstOrder.Language.pairExtReductEmbedding_apply`,
  `PaperLib.FirstOrder.Language.pairExtPred_comp_iff`,
  `PaperLib.FirstOrder.Language.map_pairExtParam`: elementary reduct and predicate/parameter
  preservation.

## Main results

- `PaperLib.FirstOrder.Language.exists_strongHonestDef_in_saturated_extension`: Simon's strong
  honest definition theorem in a saturated elementary extension of a pair `(M₀, B₀)` in a distal
  theory.

## References

- P. Simon, *Distal and non-distal NIP theories*, Ann. Pure Appl. Logic 164 (2013), 294–318,
  https://doi.org/10.1016/j.apal.2012.10.015.
- A. Chernikov and S. Starchenko, *Regularity lemma for distal structures*, J. Eur. Math. Soc.
  20 (2018), 2437–2466, https://doi.org/10.4171/JEMS/816.
-/

public section

universe u v w w'

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

/-! ### 1. Universe-Preserving Pair Expansion Language -/

section PairExtensionLanguage

/-- Universe-preserving expansion of `L` adding `p` constants and one `q`-ary relation symbol. -/
@[expose] def pairExtLang (L : Language.{u, v}) (p q : ℕ) : Language.{u, v} where
  Functions
    | 0 => L.Functions 0 ⊕ ULift.{u} (Fin p)
    | n + 1 => L.Functions (n + 1)
  Relations k := L.Relations k ⊕ ULift.{v} (PLift (k = q))

/-- Canonical language inclusion `L →ᴸ pairExtLang L p q`. -/
@[expose] def pairExtHom (L : Language.{u, v}) (p q : ℕ) : L →ᴸ pairExtLang L p q where
  onFunction
    | 0, f => Sum.inl f
    | _ + 1, f => f
  onRelation {_} r := Sum.inl r

/-- The canonical inclusion `pairExtHom L p q` is injective on function and relation symbols. -/
theorem pairExtHom_injective (L : Language.{u, v}) (p q : ℕ) : (pairExtHom L p q).Injective :=
  ⟨fun {n} ↦ match n with
    | 0 => fun _ _ h ↦ Sum.inl.inj h
    | _ + 1 => fun _ _ h ↦ h,
   fun {_} _ _ h ↦ Sum.inl.inj h⟩

/-- The `i`-th distinguished constant symbol of `pairExtLang L p q`. -/
@[expose] def pairExtConst (L : Language.{u, v}) (p q : ℕ) (i : Fin p) :
    (pairExtLang L p q).Constants :=
  Sum.inr (ULift.up i)

/-- The distinguished `q`-ary relation symbol of `pairExtLang L p q`. -/
@[expose] def pairExtRel (L : Language.{u, v}) (p q : ℕ) : (pairExtLang L p q).Relations q :=
  Sum.inr (ULift.up (PLift.up rfl))

/-- The subset of `Fin q → M` interpreted by `pairExtRel` in an `(pairExtLang L p q)`-structure. -/
@[expose] def pairExtPred (L : Language.{u, v}) (p q : ℕ) (M : Type w)
    [(pairExtLang L p q).Structure M] : Set (Fin q → M) :=
  {b | Structure.RelMap (pairExtRel L p q) b}

/-- Definitional equality for `pairExtPred`. -/
theorem pairExtPred_def (L : Language.{u, v}) (p q : ℕ) (M : Type w)
    [(pairExtLang L p q).Structure M] :
    pairExtPred L p q M = {b | Structure.RelMap (pairExtRel L p q) b} := rfl

/-- Membership characterization for `pairExtPred`. -/
@[simp, grind =]
theorem mem_pairExtPred_iff (L : Language.{u, v}) (p q : ℕ) {M : Type w}
    [(pairExtLang L p q).Structure M] {b : Fin q → M} :
    b ∈ pairExtPred L p q M ↔ Structure.RelMap (pairExtRel L p q) b := Iff.rfl

/-- The `p`-tuple of elements of `M` named by the distinguished constants `pairExtConst`. -/
@[expose] noncomputable def pairExtParam (L : Language.{u, v}) (p q : ℕ) (M : Type w)
    [(pairExtLang L p q).Structure M] : Fin p → M :=
  fun i ↦ (pairExtConst L p q i : M)

/-- Definitional equality for `pairExtParam`. -/
theorem pairExtParam_def (L : Language.{u, v}) (p q : ℕ) (M : Type w)
    [(pairExtLang L p q).Structure M] :
    pairExtParam L p q M = fun i ↦ (pairExtConst L p q i : M) := rfl

/-- Pointwise evaluation of `pairExtParam`. -/
@[simp, grind =]
theorem pairExtParam_apply (L : Language.{u, v}) (p q : ℕ) (M : Type w)
    [(pairExtLang L p q).Structure M] (i : Fin p) :
    pairExtParam L p q M i = (pairExtConst L p q i : M) := rfl

/-- Expands an `L`-structure on `M` by parameter tuple `a : Fin p → M` and `B : Set (Fin q → M)`. -/
@[expose, instance_reducible]
def pairExtStructure {L : Language.{u, v}} {M : Type w} [L.Structure M] (p q : ℕ)
    (a : Fin p → M) (B : Set (Fin q → M)) : (pairExtLang L p q).Structure M where
  funMap {n} := match n with
    | 0 => fun f xs ↦ match f with
      | Sum.inl f => Structure.funMap (L := L) f xs
      | Sum.inr i => a i.down
    | _ + 1 => fun f xs ↦ Structure.funMap (L := L) f xs
  RelMap {_} r xs := match r with
    | Sum.inl r => Structure.RelMap (L := L) r xs
    | Sum.inr ⟨⟨rfl⟩⟩ => xs ∈ B

/-- `pairExtStructure` is an expansion of the underlying `L`-structure along `pairExtHom`. -/
theorem pairExtHom_isExpansionOn_pairExtStructure {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (p q : ℕ) (a : Fin p → M) (B : Set (Fin q → M)) :
    @LHom.IsExpansionOn L (pairExtLang L p q) (pairExtHom L p q) M _ (pairExtStructure p q a B) :=
  @LHom.IsExpansionOn.mk L (pairExtLang L p q) (pairExtHom L p q) M _
    (pairExtStructure p q a B)
    (fun {n} ↦ match n with | 0 => fun _ _ ↦ rfl | _ + 1 => fun _ _ ↦ rfl)
    (fun {_} _ _ ↦ rfl)

/-- The `L`-reduct of `pairExtStructure p q a B` equals the original `L`-structure on `M`. -/
@[simp]
theorem pairExtHom_reduct_pairExtStructure {L : Language.{u, v}} {M : Type w} [inst : L.Structure M]
    (p q : ℕ) (a : Fin p → M) (B : Set (Fin q → M)) :
    @LHom.reduct L (pairExtLang L p q) (pairExtHom L p q) M (pairExtStructure p q a B) = inst := by
  refine Structure.ext ?_ rfl
  funext n f xs
  cases n <;> rfl

/-- The distinguished predicate of `pairExtStructure p q a B` is `B`. -/
@[simp]
theorem pairExtPred_pairExtStructure {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (p q : ℕ) (a : Fin p → M) (B : Set (Fin q → M)) :
    @pairExtPred L p q M (pairExtStructure p q a B) = B := rfl

/-- The distinguished parameter tuple of `pairExtStructure p q a B` is `a`. -/
@[simp]
theorem pairExtParam_pairExtStructure {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (p q : ℕ) (a : Fin p → M) (B : Set (Fin q → M)) :
    @pairExtParam L p q M (pairExtStructure p q a B) = a := rfl

/-- Elementary reduct of an `(pairExtLang L p q)`-elementary embedding to an `L`-elementary
embedding. -/
@[expose] def pairExtReductEmbedding {L : Language.{u, v}} {p q : ℕ} {M₀ : Type w} {N : Type w'}
    [(pairExtLang L p q).Structure M₀] [(pairExtLang L p q).Structure N]
    (e : M₀ ↪ₑ[pairExtLang L p q] N) :
    @ElementaryEmbedding L M₀ N
      ((pairExtHom L p q).reduct M₀) ((pairExtHom L p q).reduct N) :=
  @ElementaryEmbedding.mk L M₀ N
    ((pairExtHom L p q).reduct M₀) ((pairExtHom L p q).reduct N) e fun {n} φ x ↦ by
    let _ : L.Structure M₀ := (pairExtHom L p q).reduct M₀
    let _ : L.Structure N := (pairExtHom L p q).reduct N
    have _ : (pairExtHom L p q).IsExpansionOn M₀ := LHom.isExpansionOn_reduct _ M₀
    have _ : (pairExtHom L p q).IsExpansionOn N := LHom.isExpansionOn_reduct _ N
    rw [← LHom.realize_onFormula (pairExtHom L p q) φ,
      ← LHom.realize_onFormula (pairExtHom L p q) φ]
    exact e.map_formula ((pairExtHom L p q).onFormula φ) x

/-- Pointwise evaluation of `pairExtReductEmbedding`. -/
@[simp]
theorem pairExtReductEmbedding_apply {L : Language.{u, v}} {p q : ℕ} {M₀ : Type w} {N : Type w'}
    [(pairExtLang L p q).Structure M₀] [(pairExtLang L p q).Structure N]
    (e : M₀ ↪ₑ[pairExtLang L p q] N) (x : M₀) : pairExtReductEmbedding e x = e x := rfl

/-- Elementary embeddings of pair-expanded structures preserve and reflect `pairExtPred`. -/
theorem pairExtPred_comp_iff {L : Language.{u, v}} {p q : ℕ} {M₀ : Type w} {N : Type w'}
    [(pairExtLang L p q).Structure M₀] [(pairExtLang L p q).Structure N]
    (e : M₀ ↪ₑ[pairExtLang L p q] N) (d : Fin q → M₀) :
    e ∘ d ∈ pairExtPred L p q N ↔ d ∈ pairExtPred L p q M₀ :=
  e.map_rel (pairExtRel L p q) d

/-- Elementary embeddings of pair-expanded structures preserve `pairExtParam`. -/
theorem map_pairExtParam {L : Language.{u, v}} {p q : ℕ} {M₀ : Type w} {N : Type w'}
    [(pairExtLang L p q).Structure M₀] [(pairExtLang L p q).Structure N]
    (e : M₀ ↪ₑ[pairExtLang L p q] N) (i : Fin p) :
    e (pairExtParam L p q M₀ i) = pairExtParam L p q N i :=
  e.toHom.map_constants (pairExtConst L p q i)

end PairExtensionLanguage

/-! ### 2. Elementary Transport and Morley Sequence Helpers -/

section PrivateHelpers

private theorem constantsVarsEquiv_onTerm_map_aux {L : Language.{u, v}} {γ δ β : Type*} (f : γ → δ)
    (t : L[[γ]].Term β) :
    Term.constantsVarsEquiv ((L.lhomWithConstantsMap f).onTerm t) =
      (Term.constantsVarsEquiv t).relabel (Sum.map f id) := by
  induction t with
  | var x => rfl
  | func g ts ih =>
    cases g with
    | inl g =>
      rename_i n
      cases n with
      | zero =>
        change Term.func g (fun i ↦
            Term.constantsVarsEquiv ((L.lhomWithConstantsMap f).onTerm (ts i))) =
          Term.func g (fun i ↦ (Term.constantsVarsEquiv (ts i)).relabel (Sum.map f id))
        congr 1; funext i; exact ih i
      | succ _ =>
        change Term.func g (fun i ↦
            Term.constantsVarsEquiv ((L.lhomWithConstantsMap f).onTerm (ts i))) =
          Term.func g (fun i ↦ (Term.constantsVarsEquiv (ts i)).relabel (Sum.map f id))
        congr 1; funext i; exact ih i
    | inr c =>
      rename_i n; cases n with
      | zero => rfl
      | succ _ => exact isEmptyElim c

private theorem constantsVarsEquiv_onTerm_map {L : Language.{u, v}} {γ δ α : Type*} (f : γ → δ)
    {k : ℕ} (t : L[[γ]].Term (α ⊕ Fin k)) :
    Term.constantsVarsEquivLeft ((L.lhomWithConstantsMap f).onTerm t) =
      (Term.constantsVarsEquivLeft t).relabel (Sum.map (Sum.map f id) id) := by
  simp only [Term.constantsVarsEquivLeft, Equiv.trans_apply, Term.relabelEquiv_symm_apply,
    constantsVarsEquiv_onTerm_map_aux, Term.relabel_relabel]
  congr 1
  ext (c | (a | j)) <;> rfl

private theorem constantsVarsEquiv_onBoundedFormula_map {L : Language.{u, v}} {γ δ α : Type*}
    (f : γ → δ) : ∀ {k : ℕ} (θ : L[[γ]].BoundedFormula α k),
    BoundedFormula.constantsVarsEquiv ((L.lhomWithConstantsMap f).onBoundedFormula θ) =
      (BoundedFormula.constantsVarsEquiv θ).mapTermRel
        (fun _ t ↦ t.relabel (Sum.map (Sum.map f id) id)) (fun _ ↦ id) (fun _ ↦ id)
  | _, .falsum => rfl
  | _, .equal t₁ t₂ => by
    simp only [LHom.onBoundedFormula, Term.bdEqual, BoundedFormula.constantsVarsEquiv,
      BoundedFormula.mapTermRelEquiv, Equiv.coe_fn_mk, BoundedFormula.mapTermRel,
      constantsVarsEquiv_onTerm_map]
  | _, .rel (.inl R) ts => by
    simp only [LHom.onBoundedFormula, Relations.boundedFormula, BoundedFormula.constantsVarsEquiv,
      BoundedFormula.mapTermRelEquiv, Equiv.coe_fn_mk, BoundedFormula.mapTermRel,
      Function.comp_apply, id_eq]
    congr 1
    funext i
    exact constantsVarsEquiv_onTerm_map f (ts i)
  | _, .rel (.inr r) _ => isEmptyElim r
  | _, .imp θ₁ θ₂ => by
    simp only [LHom.onBoundedFormula, BoundedFormula.constantsVarsEquiv,
      BoundedFormula.mapTermRelEquiv, Equiv.coe_fn_mk, BoundedFormula.mapTermRel]
    exact congrArg₂ BoundedFormula.imp (constantsVarsEquiv_onBoundedFormula_map f θ₁)
      (constantsVarsEquiv_onBoundedFormula_map f θ₂)
  | _, .all θ₁ => by
    simp only [LHom.onBoundedFormula, BoundedFormula.constantsVarsEquiv,
      BoundedFormula.mapTermRelEquiv, Equiv.coe_fn_mk, BoundedFormula.mapTermRel, id_eq]
    exact congrArg BoundedFormula.all (constantsVarsEquiv_onBoundedFormula_map f θ₁)

private theorem realize_mapTermRel_relabel_var {L : Language.{u, v}} {N : Type w'} [L.Structure N]
    {α β : Type*} (g : α → β) : ∀ {k : ℕ} (θ : L.BoundedFormula α k) (v : β → N) (xs : Fin k → N),
    (θ.mapTermRel (fun _ t ↦ t.relabel (Sum.map g id)) (fun _ ↦ id) (fun _ ↦ id)).Realize v xs ↔
      θ.Realize (v ∘ g) xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
    have h : Sum.elim v xs ∘ Sum.map g id = Sum.elim (v ∘ g) xs := by ext (_ | _) <;> rfl
    simp [BoundedFormula.mapTermRel, BoundedFormula.Realize, Term.realize_relabel, h]
  | _, .rel R ts, v, xs => by
    have h : Sum.elim v xs ∘ Sum.map g id = Sum.elim (v ∘ g) xs := by ext (_ | _) <;> rfl
    simp [BoundedFormula.mapTermRel, BoundedFormula.Realize, Term.realize_relabel, h]
  | _, .imp θ₁ θ₂, v, xs => by
    simp [BoundedFormula.mapTermRel, realize_mapTermRel_relabel_var g θ₁,
      realize_mapTermRel_relabel_var g θ₂]
  | _, .all θ₁, v, xs => by
    simp [BoundedFormula.mapTermRel, realize_mapTermRel_relabel_var g θ₁]

private theorem realize_onFormula_lhomWithConstantsMap_elem {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ↪ₑ[L] N) {γ δ : Type*} [(constantsOn γ).Structure M] [(constantsOn δ).Structure N]
    {f : γ → δ} (hf : ∀ c : γ, (L.con (f c) : N) = e (L.con c : M))
    {α : Type*} (ψ : L[[γ]].Formula α) (v : α → M) :
    ((L.lhomWithConstantsMap f).onFormula ψ).Realize (e ∘ v) ↔ ψ.Realize v := by
  rw [Formula.Realize, Formula.Realize, LHom.onFormula,
    ← BoundedFormula.realize_constantsVarsEquiv, ← BoundedFormula.realize_constantsVarsEquiv,
    constantsVarsEquiv_onBoundedFormula_map, realize_mapTermRel_relabel_var]
  have hsum : Sum.elim (fun c : δ ↦ (L.con c : N)) (e ∘ v) ∘ Sum.map f id =
      e ∘ Sum.elim (fun c : γ ↦ (L.con c : M)) v := by
    ext (c | x)
    · exact hf c
    · rfl
  have hdef : (default : Fin 0 → N) = e ∘ (default : Fin 0 → M) := funext finZeroElim
  rw [hsum, hdef]
  exact e.map_boundedFormula (BoundedFormula.constantsVarsEquiv ψ) _ default

private theorem completeType_mem_of_imp_realize_aux {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M] {α : Type*}
    (p : (L[[M]].completeTheory M).CompleteType α) {ψ₁ ψ₂ : L[[M]].Formula α}
    (himp : ∀ a : α → M, ψ₁.Realize a → ψ₂.Realize a)
    (h₁ : Formula.equivSentence ψ₁ ∈ p) : Formula.equivSentence ψ₂ ∈ p := by
  classical
  by_contra h₂
  obtain ⟨N, aN, haN⟩ := (L[[M]].completeTheory M).exists_modelType_is_realized_in p
  have hN : (ψ₁ ⊓ ∼ψ₂).Realize aN := Formula.realize_inf.mpr
    ⟨by rwa [← Theory.CompleteType.formula_mem_typeOf (T := L[[M]].completeTheory M), haN],
     by rw [Formula.realize_not, ← Theory.CompleteType.formula_mem_typeOf
       (T := L[[M]].completeTheory M), haN]; exact h₂⟩
  obtain ⟨v, hv⟩ := (Formula.realize_exClosure _).mp
    ((realize_iff_of_model_completeTheory M N (ψ₁ ⊓ ∼ψ₂).exClosure).mp
      ((Formula.realize_exClosure _).mpr ⟨fun x ↦ aN x.1,
        (BoundedFormula.realize_restrictFreeVar (f := id) aN fun _ ↦ rfl).mpr hN⟩))
  let a : α → M := fun u ↦ if hu : u ∈ (ψ₁ ⊓ ∼ψ₂).freeVarFinset then v ⟨u, hu⟩
    else Classical.arbitrary M
  have ha : (ψ₁ ⊓ ∼ψ₂).Realize a :=
    (BoundedFormula.realize_restrictFreeVar (f := id) a fun ⟨u, hu⟩ ↦ by simp [a, hu]).mp hv
  exact (Formula.realize_inf.mp ha).2 (himp a (Formula.realize_inf.mp ha).1)

private theorem realize_instParam_iff_of_realizes_type {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M] {α : Type*}
    {p : (L[[M]].completeTheory M).CompleteType α} {C : Set M} {x : α → M}
    (hx : ∀ ψ : L[[C]].Formula α, Formula.equivSentence ψ.toAmbient ∈ p → ψ.Realize x)
    {d : ℕ} (φ : L.Formula (α ⊕ Fin d)) {e : Fin d → M} (he : ∀ j, e j ∈ C) :
    φ.Realize (Sum.elim x e) ↔ Formula.equivSentence (φ.instParam e) ∈ p := by
  let ξ : L[[C]].Formula α := ((L.lhomWithConstants C).onFormula φ).subst
    (Sum.elim Term.var fun j ↦ (L.con (⟨e j, he j⟩ : C)).term)
  have hξ : ∀ y : α → M, ξ.Realize y ↔ φ.Realize (Sum.elim y e) := fun y ↦ by
    rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize, LHom.realize_onFormula]
    exact Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> simp))
  have hmem : Formula.equivSentence ξ.toAmbient ∈ p ↔ Formula.equivSentence (φ.instParam e) ∈ p :=
    ⟨completeType_mem_of_imp_realize_aux p fun y hy ↦
        (Formula.realize_instParam φ e).mpr ((hξ y).mp ((Formula.realize_toAmbient ξ).mp hy)),
      completeType_mem_of_imp_realize_aux p fun y hy ↦
        (Formula.realize_toAmbient ξ).mpr ((hξ y).mpr ((Formula.realize_instParam φ e).mp hy))⟩
  refine ⟨fun hreal ↦ ?_, fun hm ↦ (hξ x).mp (hx ξ (hmem.mpr hm))⟩
  by_contra hnot
  exact (Formula.realize_not.mp (hx ξ.not ((p.not_mem_iff _).mpr (mt hmem.mp hnot))))
    ((hξ x).mpr hreal)

private theorem sameTupleTypeOver_morley_extend {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M] {α β : Type*}
    {p : (L[[M]].completeTheory M).CompleteType α} {A : Set M} (hp : p.IsInvariantOver A)
    {w₁ w₂ : β → M} (hw : L.SameTupleTypeOver A w₁ w₂) {x₁ x₂ : α → M}
    (hx₁ : ∀ ψ : L[[(A ∪ Set.range w₁ : Set M)]].Formula α,
      Formula.equivSentence ψ.toAmbient ∈ p → ψ.Realize x₁)
    (hx₂ : ∀ ψ : L[[(A ∪ Set.range w₂ : Set M)]].Formula α,
      Formula.equivSentence ψ.toAmbient ∈ p → ψ.Realize x₂) :
    L.SameTupleTypeOver A (Sum.elim w₁ x₁) (Sum.elim w₂ x₂) := by
  classical
  rw [sameTupleTypeOver_iff]; intro ψ
  let splitVar : ↥A ⊕ (β ⊕ α) → α ⊕ (↥A ⊕ β) :=
    Sum.elim (fun a ↦ Sum.inr (Sum.inl a)) (Sum.elim (fun b ↦ Sum.inr (Sum.inr b)) Sum.inl)
  let ψ₁ : L.Formula (α ⊕ (↥A ⊕ β)) :=
    Formula.relabel splitVar (BoundedFormula.constantsVarsEquiv ψ)
  let P : Finset (↥A ⊕ β) := ψ₁.freeVarFinset.biUnion (Sum.elim (fun _ ↦ ∅) fun y ↦ {y})
  let d : ℕ := Fintype.card ↥P; let eP : ↥P ≃ Fin d := Fintype.equivFin ↥P
  let idx : ↥ψ₁.freeVarFinset → α ⊕ Fin d := fun z ↦ match z with
    | ⟨Sum.inl u, _⟩ => Sum.inl u
    | ⟨Sum.inr y, hy⟩ =>
        Sum.inr (eP ⟨y, Finset.mem_biUnion.mpr ⟨Sum.inr y, hy, Finset.mem_singleton_self y⟩⟩)
  let φ : L.Formula (α ⊕ Fin d) := ψ₁.restrictFreeVar idx
  let paramOf : (β → M) → Fin d → M := fun w j ↦ Sum.elim Subtype.val w (eP.symm j).1
  have hφ : ∀ (w : β → M) (x : α → M),
      ψ.Realize (Sum.elim w x) ↔ φ.Realize (Sum.elim x (paramOf w)) := fun w x ↦ by
    have hrest : φ.Realize (Sum.elim x (paramOf w)) ↔
        ψ₁.Realize (Sum.elim x (Sum.elim Subtype.val w)) :=
      BoundedFormula.realize_restrictFreeVar (φ := ψ₁) (f := idx) (xs := default)
        (Sum.elim x (Sum.elim Subtype.val w))
        fun z ↦ by rcases z with ⟨_ | _, _⟩ <;> simp [idx, paramOf]
    rw [hrest, Formula.realize_relabel, Formula.Realize,
      ← BoundedFormula.realize_constantsVarsEquiv, ← Formula.Realize]
    exact Eq.to_iff (congrArg (Formula.Realize (BoundedFormula.constantsVarsEquiv ψ))
      (by ext (_ | (_ | _)) <;> rfl))
  have htpA : L.SameTupleTypeOver A (paramOf w₁) (paramOf w₂) := by
    rw [sameTupleTypeOver_iff]; intro θ
    let t : Fin d → L[[A]].Term β := fun j ↦
      match (eP.symm j).1 with | Sum.inl a => (L.con a).term | Sum.inr b => Term.var b
    have hsub : ∀ w : β → M, Formula.Realize (θ.subst t) w ↔ θ.Realize (paramOf w) := fun w ↦ by
      rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize]
      refine Eq.to_iff (congrArg θ.Realize ?_)
      ext j; dsimp only [t, paramOf]; cases (eP.symm j).1 <;> simp
    exact (hsub w₁).symm.trans ((hw (θ.subst t)).trans (hsub w₂))
  have hmem : ∀ (w : β → M) (j : Fin d), paramOf w j ∈ (A ∪ Set.range w : Set M) := fun w j ↦ by
    dsimp only [paramOf]; rcases (eP.symm j).1 with a | b
    · exact Or.inl a.2
    · exact Or.inr ⟨b, rfl⟩
  rw [hφ w₁ x₁, hφ w₂ x₂, realize_instParam_iff_of_realizes_type hx₁ φ (hmem w₁),
    realize_instParam_iff_of_realizes_type hx₂ φ (hmem w₂)]
  exact hp d φ (paramOf w₁) (paramOf w₂) htpA

private theorem exists_ultrafilter_coheir {L : Language.{u, v}} {q : ℕ}
    {M₀ N' : Type w} [L.Structure N'] [Nonempty N']
    (f : M₀ → N') (B₀ : Set (Fin q → M₀)) {N_img : Set N'} (dStar : Fin q → N')
    (hfs : ∀ ψ : L[[N_img]].Formula (Fin q), ψ.Realize dStar → ∃ d ∈ B₀, ψ.Realize (f ∘ d)) :
    ∃ p : (L[[N']].completeTheory N').CompleteType (Fin q),
      (∀ ψ : L[[N_img]].Formula (Fin q), ψ.Realize dStar →
        Formula.equivSentence ψ.toAmbient ∈ p) ∧
      (∀ ψ : L[[N']].Formula (Fin q), Formula.equivSentence ψ ∈ p →
        ∃ d ∈ B₀, ψ.Realize (f ∘ d)) := by
  classical
  let sets : Set (Set ↥B₀) :=
    {S | ∃ ψ : L[[N_img]].Formula (Fin q), ψ.Realize dStar ∧ S = {d : ↥B₀ | ψ.Realize (f ∘ d.1)}}
  let F : Filter ↥B₀ := Filter.generate sets
  have _ : F.NeBot := by
    rw [Filter.generate_neBot_iff]; intro t ht htf
    let chooseΨ : t → L[[N_img]].Formula (Fin q) := fun S ↦ Classical.choose (ht S.2)
    have _ : Finite t := htf
    obtain ⟨d, hdB₀, hdχ⟩ := hfs (Formula.iInf chooseΨ)
      (Formula.realize_iInf.mpr fun S ↦ (Classical.choose_spec (ht S.2)).1)
    refine ⟨⟨d, hdB₀⟩, Set.mem_sInter.mpr fun S hS ↦ ?_⟩
    rw [(Classical.choose_spec (ht hS)).2]
    exact (Formula.realize_iInf.mp hdχ) ⟨S, hS⟩
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le F
  let S_of (σ : L[[N']][[Fin q]].Sentence) : Set ↥B₀ :=
    {d : ↥B₀ | (Formula.equivSentence.symm σ).Realize (f ∘ d.1)}
  let toTh : L[[N']][[Fin q]].Theory := {σ | S_of σ ∈ 𝒰}
  have hsub : (L[[N']].lhomWithConstants (Fin q)).onTheory (L[[N']].completeTheory N') ⊆ toTh := by
    rintro _ ⟨τ, hτ, rfl⟩
    have huniv : S_of ((L[[N']].lhomWithConstants (Fin q)).onSentence τ) = Set.univ := by
      ext d; simp only [S_of, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      let instC : (constantsOn (Fin q)).Structure N' := constantsOn.structure (f ∘ d.1)
      let instM : L[[N']][[Fin q]].Structure N' :=
        @Language.withConstantsStructure L[[N']] N' _ (Fin q) instC
      have hExp : @LHom.IsExpansionOn L[[N']] L[[N']][[Fin q]]
          (L[[N']].lhomWithConstants (Fin q)) N' _ instM :=
        @Language.withConstants_expansion L[[N']] N' _ (Fin q) instC
      rw [Formula.realize_equivSentence_symm N' _ (f ∘ d.1)]
      exact (@LHom.realize_onSentence L[[N']] L[[N']][[Fin q]] N' _ instM
        (L[[N']].lhomWithConstants (Fin q)) hExp τ).mpr hτ
    change S_of _ ∈ 𝒰; rw [huniv]; exact Filter.univ_mem
  have hsat : toTh.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro T₀ hT₀
    obtain ⟨⟨d, hdB₀⟩, hd⟩ :=
      𝒰.nonempty_of_mem ((Filter.biInter_finset_mem T₀).mpr fun σ hσ ↦ hT₀ hσ)
    let instC : (constantsOn (Fin q)).Structure N' := constantsOn.structure (f ∘ d)
    let instM : L[[N']][[Fin q]].Structure N' :=
      @Language.withConstantsStructure L[[N']] N' _ (Fin q) instC
    have hmod : @Theory.Model L[[N']][[Fin q]] N' instM (T₀ : L[[N']][[Fin q]].Theory) :=
      ⟨fun σ hσ ↦ (Formula.realize_equivSentence_symm N' σ (f ∘ d)).mp
        (Set.mem_iInter₂.mp hd σ hσ)⟩
    exact @Theory.Model.isSatisfiable L[[N']][[Fin q]] (T₀ : L[[N']][[Fin q]].Theory)
      N' inferInstance instM hmod
  have hmem_or : ∀ σ : L[[N']][[Fin q]].Sentence, σ ∈ toTh ∨ σ.not ∈ toTh := fun σ ↦ by
    have hcompl : S_of σ.not = (S_of σ)ᶜ := by
      ext d; simp only [S_of, Set.mem_ofPred_eq, Set.mem_compl_iff]
      let instC : (constantsOn (Fin q)).Structure N' := constantsOn.structure (f ∘ d.1)
      let instM : L[[N']][[Fin q]].Structure N' :=
        @Language.withConstantsStructure L[[N']] N' _ (Fin q) instC
      rw [Formula.realize_equivSentence_symm N' σ.not (f ∘ d.1),
        Formula.realize_equivSentence_symm N' σ (f ∘ d.1),
        @Sentence.realize_not L[[N']][[Fin q]] N' instM]
    rcases 𝒰.mem_or_compl_mem (S_of σ) with h | h
    · exact Or.inl h
    · exact Or.inr (by change S_of σ.not ∈ 𝒰; rw [hcompl]; exact h)
  refine ⟨⟨toTh, hsub, ⟨hsat, hmem_or⟩⟩, fun ψ hψ ↦ ?_, fun ψ hψ ↦ ?_⟩
  · change S_of (Formula.equivSentence ψ.toAmbient) ∈ 𝒰
    have hset : S_of (Formula.equivSentence ψ.toAmbient) = {d : ↥B₀ | ψ.Realize (f ∘ d.1)} := by
      ext d; simp [S_of]
    rw [hset]; exact h𝒰 (Filter.mem_generate_of_mem ⟨ψ, hψ, rfl⟩)
  · obtain ⟨⟨d, hdB₀⟩, hd⟩ := 𝒰.nonempty_of_mem hψ
    exact ⟨d, hdB₀, by simpa [S_of] using hd⟩

private theorem exists_morleySeq_in_pairExtPred {L : Language.{u, v}} {p q : ℕ}
    {M₀ N N' : Type (max u v)}
    [(pairExtLang L p q).Structure M₀] [(pairExtLang L p q).Structure N]
    [(pairExtLang L p q).Structure N']
    (e₁ : M₀ ↪ₑ[pairExtLang L p q] N) (e₂ : N ↪ₑ[pairExtLang L p q] N')
    (hsat₁ : RealizesTypesOverBaseUnionFinite (pairExtLang L p q) (Set.range e₁))
    (p_type : @Theory.CompleteType L[[N']]
      (@Language.completeTheory L[[N']] N'
        (@Language.withConstantsStructure L N' ((pairExtHom L p q).reduct N') N'
          (constantsOn.structure id))) (Fin q))
    (hp_fs : ∀ ψ : L[[N']].Formula (Fin q), Formula.equivSentence ψ ∈ p_type →
      ∃ d ∈ pairExtPred L p q M₀,
        @Formula.Realize L[[N']] N'
          (@Language.withConstantsStructure L N' ((pairExtHom L p q).reduct N') N'
            (constantsOn.structure id)) _ ψ (fun j ↦ e₂ (e₁ (d j)))) :
    let _ : L.Structure N' := (pairExtHom L p q).reduct N'
    ∃ b : ℕ → Fin q → N,
      (∀ n, b n ∈ pairExtPred L p q N) ∧
      p_type.IsMorleySeq (Set.range (e₂ ∘ e₁)) (fun n ↦ e₂ ∘ b n) := by
  classical
  let _ : L.Structure M₀ := (pairExtHom L p q).reduct M₀
  let _ : L.Structure N := (pairExtHom L p q).reduct N
  let _ : L.Structure N' := (pairExtHom L p q).reduct N'
  have _ : (pairExtHom L p q).IsExpansionOn N := LHom.isExpansionOn_reduct _ N
  let e₂L : N ↪ₑ[L] N' := pairExtReductEmbedding e₂
  let baseAt : ∀ n : ℕ, (Fin n → Fin q → N) → Set N :=
    fun n prev ↦ Set.range e₁ ∪ Set.range (fun s : Fin n × Fin q ↦ prev s.1 s.2)
  have hex_step : ∀ (n : ℕ) (prev : Fin n → Fin q → N), ∃ y : Fin q → N,
      y ∈ pairExtPred L p q N ∧
      ∀ ψ : L[[baseAt n prev]].Formula (Fin q),
        Formula.equivSentence
          ((L.lhomWithConstantsMap (fun x : baseAt n prev ↦ e₂ x.1)).onFormula ψ) ∈ p_type →
        ψ.Realize y := by
    intro n prev
    let A : Set N := baseAt n prev
    let F : Finset N := Finset.univ.image (fun s : Fin n × Fin q ↦ prev s.1 s.2)
    have hA_sub : A ⊆ Set.range e₁ ∪ (F : Set N) := by
      rintro x (hx | ⟨s, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩))
    let liftToN' : L[[A]].Formula (Fin q) → L[[N']].Formula (Fin q) :=
      (L.lhomWithConstantsMap (fun x : A ↦ e₂ x.1)).onFormula
    let toPairHom : L[[A]] →ᴸ (pairExtLang L p q)[[A]] :=
      (pairExtHom L p q).sumMap (LHom.id (constantsOn A))
    have _ : toPairHom.IsExpansionOn N :=
      LHom.sumMap_isExpansionOn (pairExtHom L p q) (LHom.id (constantsOn A)) N
    let relForm : (pairExtLang L p q)[[A]].Formula (Fin q) :=
      BoundedFormula.rel (Sum.inl (pairExtRel L p q)) (fun i ↦ Term.var (Sum.inl i))
    let Φ : Set ((pairExtLang L p q)[[A]].Formula (Fin q)) :=
      {relForm} ∪ {χ | ∃ ψ : L[[A]].Formula (Fin q),
        Formula.equivSentence (liftToN' ψ) ∈ p_type ∧ χ = toPairHom.onFormula ψ}
    obtain ⟨y, hy⟩ := hsat₁.realize_of_subset hA_sub Φ fun Δ hΔ ↦ by
      let Δ' := Δ.filter (fun χ ↦ ∃ ψ : L[[A]].Formula (Fin q),
        Formula.equivSentence (liftToN' ψ) ∈ p_type ∧ χ = toPairHom.onFormula ψ)
      let chooseΨ : Δ' → L[[A]].Formula (Fin q) :=
        fun χ ↦ Classical.choose (Finset.mem_filter.mp χ.2).2
      have hconj : Formula.equivSentence (Formula.iInf fun χ : Δ' ↦ liftToN' (chooseΨ χ)) ∈
          p_type := by
        obtain ⟨N'', aN'', haN''⟩ :=
          (L[[N']].completeTheory N').exists_modelType_is_realized_in p_type
        rw [← haN'', Theory.CompleteType.formula_mem_typeOf, Formula.realize_iInf]
        intro χ; rw [← Theory.CompleteType.formula_mem_typeOf (T :=
          L[[N']].completeTheory N'), haN'']
        exact (Classical.choose_spec (Finset.mem_filter.mp χ.2).2).1
      obtain ⟨d, hdB₀, hd_real⟩ := hp_fs _ hconj
      refine ⟨e₁ ∘ d, fun χ hχ ↦ ?_⟩
      rcases hΔ hχ with rfl | hpair
      · exact (pairExtPred_comp_iff e₁ d).mpr hdB₀
      · have hχ' : χ ∈ Δ' := Finset.mem_filter.mpr ⟨hχ, hpair⟩
        rw [(Classical.choose_spec (Finset.mem_filter.mp hχ').2).2, LHom.realize_onFormula]
        exact (realize_onFormula_lhomWithConstantsMap_elem e₂L
          (f := fun x : A ↦ e₂ x.1) (fun _ ↦ rfl)
          (chooseΨ ⟨χ, hχ'⟩) (e₁ ∘ d)).mp ((Formula.realize_iInf.mp hd_real) ⟨χ, hχ'⟩)
    exact ⟨y, hy relForm (Set.mem_union_left _ rfl), fun ψ hψ ↦
      (LHom.realize_onFormula toPairHom ψ).mp
        (hy (toPairHom.onFormula ψ) (Set.mem_union_right _ ⟨ψ, hψ, rfl⟩))⟩
  let seqPrefix : ∀ n : ℕ, Fin n → Fin q → N :=
    Nat.rec (fun i ↦ i.elim0) fun n prev ↦ Fin.snoc prev (Classical.choose (hex_step n prev))
  have hcoh : ∀ {m n : ℕ} (hmn : m ≤ n) (j : Fin m),
      seqPrefix n (Fin.castLE hmn j) = seqPrefix m j := by
    intro m n hmn; induction hmn with
    | refl => intro _; rfl
    | @step k hmk ih =>
      exact fun j ↦ (@Fin.snoc_castSucc k (fun _ ↦ Fin q → N) _ _ (Fin.castLE hmk j)).trans (ih j)
  let b (i : ℕ) : Fin q → N := seqPrefix (i + 1) (Fin.last i)
  refine ⟨b, fun n ↦ ?_, fun i ψ hψ ↦ ?_⟩
  · rw [show b n = Classical.choose (hex_step n (seqPrefix n)) from Fin.snoc_last _ _]
    exact (Classical.choose_spec (hex_step n (seqPrefix n))).1
  · let C : Set N' := Set.range (e₂ ∘ e₁) ∪ {m : N' | ∃ j < i, ∃ v : Fin q, e₂ (b j v) = m}
    have hC : ∀ x : C, ∃ y : baseAt i (seqPrefix i), e₂ y.1 = x.1 := by
      rintro ⟨m, ⟨m₀, rfl⟩ | ⟨j, hj, v, rfl⟩⟩
      · exact ⟨⟨e₁ m₀, Or.inl ⟨m₀, rfl⟩⟩, rfl⟩
      · exact ⟨⟨seqPrefix i ⟨j, hj⟩ v, Or.inr ⟨(⟨j, hj⟩, v), rfl⟩⟩,
          congrArg e₂ (congrFun (hcoh hj (Fin.last j)) v)⟩
    let invC : ↥C → ↥(baseAt i (seqPrefix i)) := fun x ↦ Classical.choose (hC x)
    let ψ₀ : L[[baseAt i (seqPrefix i)]].Formula (Fin q) :=
      (L.lhomWithConstantsMap invC).onFormula ψ
    have hcomp_eq : (L.lhomWithConstantsMap (fun x : baseAt i (seqPrefix i) ↦ e₂ x.1)).onFormula
        ψ₀ = ψ.toAmbient := by
      change ((L.lhomWithConstantsMap _).onBoundedFormula ∘
        (L.lhomWithConstantsMap invC).onBoundedFormula) ψ = _
      rw [← LHom.comp_onBoundedFormula]
      have hhom : (L.lhomWithConstantsMap (fun x : baseAt i (seqPrefix i) ↦ e₂ x.1)).comp
          (L.lhomWithConstantsMap invC) = L.lhomWithConstantsMap (Subtype.val : ↥C → N') := by
        ext n f
        · cases n with
          | zero =>
            cases f with
            | inl f => rfl
            | inr c => exact congrArg Sum.inr (Classical.choose_spec (hC c))
          | succ _ =>
            cases f with
            | inl f => rfl
            | inr c => exact isEmptyElim c
        · cases f with
          | inl r => rfl
          | inr r => exact isEmptyElim r
      rw [hhom, Formula.toAmbient_def]
      rfl
    have hψ₀_real : ψ₀.Realize (b i) := by
      rw [show b i = Classical.choose (hex_step i (seqPrefix i)) from Fin.snoc_last _ _]
      exact (Classical.choose_spec (hex_step i (seqPrefix i))).2 ψ₀ (hcomp_eq.symm ▸ hψ)
    have hN' := (realize_onFormula_lhomWithConstantsMap_elem e₂L
      (f := fun x : baseAt i (seqPrefix i) ↦ e₂ x.1) (fun _ ↦ rfl) ψ₀ (b i)).mpr hψ₀_real
    rwa [hcomp_eq, Formula.realize_toAmbient] at hN'

private theorem exists_morleySeq_orderDual {L : Language.{u, v}} {q : ℕ} {N' : Type w}
    [L.Structure N'] [Nonempty N']
    {p_type : (L[[N']].completeTheory N').CompleteType (Fin q)}
    {A S B : Set N'} (hp_inv : p_type.IsInvariantOver A) (hAS : A ⊆ S)
    (F₀ : Finset N') (hS_sub : S ⊆ B ∪ (F₀ : Set N'))
    (hsat₂ : RealizesTypesOverBaseUnionFinite L B) :
    ∃ c : ℕᵒᵈ → Fin q → N', p_type.IsMorleySeq S c := by
  classical
  have hex_u : ∀ (n : ℕ) (prev : Fin n → Fin q → N'),
      ∃ y : Fin q → N',
        ∀ ψ : L[[(S ∪ Set.range (fun s : Fin n × Fin q ↦ prev s.1 s.2) : Set N')]].Formula
          (Fin q), Formula.equivSentence ψ.toAmbient ∈ p_type → ψ.Realize y := by
    intro n prev
    let Au : Set N' := S ∪ Set.range (fun s : Fin n × Fin q ↦ prev s.1 s.2)
    let Fu : Finset N' := F₀ ∪ Finset.univ.image (fun s : Fin n × Fin q ↦ prev s.1 s.2)
    have hAu_sub : Au ⊆ B ∪ (Fu : Set N') := by
      rintro x (hxS | ⟨s, rfl⟩)
      · rcases hS_sub hxS with hxB | hxF₀
        · exact Or.inl hxB
        · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hxF₀)))
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)))
    let Φu : Set (L[[Au]].Formula (Fin q)) := {ψ | Formula.equivSentence ψ.toAmbient ∈ p_type}
    refine hsat₂.realize_of_subset hAu_sub Φu fun Δ hΔ ↦ ?_
    obtain ⟨N'', aN'', haN''⟩ :=
      (L[[N']].completeTheory N').exists_modelType_is_realized_in p_type
    let Ψ : L[[N']].Formula (Fin q) := Formula.iInf (fun ψ : Δ ↦ ψ.1.toAmbient)
    have hN'' : Ψ.Realize aN'' := by
      rw [Formula.realize_iInf]
      intro ψ
      rw [← Theory.CompleteType.formula_mem_typeOf (T := L[[N']].completeTheory N'), haN'']
      exact hΔ ψ.2
    obtain ⟨v, hv⟩ := (Formula.realize_exClosure _).mp
      ((realize_iff_of_model_completeTheory N' N'' Ψ.exClosure).mp
        ((Formula.realize_exClosure _).mpr ⟨fun x ↦ aN'' x.1,
          (BoundedFormula.realize_restrictFreeVar (f := id) aN'' fun _ ↦ rfl).mpr hN''⟩))
    let y : Fin q → N' := fun j ↦
      if hj : j ∈ Ψ.freeVarFinset then v ⟨j, hj⟩ else Classical.arbitrary N'
    have hy : Ψ.Realize y :=
      (BoundedFormula.realize_restrictFreeVar (f := id) y fun ⟨j, hj⟩ ↦ by simp [y, hj]).mp hv
    exact ⟨y, fun ψ hψ ↦ (Formula.realize_toAmbient ψ).mp ((Formula.realize_iInf.mp hy) ⟨ψ, hψ⟩)⟩
  let uPrefix : ∀ n : ℕ, Fin n → Fin q → N' :=
    Nat.rec (fun i ↦ i.elim0) fun n prev ↦ Fin.snoc prev (Classical.choose (hex_u n prev))
  have hu_coh : ∀ {m n : ℕ} (hmn : m ≤ n) (j : Fin m),
      uPrefix n (Fin.castLE hmn j) = uPrefix m j := by
    intro m n hmn; induction hmn with
    | refl => intro _; rfl
    | @step k hmk ih =>
      exact fun j ↦ (@Fin.snoc_castSucc k (fun _ ↦ Fin q → N') _ _ (Fin.castLE hmk j)).trans (ih j)
  let u (i : ℕ) : Fin q → N' := uPrefix (i + 1) (Fin.last i)
  have hu : p_type.IsMorleySeq S u := by
    intro i ψ hψ
    have hsub : S ∪ {m : N' | ∃ j < i, ∃ v : Fin q, u j v = m} ⊆
        S ∪ Set.range (fun s : Fin i × Fin q ↦ uPrefix i s.1 s.2) := by
      rintro m (hm | ⟨j, hj, v, rfl⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨(⟨j, hj⟩, v), congrFun (hu_coh hj (Fin.last j)) v⟩
    let ψ' := (L.lhomWithConstantsMap (Set.inclusion hsub)).onFormula ψ
    have hreal' : ψ'.Realize (u i) := by
      rw [show u i = Classical.choose (hex_u i (uPrefix i)) from Fin.snoc_last _ _]
      exact (Classical.choose_spec (hex_u i (uPrefix i))) ψ'
        ((Formula.toAmbient_onFormula_inclusion hsub ψ).symm ▸ hψ)
    simpa [ψ'] using hreal'
  have hu_ind : L.IsIndiscernibleSeq S u := hu.isIndiscernibleSeq hp_inv hAS
  let Inv (n : ℕ) (prev : Fin n → Fin q → N') : Prop :=
    L.SameTupleTypeOver S
      (fun s : Fin n × Fin q ↦ prev (Fin.rev s.1) s.2) (fun s : Fin n × Fin q ↦ u s.1.1 s.2)
  have hex_step : ∀ (n : ℕ) (prev : Fin n → Fin q → N'), Inv n prev →
      ∃ z : Fin q → N', Inv (n + 1) (Fin.snoc (α := fun _ ↦ Fin q → N') prev z) := by
    intro n prev hprev
    let An : Set N' := S ∪ Set.range (fun s : Fin n × Fin q ↦ prev s.1 s.2)
    let Fn : Finset N' := F₀ ∪ Finset.univ.image (fun s : Fin n × Fin q ↦ prev s.1 s.2)
    have hAn_sub : An ⊆ B ∪ (Fn : Set N') := by
      rintro x (hxS | ⟨s, rfl⟩)
      · rcases hS_sub hxS with hxB | hxF₀
        · exact Or.inl hxB
        · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hxF₀)))
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)))
    let instPrev : L[[S]].Formula ((Fin n × Fin q) ⊕ Fin q) → L[[An]].Formula (Fin q) := fun θ ↦
      ((L.lhomWithConstantsMap (Set.inclusion Set.subset_union_left)).onFormula θ).subst
        (Sum.elim (fun s ↦ (L.con (⟨prev (Fin.rev s.1) s.2,
          Or.inr ⟨(Fin.rev s.1, s.2), rfl⟩⟩ : An)).term) Term.var)
    have hinst : ∀ (θ : L[[S]].Formula ((Fin n × Fin q) ⊕ Fin q)) (z : Fin q → N'),
        (instPrev θ).Realize z ↔
          θ.Realize (Sum.elim (fun s : Fin n × Fin q ↦ prev (Fin.rev s.1) s.2) z) := fun θ z ↦ by
      rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize, LHom.realize_onFormula]
      exact Eq.to_iff (congrArg θ.Realize (by ext (_ | _) <;> simp))
    let uTail : Fin n × Fin q → N' := fun s ↦ u (s.1.1 + 1) s.2
    let Φ : Set (L[[An]].Formula (Fin q)) :=
      {χ | ∃ θ : L[[S]].Formula ((Fin n × Fin q) ⊕ Fin q),
        θ.Realize (Sum.elim uTail (u 0)) ∧ χ = instPrev θ}
    obtain ⟨z, hz⟩ := hsat₂.realize_of_subset hAn_sub Φ fun Δ hΔ ↦ by
      let chooseθ : Δ → L[[S]].Formula ((Fin n × Fin q) ⊕ Fin q) :=
        fun χ ↦ Classical.choose (hΔ χ.2)
      let Θ : L[[S]].Formula ((Fin n × Fin q) ⊕ Fin q) := Formula.iInf chooseθ
      have hΘ_u0 := (hu_ind n (fun i : Fin n ↦ i.1 + 1) (fun i : Fin n ↦ i.1)
        (fun _ _ h ↦ Nat.add_lt_add_right h 1) (fun _ _ h ↦ h) (Θ.iExs (Fin q))).mp
          (Formula.realize_iExs.mpr ⟨u 0, Formula.realize_iInf.mpr
            fun χ ↦ (Classical.choose_spec (hΔ χ.2)).1⟩)
      obtain ⟨z, hz⟩ := Formula.realize_iExs.mp ((hprev (Θ.iExs (Fin q))).mpr hΘ_u0)
      refine ⟨z, fun χ hχ ↦ ?_⟩
      rw [(Classical.choose_spec (hΔ hχ)).2, hinst]
      exact (Formula.realize_iInf.mp hz) ⟨χ, hχ⟩
    refine ⟨z, fun ψ ↦ ?_⟩
    let split : Fin (n + 1) × Fin q → (Fin n × Fin q) ⊕ Fin q :=
      fun s ↦ Fin.cases (Sum.inr s.2) (fun i ↦ Sum.inl (i, s.2)) s.1
    let θ : L[[S]].Formula ((Fin n × Fin q) ⊕ Fin q) := ψ.relabel split
    have hθ_p : θ.Realize (Sum.elim (fun s : Fin n × Fin q ↦ prev (Fin.rev s.1) s.2) z) ↔
        ψ.Realize (fun s : Fin (n + 1) × Fin q ↦
          Fin.snoc (α := fun _ ↦ Fin q → N') prev z (Fin.rev s.1) s.2) := by
      rw [Formula.realize_relabel]
      exact Eq.to_iff (congrArg ψ.Realize (by
        ext ⟨k, j⟩; exact Fin.cases (by simp [split]) (fun i ↦ by simp [split, Fin.rev_succ]) k))
    have hθ_u : θ.Realize (Sum.elim uTail (u 0)) ↔
        ψ.Realize (fun s : Fin (n + 1) × Fin q ↦ u s.1.1 s.2) := by
      rw [Formula.realize_relabel]
      exact Eq.to_iff (congrArg ψ.Realize (by
        ext ⟨k, j⟩; exact Fin.cases (by simp [split]) (fun i ↦ by simp [split, uTail]) k))
    rw [← hθ_p, ← hθ_u]
    refine ⟨fun hr ↦ ?_, fun hr ↦ (hinst θ z).mp (hz (instPrev θ) ⟨θ, hr, rfl⟩)⟩
    by_contra hnot
    exact (Formula.realize_not.mp
      ((hinst (∼θ) z).mp (hz (instPrev (∼θ)) ⟨∼θ, Formula.realize_not.mpr hnot, rfl⟩))) hr
  let seqState : ∀ n : ℕ, {prev : Fin n → Fin q → N' // Inv n prev} :=
    Nat.rec ⟨fun i ↦ i.elim0, fun ψ ↦ Eq.to_iff (congrArg ψ.Realize (funext fun s ↦ s.1.elim0))⟩
      fun n st ↦ ⟨Fin.snoc (α := fun _ ↦ Fin q → N') st.1 (Classical.choose (hex_step n st.1 st.2)),
        Classical.choose_spec (hex_step n st.1 st.2)⟩
  have hcoh : ∀ {m n : ℕ} (hmn : m ≤ n) (j : Fin m),
      (seqState n).1 (Fin.castLE hmn j) = (seqState m).1 j := by
    intro m n hmn; induction hmn with
    | refl => intro _; rfl
    | @step k hmk ih =>
      exact fun j ↦ (@Fin.snoc_castSucc k (fun _ ↦ Fin q → N') _ _
        (Fin.castLE hmk j)).trans (ih j)
  let cNat (n : ℕ) : Fin q → N' := (seqState (n + 1)).1 (Fin.last n)
  let c : ℕᵒᵈ → Fin q → N' := fun i ↦ cNat (OrderDual.ofDual i)
  have hc_eq : ∀ {M : ℕ} (j : Fin M), (seqState M).1 j = cNat j.1 := fun j ↦ by
    have h := hcoh j.2 (Fin.last j.1)
    have hj : Fin.castLE j.2 (Fin.last j.1) = j := Fin.ext rfl
    rwa [hj] at h
  refine ⟨c, fun i ψ hψ ↦ ?_⟩
  let C : Set N' := S ∪ {m : N' | ∃ j < i, ∃ v : Fin q, c j v = m}
  let ψ₀ : L.Formula (↥C ⊕ Fin q) := BoundedFormula.constantsVarsEquiv ψ
  let P : Finset ↥C := ψ₀.freeVarFinset.toLeft
  let d : ℕ := Fintype.card ↥P; let eP : ↥P ≃ Fin d := Fintype.equivFin ↥P
  let idx : ↥ψ₀.freeVarFinset → Fin q ⊕ Fin d := fun z ↦ match z with
    | ⟨Sum.inl x, hx⟩ => Sum.inr (eP ⟨x, Finset.mem_toLeft.mpr hx⟩)
    | ⟨Sum.inr v, _⟩ => Sum.inl v
  let φ : L.Formula (Fin q ⊕ Fin d) := ψ₀.restrictFreeVar idx
  let e_c : Fin d → N' := fun t ↦ (eP.symm t).1.1
  have hφ_c : ∀ y : Fin q → N', ψ.Realize y ↔ φ.Realize (Sum.elim y e_c) := fun y ↦
    (BoundedFormula.realize_constantsVarsEquiv (φ := ψ)).symm.trans
      (BoundedFormula.realize_restrictFreeVar (φ := ψ₀) (f := idx) (xs := default)
        (Sum.elim (fun x : C ↦ x.1) y)
        fun z ↦ by rcases z with ⟨_ | _, _⟩ <;> simp [idx, e_c]).symm
  have hφ_mem : Formula.equivSentence (φ.instParam e_c) ∈ p_type :=
    completeType_mem_of_imp_realize_aux p_type (fun y hy ↦
      (Formula.realize_instParam φ e_c).mpr ((hφ_c y).mp ((Formula.realize_toAmbient ψ).mp hy))) hψ
  let idxOf (t : Fin d) : ℕ :=
    if h : (eP.symm t).1.1 ∈ S then 0
    else OrderDual.ofDual (Classical.choose ((eP.symm t).1.2.resolve_left h))
  let M : ℕ := max (OrderDual.ofDual i) (Finset.univ.sup idxOf) + 1
  have hiM : OrderDual.ofDual i < M := Nat.lt_succ_of_le (le_max_left _ _)
  let k₀ : Fin M := Fin.rev ⟨OrderDual.ofDual i, hiM⟩
  have hk₀_c : (seqState M).1 (Fin.rev k₀) = c i := by simp [k₀, hc_eq, c]
  have hjM_of : ∀ (t : Fin d) (h : (eP.symm t).1.1 ∉ S),
      OrderDual.ofDual (Classical.choose ((eP.symm t).1.2.resolve_left h)) < M := fun t h ↦ by
    have hidx : OrderDual.ofDual (Classical.choose ((eP.symm t).1.2.resolve_left h)) = idxOf t := by
      simp [idxOf, h]
    rw [hidx]
    exact Nat.lt_succ_of_le
      ((Finset.le_sup (f := idxOf) (Finset.mem_univ t)).trans (le_max_right _ _))
  let e_u : Fin d → N' := fun t ↦
    if h : (eP.symm t).1.1 ∈ S then (eP.symm t).1.1
    else
      let hEx := (eP.symm t).1.2.resolve_left h
      u (Fin.rev (⟨OrderDual.ofDual (Classical.choose hEx), hjM_of t h⟩ : Fin M)).1
        (Classical.choose (Classical.choose_spec hEx).2)
  let termOf : Fin d → L[[S]].Term (Fin M × Fin q) := fun t ↦
    if h : (eP.symm t).1.1 ∈ S then (L.con (⟨(eP.symm t).1.1, h⟩ : S)).term
    else
      let hEx := (eP.symm t).1.2.resolve_left h
      Term.var (Fin.rev ⟨OrderDual.ofDual (Classical.choose hEx), hjM_of t h⟩,
        Classical.choose (Classical.choose_spec hEx).2)
  have hterm_c : ∀ t : Fin d,
      (termOf t).realize (fun s : Fin M × Fin q ↦ (seqState M).1 (Fin.rev s.1) s.2) = e_c t := by
    intro t; dsimp only [termOf, e_c]; split_ifs with h
    · simp
    · simp only [Term.realize_var, Fin.rev_rev, hc_eq]
      exact Classical.choose_spec (Classical.choose_spec ((eP.symm t).1.2.resolve_left h)).2
  have hterm_u : ∀ t : Fin d,
      (termOf t).realize (fun s : Fin M × Fin q ↦ u s.1.1 s.2) = e_u t := by
    intro t
    dsimp only [termOf, e_u]
    split_ifs with h
    · simp
    · rfl
  have htp_e : L.SameTupleTypeOver S e_c e_u := fun θ ↦ by
    have h1 : Formula.Realize (θ.subst termOf)
        (fun s : Fin M × Fin q ↦ (seqState M).1 (Fin.rev s.1) s.2) ↔ θ.Realize e_c := by
      rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize]
      exact Eq.to_iff (congrArg θ.Realize (funext hterm_c))
    have h2 : Formula.Realize (θ.subst termOf) (fun s : Fin M × Fin q ↦ u s.1.1 s.2) ↔
        θ.Realize e_u := by
      rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize]
      exact Eq.to_iff (congrArg θ.Realize (funext hterm_u))
    exact h1.symm.trans (((seqState M).2 (θ.subst termOf)).trans h2)
  have heu_mem : ∀ t : Fin d,
      e_u t ∈ (S ∪ {m : N' | ∃ l < k₀.1, ∃ v : Fin q, u l v = m} : Set N') := by
    intro t; dsimp only [e_u]; split_ifs with h
    · exact Or.inl h
    · right
      let hEx := (eP.symm t).1.2.resolve_left h
      have hlt : (Fin.rev (⟨OrderDual.ofDual (Classical.choose hEx), hjM_of t h⟩ : Fin M)).1 <
          k₀.1 := Fin.rev_lt_rev.mpr (Fin.mk_lt_mk.mpr (Classical.choose_spec hEx).1)
      exact ⟨_, hlt, Classical.choose (Classical.choose_spec hEx).2, rfl⟩
  have hφ_u : φ.Realize (Sum.elim (c i) e_c) ↔ φ.Realize (Sum.elim (u k₀.1) e_u) := by
    let θ : L[[S]].Formula (Fin M × Fin q) :=
      ((L.lhomWithConstants S).onFormula φ).subst (Sum.elim (fun v ↦ Term.var (k₀, v)) termOf)
    have h1 : θ.Realize (fun s : Fin M × Fin q ↦ (seqState M).1 (Fin.rev s.1) s.2) ↔
        φ.Realize (Sum.elim (c i) e_c) := by
      rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize, LHom.realize_onFormula]
      refine Eq.to_iff (congrArg φ.Realize ?_)
      ext (v | t)
      · simp [hk₀_c]
      · simp [hterm_c]
    have h2 : θ.Realize (fun s : Fin M × Fin q ↦ u s.1.1 s.2) ↔
        φ.Realize (Sum.elim (u k₀.1) e_u) := by
      rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize, LHom.realize_onFormula]
      refine Eq.to_iff (congrArg φ.Realize ?_)
      ext (v | t)
      · simp
      · simp [hterm_u]
    exact h1.symm.trans (((seqState M).2 θ).trans h2)
  rw [hφ_c, hφ_u, realize_instParam_iff_of_realizes_type (hu k₀.1) φ heu_mem]
  exact (hp_inv d φ e_c e_u (htp_e.mono hAS)).mp hφ_mem

private theorem false_of_distal_tower {L : Language.{u, v}} {p q : ℕ} {N' : Type (max u v)}
    [L.Structure N'] [Nonempty N'] (hdist : L.IsDistalIn N')
    {B₀_el M₀_img N_img B_N_el : Set N'}
    (hB₀_M₀ : B₀_el ⊆ M₀_img) (hM₀_N : M₀_img ⊆ N_img) (hB₀_BN : B₀_el ⊆ B_N_el)
    (a' a_N' : Fin p → N') (ha_N'_M₀ : ∀ i, a_N' i ∈ M₀_img) (dStar : Fin q → N')
    (ha'_tp : L.SameTupleTypeOver B_N_el a' a_N') (φ : L.Formula (Fin p ⊕ Fin q))
    (hsep : ¬ (φ.Realize (Sum.elim a' dStar) ↔ φ.Realize (Sum.elim a_N' dStar)))
    (p_type : (L[[N']].completeTheory N').CompleteType (Fin q))
    (hp_inv : p_type.IsInvariantOver B₀_el)
    (hp_ext : ∀ ψ : L[[N_img]].Formula (Fin q), ψ.Realize dStar →
      Formula.equivSentence ψ.toAmbient ∈ p_type)
    (b' : ℕ → Fin q → N') (hb'_BN : ∀ n j, b' n j ∈ B_N_el) (hb'_N : ∀ n j, b' n j ∈ N_img)
    (hb'_morley : p_type.IsMorleySeq M₀_img b') (c : ℕᵒᵈ → Fin q → N')
    (hc_morley : p_type.IsMorleySeq (N_img ∪ Set.range a' ∪ Set.range dStar) c) : False := by
  classical
  let I₁ := ULift.{max u v} ℕ; let I₂ := ULift.{max u v} ℕᵒᵈ
  let instLO₁ : LinearOrder I₁ := LinearOrder.lift' ULift.down ULift.down_injective
  let instLO₂ : LinearOrder I₂ := LinearOrder.lift' ULift.down ULift.down_injective
  have _ : NoMaxOrder I₁ := ⟨fun ⟨n⟩ ↦ ⟨⟨n + 1⟩, Nat.lt_succ_self n⟩⟩
  have _ : NoMinOrder I₂ := ⟨fun ⟨n⟩ ↦
    ⟨⟨OrderDual.toDual (OrderDual.ofDual n + 1)⟩, Nat.lt_succ_self (OrderDual.ofDual n)⟩⟩
  have _ : Nonempty I₁ := ⟨⟨0⟩⟩; have _ : Nonempty I₂ := ⟨⟨OrderDual.toDual 0⟩⟩
  let S : Set N' := N_img ∪ Set.range a' ∪ Set.range dStar
  let s : ((I₁ ⊕ₗ Unit) ⊕ₗ I₂) → Fin q → N' := fun x ↦ match ofLex x with
    | Sum.inl y => match ofLex y with | Sum.inl n => b' n.down | Sum.inr () => dStar
    | Sum.inr j => c j.down
  have hs_morley : p_type.IsMorleySeq M₀_img s := by
    intro x ψ hψ
    rcases hx : ofLex x with y | j
    · rcases hy : ofLex y with n | ⟨⟩
      · have hsub : M₀_img ∪ {m : N' | ∃ z < x, ∃ v : Fin q, s z v = m} ⊆
            M₀_img ∪ {m : N' | ∃ k < n.down, ∃ v : Fin q, b' k v = m} := by
          rintro m (hm | ⟨z, hz, v, rfl⟩); · exact Or.inl hm
          rcases hzx : ofLex z with z₁ | z₂ <;> rw [Sum.Lex.lt_def, hzx, hx] at hz
          · cases hz with
            | inl h =>
              rcases hz₁ : ofLex z₁ with k | ⟨⟩ <;> rw [Sum.Lex.lt_def, hz₁, hy] at h
              · cases h with | inl hlt => exact Or.inr ⟨k.down, hlt, v, by simp [s, hzx, hz₁]⟩
              · cases h
          · cases hz
        let ψ' := (L.lhomWithConstantsMap (Set.inclusion hsub)).onFormula ψ
        have hsx : s x = b' n.down := by simp [s, hx, hy]
        rw [hsx]
        simpa [ψ'] using hb'_morley n.down ψ'
          ((Formula.toAmbient_onFormula_inclusion hsub ψ).symm ▸ hψ)
      · have hsub : M₀_img ∪ {m : N' | ∃ z < x, ∃ v : Fin q, s z v = m} ⊆ N_img := by
          rintro m (hm | ⟨z, hz, v, rfl⟩); · exact hM₀_N hm
          rcases hzx : ofLex z with z₁ | z₂ <;> rw [Sum.Lex.lt_def, hzx, hx] at hz
          · cases hz with
            | inl h =>
              rcases hz₁ : ofLex z₁ with k | ⟨⟩ <;> rw [Sum.Lex.lt_def, hz₁, hy] at h
              · simpa [s, hzx, hz₁] using hb'_N k.down v
              · cases h with | inr hlt => exact False.elim (lt_irrefl () hlt)
          · cases hz
        let ψ' := (L.lhomWithConstantsMap (Set.inclusion hsub)).onFormula ψ
        have hψ'_mem : Formula.equivSentence ψ'.toAmbient ∈ p_type :=
          (Formula.toAmbient_onFormula_inclusion hsub ψ).symm ▸ hψ
        have hsx : s x = dStar := by simp [s, hx, hy]
        rw [hsx]
        have hreal' : ψ'.Realize dStar := by
          by_contra hnot
          have hneg := hp_ext (∼ψ') (Formula.realize_not.mpr hnot)
          rw [Formula.toAmbient_not] at hneg
          exact (p_type.not_mem_iff (Formula.equivSentence ψ'.toAmbient)).mp hneg hψ'_mem
        simpa [ψ'] using hreal'
    · have hsub : M₀_img ∪ {m : N' | ∃ z < x, ∃ v : Fin q, s z v = m} ⊆
          S ∪ {m : N' | ∃ j' < j.down, ∃ v : Fin q, c j' v = m} := by
        rintro m (hm | ⟨z, hz, v, rfl⟩); · exact Or.inl (Or.inl (Or.inl (hM₀_N hm)))
        rcases hzx : ofLex z with z₁ | z₂
        · rcases hz₁ : ofLex z₁ with k | ⟨⟩
          · exact Or.inl (Or.inl (Or.inl (by simpa [s, hzx, hz₁] using hb'_N k.down v)))
          · exact Or.inl (Or.inr ⟨v, by simp [s, hzx, hz₁]⟩)
        · rw [Sum.Lex.lt_def, hzx, hx] at hz
          cases hz with | inr h => exact Or.inr ⟨z₂.down, h, v, by simp [s, hzx]⟩
      let ψ' := (L.lhomWithConstantsMap (Set.inclusion hsub)).onFormula ψ
      have hsx : s x = c j.down := by simp [s, hx]
      rw [hsx]
      simpa [ψ'] using hc_morley j.down ψ'
        ((Formula.toAmbient_onFormula_inclusion hsub ψ).symm ▸ hψ)
  have hs_ind_M₀ : L.IsIndiscernibleSeq M₀_img s := hs_morley.isIndiscernibleSeq hp_inv hB₀_M₀
  have hb'_ind_M₀ : L.IsIndiscernibleSeq M₀_img b' := hb'_morley.isIndiscernibleSeq hp_inv hB₀_M₀
  have hmatch : ∀ {r t : ℕ} (fL : Fin r → ℕ) (fR : Fin t → ℕᵒᵈ) (fR' : Fin t → ℕ),
      StrictMono fL → StrictMono fR → StrictMono fR' →
      (∀ (i : Fin r) (k : Fin t), fL i < fR' k) →
      L.SameTupleTypeOver B₀_el
        (Sum.elim a' (Sum.elim (fun z : Fin r × Fin q ↦ b' (fL z.1) z.2)
          (fun z : Fin t × Fin q ↦ c (fR z.1) z.2)))
        (Sum.elim a_N' (Sum.elim (fun z : Fin r × Fin q ↦ b' (fL z.1) z.2)
          (fun z : Fin t × Fin q ↦ b' (fR' z.1) z.2))) := by
    intro r t; induction t with
    | zero =>
      intro fL fR fR' _ _ _ _ ψ
      let tf : Fin p ⊕ ((Fin r × Fin q) ⊕ (Fin 0 × Fin q)) → L[[B_N_el]].Term (Fin p) :=
        Sum.elim Term.var (Sum.elim (fun z ↦
          (L.con (⟨b' (fL z.1) z.2, hb'_BN (fL z.1) z.2⟩ : B_N_el)).term) fun z ↦ z.1.elim0)
      let θ : L[[B_N_el]].Formula (Fin p) :=
        ((L.lhomWithConstantsMap (Set.inclusion hB₀_BN)).onFormula ψ).subst tf
      have hθ : ∀ (a : Fin p → N') (g₀ : Fin 0 × Fin q → N'), θ.Realize a ↔
          ψ.Realize (Sum.elim a (Sum.elim (fun z : Fin r × Fin q ↦ b' (fL z.1) z.2) g₀)) := by
        intro a g₀
        rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
          LHom.realize_onFormula]
        refine Eq.to_iff (congrArg ψ.Realize ?_)
        ext (_ | (_ | z))
        · rfl
        · simp [tf]
        · exact z.1.elim0
      rw [← hθ a', ← hθ a_N']; exact ha'_tp θ
    | succ t ih =>
      intro fL fR fR' hfL hfR hfR' hlt
      have hprev := ih fL (fR ∘ Fin.castSucc) (fR' ∘ Fin.castSucc) hfL
        (hfR.comp Fin.strictMono_castSucc) (hfR'.comp Fin.strictMono_castSucc)
        fun i k ↦ hlt i k.castSucc
      let w₁ := Sum.elim a' (Sum.elim (fun z : Fin r × Fin q ↦ b' (fL z.1) z.2)
        (fun z : Fin t × Fin q ↦ c (fR z.1.castSucc) z.2))
      let w₂ := Sum.elim a_N' (Sum.elim (fun z : Fin r × Fin q ↦ b' (fL z.1) z.2)
        (fun z : Fin t × Fin q ↦ b' (fR' z.1.castSucc) z.2))
      have hsub₁ : B₀_el ∪ Set.range w₁ ⊆
          S ∪ {m : N' | ∃ j < fR (Fin.last t), ∃ v : Fin q, c j v = m} := by
        rintro m (hm | ⟨i | (z | z), rfl⟩)
        · exact Or.inl (Or.inl (Or.inl (hM₀_N (hB₀_M₀ hm))))
        · exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
        · exact Or.inl (Or.inl (Or.inl (hb'_N (fL z.1) z.2)))
        · exact Or.inr ⟨fR z.1.castSucc, hfR (Fin.castSucc_lt_last z.1), z.2, rfl⟩
      have hsub₂ : B₀_el ∪ Set.range w₂ ⊆
          M₀_img ∪ {m : N' | ∃ k < fR' (Fin.last t), ∃ v : Fin q, b' k v = m} := by
        rintro m (hm | ⟨i | (z | z), rfl⟩)
        · exact Or.inl (hB₀_M₀ hm)
        · exact Or.inl (ha_N'_M₀ i)
        · exact Or.inr ⟨fL z.1, hlt z.1 (Fin.last t), z.2, rfl⟩
        · exact Or.inr ⟨fR' z.1.castSucc, hfR' (Fin.castSucc_lt_last z.1), z.2, rfl⟩
      have hext := sameTupleTypeOver_morley_extend hp_inv hprev
        (fun ψ hψ ↦ by
          let ψ' := (L.lhomWithConstantsMap (Set.inclusion hsub₁)).onFormula ψ
          simpa [ψ'] using hc_morley (fR (Fin.last t)) ψ'
            ((Formula.toAmbient_onFormula_inclusion hsub₁ ψ).symm ▸ hψ))
        (fun ψ hψ ↦ by
          let ψ' := (L.lhomWithConstantsMap (Set.inclusion hsub₂)).onFormula ψ
          simpa [ψ'] using hb'_morley (fR' (Fin.last t)) ψ'
            ((Formula.toAmbient_onFormula_inclusion hsub₂ ψ).symm ▸ hψ))
      let rearr : Fin p ⊕ ((Fin r × Fin q) ⊕ (Fin (t + 1) × Fin q)) →
          (Fin p ⊕ ((Fin r × Fin q) ⊕ (Fin t × Fin q))) ⊕ Fin q :=
        Sum.elim (fun i ↦ Sum.inl (Sum.inl i)) (Sum.elim (fun z ↦ Sum.inl (Sum.inr (Sum.inl z)))
          (fun z ↦ Fin.lastCases (Sum.inr z.2)
            (fun k ↦ Sum.inl (Sum.inr (Sum.inr (k, z.2)))) z.1))
      have hcomp : L.SameTupleTypeOver B₀_el
          (Sum.elim w₁ (c (fR (Fin.last t))) ∘ rearr)
          (Sum.elim w₂ (b' (fR' (Fin.last t))) ∘ rearr) := hext.comp rearr
      have hL : Sum.elim w₁ (c (fR (Fin.last t))) ∘ rearr =
          Sum.elim a' (Sum.elim (fun z : Fin r × Fin q ↦ b' (fL z.1) z.2)
            (fun z : Fin (t + 1) × Fin q ↦ c (fR z.1) z.2)) := by
        ext (_ | (_ | ⟨k, _⟩))
        · rfl
        · rfl
        · exact Fin.lastCases (by simp [rearr]) (fun _ ↦ by simp [rearr, w₁]) k
      have hR : Sum.elim w₂ (b' (fR' (Fin.last t))) ∘ rearr =
          Sum.elim a_N' (Sum.elim (fun z : Fin r × Fin q ↦ b' (fL z.1) z.2)
            (fun z : Fin (t + 1) × Fin q ↦ b' (fR' z.1) z.2)) := by
        ext (_ | (_ | ⟨k, _⟩))
        · rfl
        · rfl
        · exact Fin.lastCases (by simp [rearr]) (fun _ ↦ by simp [rearr, w₂]) k
      rwa [hL, hR] at hcomp
  have hs_cut_canon : ∀ (n : ℕ) (f : Fin n → (I₁ ⊕ₗ I₂)), StrictMono f →
      L.SameTupleTypeOver (∅ : Set N')
        (Sum.elim a' (fun z : Fin n × Fin q ↦ (s ∘ distalCutEmbed) (f z.1) z.2))
        (Sum.elim a_N' (fun z : Fin n × Fin q ↦ b' z.1.1 z.2)) := by
    intro n f hf
    let isLeft : Fin n → Bool :=
      fun i ↦ match ofLex (f i) with | Sum.inl _ => true | Sum.inr _ => false
    let r : ℕ := (Finset.univ.filter fun i : Fin n ↦ isLeft i = true).card
    have hrn : r ≤ n := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ isLeft i = true)
    have hsplit : ∀ i : Fin n, isLeft i = true ↔ i.1 < r := by
      have hmono : ∀ i j : Fin n, i < j → isLeft j = true → isLeft i = true := by
        intro i j hij hj; have hlt := hf hij; dsimp only [isLeft] at hj ⊢
        rcases hfi : ofLex (f i) with _ | _ <;> rcases hfj : ofLex (f j) with _ | _
        · rfl
        · simp [hfj] at hj
        · rw [Sum.Lex.lt_def, hfi, hfj] at hlt; cases hlt
        · simp [hfj] at hj
      intro i; by_cases hi : isLeft i = true
      · simp only [hi, true_iff]
        have hle : (Finset.univ : Finset (Fin (i.1 + 1))).card ≤
            (Finset.univ.filter (fun k : Fin n ↦ isLeft k = true)).card := by
          refine Finset.card_le_card_of_injOn (fun k : Fin (i.1 + 1) ↦ (⟨k.1, by omega⟩ : Fin n))
            (fun k _ ↦ by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k.2) with hlt | heq
              · exact hmono ⟨k.1, by omega⟩ i (Fin.mk_lt_mk.mpr hlt) hi
              · have hki : (⟨k.1, by omega⟩ : Fin n) = i := Fin.ext heq
                rwa [hki])
            (fun k₁ _ k₂ _ h ↦ Fin.ext (Fin.mk.inj h))
        simpa [r] using hle
      · have hle : (Finset.univ.filter (fun k : Fin n ↦ isLeft k = true)).card ≤
            (Finset.range i.1).card := by
          refine Finset.card_le_card_of_injOn Fin.val (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; push Not at hge
          rcases Nat.lt_or_eq_of_le hge with hlt | heq
          · exact hi (hmono i k (Fin.mk_lt_mk.mpr hlt) hk)
          · have hik : i = k := Fin.ext heq
            rw [hik] at hi
            exact hi hk
        exact ⟨fun h ↦ (hi h).elim, fun hlt ↦ (not_le.mpr hlt (by simpa [r] using hle)).elim⟩
    let t : ℕ := n - r
    let fL : Fin r → ℕ := fun i ↦
      match ofLex (f ⟨i.1, lt_of_lt_of_le i.2 hrn⟩) with | Sum.inl k => k.down | Sum.inr _ => 0
    let fR : Fin t → ℕᵒᵈ := fun k ↦
      match ofLex (f ⟨r +
        k.1, by omega⟩) with | Sum.inl _ => OrderDual.toDual 0 | Sum.inr j => j.down
    have hfL_eq : ∀ i : Fin r, ofLex (f ⟨i.1, lt_of_lt_of_le i.2 hrn⟩) = Sum.inl ⟨fL i⟩ :=
      fun i ↦ by
      have hi := (hsplit ⟨i.1, lt_of_lt_of_le i.2 hrn⟩).mpr i.2; dsimp only [isLeft, fL] at hi ⊢
      cases h : ofLex (f ⟨i.1, lt_of_lt_of_le i.2 hrn⟩) with
      | inl _ => rfl
      | inr _ => simp [h] at hi
    have hfR_eq : ∀ k : Fin t, ofLex (f ⟨r + k.1, by omega⟩) = Sum.inr ⟨fR k⟩ := fun k ↦ by
      have hk : isLeft ⟨r + k.1, by omega⟩ ≠ true := fun ht ↦ by
        have hlt := (hsplit ⟨r + k.1, by omega⟩).mp ht; dsimp only at hlt; omega
      dsimp only [isLeft, fR] at hk ⊢
      cases h : ofLex (f ⟨r + k.1, by omega⟩) with
      | inl _ => simp [h] at hk
      | inr _ => rfl
    have hfL_mono : StrictMono fL := fun i₁ i₂ h ↦ by
      have hlt := hf (Fin.mk_lt_mk.mpr h : (⟨i₁.1, lt_of_lt_of_le i₁.2 hrn⟩ : Fin n) <
        ⟨i₂.1, lt_of_lt_of_le i₂.2 hrn⟩)
      rw [Sum.Lex.lt_def, hfL_eq i₁, hfL_eq i₂] at hlt; cases hlt with | inl h' => exact h'
    have hfR_mono : StrictMono fR := fun k₁ k₂ h ↦ by
      have hlt := hf (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left h r) :
        (⟨r + k₁.1, by omega⟩ : Fin n) < ⟨r + k₂.1, by omega⟩)
      rw [Sum.Lex.lt_def, hfR_eq k₁, hfR_eq k₂] at hlt; cases hlt with | inr h' => exact h'
    let baseR : ℕ := if h : 0 < r then fL ⟨r - 1, Nat.sub_lt h Nat.zero_lt_one⟩ + 1 else 0
    let fR' : Fin t → ℕ := fun k ↦ baseR + k.1
    have hlt_LR : ∀ (i : Fin r) (k : Fin t), fL i < fR' k := fun i k ↦ by
      have hrpos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
      have hle : fL i ≤ fL ⟨r - 1, Nat.sub_lt hrpos Nat.zero_lt_one⟩ :=
        hfL_mono.monotone (show i ≤ ⟨r - 1, Nat.sub_lt hrpos Nat.zero_lt_one⟩ from
          Nat.le_sub_one_of_lt i.2)
      dsimp only [fR', baseR]; rw [dite_eq_left hrpos]; omega
    let g : Fin n → ℕ := fun i ↦
      if hi : i.1 < r then fL ⟨i.1, hi⟩ else fR' ⟨i.1 - r, by omega⟩
    have hg_mono : StrictMono g := fun i₁ i₂ h ↦ by
      dsimp only [g]; split_ifs with h1 h2 h2
      · exact hfL_mono (Fin.mk_lt_mk.mpr h)
      · exact hlt_LR ⟨i₁.1, h1⟩ ⟨i₂.1 - r, by omega⟩
      · omega
      · dsimp only [fR']; exact Nat.add_lt_add_left (by omega) baseR
    let pack : Fin p ⊕ (Fin n × Fin q) → Fin p ⊕ ((Fin r × Fin q) ⊕ (Fin t × Fin q)) :=
      Sum.elim Sum.inl fun z ↦ if hz : z.1.1 < r then Sum.inr (Sum.inl (⟨z.1.1, hz⟩, z.2))
        else Sum.inr (Sum.inr (⟨z.1.1 - r, by omega⟩, z.2))
    have hcomp1 := ((hmatch fL fR fR' hfL_mono hfR_mono (fun _ _ h ↦ Nat.add_lt_add_left h baseR)
      hlt_LR).mono (Set.empty_subset _)).comp pack
    have hL1 : Sum.elim a' (Sum.elim (fun z : Fin r × Fin q ↦ b' (fL z.1) z.2)
          (fun z : Fin t × Fin q ↦ c (fR z.1) z.2)) ∘ pack =
        Sum.elim a' (fun z : Fin n × Fin q ↦ (s ∘ distalCutEmbed) (f z.1) z.2) := by
      ext (i | ⟨k, v⟩); · rfl
      dsimp only [Function.comp_apply, pack, Sum.elim_inr]; split_ifs with hk
      · simp [s, distalCutEmbed_def, hfL_eq ⟨k.1, hk⟩]
      · have hsub_eq : (⟨r + (k.1 - r), by omega⟩ : Fin n) = k :=
          Fin.ext (Nat.add_sub_of_le (not_lt.mp hk))
        have heq : ofLex (f k) = Sum.inr ⟨fR ⟨k.1 - r, by omega⟩⟩ :=
          (congrArg (fun x ↦ ofLex (f x)) hsub_eq.symm).trans (hfR_eq ⟨k.1 - r, by omega⟩)
        simp [s, distalCutEmbed_def, heq]
    have hR1 : Sum.elim a_N' (Sum.elim (fun z : Fin r × Fin q ↦ b' (fL z.1) z.2)
          (fun z : Fin t × Fin q ↦ b' (fR' z.1) z.2)) ∘ pack =
        Sum.elim a_N' (fun z : Fin n × Fin q ↦ b' (g z.1) z.2) := by
      ext (i | ⟨k, v⟩)
      · rfl
      · dsimp only [Function.comp_apply, pack, g, Sum.elim_inr]; split_ifs <;> rfl
    rw [hL1, hR1] at hcomp1
    refine hcomp1.trans fun ψ ↦ ?_
    let ψ' : L[[M₀_img]].Formula (Fin n × Fin q) :=
      ((L.lhomWithConstantsMap (Set.inclusion (Set.empty_subset M₀_img))).onFormula ψ).subst
        (Sum.elim (fun i ↦ (L.con (⟨a_N' i, ha_N'_M₀ i⟩ : M₀_img)).term) Term.var)
    have hψ' : ∀ w : Fin n × Fin q → N', ψ'.Realize w ↔ ψ.Realize (Sum.elim a_N' w) := fun w ↦ by
      rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize, LHom.realize_onFormula]
      exact Eq.to_iff (congrArg ψ.Realize (by ext (_ | _) <;> simp))
    rw [← hψ', ← hψ']
    exact hb'_ind_M₀ n g (fun i : Fin n ↦ i.1) hg_mono (fun _ _ h ↦ h) ψ'
  have hs_cut_ind : L.IsIndiscernibleSeq (Set.range a') (s ∘ distalCutEmbed) :=
    fun n f g hf hg ψ ↦ by
    let ψ₀ : L.Formula (↥(Set.range a') ⊕ (Fin n × Fin q)) := BoundedFormula.constantsVarsEquiv ψ
    let θ : L[[(∅ : Set N')]].Formula (Fin p ⊕ (Fin n × Fin q)) :=
      (L.lhomWithConstants (∅ : Set N')).onFormula
        (Formula.relabel
          (Sum.elim (fun x : Set.range a' ↦ Sum.inl (Classical.choose (Set.mem_range.mp x.2)))
            Sum.inr) ψ₀)
    have hθ : ∀ w : Fin n × Fin q → N', θ.Realize (Sum.elim a' w) ↔ ψ.Realize w := fun w ↦ by
      rw [LHom.realize_onFormula, Formula.realize_relabel]
      refine (Eq.to_iff (congrArg ψ₀.Realize ?_)).trans
        (BoundedFormula.realize_constantsVarsEquiv (φ := ψ))
      ext (x | _)
      · exact Classical.choose_spec (Set.mem_range.mp x.2)
      · rfl
    rw [← hθ, ← hθ]
    exact ((hs_cut_canon n f hf).trans (hs_cut_canon n g hg).symm) θ
  have hs_ind_a' : L.IsIndiscernibleSeq (Set.range a') s :=
    hdist q I₁ I₂ (Set.range a') s (hs_ind_M₀.mono_params (Set.empty_subset _)) hs_cut_ind
  let x₀ : (I₁ ⊕ₗ Unit) ⊕ₗ I₂ := toLex (Sum.inl (toLex (Sum.inl ⟨0⟩)))
  let x_cut : (I₁ ⊕ₗ Unit) ⊕ₗ I₂ := toLex (Sum.inl (toLex (Sum.inr ())))
  have hreal_inst : ∀ {A : Set N'} (u : Fin p → N') (hu : ∀ i, u i ∈ A) {y₁ y₂ : Fin q → N'},
      L.SameTupleTypeOver A y₁ y₂ → (φ.Realize (Sum.elim u y₁) ↔ φ.Realize (Sum.elim u y₂)) := by
    intro A u hu y₁ y₂ htp
    let ψ : L[[A]].Formula (Fin q) := ((L.lhomWithConstants A).onFormula φ).subst
      (Sum.elim (fun i ↦ (L.con (⟨u i, hu i⟩ : A)).term) Term.var)
    have hψ : ∀ y : Fin q → N', ψ.Realize y ↔ φ.Realize (Sum.elim u y) := fun y ↦ by
      rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize, LHom.realize_onFormula]
      exact Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> simp))
    simpa [hψ] using htp ψ
  have h1 : φ.Realize (Sum.elim a' (b' 0)) ↔ φ.Realize (Sum.elim a' dStar) :=
    hreal_inst (A := Set.range a') a' (fun i ↦ ⟨i, rfl⟩) (hs_ind_a'.sameTupleTypeOver x₀ x_cut)
  have h2 : φ.Realize (Sum.elim a_N' (b' 0)) ↔ φ.Realize (Sum.elim a_N' dStar) :=
    hreal_inst a_N' ha_N'_M₀ (hs_ind_M₀.sameTupleTypeOver x₀ x_cut)
  have h3 : φ.Realize (Sum.elim a' (b' 0)) ↔ φ.Realize (Sum.elim a_N' (b' 0)) := by
    let ψ : L[[B_N_el]].Formula (Fin p) := ((L.lhomWithConstants B_N_el).onFormula φ).subst
      (Sum.elim Term.var (fun j ↦ (L.con (⟨b' 0 j, hb'_BN 0 j⟩ : B_N_el)).term))
    have hψ : ∀ a : Fin p → N', ψ.Realize a ↔ φ.Realize (Sum.elim a (b' 0)) := fun a ↦ by
      rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize, LHom.realize_onFormula]
      exact Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> simp))
    simpa [hψ] using ha'_tp ψ
  exact hsep (h1.symm.trans (h3.trans h2))

end PrivateHelpers

/-! ### 3. Simon's Strong Honest Definition Theorem -/

section MainTheorem

/-- **Strong Honest Definition in a Saturated Pair Extension (Simon)**: for any distal `L`-theory
`T`, any partitioned formula `φ : L.Formula (Fin p ⊕ Fin q)`, and any pair `(M₀, B₀)` whose
`L`-reduct models `T` with `B₀` nonempty, there exist an elementary extension
`e : M₀ ↪ₑ[pairExtLang L p q] N`, an `L`-formula `θ(x; y₀, …, yᵣ)`, and parameters
`bStar : Fin (r + 1) → Fin q → N` in `pairExtPred N` such that `N ⊨ θ(e ∘ a₀; bStar)` and every
`a' : Fin p → N` satisfying `θ(a'; bStar)` agrees with `e ∘ a₀` on `φ(-; e ∘ d)` for all
`d ∈ B₀`. -/
theorem exists_strongHonestDef_in_saturated_extension
    {L : Language.{u, v}} {T : L.Theory}
    (hdist : ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N], N ⊨ T → L.IsDistalIn N)
    {p q : ℕ} (φ : L.Formula (Fin p ⊕ Fin q))
    (M₀ : Type (max u v)) [(pairExtLang L p q).Structure M₀] [Nonempty M₀]
    (hM₀T : @Theory.Model L M₀ ((pairExtHom L p q).reduct M₀) T)
    (hB₀ : (pairExtPred L p q M₀).Nonempty) :
    ∃ (N : Type (max u v)) (_ : (pairExtLang L p q).Structure N)
      (e : M₀ ↪ₑ[pairExtLang L p q] N)
      (r : ℕ) (θ : L.Formula (Fin p ⊕ (Fin (r + 1) × Fin q)))
      (bStar : Fin (r + 1) → Fin q → N),
      (∀ j, bStar j ∈ pairExtPred L p q N) ∧
      @Formula.Realize L N ((pairExtHom L p q).reduct N) _ θ
        (Sum.elim (fun i ↦ e (pairExtParam L p q M₀ i)) (fun s ↦ bStar s.1 s.2)) ∧
      ∀ (a' : Fin p → N) (d : Fin q → M₀),
        d ∈ pairExtPred L p q M₀ →
        @Formula.Realize L N ((pairExtHom L p q).reduct N) _ θ
          (Sum.elim a' (fun s ↦ bStar s.1 s.2)) →
        (@Formula.Realize L N ((pairExtHom L p q).reduct N) _ φ
          (Sum.elim a' (e ∘ d)) ↔
         @Formula.Realize L N ((pairExtHom L p q).reduct N) _ φ
          (Sum.elim (fun i ↦ e (pairExtParam L p q M₀ i)) (e ∘ d))) := by
  classical
  obtain ⟨N, instN, e₁, hsat₁⟩ :=
    exists_elementaryEmbedding_realize_over_base_union_finite (pairExtLang L p q) M₀
  have _ : Nonempty N := ⟨e₁ (Classical.arbitrary M₀)⟩
  obtain ⟨N', instN', e₂, hsat₂⟩ :=
    exists_elementaryEmbedding_realize_over_base_union_finite (pairExtLang L p q) N
  have _ : Nonempty N' := ⟨e₂ (Classical.arbitrary N)⟩
  have hsat₂_L : @RealizesTypesOverBaseUnionFinite L N' ((pairExtHom L p q).reduct N')
      (Set.range e₂) :=
    hsat₂.reduct (pairExtHom L p q)
  let _ : L.Structure M₀ := (pairExtHom L p q).reduct M₀
  let _ : L.Structure N := (pairExtHom L p q).reduct N
  let _ : L.Structure N' := (pairExtHom L p q).reduct N'
  let e₁L : M₀ ↪ₑ[L] N := pairExtReductEmbedding e₁
  let e₂L : N ↪ₑ[L] N' := pairExtReductEmbedding e₂
  have hdist_N' : L.IsDistalIn N' := hdist N' ⟨fun σ hσ ↦
    (e₂L.map_sentence σ).mp ((e₁L.map_sentence σ).mp (hM₀T.realize_of_mem σ hσ))⟩
  by_contra hno
  have hcontra : ∀ (r : ℕ) (θ : L.Formula (Fin p ⊕ (Fin (r + 1) × Fin q)))
      (bStar : Fin (r + 1) → Fin q → N), (∀ j, bStar j ∈ pairExtPred L p q N) →
      θ.Realize (Sum.elim (fun i ↦ e₁ (pairExtParam L p q M₀ i)) (fun s ↦ bStar s.1 s.2)) →
      ∃ (a' : Fin p → N) (d : Fin q → M₀), d ∈ pairExtPred L p q M₀ ∧
        θ.Realize (Sum.elim a' (fun s ↦ bStar s.1 s.2)) ∧
        ¬ (φ.Realize (Sum.elim a' (e₁ ∘ d)) ↔
           φ.Realize (Sum.elim (fun i ↦ e₁ (pairExtParam L p q M₀ i)) (e₁ ∘ d))) := by
    intro r θ bStar hbStar hθ; by_contra hok; push Not at hok
    exact hno ⟨N, instN, e₁, r, θ, bStar, hbStar, hθ, fun a' d hd hθa' ↦ hok a' d hd hθa'⟩
  let a₀ : Fin p → M₀ := pairExtParam L p q M₀
  let a_N : Fin p → N := fun i ↦ e₁ (a₀ i)
  let a_N' : Fin p → N' := fun i ↦ e₂ (a_N i)
  let N_img : Set N' := Set.range e₂
  let M₀_img : Set N' := Set.range (e₂ ∘ e₁)
  let B₀_el : Set N' := {m : N' | ∃ d ∈ pairExtPred L p q M₀, ∃ j : Fin q, e₂ (e₁ (d j)) = m}
  let B_N_el : Set N' := {m : N' | ∃ b ∈ pairExtPred L p q N, ∃ j : Fin q, e₂ (b j) = m}
  have hB₀_M₀ : B₀_el ⊆ M₀_img := by rintro _ ⟨d, _, j, rfl⟩; exact ⟨d j, rfl⟩
  have hM₀_N : M₀_img ⊆ N_img := by rintro _ ⟨m₀, rfl⟩; exact ⟨e₁ m₀, rfl⟩
  have hB₀_BN : B₀_el ⊆ B_N_el := by
    rintro _ ⟨d, hd, j, rfl⟩; exact ⟨e₁ ∘ d, (pairExtPred_comp_iff e₁ d).mpr hd, j, rfl⟩
  have hBN_N : B_N_el ⊆ N_img := by rintro _ ⟨b, _, j, rfl⟩; exact ⟨b j, rfl⟩
  let liftBN : L[[B_N_el]].Formula (Fin p) → L[[N_img]].Formula (Fin p ⊕ Fin q) :=
    fun ψ ↦ ((L.lhomWithConstantsMap (Set.inclusion hBN_N)).onFormula ψ).relabel Sum.inl
  let sepRhs : L[[N_img]].Formula (Fin p ⊕ Fin q) :=
    ((L.lhomWithConstants N_img).onFormula φ).subst
      (Sum.elim (fun i ↦ (L.con (⟨a_N' i, ⟨a_N i, rfl⟩⟩ : N_img)).term)
        (fun j ↦ Term.var (Sum.inr j)))
  let sepForm : L[[N_img]].Formula (Fin p ⊕ Fin q) :=
    ∼(((L.lhomWithConstants N_img).onFormula φ).iff sepRhs)
  have hsepForm : ∀ (x : Fin p → N') (y : Fin q → N'), sepForm.Realize (Sum.elim x y) ↔
      ¬ (φ.Realize (Sum.elim x y) ↔ φ.Realize (Sum.elim a_N' y)) := fun x y ↦ by
    simp only [sepForm, Formula.realize_not, Formula.realize_iff, LHom.realize_onFormula]
    have hsub : sepRhs.Realize (Sum.elim x y) ↔ φ.Realize (Sum.elim a_N' y) := by
      rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize, LHom.realize_onFormula]
      exact Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> simp))
    rw [hsub]
  let pairType : Set (L[[N_img]].Formula (Fin p ⊕ Fin q)) :=
    {χ | ∃ ψ : L[[B_N_el]].Formula (Fin p), ψ.Realize a_N' ∧ χ = liftBN ψ} ∪ {sepForm} ∪
    {χ | ∃ ψ : L[[N_img]].Formula (Fin q),
      (∀ d ∈ pairExtPred L p q M₀, ψ.Realize (fun j ↦ e₂ (e₁ (d j)))) ∧ χ = ψ.relabel Sum.inr}
  have hN_img_sub : N_img ⊆ Set.range e₂ ∪ ((∅ : Finset N') : Set N') := Set.subset_union_left
  obtain ⟨xy, hxy⟩ := hsat₂_L.realize_of_subset hN_img_sub pairType fun Δ hΔ ↦ by
    let Δ₁ := Δ.filter (fun χ ↦ ∃ ψ : L[[B_N_el]].Formula (Fin p), ψ.Realize a_N' ∧ χ = liftBN ψ)
    let chooseΨ : Δ₁ → L[[B_N_el]].Formula (Fin p) :=
      fun χ ↦ Classical.choose (Finset.mem_filter.mp χ.2).2
    let Ψ : L[[B_N_el]].Formula (Fin p) := Formula.iInf chooseΨ
    have hΨ_real : Ψ.Realize a_N' :=
      Formula.realize_iInf.mpr fun χ ↦ (Classical.choose_spec (Finset.mem_filter.mp χ.2).2).1
    let Ψ₀ : L.Formula (↥B_N_el ⊕ Fin p) := BoundedFormula.constantsVarsEquiv Ψ
    let S_c : Finset ↥B_N_el := Ψ₀.freeVarFinset.toLeft
    let m : ℕ := Fintype.card ↥S_c; let eS : ↥S_c ≃ Fin m := Fintype.equivFin ↥S_c
    obtain ⟨d₀, hd₀⟩ := hB₀
    let bStar : Fin (m + 1) → Fin q → N :=
      Fin.snoc (α := fun _ ↦ Fin q → N) (fun t : Fin m ↦ Classical.choose (eS.symm t).1.2) (e₁ ∘ d₀)
    have hbStar : ∀ j : Fin (m + 1), bStar j ∈ pairExtPred L p q N :=
      Fin.lastCases (by simpa [bStar] using (pairExtPred_comp_iff e₁ d₀).mpr hd₀)
        fun t ↦ by simpa [bStar] using (Classical.choose_spec (eS.symm t).1.2).1
    let jOf (t : Fin m) : Fin q := Classical.choose (Classical.choose_spec (eS.symm t).1.2).2
    let idx : ↥Ψ₀.freeVarFinset → Fin p ⊕ (Fin (m + 1) × Fin q) := fun z ↦ match z with
      | ⟨Sum.inl x, hx⟩ => let t := eS ⟨x, Finset.mem_toLeft.mpr hx⟩; Sum.inr (t.castSucc, jOf t)
      | ⟨Sum.inr i, _⟩ => Sum.inl i
    let θ : L.Formula (Fin p ⊕ (Fin (m + 1) × Fin q)) := Ψ₀.restrictFreeVar idx
    have hθ_iff : ∀ x : Fin p → N',
        θ.Realize (Sum.elim x (fun s : Fin (m + 1) × Fin q ↦ e₂ (bStar s.1 s.2))) ↔
          Ψ.Realize x := fun x ↦
      (BoundedFormula.realize_restrictFreeVar (φ := Ψ₀) (f := idx) (xs := default)
        (Sum.elim (fun c : B_N_el ↦ c.1) x) fun z ↦ by
          rcases z with ⟨c | i, h⟩
          · dsimp only [idx, Sum.elim_inr]
            let t : Fin m := eS ⟨c, Finset.mem_toLeft.mpr h⟩
            have hcoord : e₂ (bStar t.castSucc (jOf t)) = (eS.symm t).1.1 := by
              dsimp only [bStar, jOf]
              rw [Fin.snoc_castSucc]
              exact Classical.choose_spec (Classical.choose_spec (eS.symm t).1.2).2
            simpa [t] using hcoord
          · rfl).trans (BoundedFormula.realize_constantsVarsEquiv (φ := Ψ))
    have hθ_N : θ.Realize (Sum.elim a_N (fun s ↦ bStar s.1 s.2)) :=
      (e₂L.map_formula θ _).mp (by
        rw [show e₂L ∘ Sum.elim a_N (fun s : Fin (m + 1) × Fin q ↦ bStar s.1 s.2) =
            Sum.elim a_N' (fun s : Fin (m + 1) × Fin q ↦ e₂ (bStar s.1 s.2)) by
              ext (_ | _) <;> simp [e₂L, a_N'], hθ_iff]
        exact hΨ_real)
    obtain ⟨a_wit, d, hdB₀, hθ_wit, hsep_wit⟩ := hcontra m θ bStar hbStar hθ_N
    refine ⟨Sum.elim (e₂ ∘ a_wit) (fun j ↦ e₂ (e₁ (d j))), fun χ hχ ↦ ?_⟩
    rcases hΔ hχ with (h1 | rfl) | ⟨ψ, hψ_all, rfl⟩
    · have hχ₁ : χ ∈ Δ₁ := Finset.mem_filter.mpr ⟨hχ, h1⟩
      rw [(Classical.choose_spec (Finset.mem_filter.mp hχ₁).2).2]
      dsimp only [liftBN]; rw [Formula.realize_relabel, LHom.realize_onFormula]
      have hΨ_wit : Ψ.Realize (e₂ ∘ a_wit) := (hθ_iff _).mp (by
        rw [show Sum.elim (e₂ ∘ a_wit) (fun s : Fin (m + 1) × Fin q ↦ e₂ (bStar s.1 s.2)) =
            e₂L ∘ Sum.elim a_wit (fun s : Fin (m + 1) × Fin q ↦ bStar s.1 s.2) by
              ext (_ | _) <;> simp [e₂L],
          e₂L.map_formula]
        exact hθ_wit)
      exact (Formula.realize_iInf.mp hΨ_wit) ⟨χ, hχ₁⟩
    · rw [hsepForm,
        show Sum.elim (e₂ ∘ a_wit) (fun j ↦ e₂ (e₁ (d j))) =
          e₂L ∘ Sum.elim a_wit (e₁ ∘ d) by ext (_ | _) <;> simp [e₂L],
        show Sum.elim a_N' (fun j ↦ e₂ (e₁ (d j))) =
          e₂L ∘ Sum.elim a_N (e₁ ∘ d) by ext (_ | _) <;> simp [e₂L, a_N'],
        e₂L.map_formula, e₂L.map_formula]
      exact hsep_wit
    · rw [Formula.realize_relabel]; exact hψ_all d hdB₀
  let a' : Fin p → N' := xy ∘ Sum.inl; let dStar : Fin q → N' := xy ∘ Sum.inr
  have hxy_eq : Sum.elim a' dStar = xy := by ext (_ | _) <;> rfl
  have hP1 : L.SameTupleTypeOver B_N_el a' a_N' := fun ψ ↦ by
    refine ⟨fun hreal ↦ ?_, fun hreal ↦ ?_⟩
    · by_contra hnot
      have hneg := hxy (liftBN (∼ψ))
        (Set.mem_union_left _ (Set.mem_union_left _ ⟨∼ψ, Formula.realize_not.mpr hnot, rfl⟩))
      rw [← hxy_eq] at hneg; dsimp only [liftBN] at hneg
      rw [Formula.realize_relabel, LHom.realize_onFormula] at hneg
      exact (Formula.realize_not.mp hneg) hreal
    · have hpos := hxy (liftBN ψ)
        (Set.mem_union_left _ (Set.mem_union_left _ ⟨ψ, hreal, rfl⟩))
      rw [← hxy_eq] at hpos; dsimp only [liftBN] at hpos
      rwa [Formula.realize_relabel, LHom.realize_onFormula] at hpos
  have hP2 : ¬ (φ.Realize (Sum.elim a' dStar) ↔ φ.Realize (Sum.elim a_N' dStar)) := by
    have h := hxy sepForm (Set.mem_union_left _ (Set.mem_union_right _ rfl))
    rwa [← hxy_eq, hsepForm] at h
  have hP3 : ∀ ψ : L[[N_img]].Formula (Fin q), ψ.Realize dStar →
      ∃ d ∈ pairExtPred L p q M₀, ψ.Realize (fun j ↦ e₂ (e₁ (d j))) := by
    intro ψ hψ; by_contra hnone; push Not at hnone
    have hneg := hxy (Formula.relabel Sum.inr (∼ψ))
      (Set.mem_union_right _ ⟨∼ψ, fun d hd ↦ Formula.realize_not.mpr (hnone d hd), rfl⟩)
    rw [← hxy_eq, Formula.realize_relabel] at hneg
    exact (Formula.realize_not.mp hneg) hψ
  obtain ⟨p_type, hp_ext, hp_fs⟩ :=
    exists_ultrafilter_coheir (fun m : M₀ ↦ e₂ (e₁ m)) (pairExtPred L p q M₀) dStar hP3
  have hp_inv : p_type.IsInvariantOver B₀_el :=
    (show p_type.IsCoheirOver B₀_el from fun ψ hψ ↦ by
      obtain ⟨d, hd, hr⟩ := hp_fs ψ hψ; exact ⟨fun j ↦ e₂ (e₁ (d j)), fun j ↦ ⟨d, hd, j, rfl⟩, hr⟩
    ).isInvariantOver
  obtain ⟨b, hb_pred, hb'_morley⟩ :=
    exists_morleySeq_in_pairExtPred e₁ e₂ hsat₁ p_type hp_fs
  let S : Set N' := N_img ∪ Set.range a' ∪ Set.range dStar
  let F₀ : Finset N' := Finset.univ.image a' ∪ Finset.univ.image dStar
  have hS_sub : S ⊆ Set.range e₂ ∪ (F₀ : Set N') := by
    rintro x ((hxN | ⟨i, rfl⟩) | ⟨j, rfl⟩)
    · exact Or.inl hxN
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
  obtain ⟨c, hc_morley⟩ := exists_morleySeq_orderDual hp_inv
    ((hB₀_M₀.trans hM₀_N).trans (Set.subset_union_left.trans Set.subset_union_left))
    F₀ hS_sub hsat₂_L
  exact false_of_distal_tower hdist_N' hB₀_M₀ hM₀_N hB₀_BN a' a_N' (fun i ↦ ⟨a₀ i, rfl⟩) dStar
    hP1 φ hP2 p_type hp_inv hp_ext (fun n ↦ e₂ ∘ b n)
    (fun n j ↦ ⟨b n, hb_pred n, j, rfl⟩) (fun n j ↦ ⟨b n j, rfl⟩) hb'_morley c hc_morley

end MainTheorem

end PaperLib.FirstOrder.Language
