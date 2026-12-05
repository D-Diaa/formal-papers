module

public import PaperLib.ModelTheory.Counting.BorelCompleteness
public import PaperLib.ModelTheory.Counting.SmallTheory
public import PaperLib.ModelTheory.Interpretation.ParameterizedInterpretation
public import PaperLib.ModelTheory.Interpretation.Relativization

import PaperLib.ModelTheory.Interpretation.ParameterLiftTransitivity

/-!
# Borel Completeness Transfer Problems and Parameter Reflection

This module formalizes canonical open transfer and reflection problems in Friedman–Stanley Borel
reducibility for countable-signature first-order theories—discrete-order interpretability,
Laskowski's constant-naming problem, small-theory finite-parameter reflection, and
definable-relativization reflection—together with constant-expansion language equivalences,
finite-parameter order reductions, parameter-tuple induction, spectrum consequences, and concrete
witnesses on $\mathbb{N}$, $\mathbb{Z}$, and $\mathrm{Fin}\;2$.

## Main declarations

- `FirstOrder.Language.LEquiv.onTheory_completeTheory`,
  `FirstOrder.Language.LEquiv.isBorelComplete_completeTheory_iff`,
  `FirstOrder.Language.LEquiv.withConstantsInsert`,
  `FirstOrder.Language.LEquiv.withConstantsRangeCons`,
  `FirstOrder.Language.exists_range_isInterpretableIn_of_interpretable_order`.
- `FirstOrder.Language.Theory.AdmitsEmptyInterpretableInfiniteDiscreteOrder`,
  `FirstOrder.Language.Theory.AdmitsInterpretableInfiniteDiscreteOrder`,
  `FirstOrder.Language.Theory.DiscreteOrderBorelCompletenessQuestion`,
  `FirstOrder.Language.Theory.ParametricDiscreteOrderBorelCompletenessQuestion`,
  `FirstOrder.Language.Theory.ConstantNamingNoGainBorelCompletenessQuestion`,
  `FirstOrder.Language.Theory.ConstantNamingNoLossBorelCompletenessQuestion`,
  `FirstOrder.Language.Theory.ConstantNamingBorelCompletenessQuestion`,
  `FirstOrder.Language.Theory.SmallParamBorelCompletenessQuestion`,
  `FirstOrder.Language.Theory.RelativizedBorelCompletenessQuestion`.
- `FirstOrder.Language.Theory.smallParamBorelCompletenessQuestion_of_single_constant`,
  `FirstOrder.Language.Theory.smallParamBorelCompletenessQuestion_of_constantNamingNoGain`,
  `FirstOrder.Language.Theory.parametricDiscreteOrderBorelCompletenessQuestion_of_noGain`,
  `FirstOrder.Language.Theory.isomorphismSpectrum_aleph0_eq_continuum_of_discreteOrderQuestion`.

## Source correspondence

- Literature: H. Friedman and L. Stanley, *J. Symbolic Logic* 54(3), 894–914 (1989);
  M. C. Laskowski, *Borel complexity of complete, first order theories*, Second Vaught's Conjecture
  Conference, UC Berkeley (2015); P. Tanović, *Notre Dame J. Formal Logic* 65(2),
  DOI `10.1215/00294527-2024-0014` (2024).
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language Set TauCeti.RelationalConfiguration

namespace FirstOrder.Language
section LanguageBridges
universe u₁ v₁ u₂ v₂ w w₁ w₂

/-- Pushing `L₁.completeTheory M` along an expansion equivalence `e : L₁ ≃ᴸ L₂` gives
`L₂.completeTheory M`. -/
theorem LEquiv.onTheory_completeTheory {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (e : L₁ ≃ᴸ L₂) (M : Type w) [Language.Structure L₁ M] [Language.Structure L₂ M]
    [e.toLHom.IsExpansionOn M] : e.toLHom.onTheory (L₁.completeTheory M) = L₂.completeTheory M := by
  ext σ; refine ⟨fun ⟨φ, hφ, h⟩ ↦ h ▸ (LHom.realize_onSentence M e.toLHom φ).mpr hφ, fun hσ ↦ ?_⟩
  have heq : e.toLHom.onSentence (e.invLHom.onSentence σ) = σ := by
    change e.toLHom.onBoundedFormula (e.invLHom.onBoundedFormula σ) = σ
    rw [← Function.comp_apply (f := e.toLHom.onBoundedFormula), ← LHom.comp_onBoundedFormula,
      e.right_inv, LHom.id_onBoundedFormula]; rfl
  exact ⟨e.invLHom.onSentence σ, (LHom.realize_onSentence M e.toLHom _).mp (by rwa [heq]), heq⟩

/-- Expansion language equivalences between countable signatures preserve and reflect Borel
completeness of `completeTheory M`. -/
theorem LEquiv.isBorelComplete_completeTheory_iff {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    [Countable L₁.Symbols] [Countable L₂.Symbols] (e : L₁ ≃ᴸ L₂) (M : Type w)
    [Language.Structure L₁ M] [Language.Structure L₂ M] [e.toLHom.IsExpansionOn M] :
    (L₁.completeTheory M).IsBorelComplete ↔ (L₂.completeTheory M).IsBorelComplete := by
  rw [← e.onTheory_completeTheory M, e.isBorelComplete_onTheory_iff]

/-- Canonical bijection `↑A ⊕ ↑({c} : Set M) ≃ ↑(insert c A)` when `c ∉ A`. -/
noncomputable def LEquiv.insertSumEquiv {M : Type w} {A : Set M} {c : M} (hc : c ∉ A) :
    ↑A ⊕ ↑({c} : Set M) ≃ ↑(insert c A) :=
  _root_.Equiv.ofBijective
    (Sum.elim (fun a ↦ ⟨a.1, Set.mem_insert_of_mem c a.2⟩)
      (fun x ↦ ⟨x.1, Set.mem_insert_iff.mpr (Or.inl (Set.mem_singleton_iff.mp x.2))⟩))
    ⟨by rintro (⟨a₁, h₁⟩ | ⟨x₁, h₁⟩) (⟨a₂, h₂⟩ | ⟨x₂, h₂⟩) h <;> dsimp at h
        · exact congrArg Sum.inl (Subtype.ext (Subtype.mk.inj h))
        · exact absurd ((Subtype.mk.inj h).trans (Set.mem_singleton_iff.mp h₂)) (hc <| · ▸ h₁)
        · exact absurd ((Set.mem_singleton_iff.mp h₁).symm.trans (Subtype.mk.inj h)) (hc <| · ▸ h₂)
        · exact congrArg Sum.inr (Subtype.ext (Subtype.mk.inj h)),
     fun ⟨x, hx⟩ ↦ (Set.mem_insert_iff.mp hx).elim
       (fun hxc ↦ ⟨Sum.inr ⟨x, Set.mem_singleton_iff.mpr hxc⟩, rfl⟩)
       (fun hxA ↦ ⟨Sum.inl ⟨x, hxA⟩, rfl⟩)⟩

/-- Canonical language equivalence `(L[[A]])[[{c}]] ≃ᴸ L[[insert c A]]` when `c ∉ A`. -/
noncomputable def LEquiv.withConstantsInsert {L : Language.{u₁, v₁}} {M : Type w}
    {A : Set M} {c : M} (hc : c ∉ A) :
    (L[[A]])[[({c} : Set M)]] ≃ᴸ L[[(insert c A : Set M)]] where
  toLHom :=
    { onFunction := fun {n} f ↦ match n, f with
        | 0, .inl (.inl f₀) => .inl f₀ | 0, .inl (.inr a) => .inr (insertSumEquiv hc (.inl a))
        | 0, .inr x => .inr (insertSumEquiv hc (.inr x)) | _ + 1, .inl (.inl f') => .inl f'
        | _ + 1, .inl (.inr p) | _ + 1, .inr p => PEmpty.elim p
      onRelation := fun {_} R ↦ match R with
        | .inl (.inl r) => .inl r | .inl (.inr p) | .inr p => Empty.elim p }
  invLHom :=
    { onFunction := fun {n} f ↦ match n, f with
        | 0, .inl f₀ => .inl (.inl f₀)
        | 0, .inr y => match _root_.Equiv.symm (insertSumEquiv hc) y with
          | .inl a => .inl (.inr a) | .inr x => .inr x
        | _ + 1, .inl f' => .inl (.inl f') | _ + 1, .inr p => PEmpty.elim p
      onRelation := fun {_} R ↦ match R with | .inl r => .inl (.inl r) | .inr p => Empty.elim p }
  left_inv := LHom.funext (funext fun
      | 0 => funext fun
        | .inl (.inl _) => rfl
        | .inl (.inr a) => by
          change (match _root_.Equiv.symm (insertSumEquiv hc) (insertSumEquiv hc (.inl a)) with
            | .inl a => Sum.inl (Sum.inr a) | .inr x => Sum.inr x) = _
          rw [_root_.Equiv.symm_apply_apply]; rfl
        | .inr x => by
          change (match _root_.Equiv.symm (insertSumEquiv hc) (insertSumEquiv hc (.inr x)) with
            | .inl a => Sum.inl (Sum.inr a) | .inr x => Sum.inr x) = _
          rw [_root_.Equiv.symm_apply_apply]; rfl
      | _ + 1 => funext fun | .inl (.inl _) => rfl | .inl (.inr p) | .inr p => PEmpty.elim p)
    (funext fun _ ↦ funext fun | .inl (.inl _) => rfl | .inl (.inr p) | .inr p => Empty.elim p)
  right_inv := LHom.funext (funext fun
      | 0 => funext fun
        | .inl _ => rfl
        | .inr y => by
          dsimp only [LHom.comp, LHom.id]
          generalize hz : _root_.Equiv.symm (insertSumEquiv hc) y = z
          rcases z with a | x <;> exact congrArg Sum.inr
            ((congrArg (insertSumEquiv hc) hz.symm).trans
              (_root_.Equiv.apply_symm_apply (insertSumEquiv hc) y))
      | _ + 1 => funext fun | .inl _ => rfl | .inr p => PEmpty.elim p)
    (funext fun _ ↦ funext fun | .inl _ => rfl | .inr p => Empty.elim p)

/-- `LEquiv.withConstantsInsert hc` preserves canonical constant interpretations on `M`. -/
instance LEquiv.instIsExpansionOnWithConstantsInsert {L : Language.{u₁, v₁}} {M : Type w}
    [L.Structure M] {A : Set M} {c : M} (hc : c ∉ A) :
    (LEquiv.withConstantsInsert (L := L) hc).toLHom.IsExpansionOn M where
  map_onFunction {n} f x := by
    cases n with
    | zero =>
      cases f with
      | inl f₁ =>
        rw [withConstants_funMap_sumInl]; cases f₁ with
        | inl _ => dsimp only [withConstantsInsert]; rw [withConstants_funMap_sumInl,
            withConstants_funMap_sumInl]
        | inr a =>
          dsimp only [withConstantsInsert]; rw [withConstants_funMap_sumInr]
          exact (withConstants_funMap_sumInr (L := L) (α := ↑A) (a := a) (x := x)).symm
      | inr y =>
        dsimp only [withConstantsInsert]; rw [withConstants_funMap_sumInr]
        exact (withConstants_funMap_sumInr (L := L[[A]]) (α := ↑({c} : Set M)) (a := y)
          (x := x)).symm
    | succ _ =>
      cases f with
      | inl f₁ =>
        rw [withConstants_funMap_sumInl]; cases f₁ with
        | inl _ => dsimp only [withConstantsInsert]; rw [withConstants_funMap_sumInl,
            withConstants_funMap_sumInl]
        | inr p => exact PEmpty.elim p
      | inr p => exact PEmpty.elim p
  map_onRelation {_} R x := by
    cases R with
    | inl R₁ =>
      rw [withConstants_relMap_sumInl]; cases R₁ with
      | inl _ => dsimp only [withConstantsInsert]; rw [withConstants_relMap_sumInl,
          withConstants_relMap_sumInl]
      | inr p => exact Empty.elim p
    | inr p => exact Empty.elim p

/-- Language equivalence `L[[A]] ≃ᴸ L[[B]]` induced by set equality `A = B`. -/
def LEquiv.withConstantsSetEq {L : Language.{u₁, v₁}} {M : Type w} {A B : Set M} (h : A = B) :
    L[[A]] ≃ᴸ L[[B]] := h ▸ LEquiv.refl (L[[A]])

/-- `LEquiv.withConstantsSetEq h` preserves canonical constant interpretations on `M`. -/
instance LEquiv.instIsExpansionOnWithConstantsSetEq {L : Language.{u₁, v₁}} {M : Type w}
    [L.Structure M] {A B : Set M} (h : A = B) :
    (LEquiv.withConstantsSetEq (L := L) h).toLHom.IsExpansionOn M := by
  subst h; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Canonical language equivalence `(L[[Set.range a]])[[{c}]] ≃ᴸ L[[Set.range (Fin.cons c a)]]`
when `c ∉ Set.range a`. -/
noncomputable def LEquiv.withConstantsRangeCons {L : Language.{u₁, v₁}} {M : Type w}
    {n : ℕ} {a : Fin n → M} {c : M} (hc : c ∉ Set.range a) :
    (L[[Set.range a]])[[({c} : Set M)]] ≃ᴸ L[[Set.range (Fin.cons c a)]] :=
  (LEquiv.withConstantsInsert (L := L) hc).trans
    (LEquiv.withConstantsSetEq (Fin.range_cons c a).symm)

/-- `LEquiv.withConstantsRangeCons hc` preserves canonical constant interpretations on `M`. -/
instance LEquiv.instIsExpansionOnWithConstantsRangeCons {L : Language.{u₁, v₁}} {M : Type w}
    [L.Structure M] {n : ℕ} {a : Fin n → M} {c : M} (hc : c ∉ Set.range a) :
    (LEquiv.withConstantsRangeCons (L := L) hc).toLHom.IsExpansionOn M :=
  have h₁ := LEquiv.instIsExpansionOnWithConstantsInsert (L := L) hc
  have h₂ := LEquiv.instIsExpansionOnWithConstantsSetEq (L := L) (Fin.range_cons c a).symm
  ⟨fun f x ↦ (h₂.map_onFunction _ x).trans (h₁.map_onFunction f x),
    fun R x ↦ (h₂.map_onRelation _ x).trans (h₁.map_onRelation R x)⟩

/-- For a complete theory `T` over `[Countable L.Symbols]` and any nonempty model `M ⊨ T`,
`T.IsBorelComplete` is equivalent to `(L.completeTheory M).IsBorelComplete`. -/
theorem Theory.IsComplete.isBorelComplete_iff_completeTheory {L : Language.{u₁, v₁}}
    [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete)
    (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] :
    T.IsBorelComplete ↔ (L.completeTheory M).IsBorelComplete := by
  have hb : T.BorelBireducible (L.completeTheory M) :=
    sentenceBorelBireducible_of_modelsOf_eq <| Set.ext fun c ↦ by
      rw [mem_modelsOf, mem_modelsOf,
        @Theory.realize_graphTranslationSentence_iff L _ T ℕ c.toStructure inferInstance,
        @Theory.realize_graphTranslationSentence_iff L _ (L.completeTheory M) ℕ c.toStructure
          inferInstance]
      refine and_congr_right fun _ ↦ ?_
      let _ : L.Structure ℕ := @reconstructStructure L ℕ c.toStructure inferInstance
      exact ⟨fun _ ↦ ⟨fun φ hφ ↦ ((hT.realize_sentence_iff φ M).mp hφ).realize_sentence ℕ⟩,
        fun hSc ↦ ⟨fun φ hφ ↦ hSc.realize_of_mem φ (Theory.Model.realize_of_mem φ hφ)⟩⟩
  exact ⟨fun h ↦ h.of_borelReducible hb.toReducible,
    fun h ↦ h.of_borelReducible hb.toReducible_symm⟩

private noncomputable def formulaConstFinset {L : Language.{u₁, v₁}} {M : Type w₂}
    {A : Set M} {β : Type*} [DecidableEq A] [DecidableEq β] (ψ : L[[A]].Formula β) : Finset A :=
  (BoundedFormula.constantsVarsEquiv ψ).freeVarFinset.biUnion fun | .inl a => {a} | .inr _ => ∅

private noncomputable def restrictFormulaToSet {L : Language.{u₁, v₁}} {M : Type w₂}
    {A B : Set M} {β : Type*} [DecidableEq A] [DecidableEq β] (ψ : L[[A]].Formula β)
    (hB : ∀ a ∈ formulaConstFinset ψ, (a : M) ∈ B) : L[[B]].Formula β :=
  BoundedFormula.constantsVarsEquiv.symm <|
    (BoundedFormula.constantsVarsEquiv ψ).restrictFreeVar fun
      | ⟨.inl a, ha⟩ =>
        .inl ⟨(a : M), hB a (Finset.mem_biUnion.mpr ⟨.inl a, ha, Finset.mem_singleton_self a⟩)⟩
      | ⟨.inr b, _⟩ => .inr b

private lemma realize_restrictFormulaToSet_iff {L : Language.{u₁, v₁}} {M : Type w₂}
    [L.Structure M] {A B : Set M} {β : Type*} [DecidableEq A] [DecidableEq β]
    (ψ : L[[A]].Formula β) (hB : ∀ a ∈ formulaConstFinset ψ, (a : M) ∈ B) (v : β → M) :
    (restrictFormulaToSet ψ hB).Realize v ↔ ψ.Realize v := by
  dsimp only [restrictFormulaToSet]
  rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv,
    _root_.Equiv.apply_symm_apply, ← Formula.Realize]
  refine (BoundedFormula.realize_restrictFreeVar
    (Sum.elim (fun a : A ↦ (L.con a : M)) v) ?_).trans BoundedFormula.realize_constantsVarsEquiv
  rintro ⟨_ | _, _⟩ <;> rfl

/-- **Finite-parameter reduction for order interpretations**: any parametric interpretation of
`(D, ≤)` in `(L, M)` over `A ⊆ M` restricts to a finite tuple `Set.range a` (`a : Fin n → M`). -/
theorem exists_range_isInterpretableIn_of_interpretable_order
    {L : Language.{u₁, v₁}} {D : Type w₁} [LE D] {M : Type w₂} [L.Structure M]
    (h : @Interpretable Language.order D (orderStructure D) L M _) :
    ∃ (n : ℕ) (a : Fin n → M),
      @IsInterpretableIn Language.order D (orderStructure D) L M _ (Set.range a) := by
  classical
  let _ : Language.order.Structure D := orderStructure D; obtain ⟨A, ⟨I⟩⟩ := h
  let φLe : Language.order.Formula (Fin 2) :=
    BoundedFormula.rel Language.orderRel.le ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)]
  let ψLe : L[[A]].Formula (Fin 2 × Fin I.dim) := I.translateUnaryFormula φLe
  let P : Finset A :=
    formulaConstFinset I.domainFormula ∪ formulaConstFinset I.equivFormula ∪ formulaConstFinset ψLe
  let e : Fin P.card ≃ P := P.equivFin.symm; let a : Fin P.card → M := fun i ↦ ((e i).1 : M)
  have hmemP : ∀ x ∈ P, (x : M) ∈ Set.range a := fun x hx ↦
    ⟨e.symm ⟨x, hx⟩, congrArg (fun z : P ↦ (z.1 : M)) (e.apply_symm_apply ⟨x, hx⟩)⟩
  have hdomP : ∀ x ∈ formulaConstFinset I.domainFormula, (x : M) ∈ Set.range a := fun x hx ↦
    hmemP x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have heqP : ∀ x ∈ formulaConstFinset I.equivFormula, (x : M) ∈ Set.range a := fun x hx ↦
    hmemP x (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have hleP : ∀ x ∈ formulaConstFinset ψLe, (x : M) ∈ Set.range a := fun x hx ↦
    hmemP x (Finset.mem_union_right _ hx)
  let dom₀ := restrictFormulaToSet I.domainFormula hdomP
  let toDom (x : {v : Fin I.dim → M // dom₀.Realize v}) :
      {v : Fin I.dim → M // I.domainFormula.Realize v} :=
    ⟨x.1, (realize_restrictFormulaToSet_iff I.domainFormula hdomP x.1).mp x.2⟩
  refine ⟨P.card, a, ⟨Interpretation.ofAtomic I.dim dom₀ (restrictFormulaToSet I.equivFormula heqP)
    (fun x ↦ I.coord (toDom x))
    (fun d ↦ let ⟨u, hu⟩ := I.surjective_coord d
      ⟨⟨u.1, (realize_restrictFormulaToSet_iff I.domainFormula hdomP u.1).mpr u.2⟩, hu⟩)
    (fun x y ↦ (realize_restrictFormulaToSet_iff I.equivFormula heqP _).trans
      (I.realize_equivFormula_iff (toDom x) (toDom y)))
    (fun f ↦ Empty.elim f) (fun f ↦ Empty.elim f)
    (fun | .le => restrictFormulaToSet ψLe hleP) (fun R x ↦ ?_)⟩⟩
  rcases R with _ | _
  refine (realize_restrictFormulaToSet_iff ψLe hleP _).trans
    ((I.realize_translateUnaryFormula_iff φLe (fun i ↦ toDom (x i))).trans ?_)
  dsimp only [φLe, Formula.Realize, BoundedFormula.Realize]
  refine iff_of_eq (congrArg (Structure.RelMap (L := Language.order) Language.orderRel.le)
    (funext fun i ↦ ?_))
  rcases i with ⟨_ | _ | _, hi⟩ <;> [rfl; rfl; omega]

end LanguageBridges
end FirstOrder.Language

namespace FirstOrder.Language.Theory
section OpenQuestions
universe u v

/-- `T : L.Theory` admits a parameter-free interpretable infinite discrete linear order in some
model `M ⊨ T`. -/
def AdmitsEmptyInterpretableInfiniteDiscreteOrder {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : M ⊨ T) (D : Type (max u v)) (_ : LinearOrder D)
    (_ : Infinite D) (_ : TopologicalSpace D) (_ : OrderTopology D) (_ : DiscreteTopology D),
    @EmptyInterpretable Language.order D (orderStructure D) L M _

theorem admitsEmptyInterpretableInfiniteDiscreteOrder_def {L : Language.{u, v}} (T : L.Theory) :
    T.AdmitsEmptyInterpretableInfiniteDiscreteOrder =
      ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : M ⊨ T) (D : Type (max u v))
        (_ : LinearOrder D) (_ : Infinite D) (_ : TopologicalSpace D) (_ : OrderTopology D)
        (_ : DiscreteTopology D), @EmptyInterpretable Language.order D (orderStructure D) L M _ :=
  rfl

@[simp, grind =]
theorem admitsEmptyInterpretableInfiniteDiscreteOrder_iff {L : Language.{u, v}} {T : L.Theory} :
    T.AdmitsEmptyInterpretableInfiniteDiscreteOrder ↔
      ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : M ⊨ T) (D : Type (max u v))
        (_ : LinearOrder D) (_ : Infinite D) (_ : TopologicalSpace D) (_ : OrderTopology D)
        (_ : DiscreteTopology D), @EmptyInterpretable Language.order D (orderStructure D) L M _ :=
  Iff.rfl

/-- `T : L.Theory` admits a parametrically interpretable infinite discrete linear order in some
model `M ⊨ T`. -/
def AdmitsInterpretableInfiniteDiscreteOrder {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : M ⊨ T) (D : Type (max u v)) (_ : LinearOrder D)
    (_ : Infinite D) (_ : TopologicalSpace D) (_ : OrderTopology D) (_ : DiscreteTopology D),
    @Interpretable Language.order D (orderStructure D) L M _

theorem admitsInterpretableInfiniteDiscreteOrder_def {L : Language.{u, v}} (T : L.Theory) :
    T.AdmitsInterpretableInfiniteDiscreteOrder =
      ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : M ⊨ T) (D : Type (max u v))
        (_ : LinearOrder D) (_ : Infinite D) (_ : TopologicalSpace D) (_ : OrderTopology D)
        (_ : DiscreteTopology D), @Interpretable Language.order D (orderStructure D) L M _ := rfl

@[simp, grind =]
theorem admitsInterpretableInfiniteDiscreteOrder_iff {L : Language.{u, v}} {T : L.Theory} :
    T.AdmitsInterpretableInfiniteDiscreteOrder ↔
      ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : M ⊨ T) (D : Type (max u v))
        (_ : LinearOrder D) (_ : Infinite D) (_ : TopologicalSpace D) (_ : OrderTopology D)
        (_ : DiscreteTopology D), @Interpretable Language.order D (orderStructure D) L M _ :=
  Iff.rfl

/-- **Parameter-free discrete-order Borel completeness question** (Tanović, *Notre Dame J. Formal
Logic* 65(2), 2024): whether every complete countable-signature theory in universe `0` admitting a
parameter-free interpretable infinite discrete linear order is Borel complete. -/
def DiscreteOrderBorelCompletenessQuestion : Prop :=
  ∀ (L : Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    T.IsComplete → T.AdmitsEmptyInterpretableInfiniteDiscreteOrder → T.IsBorelComplete

theorem discreteOrderBorelCompletenessQuestion_def :
    DiscreteOrderBorelCompletenessQuestion = ∀ (L : Language.{0, 0}) [Countable L.Symbols]
      (T : L.Theory), T.IsComplete → T.AdmitsEmptyInterpretableInfiniteDiscreteOrder →
        T.IsBorelComplete := rfl

@[simp, grind =] theorem discreteOrderBorelCompletenessQuestion_iff :
    DiscreteOrderBorelCompletenessQuestion ↔ ∀ (L : Language.{0, 0}) [Countable L.Symbols]
      (T : L.Theory), T.IsComplete → T.AdmitsEmptyInterpretableInfiniteDiscreteOrder →
        T.IsBorelComplete := Iff.rfl

/-- **Parametric discrete-order Borel completeness question** (Tanović, *Notre Dame J. Formal Logic*
65(2), 2024): whether every complete countable-signature theory in universe `0` admitting a
parametrically interpretable infinite discrete linear order is Borel complete. -/
def ParametricDiscreteOrderBorelCompletenessQuestion : Prop :=
  ∀ (L : Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
    T.IsComplete → T.AdmitsInterpretableInfiniteDiscreteOrder → T.IsBorelComplete

theorem parametricDiscreteOrderBorelCompletenessQuestion_def :
    ParametricDiscreteOrderBorelCompletenessQuestion = ∀ (L : Language.{0, 0}) [Countable L.Symbols]
      (T : L.Theory), T.IsComplete → T.AdmitsInterpretableInfiniteDiscreteOrder →
        T.IsBorelComplete := rfl

@[simp, grind =] theorem parametricDiscreteOrderBorelCompletenessQuestion_iff :
    ParametricDiscreteOrderBorelCompletenessQuestion ↔ ∀ (L : Language.{0, 0}) [Countable L.Symbols]
      (T : L.Theory), T.IsComplete → T.AdmitsInterpretableInfiniteDiscreteOrder →
        T.IsBorelComplete := Iff.rfl

/-- **Laskowski's constant-naming no-gain question** (Laskowski, *Second Vaught's Conjecture
Conference*, 2015; Tanović, *Notre Dame J. Formal Logic* 65(2), 2024): whether Borel completeness of
`Th_{L({c})}(M)` for `c ∈ M` implies Borel completeness of `Th_L(M)`. -/
def ConstantNamingNoGainBorelCompletenessQuestion : Prop :=
  ∀ (L : Language.{0, 0}) [Countable L.Symbols] (M : Type) [L.Structure M] [Infinite M] (c : M),
    ((L[[({c} : Set M)]]).completeTheory M).IsBorelComplete → (L.completeTheory M).IsBorelComplete

theorem constantNamingNoGainBorelCompletenessQuestion_def :
    ConstantNamingNoGainBorelCompletenessQuestion = ∀ (L : Language.{0, 0}) [Countable L.Symbols]
      (M : Type) [L.Structure M] [Infinite M] (c : M),
        ((L[[({c} : Set M)]]).completeTheory M).IsBorelComplete →
          (L.completeTheory M).IsBorelComplete := rfl

@[simp, grind =] theorem constantNamingNoGainBorelCompletenessQuestion_iff :
    ConstantNamingNoGainBorelCompletenessQuestion ↔ ∀ (L : Language.{0, 0}) [Countable L.Symbols]
      (M : Type) [L.Structure M] [Infinite M] (c : M),
        ((L[[({c} : Set M)]]).completeTheory M).IsBorelComplete →
          (L.completeTheory M).IsBorelComplete := Iff.rfl

/-- **Laskowski's constant-naming no-loss question** (Laskowski, *Second Vaught's Conjecture
Conference*, 2015; Tanović, *Notre Dame J. Formal Logic* 65(2), 2024): whether Borel completeness of
`Th_L(M)` implies Borel completeness of `Th_{L({c})}(M)` for every `c ∈ M`. -/
def ConstantNamingNoLossBorelCompletenessQuestion : Prop :=
  ∀ (L : Language.{0, 0}) [Countable L.Symbols] (M : Type) [L.Structure M] [Infinite M] (c : M),
    (L.completeTheory M).IsBorelComplete → ((L[[({c} : Set M)]]).completeTheory M).IsBorelComplete

theorem constantNamingNoLossBorelCompletenessQuestion_def :
    ConstantNamingNoLossBorelCompletenessQuestion = ∀ (L : Language.{0, 0}) [Countable L.Symbols]
      (M : Type) [L.Structure M] [Infinite M] (c : M), (L.completeTheory M).IsBorelComplete →
        ((L[[({c} : Set M)]]).completeTheory M).IsBorelComplete := rfl

@[simp, grind =] theorem constantNamingNoLossBorelCompletenessQuestion_iff :
    ConstantNamingNoLossBorelCompletenessQuestion ↔ ∀ (L : Language.{0, 0}) [Countable L.Symbols]
      (M : Type) [L.Structure M] [Infinite M] (c : M), (L.completeTheory M).IsBorelComplete →
        ((L[[({c} : Set M)]]).completeTheory M).IsBorelComplete := Iff.rfl

/-- **Laskowski's constant-naming invariance question** (Laskowski, *Second Vaught's Conjecture
Conference*, 2015): whether Borel completeness of `Th_L(M)` is invariant under naming any single
constant `c ∈ M` in an infinite countable-signature structure `M`. -/
def ConstantNamingBorelCompletenessQuestion : Prop :=
  ∀ (L : Language.{0, 0}) [Countable L.Symbols] (M : Type) [L.Structure M] [Infinite M] (c : M),
    ((L[[({c} : Set M)]]).completeTheory M).IsBorelComplete ↔ (L.completeTheory M).IsBorelComplete

theorem constantNamingBorelCompletenessQuestion_def :
    ConstantNamingBorelCompletenessQuestion = ∀ (L : Language.{0, 0}) [Countable L.Symbols]
      (M : Type) [L.Structure M] [Infinite M] (c : M),
        ((L[[({c} : Set M)]]).completeTheory M).IsBorelComplete ↔
          (L.completeTheory M).IsBorelComplete := rfl

@[simp, grind =] theorem constantNamingBorelCompletenessQuestion_iff :
    ConstantNamingBorelCompletenessQuestion ↔ ∀ (L : Language.{0, 0}) [Countable L.Symbols]
      (M : Type) [L.Structure M] [Infinite M] (c : M),
        ((L[[({c} : Set M)]]).completeTheory M).IsBorelComplete ↔
          (L.completeTheory M).IsBorelComplete := Iff.rfl

/-- **Small-theory finite-parameter Borel-completeness reflection question** (Tanović, *Notre Dame
J. Formal Logic* 65(2), 2024): whether Borel completeness of `Th_{L(range a)}(M)` (`a : Fin n → M`)
implies Borel completeness of `Th_L(M)` whenever `Th_L(M)` is small. -/
def SmallParamBorelCompletenessQuestion : Prop :=
  ∀ (L : Language.{0, 0}) [Countable L.Symbols] (M : Type) [L.Structure M] [Infinite M]
    (n : ℕ) (a : Fin n → M), (L.completeTheory M).IsSmall →
      ((L[[Set.range a]]).completeTheory M).IsBorelComplete → (L.completeTheory M).IsBorelComplete

theorem smallParamBorelCompletenessQuestion_def :
    SmallParamBorelCompletenessQuestion = ∀ (L : Language.{0, 0}) [Countable L.Symbols] (M : Type)
      [L.Structure M] [Infinite M] (n : ℕ) (a : Fin n → M), (L.completeTheory M).IsSmall →
        ((L[[Set.range a]]).completeTheory M).IsBorelComplete →
          (L.completeTheory M).IsBorelComplete := rfl

@[simp, grind =] theorem smallParamBorelCompletenessQuestion_iff :
    SmallParamBorelCompletenessQuestion ↔ ∀ (L : Language.{0, 0}) [Countable L.Symbols] (M : Type)
      [L.Structure M] [Infinite M] (n : ℕ) (a : Fin n → M), (L.completeTheory M).IsSmall →
        ((L[[Set.range a]]).completeTheory M).IsBorelComplete →
          (L.completeTheory M).IsBorelComplete := Iff.rfl

/-- **Definable-relativization Borel-completeness reflection question** (Tanović, *Notre Dame J.
Formal Logic* 65(2), 2024): whether Borel completeness of `T.relativize θ` on a nonempty unary
definable locus `θ(M)` of an infinite model `M ⊨ T` implies Borel completeness of complete `T`. -/
def RelativizedBorelCompletenessQuestion : Prop :=
  ∀ (L : Language.{0, 0}) [Countable L.Symbols] (T : L.Theory), T.IsComplete →
    ∀ (M : Type) [L.Structure M] [Infinite M] [M ⊨ T] (θ : L.Formula (Fin 1)),
      Nonempty (L.definableSubtype θ M) → (T.relativize θ).IsBorelComplete → T.IsBorelComplete

theorem relativizedBorelCompletenessQuestion_def :
    RelativizedBorelCompletenessQuestion = ∀ (L : Language.{0, 0}) [Countable L.Symbols]
      (T : L.Theory), T.IsComplete → ∀ (M : Type) [L.Structure M] [Infinite M] [M ⊨ T]
        (θ : L.Formula (Fin 1)), Nonempty (L.definableSubtype θ M) →
          (T.relativize θ).IsBorelComplete → T.IsBorelComplete := rfl

@[simp, grind =] theorem relativizedBorelCompletenessQuestion_iff :
    RelativizedBorelCompletenessQuestion ↔ ∀ (L : Language.{0, 0}) [Countable L.Symbols]
      (T : L.Theory), T.IsComplete → ∀ (M : Type) [L.Structure M] [Infinite M] [M ⊨ T]
        (θ : L.Formula (Fin 1)), Nonempty (L.definableSubtype θ M) →
          (T.relativize θ).IsBorelComplete → T.IsBorelComplete := Iff.rfl

end OpenQuestions

section TransferTheorems
universe u v w

/-- Parameter-free discrete-order interpretability implies parametric interpretability. -/
theorem AdmitsEmptyInterpretableInfiniteDiscreteOrder.admitsInterpretableInfiniteDiscreteOrder
    {L : Language.{u, v}} {T : L.Theory} (h : T.AdmitsEmptyInterpretableInfiniteDiscreteOrder) :
    T.AdmitsInterpretableInfiniteDiscreteOrder :=
  let ⟨M, hSM, hMT, D, hLO, hInf, hTop, hOT, hDT, hEmp⟩ := h
  ⟨M, hSM, hMT, D, hLO, hInf, hTop, hOT, hDT,
    @Interpretable.of_emptyInterpretable Language.order L D M (orderStructure D) hSM hEmp⟩

/-- Laskowski's constant-naming question splits into its no-gain and no-loss halves. -/
theorem constantNamingBorelCompletenessQuestion_iff_noGain_and_noLoss :
    ConstantNamingBorelCompletenessQuestion ↔
      ConstantNamingNoGainBorelCompletenessQuestion ∧
        ConstantNamingNoLossBorelCompletenessQuestion :=
  ⟨fun h ↦ ⟨fun L _ M _ _ c hc ↦ (h L M c).mp hc, fun L _ M _ _ c hc ↦ (h L M c).mpr hc⟩,
    fun ⟨h₁, h₂⟩ L _ M _ _ c ↦ ⟨h₁ L M c, h₂ L M c⟩⟩

private lemma isBorelComplete_withConstants_congr {L : Language.{u, v}} [Countable L.Symbols]
    {M : Type w} [L.Structure M] {A B : Set M} [Countable A] [Countable B] (h : A = B) :
    ((L[[A]]).completeTheory M).IsBorelComplete ↔ ((L[[B]]).completeTheory M).IsBorelComplete :=
  (LEquiv.withConstantsSetEq (L := L) h).isBorelComplete_completeTheory_iff M

/-- Naming `∅ : Set M` preserves and reflects Borel completeness of `completeTheory M`. -/
@[simp, grind =]
theorem isBorelComplete_completeTheory_withConstants_empty_iff {L : Language.{u, v}}
    [Countable L.Symbols] (M : Type w) [L.Structure M] :
    ((L[[(∅ : Set M)]]).completeTheory M).IsBorelComplete ↔ (L.completeTheory M).IsBorelComplete :=
  ((LEquiv.addEmptyConstants L (∅ : Set M)).isBorelComplete_completeTheory_iff M).symm

/-- Unconditional $n = 0$ base case (`a : Fin 0 → M`) for Borel completeness under constant naming.
-/
theorem isBorelComplete_completeTheory_withConstants_range_fin_zero_iff {L : Language.{u, v}}
    [Countable L.Symbols] {M : Type w} [L.Structure M] (a : Fin 0 → M) :
    ((L[[Set.range a]]).completeTheory M).IsBorelComplete ↔ (L.completeTheory M).IsBorelComplete :=
  (isBorelComplete_withConstants_congr (Set.range_eq_empty a)).trans
    (isBorelComplete_completeTheory_withConstants_empty_iff M)

private lemma isBorelComplete_completeTheory_cons_split {L : Language.{0, 0}} [Countable L.Symbols]
    {M : Type} [L.Structure M] {n : ℕ} (a : Fin (n + 1) → M)
    (hBC : ((L[[Set.range a]]).completeTheory M).IsBorelComplete) :
    ((L[[Set.range (Fin.tail a)]]).completeTheory M).IsBorelComplete ∨
      (((L[[Set.range (Fin.tail a)]])[[({a 0} : Set M)]]).completeTheory M).IsBorelComplete := by
  have ha : Set.range a = Set.range (Fin.cons (a 0) (Fin.tail a)) :=
    congrArg Set.range (Fin.cons_self_tail a).symm
  by_cases hc : a 0 ∈ Set.range (Fin.tail a)
  · exact Or.inl ((isBorelComplete_withConstants_congr
      (ha.trans ((Fin.range_cons _ _).trans (Set.insert_eq_of_mem hc)))).mp hBC)
  · exact Or.inr (((LEquiv.withConstantsRangeCons (L := L) hc).isBorelComplete_completeTheory_iff
      M).mpr ((isBorelComplete_withConstants_congr ha).mp hBC))

/-- **Sharp induction from $1$ constant to $n$-tuples for small theories**: if Borel completeness
cannot be gained by naming a single constant in a small theory, then
`SmallParamBorelCompletenessQuestion` holds. -/
theorem smallParamBorelCompletenessQuestion_of_single_constant
    (h1 : ∀ (L : Language.{0, 0}) [Countable L.Symbols] (M : Type) [L.Structure M] [Infinite M]
      (c : M), (L.completeTheory M).IsSmall →
        ((L[[({c} : Set M)]]).completeTheory M).IsBorelComplete →
          (L.completeTheory M).IsBorelComplete) :
    SmallParamBorelCompletenessQuestion := by
  intro L _ M _ _ n; induction n generalizing L with
  | zero =>
    exact fun a _ h ↦ (isBorelComplete_completeTheory_withConstants_range_fin_zero_iff a).mp h
  | succ n ih =>
    intro a hSm hBC; rcases isBorelComplete_completeTheory_cons_split a hBC with h | h
    · exact ih L (Fin.tail a) hSm h
    · exact ih L (Fin.tail a) hSm (h1 (L[[Set.range (Fin.tail a)]]) M (a 0)
        (hSm.withConstants_of_finite (Set.finite_range _)) h)

/-- **Finite-tuple no-gain from single-constant no-gain**: under
`ConstantNamingNoGainBorelCompletenessQuestion`, naming any finite tuple `a : Fin n → M` reflects
Borel completeness. -/
theorem isBorelComplete_of_withConstants_range_of_noGain
    (hNoGain : ConstantNamingNoGainBorelCompletenessQuestion)
    (L : Language.{0, 0}) [Countable L.Symbols] (M : Type) [L.Structure M] [Infinite M]
    {n : ℕ} (a : Fin n → M) (hBC : ((L[[Set.range a]]).completeTheory M).IsBorelComplete) :
    (L.completeTheory M).IsBorelComplete := by
  induction n generalizing L with
  | zero => exact (isBorelComplete_completeTheory_withConstants_range_fin_zero_iff a).mp hBC
  | succ n ih =>
    rcases isBorelComplete_completeTheory_cons_split a hBC with h | h
    · exact ih L (Fin.tail a) h
    · exact ih L (Fin.tail a) (hNoGain (L[[Set.range (Fin.tail a)]]) M (a 0) h)

/-- `ConstantNamingNoGainBorelCompletenessQuestion` implies `SmallParamBorelCompletenessQuestion`.
-/
theorem smallParamBorelCompletenessQuestion_of_constantNamingNoGain
    (hNoGain : ConstantNamingNoGainBorelCompletenessQuestion) :
    SmallParamBorelCompletenessQuestion :=
  smallParamBorelCompletenessQuestion_of_single_constant fun L _ M _ _ c _ hBC ↦ hNoGain L M c hBC

/-- `ParametricDiscreteOrderBorelCompletenessQuestion` unconditionally implies
`DiscreteOrderBorelCompletenessQuestion`. -/
theorem discreteOrderBorelCompletenessQuestion_of_parametric
    (hParam : ParametricDiscreteOrderBorelCompletenessQuestion) :
    DiscreteOrderBorelCompletenessQuestion :=
  fun L _ T hT hEmp ↦ hParam L T hT hEmp.admitsInterpretableInfiniteDiscreteOrder

/-- **Bridge from parameter-free to parametric discrete-order Borel completeness**: under
`DiscreteOrderBorelCompletenessQuestion` and `ConstantNamingNoGainBorelCompletenessQuestion`,
`ParametricDiscreteOrderBorelCompletenessQuestion` holds. -/
theorem parametricDiscreteOrderBorelCompletenessQuestion_of_noGain
    (hDO : DiscreteOrderBorelCompletenessQuestion)
    (hNoGain : ConstantNamingNoGainBorelCompletenessQuestion) :
    ParametricDiscreteOrderBorelCompletenessQuestion := by
  intro L _ T hT ⟨M, hSM, hMT, D, hLO, hInfD, hTop, hOT, hDT, hInt⟩
  let _ : L.Structure M := hSM; have _ : M ⊨ T := hMT
  let _ : Language.order.Structure D := orderStructure D
  obtain ⟨n, a, ⟨I₀⟩⟩ := exists_range_isInterpretableIn_of_interpretable_order hInt
  have _ : Infinite M := not_finite_iff_infinite.mp fun hfin ↦
    let _ := hfin; let _ : Finite D := Finite.of_surjective I₀.coord I₀.surjective_coord
    _root_.not_finite D
  let L' : Language.{0, 0} := L[[Set.range a]]
  have hAdm' : (L'.completeTheory M).AdmitsEmptyInterpretableInfiniteDiscreteOrder :=
    ⟨M, inferInstance, inferInstance, D, hLO, hInfD, hTop, hOT, hDT, ⟨I₀.toEmptyOnWithConstants⟩⟩
  exact (hT.isBorelComplete_iff_completeTheory M).mpr
    (isBorelComplete_of_withConstants_range_of_noGain hNoGain L M a
      (hDO L' (L'.completeTheory M) (completeTheory.isComplete L' M) hAdm'))

/-- Under `ConstantNamingNoGainBorelCompletenessQuestion`, the parametric and parameter-free
discrete-order Borel completeness questions are equivalent. -/
theorem parametricDiscreteOrderBorelCompletenessQuestion_iff_of_noGain
    (hNoGain : ConstantNamingNoGainBorelCompletenessQuestion) :
    ParametricDiscreteOrderBorelCompletenessQuestion ↔ DiscreteOrderBorelCompletenessQuestion :=
  ⟨discreteOrderBorelCompletenessQuestion_of_parametric,
    fun hDO ↦ parametricDiscreteOrderBorelCompletenessQuestion_of_noGain hDO hNoGain⟩

/-- **Continuum countable spectrum consequence**: under `DiscreteOrderBorelCompletenessQuestion`,
every complete countable-signature theory `T` with `T.AdmitsEmptyInterpretableInfiniteDiscreteOrder`
satisfies `isomorphismSpectrum T ℵ₀ = 𝔠`. -/
theorem isomorphismSpectrum_aleph0_eq_continuum_of_discreteOrderQuestion
    (hDO : DiscreteOrderBorelCompletenessQuestion)
    (L : Language.{0, 0}) [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete)
    (hAdm : T.AdmitsEmptyInterpretableInfiniteDiscreteOrder) :
    PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) = 𝔠 :=
  (hDO L T hT hAdm).isomorphismSpectrum_aleph0_eq_continuum

/-- Unconditional spectrum reflection under definable relativization. -/
theorem IsComplete.isomorphismSpectrum_aleph0_eq_continuum_of_relativize_isBorelComplete
    {L : Language.{u, v}} [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete)
    (θ : L.Formula (Fin 1)) (hBC : (T.relativize θ).IsBorelComplete) :
    PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) = 𝔠 :=
  hT.isomorphismSpectrum_aleph0_eq_continuum_of_relativize θ
    hBC.isomorphismSpectrum_aleph0_eq_continuum

end TransferTheorems

section ConcreteWitnesses
section EmptyNatWitness
attribute [local instance] Language.emptyStructure

/-- **Unconditional non-Borel-completeness over `Language.empty` with `n` named parameters**: for
every `n : ℕ` and `a : Fin n → ℕ`, `((Language.empty[[Set.range a]]).completeTheory ℕ)` is not Borel
complete. -/
theorem not_isBorelComplete_empty_withConstants_range_completeTheory_nat (n : ℕ) (a : Fin n → ℕ) :
    ¬ ((Language.empty[[Set.range a]]).completeTheory ℕ).IsBorelComplete := fun hBC ↦
  (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum).ne <|
    isomorphismSpectrum_completeTheory_empty_nat_aleph0 ▸
      isomorphismSpectrum_aleph0_eq_continuum_of_withConstants_finite (Set.finite_range a)
        hBC.isomorphismSpectrum_aleph0_eq_continuum

end EmptyNatWitness

section OrderWitnesses
attribute [local instance] Language.orderStructure

private lemma orderTopology_int : OrderTopology ℤ := by
  refine ⟨TopologicalSpace.ext_iff.mpr fun s ↦ ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩⟩
  have hsing : ∀ z : ℤ, @IsOpen ℤ (Preorder.topology ℤ) {z} := fun z ↦ by
    have heq : ({z} : Set ℤ) = Set.Ioi (z - 1) ∩ Set.Iio (z + 1) := by
      ext w; simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio]; omega
    exact heq ▸ @IsOpen.inter ℤ (Preorder.topology ℤ) _ _
      (TopologicalSpace.isOpen_generateFrom_of_mem ⟨z - 1, Or.inl rfl⟩)
      (TopologicalSpace.isOpen_generateFrom_of_mem ⟨z + 1, Or.inr rfl⟩)
  simpa only [Set.biUnion_of_singleton] using
    @isOpen_biUnion ℤ ℤ (Preorder.topology ℤ) s _ fun z _ ↦ hsing z

/-- **Positive discrete-order interpretability witness**: `(ℤ, ≤)` over `Language.order` has a
complete theory admitting a parameter-free interpretable infinite discrete linear order. -/
theorem admitsEmptyInterpretableInfiniteDiscreteOrder_order_completeTheory_int :
    (Language.order.completeTheory ℤ).AdmitsEmptyInterpretableInfiniteDiscreteOrder :=
  ⟨ℤ, inferInstance, inferInstance, ℤ, inferInstance, inferInstance, inferInstance,
    orderTopology_int, inferInstance, EmptyInterpretable.refl Language.order ℤ⟩

/-- `(ℤ, ≤)` over `Language.order` has a complete theory admitting a parametrically interpretable
infinite discrete linear order. -/
theorem admitsInterpretableInfiniteDiscreteOrder_order_completeTheory_int :
    (Language.order.completeTheory ℤ).AdmitsInterpretableInfiniteDiscreteOrder :=
  admitsEmptyInterpretableInfiniteDiscreteOrder_order_completeTheory_int
    |>.admitsInterpretableInfiniteDiscreteOrder

/-- **Negative non-tautology witness**: the complete theory of `(Fin 2, ≤)` over `Language.order`
does not admit a parametrically interpretable infinite discrete linear order. -/
theorem not_admitsInterpretableInfiniteDiscreteOrder_order_completeTheory_fin_two :
    ¬ (Language.order.completeTheory (Fin 2)).AdmitsInterpretableInfiniteDiscreteOrder := by
  rintro ⟨M, hSM, hMT, D, _, _, _, _, _, ⟨_, ⟨I⟩⟩⟩
  let _ : Language.order.Structure M := hSM
  have _ : Infinite M := not_finite_iff_infinite.mp fun hfin ↦
    let _ := hfin; let _ : Finite D := Finite.of_surjective I.coord I.surjective_coord
    _root_.not_finite D
  let σ₂ : Language.order.Sentence :=
    ((BoundedFormula.equal (Term.var (Sum.inr (0 : Fin 3))) (Term.var (Sum.inr 1)) ⊔
      BoundedFormula.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 2))) ⊔
      BoundedFormula.equal (Term.var (Sum.inr 1)) (Term.var (Sum.inr 2))).alls
  have hσ₂ : (Fin 2) ⊨ σ₂ := by
    rw [Sentence.Realize, BoundedFormula.realize_alls]; intro xs
    rw [BoundedFormula.realize_sup, BoundedFormula.realize_sup]
    change (xs 0 = xs 1 ∨ xs 0 = xs 2) ∨ xs 1 = xs 2
    by_cases h01 : xs 0 = xs 1; · exact Or.inl (Or.inl h01)
    by_cases h02 : xs 0 = xs 2; · exact Or.inl (Or.inr h02)
    exact Or.inr (Fin.ext (by have := (xs 0).isLt; have := (xs 1).isLt; have := (xs 2).isLt; omega))
  let e := Infinite.natEmbedding M
  have hM := (BoundedFormula.realize_alls.mp (hMT.realize_of_mem σ₂ hσ₂)) ![e 0, e 1, e 2]
  rw [BoundedFormula.realize_sup, BoundedFormula.realize_sup] at hM
  change (e 0 = e 1 ∨ e 0 = e 2) ∨ e 1 = e 2 at hM
  rcases hM with (h | h) | h <;> exact absurd (e.injective h) (by decide)

end OrderWitnesses
end ConcreteWitnesses
end FirstOrder.Language.Theory
