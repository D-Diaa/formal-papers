module

public import Mathlib.ModelTheory.Satisfiability

/-!
# Categoricity in Power and Total Categoricity of First-Order Theories

This module develops the unbundled and universe-polymorphic API for $\kappa$-categoricity
(`Cardinal.Categorical`) and total categoricity
(`PaperLib.FirstOrder.Language.Theory.IsTotallyCategorical`) of first-order theories over
arbitrary languages, including invariance under cardinal universe lifts, cross-universe isomorphism
elimination, monotonicity under semantic consequence and theory extension, transport along
first-order language equivalences (`FirstOrder.Language.LEquiv`), and explicit non-vacuity and
non-tautology witnesses over the empty language and a single-flag relational language.

## Main declarations

- `PaperLib.Cardinal.categorical_iff`, `PaperLib.Cardinal.Categorical.nonempty_equiv`,
  `PaperLib.Cardinal.Categorical.nonempty_equiv_of_lift`,
  `PaperLib.Cardinal.categorical_lift_iff`: unbundled characterization, universe-lift invariance,
  and cross-universe isomorphism elimination for `Cardinal.Categorical`.
- `PaperLib.Cardinal.Categorical.of_model_imp`, `PaperLib.Cardinal.categorical_congr`,
  `PaperLib.Cardinal.Categorical.of_models_sentence`,
  `PaperLib.Cardinal.categorical_iff_of_models_sentence`,
  `PaperLib.Cardinal.Categorical.mono`: semantic consequence invariance and theory-extension
  monotonicity of $\kappa$-categoricity.
- `PaperLib.FirstOrder.Language.Theory.IsTotallyCategorical`,
  `PaperLib.FirstOrder.Language.Theory.isTotallyCategorical_iff`,
  `PaperLib.FirstOrder.Language.Theory.IsTotallyCategorical.categorical_of_small`: total
  categoricity in all infinite powers $\kappa \ge \max(\aleph_0, |\mathcal{L}|)$ and semantic
  monotonicity/congruence laws.
- `PaperLib.FirstOrder.Language.LEquiv.onSymbols`,
  `PaperLib.FirstOrder.Language.LEquiv.lift_card_eq_categoricity`,
  `PaperLib.FirstOrder.Language.LEquiv.onTheory`,
  `PaperLib.FirstOrder.Language.LEquiv.equivOfReduct`,
  `PaperLib.Cardinal.categorical_onTheory_iff`,
  `PaperLib.FirstOrder.Language.Theory.isTotallyCategorical_onTheory_iff`: symbol-set and theory
  bijections, reduct isomorphism lifting, and invariance of categoricity along language
  equivalences.
- `PaperLib.FirstOrder.Language.Theory.instIsTotallyCategoricalEmpty`,
  `PaperLib.FirstOrder.Language.Theory.propFlagLanguage`,
  `PaperLib.FirstOrder.Language.Theory.propFlagSentence`,
  `PaperLib.FirstOrder.Language.Theory.propFlagTrueStructure`,
  `PaperLib.FirstOrder.Language.Theory.propFlagFalseStructure`,
  `PaperLib.Cardinal.categorical_singleton_propFlagSentence`,
  `PaperLib.FirstOrder.Language.Theory.instIsTotallyCategoricalSingletonPropFlagSentence`,
  `PaperLib.Cardinal.not_categorical_two_empty_propFlagLanguage`,
  `PaperLib.Cardinal.not_categorical_aleph0_empty_propFlagLanguage`,
  `PaperLib.FirstOrder.Language.Theory.not_isTotallyCategorical_empty_propFlagLanguage`:
  empty-language and propositional-flag witnesses on nontrivial carriers.

## References

- J. Łoś, *On the categoricity in power of elementary deductive systems and some related problems*,
  Colloq. Math. **3** (1954), 58–62, `doi:10.4064/cm-3-1-58-62`.
- M. Morley, *Categoricity in power*, Trans. Amer. Math. Soc. **114** (1965), 514–538,
  `doi:10.1090/s0002-9947-1965-0175782-0`.
- K. Tent and M. Ziegler, *A Course in Model Theory*, Lecture Notes in Logic, vol. 40, Cambridge
  University Press, 2012, `doi:10.1017/cbo9781139015417`.
- W. Hodges, *A Shorter Model Theory*, Cambridge University Press, 1997, ISBN `0-521-58713-1`.
-/

public section

open Cardinal FirstOrder FirstOrder.Language

namespace PaperLib

section CategoricityInPower

universe u v w w' w₁ w₂

variable {L : Language.{u, v}}

/-- Unbundled characterization of `Cardinal.Categorical`: an $\mathcal{L}$-theory $T$ is
$\kappa$-categorical if and only if for any two nonempty models $M, N \models T$ in universe $w$ of
cardinality $\kappa$, there exists a first-order $\mathcal{L}$-isomorphism
$M \simeq_{\mathcal{L}} N$. -/
@[grind =]
theorem Cardinal.categorical_iff {κ : Cardinal.{w}} {T : L.Theory} :
    κ.Categorical T ↔
      ∀ (M N : Type w) [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T]
        [Nonempty M] [Nonempty N], #M = κ → #N = κ → Nonempty (M ≃[L] N) :=
  ⟨fun h M N _ _ _ _ _ _ hM hN ↦ h (Theory.ModelType.of T M) (Theory.ModelType.of T N) hM hN,
    fun h M N hM hN ↦ h M N hM hN⟩

/-- Direct elimination of `Cardinal.Categorical` on unbundled models in the same universe: if $T$ is
$\kappa$-categorical and $M, N \models T$ are nonempty models of cardinality $\kappa$, then there
exists a first-order $\mathcal{L}$-isomorphism $M \simeq_{\mathcal{L}} N$. -/
theorem Cardinal.Categorical.nonempty_equiv {κ : Cardinal.{w}} {T : L.Theory}
    (h : κ.Categorical T) (M N : Type w) [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T]
    [Nonempty M] [Nonempty N] (hM : #M = κ) (hN : #N = κ) :
    Nonempty (M ≃[L] N) :=
  h (Theory.ModelType.of T M) (Theory.ModelType.of T N) hM hN

/-- Cross-universe isomorphism elimination for `Cardinal.Categorical`: if $T$ is
$\kappa$-categorical for $\kappa$ in universe $w$, and $M$ (in universe $w_1$) and $N$ (in universe
$w_2$) are nonempty models of $T$ whose lifted cardinalities equal those of $\kappa$, then there
exists a first-order $\mathcal{L}$-isomorphism $M \simeq_{\mathcal{L}} N$. -/
theorem Cardinal.Categorical.nonempty_equiv_of_lift {κ : Cardinal.{w}} {T : L.Theory}
    (h : κ.Categorical T) (M : Type w₁) (N : Type w₂)
    [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T] [Nonempty M] [Nonempty N]
    (hM : Cardinal.lift.{w} #M = Cardinal.lift.{w₁} κ)
    (hN : Cardinal.lift.{w} #N = Cardinal.lift.{w₂} κ) :
    Nonempty (M ≃[L] N) := by
  rw [← Cardinal.mk_out κ] at hM hN
  obtain ⟨eM⟩ := Cardinal.lift_mk_eq'.mp hM
  obtain ⟨eN⟩ := Cardinal.lift_mk_eq'.mp hN
  let M₀ : Theory.ModelType.{u, v, w} T := (Theory.ModelType.of T M).equivInduced eM
  let N₀ : Theory.ModelType.{u, v, w} T := (Theory.ModelType.of T N).equivInduced eN
  have hM₀ : #M₀ = κ := Cardinal.mk_out κ
  have hN₀ : #N₀ = κ := Cardinal.mk_out κ
  obtain ⟨f⟩ := h M₀ N₀ hM₀ hN₀
  let isoM : M ≃[L] M₀ := eM.inducedStructureEquiv
  let isoN : N ≃[L] N₀ := eN.inducedStructureEquiv
  exact ⟨(isoN.symm.comp f).comp isoM⟩

/-- Categoricity of an $\mathcal{L}$-theory $T$ in power $\kappa$ is invariant under lifting
$\kappa$ along `Cardinal.lift`. -/
@[simp, grind =]
theorem Cardinal.categorical_lift_iff {κ : Cardinal.{w}} {T : L.Theory} :
    (Cardinal.lift.{w'} κ).Categorical T ↔ κ.Categorical T := by
  refine ⟨fun h M N hM hN ↦ ?_, fun h M N hM hN ↦ ?_⟩
  · let M' : Theory.ModelType.{u, v, max w w'} T := M.ulift.{u, v, w, w'}
    let N' : Theory.ModelType.{u, v, max w w'} T := N.ulift.{u, v, w, w'}
    have hM' : #M' = Cardinal.lift.{w'} κ := by
      change #(ULift.{w'} M) = Cardinal.lift.{w'} κ
      rw [Cardinal.mk_uLift, hM]
    have hN' : #N' = Cardinal.lift.{w'} κ := by
      change #(ULift.{w'} N) = Cardinal.lift.{w'} κ
      rw [Cardinal.mk_uLift, hN]
    obtain ⟨f⟩ := h M' N' hM' hN'
    let isoM : (M : Type w) ≃[L] M' :=
      (_root_.Equiv.ulift.{w', w}.symm : M ≃ ULift.{w'} M).inducedStructureEquiv
    let isoN : (N : Type w) ≃[L] N' :=
      (_root_.Equiv.ulift.{w', w}.symm : N ≃ ULift.{w'} N).inducedStructureEquiv
    exact ⟨(isoN.symm.comp f).comp isoM⟩
  · refine Cardinal.Categorical.nonempty_equiv_of_lift h M N ?_ ?_
    · rw [Cardinal.lift_id'.{w, w'}, hM, Cardinal.lift_umax.{w, w'}]
    · rw [Cardinal.lift_id'.{w, w'}, hN, Cardinal.lift_umax.{w, w'}]

/-- If $T_1$ is $\kappa$-categorical and every nonempty model of $T_2$ in universe $w$ is also a
model of $T_1$, then $T_2$ is $\kappa$-categorical. -/
theorem Cardinal.Categorical.of_model_imp {κ : Cardinal.{w}} {T₁ T₂ : L.Theory}
    (h : κ.Categorical T₁)
    (himp : ∀ (M : Type w) [L.Structure M] [Nonempty M], M ⊨ T₂ → M ⊨ T₁) :
    κ.Categorical T₂ := by
  rw [Cardinal.categorical_iff]
  intro M N _ _ hM hN _ _ hcardM hcardN
  have : M ⊨ T₁ := himp M hM
  have : N ⊨ T₁ := himp N hN
  exact Cardinal.Categorical.nonempty_equiv h M N hcardM hcardN

/-- Two $\mathcal{L}$-theories having the same nonempty models in universe $w$ have the same
$\kappa$-categoricity. -/
theorem Cardinal.categorical_congr {κ : Cardinal.{w}} {T₁ T₂ : L.Theory}
    (heq : ∀ (M : Type w) [L.Structure M] [Nonempty M], M ⊨ T₁ ↔ M ⊨ T₂) :
    κ.Categorical T₁ ↔ κ.Categorical T₂ :=
  ⟨fun h ↦ Cardinal.Categorical.of_model_imp h fun M _ _ hM ↦ (heq M).mpr hM,
    fun h ↦ Cardinal.Categorical.of_model_imp h fun M _ _ hM ↦ (heq M).mp hM⟩

/-- If $T_1$ is $\kappa$-categorical and every sentence $\varphi \in T_1$ is a semantic consequence
of $T_2$ ($T_2 \models \varphi$), then $T_2$ is $\kappa$-categorical. -/
theorem Cardinal.Categorical.of_models_sentence {κ : Cardinal.{w}} {T₁ T₂ : L.Theory}
    (h : κ.Categorical T₁) (himp : ∀ φ ∈ T₁, T₂ ⊨ᵇ φ) :
    κ.Categorical T₂ :=
  Cardinal.Categorical.of_model_imp h fun M _ _ _ ↦ ⟨fun φ hφ ↦ (himp φ hφ).realize_sentence M⟩

/-- Invariance of $\kappa$-categoricity under mutual semantic entailment of theories. -/
theorem Cardinal.categorical_iff_of_models_sentence {κ : Cardinal.{w}} {T₁ T₂ : L.Theory}
    (h₁₂ : ∀ φ ∈ T₁, T₂ ⊨ᵇ φ) (h₂₁ : ∀ φ ∈ T₂, T₁ ⊨ᵇ φ) :
    κ.Categorical T₁ ↔ κ.Categorical T₂ :=
  ⟨fun h ↦ Cardinal.Categorical.of_models_sentence h h₁₂,
    fun h ↦ Cardinal.Categorical.of_models_sentence h h₂₁⟩

/-- Monotonicity of $\kappa$-categoricity under theory extension: if $T_1 \subseteq T_2$ and $T_1$
is $\kappa$-categorical, then $T_2$ is $\kappa$-categorical. -/
theorem Cardinal.Categorical.mono {κ : Cardinal.{w}} {T₁ T₂ : L.Theory}
    (h : κ.Categorical T₁) (hsub : T₁ ⊆ T₂) :
    κ.Categorical T₂ :=
  Cardinal.Categorical.of_model_imp h fun _ _ _ hM ↦ Theory.Model.mono hM hsub

end CategoricityInPower

section TotalCategoricity

universe u v w

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}}

/-- An $\mathcal{L}$-theory $T$ is totally categorical if it is $\kappa$-categorical for every
cardinal $\kappa$ in the language universe `max u v` satisfying $\aleph_0 \le \kappa$ and
$|\mathcal{L}| \le \kappa$. -/
class IsTotallyCategorical (T : L.Theory) : Prop where
  /-- Categoricity in every infinite power at least the cardinality of the language. -/
  categorical : ∀ (κ : Cardinal.{max u v}), ℵ₀ ≤ κ → L.card ≤ κ → κ.Categorical T

/-- Unbundled characterization of `IsTotallyCategorical`: an $\mathcal{L}$-theory $T$ is totally
categorical if and only if it is $\kappa$-categorical for every cardinal $\kappa$ in universe
`max u v` satisfying $\aleph_0 \le \kappa$ and $|\mathcal{L}| \le \kappa$. -/
@[grind =]
theorem isTotallyCategorical_iff {T : L.Theory} :
    IsTotallyCategorical T ↔
      ∀ (κ : Cardinal.{max u v}), ℵ₀ ≤ κ → L.card ≤ κ → κ.Categorical T :=
  ⟨fun h ↦ h.categorical, fun h ↦ ⟨h⟩⟩

/-- Elimination of total categoricity to any cardinal $\kappa$ in universe $w$ that is small
relative to `max u v` and satisfies $\aleph_0 \le \kappa$ and $|\mathcal{L}| \le \kappa$ after
lifting. -/
theorem IsTotallyCategorical.categorical_of_small {T : L.Theory} [hT : IsTotallyCategorical T]
    {κ : Cardinal.{w}} [Small.{max u v} κ.out] (hinf : ℵ₀ ≤ κ)
    (hcard : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ) :
    κ.Categorical T := by
  let κ₀ : Cardinal.{max u v} := #(Shrink.{max u v} κ.out)
  have hlift : Cardinal.lift.{w} κ₀ = Cardinal.lift.{max u v} κ := by
    dsimp [κ₀]
    rw [Cardinal.lift_mk_shrink', Cardinal.mk_out]
  have hinf₀ : ℵ₀ ≤ κ₀ := by
    rw [← Cardinal.lift_le.{w}, Cardinal.lift_aleph0, hlift]
    exact Cardinal.aleph0_le_lift.mpr hinf
  have hcard₀ : L.card ≤ κ₀ := by
    rw [← Cardinal.lift_le.{w}, hlift]
    exact hcard
  have hcat₀ : κ₀.Categorical T := hT.categorical κ₀ hinf₀ hcard₀
  rw [Cardinal.categorical_iff]
  intro M N _ _ _ _ _ _ hM hN
  refine Cardinal.Categorical.nonempty_equiv_of_lift hcat₀ M N ?_ ?_
  · rw [hM, hlift.symm]
  · rw [hN, hlift.symm]

/-- If $T_1$ is totally categorical and every nonempty model of $T_2$ in universe `max u v` is a
model of $T_1$, then $T_2$ is totally categorical. -/
theorem IsTotallyCategorical.of_model_imp {T₁ T₂ : L.Theory} (h : IsTotallyCategorical T₁)
    (himp : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ T₂ → M ⊨ T₁) :
    IsTotallyCategorical T₂ :=
  ⟨fun κ hinf hcard ↦ Cardinal.Categorical.of_model_imp (h.categorical κ hinf hcard) himp⟩

/-- Two $\mathcal{L}$-theories with the same nonempty models in universe `max u v` have identical
total categoricity. -/
theorem isTotallyCategorical_congr {T₁ T₂ : L.Theory}
    (heq : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ T₁ ↔ M ⊨ T₂) :
    IsTotallyCategorical T₁ ↔ IsTotallyCategorical T₂ :=
  ⟨fun h ↦ h.of_model_imp fun M _ _ hM ↦ (heq M).mpr hM,
    fun h ↦ h.of_model_imp fun M _ _ hM ↦ (heq M).mp hM⟩

/-- If $T_1$ is totally categorical and $T_2 \models \varphi$ for all $\varphi \in T_1$, then $T_2$
is totally categorical. -/
theorem IsTotallyCategorical.of_models_sentence {T₁ T₂ : L.Theory} (h : IsTotallyCategorical T₁)
    (himp : ∀ φ ∈ T₁, T₂ ⊨ᵇ φ) :
    IsTotallyCategorical T₂ :=
  ⟨fun κ hinf hcard ↦ Cardinal.Categorical.of_models_sentence (h.categorical κ hinf hcard) himp⟩

/-- Invariance of total categoricity under mutual semantic entailment of theories. -/
theorem isTotallyCategorical_iff_of_models_sentence {T₁ T₂ : L.Theory}
    (h₁₂ : ∀ φ ∈ T₁, T₂ ⊨ᵇ φ) (h₂₁ : ∀ φ ∈ T₂, T₁ ⊨ᵇ φ) :
    IsTotallyCategorical T₁ ↔ IsTotallyCategorical T₂ :=
  ⟨fun h ↦ h.of_models_sentence h₁₂, fun h ↦ h.of_models_sentence h₂₁⟩

/-- Monotonicity of total categoricity under theory extension $T_1 \subseteq T_2$. -/
theorem IsTotallyCategorical.mono {T₁ T₂ : L.Theory} (h : IsTotallyCategorical T₁)
    (hsub : T₁ ⊆ T₂) :
    IsTotallyCategorical T₂ :=
  ⟨fun κ hinf hcard ↦ Cardinal.Categorical.mono (h.categorical κ hinf hcard) hsub⟩

end FirstOrder.Language.Theory

end TotalCategoricity

section LanguageEquivTransport

universe u v u' v' u'' v'' w w'

namespace FirstOrder.Language.LEquiv

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {L'' : Language.{u'', v''}}

/-- Bijection on $n$-ary function symbols induced by a language equivalence. -/
@[expose]
def onFunctions (e : L ≃ᴸ L') (n : ℕ) : L.Functions n ≃ L'.Functions n where
  toFun f := e.toLHom.onFunction f
  invFun f := e.invLHom.onFunction f
  left_inv f := congr_fun (congr_fun (congr_arg LHom.onFunction e.left_inv) n) f
  right_inv f := congr_fun (congr_fun (congr_arg LHom.onFunction e.right_inv) n) f

/-- Evaluation of `LEquiv.onFunctions` on an $n$-ary function symbol. -/
@[simp, grind =]
theorem onFunctions_apply (e : L ≃ᴸ L') (n : ℕ) (f : L.Functions n) :
    onFunctions e n f = e.toLHom.onFunction f := rfl

/-- Evaluation of the inverse of `LEquiv.onFunctions` on an $n$-ary function symbol. -/
@[simp]
theorem onFunctions_symm_apply (e : L ≃ᴸ L') (n : ℕ) (f : L'.Functions n) :
    (onFunctions e n).symm f = e.invLHom.onFunction f := rfl

/-- Bijection on $n$-ary relation symbols induced by a language equivalence. -/
@[expose]
def onRelations (e : L ≃ᴸ L') (n : ℕ) : L.Relations n ≃ L'.Relations n where
  toFun r := e.toLHom.onRelation r
  invFun r := e.invLHom.onRelation r
  left_inv r := congr_fun (congr_fun (congr_arg LHom.onRelation e.left_inv) n) r
  right_inv r := congr_fun (congr_fun (congr_arg LHom.onRelation e.right_inv) n) r

/-- Evaluation of `LEquiv.onRelations` on an $n$-ary relation symbol. -/
@[simp, grind =]
theorem onRelations_apply (e : L ≃ᴸ L') (n : ℕ) (r : L.Relations n) :
    onRelations e n r = e.toLHom.onRelation r := rfl

/-- Evaluation of the inverse of `LEquiv.onRelations` on an $n$-ary relation symbol. -/
@[simp]
theorem onRelations_symm_apply (e : L ≃ᴸ L') (n : ℕ) (r : L'.Relations n) :
    (onRelations e n).symm r = e.invLHom.onRelation r := rfl

/-- Bijection between symbol sets induced by a first-order language equivalence. -/
@[expose]
def onSymbols (e : L ≃ᴸ L') : L.Symbols ≃ L'.Symbols :=
  _root_.Equiv.sumCongr (_root_.Equiv.sigmaCongrRight (onFunctions e))
    (_root_.Equiv.sigmaCongrRight (onRelations e))

/-- Explicit definition of `LEquiv.onSymbols` as the disjoint-sum congruence of `onFunctions` and
`onRelations` across all arities. -/
theorem onSymbols_def (e : L ≃ᴸ L') :
    onSymbols e =
      _root_.Equiv.sumCongr (_root_.Equiv.sigmaCongrRight (onFunctions e))
        (_root_.Equiv.sigmaCongrRight (onRelations e)) := rfl

/-- Action of `LEquiv.onSymbols` on an $n$-ary function symbol. -/
@[simp, grind =]
theorem onSymbols_inl (e : L ≃ᴸ L') (n : ℕ) (f : L.Functions n) :
    onSymbols e (Sum.inl ⟨n, f⟩) = Sum.inl ⟨n, e.toLHom.onFunction f⟩ := rfl

/-- Action of `LEquiv.onSymbols` on an $n$-ary relation symbol. -/
@[simp, grind =]
theorem onSymbols_inr (e : L ≃ᴸ L') (n : ℕ) (r : L.Relations n) :
    onSymbols e (Sum.inr ⟨n, r⟩) = Sum.inr ⟨n, e.toLHom.onRelation r⟩ := rfl

/-- Symmetry of `LEquiv.onSymbols` agrees with `onSymbols` of the inverse language equivalence. -/
@[simp]
theorem onSymbols_symm (e : L ≃ᴸ L') : (onSymbols e).symm = onSymbols e.symm := rfl

/-- Equivalent first-order languages have equal lifted symbol cardinalities. -/
theorem lift_card_eq_categoricity (e : L ≃ᴸ L') :
    Cardinal.lift.{max u' v'} L.card = Cardinal.lift.{max u v} L'.card :=
  Cardinal.mk_congr_lift (onSymbols e)

/-- Equivalent first-order languages in the same universes have equal symbol cardinalities. -/
theorem card_eq {L₁ L₂ : Language.{u, v}} (e : L₁ ≃ᴸ L₂) : L₁.card = L₂.card :=
  Cardinal.mk_congr (onSymbols e)

end FirstOrder.Language.LEquiv

section LHomCategoricity

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {L'' : Language.{u'', v''}}

/-- Pushing a theory along the identity language homomorphism leaves it unchanged. -/
@[simp, grind =]
theorem FirstOrder.Language.LHom.id_onTheory_categoricity (T : L.Theory) :
    (LHom.id L).onTheory T = T := by
  ext φ
  simp [LHom.onTheory, LHom.onSentence, LHom.onFormula]

/-- Pushing a theory along a composition of language homomorphisms composes their pushforwards. -/
@[simp, grind =]
theorem FirstOrder.Language.LHom.comp_onTheory_categoricity (g : L' →ᴸ L'') (f : L →ᴸ L')
    (T : L.Theory) :
    (g.comp f).onTheory T = g.onTheory (f.onTheory T) := by
  simp only [LHom.onTheory, LHom.onSentence, LHom.onFormula, LHom.comp_onBoundedFormula,
    Set.image_comp]

end LHomCategoricity

namespace FirstOrder.Language.LEquiv

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {L'' : Language.{u'', v''}}

/-- Bijection on theories induced by pushing sentences forward along a language equivalence. -/
@[expose]
def onTheory (e : L ≃ᴸ L') : L.Theory ≃ L'.Theory :=
  _root_.Equiv.setCongr e.onSentence

/-- Explicit definition of `LEquiv.onTheory` as set congruence along `LEquiv.onSentence`. -/
theorem onTheory_def (e : L ≃ᴸ L') : onTheory e = _root_.Equiv.setCongr e.onSentence := rfl

/-- Evaluation of `LEquiv.onTheory` agrees with `LHom.onTheory` along `e.toLHom`. -/
@[simp, grind =]
theorem onTheory_apply (e : L ≃ᴸ L') (T : L.Theory) :
    onTheory e T = e.toLHom.onTheory T := rfl

/-- Symmetry of `LEquiv.onTheory` agrees with `onTheory` of the inverse language equivalence. -/
@[simp]
theorem onTheory_symm (e : L ≃ᴸ L') : (onTheory e).symm = onTheory e.symm := rfl

/-- Evaluation of the inverse of `LEquiv.onTheory` agrees with `LHom.onTheory` along
`e.invLHom`. -/
theorem onTheory_symm_apply (e : L ≃ᴸ L') (T' : L'.Theory) :
    (onTheory e).symm T' = e.invLHom.onTheory T' := rfl

/-- Pushing a theory along the identity language equivalence leaves it unchanged. -/
theorem onTheory_refl (T : L.Theory) : onTheory (LEquiv.refl L) T = T := by
  simp

/-- Pushing a theory along a composition of language equivalences composes their pushforwards. -/
theorem onTheory_trans (e₁ : L ≃ᴸ L') (e₂ : L' ≃ᴸ L'') (T : L.Theory) :
    onTheory (e₁.trans e₂) T = onTheory e₂ (onTheory e₁ T) := by
  simp

/-- Every $\mathcal{L}$-isomorphism between the $e$-reducts of two $\mathcal{L}'$-structures lifts
to an $\mathcal{L}'$-isomorphism between the original $\mathcal{L}'$-structures. -/
@[expose]
def equivOfReduct (e : L ≃ᴸ L') {M : Type w} {N : Type w'} [L'.Structure M] [L'.Structure N]
    (f : @Language.Equiv L M N (e.toLHom.reduct M) (e.toLHom.reduct N)) : M ≃[L'] N where
  toEquiv := @Language.Equiv.toEquiv L M N (e.toLHom.reduct M) (e.toLHom.reduct N) f
  map_fun' fn x := by
    let _ := e.toLHom.reduct M
    let _ := e.toLHom.reduct N
    have h1 : @Structure.funMap L M (e.toLHom.reduct M) _ (e.invLHom.onFunction fn) x =
        Structure.funMap fn x := by
      change Structure.funMap ((e.toLHom.comp e.invLHom).onFunction fn) x = _
      rw [e.right_inv]; rfl
    have h2 : @Structure.funMap L N (e.toLHom.reduct N) _ (e.invLHom.onFunction fn)
        (f.toFun ∘ x) = Structure.funMap fn (f.toFun ∘ x) := by
      change Structure.funMap ((e.toLHom.comp e.invLHom).onFunction fn) (f.toFun ∘ x) = _
      rw [e.right_inv]; rfl
    rw [← h1, ← h2]
    exact f.map_fun' (e.invLHom.onFunction fn) x
  map_rel' r x := by
    let _ := e.toLHom.reduct M
    let _ := e.toLHom.reduct N
    have h1 : @Structure.RelMap L M (e.toLHom.reduct M) _ (e.invLHom.onRelation r) x =
        Structure.RelMap r x := by
      change Structure.RelMap ((e.toLHom.comp e.invLHom).onRelation r) x = _
      rw [e.right_inv]; rfl
    have h2 : @Structure.RelMap L N (e.toLHom.reduct N) _ (e.invLHom.onRelation r)
        (f.toFun ∘ x) = Structure.RelMap r (f.toFun ∘ x) := by
      change Structure.RelMap ((e.toLHom.comp e.invLHom).onRelation r) (f.toFun ∘ x) = _
      rw [e.right_inv]; rfl
    rw [← h1, ← h2]
    exact f.map_rel' (e.invLHom.onRelation r) x

/-- The underlying carrier bijection of `e.equivOfReduct f` agrees with that of `f`. -/
theorem equivOfReduct_toEquiv (e : L ≃ᴸ L') {M : Type w} {N : Type w'}
    [L'.Structure M] [L'.Structure N]
    (f : @Language.Equiv L M N (e.toLHom.reduct M) (e.toLHom.reduct N)) :
    (equivOfReduct e f).toEquiv =
      @Language.Equiv.toEquiv L M N (e.toLHom.reduct M) (e.toLHom.reduct N) f := rfl

/-- Pointwise evaluation of `e.equivOfReduct f` agrees with `f`. -/
@[simp, grind =]
theorem equivOfReduct_apply (e : L ≃ᴸ L') {M : Type w} {N : Type w'}
    [L'.Structure M] [L'.Structure N]
    (f : @Language.Equiv L M N (e.toLHom.reduct M) (e.toLHom.reduct N)) (x : M) :
    equivOfReduct e f x =
      @DFunLike.coe _ M (fun _ ↦ N) (@EquivLike.toFunLike _ M N
        (@Language.Equiv.instEquivLike L M N (e.toLHom.reduct M) (e.toLHom.reduct N))) f x := rfl

/-- Pointwise evaluation of `(e.equivOfReduct f).symm` agrees with `f.symm`. -/
@[simp]
theorem equivOfReduct_symm_apply (e : L ≃ᴸ L') {M : Type w} {N : Type w'}
    [L'.Structure M] [L'.Structure N]
    (f : @Language.Equiv L M N (e.toLHom.reduct M) (e.toLHom.reduct N)) (y : N) :
    (equivOfReduct e f).symm y =
      (@Language.Equiv.symm L M N (e.toLHom.reduct M) (e.toLHom.reduct N) f).toFun y := rfl

end FirstOrder.Language.LEquiv

/-- Transport of $\kappa$-categoricity forward along a language equivalence. -/
theorem Cardinal.Categorical.onTheory {L : Language.{u, v}} {L' : Language.{u', v'}}
    (e : L ≃ᴸ L') {T : L.Theory} {κ : Cardinal.{w}} (h : κ.Categorical T) :
    κ.Categorical (e.toLHom.onTheory T) := by
  intro M N hM hN
  obtain ⟨f⟩ := h (M.reduct e.toLHom) (N.reduct e.toLHom) hM hN
  exact ⟨FirstOrder.Language.LEquiv.equivOfReduct e f⟩

/-- Invariance of $\kappa$-categoricity under pushing a theory along a language equivalence. -/
@[simp, grind =]
theorem Cardinal.categorical_onTheory_iff {L : Language.{u, v}} {L' : Language.{u', v'}}
    (e : L ≃ᴸ L') {T : L.Theory} {κ : Cardinal.{w}} :
    κ.Categorical (e.toLHom.onTheory T) ↔ κ.Categorical T := by
  refine ⟨fun h ↦ ?_, fun h ↦ Cardinal.Categorical.onTheory e h⟩
  have heq : e.symm.toLHom.onTheory (e.toLHom.onTheory T) = T :=
    (FirstOrder.Language.LEquiv.onTheory e).symm_apply_apply T
  exact heq ▸ Cardinal.Categorical.onTheory e.symm h

/-- Transport of total categoricity forward along a language equivalence in the same universe. -/
theorem FirstOrder.Language.Theory.IsTotallyCategorical.onTheory {L L' : Language.{u, v}}
    (e : L ≃ᴸ L') {T : L.Theory} (h : Theory.IsTotallyCategorical T) :
    Theory.IsTotallyCategorical (e.toLHom.onTheory T) :=
  ⟨fun κ hinf hcard ↦ Cardinal.Categorical.onTheory e
    (h.categorical κ hinf ((FirstOrder.Language.LEquiv.card_eq e).trans_le hcard))⟩

/-- Invariance of total categoricity under pushing a theory along a language equivalence in the same
universe. -/
@[grind =]
theorem FirstOrder.Language.Theory.isTotallyCategorical_onTheory_iff {L L' : Language.{u, v}}
    (e : L ≃ᴸ L') {T : L.Theory} :
    Theory.IsTotallyCategorical (e.toLHom.onTheory T) ↔ Theory.IsTotallyCategorical T := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.onTheory e⟩
  have heq : e.symm.toLHom.onTheory (e.toLHom.onTheory T) = T :=
    (FirstOrder.Language.LEquiv.onTheory e).symm_apply_apply T
  exact heq ▸ h.onTheory e.symm

end LanguageEquivTransport

section FlagWitnesses

universe w

namespace FirstOrder.Language.Theory

/-- Every theory over the empty first-order language is totally categorical. -/
instance instIsTotallyCategoricalEmpty (T : Language.empty.Theory) : IsTotallyCategorical T where
  categorical κ _ _ := _root_.Cardinal.empty_theory_categorical κ T

/-- Relational first-order language with a single $0$-ary relation symbol and no function symbols
or higher-arity relation symbols, used for non-vacuity and non-tautology witnesses of
categoricity. -/
@[expose]
def propFlagLanguage : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 0 => Unit
    | _ + 1 => Empty

/-- `propFlagLanguage` has no $n$-ary function symbols for any $n$. -/
@[simp]
lemma propFlagLanguage_functions (n : ℕ) :
    propFlagLanguage.Functions n = Empty := rfl

/-- `propFlagLanguage` has `Unit` as its type of $0$-ary relation symbols. -/
@[simp]
lemma propFlagLanguage_relations_zero :
    propFlagLanguage.Relations 0 = Unit := rfl

/-- `propFlagLanguage` has no $(n + 1)$-ary relation symbols for any $n$. -/
@[simp]
lemma propFlagLanguage_relations_succ (n : ℕ) :
    propFlagLanguage.Relations (n + 1) = Empty := rfl

/-- `propFlagLanguage` is a relational first-order language. -/
instance instIsRelationalPropFlagLanguage : propFlagLanguage.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- The symbol cardinality of `propFlagLanguage` is $1$. -/
@[simp]
theorem card_propFlagLanguage : propFlagLanguage.card = 1 := by
  rw [Language.card_eq_card_functions_add_card_relations,
    _root_.Cardinal.sum_nat_eq_add_sum_succ
      fun l ↦ _root_.Cardinal.lift.{0} #(propFlagLanguage.Relations l)]
  simp [propFlagLanguage]

/-- The atomic sentence asserting the unique $0$-ary relation symbol of `propFlagLanguage`. -/
@[expose]
def propFlagSentence : propFlagLanguage.Sentence :=
  Relations.boundedFormula (L := propFlagLanguage) (n := 0) (l := 0) () finZeroElim

/-- Explicit formula definition of `propFlagSentence` as the $0$-ary atomic relation sentence. -/
theorem propFlagSentence_def :
    propFlagSentence =
      Relations.boundedFormula (L := propFlagLanguage) (n := 0) (l := 0) () finZeroElim := rfl

/-- A structure $M$ over `propFlagLanguage` realizes `propFlagSentence` if and only if the unique
$0$-ary relation holds on the empty tuple in $M$. -/
@[simp, grind =]
theorem realize_propFlagSentence_iff (M : Type*) [propFlagLanguage.Structure M] :
    M ⊨ propFlagSentence ↔
      Structure.RelMap (L := propFlagLanguage) (M := M) (n := 0) () finZeroElim :=
  Eq.to_iff (congrArg (Structure.RelMap (L := propFlagLanguage) (M := M) (n := 0) ())
    (Subsingleton.elim _ finZeroElim))

/-- Structure on an arbitrary carrier `V` over `propFlagLanguage` in which the $0$-ary relation
holds. -/
@[expose, instance_reducible]
def propFlagTrueStructure (V : Type*) : propFlagLanguage.Structure V where
  funMap f := Empty.elim f
  RelMap {n} r _ :=
    match n, r with
    | 0, () => True
    | _ + 1, r => Empty.elim r

/-- Function-symbol interpretation in `propFlagTrueStructure` is vacuous. -/
@[simp]
lemma propFlagTrueStructure_funMap (V : Type*) {n : ℕ} (f : propFlagLanguage.Functions n)
    (x : Fin n → V) :
    (propFlagTrueStructure V).funMap f x = Empty.elim f := by cases f

/-- The unique $0$-ary relation symbol holds in `propFlagTrueStructure`. -/
@[simp, grind =]
lemma propFlagTrueStructure_relMap_zero (V : Type*) (x : Fin 0 → V) :
    @Structure.RelMap _ _ (propFlagTrueStructure V) 0 () x ↔ True := Iff.rfl

/-- Structure on an arbitrary carrier `V` over `propFlagLanguage` in which the $0$-ary relation
fails. -/
@[expose, instance_reducible]
def propFlagFalseStructure (V : Type*) : propFlagLanguage.Structure V where
  funMap f := Empty.elim f
  RelMap {n} r _ :=
    match n, r with
    | 0, () => False
    | _ + 1, r => Empty.elim r

/-- Function-symbol interpretation in `propFlagFalseStructure` is vacuous. -/
@[simp]
lemma propFlagFalseStructure_funMap (V : Type*) {n : ℕ} (f : propFlagLanguage.Functions n)
    (x : Fin n → V) :
    (propFlagFalseStructure V).funMap f x = Empty.elim f := by cases f

/-- The unique $0$-ary relation symbol fails in `propFlagFalseStructure`. -/
@[simp, grind =]
lemma propFlagFalseStructure_relMap_zero (V : Type*) (x : Fin 0 → V) :
    @Structure.RelMap _ _ (propFlagFalseStructure V) 0 () x ↔ False := Iff.rfl

/-- Any carrier `V` equipped with `propFlagTrueStructure V` models `{propFlagSentence}`. -/
theorem model_singleton_propFlagSentence_true (V : Type*) :
    @Theory.Model propFlagLanguage V (propFlagTrueStructure V)
      ({propFlagSentence} : propFlagLanguage.Theory) := by
  let _ : propFlagLanguage.Structure V := propFlagTrueStructure V
  refine ⟨fun φ hφ ↦ ?_⟩
  rcases Set.mem_singleton_iff.mp hφ with rfl
  exact (realize_propFlagSentence_iff V).mpr trivial

end FirstOrder.Language.Theory

/-- Non-vacuity witness for `Cardinal.Categorical`: over `propFlagLanguage`, the single-sentence
theory `{propFlagSentence}` is $\kappa$-categorical for every cardinal $\kappa$. -/
theorem Cardinal.categorical_singleton_propFlagSentence (κ : _root_.Cardinal.{w}) :
    κ.Categorical
      ({FirstOrder.Language.Theory.propFlagSentence} :
        FirstOrder.Language.Theory.propFlagLanguage.Theory) := by
  intro M N hM hN
  obtain ⟨e⟩ := _root_.Cardinal.eq.mp (hM.trans hN.symm)
  refine ⟨{ toEquiv := e, map_fun' := fun f _ ↦ Empty.elim f, map_rel' := ?_ }⟩
  intro n r x
  match n, r with
  | 0, () =>
    have hM_rel : M ⊨ FirstOrder.Language.Theory.propFlagSentence :=
      Theory.realize_sentence_of_mem
        ({FirstOrder.Language.Theory.propFlagSentence} :
          FirstOrder.Language.Theory.propFlagLanguage.Theory)
        (Set.mem_singleton FirstOrder.Language.Theory.propFlagSentence)
    have hN_rel : N ⊨ FirstOrder.Language.Theory.propFlagSentence :=
      Theory.realize_sentence_of_mem
        ({FirstOrder.Language.Theory.propFlagSentence} :
          FirstOrder.Language.Theory.propFlagLanguage.Theory)
        (Set.mem_singleton FirstOrder.Language.Theory.propFlagSentence)
    rw [FirstOrder.Language.Theory.realize_propFlagSentence_iff] at hM_rel hN_rel
    have hNx : Structure.RelMap (L := FirstOrder.Language.Theory.propFlagLanguage)
        (M := N) (n := 0) () (e ∘ x) :=
      (congrArg (Structure.RelMap (L := FirstOrder.Language.Theory.propFlagLanguage)
        (M := N) (n := 0) ()) (Subsingleton.elim (e ∘ x) finZeroElim)).mpr hN_rel
    have hMx : Structure.RelMap (L := FirstOrder.Language.Theory.propFlagLanguage)
        (M := M) (n := 0) () x :=
      (congrArg (Structure.RelMap (L := FirstOrder.Language.Theory.propFlagLanguage)
        (M := M) (n := 0) ()) (Subsingleton.elim x finZeroElim)).mpr hM_rel
    exact ⟨fun _ ↦ hMx, fun _ ↦ hNx⟩
  | _ + 1, r => exact Empty.elim r

namespace FirstOrder.Language.Theory

/-- Positive non-vacuity witness for `IsTotallyCategorical`: `{propFlagSentence}` is totally
categorical. -/
instance instIsTotallyCategoricalSingletonPropFlagSentence :
    IsTotallyCategorical ({propFlagSentence} : propFlagLanguage.Theory) where
  categorical κ _ _ := PaperLib.Cardinal.categorical_singleton_propFlagSentence κ

end FirstOrder.Language.Theory

/-- Finite non-tautology witness on `[Nontrivial]` two-element carriers: the empty theory over
`propFlagLanguage` is not $2$-categorical. -/
theorem Cardinal.not_categorical_two_empty_propFlagLanguage :
    ¬ _root_.Cardinal.Categorical (2 : _root_.Cardinal.{0})
      (∅ : FirstOrder.Language.Theory.propFlagLanguage.Theory) := by
  intro hcat
  let M : Theory.ModelType.{0, 0, 0}
      (∅ : FirstOrder.Language.Theory.propFlagLanguage.Theory) :=
    @Theory.ModelType.of FirstOrder.Language.Theory.propFlagLanguage ∅ (Fin 2)
      (FirstOrder.Language.Theory.propFlagTrueStructure (Fin 2))
      (@Language.model_empty _ _ (FirstOrder.Language.Theory.propFlagTrueStructure (Fin 2)))
      inferInstance
  let N : Theory.ModelType.{0, 0, 0}
      (∅ : FirstOrder.Language.Theory.propFlagLanguage.Theory) :=
    @Theory.ModelType.of FirstOrder.Language.Theory.propFlagLanguage ∅ (Fin 2)
      (FirstOrder.Language.Theory.propFlagFalseStructure (Fin 2))
      (@Language.model_empty _ _ (FirstOrder.Language.Theory.propFlagFalseStructure (Fin 2)))
      inferInstance
  have hcard : #(Fin 2) = (2 : _root_.Cardinal.{0}) := by simp
  obtain ⟨f⟩ := hcat M N hcard hcard
  exact (@Language.Equiv.map_rel FirstOrder.Language.Theory.propFlagLanguage _ _
    (FirstOrder.Language.Theory.propFlagTrueStructure _)
    (FirstOrder.Language.Theory.propFlagFalseStructure _)
    f 0 () finZeroElim).mpr trivial

/-- Countably infinite non-tautology witness on `ℕ`: the empty theory over `propFlagLanguage` is
not $\aleph_0$-categorical. -/
theorem Cardinal.not_categorical_aleph0_empty_propFlagLanguage :
    ¬ _root_.Cardinal.Categorical (ℵ₀ : _root_.Cardinal.{0})
      (∅ : FirstOrder.Language.Theory.propFlagLanguage.Theory) := by
  intro hcat
  let M : Theory.ModelType.{0, 0, 0}
      (∅ : FirstOrder.Language.Theory.propFlagLanguage.Theory) :=
    @Theory.ModelType.of FirstOrder.Language.Theory.propFlagLanguage ∅ ℕ
      (FirstOrder.Language.Theory.propFlagTrueStructure ℕ)
      (@Language.model_empty _ _ (FirstOrder.Language.Theory.propFlagTrueStructure ℕ))
      inferInstance
  let N : Theory.ModelType.{0, 0, 0}
      (∅ : FirstOrder.Language.Theory.propFlagLanguage.Theory) :=
    @Theory.ModelType.of FirstOrder.Language.Theory.propFlagLanguage ∅ ℕ
      (FirstOrder.Language.Theory.propFlagFalseStructure ℕ)
      (@Language.model_empty _ _ (FirstOrder.Language.Theory.propFlagFalseStructure ℕ))
      inferInstance
  obtain ⟨f⟩ := hcat M N _root_.Cardinal.mk_nat _root_.Cardinal.mk_nat
  exact (@Language.Equiv.map_rel FirstOrder.Language.Theory.propFlagLanguage _ _
    (FirstOrder.Language.Theory.propFlagTrueStructure _)
    (FirstOrder.Language.Theory.propFlagFalseStructure _)
    f 0 () finZeroElim).mpr trivial

/-- Negative non-tautology witness for `IsTotallyCategorical`: the empty theory over
`propFlagLanguage` is not totally categorical. -/
theorem FirstOrder.Language.Theory.not_isTotallyCategorical_empty_propFlagLanguage :
    ¬ IsTotallyCategorical (∅ : propFlagLanguage.Theory) := by
  intro htot
  apply PaperLib.Cardinal.not_categorical_aleph0_empty_propFlagLanguage
  exact htot.categorical ℵ₀ le_rfl (by simp)

end FlagWitnesses

end PaperLib
