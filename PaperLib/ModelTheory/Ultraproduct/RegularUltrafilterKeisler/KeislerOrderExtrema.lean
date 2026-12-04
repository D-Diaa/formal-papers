module

public import PaperLib.ModelTheory.Ultraproduct.RegularUltrafilterKeisler.PrefixTreeLaminar

import PaperLib.ModelTheory.Ultraproduct.RegularUltrafilterKeisler.RegularUltrafilterSaturation
import PaperLib.ModelTheory.Ultraproduct.RegularUltrafilterKeisler.StrictOrderGoodness
import PaperLib.ModelTheory.LinearOrder.DenseOrder
import PaperLib.ModelTheory.Saturation.Basic
import PaperLib.ModelTheory.Saturation.Defs
import PaperLib.ModelTheory.Saturation.GoodUltraproduct
import PaperLib.ModelTheory.Saturation.TupleEquivalence
import PaperLib.Order.Filter.FubiniSum
import PaperLib.Order.Filter.GoodUltrafilter.Construction
import PaperLib.Order.Filter.GoodUltrafilter.FubiniProd
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Small.Defs
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Order
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Skolem
import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.Cofinite
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Keisler's Saturation Order, Uniformly Bounded Definable Types, and Maximal Theories

This module develops Keisler's saturation preorder $\trianglelefteq$ on first-order theories across
$\kappa$-regular ultrafilters (`PaperLib.Ultrafilter.IsRegular`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), building on `RegularUltrafilterSaturation`,
`PrefixTreeLaminar`, and Shelah's Theorem VI.2.6 in `StrictOrderGoodness`:

1. **Keisler's Saturation Preorder (`KeislerLe`)**:
   - `KeislerLe T₁ T₂`: across all infinite cardinals `κ` and `κ`-regular ultrafilters `U` on index
     types of cardinality `κ`, saturation of `T₂` by `U` (`IsUltrafilterSaturating T₂ U κ`) implies
     saturation of `T₁` by `U`, with reflexivity (`keislerLe_refl`) and transitivity
     (`keislerLe_trans`).
2. **Uniformly Bounded Definable `φ`-Types (Uniform Bounded Exclusion) and Minimal Theories**:
   - `HasUniformlyBoundedDefinableTypes T`: uniform strong minimality / bounded finite-or-cofinite
     exclusion for every formula `φ(x, y)` across models of `T` (a sufficient condition for NFCP
     and regular-ultrafilter saturation without goodness).
   - `isUltrafilterSaturating_of_boundedExclusion`: every countable-language theory with
     `HasUniformlyBoundedDefinableTypes` is saturated at `κ⁺` by every `κ`-regular ultrafilter
     (without goodness).
   - `keislerOrder_emptyInfinite_isMinimal`: `Language.empty.infiniteTheory` is minimal in
     Keisler's order (`KeislerLe Language.empty.infiniteTheory T` for all `T`).
3. **Keisler's Goodness Characterization and Maximality of `finSetTheory`, SOP Theories,
   and `DLO`**:
   - `finSetLanguage`, `FinSetCarrier`, `finSetTheory`: complete countable-language theory of an
     infinite atom domain with finite subsets and finite families of finite subsets under
     membership, with `isUltrafilterSaturating_finiteSetTheory_iff_isKappaGood` and
     `keislerOrder_finiteSetTheory_isMaximal`.
   - `keislerOrder_isMaximal_of_hasStrictOrderProperty`: by Shelah's Theorem VI.2.6, every
     countable-language theory with the strict order property (`HasStrictOrderProperty T`) belongs
     to the maximum Keisler class (`∀ T', KeislerLe T' T`).
   - `hasStrictOrderProperty_dlo`, `hasStrictOrderProperty_strictDLO`,
     `hasStrictOrderProperty_finSetTheory`, `not_hasStrictOrderProperty_emptyInfinite`,
     `isUltrafilterSaturating_dlo_iff_isKappaGood`, `not_keislerLe_dlo_emptyInfinite`,
     `exists_regularGood_saturating_dlo`, and `keislerOrder_dloIsMaximal_underRegularGood`:
     `Language.order.dlo` saturates at `κ⁺` iff `U` is `κ⁺`-good, lies strictly above
     `Language.empty.infiniteTheory` (via a non-good `2^ℵ₀`-regular Fubini-product ultrafilter),
     and belongs to the maximum Keisler class among all countable-language theories!
-/

public section

open Cardinal Filter FirstOrder FirstOrder.Language Set

namespace PaperLib.ModelTheory.GrothendieckKeislerVaught

universe u₁ v₁ u₂ v₂ u₃ v₃ u v w w₁ w₂ w₃

/-! ### 1. Keisler's Saturation Preorder -/

section KeislerPreorder

/-- **Keisler's Saturation Preorder**: `T₁ ⊴ T₂` (`KeislerLe T₁ T₂`) holds if for every infinite
cardinal `κ`, every index type `I` of cardinality `κ`, and every `κ`-regular ultrafilter `U` on `I`,
whenever `U` saturates `T₂` at `κ⁺`, `U` also saturates `T₁` at `κ⁺`. -/
def KeislerLe {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (T₁ : L₁.Theory) (T₂ : L₂.Theory) : Prop :=
  ∀ (κ : Cardinal.{u}), ℵ₀ ≤ κ →
    ∀ (I : Type u) (U : Ultrafilter I), #I = κ → PaperLib.Ultrafilter.IsRegular U κ →
      IsUltrafilterSaturating.{u₂, v₂, u, w₂} T₂ U κ →
        IsUltrafilterSaturating.{u₁, v₁, u, w₁} T₁ U κ

/-- Logical unfolding of `KeislerLe`. -/
@[grind =]
theorem keislerLe_iff {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} :
    KeislerLe.{u₁, v₁, u₂, v₂, u, w₁, w₂} T₁ T₂ ↔
      ∀ (κ : Cardinal.{u}), ℵ₀ ≤ κ →
        ∀ (I : Type u) (U : Ultrafilter I), #I = κ → PaperLib.Ultrafilter.IsRegular U κ →
          IsUltrafilterSaturating.{u₂, v₂, u, w₂} T₂ U κ →
            IsUltrafilterSaturating.{u₁, v₁, u, w₁} T₁ U κ :=
  Iff.rfl

/-- Definitional unfolding of `KeislerLe`. -/
theorem keislerLe_def {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (T₁ : L₁.Theory) (T₂ : L₂.Theory) :
    KeislerLe.{u₁, v₁, u₂, v₂, u, w₁, w₂} T₁ T₂ =
      (∀ (κ : Cardinal.{u}), ℵ₀ ≤ κ →
        ∀ (I : Type u) (U : Ultrafilter I), #I = κ → PaperLib.Ultrafilter.IsRegular U κ →
          IsUltrafilterSaturating.{u₂, v₂, u, w₂} T₂ U κ →
            IsUltrafilterSaturating.{u₁, v₁, u, w₁} T₁ U κ) :=
  propext keislerLe_iff

/-- Reflexivity of Keisler's saturation preorder. -/
theorem keislerLe_refl {L : Language.{u₁, v₁}} (T : L.Theory) :
    KeislerLe.{u₁, v₁, u₁, v₁, u, w, w} T T :=
  fun _ _ _ _ _ _ h ↦ h

/-- Transitivity of Keisler's saturation preorder. -/
theorem keislerLe_trans
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {L₃ : Language.{u₃, v₃}}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} {T₃ : L₃.Theory}
    (h₁₂ : KeislerLe.{u₁, v₁, u₂, v₂, u, w₁, w₂} T₁ T₂)
    (h₂₃ : KeislerLe.{u₂, v₂, u₃, v₃, u, w₂, w₃} T₂ T₃) :
    KeislerLe.{u₁, v₁, u₃, v₃, u, w₁, w₃} T₁ T₃ :=
  fun κ hκ I U hI hreg h₃ ↦ h₁₂ κ hκ I U hI hreg (h₂₃ κ hκ I U hI hreg h₃)

end KeislerPreorder

/-! ### 2. Uniformly Bounded Definable `φ`-Types and Minimality of `empty.infiniteTheory` -/

section BoundedExclusionAndMinimality

/-- A theory `T : L.Theory` has *uniformly bounded definable `φ`-types* (uniform strong minimality /
bounded finite-or-cofinite exclusion, sufficient for NFCP and regular-ultrafilter saturation
without goodness) if for every partitioned formula `φ(x, y)` over `Fin k ⊕ Unit` there exists a
uniform bound `N : ℕ` such that in every model `M ⊨ T` and over every parameter tuple
`a : Fin k → M`, either `{x : M | φ(a, x)}` has size at most `N` or `{x : M | ¬ φ(a, x)}` has size
at most `N`. -/
def HasUniformlyBoundedDefinableTypes {L : Language.{u₁, v₁}} (T : L.Theory) : Prop :=
  ∀ (k : ℕ) (φ : L.Formula (Fin k ⊕ Unit)), ∃ N : ℕ,
    ∀ (M : Type (max u₁ v₁)) [L.Structure M] [Nonempty M], M ⊨ T →
      ∀ (a : Fin k → M),
        (∃ s : Finset M, s.card ≤ N ∧ ∀ x : M, φ.Realize (Sum.elim a (fun _ ↦ x)) → x ∈ s) ∨
        (∃ s : Finset M, s.card ≤ N ∧ ∀ x : M, ¬ φ.Realize (Sum.elim a (fun _ ↦ x)) → x ∈ s)

/-- Logical unfolding of `HasUniformlyBoundedDefinableTypes`. -/
@[grind =]
theorem hasUniformlyBoundedDefinableTypes_iff {L : Language.{u₁, v₁}} {T : L.Theory} :
    HasUniformlyBoundedDefinableTypes T ↔
      ∀ (k : ℕ) (φ : L.Formula (Fin k ⊕ Unit)), ∃ N : ℕ,
        ∀ (M : Type (max u₁ v₁)) [L.Structure M] [Nonempty M], M ⊨ T →
          ∀ (a : Fin k → M),
            (∃ s : Finset M, s.card ≤ N ∧ ∀ x : M, φ.Realize (Sum.elim a (fun _ ↦ x)) → x ∈ s) ∨
            (∃ s : Finset M, s.card ≤ N ∧
              ∀ x : M, ¬ φ.Realize (Sum.elim a (fun _ ↦ x)) → x ∈ s) :=
  Iff.rfl

/-- Definitional unfolding of `HasUniformlyBoundedDefinableTypes`. -/
theorem hasUniformlyBoundedDefinableTypes_def {L : Language.{u₁, v₁}} (T : L.Theory) :
    HasUniformlyBoundedDefinableTypes T =
      (∀ (k : ℕ) (φ : L.Formula (Fin k ⊕ Unit)), ∃ N : ℕ,
        ∀ (M : Type (max u₁ v₁)) [L.Structure M] [Nonempty M], M ⊨ T →
          ∀ (a : Fin k → M),
            (∃ s : Finset M, s.card ≤ N ∧ ∀ x : M, φ.Realize (Sum.elim a (fun _ ↦ x)) → x ∈ s) ∨
            (∃ s : Finset M, s.card ≤ N ∧
              ∀ x : M, ¬ φ.Realize (Sum.elim a (fun _ ↦ x)) → x ∈ s)) :=
  propext hasUniformlyBoundedDefinableTypes_iff

private noncomputable def finTupleDisjoint (L : Language.{u₁, v₁}) (α : Type*) (n : ℕ) :
    L.Formula (α ⊕ Fin n) :=
  Formula.iInf fun p : {q : Fin n × Fin n // q.1 < q.2} ↦
    ∼((Term.var (Sum.inr p.1.1)).equal (Term.var (Sum.inr p.1.2)))

private lemma realize_finTupleDisjoint {L : Language.{u₁, v₁}} {α : Type*} {n : ℕ}
    {M : Type w} [L.Structure M] (v : α → M) (xs : Fin n → M) :
    (finTupleDisjoint L α n).Realize (Sum.elim v xs) ↔ Function.Injective xs := by
  simp only [finTupleDisjoint, Formula.realize_iInf, Formula.realize_not, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr]
  constructor
  · intro h i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (h ⟨(i, j), hlt⟩ hij).elim
    · rfl
    · exact (h ⟨(j, i), hgt⟩ hij.symm).elim
  · intro hinj ⟨⟨i, j⟩, hlt⟩ hij
    exact hlt.ne (hinj hij)

private noncomputable def atMostNFormula {L : Language.{u₁, v₁}} {k : ℕ}
    (φ : L.Formula (Fin k ⊕ Unit)) (N : ℕ) : L.Formula (Fin k) :=
  ∼(Formula.iExs (Fin (N + 1))
    (finTupleDisjoint L (Fin k) (N + 1) ⊓
      Formula.iInf fun i : Fin (N + 1) ↦
        φ.relabel (Sum.map id (fun _ ↦ i))))

private lemma realize_atMostNFormula {L : Language.{u₁, v₁}} {k N : ℕ}
    {φ : L.Formula (Fin k ⊕ Unit)} {M : Type w} [L.Structure M] (a : Fin k → M) :
    (atMostNFormula φ N).Realize a ↔
      ∃ s : Finset M, s.card ≤ N ∧ ∀ x : M, φ.Realize (Sum.elim a (fun _ ↦ x)) → x ∈ s := by
  classical
  have h1 : (atMostNFormula φ N).Realize a ↔
      ¬ ∃ xs : Fin (N + 1) → M, Function.Injective xs ∧
        ∀ i : Fin (N + 1), φ.Realize (Sum.elim a (fun _ ↦ xs i)) := by
    simp only [atMostNFormula, Formula.realize_not, Formula.realize_iExs, Formula.realize_inf,
      realize_finTupleDisjoint, Formula.realize_iInf, Formula.realize_relabel]
    refine not_congr ⟨?_, ?_⟩ <;>
    · rintro ⟨xs, hinj, hxs⟩
      exact ⟨xs, hinj, fun i ↦ by convert hxs i using 2; ext (j | u) <;> rfl⟩
  rw [h1]
  constructor
  · intro hno
    let S : Set M := {x : M | φ.Realize (Sum.elim a (fun _ ↦ x))}
    have hfin : S.Finite := by
      by_contra hinf
      have : Infinite ↥S := Set.infinite_coe_iff.mpr hinf
      let f := Infinite.natEmbedding ↥S
      exact hno ⟨fun i ↦ (f i.1).1, fun i j hij ↦ Fin.ext (f.injective (Subtype.ext hij)),
        fun i ↦ (f i.1).2⟩
    refine ⟨hfin.toFinset, ?_, fun x hx ↦ hfin.mem_toFinset.mpr hx⟩
    by_contra hlt
    have hle : N + 1 ≤ hfin.toFinset.card := Nat.lt_of_not_ge hlt
    let e : ↥hfin.toFinset ≃ Fin hfin.toFinset.card := hfin.toFinset.equivFin
    refine hno ⟨fun i ↦ (e.symm (Fin.castLE hle i)).1,
      fun i j hij ↦ Fin.castLE_injective hle (e.symm.injective (Subtype.ext hij)),
      fun i ↦ hfin.mem_toFinset.mp (e.symm (Fin.castLE hle i)).2⟩
  · rintro ⟨s, hs, hmem⟩ ⟨xs, hinj, hxs⟩
    have hcard : (Finset.univ : Finset (Fin (N + 1))).card ≤ s.card :=
      Finset.card_le_card_of_injOn xs (fun i _ ↦ hmem (xs i) (hxs i)) (fun i _ j _ h ↦ hinj h)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard; omega

private noncomputable def boundedDichotomySentence {L : Language.{u₁, v₁}} {k : ℕ}
    (φ : L.Formula (Fin k ⊕ Unit)) (N : ℕ) : L.Sentence :=
  Formula.iAlls (Fin k) ((atMostNFormula φ N ⊔ atMostNFormula (∼φ) N).relabel Sum.inr)

private lemma realize_boundedDichotomySentence {L : Language.{u₁, v₁}} {k N : ℕ}
    {φ : L.Formula (Fin k ⊕ Unit)} {M : Type w} [L.Structure M] :
    M ⊨ boundedDichotomySentence φ N ↔
      ∀ a : Fin k → M,
        (∃ s : Finset M, s.card ≤ N ∧ ∀ x : M, φ.Realize (Sum.elim a (fun _ ↦ x)) → x ∈ s) ∨
        (∃ s : Finset M, s.card ≤ N ∧ ∀ x : M, ¬ φ.Realize (Sum.elim a (fun _ ↦ x)) → x ∈ s) := by
  simp only [boundedDichotomySentence, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_relabel, Formula.realize_sup]
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · have ha := h a
    change (atMostNFormula φ N).Realize (Sum.elim default a ∘ Sum.inr) ∨
      (atMostNFormula (∼φ) N).Realize (Sum.elim default a ∘ Sum.inr) at ha
    rw [Sum.elim_comp_inr, realize_atMostNFormula, realize_atMostNFormula] at ha
    simpa only [Formula.realize_not] using ha
  · change (atMostNFormula φ N).Realize (Sum.elim default a ∘ Sum.inr) ∨
      (atMostNFormula (∼φ) N).Realize (Sum.elim default a ∘ Sum.inr)
    rw [Sum.elim_comp_inr, realize_atMostNFormula, realize_atMostNFormula]
    simpa only [Formula.realize_not] using h a

private def equivOfStructureInduced {L : Language.{u₁, v₁}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] (e : M ≃ N) :
    let : L.Structure N := e.inducedStructure
    M ≃[L] N :=
  let : L.Structure N := e.inducedStructure
  { toEquiv := e
    map_fun' := fun {n} f x ↦ by
      change e (Structure.funMap f x) = e (Structure.funMap f (e.symm ∘ (e ∘ x)))
      simp [Function.comp_def]
    map_rel' := fun {n} r x ↦ by
      change Structure.RelMap r (e.symm ∘ (e ∘ x)) ↔ Structure.RelMap r x
      simp [Function.comp_def] }

private lemma HasUniformlyBoundedDefinableTypes.model_boundedDichotomySentence
    {L : Language.{u₁, v₁}} {T : L.Theory} (hT : HasUniformlyBoundedDefinableTypes T)
    {k : ℕ} (φ : L.Formula (Fin k ⊕ Unit)) :
    ∃ N : ℕ, ∀ (M : Type w) [L.Structure M] [Nonempty M],
      M ⊨ T → M ⊨ boundedDichotomySentence φ N := by
  obtain ⟨N, hN⟩ := hT k φ
  refine ⟨N, fun M _ _ hM ↦ ?_⟩
  let μ : Cardinal.{max u₁ v₁} := max ℵ₀ L.card
  have htransfer : ∀ (S : Type w) [L.Structure S] [Nonempty S],
      L.ElementarilyEquivalent S M →
      Cardinal.lift.{max u₁ v₁} #S ≤ Cardinal.lift.{w} #μ.ord.ToType →
      M ⊨ boundedDichotomySentence φ N := by
    intro S _ _ helSM hcard
    obtain ⟨f⟩ := (Cardinal.lift_mk_le.{0, w, max u₁ v₁}).mp hcard
    have : Small.{max u₁ v₁} S := small_of_injective f.injective
    let M' : Type (max u₁ v₁) := Shrink.{max u₁ v₁} S
    let e : S ≃ M' := equivShrink S
    let : L.Structure M' := e.inducedStructure
    let eL : S ≃[L] M' := equivOfStructureInduced e
    have : Nonempty M' := ⟨e (Classical.arbitrary S)⟩
    have helSM' := eL.toElementaryEmbedding.elementarilyEquivalent
    have hM' : M' ⊨ T := helSM'.theory_model (MT := helSM.symm.theory_model (MT := hM))
    have hS : S ⊨ boundedDichotomySentence φ N :=
      (helSM'.realize_sentence (boundedDichotomySentence φ N)).mpr
        (realize_boundedDichotomySentence.mpr (hN M' hM'))
    exact (helSM.realize_sentence (boundedDichotomySentence φ N)).mp hS
  by_cases hsmall : Cardinal.lift.{max u₁ v₁} #M ≤ Cardinal.lift.{w} μ
  · exact htransfer M
      (by rw [FirstOrder.Language.elementarilyEquivalent_iff]; exact fun _ ↦ Iff.rfl)
      (by simpa [Cardinal.mk_ord_toType] using hsmall)
  · obtain ⟨S, _, hcard⟩ := FirstOrder.Language.exists_elementarySubstructure_card_eq L
      (∅ : Set M) μ (le_max_left _ _) (by simp)
      (Cardinal.lift_le.mpr (le_max_right _ _)) (le_of_not_ge hsmall)
    exact htransfer S S.elementarilyEquivalent (by rw [Cardinal.mk_ord_toType, hcard])

private lemma exists_relabel_fin_of_formula_sumUnit {L : Language.{u₁, v₁}} {J : Type w}
    (φ : L.Formula (J ⊕ Unit)) :
    ∃ (k : ℕ) (g : Fin k → J) (ψ : L.Formula (Fin k ⊕ Unit)),
      ∀ (M : Type w₂) [L.Structure M] (a : J → M) (x : M),
        ψ.Realize (Sum.elim (a ∘ g) (fun _ ↦ x)) ↔ φ.Realize (Sum.elim a (fun _ ↦ x)) := by
  classical
  let s : Finset J := φ.freeVarFinset.preimage Sum.inl Sum.inl_injective.injOn
  let e : ↥s ≃ Fin s.card := s.equivFin
  let f : ↥φ.freeVarFinset → Fin s.card ⊕ Unit := fun ⟨v, hv⟩ ↦
    match v, hv with
    | Sum.inl j, hv' => Sum.inl (e ⟨j, Finset.mem_preimage.mpr hv'⟩)
    | Sum.inr (), _ => Sum.inr ()
  refine ⟨s.card, Subtype.val ∘ e.symm, φ.restrictFreeVar f, fun M _ a x ↦ ?_⟩
  change (φ.restrictFreeVar f).Realize (Sum.elim (a ∘ Subtype.val ∘ e.symm) (fun _ ↦ x))
    (default : Fin 0 → M) ↔ φ.Realize (Sum.elim a (fun _ ↦ x))
  refine BoundedFormula.realize_restrictFreeVar (Sum.elim a (fun _ ↦ x)) (fun v ↦ ?_)
  rcases v with ⟨j | u, hv⟩
  · simp [f]
  · cases u; simp [f]

private lemma card_formula_le_lift {L : Language.{u₁, v₁}} (α : Type w) :
    #(L.Formula α) ≤
      max ℵ₀ (Cardinal.lift.{max u₁ v₁} #α + Cardinal.lift.{w} L.card) := by
  have hinj : Function.Injective (fun φ : L.Formula α ↦ (⟨0, φ⟩ : Σ n, L.BoundedFormula α n)) :=
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact (Cardinal.mk_le_of_injective hinj).trans BoundedFormula.card_le

private lemma realize_sumElim_ultrapower_iff {L : Language.{u₁, v₁}} {I : Type u}
    (U : Ultrafilter I) {M : Type w} [L.Structure M] [Nonempty M]
    {J : Type w₁} (paramFun : J → I → M) (cFun : I → M) (φ : L.Formula (J ⊕ Unit)) :
    φ.Realize (Sum.elim (fun j ↦ (paramFun j : FirstOrder.Language.Ultrapower U M))
      (fun _ ↦ (cFun : FirstOrder.Language.Ultrapower U M))) ↔
      ∀ᶠ i in (U : Filter I), φ.Realize (Sum.elim (fun j ↦ paramFun j i) (fun _ ↦ cFun i)) := by
  have heq : (fun v : J ⊕ Unit ↦
      ((Sum.elim paramFun (fun _ ↦ cFun) v : I → M) : FirstOrder.Language.Ultrapower U M)) =
      Sum.elim (fun j ↦ (paramFun j : FirstOrder.Language.Ultrapower U M))
        (fun _ ↦ (cFun : FirstOrder.Language.Ultrapower U M)) := by
    ext (j | u) <;> rfl
  have hcast := FirstOrder.Language.Ultraproduct.realize_formula_cast (u := U) (M := fun _ ↦ M)
    φ (Sum.elim paramFun (fun _ ↦ cFun))
  rw [heq] at hcast
  refine hcast.trans ⟨fun h ↦ Filter.mem_of_superset h fun i hi ↦ ?_,
    fun h ↦ Filter.mem_of_superset h fun i hi ↦ ?_⟩ <;>
  · have hsum : (fun v : J ⊕ Unit ↦ Sum.elim paramFun (fun _ ↦ cFun) v i) =
        Sum.elim (fun j ↦ paramFun j i) (fun _ ↦ cFun i) := by
      ext (j | u) <;> rfl
    change φ.Realize _ at hi ⊢
    first | rwa [← hsum] | rwa [hsum]

/-- Every theory over a countable language with `HasUniformlyBoundedDefinableTypes` is saturated at
`κ⁺` by every `κ`-regular ultrafilter (`κ ≥ ℵ₀`), without any goodness assumption. -/
theorem isUltrafilterSaturating_of_boundedExclusion
    {L : Language.{u₁, v₁}} [Countable L.Symbols]
    {T : L.Theory} (hT : HasUniformlyBoundedDefinableTypes T)
    {I : Type u} {U : Ultrafilter I} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hreg : PaperLib.Ultrafilter.IsRegular U κ) :
    IsUltrafilterSaturating.{u₁, v₁, u, w} T U κ := by
  classical
  rw [isUltrafilterSaturating_iff]
  intro M _ _ hM
  let Mstar := FirstOrder.Language.Ultrapower U M
  by_cases hfin : Finite M
  · have : Fintype M := Fintype.ofFinite M
    have hcard_le : #(Filter.Product (U : Filter I) (fun _ : I ↦ M)) ≤ Cardinal.lift.{u} #M := by
      let c : ULift.{u} M → Filter.Product (U : Filter I) (fun _ : I ↦ M) :=
        fun m ↦ (fun _ : I ↦ m.down)
      have hsurj : Function.Surjective c := fun x ↦ by
        induction x using Quotient.inductionOn' with
        | h f =>
          have huniv : (⋃ m : M, {i : I | f i = m}) ∈ (U : Filter I) := by
            rw [show (⋃ m : M, {i : I | f i = m}) = Set.univ from
              Set.eq_univ_of_forall fun i ↦ Set.mem_iUnion.mpr ⟨f i, rfl⟩]
            exact Filter.univ_mem
          have hfin_u : ∃ m : M, {i : I | f i = m} ∈ (U : Filter I) := by
            by_contra hnone
            push Not at hnone
            have hcompl : (⋃ m : M, {i : I | f i = m})ᶜ ∈ (U : Filter I) := by
              rw [Set.compl_iUnion]
              exact Filter.iInter_mem.mpr fun m ↦ Ultrafilter.compl_mem_iff_notMem.mpr (hnone m)
            have hinter := Filter.inter_mem huniv hcompl
            rw [Set.inter_compl_self] at hinter
            exact Filter.empty_notMem (U : Filter I) hinter
          obtain ⟨m, hm⟩ := hfin_u
          exact ⟨ULift.up m, Quotient.sound' (Filter.mem_of_superset hm fun i hi ↦ hi.symm)⟩
      simpa [Cardinal.mk_uLift] using Cardinal.mk_le_of_surjective hsurj
    have : Finite Mstar := Cardinal.lt_aleph0_iff_finite.mp
      (hcard_le.trans_lt (by
        rw [← Cardinal.lift_aleph0.{u, w}]
        exact Cardinal.lift_lt.mpr (Cardinal.lt_aleph0_iff_finite.mpr hfin)))
    exact FirstOrder.Language.IsLambdaSaturated.of_finite (Order.succ (Cardinal.lift.{w} κ))
  · have : Infinite M := not_finite_iff_infinite.mp hfin
    have hMstar_el : L.ElementarilyEquivalent M Mstar := by
      rw [FirstOrder.Language.elementarilyEquivalent_iff]
      intro σ
      exact ((Ultraproduct.sentence_realize (M := fun _ : I ↦ M) σ).trans (by simp)).symm
    have hMstar_T : Mstar ⊨ T := hMstar_el.theory_model
    rw [isLambdaSaturated_iff_forall_directed_one_type]
    intro J hJ a p _h_top h_inf h_sat
    have hJ_le : #J ≤ Cardinal.lift.{w} κ := Order.lt_succ_iff.mp hJ
    have h_dich : ∀ φ ∈ p, ∃ N : ℕ,
        (∃ s : Finset Mstar, s.card ≤ N ∧ ∀ x : Mstar, φ.Realize (Sum.elim a (fun _ ↦ x)) → x ∈ s) ∨
        (∃ s : Finset Mstar, s.card ≤ N ∧
          ∀ x : Mstar, ¬ φ.Realize (Sum.elim a (fun _ ↦ x)) → x ∈ s) := fun φ _ ↦ by
      obtain ⟨k, g, ψ, hψ⟩ := exists_relabel_fin_of_formula_sumUnit φ
      obtain ⟨N, hN⟩ := hT.model_boundedDichotomySentence ψ
      rcases realize_boundedDichotomySentence.mp (hN Mstar hMstar_T) (a ∘ g) with
        ⟨s, hs, hmem⟩ | ⟨s, hs, hmem⟩
      · exact ⟨N, Or.inl ⟨s, hs, fun x hx ↦ hmem x ((hψ Mstar a x).mpr hx)⟩⟩
      · exact ⟨N, Or.inr ⟨s, hs, fun x hx ↦ hmem x (fun hrx ↦ hx ((hψ Mstar a x).mp hrx))⟩⟩
    by_cases hfinite_pos : ∃ φ₀ ∈ p, ∃ s : Finset Mstar,
        ∀ x : Mstar, φ₀.Realize (Sum.elim a (fun _ ↦ x)) → x ∈ s
    · obtain ⟨φ₀, hφ₀, s, hs⟩ := hfinite_pos
      by_contra hnone
      push Not at hnone
      choose f hf_mem hf_not using fun x _ ↦ hnone x
      let Θ : Finset (L.Formula (J ⊕ Unit)) := s.attach.image (fun x ↦ f x.1 x.2)
      have hinf_mem : ∀ (F : Finset (L.Formula (J ⊕ Unit))),
          (↑F : Set (L.Formula (J ⊕ Unit))) ⊆ p →
          ∃ ψ ∈ p, ∀ x : Mstar, ψ.Realize (Sum.elim a (fun _ ↦ x)) →
            φ₀.Realize (Sum.elim a (fun _ ↦ x)) ∧
              ∀ θ ∈ F, θ.Realize (Sum.elim a (fun _ ↦ x)) := by
        intro F hFp
        induction F using Finset.induction_on with
        | empty => exact ⟨φ₀, hφ₀, fun x hx ↦ ⟨hx, fun _ hmem ↦ (Finset.notMem_empty _ hmem).elim⟩⟩
        | @insert θ F' hθF ih =>
          have hθp : θ ∈ p := hFp (Finset.mem_insert_self _ _)
          obtain ⟨ψ', hψ'p, hψ'⟩ := ih
            (Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hFp)
          refine ⟨θ ⊓ ψ', h_inf θ hθp ψ' hψ'p, fun x hx ↦ ?_⟩
          rw [Formula.realize_inf] at hx
          refine ⟨(hψ' x hx.2).1, fun χ hχ ↦ ?_⟩
          rcases Finset.mem_insert.mp hχ with rfl | hχ'
          · exact hx.1
          · exact (hψ' x hx.2).2 χ hχ'
      have hΘp : (↑Θ : Set (L.Formula (J ⊕ Unit))) ⊆ p := by
        intro χ hχ
        simp only [Θ, Finset.mem_coe, Finset.mem_image] at hχ
        rcases hχ with ⟨x, _, rfl⟩
        exact hf_mem x.1 x.2
      obtain ⟨ψ, hψp, hψ⟩ := hinf_mem Θ hΘp
      obtain ⟨x, hx⟩ := h_sat ψ hψp
      have hxs : x ∈ s := hs x (hψ x hx).1
      exact hf_not x hxs ((hψ x hx).2 (f x hxs)
        (Finset.mem_image.mpr ⟨⟨x, hxs⟩, Finset.mem_attach _ _, rfl⟩))
    · have hfinite_neg : ∀ φ ∈ p, ∃ s : Finset Mstar,
          ∀ x : Mstar, ¬ φ.Realize (Sum.elim a (fun _ ↦ x)) → x ∈ s := fun φ hφ ↦ by
        obtain ⟨_, ⟨s, _, hs⟩ | ⟨s, _, hs⟩⟩ := h_dich φ hφ
        · exact (hfinite_pos ⟨φ, hφ, s, hs⟩).elim
        · exact ⟨s, hs⟩
      let S : p → Set Mstar := fun φ ↦ {x : Mstar | ¬ φ.1.Realize (Sum.elim a (fun _ ↦ x))}
      have hS_fin : ∀ φ : p, (S φ).Finite := fun φ ↦ by
        obtain ⟨s, hs⟩ := hfinite_neg φ.1 φ.2
        exact s.finite_toSet.subset hs
      have hcard_union : Cardinal.lift.{max u₁ v₁} #(↥(⋃ φ : p, S φ)) ≤
          Cardinal.lift.{max u₁ v₁ w} κ := by
        let surj : (Σ φ : p, ULift.{max u₁ v₁} ↥(S φ)) → ULift.{max u₁ v₁} ↥(⋃ φ : p, S φ) :=
          fun ⟨φ, x⟩ ↦ ULift.up ⟨x.down.1, Set.mem_iUnion.mpr ⟨φ, x.down.2⟩⟩
        have hsurj : Function.Surjective surj := by
          rintro ⟨⟨x, hx⟩⟩
          obtain ⟨φ, hφ⟩ := Set.mem_iUnion.mp hx
          exact ⟨⟨φ, ULift.up ⟨x, hφ⟩⟩, rfl⟩
        have h1 : Cardinal.lift.{max u₁ v₁} #(↥(⋃ φ : p, S φ)) ≤
            #(Σ φ : p, ULift.{max u₁ v₁} ↥(S φ)) := by
          simpa [Cardinal.mk_uLift] using Cardinal.mk_le_of_surjective hsurj
        have hsum_le : #(Σ φ : p, ULift.{max u₁ v₁} ↥(S φ)) ≤
            #p * (ℵ₀ : Cardinal.{max u₁ v₁ u w}) := by
          rw [Cardinal.mk_sigma]
          calc Cardinal.sum (fun φ : p ↦ #(ULift.{max u₁ v₁} ↥(S φ)))
              ≤ Cardinal.sum (fun _ : p ↦ (ℵ₀ : Cardinal.{max u₁ v₁ u w})) := by
                refine Cardinal.sum_le_sum _ _ fun φ ↦ ?_
                have : Finite ↥(S φ) := (hS_fin φ).to_subtype
                rw [Cardinal.mk_uLift, ← Cardinal.lift_aleph0.{max u₁ v₁, max u w}]
                exact Cardinal.lift_le.mpr (Cardinal.lt_aleph0_iff_finite.mpr this).le
            _ = #p * (ℵ₀ : Cardinal.{max u₁ v₁ u w}) := Cardinal.sum_const' _ _
        have hp_le : #p ≤ Cardinal.lift.{max u₁ v₁ w} κ := by
          refine (Cardinal.mk_set_le p).trans
            ((card_formula_le_lift (L := L) (J ⊕ Unit)).trans (max_le ?_ (add_le_of_le ?_ ?_ ?_)))
          · simpa using Cardinal.lift_le.{max u₁ v₁ w}.mpr hκ
          · simpa using Cardinal.lift_le.{max u₁ v₁ w}.mpr hκ
          · rw [Cardinal.mk_sum, Cardinal.mk_punit, Cardinal.lift_uzero, Cardinal.lift_one]
            have h1κ : (1 : Cardinal.{max u w}) ≤ Cardinal.lift.{w} κ :=
              one_le_aleph0.trans (by simpa using Cardinal.lift_le.{w}.mpr hκ)
            have hJ1 : #J + 1 ≤ Cardinal.lift.{w} κ :=
              (add_le_add hJ_le h1κ).trans_eq
                (Cardinal.add_eq_self (by simpa using Cardinal.lift_le.{w}.mpr hκ))
            simpa [Cardinal.lift_lift] using Cardinal.lift_le.{max u₁ v₁}.mpr hJ1
          · have hL_le : L.card ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr inferInstance
            calc Cardinal.lift.{max u w} L.card
                ≤ Cardinal.lift.{max u w} (ℵ₀ : Cardinal.{max u₁ v₁}) :=
                  Cardinal.lift_le.mpr hL_le
              _ = (ℵ₀ : Cardinal.{max u₁ v₁ u w}) := Cardinal.lift_aleph0
              _ ≤ Cardinal.lift.{max u₁ v₁ w} κ := by
                  simpa using Cardinal.lift_le.{max u₁ v₁ w}.mpr hκ
        have hκ_inf : (ℵ₀ : Cardinal.{max u₁ v₁ u w}) ≤ Cardinal.lift.{max u₁ v₁ w} κ := by
          simpa using Cardinal.lift_le.{max u₁ v₁ w}.mpr hκ
        exact h1.trans (hsum_le.trans ((mul_le_mul_of_nonneg_right hp_le zero_le).trans_eq
          (Cardinal.mul_eq_left hκ_inf hκ_inf Cardinal.aleph0_ne_zero)))
      have hcard_lt : Cardinal.lift.{max u₁ v₁} #(↥(⋃ φ : p, S φ)) <
          Cardinal.lift.{max u₁ v₁} #Mstar := by
        have hcantor : Cardinal.lift.{max u₁ v₁ w} κ <
            (2 : Cardinal.{max u₁ v₁ u w}) ^ (Cardinal.lift.{max u₁ v₁ w} κ) :=
          Cardinal.cantor _
        have hpow := Cardinal.lift_le.{max u₁ v₁}.mpr
          (two_pow_lift_le_card_ultrapower_of_isRegular hreg M)
        rw [Cardinal.lift_power, Cardinal.lift_two, Cardinal.lift_lift] at hpow
        exact hcard_union.trans_lt (hcantor.trans_le hpow)
      have hne_univ : (⋃ φ : p, S φ) ≠ Set.univ := fun huniv ↦
        hcard_lt.ne (congrArg Cardinal.lift (by rw [huniv, Cardinal.mk_univ]))
      have hex_c : ∃ c : Mstar, c ∉ (⋃ φ : p, S φ) := by
        by_contra hnone; push Not at hnone; exact hne_univ (Set.eq_univ_of_forall hnone)
      obtain ⟨c, hc_not⟩ := hex_c
      exact ⟨c, fun φ hφ ↦ by
        by_contra hnot; exact hc_not (Set.mem_iUnion.mpr ⟨⟨φ, hφ⟩, hnot⟩)⟩

/-- Every theory over `Language.empty` has `HasUniformlyBoundedDefinableTypes`. -/
theorem hasUniformlyBoundedDefinableTypes_of_empty (T : Language.empty.Theory) :
    HasUniformlyBoundedDefinableTypes T := by
  classical
  intro k φ
  refine ⟨k, fun M _ _ _ a ↦ ?_⟩
  let s : Finset M := Finset.univ.image a
  have hs_card : s.card ≤ k :=
    (Finset.card_image_le).trans (by simp)
  by_cases hall : ∀ x : M, x ∉ s → ¬ φ.Realize (Sum.elim a (fun _ ↦ x))
  · refine Or.inl ⟨s, hs_card, fun x hx ↦ ?_⟩
    by_contra hx_not
    exact hall x hx_not hx
  · push Not at hall
    obtain ⟨x₀, hx₀_not, hx₀⟩ := hall
    refine Or.inr ⟨s, hs_card, fun x hx ↦ ?_⟩
    by_contra hx_not
    let e : M ≃ M := _root_.Equiv.swap x₀ x
    let eL : M ≃[Language.empty] M :=
      { toEquiv := e
        map_fun' := fun {n} f _ ↦ Empty.elim f
        map_rel' := fun {n} r _ ↦ Empty.elim r }
    have hfix : ∀ i : Fin k, eL (a i) = a i := fun i ↦ by
      have ha0 : a i ≠ x₀ := fun h ↦ hx₀_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
      have ha1 : a i ≠ x := fun h ↦ hx_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
      exact _root_.Equiv.swap_apply_of_ne_of_ne ha0 ha1
    have hcomp : (eL ∘ Sum.elim a (fun _ : Unit ↦ x₀)) = Sum.elim a (fun _ : Unit ↦ x) := by
      ext (i | u)
      · exact hfix i
      · cases u
        change e x₀ = x
        exact _root_.Equiv.swap_apply_left x₀ x
    have hreal : φ.Realize (Sum.elim a (fun _ ↦ x)) := by
      rw [← hcomp]
      exact (eL.toElementaryEmbedding.map_formula φ (Sum.elim a (fun _ ↦ x₀))).mpr hx₀
    exact hx hreal

/-- `Language.empty.infiniteTheory` is minimal in Keisler's saturation preorder. -/
theorem keislerOrder_emptyInfinite_isMinimal {L : Language.{u₁, v₁}} (T : L.Theory) :
    KeislerLe.{0, 0, u₁, v₁, u, w₁, w₂} Language.empty.infiniteTheory T :=
  fun _ hκ _ _ _ hreg _ ↦
    isUltrafilterSaturating_of_boundedExclusion
      (hasUniformlyBoundedDefinableTypes_of_empty Language.empty.infiniteTheory) hκ hreg

/-- `Language.order.dlo` fails `HasUniformlyBoundedDefinableTypes`. -/
theorem not_hasUniformlyBoundedDefinableTypes_dlo :
    ¬ HasUniformlyBoundedDefinableTypes Language.order.dlo := by
  intro h
  let φ : Language.order.Formula (Fin 1 ⊕ Unit) :=
    orderLtFormula.relabel (Sum.map id (fun _ ↦ ()))
  obtain ⟨N, hN⟩ := h 1 φ
  let : Language.order.Structure ℚ := orderStructure ℚ
  have hreal : ∀ q : ℚ, φ.Realize (Sum.elim (fun _ : Fin 1 ↦ (0 : ℚ)) (fun _ ↦ q)) ↔ 0 < q := by
    intro q
    have hcomp : Sum.elim (fun _ : Fin 1 ↦ (0 : ℚ)) (fun _ : Unit ↦ q) ∘
        Sum.map id (fun _ : Fin 1 ↦ ()) =
        Sum.elim (fun _ : Fin 1 ↦ (0 : ℚ)) (fun _ : Fin 1 ↦ q) := by
      ext (i | j) <;> rfl
    rw [Formula.realize_relabel, hcomp, realize_orderLtFormula_rat]
    simp
  have hcard_lt : ∀ (s : Finset ℚ) (f : ℕ → ℚ), Function.Injective f →
      (∀ n : ℕ, f n ∈ s) → ¬ s.card ≤ N := by
    intro s f hinj hf hs
    have hsub : (Finset.range (N + 1)).image f ⊆ s := fun q hq ↦ by
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hq
      exact hf n
    have hcard : N + 1 ≤ s.card := by
      calc N + 1 = ((Finset.range (N + 1)).image f).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
        _ ≤ s.card := Finset.card_le_card hsub
    omega
  rcases hN ℚ Rat.model_dlo_order (fun _ ↦ (0 : ℚ)) with ⟨s, hs, hmem⟩ | ⟨s, hs, hmem⟩
  · exact hcard_lt s (fun n : ℕ ↦ (n : ℚ) + 1)
      (fun a b hab ↦ by exact_mod_cast Nat.succ.inj (by simpa using hab))
      (fun n ↦ hmem _ ((hreal _).mpr (by positivity))) hs
  · exact hcard_lt s (fun n : ℕ ↦ -(n : ℚ))
      (fun a b hab ↦ by exact_mod_cast neg_injective hab)
      (fun n ↦ hmem _ (by rw [hreal, not_lt, neg_nonpos]; exact Nat.cast_nonneg n)) hs

/-- Joint non-vacuity witness for `HasUniformlyBoundedDefinableTypes` and minimality in Keisler's
order. -/
theorem exists_nontrivial_hasUniformlyBoundedDefinableTypes :
    ∃ (L : Language.{0, 0}) (_ : Countable L.Symbols) (T : L.Theory)
      (M : Type) (_ : L.Structure M) (_ : Infinite M),
      M ⊨ T ∧ HasUniformlyBoundedDefinableTypes T :=
  ⟨Language.empty, inferInstance, Language.empty.infiniteTheory, ℕ, Language.emptyStructure,
    inferInstance,
    (@FirstOrder.Language.model_infiniteTheory_iff Language.empty ℕ Language.emptyStructure).mpr
      inferInstance,
    hasUniformlyBoundedDefinableTypes_of_empty Language.empty.infiniteTheory⟩

end BoundedExclusionAndMinimality

/-! ### 3. Keisler's Characterization of `κ⁺`-Goodness and Maximality of `finSetTheory` -/

section FiniteSetTheoryAndGoodness

/-- Relation symbols for `finSetLanguage`: a single binary membership predicate `FinSetRel.mem`. -/
inductive FinSetRel : ℕ → Type
  | mem : FinSetRel 2
  deriving DecidableEq

/-- Countable first-order language `{∈}` with a single binary membership relation. -/
@[expose] def finSetLanguage : Language.{0, 0} where
  Functions _ := Empty
  Relations := FinSetRel

/-- Definitional unfolding of `finSetLanguage`. -/
theorem finSetLanguage_def :
    finSetLanguage = ⟨fun _ ↦ Empty, FinSetRel⟩ :=
  rfl

/-- Countability of the symbols of `finSetLanguage`. -/
instance instCountableFinSetLanguageSymbols : Countable finSetLanguage.Symbols := by
  have : Finite (Σ n, FinSetRel n) := by
    refine Finite.of_equiv Unit ⟨fun () ↦ ⟨2, FinSetRel.mem⟩, fun _ ↦ (), ?_, ?_⟩
    · intro u; rfl
    · rintro ⟨n, r⟩; cases r; rfl
  change Countable ((Σ _n, Empty) ⊕ (Σ _n, FinSetRel _n))
  infer_instance

/-- Canonical carrier `ℕ ⊕ Finset ℕ ⊕ Finset (Finset ℕ)` for `finSetTheory`: atoms `ℕ`,
finite sets of atoms `Finset ℕ`, and finite families of finite sets `Finset (Finset ℕ)`. -/
abbrev FinSetCarrier : Type := ℕ ⊕ Finset ℕ ⊕ Finset (Finset ℕ)

/-- Canonical membership predicate on `FinSetCarrier`. -/
@[expose] def finSetMemPred (x y : FinSetCarrier) : Prop :=
  match x, y with
  | Sum.inl n, Sum.inr (Sum.inl s) => n ∈ s
  | Sum.inr (Sum.inl s), Sum.inr (Sum.inr w) => s ∈ w
  | _, _ => False

/-- Canonical `finSetLanguage`-structure on `FinSetCarrier`. -/
noncomputable instance finSetStructure : finSetLanguage.Structure FinSetCarrier where
  funMap {_} f _ := Empty.elim f
  RelMap {n} r x :=
    match n, r, x with
    | 2, FinSetRel.mem, x => finSetMemPred (x 0) (x 1)

@[simp]
theorem finSetStructure_relMap_mem (x : Fin 2 → FinSetCarrier) :
    Structure.RelMap (L := finSetLanguage) (M := FinSetCarrier) FinSetRel.mem x ↔
      finSetMemPred (x 0) (x 1) :=
  Iff.rfl

@[simp]
theorem finSetMemPred_atom_set (n : ℕ) (s : Finset ℕ) :
    finSetMemPred (Sum.inl n) (Sum.inr (Sum.inl s)) ↔ n ∈ s :=
  Iff.rfl

@[simp]
theorem finSetMemPred_set_family (s : Finset ℕ) (w : Finset (Finset ℕ)) :
    finSetMemPred (Sum.inr (Sum.inl s)) (Sum.inr (Sum.inr w)) ↔ s ∈ w :=
  Iff.rfl

/-- Complete first-order theory of `FinSetCarrier` in `finSetLanguage`. -/
@[expose] noncomputable def finSetTheory : finSetLanguage.Theory :=
  finSetLanguage.completeTheory FinSetCarrier

/-- Definitional unfolding of `finSetTheory`. -/
theorem finSetTheory_def :
    finSetTheory = finSetLanguage.completeTheory FinSetCarrier :=
  rfl

/-- `FinSetCarrier` is a model of `finSetTheory`. -/
theorem finSetCarrier_model_finSetTheory : FinSetCarrier ⊨ finSetTheory :=
  FirstOrder.Language.model_completeTheory

/-- `finSetTheory` is complete. -/
theorem isComplete_finSetTheory : finSetTheory.IsComplete :=
  FirstOrder.Language.completeTheory.isComplete finSetLanguage FinSetCarrier

/-- **Keisler's Goodness Characterization**: for every infinite cardinal `κ` and `κ`-regular
ultrafilter `U : Ultrafilter I`, `U` saturates `finSetTheory` at `κ⁺` if and only if `U` is
`(Order.succ κ)`-good. -/
theorem isUltrafilterSaturating_finiteSetTheory_iff_isKappaGood
    {I : Type u} {U : Ultrafilter I} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hreg : PaperLib.Ultrafilter.IsRegular U κ) :
    IsUltrafilterSaturating.{0, 0, u, w} finSetTheory U κ ↔
      PaperLib.Filter.IsKappaGood (U : Filter I) (Order.succ κ) := by
  classical
  constructor
  · intro hsat
    rw [isUltrafilterSaturating_iff] at hsat
    rw [PaperLib.Filter.isKappaGood_succ_iff]
    let β : Type u := κ.ord.ToType
    have hβ_card : #β = κ := Cardinal.mk_ord_toType κ
    obtain ⟨α, hα_card, E₀, hE₀_mem, hE₀_fin⟩ := PaperLib.Ultrafilter.isRegular_iff.mp hreg
    obtain ⟨eE⟩ := Cardinal.eq.mp (hβ_card.trans hα_card.symm)
    let S : β → Set I := fun b ↦ E₀ (eE b)
    have hS_mem : ∀ b : β, S b ∈ (U : Filter I) := fun b ↦ hE₀_mem (eE b)
    have hS_fin : ∀ i : I, {b : β | i ∈ S b}.Finite := fun i ↦
      (hE₀_fin i).preimage eE.injective.injOn
    intro m
    let h : Finset β → Set I := fun F ↦ (m ((PaperLib.Filter.powcofEquivFinset β).symm F)).1
    have hh_mem : ∀ F : Finset β, h F ∈ (U : Filter I) := fun F ↦
      (m ((PaperLib.Filter.powcofEquivFinset β).symm F)).2
    have hh_anti : ∀ ⦃F₁ F₂ : Finset β⦄, F₁ ⊆ F₂ → h F₂ ⊆ h F₁ := fun F₁ F₂ hF ↦
      m.monotone (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hF))
    let h' : Finset β → Set I := fun F ↦ h F ∩ ⋂ b ∈ F, S b
    have hh'_mem : ∀ F : Finset β, h' F ∈ (U : Filter I) := fun F ↦
      Filter.inter_mem (hh_mem F) ((Filter.biInter_finset_mem F).mpr fun b _ ↦ hS_mem b)
    have hh'_anti : ∀ ⦃F₁ F₂ : Finset β⦄, F₁ ⊆ F₂ → h' F₂ ⊆ h' F₁ := fun F₁ F₂ hF i ⟨hi_h, hi_S⟩ ↦
      ⟨hh_anti hF hi_h, Set.mem_iInter₂.mpr fun b hb ↦ Set.mem_iInter₂.mp hi_S b (hF hb)⟩
    let B : I → Finset β := fun i ↦ (hS_fin i).toFinset
    let ℋ : I → Finset (Finset β) := fun i ↦ (B i).powerset.filter (fun F ↦ i ∈ h' F)
    have hmem_ℋ : ∀ i (F : Finset β), F ∈ ℋ i ↔ i ∈ h' F := fun i F ↦ by
      simp only [ℋ, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun ⟨_, hi⟩ ↦ hi, fun hi ↦
        ⟨fun b hb ↦ (hS_fin i).mem_toFinset.mpr (Set.mem_iInter₂.mp hi.2 b hb), hi⟩⟩
    let atomCode : I → β → ℕ := fun i b ↦
      if hb : b ∈ B i then ((B i).equivFin ⟨b, hb⟩ : ℕ) + 1 else 0
    have hatom_pos : ∀ i b, b ∈ B i → 0 < atomCode i b := fun i b hb ↦ by simp [atomCode, hb]
    have hatom_inj : ∀ i, ∀ b₁ ∈ B i, ∀ b₂ ∈ B i, atomCode i b₁ = atomCode i b₂ → b₁ = b₂ := by
      intro i b₁ hb₁ b₂ hb₂ heq
      simp only [atomCode, hb₁, ↓reduceDIte, hb₂, Nat.add_right_cancel_iff] at heq
      exact congrArg Subtype.val ((B i).equivFin.injective (Fin.ext heq))
    let aFun : β → I → FinSetCarrier := fun b i ↦ Sum.inl (atomCode i b)
    let wFun : I → FinSetCarrier := fun i ↦
      Sum.inr (Sum.inr ((ℋ i).image (fun F ↦ F.image (atomCode i))))
    let M' : Type w := ULift.{w} FinSetCarrier
    let eM : FinSetCarrier ≃ M' := _root_.Equiv.ulift.symm
    let : finSetLanguage.Structure M' := eM.inducedStructure
    let eML : FinSetCarrier ≃[finSetLanguage] M' := equivOfStructureInduced eM
    have : Nonempty M' := ⟨ULift.up (Sum.inl 0)⟩
    have hM' : M' ⊨ finSetTheory := eML.toElementaryEmbedding.elementarilyEquivalent.theory_model
      (MT := finSetCarrier_model_finSetTheory)
    have hMstar := hsat M' hM'
    rw [isLambdaSaturated_iff_forall_directed_one_type] at hMstar
    let J : Type (max u w) := ULift.{w} (Unit ⊕ β)
    have hJ_card : #J < Order.succ (Cardinal.lift.{w} κ) := by
      rw [Order.lt_succ_iff]
      have h1κ : (1 : Cardinal.{u}) ≤ κ := one_le_aleph0.trans hκ
      have hsub : #(Unit ⊕ β) = κ := by
        rw [Cardinal.mk_sum, Cardinal.mk_punit, Cardinal.lift_one, Cardinal.lift_uzero, hβ_card,
          Cardinal.add_eq_right hκ h1κ]
      simp [J, Cardinal.mk_uLift, hsub]
    let paramFun : J → I → M' := fun j i ↦
      match j.down with
      | Sum.inl () => ULift.up (wFun i)
      | Sum.inr b => ULift.up (aFun b i)
    let param : J → FirstOrder.Language.Ultrapower U M' := fun j ↦ (paramFun j)
    let memRel : finSetLanguage.Relations 2 := FinSetRel.mem
    have hmem_real : ∀ (v : J ⊕ Unit → M') (a b : J ⊕ Unit),
        (memRel.formula ![Term.var a, Term.var b]).Realize v ↔
          finSetMemPred (v a).down (v b).down := by
      intro v a b
      have hecomp : v = eML.toElementaryEmbedding ∘ (fun x ↦ (v x).down) := by ext x; rfl
      rw [hecomp, eML.toElementaryEmbedding.map_formula _ _]
      simp only [memRel, Relations.formula, Formula.Realize]
      rfl
    let fInW : finSetLanguage.Formula (J ⊕ Unit) :=
      memRel.formula ![Term.var (Sum.inr ()), Term.var (Sum.inl (ULift.up (Sum.inl ())))]
    let fHasAtom : β → finSetLanguage.Formula (J ⊕ Unit) := fun b ↦
      memRel.formula ![Term.var (Sum.inl (ULift.up (Sum.inr b))), Term.var (Sum.inr ())]
    let p : Set (finSetLanguage.Formula (J ⊕ Unit)) :=
      { φ | ∃ F : Finset β,
          ∀ (i : I) (G : Finset β), G ∈ ℋ i → F ⊆ G →
            φ.Realize (Sum.elim (fun j ↦ paramFun j i)
              (fun _ ↦ ULift.up (Sum.inr (Sum.inl (G.image (atomCode i)))))) }
    have h_top : ⊤ ∈ p := ⟨∅, fun _ _ _ _ ↦ Formula.realize_top.mpr trivial⟩
    have h_inf : ∀ φ ∈ p, ∀ ψ ∈ p, φ ⊓ ψ ∈ p := by
      rintro φ ⟨F₁, hF₁⟩ ψ ⟨F₂, hF₂⟩
      refine ⟨F₁ ∪ F₂, fun i G hG hsub ↦ ?_⟩
      rw [Formula.realize_inf]
      exact ⟨hF₁ i G hG (Finset.subset_union_left.trans hsub),
        hF₂ i G hG (Finset.subset_union_right.trans hsub)⟩
    have h_sat : ∀ φ ∈ p, ∃ x : FirstOrder.Language.Ultrapower U M',
        φ.Realize (Sum.elim param (fun _ ↦ x)) := by
      rintro φ ⟨F, hF⟩
      let xFun : I → M' := fun i ↦ ULift.up (Sum.inr (Sum.inl (F.image (atomCode i))))
      refine ⟨(xFun : FirstOrder.Language.Ultrapower U M'),
        (realize_sumElim_ultrapower_iff U paramFun xFun φ).mpr ?_⟩
      refine Filter.mem_of_superset (hh'_mem F) fun i hi ↦ ?_
      exact hF i F ((hmem_ℋ i F).mpr hi) Subset.rfl
    have hfInW : fInW ∈ p := ⟨∅, fun i G hG _ ↦ by
      rw [hmem_real]; exact Finset.mem_image.mpr ⟨G, hG, rfl⟩⟩
    have hfHasAtom : ∀ b : β, fHasAtom b ∈ p := fun b ↦ ⟨{b}, fun i G _hG hsub ↦ by
      rw [hmem_real]; exact Finset.mem_image.mpr ⟨b, hsub (Finset.mem_singleton_self b), rfl⟩⟩
    obtain ⟨cStar, hcStar⟩ := hMstar hJ_card param p h_top h_inf h_sat
    obtain ⟨cFun, rfl⟩ : ∃ cFun : I → M',
        cStar = (cFun : FirstOrder.Language.Ultrapower U M') :=
      Quotient.inductionOn' cStar fun f ↦ ⟨f, rfl⟩
    let U₀ : Set I :=
      { i : I | fInW.Realize (Sum.elim (fun j ↦ paramFun j i) (fun _ ↦ cFun i)) }
    have hU₀_mem : U₀ ∈ (U : Filter I) :=
      (realize_sumElim_ultrapower_iff U paramFun cFun fInW).mp (hcStar fInW hfInW)
    let G : β → Set I := fun b ↦
      { i : I | (fHasAtom b).Realize (Sum.elim (fun j ↦ paramFun j i) (fun _ ↦ cFun i)) }
    have hG_mem : ∀ b : β, G b ∈ (U : Filter I) := fun b ↦
      (realize_sumElim_ultrapower_iff U paramFun cFun (fHasAtom b)).mp (hcStar _ (hfHasAtom b))
    let gFun : Finset β → Set I := fun F ↦ U₀ ∩ h' ∅ ∩ ⋂ b ∈ F, G b
    have hg_mem : ∀ F : Finset β, gFun F ∈ (U : Filter I) := fun F ↦ Filter.inter_mem
      (Filter.inter_mem hU₀_mem (hh'_mem ∅)) ((Filter.biInter_finset_mem F).mpr fun b _ ↦ hG_mem b)
    have hg_inter : ∀ F₁ F₂ : Finset β, gFun (F₁ ∪ F₂) = gFun F₁ ∩ gFun F₂ := fun F₁ F₂ ↦ by
      ext i
      simp only [gFun, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
      exact ⟨fun ⟨⟨hU, hh0⟩, hG⟩ ↦ ⟨⟨⟨hU, hh0⟩, fun b hb ↦ hG b (Or.inl hb)⟩,
        ⟨⟨hU, hh0⟩, fun b hb ↦ hG b (Or.inr hb)⟩⟩,
        fun ⟨⟨⟨hU, hh0⟩, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨⟨hU, hh0⟩, fun b hb ↦ hb.elim (h1 b) (h2 b)⟩⟩
    have hg_le : ∀ F : Finset β, gFun F ⊆ h F := by
      intro F i ⟨⟨hiU₀, _⟩, hiG⟩
      have hiU₀' : finSetMemPred (cFun i).down (wFun i) := (hmem_real _ _ _).mp hiU₀
      rcases hc_eq : (cFun i).down with n | s | w
      · simp [hc_eq, wFun, finSetMemPred] at hiU₀'
      · simp only [hc_eq, wFun, finSetMemPred_set_family, Finset.mem_image] at hiU₀'
        obtain ⟨F_i, hFi_mem, hFi_eq⟩ := hiU₀'
        have hsub_Fi : F ⊆ F_i := fun b hbF ↦ by
          have hiGb : finSetMemPred (aFun b i) (Sum.inr (Sum.inl s)) := by
            simpa [paramFun, hc_eq] using (hmem_real _ _ _).mp (Set.mem_iInter₂.mp hiG b hbF)
          have hatom_mem : atomCode i b ∈ F_i.image (atomCode i) := by
            rw [hFi_eq]; simpa [aFun] using hiGb
          obtain ⟨b', hb'Fi, hb'eq⟩ := Finset.mem_image.mp hatom_mem
          have hb'B : b' ∈ B i := (hS_fin i).mem_toFinset.mpr
            (Set.mem_iInter₂.mp ((hmem_ℋ i F_i).mp hFi_mem).2 b' hb'Fi)
          have hbB : b ∈ B i := by
            by_contra hb_not
            simp only [atomCode, hb_not, ↓reduceDIte] at hb'eq
            exact (hatom_pos i b' hb'B).ne' hb'eq
          exact hatom_inj i b' hb'B b hbB hb'eq ▸ hb'Fi
        exact (hh'_anti hsub_Fi ((hmem_ℋ i F_i).mp hFi_mem)).1
      · simp [hc_eq, wFun, finSetMemPred] at hiU₀'
    let g : InfHom (PaperLib.Filter.toSublattice (Filter.cofinite : Filter β))
        (PaperLib.Filter.toSublattice (U : Filter I)) :=
      { toFun := fun s ↦ ⟨gFun (PaperLib.Filter.powcofEquivFinset β s), hg_mem _⟩
        map_inf' := fun s₁ s₂ ↦ Subtype.ext (by
          have hpow : PaperLib.Filter.powcofEquivFinset β (s₁ ⊓ s₂) =
              PaperLib.Filter.powcofEquivFinset β s₁ ∪ PaperLib.Filter.powcofEquivFinset β s₂ := by
            ext b
            simp only [PaperLib.Filter.powcofEquivFinset_apply, Set.Finite.mem_toFinset,
              Set.mem_compl_iff, PaperLib.Filter.toSublattice_inf_coe, Set.mem_inter_iff,
              Finset.mem_union]
            tauto
          change gFun (PaperLib.Filter.powcofEquivFinset β (s₁ ⊓ s₂)) =
            gFun (PaperLib.Filter.powcofEquivFinset β s₁) ∩
              gFun (PaperLib.Filter.powcofEquivFinset β s₂)
          rw [hpow, hg_inter]) }
    refine ⟨g, fun s ↦ ?_⟩
    calc gFun (PaperLib.Filter.powcofEquivFinset β s)
        ⊆ h (PaperLib.Filter.powcofEquivFinset β s) := hg_le _
      _ = (m s).1 := by
          change (m ((PaperLib.Filter.powcofEquivFinset β).symm
            (PaperLib.Filter.powcofEquivFinset β s))).1 = (m s).1
          rw [(PaperLib.Filter.powcofEquivFinset β).symm_apply_apply s]
  · exact fun hgood ↦ IsUltrafilterSaturating.of_isKappaGood finSetTheory hκ hreg hgood

/-- **Keisler Maximality of `finSetTheory`**: `finSetTheory` is maximal in Keisler's saturation
preorder among all theories over countable languages. -/
theorem keislerOrder_finiteSetTheory_isMaximal
    {L : Language.{u₁, v₁}} [Countable L.Symbols] (T : L.Theory) :
    KeislerLe.{u₁, v₁, 0, 0, u, w₁, w₂} T finSetTheory := by
  intro κ hκ I U _ hreg hsat
  have hgood : PaperLib.Filter.IsKappaGood (U : Filter I) (Order.succ κ) :=
    (isUltrafilterSaturating_finiteSetTheory_iff_isKappaGood hκ hreg).mp hsat
  exact IsUltrafilterSaturating.of_isKappaGood T hκ hreg hgood

end FiniteSetTheoryAndGoodness

/-! ### 4. Strict Order Property, Shelah Maximality, Fubini Separation, and Maximality of DLO -/

section StrictOrderAndDLO

/-- `Language.order.dlo` has the strict order property. -/
theorem hasStrictOrderProperty_dlo : HasStrictOrderProperty Language.order.dlo := by
  let _ : Language.order.Structure ℚ := FirstOrder.Language.orderStructure ℚ
  have hdef : @DefinesStrictPartialOrderIn Language.order (Fin 1)
      FirstOrder.Language.orderLtFormula ℚ (FirstOrder.Language.orderStructure ℚ) := by
    rw [definesStrictPartialOrderIn_iff]
    refine ⟨fun x y hxy hyx ↦ ?_, fun x y z hxy hyz ↦ ?_,
      fun i _ ↦ (i : ℚ), fun i j hij ↦ ?_⟩
    · rw [FirstOrder.Language.realize_orderLtFormula_rat] at hxy hyx
      exact lt_asymm hxy hyx
    · rw [FirstOrder.Language.realize_orderLtFormula_rat] at hxy hyz ⊢
      exact lt_trans hxy hyz
    · rw [FirstOrder.Language.realize_orderLtFormula_rat]
      exact Nat.cast_lt.mpr hij
  rw [hasStrictOrderProperty_iff]
  exact ⟨1, 1, FirstOrder.Language.orderLtFormula, ℚ, FirstOrder.Language.orderStructure ℚ,
    inferInstance, Rat.model_dlo_order, hdef.hasStrictOrderProperty⟩

/-- `strictDLO Language.strictOrder` has the strict order property. -/
theorem hasStrictOrderProperty_strictDLO :
    HasStrictOrderProperty (strictDLO Language.strictOrder) := by
  let _ : Language.strictOrder.Structure ℚ := strictOrderStructure ℚ
  have hdef : @DefinesStrictPartialOrderIn Language.strictOrder (Fin 1)
      strictOrderLtFormula ℚ (strictOrderStructure ℚ) := by
    rw [definesStrictPartialOrderIn_iff]
    refine ⟨fun x y hxy hyx ↦ ?_, fun x y z hxy hyz ↦ ?_,
      fun i _ ↦ (i : ℚ), fun i j hij ↦ ?_⟩
    · rw [realize_strictOrderLtFormula_rat] at hxy hyx
      exact lt_asymm hxy hyx
    · rw [realize_strictOrderLtFormula_rat] at hxy hyz ⊢
      exact lt_trans hxy hyz
    · rw [realize_strictOrderLtFormula_rat]
      exact Nat.cast_lt.mpr hij
  rw [hasStrictOrderProperty_iff]
  exact ⟨1, 1, strictOrderLtFormula, ℚ, strictOrderStructure ℚ, inferInstance,
    Rat.model_strictDLO_strictOrder, hdef.hasStrictOrderProperty⟩

/-- `finSetTheory` has the strict order property (via strict set inclusion). -/
theorem hasStrictOrderProperty_finSetTheory : HasStrictOrderProperty finSetTheory := by
  let memRel : finSetLanguage.Relations 2 := FinSetRel.mem
  let z : finSetLanguage.Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let xTerm : finSetLanguage.Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inl 0))
  let yTerm : finSetLanguage.Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inr 0))
  let subF : finSetLanguage.Formula (Fin 1 ⊕ Fin 1) :=
    (memRel.boundedFormula₂ z xTerm ⟹ memRel.boundedFormula₂ z yTerm).all
  let strictDiffF : finSetLanguage.Formula (Fin 1 ⊕ Fin 1) :=
    (memRel.boundedFormula₂ z yTerm ⊓ ∼(memRel.boundedFormula₂ z xTerm)).ex
  let φ : finSetLanguage.Formula (Fin 1 ⊕ Fin 1) := subF ⊓ strictDiffF
  have hreal : ∀ (u v : Fin 1 → FinSetCarrier),
      φ.Realize (Sum.elim u v) ↔
        (∀ w : FinSetCarrier, finSetMemPred w (u 0) → finSetMemPred w (v 0)) ∧
        (∃ w : FinSetCarrier, finSetMemPred w (v 0) ∧ ¬ finSetMemPred w (u 0)) := by
    intro u v
    dsimp only [φ, subF, strictDiffF, Relations.boundedFormula₂]
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, Formula.Realize]
    rfl
  have hdef : @DefinesStrictPartialOrderIn finSetLanguage (Fin 1)
      φ FinSetCarrier finSetStructure := by
    rw [definesStrictPartialOrderIn_iff]
    refine ⟨?_, ?_, fun i _ ↦ Sum.inr (Sum.inl (Finset.range i)), ?_⟩
    · intro u v huv hvu
      rw [hreal] at huv hvu
      obtain ⟨w, hwv, hwu⟩ := huv.2
      exact hwu (hvu.1 w hwv)
    · intro u v w huv hvw
      rw [hreal] at huv hvw ⊢
      refine ⟨fun z hz ↦ hvw.1 z (huv.1 z hz), ?_⟩
      obtain ⟨z₀, hz₀v, hz₀u⟩ := huv.2
      exact ⟨z₀, hvw.1 z₀ hz₀v, hz₀u⟩
    · intro i j hij
      rw [hreal]
      refine ⟨fun w hw ↦ ?_, ⟨Sum.inl i, ?_, ?_⟩⟩
      · rcases w with n | s | F
        · simp only [finSetMemPred_atom_set, Finset.mem_range] at hw ⊢
          exact hw.trans hij
        · simp [finSetMemPred] at hw
        · simp [finSetMemPred] at hw
      · simpa [finSetMemPred_atom_set] using Finset.mem_range.mpr hij
      · simp [finSetMemPred_atom_set]
  rw [hasStrictOrderProperty_iff]
  exact ⟨1, 1, φ, FinSetCarrier, finSetStructure, ⟨Sum.inl 0⟩,
    finSetCarrier_model_finSetTheory, hdef.hasStrictOrderProperty⟩

/-- `Language.empty.infiniteTheory` does not have the strict order property. -/
theorem not_hasStrictOrderProperty_emptyInfinite :
    ¬ HasStrictOrderProperty Language.empty.infiniteTheory :=
  fun h ↦ h.not_isStable (FirstOrder.Language.Theory.isStable_of_empty _)

/-- **Shelah's Keisler Maximality Theorem (Theorem VI.2.6 Corollary)**: every countable-language
theory `T` with the strict order property (`HasStrictOrderProperty T`) belongs to the maximum
Keisler class among all theories over countable languages (`∀ T', T' ⊴ T`). -/
theorem keislerOrder_isMaximal_of_hasStrictOrderProperty
    {L : Language.{u₁, v₁}} [Countable L.Symbols] {T : L.Theory}
    (hSOP : HasStrictOrderProperty T)
    {L' : Language.{u₂, v₂}} [Countable L'.Symbols] (T' : L'.Theory) :
    KeislerLe.{u₂, v₂, u₁, v₁, u, w₁, w₂} T' T := by
  intro κ hκ I U _ hreg hsat
  have hgood : PaperLib.Filter.IsKappaGood (U : Filter I) (Order.succ κ) :=
    (isUltrafilterSaturating_iff_isKappaGood_of_hasStrictOrderProperty hSOP hκ hreg).mp hsat
  exact IsUltrafilterSaturating.of_isKappaGood T' hκ hreg hgood

/-- For every infinite cardinal `κ` and `κ`-regular ultrafilter `U`, `U` saturates
`Language.order.dlo` at `κ⁺` if and only if `U` is `(Order.succ κ)`-good. -/
theorem isUltrafilterSaturating_dlo_iff_isKappaGood
    {I : Type u} {U : Ultrafilter I} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hreg : PaperLib.Ultrafilter.IsRegular U κ) :
    IsUltrafilterSaturating.{0, 0, u, w} Language.order.dlo U κ ↔
      PaperLib.Filter.IsKappaGood (U : Filter I) (Order.succ κ) :=
  isUltrafilterSaturating_iff_isKappaGood_of_hasStrictOrderProperty
    hasStrictOrderProperty_dlo hκ hreg

private lemma isRegular_fubiniProd_right {I₁ I₂ : Type u}
    (V : Ultrafilter I₁) {W : Ultrafilter I₂} {κ : Cardinal.{u}}
    (hW : PaperLib.Ultrafilter.IsRegular W κ) :
    PaperLib.Ultrafilter.IsRegular (V.fubiniProd W) κ := by
  obtain ⟨α, hα, E, hE_mem, hE_fin⟩ := PaperLib.Ultrafilter.isRegular_iff.mp hW
  refine PaperLib.Ultrafilter.isRegular_iff.mpr
    ⟨α, hα, fun a ↦ (Set.univ : Set I₁) ×ˢ E a, fun a ↦ ?_, fun p ↦ ?_⟩
  · exact (Ultrafilter.prod_mem_fubiniProd_iff).mpr ⟨Filter.univ_mem, hE_mem a⟩
  · simpa using hE_fin p.2

/-- Explicit separation of `Language.order.dlo` strictly above `Language.empty.infiniteTheory`
in Keisler's order via a non-good `2^ℵ₀`-regular Fubini product ultrafilter:
`¬ (Language.order.dlo ⊴ Language.empty.infiniteTheory)`. -/
theorem not_keislerLe_dlo_emptyInfinite :
    ¬ KeislerLe.{0, 0, 0, 0, u, w₁, w₂}
      Language.order.dlo Language.empty.infiniteTheory := by
  intro hle
  classical
  let κ : Cardinal.{u} := (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u})
  have hκ : ℵ₀ ≤ κ := (Cardinal.cantor (ℵ₀ : Cardinal.{u})).le
  let I₀ : Type u := κ.ord.ToType
  have hI₀ : #I₀ = κ := Cardinal.mk_ord_toType κ
  obtain ⟨W, hW_reg⟩ := exists_isRegularUltrafilter_of_card_eq hκ hI₀
  let V : Ultrafilter (ULift.{u} ℕ) := (Filter.hyperfilter ℕ).map ULift.up
  let I : Type u := ULift.{u} ℕ × I₀
  let U : Ultrafilter I := V.fubiniProd W
  have hI_card : #I = κ := by
    rw [Cardinal.mk_prod, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0, hI₀]
    simp only [Cardinal.lift_id]
    exact Cardinal.mul_eq_right hκ hκ Cardinal.aleph0_ne_zero
  have hU_reg : PaperLib.Ultrafilter.IsRegular U κ := isRegular_fubiniProd_right V hW_reg
  have hsat_empty : IsUltrafilterSaturating.{0, 0, u, w₂}
      Language.empty.infiniteTheory U κ :=
    isUltrafilterSaturating_of_boundedExclusion
      (hasUniformlyBoundedDefinableTypes_of_empty Language.empty.infiniteTheory) hκ hU_reg
  have hsat_dlo : IsUltrafilterSaturating.{0, 0, u, w₁} Language.order.dlo U κ :=
    hle κ hκ I U hI_card hU_reg hsat_empty
  let M' : Type w₁ := ULift.{w₁} ℚ
  let eM : ℚ ≃ M' := _root_.Equiv.ulift.symm
  let : Language.order.Structure ℚ := orderStructure ℚ
  let : Language.order.Structure M' := eM.inducedStructure
  let eML : ℚ ≃[Language.order] M' := equivOfStructureInduced eM
  have : Nonempty M' := ⟨ULift.up 0⟩
  have hM' : M' ⊨ Language.order.dlo :=
    eML.toElementaryEmbedding.elementarilyEquivalent.theory_model (MT := Rat.model_dlo_order)
  have hMstar := (isUltrafilterSaturating_iff.mp hsat_dlo) M' hM'
  rw [isLambdaSaturated_iff_forall_directed_one_type] at hMstar
  let ℱ : Set (ℕ → ℕ) :=
    { f : ℕ → ℕ | ∀ m : ℕ, {k : ℕ | m < f k} ∈ (Filter.hyperfilter ℕ : Filter ℕ) }
  let J : Type (max u w₁) := ULift.{max u w₁} (ℕ ⊕ (ℕ → ℕ))
  have hJ_card : #J < Order.succ (Cardinal.lift.{w₁} κ) := by
    rw [Order.lt_succ_iff]
    have hnat_nat : #(ℕ → ℕ) = (2 : Cardinal.{0}) ^ ℵ₀ := by
      rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.power_self_eq le_rfl]
    have hsum0 : #(ℕ ⊕ (ℕ → ℕ)) = (2 : Cardinal.{0}) ^ ℵ₀ := by
      rw [Cardinal.mk_sum, Cardinal.mk_nat, hnat_nat, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_eq_right (Cardinal.cantor ℵ₀).le (Cardinal.cantor ℵ₀).le
    have hJeq : #J = Cardinal.lift.{w₁} κ := by simp [J, Cardinal.mk_uLift, hsum0, κ]
    exact hJeq.le
  let paramFun : J → I → M' := fun j p ↦
    match j.down with
    | Sum.inl n => ULift.up (n : ℚ)
    | Sum.inr f => ULift.up ((f p.1.down : ℕ) : ℚ)
  let param : J → FirstOrder.Language.Ultrapower U M' := fun j ↦ (paramFun j)
  let ltVar (v₁ v₂ : J ⊕ Unit) : Language.order.Formula (J ⊕ Unit) :=
    orderLtFormula.relabel (Sum.elim (fun _ ↦ v₁) (fun _ ↦ v₂))
  have hltVar_real : ∀ (v₁ v₂ : J ⊕ Unit) (f : J ⊕ Unit → ℚ),
      (ltVar v₁ v₂).Realize (fun x ↦ ULift.up (f x)) ↔ f v₁ < f v₂ := by
    intro v₁ v₂ f
    have hecomp : (fun x : J ⊕ Unit ↦ ULift.up (f x)) = eML.toElementaryEmbedding ∘ f := rfl
    rw [hecomp, eML.toElementaryEmbedding.map_formula (ltVar v₁ v₂) f]
    dsimp only [ltVar]
    rw [Formula.realize_relabel]
    have hcomp : f ∘ Sum.elim (fun _ : Fin 1 ↦ v₁) (fun _ : Fin 1 ↦ v₂) =
        Sum.elim (fun _ : Fin 1 ↦ f v₁) (fun _ : Fin 1 ↦ f v₂) := by
      ext (a | b) <;> rfl
    rw [hcomp, realize_orderLtFormula_rat]
    simp
  let valK (M₀ k : ℕ) : J ⊕ Unit → ℚ
    | Sum.inl j => match j.down with | Sum.inl n => n | Sum.inr f => f k
    | Sum.inr () => M₀
  let p : Set (Language.order.Formula (J ⊕ Unit)) :=
    { φ | ∃ (n₀ : ℕ) (F₀ : Finset (ℕ → ℕ)), (∀ f ∈ F₀, f ∈ ℱ) ∧
        ∀ (M₀ : ℕ), n₀ ≤ M₀ → ∀ (k : ℕ), (∀ f ∈ F₀, M₀ < f k) →
          φ.Realize (fun x ↦ ULift.up (valK M₀ k x)) }
  have h_top : ⊤ ∈ p := ⟨0, ∅, fun _ h ↦ (Finset.notMem_empty _ h).elim,
    fun _ _ _ _ ↦ Formula.realize_top.mpr trivial⟩
  have h_inf : ∀ φ ∈ p, ∀ ψ ∈ p, φ ⊓ ψ ∈ p := by
    rintro φ ⟨n₁, F₁, hF₁, hφ⟩ ψ ⟨n₂, F₂, hF₂, hψ⟩
    refine ⟨max n₁ n₂, F₁ ∪ F₂, fun f hf ↦ ?_, fun M₀ hM₀ k hk ↦ ?_⟩
    · rcases Finset.mem_union.mp hf with h1 | h2 <;> [exact hF₁ f h1; exact hF₂ f h2]
    · rw [Formula.realize_inf]
      exact ⟨hφ M₀ (le_trans (le_max_left _ _) hM₀) k
          (fun f hf ↦ hk f (Finset.mem_union_left _ hf)),
        hψ M₀ (le_trans (le_max_right _ _) hM₀) k
          (fun f hf ↦ hk f (Finset.mem_union_right _ hf))⟩
  have h_sat : ∀ φ ∈ p, ∃ x : FirstOrder.Language.Ultrapower U M',
      φ.Realize (Sum.elim param (fun _ ↦ x)) := by
    rintro φ ⟨n₀, F₀, hF₀, hφ⟩
    let cFun : I → M' := fun _ ↦ ULift.up (n₀ : ℚ)
    refine ⟨(cFun : FirstOrder.Language.Ultrapower U M'),
      (realize_sumElim_ultrapower_iff U paramFun cFun φ).mpr ?_⟩
    let S : Set (ULift.{u} ℕ) := ULift.up '' (⋂ f ∈ F₀, {k : ℕ | n₀ < f k})
    have hS_V : S ∈ (V : Filter (ULift.{u} ℕ)) := by
      change ULift.up ⁻¹' S ∈ (Filter.hyperfilter ℕ : Filter ℕ)
      have heq_pre : ULift.up ⁻¹' S = ⋂ f ∈ F₀, {k : ℕ | n₀ < f k} := by ext k; simp [S]
      rw [heq_pre]
      exact (Filter.biInter_finset_mem F₀).mpr fun f hf ↦ hF₀ f hf n₀
    refine Filter.mem_of_superset
      ((Ultrafilter.prod_mem_fubiniProd_iff).mpr ⟨hS_V, Filter.univ_mem⟩) fun q hq ↦ ?_
    rcases hq with ⟨⟨k, hk, hq1⟩, _⟩
    have hfk : ∀ f ∈ F₀, n₀ < f k := fun f hf ↦ Set.mem_iInter₂.mp hk f hf
    have hq1' : q.1.down = k := by rw [← hq1]
    have hval : Sum.elim (fun j ↦ paramFun j q) (fun _ ↦ cFun q) =
        fun x ↦ ULift.up (valK n₀ k x) := by
      ext x; rcases x with ⟨n | f⟩ | ⟨⟩ <;> simp [paramFun, cFun, valK, hq1']
    change φ.Realize (Sum.elim (fun j ↦ paramFun j q) (fun _ ↦ cFun q))
    rw [hval]
    exact hφ n₀ le_rfl k hfk
  have hlower : ∀ n : ℕ, ltVar (Sum.inl (ULift.up (Sum.inl n))) (Sum.inr ()) ∈ p := fun n ↦
    ⟨n + 1, ∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun M₀ hM₀ k _ ↦ by
      rw [hltVar_real]; exact Nat.cast_lt.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hM₀)⟩
  have hupper : ∀ f ∈ ℱ, ltVar (Sum.inr ()) (Sum.inl (ULift.up (Sum.inr f))) ∈ p := fun f hf ↦
    ⟨0, {f}, fun g hg ↦ by simpa [Finset.mem_singleton.mp hg] using hf, fun M₀ _ k hk ↦ by
      rw [hltVar_real]; exact Nat.cast_lt.mpr (hk f (Finset.mem_singleton_self f))⟩
  obtain ⟨cStar, hcStar⟩ := hMstar hJ_card param p h_top h_inf h_sat
  obtain ⟨cFun, rfl⟩ : ∃ cFun : I → M',
      cStar = (cFun : FirstOrder.Language.Ultrapower U M') :=
    Quotient.inductionOn' cStar fun f ↦ ⟨f, rfl⟩
  have hU_proj : ∀ P : I → Prop, { q : I | P q } ∈ (U : Filter I) →
      { k : ℕ | { j : I₀ | P (ULift.up k, j) } ∈ (W : Filter I₀) } ∈
        (Filter.hyperfilter ℕ : Filter ℕ) := by
    intro P hP
    dsimp only [U, V] at hP
    rw [Ultrafilter.mem_coe, Ultrafilter.mem_fubiniProd_iff, Ultrafilter.mem_map] at hP
    exact hP
  have h_above_nat : ∀ n : ℕ,
      { k : ℕ | { j : I₀ | (n : ℚ) < (cFun (ULift.up k, j)).down } ∈ (W : Filter I₀) } ∈
        (Filter.hyperfilter ℕ : Filter ℕ) := fun n ↦
    hU_proj (fun q ↦ (n : ℚ) < (cFun q).down) (Filter.mem_of_superset
      ((realize_sumElim_ultrapower_iff U paramFun cFun _).mp (hcStar _ (hlower n))) fun q hq ↦ by
        have hval : Sum.elim (fun j ↦ paramFun j q) (fun _ : Unit ↦ cFun q) =
            fun x ↦ ULift.up (Sum.elim (fun j ↦ (paramFun j q).down)
              (fun _ : Unit ↦ (cFun q).down) x) := by ext x; rcases x with ⟨m | f⟩ | ⟨⟩ <;> rfl
        change (ltVar _ _).Realize _ at hq; rw [hval, hltVar_real] at hq
        simpa [paramFun] using hq)
  have h_below_ℱ : ∀ f ∈ ℱ,
      { k : ℕ | { j : I₀ | (cFun (ULift.up k, j)).down < (f k : ℚ) } ∈ (W : Filter I₀) } ∈
        (Filter.hyperfilter ℕ : Filter ℕ) := fun f hf ↦
    hU_proj (fun q ↦ (cFun q).down < (f q.1.down : ℚ)) (Filter.mem_of_superset
      ((realize_sumElim_ultrapower_iff U paramFun cFun _).mp (hcStar _ (hupper f hf)))
      fun q hq ↦ by
        have hval : Sum.elim (fun j ↦ paramFun j q) (fun _ : Unit ↦ cFun q) =
            fun x ↦ ULift.up (Sum.elim (fun j ↦ (paramFun j q).down)
              (fun _ : Unit ↦ (cFun q).down) x) := by ext x; rcases x with ⟨m | g⟩ | ⟨⟩ <;> rfl
        change (ltVar _ _).Realize _ at hq; rw [hval, hltVar_real] at hq
        simpa [paramFun] using hq)
  have hid_mem : id ∈ ℱ := fun m ↦ Filter.hyperfilter_le_cofinite
    (Filter.mem_cofinite.mpr ((Set.finite_le_nat m).subset fun k hk ↦ Nat.not_lt.mp hk))
  let K₀ : Set ℕ :=
    { k : ℕ | { j : I₀ | (cFun (ULift.up k, j)).down < (k : ℚ) } ∈ (W : Filter I₀) }
  have hK₀ : K₀ ∈ (Filter.hyperfilter ℕ : Filter ℕ) := h_below_ℱ id hid_mem
  let g : ℕ → ℕ := fun k ↦
    if h : ∃ m : ℕ, { j : I₀ | (cFun (ULift.up k, j)).down < (m : ℚ) } ∈ (W : Filter I₀)
    then Nat.find h else 0
  have hg_spec : ∀ k : ℕ,
      (∃ m : ℕ, { j : I₀ | (cFun (ULift.up k, j)).down < (m : ℚ) } ∈ (W : Filter I₀)) →
      { j : I₀ | (cFun (ULift.up k, j)).down < (g k : ℚ) } ∈ (W : Filter I₀) := fun k hex ↦ by
    dsimp only [g]; rw [dite_eq_left hex]; exact Nat.find_spec hex
  let g' : ℕ → ℕ := fun k ↦ g k - 1
  have hg'_mem : g' ∈ ℱ := fun m ↦ Filter.mem_of_superset
    (Filter.inter_mem (h_above_nat (m + 1)) hK₀) fun k ⟨hkS, hkK⟩ ↦ by
      obtain ⟨j₀, hj₀S, hj₀g⟩ := Filter.nonempty_of_mem (Filter.inter_mem hkS (hg_spec k ⟨k, hkK⟩))
      have hlt_nat : m + 1 < g k := Nat.cast_lt.mp
        (lt_trans (show ((m + 1 : ℕ) : ℚ) < _ from hj₀S) (show _ < (g k : ℚ) from hj₀g))
      change m < g k - 1; omega
  have hK₁ := h_below_ℱ g' hg'_mem
  obtain ⟨k, ⟨hkK₁, hkS₀⟩, hkK₀⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (Filter.inter_mem hK₁ (h_above_nat 0)) hK₀)
  have hex : ∃ n : ℕ, { j : I₀ | (cFun (ULift.up k, j)).down < (n : ℚ) } ∈ (W : Filter I₀) :=
    ⟨k, hkK₀⟩
  obtain ⟨j₀, hj₀S, hj₀g⟩ := Filter.nonempty_of_mem (Filter.inter_mem hkS₀ (hg_spec k hex))
  have hg_pos : 0 < g k := Nat.cast_lt.mp
    (lt_trans (show ((0 : ℕ) : ℚ) < _ from hj₀S) (show _ < (g k : ℚ) from hj₀g))
  have hlt_find : g' k < Nat.find hex := by
    have : g' k < g k := by change g k - 1 < g k; omega
    dsimp only [g] at this
    rwa [dite_eq_left hex] at this
  exact Nat.find_min hex hlt_find hkK₁

/-- Joint non-vacuity witness for regular `(Order.succ κ)`-good ultrafilters saturating
`Language.order.dlo` at every infinite cardinal `κ`. -/
theorem exists_regularGood_saturating_dlo (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    ∃ (I : Type u) (_ : #I = κ) (U : Ultrafilter I),
      PaperLib.Ultrafilter.IsRegular U κ ∧
        PaperLib.Filter.IsKappaGood (U : Filter I) (Order.succ κ) ∧
        IsUltrafilterSaturating.{0, 0, u, w} Language.order.dlo U κ := by
  obtain ⟨U₀, hU₀_inc, hgood₀⟩ :=
    PaperLib.Ultrafilter.exists_isSeqCountablyIncomplete_isKappaGood_succ κ hκ
  let I₀ : Type u := κ.ord.ToType
  have hI₀ : #I₀ = κ := Cardinal.mk_ord_toType κ
  obtain ⟨W, hW_reg⟩ := exists_isRegularUltrafilter_of_card_eq hκ hI₀
  let I : Type u := I₀ × I₀
  let U : Ultrafilter I := U₀.fubiniProd W
  have hI : #I = κ := by
    simp [I, Cardinal.mk_prod, hI₀, Cardinal.mul_eq_self hκ]
  have hreg : PaperLib.Ultrafilter.IsRegular U κ := isRegular_fubiniProd_right U₀ hW_reg
  have hgood : PaperLib.Filter.IsKappaGood (U : Filter I) (Order.succ κ) :=
    PaperLib.Ultrafilter.isKappaGood_fubiniProd_of_isSeqCountablyIncomplete hU₀_inc hgood₀ W
  exact ⟨I, hI, U, hreg, hgood,
    IsUltrafilterSaturating.of_isKappaGood Language.order.dlo hκ hreg hgood⟩

/-- **Keisler Maximality of `DLO` (Shelah Theorem VI.2.6)**:
1. For every infinite cardinal `κ` and `κ`-regular ultrafilter `U`, `U` saturates
   `Language.order.dlo` at `κ⁺` if and only if `U` is `(Order.succ κ)`-good.
2. `Language.order.dlo` is maximal in Keisler's saturation preorder among all countable-language
   theories (`∀ T', T' ⊴ Language.order.dlo`).
3. In Keisler's order, `Language.empty.infiniteTheory ⊴ Language.order.dlo`,
   `Language.order.dlo` is Keisler-equivalent to `finSetTheory`, and
   `¬ (Language.order.dlo ⊴ Language.empty.infiniteTheory)`. -/
theorem keislerOrder_dloIsMaximal_underRegularGood :
    (∀ (κ : Cardinal.{u}), ℵ₀ ≤ κ →
      ∀ (I : Type u) (U : Ultrafilter I), #I = κ → PaperLib.Ultrafilter.IsRegular U κ →
        (IsUltrafilterSaturating.{0, 0, u, w₁} Language.order.dlo U κ ↔
          PaperLib.Filter.IsKappaGood (U : Filter I) (Order.succ κ))) ∧
    (∀ {L' : Language.{u₁, v₁}} [Countable L'.Symbols] (T' : L'.Theory),
      KeislerLe.{u₁, v₁, 0, 0, u, w₂, w₁} T' Language.order.dlo) ∧
    KeislerLe.{0, 0, 0, 0, u, w₁, w₃} Language.empty.infiniteTheory Language.order.dlo ∧
    (KeislerLe.{0, 0, 0, 0, u, w₁, w₃} Language.order.dlo finSetTheory ∧
      KeislerLe.{0, 0, 0, 0, u, w₃, w₁} finSetTheory Language.order.dlo) ∧
    ¬ KeislerLe.{0, 0, 0, 0, u, w₁, w₃} Language.order.dlo Language.empty.infiniteTheory := by
  refine ⟨fun κ hκ I U _ hreg ↦ isUltrafilterSaturating_dlo_iff_isKappaGood hκ hreg,
    fun T' ↦ keislerOrder_isMaximal_of_hasStrictOrderProperty hasStrictOrderProperty_dlo T',
    keislerOrder_emptyInfinite_isMinimal Language.order.dlo,
    ⟨keislerOrder_finiteSetTheory_isMaximal Language.order.dlo,
      keislerOrder_isMaximal_of_hasStrictOrderProperty hasStrictOrderProperty_dlo finSetTheory⟩,
    not_keislerLe_dlo_emptyInfinite⟩

end StrictOrderAndDLO

end PaperLib.ModelTheory.GrothendieckKeislerVaught
