module

public import PaperLib.ModelTheory.Stability.Categoricity.Spectrum
public import PaperLib.ModelTheory.LinearOrder.StrictOrder
public import Mathlib.ModelTheory.Types

import PaperLib.ModelTheory.Stability.Categoricity.Basic
import PaperLib.ModelTheory.LinearOrder.DenseOrder
import PaperLib.ModelTheory.LinearOrder.QuantifierElimination
import PaperLib.ModelTheory.TypeSpace.StoneIsolation
import PaperLib.ModelTheory.Saturation.Basic
import PaperLib.ModelTheory.Saturation.Defs
import PaperLib.ModelTheory.Saturation.TupleEquivalence
import PaperLib.ModelTheory.TypeSpace.AtomicPrimeVaughtNeverTwo.PrimeAtomicSaturation
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Encodable
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.LanguageMap
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Skolem
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Interval.Set.Basic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.MetricSpace.Polish

/-!
# Vaught's Never Two Theorem and Ehrenfeucht's Three-Model Theory

This module proves Vaught's Never Two Theorem ($I(T, \aleph_0) \ne 2$) for complete theories
over countable languages, and constructs Ehrenfeucht's explicit complete small theory over strict
dense linear orders with countably many increasing constants witnessing $I(T, \aleph_0) = 3$.

## Main definitions

- `PaperLib.ModelTheory.GrothendieckKeislerVaught.ehrenfeuchtLanguage`: the language of strict
  orders expanded with countably many constant symbols.
- `PaperLib.ModelTheory.GrothendieckKeislerVaught.ehrenfeuchtChainSentence`: the sentence
  asserting $c_n < c_{n+1}$.
- `PaperLib.ModelTheory.GrothendieckKeislerVaught.ehrenfeuchtTheory`: Ehrenfeucht's theory of
  strict dense linear orders without endpoints with an increasing $\omega$-chain of constants.

## Main results

- `PaperLib.ModelTheory.GrothendieckKeislerVaught.vaughtNeverTwoTheorem_completeCountableTheory`:
  Vaught's Never Two Theorem, showing `isomorphismSpectrum T ℵ₀ ≠ 2` for every complete theory
  over a language with countably many symbols.
- `PaperLib.ModelTheory.GrothendieckKeislerVaught.ehrenfeuchtTheory_isComplete`: completeness of
  Ehrenfeucht's theory.
- `PaperLib.ModelTheory.GrothendieckKeislerVaught.ehrenfeuchtTheory_isomorphismSpectrum_aleph0`:
  exact countable spectrum `isomorphismSpectrum ehrenfeuchtTheory ℵ₀ = 3`.
- `PaperLib.ModelTheory.GrothendieckKeislerVaught.ehrenfeuchtTheory_isSmall`: smallness of
  Ehrenfeucht's theory.

## References

- R. L. Vaught, *Denumerable models of complete theories*, Infinitistic Methods (1961), 303--321.
- C. C. Chang and H. J. Keisler, *Model Theory*, North-Holland (1966).
- D. Marker, *Model Theory: An Introduction*, Springer (2002), DOI: 10.1007/b98860.
- W. Hodges, *Model Theory*, Cambridge University Press (1993), DOI: 10.1017/CBO9780511551574.
- K. Tent and M. Ziegler, *A Course in Model Theory*, Cambridge University Press (2012),
  DOI: 10.1017/CBO9781139015417.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Cardinal FirstOrder FirstOrder.Language Set TopologicalSpace
open PaperLib.FirstOrder.Language.Theory
  (CarrierModel CarrierModelClasses carrierModelIsoSetoid carrierModelEquivOfEquiv
   isomorphismSpectrum isomorphismSpectrum_def card_carrierModelClasses_eq_isomorphismSpectrum
   isomorphismSpectrum_pos_iff_exists_structure lift_isomorphismSpectrum)

namespace PaperLib.ModelTheory.GrothendieckKeislerVaught

universe u v w

/-! ### 1. Vaught's Never Two Theorem -/

section VaughtNeverTwo

private def langEquivComp {L : Language.{u, v}} {A B C : Type*}
    (sA : L.Structure A) (sB : L.Structure B) (sC : L.Structure C)
    (e₂ : @Language.Equiv L B C sB sC) (e₁ : @Language.Equiv L A B sA sB) :
    @Language.Equiv L A C sA sC :=
  { toEquiv := (@Language.Equiv.toEquiv L A B sA sB e₁).trans
      (@Language.Equiv.toEquiv L B C sB sC e₂)
    map_fun' := @fun r f xs ↦ by
      change e₂ (e₁ (@Structure.funMap L A sA r f xs)) =
        @Structure.funMap L C sC r f (e₂ ∘ (e₁ ∘ xs))
      rw [@Language.Equiv.map_fun L A B sA sB e₁ r f xs,
        @Language.Equiv.map_fun L B C sB sC e₂ r f (e₁ ∘ xs)]
    map_rel' := @fun r R xs ↦ by
      change @Structure.RelMap L C sC r R (e₂ ∘ (e₁ ∘ xs)) ↔
        @Structure.RelMap L A sA r R xs
      exact (@Language.Equiv.map_rel' L B C sB sC e₂ r R (e₁ ∘ xs)).trans
        (@Language.Equiv.map_rel' L A B sA sB e₁ r R xs) }

private lemma finite_completeType_of_forall_isIsolated {L : Language.{u, v}} {T : L.Theory}
    {α : Type*}
    (h : ∀ p : T.CompleteType α,
      PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated p) :
    Finite (T.CompleteType α) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p : T.CompleteType α ↦ ({p} : Set (T.CompleteType α)))
    (fun p ↦ PaperLib.FirstOrder.Language.Theory.CompleteType.isIsolated_iff_isOpen_singleton.mp
      (h p))
    (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, Set.mem_singleton p⟩)
  refine Finite.of_surjective (fun q : s ↦ q.1) fun q ↦ ?_
  have hq := hs (Set.mem_univ q)
  simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hq
  obtain ⟨p, hps, rfl⟩ := hq; exact ⟨⟨q, hps⟩, rfl⟩

private lemma categorical_aleph0_of_forall_finite_completeType {L : Language.{u, v}}
    [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete)
    (hfin : ∀ n : ℕ, Finite (T.CompleteType (Fin n))) :
    (ℵ₀ : Cardinal.{w}).Categorical T := by
  rw [PaperLib.Cardinal.categorical_iff]; intro M N _ _ _ _ _ _ hM hN
  have _ : Countable M := Cardinal.mk_le_aleph0_iff.mp hM.le
  have _ : Countable N := Cardinal.mk_le_aleph0_iff.mp hN.le
  have hprime {P : Type w} [L.Structure P] [Countable P] [Nonempty P] [P ⊨ T] :
      Nonempty P ∧ P ⊨ T ∧
        ∀ (Q : Type (max u v)) [L.Structure Q] [Nonempty Q], Q ⊨ T → Nonempty (P ↪ₑ[L] Q) := by
    have hatom := (forall_typeOf_isIsolated_iff_atomic hT (M := P)).mp fun n a ↦ by
      have _ := hfin n
      rw [PaperLib.FirstOrder.Language.Theory.CompleteType.isIsolated_iff_isOpen_singleton,
        ← isClosed_compl_iff]
      exact (Set.toFinite ({T.typeOf a}ᶜ : Set (T.CompleteType (Fin n)))).isClosed
    exact ((countablePrimeModel_iff_atomic_isolatedDense.{u, v, w, w} hT).1 P).mpr
      ⟨inferInstance, inferInstance, inferInstance, hatom⟩
  exact (countablePrimeModel_iff_atomic_isolatedDense.{u, v, w, w} hT).2.1 M N
    (hprime (P := M)) (hprime (P := N))

private lemma exists_nonIsolated_of_not_categorical_aleph0 {L : Language.{u, v}}
    [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete)
    (hncat : ¬ (ℵ₀ : Cardinal.{w}).Categorical T) :
    ∃ (n : ℕ) (p : T.CompleteType (Fin n)),
      ¬ PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated p := by
  by_contra hno; push Not at hno
  exact hncat (categorical_aleph0_of_forall_finite_completeType hT fun n ↦
    finite_completeType_of_forall_isIsolated (hno n))

private lemma polishSpace_completeType {L : Language.{u, v}} [Countable L.Symbols]
    {T : L.Theory} {α : Type*} [Countable α] : PolishSpace (T.CompleteType α) := by
  classical
  let f : T.CompleteType α → (L[[α]].Sentence → ℕ) := fun p φ ↦ if φ ∈ p then 1 else 0
  have hcont : Continuous f := continuous_pi fun φ ↦ continuous_def.mpr fun s _ ↦ by
    have heq : (fun p : T.CompleteType α ↦ if φ ∈ p then (1 : ℕ) else 0) ⁻¹' s =
        (if (1 : ℕ) ∈ s then T.typesWith φ else ∅) ∪
          (if (0 : ℕ) ∈ s then (T.typesWith φ)ᶜ else ∅) := by
      ext p; by_cases hp : φ ∈ p <;> by_cases h1 : (1 : ℕ) ∈ s <;>
        by_cases h0 : (0 : ℕ) ∈ s <;> simp [hp, h1, h0]
    rw [heq]; refine IsOpen.union ?_ ?_
    · split_ifs; exacts [_root_.CompleteType.isOpen_typesWith φ, isOpen_empty]
    · split_ifs
      exacts [(_root_.CompleteType.isClosed_typesWith φ).isOpen_compl, isOpen_empty]
  have hinj : Function.Injective f := fun p q hpq ↦ SetLike.ext fun φ ↦ by
    have hφ := congrFun hpq φ; dsimp only [f] at hφ
    by_cases hp : φ ∈ p <;> by_cases hq : φ ∈ q <;> simp_all
  exact (hcont.isClosedEmbedding hinj).polishSpace

private lemma isSmall_of_isomorphismSpectrum_aleph0_lt_continuum {L : Language.{u, v}}
    [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete)
    (hpos : 0 < isomorphismSpectrum T (ℵ₀ : Cardinal.{0}))
    (hlt : isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) < 𝔠) :
    ∀ n : ℕ, Countable (T.CompleteType (Fin n)) := by
  obtain ⟨M₀, _, _, _, hM₀card⟩ := isomorphismSpectrum_pos_iff_exists_structure.mp hpos
  have _ : Infinite M₀ := Cardinal.infinite_iff.mpr (by rw [hM₀card])
  by_contra hns; push Not at hns; obtain ⟨n, hunc⟩ := hns
  have _ : PolishSpace (T.CompleteType (Fin n)) := polishSpace_completeType
  obtain ⟨f, _, -, hif⟩ := isClosed_univ.exists_nat_bool_injection_of_not_countable
    (fun hc ↦ (not_countable_iff.mpr hunc) (Set.countable_univ_iff.mp hc))
  have hcont : (𝔠 : Cardinal.{max u v}) ≤ #(T.CompleteType (Fin n)) := by
    simpa only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat,
      Cardinal.two_power_aleph0, Cardinal.lift_continuum,
      Cardinal.lift_id'.{max u v, 0}] using
      Cardinal.lift_mk_le_lift_mk_of_injective hif
  let realized (S : CarrierModel T ℕ) : Set (T.CompleteType (Fin n)) :=
    { p | ∃ v : Fin n → ℕ,
        @Theory.typeOf L T (Fin n) ℕ S.1 S.nonempty S.is_model v = p }
  have hreal_iso : ∀ {S₁ S₂ : CarrierModel T ℕ},
      (carrierModelIsoSetoid T ℕ).r S₁ S₂ → realized S₁ = realized S₂ := by
    have hsub {A B : CarrierModel T ℕ} (g : @Language.Equiv L ℕ ℕ A.1 B.1) :
        realized A ⊆ realized B := by
      rintro _ ⟨v, rfl⟩; refine ⟨g ∘ v, SetLike.ext fun σ ↦ ?_⟩
      obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
      rw [@Theory.CompleteType.formula_mem_typeOf L T (Fin n) ℕ A.1 A.nonempty A.is_model v ψ,
        @Theory.CompleteType.formula_mem_typeOf L T (Fin n) ℕ B.1 B.nonempty B.is_model
          (g ∘ v) ψ]
      exact @ElementaryEmbedding.map_formula L ℕ ℕ A.1 B.1
        (@Language.Equiv.toElementaryEmbedding L ℕ ℕ A.1 B.1 g) (Fin n) ψ v
    rintro S₁ S₂ ⟨e⟩
    exact Subset.antisymm (hsub e) (hsub (@Language.Equiv.symm L ℕ ℕ S₁.1 S₂.1 e))
  let realizedQ : CarrierModelClasses T ℕ → Set (T.CompleteType (Fin n)) :=
    Quotient.lift realized (fun _ _ h ↦ hreal_iso h)
  have hcov : ∀ p : T.CompleteType (Fin n), ∃ q, p ∈ realizedQ q := fun p ↦ by
    obtain ⟨N, v, rfl⟩ := T.exists_modelType_is_realized_in p
    have _ : Infinite N := (hT.models_elementarily_equivalent M₀ N).infinite
    have _ : Countable (Set.range v) := (Set.countable_range v).to_subtype
    have hL : Cardinal.lift.{0, max u v} L.card ≤
        Cardinal.lift.{max u v, 0} (ℵ₀ : Cardinal.{0}) := by
      simp only [Cardinal.lift_uzero, Cardinal.lift_aleph0]; exact Cardinal.mk_le_aleph0
    obtain ⟨E, hvE, hEcard⟩ := exists_elementarySubstructure_card_eq L (Set.range v)
      (ℵ₀ : Cardinal.{0}) le_rfl (by simp) hL (by simp)
    rw [← Cardinal.mk_nat] at hEcard; obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp hEcard
    let _ : L.Structure ℕ := e.inducedStructure; let eiso : E ≃[L] ℕ := e.inducedStructureEquiv
    have _ : ℕ ⊨ T := eiso.toElementaryEmbedding.theory_model_iff T |>.mp
      ((E.subtype.theory_model_iff T).mpr N.is_model)
    let vE : Fin n → E := fun i ↦ ⟨v i, hvE ⟨i, rfl⟩⟩
    refine ⟨CarrierModelClasses.mk ⟨inferInstance, inferInstance, inferInstance⟩,
      ⟨e ∘ vE, SetLike.ext fun σ ↦ ?_⟩⟩
    obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
    rw [Theory.CompleteType.formula_mem_typeOf, Theory.CompleteType.formula_mem_typeOf]
    exact (eiso.toElementaryEmbedding.map_formula ψ vE).trans
      (E.subtype.map_formula ψ vE).symm
  have hsurj :
      Function.Surjective (fun x : Σ q : CarrierModelClasses T ℕ, realizedQ q ↦ x.2.1) :=
    fun p ↦ let ⟨q, hq⟩ := hcov p; ⟨⟨q, ⟨p, hq⟩⟩, rfl⟩
  have hq_le : ∀ q, #(realizedQ q) ≤ (ℵ₀ : Cardinal.{max u v}) := fun q ↦ by
    induction q using Quotient.inductionOn with
    | h S =>
      have _ : Countable (realized S) :=
        (Set.countable_range
          (@Theory.typeOf L T (Fin n) ℕ S.1 S.nonempty S.is_model)).to_subtype
      change #(realized S) ≤ ℵ₀; exact Cardinal.mk_le_aleph0
  have hmul : (𝔠 : Cardinal.{max u v}) ≤ isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) * ℵ₀ :=
    calc (𝔠 : Cardinal.{max u v}) ≤ #(T.CompleteType (Fin n)) := hcont
      _ ≤ #(Σ q, realizedQ q) := Cardinal.mk_le_of_surjective hsurj
      _ = Cardinal.sum (fun q ↦ #(realizedQ q)) := Cardinal.mk_sigma _
      _ ≤ Cardinal.sum (fun _ : CarrierModelClasses T ℕ ↦ (ℵ₀ : Cardinal.{max u v})) :=
          Cardinal.sum_le_sum _ _ hq_le
      _ = isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) * ℵ₀ := by
          simp [card_carrierModelClasses_eq_isomorphismSpectrum T Cardinal.mk_nat]
  have hmul_lt : isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) * ℵ₀ < 𝔠 := by
    rcases le_or_gt ℵ₀ (isomorphismSpectrum T (ℵ₀ : Cardinal.{0})) with hinf | hfin
    · rwa [Cardinal.mul_eq_max hinf le_rfl, max_eq_left hinf]
    · exact ((mul_le_mul' hfin.le le_rfl).trans (Cardinal.mul_eq_self le_rfl).le).trans_lt
        Cardinal.aleph0_lt_continuum
  exact hmul_lt.not_ge hmul

private abbrev redStr {L : Language.{u, v}} (n : ℕ) (S : L[[Fin n]].Structure ℕ) :
    L.Structure ℕ :=
  @LHom.reduct L L[[Fin n]] (L.lhomWithConstants (Fin n)) ℕ S

private lemma reduct_inducedStructure_eq_of_equiv {L : Language.{u, v}} {n : ℕ}
    (S : L[[Fin n]].Structure ℕ) (S₀ : L.Structure ℕ)
    (e : @Language.Equiv L ℕ ℕ (redStr n S) S₀) :
    redStr n (@_root_.Equiv.inducedStructure L[[Fin n]] ℕ ℕ S
      (@Language.Equiv.toEquiv L ℕ ℕ (redStr n S) S₀ e)) = S₀ := by
  let g : ℕ ≃ ℕ := @Language.Equiv.toEquiv L ℕ ℕ (redStr n S) S₀ e
  apply Structure.ext
  · funext m f xs
    exact (@Language.Equiv.map_fun' L ℕ ℕ (redStr n S) S₀ e m f (g.symm ∘ xs)).trans
      (congrArg (S₀.funMap f) (funext fun i ↦ g.apply_symm_apply (xs i)))
  · funext m R xs; apply propext
    exact (@Language.Equiv.map_rel' L ℕ ℕ (redStr n S) S₀ e m R (g.symm ∘ xs)).symm.trans
      (iff_of_eq (congrArg (S₀.RelMap R) (funext fun i ↦ g.apply_symm_apply (xs i))))

private lemma eq_of_reduct_eq_and_constants_eq {L : Language.{u, v}} {n : ℕ}
    {S₁ S₂ : L[[Fin n]].Structure ℕ} (hred : redStr n S₁ = redStr n S₂)
    (hcon : ∀ i : Fin n, @Structure.funMap L[[Fin n]] ℕ S₁ 0 (Sum.inr i) Fin.elim0 =
      @Structure.funMap L[[Fin n]] ℕ S₂ 0 (Sum.inr i) Fin.elim0) : S₁ = S₂ := by
  apply Structure.ext
  · funext m f xs; cases f with
    | inl f₀ => change (redStr n S₁).funMap f₀ xs = (redStr n S₂).funMap f₀ xs; rw [hred]
    | inr c => cases m with
      | zero => rw [Subsingleton.elim xs Fin.elim0]; exact hcon c
      | succ _ => exact PEmpty.elim c
  · funext m R xs; cases R with
    | inl R₀ => change (redStr n S₁).RelMap R₀ xs = (redStr n S₂).RelMap R₀ xs; rw [hred]
    | inr r => exact isEmptyElim r

private lemma isomorphismSpectrum_withConstants_fin_aleph0_le_mul_aleph0 {L : Language.{u, v}}
    {n : ℕ} {T : L.Theory} {T' : L[[Fin n]].Theory}
    (hsub : (L.lhomWithConstants (Fin n)).onTheory T ⊆ T') :
    isomorphismSpectrum T' (ℵ₀ : Cardinal.{0}) ≤
      isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) * ℵ₀ := by
  let redMod (S : CarrierModel T' ℕ) : CarrierModel T ℕ :=
    ⟨redStr n S.1, S.nonempty,
      (@LHom.onTheory_model L L[[Fin n]] ℕ (redStr n S.1) S.1
        (L.lhomWithConstants (Fin n))
        (@LHom.isExpansionOn_reduct L L[[Fin n]] (L.lhomWithConstants (Fin n)) ℕ S.1) T).mp
        (let _ := S.1; let _ := S.is_model; Theory.Model.mono inferInstance hsub)⟩
  let proj : CarrierModelClasses T' ℕ → CarrierModelClasses T ℕ :=
    Quotient.map (sa := carrierModelIsoSetoid T' ℕ) (sb := carrierModelIsoSetoid T ℕ) redMod
      fun S₁ S₂ ⟨e⟩ ↦ ⟨@Language.Equiv.mk L ℕ ℕ (redStr n S₁.1) (redStr n S₂.1)
        (@Language.Equiv.toEquiv L[[Fin n]] ℕ ℕ S₁.1 S₂.1 e)
        (@fun r f xs ↦ @Language.Equiv.map_fun' L[[Fin n]] ℕ ℕ S₁.1 S₂.1 e r (.inl f) xs)
        (@fun r R xs ↦ @Language.Equiv.map_rel' L[[Fin n]] ℕ ℕ S₁.1 S₂.1 e r (.inl R) xs)⟩
  have hfiber : ∀ q₀ : CarrierModelClasses T ℕ,
      #{q : CarrierModelClasses T' ℕ // proj q = q₀} ≤ (ℵ₀ : Cardinal.{max u v}) := by
    intro q₀; let S₀ : CarrierModel T ℕ := Quotient.out q₀
    have hrep : ∀ q : {q : CarrierModelClasses T' ℕ // proj q = q₀},
        ∃ S' : CarrierModel T' ℕ, CarrierModelClasses.mk S' = q.1 ∧
          redStr n S'.1 = S₀.1 := by
      intro ⟨q, hq⟩; let S : CarrierModel T' ℕ := Quotient.out q
      obtain ⟨e⟩ := CarrierModelClasses.mk_eq_mk_iff.mp
        ((congrArg proj (Quotient.out_eq q)).trans (hq.trans (Quotient.out_eq q₀).symm))
      let g : ℕ ≃ ℕ := @Language.Equiv.toEquiv L ℕ ℕ (redMod S).1 S₀.1 e
      let S' : CarrierModel T' ℕ := carrierModelEquivOfEquiv T' g S
      have heS : @Language.Equiv L[[Fin n]] ℕ ℕ S'.1 S.1 :=
        @Language.Equiv.symm L[[Fin n]] ℕ ℕ S.1 S'.1
          (@_root_.Equiv.inducedStructureEquiv L[[Fin n]] ℕ ℕ S.1 g)
      exact ⟨S', (CarrierModelClasses.mk_eq_mk_iff.mpr ⟨heS⟩).trans (Quotient.out_eq q),
        reduct_inducedStructure_eq_of_equiv S.1 S₀.1 e⟩
    choose S' hS'_mk hS'_red using hrep
    have hinj : Function.Injective (fun (q : {q : CarrierModelClasses T' ℕ // proj q = q₀})
        (a : Fin n) ↦ @Structure.funMap L[[Fin n]] ℕ (S' q).1 0 (Sum.inr a) Fin.elim0) :=
      fun q₁ q₂ hcv ↦ Subtype.ext <| by
        rw [← hS'_mk q₁, ← hS'_mk q₂]
        exact congrArg CarrierModelClasses.mk (CarrierModel.ext
          (eq_of_reduct_eq_and_constants_eq ((hS'_red q₁).trans (hS'_red q₂).symm)
            (fun a ↦ congrFun hcv a)))
    have _ := hinj.countable; exact Cardinal.mk_le_aleph0
  rw [← card_carrierModelClasses_eq_isomorphismSpectrum T' Cardinal.mk_nat,
    ← card_carrierModelClasses_eq_isomorphismSpectrum T Cardinal.mk_nat,
    Cardinal.mk_congr (_root_.Equiv.sigmaFiberEquiv proj).symm, Cardinal.mk_sigma]
  exact (Cardinal.sum_le_sum _ _ hfiber).trans_eq (by simp)

private lemma isLambdaSaturated_withConstants_aleph0 {L : Language.{u, v}} {k : ℕ}
    {M : Type w} [L.Structure M] [L[[Fin k]].Structure M]
    [(L.lhomWithConstants (Fin k)).IsExpansionOn M] (hsat : L.IsLambdaSaturated M ℵ₀) :
    L[[Fin k]].IsLambdaSaturated M ℵ₀ := by
  rw [isLambdaSaturated_iff_forall_directed_one_type]
  intro I hI a p htop hinf hsat_fin; have _ : Finite I := Cardinal.lt_aleph0_iff_finite.mp hI
  let c : Fin k → M := fun i ↦ (L.con i : M)
  let assoc : Fin k ⊕ (I ⊕ Unit) ≃ (Fin k ⊕ I) ⊕ Unit :=
    (_root_.Equiv.sumAssoc (Fin k) I Unit).symm
  let trans (φ : L[[Fin k]].Formula (I ⊕ Unit)) : L.Formula ((Fin k ⊕ I) ⊕ Unit) :=
    Formula.relabel assoc (BoundedFormula.constantsVarsEquiv φ)
  have hreal (φ : L[[Fin k]].Formula (I ⊕ Unit)) (m : M) :
      (trans φ).Realize (Sum.elim (Sum.elim c a) (fun _ : Unit ↦ m)) ↔
        φ.Realize (Sum.elim a (fun _ : Unit ↦ m)) := by
    have hcomp : Sum.elim (Sum.elim c a) (fun _ : Unit ↦ m) ∘ assoc =
        Sum.elim c (Sum.elim a (fun _ : Unit ↦ m)) := by ext (_ | _ | _) <;> rfl
    rw [Formula.realize_relabel, hcomp]; exact BoundedFormula.realize_constantsVarsEquiv
  obtain ⟨m, hm⟩ := (isLambdaSaturated_iff_forall_directed_one_type.mp hsat)
    (Cardinal.lt_aleph0_of_finite _) (Sum.elim c a) (trans '' p) ⟨⊤, htop, rfl⟩
    (by rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩; exact ⟨φ ⊓ ψ, hinf φ hφ ψ hψ, rfl⟩)
    (by
      rintro _ ⟨φ, hφ, rfl⟩
      obtain ⟨m, hm⟩ := hsat_fin φ hφ; exact ⟨m, (hreal φ m).mpr hm⟩)
  exact ⟨m, fun φ hφ ↦ (hreal φ m).mp (hm _ ⟨φ, hφ, rfl⟩)⟩

private def inducedIso {L : Language.{u, v}} {A V : Type*} (sA : L.Structure A) (g : A ≃ V) :
    @Language.Equiv L A V sA (@_root_.Equiv.inducedStructure L A V sA g) :=
  let _ := sA; g.inducedStructureEquiv

private lemma carrierModelClasses_mk_ne_of_isEmpty {L : Language.{u, v}} {T : L.Theory}
    {V M₁ M₂ : Type*} [s₁ : L.Structure M₁] [h₁ : Nonempty M₁] [hm₁ : M₁ ⊨ T]
    [s₂ : L.Structure M₂] [h₂ : Nonempty M₂] [hm₂ : M₂ ⊨ T]
    (g₁ : M₁ ≃ V) (g₂ : M₂ ≃ V) (hne : IsEmpty (M₁ ≃[L] M₂)) :
    CarrierModelClasses.mk (carrierModelEquivOfEquiv T g₁ ⟨s₁, h₁, hm₁⟩) ≠
      CarrierModelClasses.mk (carrierModelEquivOfEquiv T g₂ ⟨s₂, h₂, hm₂⟩) := by
  intro heq; obtain ⟨e⟩ := CarrierModelClasses.mk_eq_mk_iff.mp heq
  let sV₁ := (carrierModelEquivOfEquiv T g₁ ⟨s₁, h₁, hm₁⟩).1
  let sV₂ := (carrierModelEquivOfEquiv T g₂ ⟨s₂, h₂, hm₂⟩).1
  exact hne.false
    (langEquivComp s₁ sV₂ s₂ (@Language.Equiv.symm L M₂ V s₂ sV₂ (inducedIso s₂ g₂))
      (langEquivComp s₁ sV₁ sV₂ e (inducedIso s₁ g₁)))

private lemma carrierModelClasses_mk_eq_of_equiv {L : Language.{u, v}} {T : L.Theory}
    {V M : Type*} [sM : L.Structure M] [hM : Nonempty M] [hmM : M ⊨ T]
    (S : CarrierModel T V) (g : M ≃ V) (e : @Language.Equiv L V M S.1 sM) :
    CarrierModelClasses.mk (carrierModelEquivOfEquiv T g ⟨sM, hM, hmM⟩) =
      CarrierModelClasses.mk S :=
  let sV := (carrierModelEquivOfEquiv T g ⟨sM, hM, hmM⟩).1
  CarrierModelClasses.mk_eq_mk_iff.mpr ⟨langEquivComp sV sM S.1
    (@Language.Equiv.symm L V M S.1 sM e)
    (@Language.Equiv.symm L M V sM sV (inducedIso sM g))⟩

private lemma isEmpty_equiv_of_omits_realizes {L : Language.{u, v}} {T : L.Theory}
    (hT : T.IsComplete) {M N : Type*} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T]
    (hMatom : ∀ (n : ℕ) (a : Fin n → M), ∃ φ : L.BoundedFormula Empty n,
      φ.Realize Empty.elim a ∧
      ∀ ψ : L.BoundedFormula Empty n, ψ.Realize Empty.elim a → M ⊨ (φ.imp ψ).alls)
    {n : ℕ} {p : T.CompleteType (Fin n)}
    (hp : ¬ PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated p)
    {b : Fin n → N} (hb : T.typeOf b = p) : IsEmpty (M ≃[L] N) :=
  ⟨fun e ↦ omits_nonIsolated_of_isAtomicStructure hT hMatom hp (e.symm ∘ b)
    (((elementarilyEquivalentOnTuples_fin_iff_typeOf_eq _ _).mp
      (ElementarilyEquivalentOnTuples.of_elementaryEmbedding
        e.symm.toElementaryEmbedding b)).trans hb)⟩

/-- **Vaught's Never Two Theorem**: for any complete first-order theory `T` over a language `L`
with countably many symbols (`[Countable L.Symbols]`) and any universe `w`, the number of
isomorphism classes of models of cardinality `ℵ₀` is never `2`:
`isomorphismSpectrum T (ℵ₀ : Cardinal.{w}) ≠ 2`. -/
theorem vaughtNeverTwoTheorem_completeCountableTheory {L : Language.{u, v}}
    [Countable L.Symbols] {T : L.Theory} (hT : T.IsComplete) :
    isomorphismSpectrum T (ℵ₀ : Cardinal.{w}) ≠ 2 := by
  suffices h0 : isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) ≠ 2 by
    intro hw; apply h0
    have hl := lift_isomorphismSpectrum.{u, v, 0, w} T (ℵ₀ : Cardinal.{0})
    rw [Cardinal.lift_aleph0, hw, show (2 : Cardinal.{max u v w}) =
      Cardinal.lift.{max u v w} (2 : Cardinal.{max u v}) by simp] at hl
    exact Cardinal.lift_inj.mp hl.symm
  intro h2
  have hpos : 0 < isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) := by rw [h2]; norm_num
  have hlt : isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) < 𝔠 :=
    h2 ▸ (by norm_num : (2 : Cardinal) < ℵ₀).trans Cardinal.aleph0_lt_continuum
  have hsmall := isSmall_of_isomorphismSpectrum_aleph0_lt_continuum hT hpos hlt
  have hncat : ¬ (ℵ₀ : Cardinal.{0}).Categorical T := by
    rw [PaperLib.Cardinal.categorical_iff_isomorphismSpectrum_le_one, h2]; norm_num
  obtain ⟨n, p, hp⟩ := exists_nonIsolated_of_not_categorical_aleph0 hT hncat
  obtain ⟨M₀, sM₀, hM₀prime⟩ :=
    (smallTheory_countableTypeSpaces_hasPrimeModel.{u, v, 0} hT hsmall).2
  obtain ⟨hM₀ne, hM₀T, hM₀cnt, hM₀atom⟩ :=
    ((countablePrimeModel_iff_atomic_isolatedDense.{u, v, 0, 0} hT).1 M₀).mp hM₀prime
  obtain ⟨M₁, sM₁, hM₁cnt, hM₁ne, hM₁T, hM₁sat⟩ :=
    exists_countable_isLambdaSaturated_aleph0_of_isSmall.{u, v, 0} hT hsmall
  obtain ⟨M_inf, _, _, _, hMinfcard⟩ :=
    isomorphismSpectrum_pos_iff_exists_structure.mp hpos
  have _ : Infinite M_inf := Cardinal.infinite_iff.mpr (by rw [hMinfcard])
  have _ : Infinite M₀ := (hT.models_elementarily_equivalent M_inf M₀).infinite
  have _ : Infinite M₁ := (hT.models_elementarily_equivalent M_inf M₁).infinite
  obtain ⟨b, hb⟩ := isLambdaSaturated_aleph0_realizes_all_types hT hM₁sat n p
  let _ : (constantsOn (Fin n)).Structure M₁ := constantsOn.structure b
  let L' : Language.{u, v} := L[[Fin n]]; let T' : L'.Theory := L'.completeTheory M₁
  have hT' : T'.IsComplete := completeTheory.isComplete L' M₁
  have hsub : (L.lhomWithConstants (Fin n)).onTheory T ⊆ T' := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact (LHom.realize_onSentence M₁ (L.lhomWithConstants (Fin n)) σ).mpr
      (Theory.realize_sentence_of_mem T hσ)
  have hT'_pos : 0 < isomorphismSpectrum T' (ℵ₀ : Cardinal.{0}) :=
    isomorphismSpectrum_pos_iff_exists_structure.mpr
      ⟨M₁, inferInstance, inferInstance, hM₁ne, Cardinal.mk_eq_aleph0 M₁⟩
  have hT'_lt : isomorphismSpectrum T' (ℵ₀ : Cardinal.{0}) < 𝔠 :=
    (isomorphismSpectrum_withConstants_fin_aleph0_le_mul_aleph0 hsub).trans_lt <| by
      rw [h2]; exact ((mul_le_mul' (by norm_num) le_rfl).trans
        Cardinal.aleph0_mul_aleph0.le).trans_lt Cardinal.aleph0_lt_continuum
  have _ : Countable L'.Symbols := countable_symbols_withConstants (L := L) (α := Fin n)
  have hT'_small := isSmall_of_isomorphismSpectrum_aleph0_lt_continuum hT' hT'_pos hT'_lt
  obtain ⟨M₂, sM₂', hM₂prime⟩ :=
    (smallTheory_countableTypeSpaces_hasPrimeModel.{u, v, 0} hT' hT'_small).2
  obtain ⟨hM₂ne, hM₂T', hM₂cnt, hM₂atom⟩ :=
    ((countablePrimeModel_iff_atomic_isolatedDense.{u, v, 0, 0} hT').1 M₂).mp hM₂prime
  let sM₂ : L.Structure M₂ := (L.lhomWithConstants (Fin n)).reduct M₂
  have hExp₂ := (L.lhomWithConstants (Fin n)).isExpansionOn_reduct M₂
  have hM₂T : @Theory.Model L M₂ sM₂ T :=
    (@LHom.onTheory_model L L' M₂ sM₂ sM₂' (L.lhomWithConstants (Fin n)) inferInstance T).mp
      (Theory.Model.mono hM₂T' hsub)
  have _ : Infinite M₂ := by
    let _ := sM₂; exact (hT.models_elementarily_equivalent M_inf M₂).infinite
  let b₂ : Fin n → M₂ := fun i ↦ @Structure.funMap L' M₂ sM₂' 0 (Sum.inr i) Fin.elim0
  have hb₂ : @Theory.typeOf L T (Fin n) M₂ sM₂ hM₂ne hM₂T b₂ = p := by
    rw [← hb]; refine SetLike.ext fun σ ↦ ?_
    obtain ⟨φ, rfl⟩ := Formula.equivSentence.surjective σ
    rw [@Theory.CompleteType.formula_mem_typeOf L T (Fin n) M₂ sM₂ hM₂ne hM₂T b₂ φ,
      Theory.CompleteType.formula_mem_typeOf]
    let θ : L'.Sentence := @Formula.equivSentence L (Fin n) φ
    have hM₂θ : M₂ ⊨ θ ↔ @Formula.Realize L M₂ sM₂ (Fin n) φ b₂ := by
      let _ := sM₂; let _ := sM₂'; let _ := hExp₂
      exact (Formula.realize_equivSentence (L := L) (M := M₂) (φ := φ)).trans Iff.rfl
    have hM₁θ : M₁ ⊨ θ ↔ Formula.Realize φ b :=
      (Formula.realize_equivSentence (L := L) (M := M₁) (φ := φ)).trans Iff.rfl
    exact hM₂θ.symm.trans
      (((hT'.models_elementarily_equivalent M₂ M₁).realize_sentence θ).trans hM₁θ)
  have hne01 : IsEmpty (M₀ ≃[L] M₁) := isEmpty_equiv_of_omits_realizes hT hM₀atom hp hb
  have hne02 : IsEmpty (@Language.Equiv L M₀ M₂ sM₀ sM₂) :=
    @isEmpty_equiv_of_omits_realizes L T hT M₀ M₂ sM₀ sM₂ hM₀ne hM₂ne hM₀T hM₂T
      hM₀atom n p hp b₂ hb₂
  have hne12 : IsEmpty (@Language.Equiv L M₂ M₁ sM₂ sM₁) := ⟨fun e ↦ by
    let sM₁' : L'.Structure M₁ :=
      @withConstantsStructure L M₁ _ (Fin n) (constantsOn.structure (e ∘ b₂))
    have hExp₁ : @LHom.IsExpansionOn L L' (L.lhomWithConstants (Fin n)) M₁ _ sM₁' :=
      inferInstance
    let e' : @Language.Equiv L' M₂ M₁ sM₂' sM₁' :=
      { toEquiv := @Language.Equiv.toEquiv L M₂ M₁ sM₂ _ e
        map_fun' := @fun r f xs ↦ match f with
          | .inl f₀ => @Language.Equiv.map_fun' L M₂ M₁ sM₂ _ e r f₀ xs
          | .inr i => match r with
            | 0 => by rw [Subsingleton.elim xs Fin.elim0,
              Subsingleton.elim (e.toFun ∘ Fin.elim0) Fin.elim0]; rfl
            | _ + 1 => PEmpty.elim i
        map_rel' := @fun r R xs ↦ match R with
          | .inl R₀ => @Language.Equiv.map_rel' L M₂ M₁ sM₂ _ e r R₀ xs
          | .inr r₀ => isEmptyElim r₀ }
    have hM₁_T' := @StrongHomClass.theory_model L' M₂ M₁ sM₂' sM₁' T' _ _ _ e' hM₂T'
    have hM₁_sat' := @isLambdaSaturated_withConstants_aleph0 L n M₁ _ sM₁' hExp₁ hM₁sat
    have hT'_fin (m : ℕ) : Finite (T'.CompleteType (Fin m)) :=
      finite_completeType_of_forall_isIsolated fun q ↦ by
        obtain ⟨c, hc⟩ := @isLambdaSaturated_aleph0_realizes_all_types L' T' hT' M₁ sM₁'
          hM₁ne hM₁_T' hM₁_sat' m q
        let _ : L'.Structure M₁ := sM₁'
        let _ : L'.Structure M₂ := sM₂'
        have htp : T'.typeOf (e'.symm ∘ c) = q :=
          ((elementarilyEquivalentOnTuples_fin_iff_typeOf_eq _ _).mp
            (ElementarilyEquivalentOnTuples.of_elementaryEmbedding
              e'.symm.toElementaryEmbedding c)).trans hc
        rw [← htp]
        exact (forall_typeOf_isIsolated_iff_atomic hT' (M := M₂)).mpr hM₂atom m (e'.symm ∘ c)
    have hT_fin (m : ℕ) : Finite (T.CompleteType (Fin m)) := by
      have _ := hT'_fin m
      choose w hw using isLambdaSaturated_aleph0_realizes_all_types hT hM₁sat m
      refine Finite.of_injective
        (fun q₀ ↦ @Theory.typeOf L' T' (Fin m) M₁ sM₁' hM₁ne hM₁_T' (w q₀))
        fun q₁ q₂ hq ↦ ?_
      rw [← hw q₁, ← hw q₂]; refine SetLike.ext fun σ ↦ ?_
      obtain ⟨φ, rfl⟩ := Formula.equivSentence.surjective σ
      rw [Theory.CompleteType.formula_mem_typeOf, Theory.CompleteType.formula_mem_typeOf]
      let _ : L'.Structure M₁ := sM₁'
      have h1 := (L.lhomWithConstants (Fin n)).realize_onFormula (M := M₁) φ (v := w q₁)
      have h2 := (L.lhomWithConstants (Fin n)).realize_onFormula (M := M₁) φ (v := w q₂)
      have hmem := iff_of_eq (congrArg
        (@Formula.equivSentence L' (Fin m) ((L.lhomWithConstants (Fin n)).onFormula φ) ∈ ·)
        hq)
      rw [@Theory.CompleteType.formula_mem_typeOf L' T' (Fin m) M₁ sM₁' hM₁ne hM₁_T',
        @Theory.CompleteType.formula_mem_typeOf L' T' (Fin m) M₁ sM₁' hM₁ne hM₁_T'] at hmem
      exact h1.symm.trans (hmem.trans h2)
    exact hncat (categorical_aleph0_of_forall_finite_completeType hT hT_fin)⟩
  let V := (ℵ₀ : Cardinal.{0}).out
  obtain ⟨g0⟩ :=
    Cardinal.eq.mp (show #M₀ = #V by rw [Cardinal.mk_eq_aleph0 M₀, Cardinal.mk_out])
  obtain ⟨g1⟩ :=
    Cardinal.eq.mp (show #M₁ = #V by rw [Cardinal.mk_eq_aleph0 M₁, Cardinal.mk_out])
  obtain ⟨g2⟩ :=
    Cardinal.eq.mp (show #M₂ = #V by rw [Cardinal.mk_eq_aleph0 M₂, Cardinal.mk_out])
  let c0 := CarrierModelClasses.mk (carrierModelEquivOfEquiv T g0 ⟨sM₀, hM₀ne, hM₀T⟩)
  let c1 := CarrierModelClasses.mk (carrierModelEquivOfEquiv T g1 ⟨sM₁, hM₁ne, hM₁T⟩)
  let c2 := CarrierModelClasses.mk (carrierModelEquivOfEquiv T g2 ⟨sM₂, hM₂ne, hM₂T⟩)
  have hc01 : c0 ≠ c1 := carrierModelClasses_mk_ne_of_isEmpty g0 g1 hne01
  have hc02 : c0 ≠ c2 := carrierModelClasses_mk_ne_of_isEmpty g0 g2 hne02
  have hc12 : c1 ≠ c2 := (carrierModelClasses_mk_ne_of_isEmpty g2 g1 hne12).symm
  have hf3 : Function.Injective ![c0, c1, c2] :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  have h3_le : (3 : Cardinal.{max u v}) ≤ isomorphismSpectrum T (ℵ₀ : Cardinal.{0}) := by
    rw [isomorphismSpectrum_def]; change (3 : Cardinal.{max u v}) ≤ #(CarrierModelClasses T V)
    have h := Cardinal.lift_mk_le_lift_mk_of_injective hf3
    rw [Cardinal.mk_fin, Cardinal.lift_uzero] at h; simpa using h
  rw [h2] at h3_le; norm_num at h3_le

end VaughtNeverTwo

/-! ### 2. Ehrenfeucht's Complete Small Theory with Three Countable Models -/

section EhrenfeuchtWitness

/-- The countable language `Language.strictOrder[[ℕ]]` of strict orders with countably many
named constants. -/
@[reducible, expose]
def ehrenfeuchtLanguage : Language.{0, 0} := Language.strictOrder[[ℕ]]

/-- Definitional unfolding of `ehrenfeuchtLanguage`. -/
theorem ehrenfeuchtLanguage_def : ehrenfeuchtLanguage = Language.strictOrder[[ℕ]] := rfl

/-- The sentence asserting `c n < c (n + 1)` in `ehrenfeuchtLanguage`. -/
@[expose]
def ehrenfeuchtChainSentence (n : ℕ) : ehrenfeuchtLanguage.Sentence :=
  Relations.boundedFormula₂ (Sum.inl (ltSymb : Language.strictOrder.Relations 2))
    (Constants.term (Language.strictOrder.con n))
    (Constants.term (Language.strictOrder.con (n + 1)))

/-- Definitional unfolding of `ehrenfeuchtChainSentence`. -/
theorem ehrenfeuchtChainSentence_def (n : ℕ) :
    ehrenfeuchtChainSentence n =
      Relations.boundedFormula₂ (Sum.inl (ltSymb : Language.strictOrder.Relations 2))
        (Constants.term (Language.strictOrder.con n))
        (Constants.term (Language.strictOrder.con (n + 1))) := rfl

/-- **Ehrenfeucht's Theory**: the theory of strict dense linear orders without endpoints in
`ehrenfeuchtLanguage` augmented with an increasing chain of constants `c 0 < c 1 < c 2 < ...`. -/
@[expose]
def ehrenfeuchtTheory : ehrenfeuchtLanguage.Theory :=
  (Language.strictOrder.lhomWithConstants ℕ).onTheory (strictDLO Language.strictOrder) ∪
    Set.range ehrenfeuchtChainSentence

/-- Definitional unfolding of `ehrenfeuchtTheory`. -/
theorem ehrenfeuchtTheory_def :
    ehrenfeuchtTheory =
      (Language.strictOrder.lhomWithConstants ℕ).onTheory (strictDLO Language.strictOrder) ∪
        Set.range ehrenfeuchtChainSentence := rfl

/-- Semantic characterization of `ehrenfeuchtChainSentence n` in an
`ehrenfeuchtLanguage`-structure. -/
@[simp]
theorem realize_ehrenfeuchtChainSentence_iff {M : Type w} [ehrenfeuchtLanguage.Structure M]
    (n : ℕ) :
    M ⊨ ehrenfeuchtChainSentence n ↔
      Structure.RelMap (L := ehrenfeuchtLanguage)
        (Sum.inl (ltSymb : Language.strictOrder.Relations 2))
        ![(Language.strictOrder.con n : M), (Language.strictOrder.con (n + 1) : M)] := by
  rw [ehrenfeuchtChainSentence_def, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_rel₂ (L := ehrenfeuchtLanguage) (M := M)
      (R := (Sum.inl (ltSymb : Language.strictOrder.Relations 2) :
        ehrenfeuchtLanguage.Relations 2))]
  simp only [Term.realize_constants]

/-- Membership characterization for `ehrenfeuchtTheory`. -/
theorem mem_ehrenfeuchtTheory_iff (σ : ehrenfeuchtLanguage.Sentence) :
    σ ∈ ehrenfeuchtTheory ↔
      (∃ τ ∈ strictDLO Language.strictOrder,
        (Language.strictOrder.lhomWithConstants ℕ).onSentence τ = σ) ∨
        ∃ n : ℕ, ehrenfeuchtChainSentence n = σ := by
  rw [ehrenfeuchtTheory_def, Set.mem_union, LHom.mem_onTheory, Set.mem_range]

private lemma countable_symbols_ehrenfeuchtLanguage :
    Countable ehrenfeuchtLanguage.Symbols := by
  have _ : Countable Language.strictOrder.Symbols := inferInstance
  exact countable_symbols_withConstants (L := Language.strictOrder) (α := ℕ)

private def ehConst (M : Type w) [s : ehrenfeuchtLanguage.Structure M] (n : ℕ) : M :=
  @Structure.funMap ehrenfeuchtLanguage M s 0 (Sum.inr n) Fin.elim0

@[instance_reducible]
private def ehrenfeuchtStructure {M : Type w} [LT M] (c : ℕ → M) :
    ehrenfeuchtLanguage.Structure M :=
  @withConstantsStructure Language.strictOrder M
    (strictOrderStructure M) ℕ (constantsOn.structure c)

private def EhLT (M : Type*) [LT M] (s : ehrenfeuchtLanguage.Structure M) : Prop :=
  ∀ x y : M, @Structure.RelMap ehrenfeuchtLanguage M s 2
    (.inl (ltSymb : Language.strictOrder.Relations 2)) ![x, y] ↔ x < y

private lemma ehLT_structure {P : Type*} [LT P] (c : ℕ → P) :
    EhLT P (ehrenfeuchtStructure c) :=
  fun _ _ ↦ Iff.rfl

private lemma model_ehrenfeuchtTheory_of_strictMono {M : Type w} [LinearOrder M]
    [DenselyOrdered M] [NoMaxOrder M] [NoMinOrder M] {c : ℕ → M} (hc : StrictMono c) :
    @Theory.Model ehrenfeuchtLanguage M (ehrenfeuchtStructure c) ehrenfeuchtTheory := by
  let _ := strictOrderStructure M; let _ := ehrenfeuchtStructure c
  rw [ehrenfeuchtTheory_def, Theory.model_union_iff]
  refine ⟨(LHom.onTheory_model _ _).mpr inferInstance, Theory.Model.mk <| by
    rintro _ ⟨n, rfl⟩
    rw [ehrenfeuchtChainSentence_def, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_rel₂ (L := ehrenfeuchtLanguage) (M := M)
        (R := (Sum.inl (ltSymb : Language.strictOrder.Relations 2) :
          ehrenfeuchtLanguage.Relations 2))]
    simp only [Term.realize_constants]
    exact (ehLT_structure c (c n) (c (n + 1))).mpr (hc (Nat.lt_succ_self n))⟩

private lemma ehrenfeucht_reduct_dlo (M : Type w) [s : ehrenfeuchtLanguage.Structure M]
    [hM : M ⊨ ehrenfeuchtTheory] :
    @Theory.Model Language.strictOrder M ((Language.strictOrder.lhomWithConstants ℕ).reduct M)
      (strictDLO Language.strictOrder) :=
  let r := (Language.strictOrder.lhomWithConstants ℕ).reduct M
  (@LHom.onTheory_model Language.strictOrder ehrenfeuchtLanguage M r s
    (Language.strictOrder.lhomWithConstants ℕ)
    (@LHom.isExpansionOn_reduct Language.strictOrder ehrenfeuchtLanguage
      (Language.strictOrder.lhomWithConstants ℕ) M s)
    (strictDLO Language.strictOrder)).mp (Theory.Model.mono hM Set.subset_union_left)

@[instance_reducible]
private noncomputable def linearOrderOfEhrenfeuchtModel (M : Type w)
    [ehrenfeuchtLanguage.Structure M] [M ⊨ ehrenfeuchtTheory] : LinearOrder M :=
  let r := (Language.strictOrder.lhomWithConstants ℕ).reduct M
  @linearOrderOfModelStrictLinearOrder Language.strictOrder _ M r
    (@model_strictLinearOrderTheory_of_strictDLO Language.strictOrder _ M r
      (ehrenfeucht_reduct_dlo M))

private lemma ehrenfeucht_model_dlo_and_chain {M : Type w}
    [s : ehrenfeuchtLanguage.Structure M] [M ⊨ ehrenfeuchtTheory] :
    let _ : LinearOrder M := linearOrderOfEhrenfeuchtModel M
    EhLT M s ∧ DenselyOrdered M ∧ NoMaxOrder M ∧ NoMinOrder M ∧ StrictMono (ehConst M) := by
  let _ : LinearOrder M := linearOrderOfEhrenfeuchtModel M
  let r := (Language.strictOrder.lhomWithConstants ℕ).reduct M
  have hstrict : @StrictOrderedStructure Language.strictOrder M _ _ r :=
    (@strictOrderedStructure_iff Language.strictOrder M _ _ r).mpr fun x ↦ by
      rw [show x = ![x 0, x 1] by ext i; fin_cases i <;> rfl]; rfl
  obtain ⟨_, hD, hMax, hMin⟩ :=
    (@model_strictDLO_iff Language.strictOrder _ M _ r hstrict).mp (ehrenfeucht_reduct_dlo M)
  have hlt : EhLT M s := fun x y ↦
    (@strictOrderedStructure_iff Language.strictOrder M _ _ r).mp hstrict ![x, y]
  refine ⟨hlt, hD, hMax, hMin, strictMono_nat_of_lt_succ fun n ↦ ?_⟩
  have hsat := Theory.realize_sentence_of_mem ehrenfeuchtTheory (Set.mem_union_right _ ⟨n, rfl⟩)
    (M := M)
  rw [ehrenfeuchtChainSentence_def, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_rel₂ (L := ehrenfeuchtLanguage) (M := M)
      (R := Sum.inl (ltSymb : Language.strictOrder.Relations 2))] at hsat
  simp only [Term.realize_constants] at hsat
  exact (hlt (ehConst M n) (ehConst M (n + 1))).mp hsat

private abbrev E₂Carrier : Type := { q : ℚ // q ≠ 0 }

private lemma E₂_dlo : DenselyOrdered E₂Carrier ∧ NoMaxOrder E₂Carrier ∧ NoMinOrder E₂Carrier :=
  ⟨⟨fun a b hab ↦ by
    by_cases hmid : (a.1 + b.1) / 2 = 0
    · have ha : a.1 < 0 := by linarith [show a.1 < b.1 from hab]
      exact ⟨⟨a.1 / 2, by linarith⟩, show a.1 < a.1 / 2 by linarith,
        show a.1 / 2 < b.1 by linarith⟩
    · exact ⟨⟨(a.1 + b.1) / 2, hmid⟩, show a.1 < (a.1 + b.1) / 2 by
        linarith [show a.1 < b.1 from hab], show (a.1 + b.1) / 2 < b.1 by
        linarith [show a.1 < b.1 from hab]⟩⟩,
   ⟨fun a ↦ ⟨⟨max 1 (a.1 + 1), ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))⟩,
     show a.1 < max 1 (a.1 + 1) from lt_of_lt_of_le (lt_add_one a.1) (le_max_right _ _)⟩⟩,
   ⟨fun a ↦
     ⟨⟨min (-1) (a.1 - 1), ne_of_lt (lt_of_le_of_lt (min_le_left _ _) (by norm_num))⟩,
      show min (-1) (a.1 - 1) < a.1 from lt_of_le_of_lt (min_le_right _ _) (sub_one_lt a.1)⟩⟩⟩

private def E₀C : ℕ → ℚ := fun n ↦ (n : ℚ)

private def E₁C : ℕ → ℚ := fun n ↦ -(1 / ((n : ℚ) + 1))

private def E₂C : ℕ → E₂Carrier := fun n ↦
  ⟨-(1 / ((n : ℚ) + 1)), neg_ne_zero.mpr (one_div_ne_zero (by positivity))⟩

private lemma E₀C_strictMono : StrictMono E₀C := Nat.strictMono_cast

private lemma E₁C_strictMono : StrictMono E₁C := strictMono_nat_of_lt_succ fun n ↦ by
  simp only [E₁C, neg_lt_neg_iff]
  exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)

private lemma E₂C_strictMono : StrictMono E₂C := fun _ _ h ↦ E₁C_strictMono h

private lemma E₀_models :
    @Theory.Model ehrenfeuchtLanguage ℚ (ehrenfeuchtStructure E₀C) ehrenfeuchtTheory :=
  model_ehrenfeuchtTheory_of_strictMono E₀C_strictMono

private lemma E₁_models :
    @Theory.Model ehrenfeuchtLanguage ℚ (ehrenfeuchtStructure E₁C) ehrenfeuchtTheory :=
  model_ehrenfeuchtTheory_of_strictMono E₁C_strictMono

private lemma E₂_models :
    @Theory.Model ehrenfeuchtLanguage E₂Carrier (ehrenfeuchtStructure E₂C) ehrenfeuchtTheory :=
  have ⟨_, _, _⟩ := E₂_dlo; model_ehrenfeuchtTheory_of_strictMono E₂C_strictMono

private lemma ehrenfeucht_realize_iff_nat (M : Type) [sM : ehrenfeuchtLanguage.Structure M]
    [M ⊨ ehrenfeuchtTheory] (σ : ehrenfeuchtLanguage.Sentence)
    {ψ : Language.strictOrder.BoundedFormula (ℕ ⊕ Empty) 0} (hψ_qf : ψ.IsQF)
    (hψ_iff : BoundedFormula.constantsVarsEquiv σ ⇔[strictDLO Language.strictOrder] ψ) :
    M ⊨ σ ↔ @Formula.Realize Language.strictOrder ℕ (strictOrderStructure ℕ) (ℕ ⊕ Empty) ψ
      (Sum.elim id Empty.elim) := by
  let _ : LinearOrder M := linearOrderOfEhrenfeuchtModel M
  let rM := (Language.strictOrder.lhomWithConstants ℕ).reduct M
  have hExpM := (Language.strictOrder.lhomWithConstants ℕ).isExpansionOn_reduct M
  obtain ⟨_, _, _, _, hcM⟩ := ehrenfeucht_model_dlo_and_chain (M := M)
  have hMDLO := ehrenfeucht_reduct_dlo M
  have hstrictM : @StrictOrderedStructure Language.strictOrder M _ _ rM :=
    (@strictOrderedStructure_iff Language.strictOrder M _ _ rM).mpr fun x ↦ by
      rw [show x = ![x 0, x 1] by ext i; fin_cases i <;> rfl]; rfl
  have _ : Nonempty M := ⟨ehConst M 0⟩
  have hM_qf : M ⊨ σ ↔ @Formula.Realize Language.strictOrder M rM (ℕ ⊕ Empty) ψ
      (Sum.elim (ehConst M) Empty.elim) := by
    let _ := rM; let _ := hMDLO
    have h1 := BoundedFormula.realize_constantsVarsEquiv (L := Language.strictOrder) (α := ℕ)
      (M := M) (φ := σ) (v := Empty.elim) (xs := Fin.elim0)
    have h2 := Theory.ModelsBoundedFormula.realize_boundedFormula hψ_iff M
      (v := Sum.elim (ehConst M) Empty.elim) (xs := Fin.elim0)
    rw [BoundedFormula.realize_iff] at h2
    rw [show (Sum.elim (fun a ↦ (Language.strictOrder.con a : M)) Empty.elim) =
        Sum.elim (ehConst M) Empty.elim from rfl] at h1
    change @Sentence.Realize ehrenfeuchtLanguage M sM σ ↔ _
    rw [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
      Subsingleton.elim (default : Fin 0 → M) Fin.elim0]
    exact h1.symm.trans h2
  let _ := strictOrderStructure ℕ
  let eM : ℕ ↪o M := OrderEmbedding.ofStrictMono (ehConst M) hcM
  have h1 := @BoundedFormula.IsQF.realize_strictOrder_iff_of_orderEmbedding ℕ M _ _
    (strictOrderStructure ℕ) _ rM hstrictM eM (ℕ ⊕ Empty) 0 ψ hψ_qf
    (Sum.elim id Empty.elim) Fin.elim0
  have hcmpM : eM ∘ Sum.elim id Empty.elim = Sum.elim (ehConst M) Empty.elim := by
    ext (_ | x); exacts [rfl, x.elim]
  rw [hcmpM, Subsingleton.elim (eM ∘ Fin.elim0) Fin.elim0] at h1; exact hM_qf.trans h1

/-- `ehrenfeuchtTheory` is complete. -/
theorem ehrenfeuchtTheory_isComplete : ehrenfeuchtTheory.IsComplete := by
  let _ := ehrenfeuchtStructure E₀C; have _ := E₀_models
  have hmod : ∀ (M : Type) [ehrenfeuchtLanguage.Structure M] [M ⊨ ehrenfeuchtTheory]
      (σ : ehrenfeuchtLanguage.Sentence), M ⊨ σ ↔ ℚ ⊨ σ := fun M _ _ σ ↦ by
    obtain ⟨ψ, hψ_qf, hψ_iff⟩ := strictDLO.hasQuantifierElimination.exists_isQF
      (BoundedFormula.constantsVarsEquiv σ)
    exact (ehrenfeucht_realize_iff_nat M σ hψ_qf hψ_iff).trans
      (ehrenfeucht_realize_iff_nat ℚ σ hψ_qf hψ_iff).symm
  refine ⟨⟨⟨ℚ⟩⟩, fun σ ↦ ?_⟩
  by_cases hσ : ℚ ⊨ σ
  · exact Or.inl (Theory.models_sentence_iff.mpr fun M ↦ (hmod M σ).mpr hσ)
  · exact Or.inr (Theory.models_sentence_iff.mpr fun M ↦
      Formula.realize_not.mpr fun h ↦ hσ ((hmod M σ).mp h))

private def orderIsoOfSetEq {α : Type*} [Preorder α] {P Q : α → Prop}
    (h : ∀ x, P x ↔ Q x) : { x : α // P x } ≃o { x : α // Q x } :=
  { toFun := fun x ↦ ⟨x.1, (h x.1).mp x.2⟩, invFun := fun x ↦ ⟨x.1, (h x.1).mpr x.2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

private lemma orderIso_glue_cut {M N : Type*} [LinearOrder M] [LinearOrder N]
    {S : Set M} {T : Set N} (hS : ∀ x ∈ S, ∀ y : M, y ≤ x → y ∈ S)
    (hT : ∀ u ∈ T, ∀ v : N, v ≤ u → v ∈ T) (e₁ : S ≃o T) (e₂ : ↥Sᶜ ≃o ↥Tᶜ) :
    ∃ e : M ≃o N, (∀ x (hx : x ∈ S), e x = (e₁ ⟨x, hx⟩).1) ∧
      (∀ x (hx : x ∉ S), e x = (e₂ ⟨x, hx⟩).1) := by
  classical
  let f : M → N := fun x ↦ if hx : x ∈ S then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, hx⟩).1
  have hmono : StrictMono f := fun x₁ x₂ hx ↦ by
    by_cases h1 : x₁ ∈ S <;> by_cases h2 : x₂ ∈ S
    · simpa [f, h1, h2] using e₁.strictMono (show (⟨x₁, h1⟩ : S) < ⟨x₂, h2⟩ from hx)
    · simp only [f, h1, h2, ↓reduceDIte]
      exact lt_of_not_ge fun hle ↦ (e₂ ⟨x₂, h2⟩).2 (hT _ (e₁ ⟨x₁, h1⟩).2 _ hle)
    · exact absurd (hS _ h2 _ hx.le) h1
    · simpa [f, h1, h2] using e₂.strictMono (show (⟨x₁, h1⟩ : ↥Sᶜ) < ⟨x₂, h2⟩ from hx)
  have hsurj : Function.Surjective f := fun y ↦ by
    by_cases hy : y ∈ T
    · exact ⟨(e₁.symm ⟨y, hy⟩).1, by simp [f, (e₁.symm ⟨y, hy⟩).2]⟩
    · refine ⟨(e₂.symm ⟨y, hy⟩).1, ?_⟩; dsimp only [f]; split_ifs with h
      · exact absurd h (e₂.symm ⟨y, hy⟩).2
      · exact congrArg (fun z : ↥Tᶜ ↦ z.1) (e₂.apply_symm_apply ⟨y, hy⟩)
  exact ⟨hmono.orderIsoOfSurjective f hsurj,
    fun x hx ↦ by simp [f, hx], fun x hx ↦ by simp [f, hx]⟩

private noncomputable def orderIso_Ici_of_Ioi {M N : Type*} [LinearOrder M] [LinearOrder N]
    {a : M} {b : N} (e : Set.Ioi a ≃o Set.Ioi b) : Set.Ici a ≃o Set.Ici b := by
  classical
  let f : Set.Ici a → Set.Ici b := fun x ↦
    if hx : x.1 = a then ⟨b, le_rfl⟩
    else ⟨(e ⟨x.1, lt_of_le_of_ne x.2 (Ne.symm hx)⟩).1, (e _).2.le⟩
  have hmono : StrictMono f := fun x y hxy ↦ by
    by_cases hx : x.1 = a <;> by_cases hy : y.1 = a
    · exact absurd (Subtype.ext (hx.trans hy.symm)) hxy.ne
    · simp only [f, hx, hy, dite_true, dite_false]; exact (e _).2
    · exact absurd hy.symm (x.2.trans_lt hxy).ne
    · simp only [f, hx, hy, dite_false]
      exact e.strictMono (show (⟨x.1, _⟩ : Set.Ioi a) < ⟨y.1, _⟩ from hxy)
  have hsurj : Function.Surjective f := fun y ↦ by
    rcases y.2.eq_or_lt with h0 | hlt
    · exact ⟨⟨a, le_rfl⟩, Subtype.ext (by simp [f, h0])⟩
    · let x := e.symm ⟨y.1, hlt⟩; refine ⟨⟨x.1, x.2.le⟩, Subtype.ext ?_⟩
      dsimp only [f]; split_ifs with h0
      · exact absurd h0 x.2.ne'
      · exact congrArg (fun z : Set.Ioi b ↦ z.1) (e.apply_symm_apply ⟨y.1, hlt⟩)
  exact hmono.orderIsoOfSurjective f hsurj

private lemma dlo_Iio {P : Type*} [LinearOrder P] [DenselyOrdered P] [NoMinOrder P] (a : P) :
    DenselyOrdered (Set.Iio a) ∧ NoMaxOrder (Set.Iio a) ∧ NoMinOrder (Set.Iio a) ∧
      Nonempty (Set.Iio a) :=
  ⟨⟨fun x y h ↦ let ⟨z, h1, h2⟩ := exists_between (show x.1 < y.1 from h)
     ⟨⟨z, h2.trans y.2⟩, h1, h2⟩⟩,
   ⟨fun x ↦ let ⟨z, h1, h2⟩ := exists_between x.2; ⟨⟨z, h2⟩, h1⟩⟩,
   ⟨fun x ↦ let ⟨z, hz⟩ := exists_lt x.1; ⟨⟨z, hz.trans x.2⟩, hz⟩⟩,
   let ⟨z, hz⟩ := exists_lt a; ⟨⟨z, hz⟩⟩⟩

private lemma dlo_Ioi {P : Type*} [LinearOrder P] [DenselyOrdered P] [NoMaxOrder P] (a : P) :
    DenselyOrdered (Set.Ioi a) ∧ NoMinOrder (Set.Ioi a) ∧ NoMaxOrder (Set.Ioi a) ∧
      Nonempty (Set.Ioi a) :=
  ⟨⟨fun x y h ↦ let ⟨z, h1, h2⟩ := exists_between (show x.1 < y.1 from h)
     ⟨⟨z, x.2.trans h1⟩, h1, h2⟩⟩,
   ⟨fun x ↦ let ⟨z, h1, h2⟩ := exists_between x.2; ⟨⟨z, h1⟩, h2⟩⟩,
   ⟨fun x ↦ let ⟨z, hz⟩ := exists_gt x.1; ⟨⟨z, x.2.trans hz⟩, hz⟩⟩,
   let ⟨z, hz⟩ := exists_gt a; ⟨⟨z, hz⟩⟩⟩

private lemma dlo_Ioo {P : Type*} [LinearOrder P] [DenselyOrdered P] {a b : P} (hab : a < b) :
    DenselyOrdered (Set.Ioo a b) ∧ NoMaxOrder (Set.Ioo a b) ∧ NoMinOrder (Set.Ioo a b) ∧
      Nonempty (Set.Ioo a b) :=
  ⟨⟨fun x y h ↦ let ⟨z, h1, h2⟩ := exists_between (show x.1 < y.1 from h)
     ⟨⟨z, x.2.1.trans h1, h2.trans y.2.2⟩, h1, h2⟩⟩,
   ⟨fun x ↦ let ⟨z, h1, h2⟩ := exists_between x.2.2; ⟨⟨z, x.2.1.trans h1, h2⟩, h1⟩⟩,
   ⟨fun x ↦ let ⟨z, h1, h2⟩ := exists_between x.2.1; ⟨⟨z, h1, h2.trans x.2.2⟩, h2⟩⟩,
   let ⟨z, h1, h2⟩ := exists_between hab; ⟨⟨z, h1, h2⟩⟩⟩

private lemma upper_cut_denselyOrdered {M : Type*} [LinearOrder M] [DenselyOrdered M]
    [NoMaxOrder M] {S : Set M} (hS : ∀ x ∈ S, ∀ y : M, y ≤ x → y ∈ S) :
    DenselyOrdered (↥Sᶜ) ∧ NoMaxOrder (↥Sᶜ) :=
  ⟨⟨fun x y h ↦ let ⟨z, h1, h2⟩ := exists_between (show x.1 < y.1 from h)
     ⟨⟨z, fun hz ↦ x.2 (hS z hz x.1 h1.le)⟩, h1, h2⟩⟩,
   ⟨fun x ↦ let ⟨z, hz⟩ := exists_gt x.1; ⟨⟨z, fun hz' ↦ x.2 (hS z hz' x.1 hz.le)⟩, hz⟩⟩⟩

private lemma below_chain_trich {P : Type*} [LinearOrder P] {s : ℕ → P}
    (x : { p : P // ∃ n, p ≤ s n }) :
    x.1 < s 0 ∨ (∃ n, x.1 = s n) ∨ (∃ n, s n < x.1 ∧ x.1 < s (n + 1)) := by
  classical
  let n := Nat.find x.2; have hxn : x.1 ≤ s n := Nat.find_spec x.2
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn] at hxn; exact hxn.lt_or_eq.elim Or.inl fun h ↦ Or.inr (Or.inl ⟨0, h⟩)
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; rw [hm] at hxn
    have hgt := lt_of_not_ge (Nat.find_min x.2 (Nat.lt_of_lt_of_eq (Nat.lt_succ_self m) hm.symm))
    exact hxn.lt_or_eq.elim
      (fun h ↦ Or.inr (Or.inr ⟨m, hgt, h⟩)) fun h ↦ Or.inr (Or.inl ⟨m + 1, h⟩)

private lemma exists_orderIso_below_chain {M N : Type*} [LinearOrder M] [Countable M]
    [DenselyOrdered M] [NoMinOrder M] [LinearOrder N] [Countable N]
    [DenselyOrdered N] [NoMinOrder N] {c : ℕ → M} {d : ℕ → N}
    (hc : StrictMono c) (hd : StrictMono d) :
    ∃ e : { x : M // ∃ n, x ≤ c n } ≃o { y : N // ∃ n, y ≤ d n },
      ∀ n : ℕ, e ⟨c n, n, le_rfl⟩ = ⟨d n, n, le_rfl⟩ := by
  classical
  have ⟨_, _, _, _⟩ := dlo_Iio (c 0); have ⟨_, _, _, _⟩ := dlo_Iio (d 0)
  obtain ⟨e0⟩ := Order.iso_of_countable_dense (Set.Iio (c 0)) (Set.Iio (d 0))
  let egap (n : ℕ) : Set.Ioo (c n) (c (n + 1)) ≃o Set.Ioo (d n) (d (n + 1)) :=
    have ⟨_, _, _, _⟩ := dlo_Ioo (hc (Nat.lt_succ_self n))
    have ⟨_, _, _, _⟩ := dlo_Ioo (hd (Nat.lt_succ_self n))
    (Order.iso_of_countable_dense _ _).some
  let f : { x : M // ∃ n, x ≤ c n } → { y : N // ∃ n, y ≤ d n } := fun x ↦
    if h0 : x.1 < c 0 then ⟨(e0 ⟨x.1, h0⟩).1, 0, (e0 ⟨x.1, h0⟩).2.le⟩
    else if h1 : ∃ n, x.1 = c n then ⟨d h1.choose, h1.choose, le_rfl⟩
    else let h2 := ((below_chain_trich x).resolve_left h0).resolve_left h1
      ⟨(egap h2.choose ⟨x.1, h2.choose_spec⟩).1, h2.choose + 1,
        (egap h2.choose ⟨x.1, h2.choose_spec⟩).2.2.le⟩
  have hf_lt0 (x : { x : M // ∃ n, x ≤ c n }) (h0 : x.1 < c 0) :
      f x = ⟨(e0 ⟨x.1, h0⟩).1, 0, (e0 ⟨x.1, h0⟩).2.le⟩ := by simp [f, h0]
  have hf_eq (x : { x : M // ∃ n, x ≤ c n }) (n : ℕ) (hn : x.1 = c n) :
      f x = ⟨d n, n, le_rfl⟩ := by
    have h0 : ¬ x.1 < c 0 := not_lt.mpr (hn ▸ hc.monotone (Nat.zero_le n))
    have h1 : ∃ k, x.1 = c k := ⟨n, hn⟩
    simp [f, h0, h1, hc.injective (h1.choose_spec.symm.trans hn)]
  have hf_gap (x : { x : M // ∃ n, x ≤ c n }) (n : ℕ) (hgn : c n < x.1 ∧ x.1 < c (n + 1)) :
      f x = ⟨(egap n ⟨x.1, hgn⟩).1, n + 1, (egap n ⟨x.1, hgn⟩).2.2.le⟩ := by
    have h0 : ¬ x.1 < c 0 := not_lt.mpr ((hc.monotone (Nat.zero_le n)).trans hgn.1.le)
    have h1 : ¬ ∃ k, x.1 = c k := fun ⟨k, hk⟩ ↦ by
      rw [hk] at hgn; have := hc.lt_iff_lt.mp hgn.1; have := hc.lt_iff_lt.mp hgn.2; omega
    have hc_eq : (((below_chain_trich x).resolve_left h0).resolve_left h1).choose = n := by
      have hs := (((below_chain_trich x).resolve_left h0).resolve_left h1).choose_spec
      have := hc.lt_iff_lt.mp (hs.1.trans hgn.2)
      have := hc.lt_iff_lt.mp (hgn.1.trans hs.2); omega
    have hegap_eq : ∀ k (hk : c k < x.1 ∧ x.1 < c (k + 1)), k = n →
        (egap k ⟨x.1, hk⟩).1 = (egap n ⟨x.1, hgn⟩).1 := fun k hk hkn ↦ by subst hkn; rfl
    apply Subtype.ext; dsimp only [f]; split_ifs; exact hegap_eq _ _ hc_eq
  have hmono : StrictMono f := fun x y hxy ↦ by
    have hxy' : x.1 < y.1 := hxy
    rcases below_chain_trich x with hx0 | ⟨nx, hnx⟩ | ⟨nx, hnx⟩ <;>
    rcases below_chain_trich y with hy0 | ⟨ny, hny⟩ | ⟨ny, hny⟩
    · rw [hf_lt0 x hx0, hf_lt0 y hy0]; exact e0.strictMono hxy'
    · rw [hf_lt0 x hx0, hf_eq y ny hny]
      exact (e0 ⟨x.1, hx0⟩).2.trans_le (hd.monotone (Nat.zero_le _))
    · rw [hf_lt0 x hx0, hf_gap y ny hny]
      exact ((e0 ⟨x.1, hx0⟩).2.trans_le (hd.monotone (Nat.zero_le _))).trans
        (egap ny ⟨y.1, hny⟩).2.1
    · exact absurd (hnx ▸ hxy'.trans hy0) (hc.monotone (Nat.zero_le nx)).not_gt
    · rw [hf_eq x nx hnx, hf_eq y ny hny]; exact hd (hc.lt_iff_lt.mp (hnx ▸ hny ▸ hxy'))
    · rw [hf_eq x nx hnx, hf_gap y ny hny]
      exact (hd.monotone (Nat.le_of_lt_succ
        (hc.lt_iff_lt.mp (hnx ▸ hxy'.trans hny.2)))).trans_lt (egap ny ⟨y.1, hny⟩).2.1
    · exact absurd (hxy'.trans hy0) ((hc.monotone (Nat.zero_le nx)).trans hnx.1.le).not_gt
    · rw [hf_gap x nx hnx, hf_eq y ny hny]
      exact (egap nx ⟨x.1, hnx⟩).2.2.trans_le
        (hd.monotone (hc.lt_iff_lt.mp (hnx.1.trans (hny ▸ hxy'))))
    · rw [hf_gap x nx hnx, hf_gap y ny hny]; rcases lt_trichotomy nx ny with hlt | rfl | hgt
      · exact (egap nx ⟨x.1, hnx⟩).2.2.trans (lt_of_le_of_lt (hd.monotone hlt)
          (egap ny ⟨y.1, hny⟩).2.1)
      · exact (egap nx).strictMono hxy'
      · exfalso; have := hc.lt_iff_lt.mp (hnx.1.trans (hxy'.trans hny.2)); omega
  have hsurj : Function.Surjective f := fun y ↦ by
    rcases below_chain_trich y with hy0 | ⟨n, hn⟩ | ⟨n, hn⟩
    · let x : { x : M // ∃ k, x ≤ c k } :=
        ⟨(e0.symm ⟨y.1, hy0⟩).1, 0, (e0.symm ⟨y.1, hy0⟩).2.le⟩
      refine ⟨x, ?_⟩; rw [hf_lt0 x (e0.symm ⟨y.1, hy0⟩).2]
      exact Subtype.ext
        (congrArg (fun z : Set.Iio (d 0) ↦ z.1) (e0.apply_symm_apply ⟨y.1, hy0⟩))
    · exact ⟨⟨c n, n, le_rfl⟩, (hf_eq ⟨c n, n, le_rfl⟩ n rfl).trans (Subtype.ext hn.symm)⟩
    · let x : { x : M // ∃ k, x ≤ c k } :=
        ⟨((egap n).symm ⟨y.1, hn⟩).1, n + 1, ((egap n).symm ⟨y.1, hn⟩).2.2.le⟩
      refine ⟨x, ?_⟩; rw [hf_gap x n ((egap n).symm ⟨y.1, hn⟩).2]
      exact Subtype.ext (congrArg (fun z : Set.Ioo (d n) (d (n + 1)) ↦ z.1)
        ((egap n).apply_symm_apply ⟨y.1, hn⟩))
  exact ⟨hmono.orderIsoOfSurjective f hsurj, fun n ↦ hf_eq ⟨c n, n, le_rfl⟩ n rfl⟩

private def ehrenfeucht_equiv_of_orderIso {M N : Type*} [LinearOrder M] [LinearOrder N]
    [sM : ehrenfeuchtLanguage.Structure M] [sN : ehrenfeuchtLanguage.Structure N]
    (hM : EhLT M sM) (hN : EhLT N sN) (e : M ≃o N)
    (hc : ∀ n : ℕ, e (ehConst M n) = ehConst N n) : M ≃[ehrenfeuchtLanguage] N :=
  { toEquiv := e.toEquiv
    map_fun' := @fun r f xs ↦ match f with
      | .inl f₀ => Empty.elim f₀
      | .inr n => match r with
        | 0 => by rw [Subsingleton.elim xs Fin.elim0,
            Subsingleton.elim (e.toFun ∘ Fin.elim0) Fin.elim0]; exact hc n
        | _ + 1 => PEmpty.elim n
    map_rel' := @fun r R xs ↦ match R with
      | .inl R₀ => by
          obtain ⟨rfl, hR⟩ := strictOrder.rel_eq_ltSymb R₀
          obtain rfl : R₀ = ltSymb := eq_of_heq hR
          rw [show e.toFun ∘ xs = ![e (xs 0), e (xs 1)] from
            funext fun i ↦ by fin_cases i <;> rfl]
          conv_rhs =>
            rw [show xs = ![xs 0, xs 1] from funext fun i ↦ by fin_cases i <;> rfl]
          exact (hN (e (xs 0)) (e (xs 1))).trans (e.lt_iff_lt.trans (hM (xs 0) (xs 1)).symm)
      | .inr r₀ => isEmptyElim r₀ }

private lemma E₁_below_iff (q : ℚ) : (∃ n : ℕ, q ≤ E₁C n) ↔ q < 0 := by
  refine ⟨fun ⟨n, hn⟩ ↦ hn.trans_lt
      (by simp only [E₁C]; exact neg_lt_zero.mpr (by positivity)), fun hq ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (-q))
  have h1 : 1 / ((n : ℚ) + 1) < -q :=
    (one_div_lt (by positivity) (neg_pos.mpr hq)).mpr (hn.trans (by linarith))
  exact ⟨n, by simp only [E₁C]; linarith⟩

private lemma countable_ehrenfeucht_model_classified (M : Type)
    [sM : ehrenfeuchtLanguage.Structure M] [Countable M] [M ⊨ ehrenfeuchtTheory] :
    Nonempty (@Language.Equiv ehrenfeuchtLanguage M ℚ sM (ehrenfeuchtStructure E₀C)) ∨
      Nonempty (@Language.Equiv ehrenfeuchtLanguage M ℚ sM (ehrenfeuchtStructure E₁C)) ∨
      Nonempty (@Language.Equiv ehrenfeuchtLanguage M E₂Carrier sM
        (ehrenfeuchtStructure E₂C)) := by
  let _ : LinearOrder M := linearOrderOfEhrenfeuchtModel M
  obtain ⟨hrelM, _, _, _, hcM⟩ := ehrenfeucht_model_dlo_and_chain (M := M)
  let cM := ehConst M; let U : Set M := { x : M | ∀ n : ℕ, cM n < x }
  let S_M : Set M := { x : M | ∃ n : ℕ, x ≤ cM n }
  have hSM_dc : ∀ x ∈ S_M, ∀ y : M, y ≤ x → y ∈ S_M :=
    fun _ ⟨n, hn⟩ _ hyx ↦ ⟨n, hyx.trans hn⟩
  by_cases hU : U.Nonempty
  · by_cases hleast : ∃ u₀ ∈ U, ∀ x ∈ U, u₀ ≤ x
    · obtain ⟨u₀, hu₀U, hu₀min⟩ := hleast
      have hSM_eq : S_M = Set.Iio u₀ := by
        ext x; refine ⟨fun ⟨n, hn⟩ ↦ hn.trans_lt (hu₀U n), fun hxu ↦ ?_⟩
        by_contra hnx; simp only [S_M, Set.mem_ofPred_eq, not_exists, not_le] at hnx
        exact hxu.not_ge (hu₀min x hnx)
      obtain ⟨e, hec⟩ := exists_orderIso_below_chain hcM E₁C_strictMono
      have ⟨_, _, _, _⟩ := dlo_Ioi u₀; have ⟨_, _, _, _⟩ := dlo_Ioi (0 : ℚ)
      obtain ⟨e_above⟩ := Order.iso_of_countable_dense (Set.Ioi u₀) (Set.Ioi (0 : ℚ))
      let eIciM : ↥S_Mᶜ ≃o Set.Ici u₀ := orderIsoOfSetEq fun x ↦
        ⟨fun hx ↦ Set.mem_Ici.mpr (le_of_not_gt fun h ↦ hx ((Set.ext_iff.mp hSM_eq x).mpr h)),
         fun h hm ↦ (Set.mem_Iio.mp ((Set.ext_iff.mp hSM_eq x).mp hm)).not_ge (Set.mem_Ici.mp h)⟩
      let eIciQ : Set.Ici (0 : ℚ) ≃o ↥(Set.Iio (0 : ℚ))ᶜ := orderIsoOfSetEq fun _ ↦
        ⟨fun h ↦ Set.mem_Iio.not.mpr (not_lt.mpr h), fun h ↦ Set.mem_Ici.mpr (not_lt.mp h)⟩
      obtain ⟨eAll, he1, _⟩ := orderIso_glue_cut hSM_dc (fun _ h _ hle ↦ hle.trans_lt h)
        (e.trans (orderIsoOfSetEq E₁_below_iff))
        ((eIciM.trans (orderIso_Ici_of_Ioi e_above)).trans eIciQ)
      exact Or.inr (Or.inl ⟨@ehrenfeucht_equiv_of_orderIso M ℚ _ _ sM (ehrenfeuchtStructure E₁C)
        hrelM (ehLT_structure E₁C) eAll fun n ↦
        (he1 (cM n) ⟨n, le_rfl⟩).trans (congrArg Subtype.val (hec n))⟩)
    · push Not at hleast
      have ⟨_, _⟩ := upper_cut_denselyOrdered hSM_dc
      have _ : NoMinOrder (↥S_Mᶜ) := ⟨fun x ↦ by
        obtain ⟨v, hvU, hvx⟩ := hleast x.1 fun n ↦ lt_of_not_ge fun hle ↦ x.2 ⟨n, hle⟩
        exact ⟨⟨v, fun ⟨n, hn⟩ ↦ (hvU n).not_ge hn⟩, hvx⟩⟩
      have _ : Nonempty (↥S_Mᶜ) :=
        let ⟨u, hu⟩ := hU; ⟨⟨u, fun ⟨n, hn⟩ ↦ (hu n).not_ge hn⟩⟩
      let S₂ : Set E₂Carrier := { y : E₂Carrier | ∃ n, y ≤ E₂C n }
      have hS₂_dc : ∀ y ∈ S₂, ∀ z : E₂Carrier, z ≤ y → z ∈ S₂ :=
        fun _ ⟨n, hn⟩ _ hzy ↦ ⟨n, hzy.trans hn⟩
      have ⟨_, _, _⟩ := E₂_dlo; have ⟨_, _⟩ := upper_cut_denselyOrdered hS₂_dc
      have _ : NoMinOrder (↥S₂ᶜ) := ⟨fun x ↦ by
        have hx0 : 0 < x.1.1 := lt_of_le_of_ne (not_lt.mp fun hlt ↦
          x.2 ((E₁_below_iff x.1.1).mpr hlt)) x.1.2.symm
        let v : E₂Carrier := ⟨x.1.1 / 2, div_ne_zero hx0.ne' two_ne_zero⟩
        exact ⟨⟨v, fun h ↦ ((E₁_below_iff v.1).mp h).not_gt (by positivity)⟩,
          show x.1.1 / 2 < x.1.1 by linarith⟩⟩
      have _ : Nonempty (↥S₂ᶜ) :=
        ⟨⟨⟨1, one_ne_zero⟩, fun h ↦ ((E₁_below_iff 1).mp h).not_gt zero_lt_one⟩⟩
      obtain ⟨e_below, hc_below⟩ := exists_orderIso_below_chain hcM E₂C_strictMono
      obtain ⟨e_above⟩ := Order.iso_of_countable_dense (↥S_Mᶜ) (↥S₂ᶜ)
      obtain ⟨e, he1, _⟩ := orderIso_glue_cut hSM_dc hS₂_dc e_below e_above
      exact Or.inr (Or.inr ⟨@ehrenfeucht_equiv_of_orderIso M E₂Carrier _ _ sM
        (ehrenfeuchtStructure E₂C) hrelM (ehLT_structure E₂C) e fun n ↦
        (he1 (cM n) ⟨n, le_rfl⟩).trans (congrArg Subtype.val (hc_below n))⟩)
  · have hSM_univ : ∀ x : M, x ∈ S_M := fun x ↦ by
      by_contra hnx; simp only [S_M, Set.mem_ofPred_eq, not_exists, not_le] at hnx
      exact hU ⟨x, hnx⟩
    obtain ⟨e_below, hc_below⟩ := exists_orderIso_below_chain hcM E₀C_strictMono
    let eM : M ≃o ↥S_M :=
      ⟨⟨fun x ↦ ⟨x, hSM_univ x⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    let eQ : { y : ℚ // ∃ n, y ≤ E₀C n } ≃o ℚ :=
      ⟨⟨Subtype.val, fun y ↦ ⟨y, exists_nat_ge y⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    exact Or.inl ⟨@ehrenfeucht_equiv_of_orderIso M ℚ _ _ sM (ehrenfeuchtStructure E₀C)
      hrelM (ehLT_structure E₀C) ((eM.trans e_below).trans eQ) fun n ↦
      congrArg Subtype.val (hc_below n)⟩

private lemma ehrenfeucht_upperBounds_equiv {A B : Type*} [LinearOrder A] [LinearOrder B]
    [sA : ehrenfeuchtLanguage.Structure A] [sB : ehrenfeuchtLanguage.Structure B]
    (hA : EhLT A sA) (hB : EhLT B sB) (e : @Language.Equiv ehrenfeuchtLanguage A B sA sB) :
    Nonempty
      ({ x : A // ∀ n : ℕ, ehConst A n < x } ≃o { y : B // ∀ n : ℕ, ehConst B n < y }) := by
  have hlt_iff (a₁ a₂ : A) : e a₁ < e a₂ ↔ a₁ < a₂ := by
    have hm := @Language.Equiv.map_rel' ehrenfeuchtLanguage A B sA sB e 2
      (.inl StrictOrderRel.lt) ![a₁, a₂]
    rw [show e.toFun ∘ ![a₁, a₂] = ![e a₁, e a₂] from
      funext fun i ↦ by fin_cases i <;> rfl] at hm
    exact (hB (e a₁) (e a₂)).symm.trans (hm.trans (hA a₁ a₂))
  have hle_iff (a₁ a₂ : A) : e a₁ ≤ e a₂ ↔ a₁ ≤ a₂ := by
    simpa only [le_iff_lt_or_eq, e.injective.eq_iff] using or_congr (hlt_iff a₁ a₂) Iff.rfl
  have hc_eq (n : ℕ) : e (ehConst A n) = ehConst B n := by
    have hm := @Language.Equiv.map_fun' ehrenfeuchtLanguage A B sA sB e 0 (.inr n) Fin.elim0
    rwa [show e.toFun ∘ Fin.elim0 = Fin.elim0 from funext fun i ↦ i.elim0] at hm
  exact ⟨⟨⟨fun x ↦ ⟨e x.1, fun n ↦ hc_eq n ▸ (hlt_iff _ _).mpr (x.2 n)⟩,
    fun y ↦ ⟨e.symm y.1,
      fun n ↦ (hlt_iff _ _).mp (by rw [e.apply_symm_apply, hc_eq n]; exact y.2 n)⟩,
    fun x ↦ Subtype.ext (e.symm_apply_apply x.1),
    fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩,
    fun {x₁ x₂} ↦ hle_iff x₁.1 x₂.1⟩⟩

private lemma E₀_E₁_E₂_pairwise_noniso :
    IsEmpty (@Language.Equiv ehrenfeuchtLanguage ℚ ℚ
        (ehrenfeuchtStructure E₀C) (ehrenfeuchtStructure E₁C)) ∧
      IsEmpty (@Language.Equiv ehrenfeuchtLanguage ℚ E₂Carrier
        (ehrenfeuchtStructure E₀C) (ehrenfeuchtStructure E₂C)) ∧
      IsEmpty (@Language.Equiv ehrenfeuchtLanguage ℚ E₂Carrier
        (ehrenfeuchtStructure E₁C) (ehrenfeuchtStructure E₂C)) := by
  let s₀ := ehrenfeuchtStructure E₀C; let s₁ := ehrenfeuchtStructure E₁C
  let s₂ := ehrenfeuchtStructure E₂C
  have hU₀ (x : ℚ) : ∃ n : ℕ, ¬ (E₀C n < x) :=
    let ⟨n, hn⟩ := exists_nat_ge x; ⟨n, not_lt.mpr hn⟩
  have hU₁ : ∃ u₀ : ℚ, (∀ n, E₁C n < u₀) ∧ ∀ y, (∀ n, E₁C n < y) → u₀ ≤ y :=
    ⟨0, fun n ↦ by simp only [E₁C]; exact neg_lt_zero.mpr (by positivity), fun y hy ↦ by
      by_contra hlt; obtain ⟨n, hn⟩ := (E₁_below_iff y).mpr (not_le.mp hlt)
      exact (hy n).not_ge hn⟩
  have hU₂ : (∃ y : E₂Carrier, ∀ n, E₂C n < y) ∧
      ∀ y : E₂Carrier, (∀ n, E₂C n < y) → ∃ z : E₂Carrier, (∀ n, E₂C n < z) ∧ z < y :=
    ⟨⟨⟨1, one_ne_zero⟩, fun n ↦
        show (E₂C n).1 < 1 from (neg_lt_zero.mpr (by positivity)).trans zero_lt_one⟩,
      fun y hy ↦ by
        have hy0 : 0 < y.1 := lt_of_le_of_ne (not_lt.mp fun hlt ↦
          let ⟨n, hn⟩ := (E₁_below_iff y.1).mpr hlt; (hy n).not_ge hn) y.2.symm
        exact ⟨⟨y.1 / 2, div_ne_zero hy0.ne' two_ne_zero⟩,
          fun n ↦ show (E₂C n).1 < y.1 / 2 from
            (neg_lt_zero.mpr (by positivity)).trans (by positivity),
          show y.1 / 2 < y.1 by linarith⟩⟩
  refine ⟨⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩⟩
  · obtain ⟨f⟩ := @ehrenfeucht_upperBounds_equiv ℚ ℚ _ _ s₀ s₁
      (ehLT_structure E₀C) (ehLT_structure E₁C) e
    obtain ⟨u₀, hu₀, _⟩ := hU₁; let x := f.symm ⟨u₀, fun n ↦ hu₀ n⟩
    exact (hU₀ x.1).elim fun n hn ↦ hn (x.2 n)
  · obtain ⟨f⟩ := @ehrenfeucht_upperBounds_equiv ℚ E₂Carrier _ _ s₀ s₂
      (ehLT_structure E₀C) (ehLT_structure E₂C) e
    obtain ⟨u₀, hu₀⟩ := hU₂.1; let x := f.symm ⟨u₀, fun n ↦ hu₀ n⟩
    exact (hU₀ x.1).elim fun n hn ↦ hn (x.2 n)
  · obtain ⟨f⟩ := @ehrenfeucht_upperBounds_equiv ℚ E₂Carrier _ _ s₁ s₂
      (ehLT_structure E₁C) (ehLT_structure E₂C) e
    obtain ⟨u₀, hu₀, hu₀_min⟩ := hU₁; let y := f ⟨u₀, fun n ↦ hu₀ n⟩
    obtain ⟨z, hz, hzy⟩ := hU₂.2 y.1 fun n ↦ y.2 n; let x := f.symm ⟨z, fun n ↦ hz n⟩
    have hfx : f x < y := by simpa [x] using Subtype.mk_lt_mk.mpr hzy
    exact (f.lt_iff_lt.mp hfx).not_ge (hu₀_min x.1 fun n ↦ x.2 n)

/-- **Ehrenfeucht's Spectrum Theorem**: `ehrenfeuchtTheory` has exactly `3` isomorphism classes of
countable infinite models in any universe `w`. -/
theorem ehrenfeuchtTheory_isomorphismSpectrum_aleph0 :
    isomorphismSpectrum ehrenfeuchtTheory (ℵ₀ : Cardinal.{w}) = 3 := by
  suffices h0 : isomorphismSpectrum ehrenfeuchtTheory (ℵ₀ : Cardinal.{0}) = 3 by
    have hl := lift_isomorphismSpectrum.{0, 0, 0, w} ehrenfeuchtTheory (ℵ₀ : Cardinal.{0})
    rw [Cardinal.lift_aleph0, h0, show Cardinal.lift.{w} (3 : Cardinal.{0}) = 3 by simp] at hl
    exact hl
  let V := (ℵ₀ : Cardinal.{0}).out
  have hV_cnt : Countable V := Cardinal.mk_le_aleph0_iff.mp (Cardinal.mk_out _).le
  have _ : Nonempty E₂Carrier := ⟨⟨1, one_ne_zero⟩⟩
  have _ : Infinite E₂Carrier := @NoMaxOrder.infinite E₂Carrier _ _ E₂_dlo.2.1
  obtain ⟨g0⟩ := Cardinal.eq.mp (show #ℚ = #V by rw [Cardinal.mk_eq_aleph0 ℚ, Cardinal.mk_out])
  obtain ⟨g2⟩ :=
    Cardinal.eq.mp (show #E₂Carrier = #V by rw [Cardinal.mk_eq_aleph0 E₂Carrier, Cardinal.mk_out])
  let sE₀ := ehrenfeuchtStructure E₀C; let sE₁ := ehrenfeuchtStructure E₁C
  let sE₂ := ehrenfeuchtStructure E₂C
  let c0 := CarrierModelClasses.mk
    (carrierModelEquivOfEquiv ehrenfeuchtTheory g0 ⟨sE₀, inferInstance, E₀_models⟩)
  let c1 := CarrierModelClasses.mk
    (carrierModelEquivOfEquiv ehrenfeuchtTheory g0 ⟨sE₁, inferInstance, E₁_models⟩)
  let c2 := CarrierModelClasses.mk
    (carrierModelEquivOfEquiv ehrenfeuchtTheory g2 ⟨sE₂, inferInstance, E₂_models⟩)
  obtain ⟨hn01, hn02, hn12⟩ := E₀_E₁_E₂_pairwise_noniso
  have hc01 : c0 ≠ c1 := @carrierModelClasses_mk_ne_of_isEmpty _ ehrenfeuchtTheory V ℚ ℚ sE₀
    inferInstance E₀_models sE₁ inferInstance E₁_models g0 g0 hn01
  have hc02 : c0 ≠ c2 := @carrierModelClasses_mk_ne_of_isEmpty _ ehrenfeuchtTheory V ℚ E₂Carrier
    sE₀ inferInstance E₀_models sE₂ inferInstance E₂_models g0 g2 hn02
  have hc12 : c1 ≠ c2 := @carrierModelClasses_mk_ne_of_isEmpty _ ehrenfeuchtTheory V ℚ E₂Carrier
    sE₁ inferInstance E₁_models sE₂ inferInstance E₂_models g0 g2 hn12
  let f : Fin 3 → CarrierModelClasses ehrenfeuchtTheory V := ![c0, c1, c2]
  have hfinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij
    exacts [rfl, absurd hij hc01, absurd hij hc02, absurd hij.symm hc01, rfl,
      absurd hij hc12, absurd hij.symm hc02, absurd hij.symm hc12, rfl]
  have hbij : Function.Bijective f := ⟨hfinj, fun q ↦ by
    induction q using Quotient.inductionOn with
    | h S =>
      let _ := S.1; have _ := S.is_model
      rcases countable_ehrenfeucht_model_classified V with h | h | h
      · obtain ⟨e⟩ := h; exact ⟨0, @carrierModelClasses_mk_eq_of_equiv _ ehrenfeuchtTheory V ℚ
          sE₀ inferInstance E₀_models S g0 e⟩
      · obtain ⟨e⟩ := h; exact ⟨1, @carrierModelClasses_mk_eq_of_equiv _ ehrenfeuchtTheory V ℚ
          sE₁ inferInstance E₁_models S g0 e⟩
      · obtain ⟨e⟩ := h; exact ⟨2, @carrierModelClasses_mk_eq_of_equiv _ ehrenfeuchtTheory V
          E₂Carrier sE₂ inferInstance E₂_models S g2 e⟩⟩
  rw [← card_carrierModelClasses_eq_isomorphismSpectrum ehrenfeuchtTheory
    (Cardinal.mk_out (ℵ₀ : Cardinal.{0}))]
  simpa using Cardinal.mk_congr (_root_.Equiv.ofBijective f hbij).symm

/-- `ehrenfeuchtTheory` is small (it has only countably many `n`-types for each `n : ℕ`). -/
theorem ehrenfeuchtTheory_isSmall :
    ∀ n : ℕ, Countable (ehrenfeuchtTheory.CompleteType (Fin n)) :=
  have _ := countable_symbols_ehrenfeuchtLanguage
  isSmall_of_isomorphismSpectrum_aleph0_lt_continuum ehrenfeuchtTheory_isComplete
    (by rw [ehrenfeuchtTheory_isomorphismSpectrum_aleph0.{0}]; norm_num)
    (by rw [ehrenfeuchtTheory_isomorphismSpectrum_aleph0.{0}]
        exact (by norm_num : (3 : Cardinal) < ℵ₀).trans Cardinal.aleph0_lt_continuum)

/-- **Ehrenfeucht's Three-Model Witness Theorem**: there exists a complete small first-order
theory `T` over a countable language `L` (realized by `ehrenfeuchtLanguage` and
`ehrenfeuchtTheory`, strict dense linear orders without endpoints with an increasing sequence of
constants) admitting three pairwise non-isomorphic countably infinite models and satisfying
`isomorphismSpectrum T (ℵ₀ : Cardinal.{w}) = 3`. -/
private theorem ehrenfeuchtThreeModels_dloConstants_witness :
    ∃ (L : Language.{0, 0}) (_ : Countable L.Symbols) (T : L.Theory),
      T.IsComplete ∧ (∀ n : ℕ, Countable (T.CompleteType (Fin n))) ∧
      isomorphismSpectrum T (ℵ₀ : Cardinal.{w}) = 3 ∧
      ∃ (M₀ M₁ M₂ : Type) (_ : L.Structure M₀) (_ : L.Structure M₁) (_ : L.Structure M₂),
        Countable M₀ ∧ Infinite M₀ ∧ M₀ ⊨ T ∧
        Countable M₁ ∧ Infinite M₁ ∧ M₁ ⊨ T ∧
        Countable M₂ ∧ Infinite M₂ ∧ M₂ ⊨ T ∧
        IsEmpty (M₀ ≃[L] M₁) ∧ IsEmpty (M₀ ≃[L] M₂) ∧ IsEmpty (M₁ ≃[L] M₂) := by
  obtain ⟨hn01, hn02, hn12⟩ := E₀_E₁_E₂_pairwise_noniso
  have _ : Nonempty E₂Carrier := ⟨⟨1, one_ne_zero⟩⟩
  have _ : Infinite E₂Carrier := @NoMaxOrder.infinite E₂Carrier _ _ E₂_dlo.2.1
  exact ⟨ehrenfeuchtLanguage, countable_symbols_ehrenfeuchtLanguage, ehrenfeuchtTheory,
    ehrenfeuchtTheory_isComplete, ehrenfeuchtTheory_isSmall,
    ehrenfeuchtTheory_isomorphismSpectrum_aleph0.{w},
    ℚ, ℚ, E₂Carrier, ehrenfeuchtStructure E₀C, ehrenfeuchtStructure E₁C,
    ehrenfeuchtStructure E₂C, inferInstance, inferInstance, E₀_models,
    inferInstance, inferInstance, E₁_models, inferInstance, inferInstance, E₂_models,
    hn01, hn02, hn12⟩

end EhrenfeuchtWitness

end PaperLib.ModelTheory.GrothendieckKeislerVaught
