module

public import PaperLib.ModelTheory.Saturation.SpecialModel
public import PaperLib.ModelTheory.Semantics.Preservation

import PaperLib.ModelTheory.Saturation.Basic
import PaperLib.ModelTheory.Saturation.DefinableSetDichotomy
import Mathlib.SetTheory.Cardinal.Regular
import TauCeti.ModelTheory.Complexity

/-!
# Back-and-Forth Morphisms Between Equinumerous Special Structures

This module establishes the back-and-forth morphism theorems for equinumerous special first-order
structures in both regular and singular cardinalities, unified across all three first-order
fragments (arbitrary, positive, and positive existential):

1. `FirstOrder.Language.IsSpecial.nonempty_equiv_of_sentence_imp`: equinumerous special
   `L`-structures satisfying the same first-order sentences are `L`-isomorphic.
2. `FirstOrder.Language.IsSpecial.exists_surjective_hom_of_isPositive_sentence_imp`: equinumerous
   special `L`-structures where every positive sentence true in `A` holds in `B` admit a surjective
   `L`-homomorphism `A →[L] B`.
3. `FirstOrder.Language.IsSpecial.nonempty_hom_of_isPositiveExistential_sentence_imp`: equinumerous
   special `L`-structures where every positive existential sentence true in `A` holds in `B` admit
   an `L`-homomorphism `A →[L] B`.

## Main declarations

- `FirstOrder.Language.IsSpecial.nonempty_equiv_of_sentence_imp`
- `FirstOrder.Language.IsSpecial.exists_surjective_hom_of_isPositive_sentence_imp`
- `FirstOrder.Language.IsSpecial.nonempty_hom_of_isPositiveExistential_sentence_imp`
-/

@[expose] public section

open Cardinal FirstOrder Order Set

namespace FirstOrder.Language

section SpecialBackAndForth

universe u v w
variable {L : Language.{u, v}}

private inductive MorphMode : Type
  | equiv
  | surjHom
  | hom

private def MorphMode.allowsFormula : MorphMode → ∀ {I : Type*}, L.Formula I → Prop
  | .equiv, _, _ => True
  | .surjHom, _, φ => φ.IsPositive
  | .hom, _, φ => φ.IsPositiveExistential

private def MorphMode.needsBack : MorphMode → Bool
  | .equiv => true
  | .surjHom => true
  | .hom => false

private lemma allowsFormula_top (m : MorphMode) {I : Type*} :
    m.allowsFormula (⊤ : L.Formula I) := by
  cases m <;> simp [MorphMode.allowsFormula]

private lemma allowsFormula_of_isAtomic (m : MorphMode) {I : Type*} {φ : L.Formula I}
    (h : φ.IsAtomic) : m.allowsFormula φ := by
  cases m with
  | equiv => trivial
  | surjHom => exact h.isPositive
  | hom => exact h.isPositiveExistential

private lemma allowsFormula_inf (m : MorphMode) {I : Type*} {φ ψ : L.Formula I}
    (hφ : m.allowsFormula φ) (hψ : m.allowsFormula ψ) : m.allowsFormula (φ ⊓ ψ) := by
  cases m with
  | equiv => trivial
  | surjHom => exact hφ.inf hψ
  | hom => exact hφ.inf hψ

private lemma allowsFormula_relabel (m : MorphMode) {I J : Type*} {φ : L.Formula I}
    (hφ : m.allowsFormula φ) (g : I → J) : m.allowsFormula (Formula.relabel g φ) := by
  cases m with
  | equiv => trivial
  | surjHom => exact hφ.relabel (Sum.inl ∘ g)
  | hom => exact hφ.relabel (Sum.inl ∘ g)

private lemma isPositive_restrictFreeVar {I J : Type*} [DecidableEq I] {k : ℕ}
    {ψ : L.BoundedFormula I k} (hψ : ψ.IsPositive) (g : ↥ψ.freeVarFinset → J) :
    (ψ.restrictFreeVar g).IsPositive := by
  let _ : DecidableEq J := Classical.typeDecidableEq J
  induction hψ with
  | bot => exact .bot
  | top => exact .top
  | of_isAtomic ha =>
    cases ha with
    | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isPositive
    | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isPositive
  | inf _ _ ih₁ ih₂ => exact (ih₁ _).inf (ih₂ _)
  | sup _ _ ih₁ ih₂ => exact (ih₁ _).sup (ih₂ _)
  | @ex l χ _ ih =>
    have hsub : χ.freeVarFinset ⊆ χ.ex.freeVarFinset := by
      simp [BoundedFormula.freeVarFinset]
    exact (ih (g ∘ Set.inclusion hsub)).ex
  | @all l χ _ ih =>
    have hsub : χ.freeVarFinset ⊆ χ.all.freeVarFinset := Finset.Subset.rfl
    exact (ih (g ∘ Set.inclusion hsub)).all

private lemma isPositiveExistential_restrictFreeVar {I J : Type*} [DecidableEq I] {k : ℕ}
    {ψ : L.BoundedFormula I k} (hψ : ψ.IsPositiveExistential) (g : ↥ψ.freeVarFinset → J) :
    (ψ.restrictFreeVar g).IsPositiveExistential := by
  let _ : DecidableEq J := Classical.typeDecidableEq J
  induction hψ with
  | bot => exact .bot
  | top => exact .top
  | of_isAtomic ha =>
    cases ha with
    | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isPositiveExistential
    | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isPositiveExistential
  | inf _ _ ih₁ ih₂ => exact (ih₁ _).inf (ih₂ _)
  | sup _ _ ih₁ ih₂ => exact (ih₁ _).sup (ih₂ _)
  | @ex l χ _ ih =>
    have hsub : χ.freeVarFinset ⊆ χ.ex.freeVarFinset := by
      simp [BoundedFormula.freeVarFinset]
    exact (ih (g ∘ Set.inclusion hsub)).ex

private lemma allowsFormula_restrictFreeVar (m : MorphMode) {I J : Type*} [DecidableEq I]
    {φ : L.Formula I} (hφ : m.allowsFormula φ) (f : ↥(BoundedFormula.freeVarFinset φ) → J) :
    m.allowsFormula (BoundedFormula.restrictFreeVar φ f) := by
  cases m with
  | equiv => trivial
  | surjHom => exact isPositive_restrictFreeVar hφ f
  | hom => exact isPositiveExistential_restrictFreeVar hφ f

private lemma allowsFormula_ex_toBoundedFormula1 (m : MorphMode) {I : Type*}
    {φ : L.Formula (I ⊕ Unit)} (hφ : m.allowsFormula φ) :
    m.allowsFormula (L.toBoundedFormula1 φ).ex := by
  cases m with
  | equiv => trivial
  | surjHom => exact (hφ.relabel _).ex
  | hom => exact (hφ.relabel _).ex

private def TupleInv {M N : Type*} [L.Structure M] [L.Structure N] (m : MorphMode)
    {I : Type*} (u : I → M) (v : I → N) : Prop :=
  ∀ φ : L.Formula I, m.allowsFormula φ → φ.Realize u → φ.Realize v

private lemma tupleInv_comp_elementary {M M' N N' : Type*}
    [L.Structure M] [L.Structure M'] [L.Structure N] [L.Structure N']
    (eM : M ↪ₑ[L] M') (eN : N ↪ₑ[L] N') {m : MorphMode} {I : Type*} {u : I → M} {v : I → N} :
    TupleInv (L := L) m (eM ∘ u) (eN ∘ v) ↔ TupleInv (L := L) m u v := by
  refine ⟨fun h φ hφ hu ↦ (eN.map_formula φ v).mp (h φ hφ ((eM.map_formula φ u).mpr hu)),
    fun h φ hφ hu ↦ (eN.map_formula φ v).mpr (h φ hφ ((eM.map_formula φ u).mp hu))⟩

private lemma tupleInv_empty_of_sentence_imp {A B : Type w} [L.Structure A] [L.Structure B]
    {m : MorphMode}
    (himp : ∀ σ : L.Sentence, m.allowsFormula σ → A ⊨ σ → B ⊨ σ)
    (u : PEmpty.{w + 1} → A) (v : PEmpty.{w + 1} → B) :
    TupleInv (L := L) m u v := by
  intro φ hφ hu
  let σ : L.Sentence := Formula.relabel PEmpty.elim φ
  have hσ : m.allowsFormula σ := allowsFormula_relabel m hφ PEmpty.elim
  have hA : A ⊨ σ := by
    rw [Sentence.Realize, Formula.realize_relabel]
    rwa [Subsingleton.elim ((default : Empty → A) ∘ PEmpty.elim) u]
  have hB : B ⊨ σ := himp σ hσ hA
  rw [Sentence.Realize, Formula.realize_relabel] at hB
  rwa [Subsingleton.elim ((default : Empty → B) ∘ PEmpty.elim) v] at hB

private lemma realize_restrictFreeVar_formula_aux {M : Type*} [L.Structure M]
    {α β : Type*} [DecidableEq α] (φ : L.Formula α) (f : ↥(BoundedFormula.freeVarFinset φ) → β)
    {w : β → M} {v : α → M} (h : ∀ x, w (f x) = v x.1) :
    Formula.Realize (BoundedFormula.restrictFreeVar φ f) w ↔ φ.Realize v := by
  simpa [Formula.Realize] using
    BoundedFormula.realize_restrictFreeVar (φ := φ) (f := f) (v := w) (xs := default) v h

private lemma tupleInv_forth_step {M N : Type w} [L.Structure M] [L.Structure N]
    {lam : Cardinal.{w}} (hsatN : L.IsLambdaSaturated N (Order.succ lam))
    {m : MorphMode} {I : Type w} (hI : #I ≤ lam) {u : I → M} {v : I → N}
    (hinv : TupleInv (L := L) m u v) (x₀ : M) :
    ∃ y₀ : N, TupleInv (L := L) m
      (Sum.elim u (fun _ : PUnit.{w + 1} ↦ x₀))
      (Sum.elim v (fun _ : PUnit.{w + 1} ↦ y₀)) := by
  let p : Set (L.Formula (I ⊕ Unit)) :=
    { ψ | m.allowsFormula ψ ∧ ψ.Realize (Sum.elim u (fun _ : Unit ↦ x₀)) }
  have hp : L.IsFinitelySatisfiableOver v p := by
    rw [isFinitelySatisfiableOver_iff]
    intro s hs
    classical
    have hconj_allow : ∀ l : List (L.Formula (I ⊕ Unit)),
        (∀ ψ ∈ l, m.allowsFormula ψ) → m.allowsFormula (formulaListInf l) := fun l hl ↦ by
      induction l with
      | nil => exact allowsFormula_top m
      | cons ψ tl ih =>
        exact allowsFormula_inf m (hl ψ List.mem_cons_self)
          (ih fun χ hχ ↦ hl χ (List.mem_cons_of_mem _ hχ))
    let χ : L.Formula (I ⊕ Unit) := formulaListInf s.toList
    have hχ_allow : m.allowsFormula χ :=
      hconj_allow s.toList fun ψ hψ ↦ (hs (Finset.mem_toList.mp hψ)).1
    have hχ_u : χ.Realize (Sum.elim u (fun _ : Unit ↦ x₀)) :=
      (realize_formulaListInf s.toList _).mpr fun ψ hψ ↦ (hs (Finset.mem_toList.mp hψ)).2
    have hex_u : Formula.Realize (L.toBoundedFormula1 χ).ex u :=
      (L.realize_ex_toBoundedFormula1 χ u).mpr ⟨x₀, hχ_u⟩
    have hex_v : Formula.Realize (L.toBoundedFormula1 χ).ex v :=
      hinv _ (allowsFormula_ex_toBoundedFormula1 m hχ_allow) hex_u
    obtain ⟨y, hy⟩ := (L.realize_ex_toBoundedFormula1 χ v).mp hex_v
    exact ⟨fun _ : Unit ↦ y, fun ψ hψ ↦
      (realize_formulaListInf s.toList _).mp hy ψ (Finset.mem_toList.mpr hψ)⟩
  obtain ⟨y₀, hy₀⟩ := (isLambdaSaturated_iff_forall_isFinitelySatisfiableOver.mp hsatN)
    (Order.lt_succ_iff.mpr hI) v p hp
  refine ⟨y₀, fun φ hφ hφu ↦ ?_⟩
  let toPU : I ⊕ PUnit.{w + 1} → I ⊕ Unit := Sum.map id (fun _ ↦ ())
  let ψ : L.Formula (I ⊕ Unit) := Formula.relabel toPU φ
  have hψ_allow : m.allowsFormula ψ := allowsFormula_relabel m hφ toPU
  have hψ_u : ψ.Realize (Sum.elim u (fun _ : Unit ↦ x₀)) := by
    rw [Formula.realize_relabel]
    have hcomp : Sum.elim u (fun _ : Unit ↦ x₀) ∘ toPU =
        Sum.elim u (fun _ : PUnit.{w + 1} ↦ x₀) := by ext (_ | _) <;> rfl
    rwa [hcomp]
  have hψ_v := hy₀ ψ ⟨hψ_allow, hψ_u⟩
  rw [Formula.realize_relabel] at hψ_v
  have hcomp : Sum.elim v (fun _ : Unit ↦ y₀) ∘ toPU =
      Sum.elim v (fun _ : PUnit.{w + 1} ↦ y₀) := by ext (_ | _) <;> rfl
  rwa [hcomp] at hψ_v

private lemma tupleInv_back_step {M N : Type w} [L.Structure M] [L.Structure N]
    {lam : Cardinal.{w}} (hsatM : L.IsLambdaSaturated M (Order.succ lam))
    {m : MorphMode} (hm : m.needsBack = true) {I : Type w} (hI : #I ≤ lam)
    {u : I → M} {v : I → N} (hinv : TupleInv (L := L) m u v) (y₀ : N) :
    ∃ x₀ : M, TupleInv (L := L) m
      (Sum.elim u (fun _ : PUnit.{w + 1} ↦ x₀))
      (Sum.elim v (fun _ : PUnit.{w + 1} ↦ y₀)) := by
  cases m with
  | hom => simp [MorphMode.needsBack] at hm
  | equiv =>
    have hsymm : TupleInv (L := L) .equiv v u := fun φ _ hv ↦ by
      by_contra hnu
      exact (Formula.realize_not.mp (hinv φ.not trivial (Formula.realize_not.mpr hnu))) hv
    obtain ⟨x₀, hx₀⟩ := tupleInv_forth_step hsatM hI hsymm y₀
    refine ⟨x₀, fun φ _ hφu ↦ ?_⟩
    by_contra hnv
    exact (Formula.realize_not.mp (hx₀ φ.not trivial (Formula.realize_not.mpr hnv))) hφu
  | surjHom =>
    let q : Set (L.Formula (I ⊕ Unit)) :=
      { η | ∃ χ : L.Formula (I ⊕ Unit), χ.IsPositive ∧
          ¬ χ.Realize (Sum.elim v (fun _ : Unit ↦ y₀)) ∧ η = χ.not }
    have hq : L.IsFinitelySatisfiableOver u q := by
      rw [isFinitelySatisfiableOver_iff]
      intro s hs
      classical
      let pre : ∀ η ∈ s, L.Formula (I ⊕ Unit) := fun η hη ↦ Classical.choose (hs hη)
      let disj : L.Formula (I ⊕ Unit) :=
        Formula.iSup fun η : s ↦ pre η.1 η.2
      have hdisj_pos : disj.IsPositive :=
        BoundedFormula.IsPositive.iSup fun η ↦ (Classical.choose_spec (hs η.2)).1
      let univDisj : L.Formula I := (L.toBoundedFormula1 disj).all
      have huniv_pos : univDisj.IsPositive := (hdisj_pos.relabel _).all
      by_contra! hno
      have huniv_u : univDisj.Realize u := by
        rw [Formula.Realize, BoundedFormula.realize_all]
        intro x
        obtain ⟨η, hη, hηx⟩ := hno (fun _ : Unit ↦ x)
        have hpre := Classical.choose_spec (hs hη)
        rw [hpre.2.2, Formula.realize_not, not_not] at hηx
        have hdisj_x : disj.Realize (Sum.elim u (fun _ : Unit ↦ x)) :=
          Formula.realize_iSup.mpr ⟨⟨η, hη⟩, hηx⟩
        have hsnoc : (Fin.snoc (default : Fin 0 → M) x : Fin 1 → M) 0 = x := Fin.snoc_last _ _
        exact (L.realize_toBoundedFormula1 disj u (Fin.snoc default x)).mpr (hsnoc.symm ▸ hdisj_x)
      have huniv_v : univDisj.Realize v := hinv univDisj huniv_pos huniv_u
      rw [Formula.Realize, BoundedFormula.realize_all] at huniv_v
      have hdisj_y₀ : disj.Realize (Sum.elim v (fun _ : Unit ↦ y₀)) := by
        have hv₀ := (L.realize_toBoundedFormula1 disj v (Fin.snoc default y₀)).mp (huniv_v y₀)
        have hsnoc : (Fin.snoc (default : Fin 0 → N) y₀ : Fin 1 → N) 0 = y₀ := Fin.snoc_last _ _
        rwa [hsnoc] at hv₀
      obtain ⟨⟨η, hη⟩, hprey₀⟩ := Formula.realize_iSup.mp hdisj_y₀
      exact (Classical.choose_spec (hs hη)).2.1 hprey₀
    obtain ⟨x₀, hx₀⟩ := (isLambdaSaturated_iff_forall_isFinitelySatisfiableOver.mp hsatM)
      (Order.lt_succ_iff.mpr hI) u q hq
    refine ⟨x₀, fun φ hφ hφu ↦ ?_⟩
    by_contra hnv
    let toPU : I ⊕ PUnit.{w + 1} → I ⊕ Unit := Sum.map id (fun _ ↦ ())
    let χ : L.Formula (I ⊕ Unit) := Formula.relabel toPU φ
    have hχ_pos : χ.IsPositive := allowsFormula_relabel .surjHom hφ toPU
    have hχ_nv : ¬ χ.Realize (Sum.elim v (fun _ : Unit ↦ y₀)) := by
      rw [Formula.realize_relabel]
      have hcomp : Sum.elim v (fun _ : Unit ↦ y₀) ∘ toPU =
          Sum.elim v (fun _ : PUnit.{w + 1} ↦ y₀) := by ext (_ | _) <;> rfl
      rwa [hcomp]
    have hnot_u := hx₀ χ.not ⟨χ, hχ_pos, hχ_nv, rfl⟩
    rw [Formula.realize_not, Formula.realize_relabel] at hnot_u
    have hcomp : Sum.elim u (fun _ : Unit ↦ x₀) ∘ toPU =
        Sum.elim u (fun _ : PUnit.{w + 1} ↦ x₀) := by ext (_ | _) <;> rfl
    rw [hcomp] at hnot_u
    exact hnot_u hφu

private lemma exists_surjective_of_card_le {X Y : Type w} [Nonempty X] (h : #X ≤ #Y) :
    ∃ f : Y → X, Function.Surjective f := by
  obtain ⟨g⟩ := (Cardinal.le_def X Y).mp h
  exact ⟨Function.invFun g, Function.invFun_surjective g.injective⟩

private lemma tupleInv_of_finset_factor {M N : Type w} [L.Structure M] [L.Structure N]
    {m : MorphMode} {J : Type w} {u : J → M} {v : J → N}
    (h : ∀ s : Finset J, ∃ (K : Type w) (f : ↥s → K) (u' : K → M) (v' : K → N),
      TupleInv (L := L) m u' v' ∧ (∀ z : ↥s, u' (f z) = u z.1) ∧ (∀ z : ↥s, v' (f z) = v z.1)) :
    TupleInv (L := L) m u v := by
  intro φ hφ hφu
  classical
  let s : Finset J := BoundedFormula.freeVarFinset φ
  obtain ⟨K, f, u', v', hinv', hu', hv'⟩ := h s
  let φ₀ : L.Formula K := BoundedFormula.restrictFreeVar φ f
  have hφ₀_allow : m.allowsFormula φ₀ := allowsFormula_restrictFreeVar m hφ f
  have hu_eq : φ₀.Realize u' ↔ φ.Realize u := realize_restrictFreeVar_formula_aux φ f hu'
  have hv_eq : φ₀.Realize v' ↔ φ.Realize v := realize_restrictFreeVar_formula_aux φ f hv'
  exact hv_eq.mp (hinv' φ₀ hφ₀_allow (hu_eq.mpr hφu))

private lemma wf_chain_rel_factor {X Y : Type w} {τ : Type w} [LinearOrder τ] [WellFoundedLT τ]
    (Slot : τ → Type w)
    (Rel : ∀ {J : Type w}, (J → X) → (J → Y) → Prop)
    (hfin : ∀ {J : Type w} {x : J → X} {y : J → Y},
      (∀ s : Finset J, ∃ (K : Type w) (f : ↥s → K) (x' : K → X) (y' : K → Y),
        Rel x' y' ∧ (∀ z : ↥s, x' (f z) = x z.1) ∧ (∀ z : ↥s, y' (f z) = y z.1)) → Rel x y)
    (h_empty : Rel (PEmpty.elim : PEmpty.{w + 1} → X) PEmpty.elim)
    (slotX : ∀ α : τ, Slot α → X) (slotY : ∀ α : τ, Slot α → Y)
    (hstep : ∀ α : τ,
      Rel (fun p : (Σ β : { β : τ // β < α }, Slot β.1) ↦ slotX p.1.1 p.2)
          (fun p : (Σ β : { β : τ // β < α }, Slot β.1) ↦ slotY p.1.1 p.2) →
      Rel (Sum.elim (fun p : (Σ β : { β : τ // β < α }, Slot β.1) ↦ slotX p.1.1 p.2) (slotX α))
          (Sum.elim (fun p : (Σ β : { β : τ // β < α }, Slot β.1) ↦ slotY p.1.1 p.2)
            (slotY α))) :
    (∀ α : τ,
      Rel (fun p : (Σ β : { β : τ // β < α }, Slot β.1) ↦ slotX p.1.1 p.2)
          (fun p : (Σ β : { β : τ // β < α }, Slot β.1) ↦ slotY p.1.1 p.2)) ∧
    Rel (fun p : (Σ α : τ, Slot α) ↦ slotX p.1 p.2)
        (fun p : (Σ α : τ, Slot α) ↦ slotY p.1 p.2) := by
  classical
  let StepIdx (α : τ) := Σ β : { β : τ // β < α }, Slot β.1
  let uα (α : τ) : StepIdx α → X := fun p ↦ slotX p.1.1 p.2
  let vα (α : τ) : StepIdx α → Y := fun p ↦ slotY p.1.1 p.2
  have hall : ∀ α : τ, Rel (uα α) (vα α) := fun α ↦ by
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      refine hfin fun s ↦ ?_
      let sL : Finset { β : τ // β < α } := s.image Sigma.fst
      by_cases hne : sL.Nonempty
      · let β₀ : { β : τ // β < α } := sL.max' hne
        have hle : ∀ p : ↥s, p.1.1 ≤ β₀ := fun p ↦
          Finset.le_max' sL p.1.1 (Finset.mem_image_of_mem _ p.2)
        let mapZ : ↥s → StepIdx β₀.1 ⊕ Slot β₀.1 := fun p ↦
          if hlt : p.1.1 < β₀ then Sum.inl ⟨⟨p.1.1.1, hlt⟩, p.1.2⟩
          else
            have heq : p.1.1.1 = β₀.1 := congrArg Subtype.val (le_antisymm (hle p) (not_lt.mp hlt))
            Sum.inr (cast (by rw [heq]) p.1.2)
        refine ⟨StepIdx β₀.1 ⊕ Slot β₀.1, mapZ,
          Sum.elim (uα β₀.1) (slotX β₀.1), Sum.elim (vα β₀.1) (slotY β₀.1),
          hstep β₀.1 (ih β₀.1 β₀.2), fun ⟨⟨⟨β, hβ⟩, z⟩, hp⟩ ↦ ?_, fun ⟨⟨⟨β, hβ⟩, z⟩, hp⟩ ↦ ?_⟩
        · by_cases hlt : (⟨β, hβ⟩ : { γ : τ // γ < α }) < β₀
          · simp only [mapZ, dite_eq_left hlt, Sum.elim_inl, uα]
          · have heq : β = β₀.1 :=
              congrArg Subtype.val (le_antisymm (hle ⟨⟨⟨β, hβ⟩, z⟩, hp⟩) (not_lt.mp hlt))
            simp only [mapZ, dite_eq_right hlt, Sum.elim_inr]; subst heq; rfl
        · by_cases hlt : (⟨β, hβ⟩ : { γ : τ // γ < α }) < β₀
          · simp only [mapZ, dite_eq_left hlt, Sum.elim_inl, vα]
          · have heq : β = β₀.1 :=
              congrArg Subtype.val (le_antisymm (hle ⟨⟨⟨β, hβ⟩, z⟩, hp⟩) (not_lt.mp hlt))
            simp only [mapZ, dite_eq_right hlt, Sum.elim_inr]; subst heq; rfl
      · refine ⟨PEmpty.{w + 1}, fun p ↦ False.elim (hne ⟨p.1.1, Finset.mem_image_of_mem _ p.2⟩),
          PEmpty.elim, PEmpty.elim, h_empty,
          fun p ↦ False.elim (hne ⟨p.1.1, Finset.mem_image_of_mem _ p.2⟩),
          fun p ↦ False.elim (hne ⟨p.1.1, Finset.mem_image_of_mem _ p.2⟩)⟩
  refine ⟨hall, hfin fun s ↦ ?_⟩
  let sL : Finset τ := s.image Sigma.fst
  by_cases hne : sL.Nonempty
  · let α₀ : τ := sL.max' hne
    have hle : ∀ p : ↥s, p.1.1 ≤ α₀ := fun p ↦
      Finset.le_max' sL p.1.1 (Finset.mem_image_of_mem _ p.2)
    let mapZ : ↥s → StepIdx α₀ ⊕ Slot α₀ := fun p ↦
      if hlt : p.1.1 < α₀ then Sum.inl ⟨⟨p.1.1, hlt⟩, p.1.2⟩
      else
        have heq : p.1.1 = α₀ := le_antisymm (hle p) (not_lt.mp hlt)
        Sum.inr (cast (by rw [heq]) p.1.2)
    refine ⟨StepIdx α₀ ⊕ Slot α₀, mapZ,
      Sum.elim (uα α₀) (slotX α₀), Sum.elim (vα α₀) (slotY α₀),
      hstep α₀ (hall α₀), fun ⟨⟨α, z⟩, hp⟩ ↦ ?_, fun ⟨⟨α, z⟩, hp⟩ ↦ ?_⟩
    · by_cases hlt : α < α₀
      · simp only [mapZ, dite_eq_left hlt, Sum.elim_inl, uα]
      · have heq : α = α₀ := le_antisymm (hle ⟨⟨α, z⟩, hp⟩) (not_lt.mp hlt)
        simp only [mapZ, dite_eq_right hlt, Sum.elim_inr]; subst heq; rfl
    · by_cases hlt : α < α₀
      · simp only [mapZ, dite_eq_left hlt, Sum.elim_inl, vα]
      · have heq : α = α₀ := le_antisymm (hle ⟨⟨α, z⟩, hp⟩) (not_lt.mp hlt)
        simp only [mapZ, dite_eq_right hlt, Sum.elim_inr]; subst heq; rfl
  · refine ⟨PEmpty.{w + 1}, fun p ↦ False.elim (hne ⟨p.1.1, Finset.mem_image_of_mem _ p.2⟩),
      PEmpty.elim, PEmpty.elim, h_empty,
      fun p ↦ False.elim (hne ⟨p.1.1, Finset.mem_image_of_mem _ p.2⟩),
      fun p ↦ False.elim (hne ⟨p.1.1, Finset.mem_image_of_mem _ p.2⟩)⟩

private lemma extend_set_abstract {X Y : Type w}
    {lam : Cardinal.{w}} (hlam : ℵ₀ ≤ lam) {I₀ : Type w} (hI₀ : #I₀ ≤ lam)
    (Rel : ∀ {J : Type w}, (J → X) → (J → Y) → Prop)
    (hstep : ∀ {J : Type w}, #J ≤ lam → ∀ {x : J → X} {y : J → Y}, Rel x y → ∀ x₀ : X,
      ∃ y₀ : Y, Rel (Sum.elim x (fun _ : PUnit.{w + 1} ↦ x₀))
        (Sum.elim y (fun _ : PUnit.{w + 1} ↦ y₀)))
    (hfin : ∀ {J : Type w} {x : J → X} {y : J → Y},
      (∀ s : Finset J, ∃ (K : Type w) (f : ↥s → K) (x' : K → X) (y' : K → Y),
        Rel x' y' ∧ (∀ z : ↥s, x' (f z) = x z.1) ∧ (∀ z : ↥s, y' (f z) = y z.1)) → Rel x y)
    {x₀ : I₀ → X} {y₀ : I₀ → Y} (hRel₀ : Rel x₀ y₀) (P : Set X) (hP : #P ≤ lam) :
    ∃ (I₁ : Type w) (incl : I₀ → I₁) (x₁ : I₁ → X) (y₁ : I₁ → Y),
      #I₁ ≤ lam ∧ x₁ ∘ incl = x₀ ∧ y₁ ∘ incl = y₀ ∧ P ⊆ range x₁ ∧ Rel x₁ y₁ := by
  classical
  by_cases hPne : P.Nonempty
  · let τ := lam.ord.ToType
    have hτ_card : #τ = lam := Cardinal.mk_ord_toType lam
    have hτ_ord : (#τ).ord = @Ordinal.type τ (· < ·) inferInstance := by
      rw [hτ_card, Ordinal.type_toType]
    have _ : Nonempty τ :=
      Cardinal.mk_ne_zero_iff.mp (hτ_card ▸ (Cardinal.aleph0_pos.trans_le hlam).ne')
    have _ : Nonempty P := hPne.to_subtype
    obtain ⟨fP, hfP⟩ := exists_surjective_of_card_le (X := P) (Y := τ) (hτ_card ▸ hP)
    obtain ⟨dY, -⟩ := hstep hI₀ hRel₀ (fP (Classical.arbitrary τ)).1
    let StepIdx : τ → Type w := fun α ↦ I₀ ⊕ { β : τ // β < α }
    have hStepCard : ∀ α : τ, #(StepIdx α) ≤ lam := fun α ↦ by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      have hlt : #{ β : τ // β < α } < #τ := Cardinal.mk_Iio_lt α hτ_ord
      rw [hτ_card] at hlt
      exact (add_le_add hI₀ hlt.le).trans (Cardinal.add_eq_self hlam).le
    let xα : ∀ α : τ, StepIdx α → X := fun _ ↦ Sum.elim x₀ fun β ↦ (fP β.1).1
    let pickY : τ → Y := WellFoundedLT.fix fun α prev ↦
      let yα : StepIdx α → Y := Sum.elim y₀ fun β ↦ prev β.1 β.2
      if h : Rel (xα α) yα then Classical.choose (hstep (hStepCard α) h (fP α).1) else dY
    let yα : ∀ α : τ, StepIdx α → Y := fun _ ↦ Sum.elim y₀ fun β ↦ pickY β.1
    have hpick_eq : ∀ α : τ, pickY α =
        if h : Rel (xα α) (yα α) then Classical.choose (hstep (hStepCard α) h (fP α).1) else dY :=
      fun α ↦ WellFoundedLT.fix_eq _ α
    let Rel' : ∀ {J : Type w}, (J → X) → (J → Y) → Prop := fun {J} xs ys ↦
      Rel (Sum.elim x₀ xs) (Sum.elim y₀ ys)
    have hfin' : ∀ {J : Type w} {xs : J → X} {ys : J → Y},
        (∀ s : Finset J, ∃ (K : Type w) (f : ↥s → K) (x' : K → X) (y' : K → Y),
          Rel' x' y' ∧ (∀ z : ↥s, x' (f z) = xs z.1) ∧ (∀ z : ↥s, y' (f z) = ys z.1)) →
        Rel' xs ys := fun {J xs ys} hs ↦ hfin fun s ↦ by
      obtain ⟨K, f, x', y', hR', hx', hy'⟩ := hs (s.biUnion fun | Sum.inl _ => ∅ | Sum.inr j => {j})
      let fMap : ↥s → I₀ ⊕ K := fun z ↦ match h : z.1 with
        | Sum.inl i => Sum.inl i
        | Sum.inr j => Sum.inr (f ⟨j, Finset.mem_biUnion.mpr ⟨z.1, z.2, by simp [h]⟩⟩)
      refine ⟨I₀ ⊕ K, fMap, Sum.elim x₀ x', Sum.elim y₀ y', hR', fun ⟨z, _⟩ ↦ ?_,
        fun ⟨z, _⟩ ↦ ?_⟩
      · rcases z with i | j <;> [rfl; exact hx' _]
      · rcases z with i | j <;> [rfl; exact hy' _]
    have h_empty' : Rel' (PEmpty.elim : PEmpty.{w + 1} → X) PEmpty.elim := hfin fun s ↦ by
      let fMap : ↥s → I₀ := fun z ↦ match z.1 with
        | Sum.inl i => i
        | Sum.inr j => j.elim
      refine ⟨I₀, fMap, x₀, y₀, hRel₀, fun ⟨z, _⟩ ↦ ?_, fun ⟨z, _⟩ ↦ ?_⟩
      · rcases z with i | j <;> [rfl; exact j.elim]
      · rcases z with i | j <;> [rfl; exact j.elim]
    have hext := wf_chain_rel_factor (fun _ : τ ↦ PUnit.{w + 1}) Rel' hfin' h_empty'
      (fun α _ ↦ (fP α).1) (fun α _ ↦ pickY α) fun α hih ↦ by
      let mapS : StepIdx α → I₀ ⊕ (Σ β : { β : τ // β < α }, PUnit.{w + 1}) :=
        Sum.map id fun β ↦ ⟨β, PUnit.unit⟩
      have hRel_α : Rel (xα α) (yα α) := hfin fun s ↦
        ⟨_, fun z ↦ mapS z.1, _, _, hih, fun ⟨z, _⟩ ↦ by rcases z with _ | _ <;> rfl,
          fun ⟨z, _⟩ ↦ by rcases z with _ | _ <;> rfl⟩
      have hp : pickY α = Classical.choose (hstep (hStepCard α) hRel_α (fP α).1) :=
        (hpick_eq α).trans (dite_eq_left hRel_α)
      have hR := hp ▸ Classical.choose_spec (hstep (hStepCard α) hRel_α (fP α).1)
      exact hfin fun s ↦ by
        let mapE : (I₀ ⊕ ((Σ β : { β : τ // β < α }, PUnit.{w + 1}) ⊕ PUnit.{w + 1})) →
            StepIdx α ⊕ PUnit.{w + 1} := fun
          | Sum.inl i => Sum.inl (Sum.inl i)
          | Sum.inr (Sum.inl p) => Sum.inl (Sum.inr p.1)
          | Sum.inr (Sum.inr u) => Sum.inr u
        refine ⟨_, fun z ↦ mapE z.1, _, _, hR, fun ⟨z, _⟩ ↦ ?_, fun ⟨z, _⟩ ↦ ?_⟩ <;>
          rcases z with i | (p | u) <;> rfl
    let I₁ : Type w := I₀ ⊕ (Σ _ : τ, PUnit.{w + 1})
    have hI₁_card : #I₁ ≤ lam := by
      rw [Cardinal.mk_sum, Cardinal.mk_sigma, Cardinal.sum_const, Cardinal.mk_punit,
        Cardinal.lift_one, Cardinal.lift_id, Cardinal.lift_id, mul_one, Cardinal.lift_id, hτ_card]
      exact (add_le_add hI₀ le_rfl).trans (Cardinal.add_eq_self hlam).le
    have hP_sub : P ⊆ range (Sum.elim x₀ (fun p : (Σ α : τ, PUnit.{w + 1}) ↦ (fP p.1).1)) :=
      fun p hp ↦ let ⟨α, hα⟩ := hfP ⟨p, hp⟩; ⟨Sum.inr ⟨α, PUnit.unit⟩, congrArg Subtype.val hα⟩
    exact ⟨I₁, Sum.inl, _, _, hI₁_card, rfl, rfl, hP_sub, hext.2⟩
  · exact ⟨I₀, id, x₀, y₀, hI₀, rfl, rfl,
      (Set.not_nonempty_iff_eq_empty.mp hPne).symm ▸ empty_subset _, hRel₀⟩

private lemma extend_block_saturated {M N : Type w} [L.Structure M] [L.Structure N]
    {lam : Cardinal.{w}} (hlam : ℵ₀ ≤ lam)
    (hsatM : L.IsLambdaSaturated M (Order.succ lam))
    (hsatN : L.IsLambdaSaturated N (Order.succ lam))
    {m : MorphMode} {I₀ : Type w} (hI₀ : #I₀ ≤ lam)
    {u₀ : I₀ → M} {v₀ : I₀ → N} (hinv₀ : TupleInv (L := L) m u₀ v₀)
    (P : Set M) (hP : #P ≤ lam) (Q : Set N) (hQ : #Q ≤ lam) :
    ∃ (I₂ : Type w) (incl : I₀ → I₂) (u₂ : I₂ → M) (v₂ : I₂ → N),
      #I₂ ≤ lam ∧ u₂ ∘ incl = u₀ ∧ v₂ ∘ incl = v₀ ∧
      P ⊆ range u₂ ∧ (m.needsBack = true → Q ⊆ range v₂) ∧ TupleInv (L := L) m u₂ v₂ := by
  obtain ⟨I₁, incl₁, u₁, v₁, hI₁, hu₁, hv₁, hP₁, hinv₁⟩ :=
    extend_set_abstract hlam hI₀ (fun u v ↦ TupleInv (L := L) m u v)
      (fun hJ _ _ hinv x ↦ tupleInv_forth_step hsatN hJ hinv x)
      (fun h ↦ tupleInv_of_finset_factor h) hinv₀ P hP
  by_cases hm : m.needsBack = true
  · obtain ⟨I₂, incl₂, v₂, u₂, hI₂, hv₂, hu₂, hQ₂, hinv₂⟩ :=
      extend_set_abstract hlam hI₁ (fun v u ↦ TupleInv (L := L) m u v)
        (fun hJ _ _ hinv y ↦ tupleInv_back_step hsatM hm hJ hinv y)
        (fun h ↦ tupleInv_of_finset_factor fun s ↦ by
          obtain ⟨K, f, v', u', hinv', hv', hu'⟩ := h s
          exact ⟨K, f, u', v', hinv', hu', hv'⟩) hinv₁ Q hQ
    refine ⟨I₂, incl₂ ∘ incl₁, u₂, v₂, hI₂, ?_, ?_, ?_, fun _ ↦ hQ₂, hinv₂⟩
    · rw [← Function.comp_assoc, hu₂, hu₁]
    · rw [← Function.comp_assoc, hv₂, hv₁]
    · exact hP₁.trans (by rw [← hu₂]; exact range_comp_subset_range incl₂ u₂)
  · exact ⟨I₁, incl₁, u₁, v₁, hI₁, hu₁, hv₁, hP₁, fun h ↦ False.elim (hm h), hinv₁⟩

private lemma isLambdaSaturated_of_isSpecial_of_isRegular
    {M : Type w} [L.Structure M] (hM : L.IsSpecial M) (hreg : (#M).IsRegular) :
    L.IsLambdaSaturated M (#M) := by
  obtain ⟨_, B, hB_mono, hB_cov, hB_sat⟩ := hM
  rw [isLambdaSaturated_iff_forall_isFinitelySatisfiableOver]
  intro I hI a p hp
  have hex : ∀ i : I, ∃ lam : { c : Cardinal.{w} // c < #M }, a i ∈ B lam := fun i ↦ hB_cov (a i)
  let pick : I → { c : Cardinal.{w} // c < #M } := fun i ↦ Classical.choose (hex i)
  let c₀ : Cardinal.{w} := ⨆ i : I, (pick i).1
  have hc₀_lt : c₀ < #M :=
    Cardinal.iSup_lt_of_lt_cof_ord (hreg.cof_ord.symm ▸ hI) fun i ↦ (pick i).2
  let lam₀ : { c : Cardinal.{w} // c < #M } := ⟨max #I c₀, max_lt hI hc₀_lt⟩
  have hbdd : BddAbove (range fun i : I ↦ (pick i).1) := ⟨#M, fun _ ⟨i, hi⟩ ↦ hi ▸ (pick i).2.le⟩
  have ha_mem : ∀ i : I, a i ∈ B lam₀ := fun i ↦
    hB_mono (pick i) lam₀ ((le_ciSup hbdd i).trans (le_max_right _ _))
      (Classical.choose_spec (hex i))
  let a' : I → B lam₀ := fun i ↦ ⟨a i, ha_mem i⟩
  obtain ⟨c, hc⟩ := (isLambdaSaturated_iff_forall_isFinitelySatisfiableOver.mp (hB_sat lam₀))
    (Order.lt_succ_of_le (le_max_left #I c₀)) a' p
    (((B lam₀).subtype.isFinitelySatisfiableOver_unit_comp_iff a' p).mp hp)
  refine ⟨c.1, fun φ hφ ↦ ?_⟩
  have hreal := hc φ hφ
  have hcomp : (B lam₀).subtype ∘ Sum.elim a' (fun _ : Unit ↦ c) =
      Sum.elim a (fun _ : Unit ↦ c.1) := by ext (_ | _) <;> rfl
  rw [← hcomp]
  exact ((B lam₀).subtype.map_formula φ (Sum.elim a' (fun _ : Unit ↦ c))).mpr hreal

private lemma exists_surjective_tupleInv_of_isKappaSaturated_regular
    {A B : Type w} [L.Structure A] [L.Structure B]
    (hcard : #A = #B) (hinf : ℵ₀ ≤ #A)
    (hsatA : L.IsLambdaSaturated A (#A)) (hsatB : L.IsLambdaSaturated B (#B))
    (m : MorphMode) (himp : ∀ σ : L.Sentence, m.allowsFormula σ → A ⊨ σ → B ⊨ σ) :
    ∃ (I : Type w) (u : I → A) (v : I → B),
      Function.Surjective u ∧ (m.needsBack = true → Function.Surjective v) ∧
      TupleInv (L := L) m u v := by
  classical
  let κ : Cardinal.{w} := #A
  have hκB : #B = κ := hcard.symm
  let τ := κ.ord.ToType
  have hτ_card : #τ = κ := Cardinal.mk_ord_toType κ
  have hτ_ord : (#τ).ord = @Ordinal.type τ (· < ·) inferInstance := by
    rw [hτ_card, Ordinal.type_toType]
  have _ : Nonempty A := Cardinal.mk_ne_zero_iff.mp (Cardinal.aleph0_pos.trans_le hinf).ne'
  have _ : Nonempty B := Cardinal.mk_ne_zero_iff.mp (hκB ▸ (Cardinal.aleph0_pos.trans_le hinf).ne')
  obtain ⟨fA, hfA⟩ := exists_surjective_of_card_le (X := A) (Y := τ) hτ_card.symm.le
  obtain ⟨fB, hfB⟩ := exists_surjective_of_card_le (X := B) (Y := τ) (hκB ▸ hτ_card.symm.le)
  let Slot : τ → Type w := fun _ ↦ PUnit.{w + 1} ⊕ PUnit.{w + 1}
  let StepIdx : τ → Type w := fun α ↦ Σ β : { β : τ // β < α }, Slot β.1
  have hStepCard : ∀ α : τ, #(StepIdx α) < κ := fun α ↦ by
    rw [Cardinal.mk_sigma]
    have hlt_io : #{ β : τ // β < α } < κ := by
      have h := Cardinal.mk_Iio_lt α hτ_ord; rw [hτ_card] at h; exact h
    have hSlot : ∀ β : { β : τ // β < α }, #(Slot β.1) = (2 : Cardinal.{w}) := fun _ ↦ by
      rw [Cardinal.mk_sum, Cardinal.mk_punit, Cardinal.lift_one]; norm_num
    have hsum : Cardinal.sum (fun β : { β : τ // β < α } ↦ #(Slot β.1)) =
        #{ β : τ // β < α } * 2 := by
      simp_rw [hSlot]
      rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_two]
    rw [hsum]
    exact Cardinal.mul_lt_of_lt hinf hlt_io
      ((Cardinal.natCast_lt_aleph0 (n := 2)).trans_le hinf)
  let stepAB : ∀ α : τ, (StepIdx α → A) → (StepIdx α → B) →
      { p : (Slot α → A) × (Slot α → B) //
        p.1 (Sum.inl PUnit.unit) = fA α ∧
        (m.needsBack = true → p.2 (Sum.inr PUnit.unit) = fB α) } := fun α u v ↦
    if h : TupleInv (L := L) m u v then
      let h1 := tupleInv_forth_step (hsatB.mono (Order.succ_le_of_lt (hκB.symm ▸ hStepCard α)))
        le_rfl h (fA α)
      let y₀ := Classical.choose h1
      if hm : m.needsBack = true then
        have hCard1 : #(StepIdx α ⊕ PUnit.{w + 1}) < κ := by
          rw [Cardinal.mk_sum, Cardinal.mk_punit, Cardinal.lift_one, Cardinal.lift_id]
          exact Cardinal.add_lt_of_lt hinf (hStepCard α) (Cardinal.one_lt_aleph0.trans_le hinf)
        let h2 := tupleInv_back_step (hsatA.mono (Order.succ_le_of_lt hCard1)) hm
          le_rfl (Classical.choose_spec h1) (fB α)
        ⟨(Sum.elim (fun _ ↦ fA α) (fun _ ↦ Classical.choose h2),
          Sum.elim (fun _ ↦ y₀) (fun _ ↦ fB α)), rfl, fun _ ↦ rfl⟩
      else ⟨(fun _ ↦ fA α, fun _ ↦ y₀), rfl, fun hfalse ↦ False.elim (hm hfalse)⟩
    else ⟨(fun _ ↦ fA α, fun _ ↦ fB α), rfl, fun _ ↦ rfl⟩
  let pickPairs : ∀ α : τ, (Slot α → A) × (Slot α → B) :=
    WellFoundedLT.fix fun α prev ↦
      (stepAB α (fun p ↦ (prev p.1.1 p.1.2).1 p.2) (fun p ↦ (prev p.1.1 p.1.2).2 p.2)).1
  let uα : ∀ α : τ, StepIdx α → A := fun _ p ↦ (pickPairs p.1.1).1 p.2
  let vα : ∀ α : τ, StepIdx α → B := fun _ p ↦ (pickPairs p.1.1).2 p.2
  have hpick_eq : ∀ α : τ, pickPairs α = (stepAB α (uα α) (vα α)).1 :=
    fun α ↦ WellFoundedLT.fix_eq _ α
  have hpick_prop : ∀ α : τ, (pickPairs α).1 (Sum.inl PUnit.unit) = fA α ∧
      (m.needsBack = true → (pickPairs α).2 (Sum.inr PUnit.unit) = fB α) := fun α ↦ by
    rw [hpick_eq α]; exact (stepAB α (uα α) (vα α)).2
  have hext := wf_chain_rel_factor Slot (fun u v ↦ TupleInv (L := L) m u v)
    (fun h ↦ tupleInv_of_finset_factor h) (tupleInv_empty_of_sentence_imp himp _ _)
    (fun α ↦ (pickPairs α).1) (fun α ↦ (pickPairs α).2) fun α hih ↦ by
    rw [hpick_eq α]; dsimp only [stepAB]; rw [dite_eq_left hih]
    by_cases hm : m.needsBack = true
    · rw [dite_eq_left hm]
      let h1 := tupleInv_forth_step
        (hsatB.mono (Order.succ_le_of_lt (hκB.symm ▸ hStepCard α))) le_rfl hih (fA α)
      have hCard1 : #(StepIdx α ⊕ PUnit.{w + 1}) < κ := by
        rw [Cardinal.mk_sum, Cardinal.mk_punit, Cardinal.lift_one, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt hinf (hStepCard α) (Cardinal.one_lt_aleph0.trans_le hinf)
      let h2 := tupleInv_back_step
        (hsatA.mono (Order.succ_le_of_lt hCard1)) hm le_rfl (Classical.choose_spec h1) (fB α)
      intro φ hφ hφu
      let map2 : (StepIdx α ⊕ Slot α) → (StepIdx α ⊕ PUnit.{w + 1}) ⊕ PUnit.{w + 1} := fun
        | Sum.inl z => Sum.inl (Sum.inl z)
        | Sum.inr (Sum.inl u) => Sum.inl (Sum.inr u)
        | Sum.inr (Sum.inr u) => Sum.inr u
      have hcompU : Sum.elim (Sum.elim (uα α) (fun _ ↦ fA α)) (fun _ ↦ Classical.choose h2) ∘
          map2 = Sum.elim (uα α) (Sum.elim (fun _ ↦ fA α) (fun _ ↦ Classical.choose h2)) := by
        ext (z | (u | u)) <;> rfl
      have hcompV : Sum.elim (Sum.elim (vα α) (fun _ ↦ Classical.choose h1)) (fun _ ↦ fB α) ∘
          map2 = Sum.elim (vα α) (Sum.elim (fun _ ↦ Classical.choose h1) (fun _ ↦ fB α)) := by
        ext (z | (u | u)) <;> rfl
      rw [← hcompV, ← Formula.realize_relabel]
      exact Classical.choose_spec h2 (Formula.relabel map2 φ) (allowsFormula_relabel m hφ map2)
        (by rw [Formula.realize_relabel, hcompU]; exact hφu)
    · rw [dite_eq_right hm]
      let h1 := tupleInv_forth_step
        (hsatB.mono (Order.succ_le_of_lt (hκB.symm ▸ hStepCard α))) le_rfl hih (fA α)
      intro φ hφ hφu
      let map1 : (StepIdx α ⊕ Slot α) → StepIdx α ⊕ PUnit.{w + 1} :=
        fun | Sum.inl z => Sum.inl z | Sum.inr _ => Sum.inr PUnit.unit
      have hcompU : Sum.elim (uα α) (fun _ ↦ fA α) ∘ map1 = Sum.elim (uα α) (fun _ ↦ fA α) := by
        ext (z | (_ | _)) <;> rfl
      have hcompV : Sum.elim (vα α) (fun _ ↦ Classical.choose h1) ∘ map1 =
          Sum.elim (vα α) (fun _ ↦ Classical.choose h1) := by ext (z | (_ | _)) <;> rfl
      rw [← hcompV, ← Formula.realize_relabel]
      exact Classical.choose_spec h1 (Formula.relabel map1 φ) (allowsFormula_relabel m hφ map1)
        (by rw [Formula.realize_relabel, hcompU]; exact hφu)
  exact ⟨Σ α : τ, Slot α, fun p ↦ (pickPairs p.1).1 p.2, fun p ↦ (pickPairs p.1).2 p.2,
    fun a ↦ let ⟨α, hα⟩ := hfA a; ⟨⟨α, Sum.inl PUnit.unit⟩, ((hpick_prop α).1).trans hα⟩,
    fun hm b ↦ let ⟨α, hα⟩ := hfB b; ⟨⟨α, Sum.inr PUnit.unit⟩, ((hpick_prop α).2 hm).trans hα⟩,
    hext.2⟩

private lemma elementarySubstructure_nonempty {L : Language.{u, v}} {K : Type w}
    [L.Structure K] [Nonempty K] (S : L.ElementarySubstructure K) : Nonempty S := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  let φ : L.Formula (Fin 0) := (⊤ : L.BoundedFormula (Fin 0) 1).ex
  have hK : φ.Realize (Fin.elim0 : Fin 0 → K) := by
    simp only [φ, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_top]
    exact ⟨k₀, trivial⟩
  have hS : φ.Realize (Fin.elim0 : Fin 0 → S) := by
    have hel := S.isElementary φ Fin.elim0
    have hcomp : ((Subtype.val : S → K) ∘ (Fin.elim0 : Fin 0 → S)) = Fin.elim0 :=
      funext fun i ↦ i.elim0
    change φ.Realize (Subtype.val ∘ (Fin.elim0 : Fin 0 → S)) ↔ _ at hel
    rw [hcomp] at hel; exact hel.mp hK
  simp only [φ, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_top] at hS
  exact ⟨hS.choose⟩

private lemma exists_surjective_tupleInv_of_isSpecial_singular
    {L : Language.{u, v}} {A B : Type w} [L.Structure A] [L.Structure B]
    (hA : L.IsSpecial A) (hB : L.IsSpecial B) (hcard : #A = #B) (hsing : (#A).IsSingular)
    (m : MorphMode) (himp : ∀ σ : L.Sentence, m.allowsFormula σ → A ⊨ σ → B ⊨ σ) :
    ∃ (I : Type w) (u : I → A) (v : I → B),
      Function.Surjective u ∧ (m.needsBack = true → Function.Surjective v) ∧
      TupleInv (L := L) m u v := by
  classical
  let κ : Cardinal.{w} := #A
  have hκB : #B = κ := hcard.symm
  have _ : Infinite A := hA.infinite; have _ : Infinite B := hB.infinite
  have hκ_inf : ℵ₀ ≤ κ := Cardinal.aleph0_le_mk A
  obtain ⟨_, BA, hBA_mono, hBA_cov, hBA_sat⟩ := hA
  obtain ⟨_, BB, hBB_mono, hBB_cov, hBB_sat⟩ := hB
  let γ : Type w := κ.ord.cof.ord.ToType
  have hγ_card : #γ = κ.ord.cof := Cardinal.mk_ord_toType _
  have hγ_lt : #γ < κ := hγ_card ▸ hsing.cof_ord_lt
  have hγ_reg : (#γ).IsRegular := hγ_card ▸ Cardinal.isRegular_cof (Cardinal.isSuccLimit_ord hκ_inf)
  have _ : Nonempty γ := Cardinal.mk_ne_zero_iff.mp hγ_reg.ne_zero
  obtain ⟨S, hS_cof, hS_card⟩ := Order.exists_cof_eq κ.ord.ToType
  let τ := κ.ord.ToType
  have hτ_card : #τ = κ := Cardinal.mk_ord_toType κ
  have hτ_ord : (#τ).ord = @Ordinal.type τ (· < ·) inferInstance := by
    rw [hτ_card, Ordinal.type_toType]
  have _ : Nonempty τ :=
    Cardinal.mk_ne_zero_iff.mp (hτ_card ▸ (Cardinal.aleph0_pos.trans_le hκ_inf).ne')
  have _ : Nonempty S := let ⟨s, hs, _⟩ := hS_cof (Classical.arbitrary τ); ⟨⟨s, hs⟩⟩
  have hS_le : #S ≤ #γ := by rw [hS_card, Ordinal.cof_toType, hγ_card]
  obtain ⟨fS, hfS⟩ := exists_surjective_of_card_le hS_le
  let cofOrd : γ → τ := fun ξ ↦ (fS ξ).1
  have hcofOrd : ∀ α : τ, ∃ ξ : γ, α ≤ cofOrd ξ := fun α ↦
    let ⟨s, hs, hαs⟩ := hS_cof α; let ⟨ξ, hξ⟩ := hfS ⟨s, hs⟩; ⟨ξ, by simpa [cofOrd, hξ] using hαs⟩
  let μ : γ → Cardinal.{w} := fun ξ ↦ max (max ℵ₀ #γ) #{ α : τ // α < cofOrd ξ }
  have hℵ₀_lt : ℵ₀ < κ := (Cardinal.aleph0_lt_aleph_one.trans_le
    (Cardinal.aleph_le_aleph.mpr Ordinal.one_lt_omega0.le)).trans_le hsing.aleph_omega0_le
  have hμ_lt : ∀ ξ : γ, μ ξ < κ := fun ξ ↦
    max_lt (max_lt hℵ₀_lt hγ_lt)
      (by have h := Cardinal.mk_Iio_lt (cofOrd ξ) hτ_ord; rwa [hτ_card] at h)
  have hIic_lt : ∀ ξ : γ, #{ ζ : γ // ζ ≤ ξ } < #γ := fun ξ ↦ by
    have hγ_ord : (#γ).ord = @Ordinal.type γ (· < ·) inferInstance := by
      rw [hγ_card, Ordinal.type_toType]
    have hsub : { ζ : γ // ζ ≤ ξ } ≃ { ζ : γ // ζ < ξ } ⊕ PUnit.{w + 1} :=
      { toFun := fun ζ ↦ if h : ζ.1 < ξ then Sum.inl ⟨ζ.1, h⟩ else Sum.inr PUnit.unit
        invFun := fun | Sum.inl ζ => ⟨ζ.1, ζ.2.le⟩ | Sum.inr _ => ⟨ξ, le_rfl⟩
        left_inv := fun ζ ↦ by
          by_cases h : ζ.1 < ξ
          · simp [h]
          · ext; simp [le_antisymm ζ.2 (not_lt.mp h)]
        right_inv := fun | Sum.inl ζ => by simp [ζ.2] | Sum.inr _ => by simp }
    rw [Cardinal.mk_congr hsub, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.mk_punit,
      Cardinal.lift_one]
    exact Cardinal.add_lt_of_lt hγ_reg.aleph0_le (Cardinal.mk_Iio_lt ξ hγ_ord)
      (Cardinal.one_lt_aleph0.trans_le hγ_reg.aleph0_le)
  let ν : γ → Cardinal.{w} := fun ξ ↦ ⨆ ζ : { ζ : γ // ζ ≤ ξ }, μ ζ.1
  have hbdd_ν : ∀ ξ : γ, BddAbove (range fun ζ : { ζ : γ // ζ ≤ ξ } ↦ μ ζ.1) := fun _ ↦
    ⟨κ, fun _ ⟨ζ, hζ⟩ ↦ hζ ▸ (hμ_lt ζ.1).le⟩
  have hν_mono : ∀ {ξ₁ ξ₂ : γ}, ξ₁ ≤ ξ₂ → ν ξ₁ ≤ ν ξ₂ := fun hle ↦
    ciSup_le' fun ζ ↦ le_ciSup (hbdd_ν _) ⟨ζ.1, ζ.2.trans hle⟩
  have hμ_le_ν : ∀ ξ : γ, μ ξ ≤ ν ξ := fun ξ ↦ le_ciSup (hbdd_ν ξ) ⟨ξ, le_rfl⟩
  have hν_inf : ∀ ξ : γ, ℵ₀ ≤ ν ξ :=
    fun ξ ↦ ((le_max_left _ _).trans (le_max_left _ _)).trans (hμ_le_ν ξ)
  have hγ_le_ν : ∀ ξ : γ, #γ ≤ ν ξ :=
    fun ξ ↦ ((le_max_right _ _).trans (le_max_left _ _)).trans (hμ_le_ν ξ)
  have hν_lt : ∀ ξ : γ, ν ξ < κ := fun ξ ↦
    Cardinal.iSup_lt_of_lt_cof_ord (by rw [hγ_card] at hIic_lt; exact hIic_lt ξ) fun ζ ↦ hμ_lt ζ.1
  let _ : Nonempty A := Infinite.nonempty A; let _ : Nonempty B := Infinite.nonempty B
  obtain ⟨fA, hfA⟩ := exists_surjective_of_card_le (X := A) (Y := τ) hτ_card.symm.le
  obtain ⟨fB, hfB⟩ := exists_surjective_of_card_le (X := B) (Y := τ) (hκB ▸ hτ_card.symm.le)
  let PA : γ → Set A := fun ξ ↦
    (BA ⟨ν ξ, hν_lt ξ⟩ : Set A) ∩ { a : A | ∃ α < cofOrd ξ, fA α = a }
  let QB : γ → Set B := fun ξ ↦
    (BB ⟨ν ξ, hκB.symm ▸ hν_lt ξ⟩ : Set B) ∩ { b : B | ∃ α < cofOrd ξ, fB α = b }
  have hPA_card : ∀ ξ : γ, #(PA ξ) ≤ ν ξ := fun ξ ↦ by
    have hsub : PA ξ ⊆ (fun β : { α : τ // α < cofOrd ξ } ↦ fA β.1) '' univ := by
      rintro a ⟨_, α, hα, rfl⟩; exact ⟨⟨α, hα⟩, mem_univ _, rfl⟩
    exact ((Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_image_le.trans (by simp))).trans
      ((le_max_right _ _).trans (hμ_le_ν ξ))
  have hQB_card : ∀ ξ : γ, #(QB ξ) ≤ ν ξ := fun ξ ↦ by
    have hsub : QB ξ ⊆ (fun β : { α : τ // α < cofOrd ξ } ↦ fB β.1) '' univ := by
      rintro b ⟨_, α, hα, rfl⟩; exact ⟨⟨α, hα⟩, mem_univ _, rfl⟩
    exact ((Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_image_le.trans (by simp))).trans
      ((le_max_right _ _).trans (hμ_le_ν ξ))
  have hex_cof_bound : ∀ (lam : Cardinal.{w}), lam < κ → ∀ α : τ, ∃ ξ : γ,
      lam ≤ ν ξ ∧ α < cofOrd ξ := fun lam hlam α ↦ by
    have hsucc_lt : Order.succ lam < κ := by
      rcases lt_or_ge lam ℵ₀ with hfin | _
      · exact (Order.succ_le_of_lt (hfin.trans Cardinal.aleph0_lt_aleph_one)).trans_lt
          (Cardinal.aleph_lt_aleph.mpr Ordinal.one_lt_omega0 |>.trans_le hsing.aleph_omega0_le)
      · exact hsing.isSuccLimit.succ_lt hlam
    have hord_lt : (Order.succ lam).ord < κ.ord := Cardinal.ord_lt_ord.mpr hsucc_lt
    let α₁ : τ :=
      Ordinal.enum (α := τ) (· < ·) ⟨(Order.succ lam).ord, by rwa [Ordinal.type_toType]⟩
    have hα₁_card : #{ β : τ // β < α₁ } = Order.succ lam := by
      have hct : (Ordinal.typein (· < · : τ → τ → Prop) α₁).card = #{ β : τ // β < α₁ } :=
        Ordinal.card_typein _
      have hte : Ordinal.typein (· < · : τ → τ → Prop) α₁ = (Order.succ lam).ord :=
        Ordinal.typein_enum (· < · : τ → τ → Prop) (by rwa [Ordinal.type_toType])
      rw [← hct, hte, Cardinal.card_ord]
    let α₂ : τ := max α α₁
    have hnot_top : ∃ α₃ : τ, α₂ < α₃ := by
      by_contra! hmax
      have hle_top : #τ ≤ #{ β : τ // β ≤ α₂ } :=
        Cardinal.mk_le_of_injective (f := fun β : τ ↦ (⟨β, hmax β⟩ : { β : τ // β ≤ α₂ }))
          fun _ _ h ↦ congrArg Subtype.val h
      have hlt_top : #{ β : τ // β ≤ α₂ } < #τ := by
        have hsub : { β : τ // β ≤ α₂ } ≃ { β : τ // β < α₂ } ⊕ PUnit.{w + 1} :=
          { toFun := fun β ↦ if h : β.1 < α₂ then Sum.inl ⟨β.1, h⟩ else Sum.inr PUnit.unit
            invFun := fun | Sum.inl β => ⟨β.1, β.2.le⟩ | Sum.inr _ => ⟨α₂, le_rfl⟩
            left_inv := fun β ↦ by
              by_cases h : β.1 < α₂
              · simp [h]
              · ext; simp [le_antisymm β.2 (not_lt.mp h)]
            right_inv := fun | Sum.inl β => by simp [β.2] | Sum.inr _ => by simp }
        rw [Cardinal.mk_congr hsub, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.mk_punit,
          Cardinal.lift_one]
        exact Cardinal.add_lt_of_lt (hτ_card.symm ▸ hκ_inf) (Cardinal.mk_Iio_lt α₂ hτ_ord)
          (Cardinal.one_lt_aleph0.trans_le (hτ_card.symm ▸ hκ_inf))
      exact not_lt_of_ge hle_top hlt_top
    obtain ⟨α₃, hα₃⟩ := hnot_top
    obtain ⟨ξ, hξ⟩ := hcofOrd α₃
    refine ⟨ξ, ?_, (le_max_left α α₁).trans_lt (hα₃.trans_le hξ)⟩
    have hinj : Function.Injective (fun β : { β : τ // β < α₁ } ↦
        (⟨β.1, lt_trans (lt_of_lt_of_le β.2 (le_max_right α α₁)) (hα₃.trans_le hξ)⟩ :
          { β : τ // β < cofOrd ξ })) := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    exact (Order.le_succ lam).trans
      ((hα₁_card ▸ Cardinal.mk_le_of_injective hinj).trans ((le_max_right _ _).trans (hμ_le_ν ξ)))
  have hPA_cov : ∀ a : A, ∃ ξ : γ, a ∈ PA ξ := fun a ↦ by
    obtain ⟨lam, ha_mem⟩ := hBA_cov a; obtain ⟨α, rfl⟩ := hfA a
    obtain ⟨ξ, hlam_le, hα_lt⟩ := hex_cof_bound lam.1 lam.2 α
    exact ⟨ξ, hBA_mono lam ⟨ν ξ, hν_lt ξ⟩ hlam_le ha_mem, α, hα_lt, rfl⟩
  have hQB_cov : ∀ b : B, ∃ ξ : γ, b ∈ QB ξ := fun b ↦ by
    obtain ⟨lam, hb_mem⟩ := hBB_cov b; obtain ⟨α, rfl⟩ := hfB b
    obtain ⟨ξ, hlam_le, hα_lt⟩ := hex_cof_bound lam.1 (hκB ▸ lam.2) α
    exact ⟨ξ, hBB_mono lam ⟨ν ξ, hκB.symm ▸ hν_lt ξ⟩ hlam_le hb_mem, α, hα_lt, rfl⟩
  let Slot : γ → Type w := fun ξ ↦ (ν ξ).ord.ToType ⊕ (ν ξ).ord.ToType
  have hSlotCard : ∀ ξ : γ, #(Slot ξ) = ν ξ := fun ξ ↦ by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.mk_ord_toType, Cardinal.add_eq_self (hν_inf ξ)]
  let StepIdx : γ → Type w := fun ξ ↦ Σ η : { η : γ // η < ξ }, Slot η.1
  have hStepCard : ∀ ξ : γ, #(StepIdx ξ) ≤ ν ξ := fun ξ ↦ by
    rw [Cardinal.mk_sigma]
    have hle_sum : Cardinal.sum (fun η : { η : γ // η < ξ } ↦ #(Slot η.1)) ≤
        Cardinal.sum (fun _ : { η : γ // η < ξ } ↦ ν ξ) :=
      Cardinal.sum_le_sum _ _ fun η ↦ (hSlotCard η.1).symm ▸ hν_mono η.2.le
    refine hle_sum.trans ?_
    rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul' ((Cardinal.mk_subtype_le _).trans (hγ_le_ν ξ)) le_rfl).trans
      (Cardinal.mul_eq_self (hν_inf ξ)).le
  have hex_PA : ∀ ξ : γ, ∃ gA : (ν ξ).ord.ToType → A, PA ξ ⊆ range gA ∧
      range gA ⊆ (BA ⟨ν ξ, hν_lt ξ⟩ : Set A) := fun ξ ↦ by
    by_cases hne : (PA ξ).Nonempty
    · have _ : Nonempty (PA ξ) := hne.to_subtype
      have hle : #(PA ξ) ≤ #(ν ξ).ord.ToType := by rw [Cardinal.mk_ord_toType]; exact hPA_card ξ
      obtain ⟨g, hg⟩ := exists_surjective_of_card_le hle
      exact ⟨fun i ↦ (g i).1, fun a ha ↦ let ⟨i, hi⟩ := hg ⟨a, ha⟩; ⟨i, congrArg Subtype.val hi⟩,
        fun _ ⟨i, hi⟩ ↦ hi ▸ (g i).2.1⟩
    · obtain ⟨a₀⟩ := elementarySubstructure_nonempty (BA ⟨ν ξ, hν_lt ξ⟩)
      refine ⟨fun _ ↦ a₀.1, fun a ha ↦ False.elim (hne ⟨a, ha⟩), ?_⟩
      rintro _ ⟨_, rfl⟩; exact a₀.2
  have hex_QB : ∀ ξ : γ, ∃ gB : (ν ξ).ord.ToType → B, QB ξ ⊆ range gB ∧
      range gB ⊆ (BB ⟨ν ξ, hκB.symm ▸ hν_lt ξ⟩ : Set B) := fun ξ ↦ by
    by_cases hne : (QB ξ).Nonempty
    · have _ : Nonempty (QB ξ) := hne.to_subtype
      have hle : #(QB ξ) ≤ #(ν ξ).ord.ToType := by rw [Cardinal.mk_ord_toType]; exact hQB_card ξ
      obtain ⟨g, hg⟩ := exists_surjective_of_card_le hle
      exact ⟨fun i ↦ (g i).1, fun b hb ↦ let ⟨i, hi⟩ := hg ⟨b, hb⟩; ⟨i, congrArg Subtype.val hi⟩,
        fun _ ⟨i, hi⟩ ↦ hi ▸ (g i).2.1⟩
    · obtain ⟨b₀⟩ := elementarySubstructure_nonempty (BB ⟨ν ξ, hκB.symm ▸ hν_lt ξ⟩)
      refine ⟨fun _ ↦ b₀.1, fun b hb ↦ False.elim (hne ⟨b, hb⟩), ?_⟩
      rintro _ ⟨_, rfl⟩; exact b₀.2
  let gA : ∀ ξ : γ, (ν ξ).ord.ToType → A := fun ξ ↦ Classical.choose (hex_PA ξ)
  let gB : ∀ ξ : γ, (ν ξ).ord.ToType → B := fun ξ ↦ Classical.choose (hex_QB ξ)
  have hgA_spec := fun ξ ↦ Classical.choose_spec (hex_PA ξ)
  have hgB_spec := fun ξ ↦ Classical.choose_spec (hex_QB ξ)
  have hstepBlock : ∀ (ξ : γ) (u₀ : StepIdx ξ → A) (v₀ : StepIdx ξ → B),
      range u₀ ⊆ (BA ⟨ν ξ, hν_lt ξ⟩ : Set A) →
      range v₀ ⊆ (BB ⟨ν ξ, hκB.symm ▸ hν_lt ξ⟩ : Set B) →
      TupleInv (L := L) m u₀ v₀ →
      ∃ (uSlot : Slot ξ → A) (vSlot : Slot ξ → B),
        range uSlot ⊆ (BA ⟨ν ξ, hν_lt ξ⟩ : Set A) ∧
        range vSlot ⊆ (BB ⟨ν ξ, hκB.symm ▸ hν_lt ξ⟩ : Set B) ∧
        PA ξ ⊆ range uSlot ∧ (m.needsBack = true → QB ξ ⊆ range vSlot) ∧
        TupleInv (L := L) m (Sum.elim u₀ uSlot) (Sum.elim v₀ vSlot) :=
    fun ξ u₀ v₀ hu₀ hv₀ hinv₀ ↦ by
    let u₀' : StepIdx ξ → BA ⟨ν ξ, hν_lt ξ⟩ := fun z ↦ ⟨u₀ z, hu₀ ⟨z, rfl⟩⟩
    let v₀' : StepIdx ξ → BB ⟨ν ξ, hκB.symm ▸ hν_lt ξ⟩ := fun z ↦ ⟨v₀ z, hv₀ ⟨z, rfl⟩⟩
    have hinv' : TupleInv (L := L) m u₀' v₀' :=
      (tupleInv_comp_elementary (BA ⟨ν ξ, hν_lt ξ⟩).subtype
        (BB ⟨ν ξ, hκB.symm ▸ hν_lt ξ⟩).subtype).mp hinv₀
    let P' : Set (BA ⟨ν ξ, hν_lt ξ⟩) := range fun i ↦ ⟨gA ξ i, (hgA_spec ξ).2 ⟨i, rfl⟩⟩
    let Q' : Set (BB ⟨ν ξ, hκB.symm ▸ hν_lt ξ⟩) :=
      range fun i ↦ ⟨gB ξ i, (hgB_spec ξ).2 ⟨i, rfl⟩⟩
    obtain ⟨I₂, incl, u₂, v₂, hI₂_card, hu₂_incl, hv₂_incl, hP₂, hQ₂, hinv₂⟩ :=
      extend_block_saturated (hν_inf ξ) (hBA_sat ⟨ν ξ, hν_lt ξ⟩)
        (hBB_sat ⟨ν ξ, hκB.symm ▸ hν_lt ξ⟩) (hStepCard ξ) hinv'
        P' (Cardinal.mk_range_le.trans (Cardinal.mk_ord_toType (ν ξ)).le)
        Q' (Cardinal.mk_range_le.trans (Cardinal.mk_ord_toType (ν ξ)).le)
    have _ : Nonempty (ν ξ).ord.ToType := Cardinal.mk_ne_zero_iff.mp
      (by rw [Cardinal.mk_ord_toType]; exact (Cardinal.aleph0_pos.trans_le (hν_inf ξ)).ne')
    have _ : Nonempty I₂ := by
      by_contra hemp; rw [not_nonempty_iff] at hemp
      exact IsEmpty.elim hemp (hP₂ ⟨Classical.arbitrary (ν ξ).ord.ToType, rfl⟩).choose
    obtain ⟨eSlot, heSlot⟩ := exists_surjective_of_card_le
      (X := I₂) (Y := Slot ξ) (by rw [hSlotCard]; exact hI₂_card)
    let uSlot : Slot ξ → A := fun z ↦ (u₂ (eSlot z) : A)
    let vSlot : Slot ξ → B := fun z ↦ (v₂ (eSlot z) : B)
    refine ⟨uSlot, vSlot, ?_, ?_, fun a ha ↦ ?_, fun hm b hb ↦ ?_, ?_⟩
    · rintro _ ⟨z, rfl⟩; exact (u₂ (eSlot z)).2
    · rintro _ ⟨z, rfl⟩; exact (v₂ (eSlot z)).2
    · obtain ⟨i, hi⟩ := (hgA_spec ξ).1 ha; obtain ⟨j, hj⟩ := hP₂ ⟨i, rfl⟩
      obtain ⟨z, rfl⟩ := heSlot j; exact ⟨z, (congrArg Subtype.val hj).trans hi⟩
    · obtain ⟨i, hi⟩ := (hgB_spec ξ).1 hb; obtain ⟨j, hj⟩ := hQ₂ hm ⟨i, rfl⟩
      obtain ⟨z, rfl⟩ := heSlot j; exact ⟨z, (congrArg Subtype.val hj).trans hi⟩
    · have hinv₂' : TupleInv (L := L) m (fun j ↦ (u₂ j : A)) (fun j ↦ (v₂ j : B)) :=
        (tupleInv_comp_elementary (BA ⟨ν ξ, hν_lt ξ⟩).subtype
          (BB ⟨ν ξ, hκB.symm ▸ hν_lt ξ⟩).subtype).mpr hinv₂
      intro φ hφ hφu
      let mapZ : (StepIdx ξ ⊕ Slot ξ) → I₂ := Sum.elim incl eSlot
      have hcompU : (fun j ↦ (u₂ j : A)) ∘ mapZ = Sum.elim u₀ uSlot := by
        ext (z | z); exacts [congrArg Subtype.val (congrFun hu₂_incl z), rfl]
      have hcompV : (fun j ↦ (v₂ j : B)) ∘ mapZ = Sum.elim v₀ vSlot := by
        ext (z | z); exacts [congrArg Subtype.val (congrFun hv₂_incl z), rfl]
      rw [← hcompV, ← Formula.realize_relabel]
      exact hinv₂' (Formula.relabel mapZ φ) (allowsFormula_relabel m hφ mapZ)
        (by rw [Formula.realize_relabel, hcompU]; exact hφu)
  let defA : ∀ ξ : γ, Slot ξ → A := fun ξ ↦ Sum.elim (gA ξ) (gA ξ)
  let defB : ∀ ξ : γ, Slot ξ → B := fun ξ ↦ Sum.elim (gB ξ) (gB ξ)
  let pickSlot : ∀ ξ : γ, (Slot ξ → A) × (Slot ξ → B) := WellFoundedLT.fix fun ξ prev ↦
    let u₀ : StepIdx ξ → A := fun p ↦ (prev p.1.1 p.1.2).1 p.2
    let v₀ : StepIdx ξ → B := fun p ↦ (prev p.1.1 p.1.2).2 p.2
    if h : range u₀ ⊆ (BA ⟨ν ξ, hν_lt ξ⟩ : Set A) ∧
        range v₀ ⊆ (BB ⟨ν ξ, hκB.symm ▸ hν_lt ξ⟩ : Set B) ∧ TupleInv (L := L) m u₀ v₀ then
      let ex := hstepBlock ξ u₀ v₀ h.1 h.2.1 h.2.2
      (Classical.choose ex, Classical.choose (Classical.choose_spec ex))
    else (defA ξ, defB ξ)
  let u₀ : ∀ ξ : γ, StepIdx ξ → A := fun _ p ↦ (pickSlot p.1.1).1 p.2
  let v₀ : ∀ ξ : γ, StepIdx ξ → B := fun _ p ↦ (pickSlot p.1.1).2 p.2
  have hpick_eq : ∀ ξ : γ, pickSlot ξ =
      if h : range (u₀ ξ) ⊆ (BA ⟨ν ξ, hν_lt ξ⟩ : Set A) ∧
          range (v₀ ξ) ⊆ (BB ⟨ν ξ, hκB.symm ▸ hν_lt ξ⟩ : Set B) ∧
          TupleInv (L := L) m (u₀ ξ) (v₀ ξ) then
        let ex := hstepBlock ξ (u₀ ξ) (v₀ ξ) h.1 h.2.1 h.2.2
        (Classical.choose ex, Classical.choose (Classical.choose_spec ex))
      else (defA ξ, defB ξ) := fun ξ ↦ WellFoundedLT.fix_eq _ ξ
  have hrange : ∀ ξ : γ,
      range (u₀ ξ) ⊆ (BA ⟨ν ξ, hν_lt ξ⟩ : Set A) ∧
      range (v₀ ξ) ⊆ (BB ⟨ν ξ, hκB.symm ▸ hν_lt ξ⟩ : Set B) ∧
      TupleInv (L := L) m (u₀ ξ) (v₀ ξ) ∧
      range (pickSlot ξ).1 ⊆ (BA ⟨ν ξ, hν_lt ξ⟩ : Set A) ∧
      range (pickSlot ξ).2 ⊆ (BB ⟨ν ξ, hκB.symm ▸ hν_lt ξ⟩ : Set B) ∧
      PA ξ ⊆ range (pickSlot ξ).1 ∧ (m.needsBack = true → QB ξ ⊆ range (pickSlot ξ).2) ∧
      TupleInv (L := L) m (Sum.elim (u₀ ξ) (pickSlot ξ).1)
        (Sum.elim (v₀ ξ) (pickSlot ξ).2) := fun ξ ↦ by
    induction ξ using WellFoundedLT.induction with
    | ind ξ ih =>
      have hu₀ : range (u₀ ξ) ⊆ (BA ⟨ν ξ, hν_lt ξ⟩ : Set A) := by
        rintro _ ⟨⟨η, z⟩, rfl⟩
        exact hBA_mono ⟨ν η.1, hν_lt η.1⟩ ⟨ν ξ, hν_lt ξ⟩ (hν_mono η.2.le)
          ((ih η.1 η.2).2.2.2.1 ⟨z, rfl⟩)
      have hv₀ : range (v₀ ξ) ⊆ (BB ⟨ν ξ, hκB.symm ▸ hν_lt ξ⟩ : Set B) := by
        rintro _ ⟨⟨η, z⟩, rfl⟩
        exact hBB_mono ⟨ν η.1, hκB.symm ▸ hν_lt η.1⟩ ⟨ν ξ, hκB.symm ▸ hν_lt ξ⟩
          (hν_mono η.2.le) ((ih η.1 η.2).2.2.2.2.1 ⟨z, rfl⟩)
      have hinv₀ : TupleInv (L := L) m (u₀ ξ) (v₀ ξ) := tupleInv_of_finset_factor fun s ↦ by
        let sLeft : Finset { η : γ // η < ξ } := s.image Sigma.fst
        by_cases hne : sLeft.Nonempty
        · let η₀ : { η : γ // η < ξ } := sLeft.max' hne
          have hle : ∀ p : ↥s, p.1.1 ≤ η₀ :=
            fun p ↦ Finset.le_max' sLeft p.1.1 (Finset.mem_image_of_mem _ p.2)
          let mapZ : ↥s → StepIdx η₀.1 ⊕ Slot η₀.1 := fun p ↦
            if hlt : p.1.1 < η₀ then Sum.inl ⟨⟨p.1.1.1, hlt⟩, p.1.2⟩
            else Sum.inr (cast
              (by rw [congrArg Subtype.val (le_antisymm (hle p) (not_lt.mp hlt))]) p.1.2)
          refine ⟨StepIdx η₀.1 ⊕ Slot η₀.1, mapZ,
            Sum.elim (u₀ η₀.1) (pickSlot η₀.1).1, Sum.elim (v₀ η₀.1) (pickSlot η₀.1).2,
            (ih η₀.1 η₀.2).2.2.2.2.2.2.2, fun ⟨⟨⟨η, hη⟩, z⟩, hp⟩ ↦ ?_,
            fun ⟨⟨⟨η, hη⟩, z⟩, hp⟩ ↦ ?_⟩
          · by_cases hlt : (⟨η, hη⟩ : { ζ : γ // ζ < ξ }) < η₀
            · simp only [mapZ, dite_eq_left hlt, Sum.elim_inl, u₀]
            · have heq : η = η₀.1 := congrArg Subtype.val
                (le_antisymm (hle ⟨⟨⟨η, hη⟩, z⟩, hp⟩) (not_lt.mp hlt))
              simp only [mapZ, dite_eq_right hlt, Sum.elim_inr]; subst heq; rfl
          · by_cases hlt : (⟨η, hη⟩ : { ζ : γ // ζ < ξ }) < η₀
            · simp only [mapZ, dite_eq_left hlt, Sum.elim_inl, v₀]
            · have heq : η = η₀.1 := congrArg Subtype.val
                (le_antisymm (hle ⟨⟨⟨η, hη⟩, z⟩, hp⟩) (not_lt.mp hlt))
              simp only [mapZ, dite_eq_right hlt, Sum.elim_inr]; subst heq; rfl
        · refine ⟨PEmpty.{w + 1}, fun p ↦ False.elim (hne ⟨p.1.1, Finset.mem_image_of_mem _ p.2⟩),
            PEmpty.elim, PEmpty.elim, tupleInv_empty_of_sentence_imp himp _ _,
            fun p ↦ False.elim (hne ⟨p.1.1, Finset.mem_image_of_mem _ p.2⟩),
            fun p ↦ False.elim (hne ⟨p.1.1, Finset.mem_image_of_mem _ p.2⟩)⟩
      have hp := (hpick_eq ξ).trans (dite_eq_left ⟨hu₀, hv₀, hinv₀⟩)
      have hspec :=
        Classical.choose_spec (Classical.choose_spec (hstepBlock ξ (u₀ ξ) (v₀ ξ) hu₀ hv₀ hinv₀))
      refine ⟨hu₀, hv₀, hinv₀, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hp]
      · exact hspec.1
      · exact hspec.2.1
      · exact hspec.2.2.1
      · exact hspec.2.2.2.1
      · exact hspec.2.2.2.2
  have hext := wf_chain_rel_factor Slot (fun u v ↦ TupleInv (L := L) m u v)
    (fun h ↦ tupleInv_of_finset_factor h) (tupleInv_empty_of_sentence_imp himp _ _)
    (fun ξ ↦ (pickSlot ξ).1) (fun ξ ↦ (pickSlot ξ).2) fun ξ _ ↦ (hrange ξ).2.2.2.2.2.2.2
  exact ⟨Σ ξ : γ, Slot ξ, fun p ↦ (pickSlot p.1).1 p.2, fun p ↦ (pickSlot p.1).2 p.2,
    fun a ↦ let ⟨ξ, hξ⟩ := hPA_cov a; let ⟨z, hz⟩ := (hrange ξ).2.2.2.2.2.1 hξ; ⟨⟨ξ, z⟩, hz⟩,
    fun hm b ↦ let ⟨ξ, hξ⟩ := hQB_cov b; let ⟨z, hz⟩ := (hrange ξ).2.2.2.2.2.2.1 hm hξ
      ⟨⟨ξ, z⟩, hz⟩,
    hext.2⟩

private lemma exists_surjective_tupleInv_of_isSpecial
    {A B : Type w} [L.Structure A] [L.Structure B]
    (hA : L.IsSpecial A) (hB : L.IsSpecial B) (hcard : #A = #B)
    (m : MorphMode) (himp : ∀ σ : L.Sentence, m.allowsFormula σ → A ⊨ σ → B ⊨ σ) :
    ∃ (I : Type w) (u : I → A) (v : I → B),
      Function.Surjective u ∧ (m.needsBack = true → Function.Surjective v) ∧
      TupleInv (L := L) m u v := by
  have _ : Infinite A := hA.infinite
  have _ : Infinite B := hB.infinite
  have hκ_inf : ℵ₀ ≤ #A := Cardinal.aleph0_le_mk A
  rcases Cardinal.isRegular_or_isSingular hκ_inf with hreg | hsing
  · exact exists_surjective_tupleInv_of_isKappaSaturated_regular hcard hκ_inf
      (isLambdaSaturated_of_isSpecial_of_isRegular hA hreg)
      (isLambdaSaturated_of_isSpecial_of_isRegular hB (hcard ▸ hreg))
      m himp
  · exact exists_surjective_tupleInv_of_isSpecial_singular hA hB hcard hsing m himp

private lemma hom_of_surjective_tupleInv {A B : Type w} [L.Structure A] [L.Structure B]
    {m : MorphMode} {I : Type w} {u : I → A} {v : I → B}
    (hu : Function.Surjective u) (hinv : TupleInv (L := L) m u v) :
    ∃ f : A →[L] B, f ∘ u = v := by
  classical
  let pick : A → I := fun a ↦ Classical.choose (hu a)
  have hpick : ∀ a, u (pick a) = a := fun a ↦ Classical.choose_spec (hu a)
  have hwell : ∀ i j : I, u i = u j → v i = v j := fun i j hij ↦ by
    let φ : L.Formula I := Term.var (Sum.inl i) =' Term.var (Sum.inl j)
    have hφ : m.allowsFormula φ := allowsFormula_of_isAtomic m (BoundedFormula.IsAtomic.equal _ _)
    exact hinv φ hφ (by simpa [φ, Formula.Realize] using hij)
  let f : A →[L] B :=
    { toFun := fun a ↦ v (pick a)
      map_fun' := fun {n} fn x ↦ by
        let y := Structure.funMap fn x
        let x' : Fin n → I := fun k ↦ pick (x k)
        let iy := pick y
        let φ : L.Formula I :=
          Term.func fn (fun k ↦ Term.var (Sum.inl (x' k))) =' Term.var (Sum.inl iy)
        have hφ : m.allowsFormula φ :=
          allowsFormula_of_isAtomic m (BoundedFormula.IsAtomic.equal _ _)
        have hu_real : φ.Realize u := by
          simp only [φ, Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_func,
            Term.realize_var, Sum.elim_inl]
          have hfx : (fun k ↦ u (x' k)) = x := funext fun k ↦ hpick (x k)
          rw [hfx, hpick y]
        have hv_real := hinv φ hφ hu_real
        simp only [φ, Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_func,
          Term.realize_var, Sum.elim_inl] at hv_real
        exact hv_real.symm
      map_rel' := fun {n} rel x hx ↦ by
        let x' : Fin n → I := fun k ↦ pick (x k)
        let φ : L.Formula I := Relations.boundedFormula rel (fun k ↦ Term.var (Sum.inl (x' k)))
        have hφ : m.allowsFormula φ := allowsFormula_of_isAtomic m (BoundedFormula.IsAtomic.rel _ _)
        have hu_real : φ.Realize u := by
          simp only [φ, Formula.Realize, BoundedFormula.realize_rel, Term.realize_var,
            Sum.elim_inl]
          have hfx : (fun k ↦ u (x' k)) = x := funext fun k ↦ hpick (x k)
          rwa [hfx]
        have hv_real := hinv φ hφ hu_real
        simp only [φ, Formula.Realize, BoundedFormula.realize_rel, Term.realize_var,
          Sum.elim_inl] at hv_real
        exact hv_real }
  exact ⟨f, funext fun i ↦ hwell (pick (u i)) i (hpick (u i))⟩

/-- **Back-and-Forth Isomorphism Theorem for Special Structures**: If two equinumerous special
`L`-structures `A` and `B` satisfy the same first-order sentences (in fact, if every `L`-sentence
realized in `A` is realized in `B`), then `A` and `B` are `L`-isomorphic. -/
theorem IsSpecial.nonempty_equiv_of_sentence_imp {A B : Type w} [L.Structure A] [L.Structure B]
    (hA : L.IsSpecial A) (hB : L.IsSpecial B) (hcard : #A = #B)
    (himp : ∀ σ : L.Sentence, A ⊨ σ → B ⊨ σ) :
    Nonempty (A ≃[L] B) := by
  obtain ⟨I, u, v, hu, hv, hinv⟩ :=
    exists_surjective_tupleInv_of_isSpecial hA hB hcard .equiv fun σ _ h ↦ himp σ h
  obtain ⟨f, hf⟩ := hom_of_surjective_tupleInv hu hinv
  have hsurj : Function.Surjective f := fun b ↦ by
    obtain ⟨i, rfl⟩ := hv rfl b
    exact ⟨u i, congrFun hf i⟩
  have hinj : Function.Injective f := fun a₁ a₂ ha ↦ by
    obtain ⟨i₁, rfl⟩ := hu a₁
    obtain ⟨i₂, rfl⟩ := hu a₂
    have hv_eq : v i₁ = v i₂ := by simpa [← hf] using ha
    let φ : L.Formula I := (Term.var (Sum.inl i₁) =' Term.var (Sum.inl i₂)).not
    by_contra hne
    have hv_not := hinv φ trivial (by simpa [φ, Formula.Realize] using hne)
    exact hv_not (by simpa [φ, Formula.Realize] using hv_eq)
  have hrel : ∀ {n : ℕ} (r : L.Relations n) (x : Fin n → A),
      Structure.RelMap r (f ∘ x) → Structure.RelMap r x := by
    intro n r x hx
    classical
    let x' : Fin n → I := fun k ↦ Classical.choose (hu (x k))
    have hx' : ∀ k, u (x' k) = x k := fun k ↦ Classical.choose_spec (hu (x k))
    let φ : L.Formula I := (Relations.boundedFormula r (fun k ↦ Term.var (Sum.inl (x' k)))).not
    by_contra hnx
    have hu_not : φ.Realize u := by
      have hfx : (fun k ↦ Term.realize (L := L) (Sum.elim u (default : Fin 0 → A))
          (Term.var (Sum.inl (x' k)))) = x := funext fun k ↦ hx' k
      dsimp only [φ]
      rw [Formula.realize_not, Formula.Realize, BoundedFormula.realize_rel, hfx]
      exact hnx
    have hv_not := hinv φ trivial hu_not
    have hfx : (fun k ↦ Term.realize (L := L) (Sum.elim v (default : Fin 0 → B))
        (Term.var (Sum.inl (x' k)))) = f ∘ x :=
      funext fun k ↦ by change v (x' k) = f (x k); rw [← hx' k, ← congrFun hf (x' k)]; rfl
    have hv_rel : (Relations.boundedFormula r (fun k ↦ Term.var (Sum.inl (x' k)))).Realize v
        (default : Fin 0 → B) := by
      rw [BoundedFormula.realize_rel, hfx]
      exact hx
    exact (Formula.realize_not.mp hv_not) hv_rel
  let eEquiv : A ≃ B := _root_.Equiv.ofBijective f ⟨hinj, hsurj⟩
  exact ⟨{
    toEquiv := eEquiv
    map_fun' := f.map_fun'
    map_rel' := fun {n} r x ↦ ⟨fun hx ↦ hrel r x hx, fun hx ↦ f.map_rel' r x hx⟩ }⟩

/-- **Back-and-Forth Surjective Homomorphism Theorem for Special Structures**: If `A` and `B` are
equinumerous special `L`-structures such that every positive `L`-sentence realized in `A` is
realized in `B`, then there exists a surjective `L`-homomorphism `f : A →[L] B`. -/
theorem IsSpecial.exists_surjective_hom_of_isPositive_sentence_imp
    {A B : Type w} [L.Structure A] [L.Structure B]
    (hA : L.IsSpecial A) (hB : L.IsSpecial B) (hcard : #A = #B)
    (himp : ∀ σ : L.Sentence, σ.IsPositive → A ⊨ σ → B ⊨ σ) :
    ∃ f : A →[L] B, Function.Surjective f := by
  obtain ⟨I, u, v, hu, hv, hinv⟩ :=
    exists_surjective_tupleInv_of_isSpecial hA hB hcard .surjHom himp
  obtain ⟨f, hf⟩ := hom_of_surjective_tupleInv hu hinv
  refine ⟨f, fun b ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hv rfl b
  exact ⟨u i, congrFun hf i⟩

/-- **Back-and-Forth Homomorphism Theorem for Special Structures**: If `A` and `B` are
equinumerous special `L`-structures such that every positive existential `L`-sentence realized
in `A` is realized in `B`, then there exists an `L`-homomorphism `f : A →[L] B`. -/
theorem IsSpecial.nonempty_hom_of_isPositiveExistential_sentence_imp
    {A B : Type w} [L.Structure A] [L.Structure B]
    (hA : L.IsSpecial A) (hB : L.IsSpecial B) (hcard : #A = #B)
    (himp : ∀ σ : L.Sentence, σ.IsPositiveExistential → A ⊨ σ → B ⊨ σ) :
    Nonempty (A →[L] B) := by
  obtain ⟨I, u, v, hu, -, hinv⟩ :=
    exists_surjective_tupleInv_of_isSpecial hA hB hcard .hom himp
  obtain ⟨f, -⟩ := hom_of_surjective_tupleInv hu hinv
  exact ⟨f⟩

end SpecialBackAndForth

end FirstOrder.Language
