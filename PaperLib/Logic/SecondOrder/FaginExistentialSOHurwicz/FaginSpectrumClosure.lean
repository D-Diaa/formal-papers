/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.ModelTheory.Semantics

import PaperLib.ModelTheory.AbstractLogic.PairCoding
import PaperLib.ModelTheory.FiniteModelTheory.RelationalStructure
import Mathlib.Tactic.FinCases
import TauCeti.ModelTheory.Infinitary.SmallPresentation

/-!
# Scholz Finite Spectra Closure

Develops Scholz's finite spectrum `PaperLib.Logic.SecondOrder.FinSpectrum` of a first-order sentence
and the class of finite spectra `PaperLib.Logic.SecondOrder.IsFiniteSpectrum` over finite
single-sorted signatures, and proves closure under union, intersection, Minkowski sum, product, and
base-2 exponentiation (`PaperLib.Logic.SecondOrder.scholzSpectrum_closedUnder_unionInterProdExp`),
together with individual closure operations (`IsFiniteSpectrum.union`, `IsFiniteSpectrum.inter`,
`IsFiniteSpectrum.add`, `IsFiniteSpectrum.mul`, `IsFiniteSpectrum.two_pow`) and invariance under
language equivalence.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Logic.SecondOrder.FinSpectrum`: the set of positive cardinalities of finite models
  of a first-order sentence `φ : L.Sentence`.
* `PaperLib.Logic.SecondOrder.IsFiniteSpectrum`: the predicate asserting that `S : Set ℕ` equals
  `FinSpectrum L φ` for some finite first-order language `L` and sentence `φ : L.Sentence`.

## Main results

* `PaperLib.Logic.SecondOrder.mem_finSpectrum_of_card`: any nonempty finite `L`-model in an
  arbitrary universe contributes its cardinality to `FinSpectrum L φ`.
* `PaperLib.Logic.SecondOrder.finSpectrum_lequiv_onSentence`: language equivalences preserve
  `FinSpectrum`.
* `PaperLib.Logic.SecondOrder.isFiniteSpectrum_finSpectrum`: any finite language in arbitrary
  symbol universes yields an `IsFiniteSpectrum` set.
* `PaperLib.Logic.SecondOrder.IsFiniteSpectrum.union`,
  `PaperLib.Logic.SecondOrder.IsFiniteSpectrum.inter`,
  `PaperLib.Logic.SecondOrder.IsFiniteSpectrum.add`,
  `PaperLib.Logic.SecondOrder.IsFiniteSpectrum.mul`,
  `PaperLib.Logic.SecondOrder.IsFiniteSpectrum.two_pow`: individual closure laws for finite
  spectra.
* `PaperLib.Logic.SecondOrder.scholzSpectrum_closedUnder_unionInterProdExp`: combined Scholz
  finite-spectrum closure theorem.

## References

* Heinrich Scholz, *Ein ungelöstes Problem in der symbolischen Logik*, Journal of Symbolic Logic,
  Vol. 17, No. 2, 1952, p. 160.
* Ronald Fagin, *Generalized first-order spectra and polynomial-time recognizable sets*, in
  *Complexity of Computation*, SIAM-AMS Proceedings, Vol. 7, American Mathematical Society, 1974,
  pp. 43–73.
* Heinz-Dieter Ebbinghaus and Jörg Flum, *Finite Model Theory*, Springer-Verlag, Berlin, 1995.
* Neil Immerman, *Descriptive Complexity*, Springer-Verlag, New York, 1999.
* Wilfrid Hodges, *Model Theory*, Cambridge University Press, 1993, ISBN 978-0-521-30442-9,
  doi:10.1017/CBO9780511551574.
* Wilfrid Hodges, *A Shorter Model Theory*, Cambridge University Press, 1997, ISBN 0521587131.
* Katrin Tent and Martin Ziegler, *A Course in Model Theory*, Cambridge University Press, 2012,
  doi:10.1017/CBO9781139015417.

## Tags

finite spectrum, Scholz spectrum, finite model theory, first-order logic, closure properties
-/

public section

namespace PaperLib.Logic.SecondOrder

open FirstOrder FirstOrder.Language

universe u v u' v' w

/-! ### 1. Finite Spectra and Language-Equivalence Invariance -/

/-- Finite spectrum of `φ : L.Sentence`: positive cardinalities `n > 0` of finite models. -/
@[expose] def FinSpectrum (L : Language.{u, v}) (φ : L.Sentence) : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∃ (M : Type) (_ : L.Structure M) (_ : Fintype M),
    Fintype.card M = n ∧ M ⊨ φ}

/-- Membership characterization for `FinSpectrum`. -/
theorem mem_finSpectrum_iff {L : Language.{u, v}} {φ : L.Sentence} {n : ℕ} :
    n ∈ FinSpectrum L φ ↔ 0 < n ∧ ∃ (M : Type) (_ : L.Structure M) (_ : Fintype M),
      Fintype.card M = n ∧ M ⊨ φ :=
  Iff.rfl

/-- Every element of `FinSpectrum L φ` is strictly positive. -/
theorem pos_of_mem_finSpectrum {L : Language.{u, v}} {φ : L.Sentence} {n : ℕ}
    (hn : n ∈ FinSpectrum L φ) : 0 < n :=
  hn.1

/-- Any nonempty finite `L`-model `M` (in an arbitrary universe `w`) contributes `Fintype.card M`
to `FinSpectrum L φ`. -/
theorem mem_finSpectrum_of_card {L : Language.{u, v}} {φ : L.Sentence} {M : Type w}
    [L.Structure M] [Fintype M] [Nonempty M] (hφ : M ⊨ φ) :
    Fintype.card M ∈ FinSpectrum L φ := by
  let e : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
  let _ : L.Structure (Fin (Fintype.card M)) := e.inducedStructure
  exact ⟨Fintype.card_pos, Fin (Fintype.card M), e.inducedStructure, inferInstance,
    Fintype.card_fin _, (StrongHomClass.realize_sentence e.inducedStructureEquiv φ).mp hφ⟩

/-- Language equivalences preserve finite spectra. -/
theorem finSpectrum_lequiv_onSentence {L : Language.{u, v}} {L' : Language.{u', v'}}
    (e : L ≃ᴸ L') (φ : L.Sentence) :
    FinSpectrum L' (e.onSentence φ) = FinSpectrum L φ := by
  ext n
  constructor
  · rintro ⟨hn, M, iM, fM, hc, hM⟩
    let _ := iM
    let _ : L.Structure M := e.toLHom.reduct M
    have hreal : M ⊨ e.toLHom.onSentence φ := by
      simpa [LEquiv.onSentence, LEquiv.onFormula_apply, LHom.onSentence, LHom.onFormula] using hM
    exact ⟨hn, M, e.toLHom.reduct M, fM, hc, (LHom.realize_onSentence M e.toLHom φ).mp hreal⟩
  · rintro ⟨hn, M, iM, fM, hc, hM⟩
    let _ := iM
    let _ : L'.Structure M := e.invLHom.reduct M
    have hinv : e.invLHom.onSentence (e.onSentence φ) = φ := by
      change e.invLHom.onBoundedFormula (e.toLHom.onBoundedFormula φ) = φ
      rw [← Function.comp_apply (f := e.invLHom.onBoundedFormula)
        (g := e.toLHom.onBoundedFormula), ← LHom.comp_onBoundedFormula, e.left_inv,
        LHom.id_onBoundedFormula, id_eq]
    refine ⟨hn, M, e.invLHom.reduct M, fM, hc, ?_⟩
    exact (LHom.realize_onSentence M e.invLHom (e.onSentence φ)).mp (by rw [hinv]; exact hM)

/-- A set `S : Set ℕ` is a finite spectrum if `S = FinSpectrum L φ` for a finite language `L`. -/
@[expose] def IsFiniteSpectrum (S : Set ℕ) : Prop :=
  ∃ (L : Language.{0, 0}) (_ : Finite (Σ l, L.Functions l)) (_ : Finite (Σ l, L.Relations l))
    (φ : L.Sentence), FinSpectrum L φ = S

/-- Equivalence characterization of `IsFiniteSpectrum`. -/
theorem isFiniteSpectrum_iff {S : Set ℕ} :
    IsFiniteSpectrum S ↔ ∃ (L : Language.{0, 0}) (_ : Finite (Σ l, L.Functions l))
      (_ : Finite (Σ l, L.Relations l)) (φ : L.Sentence), FinSpectrum L φ = S :=
  Iff.rfl

/-- Every sentence over a finite language (in arbitrary symbol universes `u, v`) defines a finite
spectrum. -/
theorem isFiniteSpectrum_finSpectrum {L : Language.{u, v}}
    [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)] (φ : L.Sentence) :
    IsFiniteSpectrum (FinSpectrum L φ) := by
  have hFunFin : Finite (Σ l, L.smallPresentation.Functions l) :=
    Finite.of_equiv _ (Equiv.sigmaCongrRight fun l ↦ equivShrink.{0} (L.Functions l))
  have hRelFin : Finite (Σ l, L.smallPresentation.Relations l) :=
    Finite.of_equiv _ (Equiv.sigmaCongrRight fun l ↦ equivShrink.{0} (L.Relations l))
  exact ⟨L.smallPresentation, hFunFin, hRelFin, L.smallPresentationEquiv.onSentence φ,
    finSpectrum_lequiv_onSentence L.smallPresentationEquiv φ⟩

/-! ### 2. Substructure Relativization and Auxiliary Signature Coding -/

section PrivateHelpers

private lemma snoc_at {W : Type*} {n : ℕ} (v : Fin n → W) (a : W) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ ↦ W) v a i = if h : i.1 < n then v ⟨i.1, h⟩ else a := by
  split_ifs with h
  · exact Fin.snoc_castSucc (α := fun _ ↦ W) a v ⟨i.1, h⟩
  · rw [show i = Fin.last n from Fin.ext (by rw [Fin.val_last]; omega), Fin.snoc_last]

private def predSub {L L' : Language.{0, 0}} [Finite (Σ l, L.Functions l)] {W : Type}
    (sW : L'.Structure W) (j : L →ᴸ L') (P : L'.Relations 1)
    (hsub : @Sentence.Realize L' W sW (predSubstructureSentence j P)) :
    @Substructure L W (j.reduct W) :=
  let _ := j.reduct W
  { carrier := {w | Structure.RelMap P ![w]}
    fun_mem := fun {_} f xs hxs ↦ ((realize_predSubstructureSentence j P).mp hsub).2 f xs hxs }

private lemma sub_term_val {L L' : Language.{0, 0}} {W : Type} (j : L →ᴸ L') [L'.Structure W]
    (S : @Substructure L W (j.reduct W)) {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) (xs : Fin n → S) :
    ((@Term.realize L S (@Substructure.inducedStructure L W (j.reduct W) S) _
        (Sum.elim Empty.elim xs) t : S) : W) =
      @Term.realize L' W _ _ (Sum.elim Empty.elim (fun i ↦ (xs i).1)) (j.onTerm t) := by
  let _ := j.reduct W
  let _ := @Substructure.inducedStructure L W (j.reduct W) S
  have hsub :
      ((@Term.realize L S _ _ (Sum.elim Empty.elim xs) t : S) : W) =
        @Term.realize L W (j.reduct W) _ (S.subtype ∘ Sum.elim Empty.elim xs) t :=
    (HomClass.realize_term (L := L) S.subtype (t := t) (v := Sum.elim Empty.elim xs)).symm
  have hcomp : S.subtype ∘ Sum.elim Empty.elim xs = Sum.elim Empty.elim (fun i ↦ (xs i).1) :=
    funext fun
      | .inl e => Empty.elim e
      | .inr _ => rfl
  rw [hsub, hcomp, ← LHom.realize_onTerm j t (Sum.elim Empty.elim fun i ↦ (xs i).1)]

private lemma relativizeUnary_bf_iff {L L' : Language.{0, 0}} {W : Type} (j : L →ᴸ L')
    [L'.Structure W] (P : L'.Relations 1) (S : @Substructure L W (j.reduct W))
    (hS : ∀ w : W, w ∈ S ↔ Structure.RelMap P ![w]) :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (xs : Fin n → S),
      @BoundedFormula.Realize L S (@Substructure.inducedStructure L W (j.reduct W) S) Empty n
          φ Empty.elim xs ↔
        @BoundedFormula.Realize L' W _ Empty n
          (PaperLib.RelLanguage.BoundedFormula.relativizeUnary P (j.onBoundedFormula φ))
          Empty.elim (fun i ↦ (xs i).1) := by
  let _ := j.reduct W
  let _ := @Substructure.inducedStructure L W (j.reduct W) S
  intro n φ
  induction φ with
  | falsum => intro _; exact Iff.rfl
  | equal t₁ t₂ =>
    intro xs
    simp only [LHom.onBoundedFormula, Term.bdEqual,
      PaperLib.RelLanguage.BoundedFormula.relativizeUnary_equal,
      BoundedFormula.Realize, ← sub_term_val j S]
    exact Subtype.val_injective.eq_iff.symm
  | rel R ts =>
    intro xs
    simp only [LHom.onBoundedFormula, Relations.boundedFormula,
      PaperLib.RelLanguage.BoundedFormula.relativizeUnary_rel,
      BoundedFormula.Realize]
    change @Structure.RelMap L S (@Substructure.inducedStructure L W (j.reduct W) S) _ R
        (fun i ↦ (ts i).realize (Sum.elim Empty.elim xs)) ↔
      Structure.RelMap (j.onRelation R) (fun i ↦ (j.onTerm (ts i)).realize _)
    exact iff_of_eq (congrArg _ (funext fun i ↦ sub_term_val j S (ts i) xs))
  | imp φ ψ ihφ ihψ =>
    intro xs
    simp only [LHom.onBoundedFormula, PaperLib.RelLanguage.BoundedFormula.relativizeUnary_imp,
      BoundedFormula.Realize, ihφ xs, ihψ xs]
  | @all k φ ih =>
    intro xs
    simp only [LHom.onBoundedFormula, PaperLib.RelLanguage.BoundedFormula.relativizeUnary_all,
      BoundedFormula.Realize, Term.realize_var, Sum.elim_inr, Matrix.cons_val_fin_one,
      Fin.snoc_last]
    have hsnoc (w : W) (hw : w ∈ S) :
        (fun i : Fin (k + 1) ↦ (Fin.snoc (α := fun _ ↦ S) xs ⟨w, hw⟩ i).1) =
          Fin.snoc (fun i ↦ (xs i).1) w :=
      funext fun i ↦ by induction i using Fin.lastCases <;> simp
    refine ⟨fun hall w hw ↦ ?_, fun hall x ↦ ?_⟩
    · have hw' := (hS w).mpr (by convert hw using 1; funext x; rw [Subsingleton.elim x 0]; rfl)
      simpa only [← hsnoc w hw'] using (ih (Fin.snoc xs ⟨w, hw'⟩)).mp (hall ⟨w, hw'⟩)
    · have hx0 : Structure.RelMap P (fun _ : Fin 1 ↦ x.1) := by
        convert (hS x.1).mp x.2 using 1; funext i; rw [Subsingleton.elim i 0]; rfl
      exact (ih (Fin.snoc xs x)).mpr (by simpa only [hsnoc x.1 x.2] using hall x.1 hx0)

private theorem relativizeUnary_sub_iff {L L' : Language.{0, 0}} [Finite (Σ l, L.Functions l)]
    {W : Type} (sW : L'.Structure W) (j : L →ᴸ L') (P : L'.Relations 1)
    (hsub : @Sentence.Realize L' W sW (predSubstructureSentence j P)) (φ : L.Sentence) :
    @Sentence.Realize L (predSub sW j P hsub)
        (@Substructure.inducedStructure L W (j.reduct W) (predSub sW j P hsub)) φ ↔
      @Sentence.Realize L' W sW
        (PaperLib.RelLanguage.BoundedFormula.relativizeUnary P (j.onSentence φ)) := by
  have h1 := relativizeUnary_bf_iff j P (predSub sW j P hsub) (fun _ ↦ Iff.rfl) φ Fin.elim0
  change @BoundedFormula.Realize L _ _ Empty 0 φ default default ↔
    @BoundedFormula.Realize L' W sW Empty 0 _ default default
  rwa [Subsingleton.elim (Empty.elim : Empty → _) default,
    Subsingleton.elim (Empty.elim : Empty → W) default,
    Subsingleton.elim (fun i : Fin 0 ↦ (Fin.elim0 i : predSub sW j P hsub).1) default,
    Subsingleton.elim Fin.elim0 default] at h1

private theorem sub_mem_spectrum {L L' : Language.{0, 0}} [Finite (Σ l, L.Functions l)]
    {W : Type} (sW : L'.Structure W) [Fintype W] (j : L →ᴸ L') (P : L'.Relations 1)
    (hsub : @Sentence.Realize L' W sW (predSubstructureSentence j P)) (φ : L.Sentence)
    (hφ : @Sentence.Realize L' W sW
      (PaperLib.RelLanguage.BoundedFormula.relativizeUnary P (j.onSentence φ))) :
    let _ := Classical.propDecidable
    Fintype.card (predSub sW j P hsub) ∈ FinSpectrum L φ := by
  classical
  let S := predSub sW j P hsub
  obtain ⟨w₀, hw₀⟩ := ((@realize_predSubstructureSentence L L' _ W sW j P).mp hsub).1
  let _ : Nonempty S := ⟨⟨w₀, hw₀⟩⟩
  let _ : L.Structure S := @Substructure.inducedStructure L W (j.reduct W) S
  exact mem_finSpectrum_of_card ((relativizeUnary_sub_iff sW j P hsub φ).mpr hφ)

private theorem embed_relativize_sub {L L' : Language.{0, 0}} [Finite (Σ l, L.Functions l)]
    {M W : Type} (sM : L.Structure M) (sW : L'.Structure W) (j : L →ᴸ L') (P : L'.Relations 1)
    (φ : L.Sentence) (hM : @Sentence.Realize L M sM φ) (ι : M → W) (hι : Function.Injective ι)
    (hP : ∀ w : W, @Structure.RelMap L' W sW 1 P ![w] ↔ ∃ m : M, w = ι m)
    (hfun : ∀ {k : ℕ} (f : L.Functions k) (xs : Fin k → M),
      @Structure.funMap L' W sW k (j.onFunction f) (ι ∘ xs) = ι (@Structure.funMap L M sM k f xs))
    (hrel : ∀ {k : ℕ} (R : L.Relations k) (xs : Fin k → M),
      @Structure.RelMap L' W sW k (j.onRelation R) (ι ∘ xs) ↔ @Structure.RelMap L M sM k R xs)
    (m₀ : M) :
    @Sentence.Realize L' W sW (predSubstructureSentence j P) ∧
      @Sentence.Realize L' W sW
        (PaperLib.RelLanguage.BoundedFormula.relativizeUnary P (j.onSentence φ)) := by
  classical
  have hsub : @Sentence.Realize L' W sW (predSubstructureSentence j P) :=
    (@realize_predSubstructureSentence L L' _ W sW j P).mpr
      ⟨⟨ι m₀, (hP _).mpr ⟨m₀, rfl⟩⟩, fun {k} f xs hxs ↦ by
        choose g hg using fun i ↦ (hP (xs i)).mp (hxs i)
        rw [show xs = ι ∘ g from funext hg, hfun f g]
        exact (hP _).mpr ⟨_, rfl⟩⟩
  let S := predSub sW j P hsub
  let _ := sM
  let _ := @Substructure.inducedStructure L W (j.reduct W) S
  have he : M ≃[L] S := injSubEquiv j ι hι S (fun w ↦ hP w) hfun hrel
  exact ⟨hsub, (relativizeUnary_sub_iff sW j P hsub φ).mp
    ((StrongHomClass.realize_sentence he φ).mp hM)⟩

private inductive SpecExtraRel : ℕ → Type
  | left : SpecExtraRel 1
  | right : SpecExtraRel 1
  | pair : SpecExtraRel 3
  | mem : SpecExtraRel 2

private abbrev specExtraLang : Language.{0, 0} := ⟨fun _ ↦ Empty, SpecExtraRel⟩

private abbrev specExtLang (L₁ L₂ : Language.{0, 0}) : Language.{0, 0} :=
  (L₁.sum L₂).sum specExtraLang

private abbrev specInl (L₁ L₂ : Language.{0, 0}) : L₁ →ᴸ specExtLang L₁ L₂ :=
  LHom.sumInl.comp LHom.sumInl

private abbrev specInr (L₁ L₂ : Language.{0, 0}) : L₂ →ᴸ specExtLang L₁ L₂ :=
  LHom.sumInl.comp LHom.sumInr

private abbrev specRel {L₁ L₂ : Language.{0, 0}} {k : ℕ} (r : SpecExtraRel k) :
    (specExtLang L₁ L₂).Relations k :=
  LHom.sumInr.onRelation r

private abbrev rel3 {L : Language.{0, 0}} (R : L.Relations 3) {n : ℕ} (a b c : Fin n) :
    L.BoundedFormula Empty n :=
  R.boundedFormula ![&a, &b, &c]

private lemma realize_rel3 {L : Language.{0, 0}} {W : Type} [L.Structure W] (R : L.Relations 3)
    {n : ℕ} (a b c : Fin n) (v : Empty → W) (xs : Fin n → W) :
    (rel3 R a b c).Realize v xs ↔ Structure.RelMap R ![xs a, xs b, xs c] := by
  rw [BoundedFormula.realize_rel]
  exact Eq.to_iff (congrArg _ (funext fun i ↦ by fin_cases i <;> rfl))

private lemma sumLang_finite (L₁ L₂ : Language.{0, 0})
    [Finite (Σ l, L₁.Functions l)] [Finite (Σ l, L₁.Relations l)]
    [Finite (Σ l, L₂.Functions l)] [Finite (Σ l, L₂.Relations l)] :
    Finite (Σ l, (L₁.sum L₂).Functions l) ∧ Finite (Σ l, (L₁.sum L₂).Relations l) :=
  ⟨Finite.of_equiv _ (Equiv.sigmaSumDistrib _ _).symm,
    Finite.of_equiv _ (Equiv.sigmaSumDistrib _ _).symm⟩

private lemma specExtraLang_finite :
    Finite (Σ l, specExtraLang.Functions l) ∧ Finite (Σ l, specExtraLang.Relations l) := by
  have hF : Finite (Σ l, specExtraLang.Functions l) :=
    Finite.of_injective (fun x : Σ l, specExtraLang.Functions l ↦ (x.2.elim : Empty))
      fun ⟨_, f⟩ ↦ f.elim
  have hR : Finite (Σ l, specExtraLang.Relations l) := Finite.of_injective
    (fun | ⟨_, .left⟩ => (0 : Fin 4) | ⟨_, .right⟩ => 1 | ⟨_, .pair⟩ => 2 | ⟨_, .mem⟩ => 3)
    fun ⟨_, a⟩ ⟨_, b⟩ h ↦ by cases a <;> cases b <;> first | rfl | cases h
  exact ⟨hF, hR⟩

private lemma specExtLang_finite (L₁ L₂ : Language.{0, 0})
    [Finite (Σ l, L₁.Functions l)] [Finite (Σ l, L₁.Relations l)]
    [Finite (Σ l, L₂.Functions l)] [Finite (Σ l, L₂.Relations l)] :
    Finite (Σ l, (specExtLang L₁ L₂).Functions l) ∧
      Finite (Σ l, (specExtLang L₁ L₂).Relations l) := by
  obtain ⟨hF₁₂, hR₁₂⟩ := sumLang_finite L₁ L₂
  obtain ⟨hFe, hRe⟩ := specExtraLang_finite
  exact sumLang_finite (L₁.sum L₂) specExtraLang

end PrivateHelpers

/-! ### 3. Closure of Finite Spectra Under Union, Intersection, Sum, Product, and `2 ^ ·` -/

/-- The class of finite spectra is closed under finite union. -/
theorem IsFiniteSpectrum.union {S₁ S₂ : Set ℕ}
    (h₁ : IsFiniteSpectrum S₁) (h₂ : IsFiniteSpectrum S₂) :
    IsFiniteSpectrum (S₁ ∪ S₂) := by
  obtain ⟨L₁, _, _, φ₁, rfl⟩ := h₁
  obtain ⟨L₂, _, _, φ₂, rfl⟩ := h₂
  obtain ⟨hF, hR⟩ := sumLang_finite L₁ L₂
  let j₁ : L₁ →ᴸ L₁.sum L₂ := LHom.sumInl
  let j₂ : L₂ →ᴸ L₁.sum L₂ := LHom.sumInr
  refine ⟨L₁.sum L₂, hF, hR, j₁.onSentence φ₁ ⊔ j₂.onSentence φ₂, Set.ext fun n ↦ ?_⟩
  simp only [mem_finSpectrum_iff, Set.mem_union, Sentence.realize_sup]
  refine ⟨fun ⟨hn, M, iM, fM, hc, h⟩ ↦ h.elim
      (fun h1 ↦
        let _ := iM
        let _ : L₁.Structure M := j₁.reduct M
        Or.inl ⟨hn, M, j₁.reduct M, fM, hc, (LHom.realize_onSentence M j₁ φ₁).mp h1⟩)
      (fun h2 ↦
        let _ := iM
        let _ : L₂.Structure M := j₂.reduct M
        Or.inr ⟨hn, M, j₂.reduct M, fM, hc, (LHom.realize_onSentence M j₂ φ₂).mp h2⟩),
    fun h ↦ h.elim
      (fun ⟨hn, M, iM, fM, hc, hM⟩ ↦ by
        obtain ⟨m₀⟩ := Fintype.card_pos_iff.mp (hc ▸ hn)
        let _ := iM
        let _ : Inhabited M := ⟨m₀⟩
        let _ : L₂.Structure M := Inhabited.trivialStructure L₂
        exact ⟨hn, M, inferInstance, fM, hc,
          Or.inl ((LHom.realize_onSentence M j₁ φ₁).mpr hM)⟩)
      (fun ⟨hn, M, iM, fM, hc, hM⟩ ↦ by
        obtain ⟨m₀⟩ := Fintype.card_pos_iff.mp (hc ▸ hn)
        let _ := iM
        let _ : Inhabited M := ⟨m₀⟩
        let _ : L₁.Structure M := Inhabited.trivialStructure L₁
        exact ⟨hn, M, inferInstance, fM, hc,
          Or.inr ((LHom.realize_onSentence M j₂ φ₂).mpr hM)⟩)⟩

/-- The class of finite spectra is closed under finite intersection. -/
theorem IsFiniteSpectrum.inter {S₁ S₂ : Set ℕ}
    (h₁ : IsFiniteSpectrum S₁) (h₂ : IsFiniteSpectrum S₂) :
    IsFiniteSpectrum (S₁ ∩ S₂) := by
  obtain ⟨L₁, _, _, φ₁, rfl⟩ := h₁
  obtain ⟨L₂, _, _, φ₂, rfl⟩ := h₂
  obtain ⟨hF, hR⟩ := sumLang_finite L₁ L₂
  let j₁ : L₁ →ᴸ L₁.sum L₂ := LHom.sumInl
  let j₂ : L₂ →ᴸ L₁.sum L₂ := LHom.sumInr
  refine ⟨L₁.sum L₂, hF, hR, j₁.onSentence φ₁ ⊓ j₂.onSentence φ₂, Set.ext fun n ↦ ?_⟩
  simp only [mem_finSpectrum_iff, Set.mem_inter_iff, Sentence.realize_inf]
  refine ⟨fun ⟨hn, M, iM, fM, hc, h1, h2⟩ ↦
      let _ := iM
      let _ : L₁.Structure M := j₁.reduct M
      let _ : L₂.Structure M := j₂.reduct M
      ⟨⟨hn, M, j₁.reduct M, fM, hc, (LHom.realize_onSentence M j₁ φ₁).mp h1⟩,
        ⟨hn, M, j₂.reduct M, fM, hc, (LHom.realize_onSentence M j₂ φ₂).mp h2⟩⟩, ?_⟩
  rintro ⟨⟨hn, M₁, i1, f1, hc1, hM₁⟩, ⟨_, M₂, i2, _, hc2, hM₂⟩⟩
  let e : M₂ ≃ M₁ := Fintype.equivOfCardEq (hc2.trans hc1.symm)
  let _ := i1
  let _ := i2
  let _ : L₂.Structure M₁ := e.inducedStructure
  exact ⟨hn, M₁, inferInstance, f1, hc1, (LHom.realize_onSentence M₁ j₁ φ₁).mpr hM₁,
    (LHom.realize_onSentence M₁ j₂ φ₂).mpr
      ((StrongHomClass.realize_sentence e.inducedStructureEquiv φ₂).mp hM₂)⟩

/-- The class of finite spectra is closed under Minkowski sum `S₁ + S₂`. -/
theorem IsFiniteSpectrum.add {S₁ S₂ : Set ℕ}
    (h₁ : IsFiniteSpectrum S₁) (h₂ : IsFiniteSpectrum S₂) :
    IsFiniteSpectrum {m : ℕ | ∃ a ∈ S₁, ∃ b ∈ S₂, m = a + b} := by
  classical
  obtain ⟨L₁, _, _, φ₁, rfl⟩ := h₁
  obtain ⟨L₂, _, _, φ₂, rfl⟩ := h₂
  obtain ⟨hF, hR⟩ := specExtLang_finite L₁ L₂
  let L := specExtLang L₁ L₂
  let j₁ := specInl L₁ L₂
  let j₂ := specInr L₁ L₂
  let P : L.Relations 1 := specRel .left
  let Q : L.Relations 1 := specRel .right
  let φ : L.Sentence := predSubstructureSentence j₁ P ⊓ predSubstructureSentence j₂ Q ⊓
    PaperLib.RelLanguage.BoundedFormula.relativizeUnary P (j₁.onSentence φ₁) ⊓
    PaperLib.RelLanguage.BoundedFormula.relativizeUnary Q (j₂.onSentence φ₂) ⊓
    (∀' (P.boundedFormula₁ &0 ⊔ Q.boundedFormula₁ &0)) ⊓
    (∀' ∼(P.boundedFormula₁ &0 ⊓ Q.boundedFormula₁ &0))
  refine ⟨L, hF, hR, φ, Set.ext fun n ↦ ?_⟩
  simp only [mem_finSpectrum_iff, Set.mem_ofPred_eq]
  constructor
  · -- Step 1: Partition a model `W` of `φ` into substructures cut out by `P` and `Q`.
    rintro ⟨_, W, iW, fW, hcard, hW⟩
    simp only [φ, Sentence.realize_inf] at hW
    rcases hW with ⟨⟨⟨⟨⟨hs1, hs2⟩, h1⟩, h2⟩, hcov⟩, hdisj⟩
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_sup, BoundedFormula.realize_not, BoundedFormula.realize_inf,
      BoundedFormula.realize_rel₁] at hcov hdisj
    let S₁ := predSub iW j₁ P hs1
    let S₂ := predSub iW j₂ Q hs2
    let e : W ≃ S₁ ⊕ S₂ :=
      { toFun := fun w ↦
          if h : Structure.RelMap P ![w] then .inl ⟨w, h⟩ else .inr ⟨w, (hcov w).resolve_left h⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun w ↦ by by_cases h : Structure.RelMap P ![w] <;> simp [h]
        right_inv := fun
          | .inl x => by simp [show Structure.RelMap P ![x.1] from x.2]
          | .inr y => by simp [show ¬ Structure.RelMap P ![y.1] from fun h ↦ hdisj y.1 ⟨h, y.2⟩] }
    exact ⟨Fintype.card S₁, sub_mem_spectrum iW j₁ P hs1 φ₁ h1,
      Fintype.card S₂, sub_mem_spectrum iW j₂ Q hs2 φ₂ h2,
      by rw [← hcard, Fintype.card_congr e, Fintype.card_sum]⟩
  · -- Step 2: Disjointly combine models `M₁ ⊨ φ₁` and `M₂ ⊨ φ₂` on `M₁ ⊕ M₂`.
    rintro ⟨a, ⟨ha, M₁, i1, _, hc1, hM₁⟩, b, ⟨hb, M₂, i2, _, hc2, hM₂⟩, rfl⟩
    obtain ⟨m₁₀⟩ := Fintype.card_pos_iff.mp (hc1 ▸ ha)
    obtain ⟨m₂₀⟩ := Fintype.card_pos_iff.mp (hc2 ▸ hb)
    let _ : L₁.Structure (M₁ ⊕ M₂) :=
      { funMap := fun {_} f₁ xs ↦ .inl (@Structure.funMap L₁ M₁ i1 _ f₁
          fun i ↦ match xs i with | .inl x => x | .inr _ => m₁₀)
        RelMap := fun {_} r₁ xs ↦ (∀ i, ∃ x, xs i = .inl x) ∧
          @Structure.RelMap L₁ M₁ i1 _ r₁ fun i ↦ match xs i with | .inl x => x | .inr _ => m₁₀ }
    let _ : L₂.Structure (M₁ ⊕ M₂) :=
      { funMap := fun {_} f₂ xs ↦ .inr (@Structure.funMap L₂ M₂ i2 _ f₂
          fun i ↦ match xs i with | .inl _ => m₂₀ | .inr y => y)
        RelMap := fun {_} r₂ xs ↦ (∀ i, ∃ y, xs i = .inr y) ∧
          @Structure.RelMap L₂ M₂ i2 _ r₂ fun i ↦ match xs i with | .inl _ => m₂₀ | .inr y => y }
    let _ : specExtraLang.Structure (M₁ ⊕ M₂) :=
      { RelMap := fun {_} r xs ↦ match r with
          | .left => ∃ x, xs 0 = .inl x
          | .right => ∃ y, xs 0 = .inr y
          | _ => False }
    let sW : L.Structure (M₁ ⊕ M₂) := inferInstance
    obtain ⟨hs1, h1'⟩ := embed_relativize_sub i1 sW j₁ P φ₁ hM₁ .inl Sum.inl_injective
      (fun _ ↦ .rfl) (fun _ _ ↦ rfl)
      (fun _ xs ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun i ↦ ⟨xs i, rfl⟩, h⟩⟩) m₁₀
    obtain ⟨hs2, h2'⟩ := embed_relativize_sub i2 sW j₂ Q φ₂ hM₂ .inr Sum.inr_injective
      (fun _ ↦ .rfl) (fun _ _ ↦ rfl)
      (fun _ xs ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun i ↦ ⟨xs i, rfl⟩, h⟩⟩) m₂₀
    refine ⟨Nat.add_pos_left ha b, M₁ ⊕ M₂, sW, inferInstance,
      by rw [Fintype.card_sum, hc1, hc2], ?_⟩
    simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_sup, BoundedFormula.realize_not, BoundedFormula.realize_inf,
      BoundedFormula.realize_rel₁]
    exact ⟨⟨⟨⟨⟨hs1, hs2⟩, h1'⟩, h2'⟩,
        fun | .inl u => .inl ⟨u, rfl⟩ | .inr v => .inr ⟨v, rfl⟩⟩,
      fun x ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ by cases h1.symm.trans h2⟩

/-- The class of finite spectra is closed under product `{a * b | a ∈ S₁, b ∈ S₂}`. -/
theorem IsFiniteSpectrum.mul {S₁ S₂ : Set ℕ}
    (h₁ : IsFiniteSpectrum S₁) (h₂ : IsFiniteSpectrum S₂) :
    IsFiniteSpectrum {m : ℕ | ∃ a ∈ S₁, ∃ b ∈ S₂, m = a * b} := by
  classical
  obtain ⟨L₁, _, _, φ₁, rfl⟩ := h₁
  obtain ⟨L₂, _, _, φ₂, rfl⟩ := h₂
  obtain ⟨hF, hR⟩ := specExtLang_finite L₁ L₂
  let L := specExtLang L₁ L₂
  let j₁ := specInl L₁ L₂
  let j₂ := specInr L₁ L₂
  let P : L.Relations 1 := specRel .left
  let Q : L.Relations 1 := specRel .right
  let R : L.Relations 3 := specRel .pair
  let φ : L.Sentence := predSubstructureSentence j₁ P ⊓ predSubstructureSentence j₂ Q ⊓
    PaperLib.RelLanguage.BoundedFormula.relativizeUnary P (j₁.onSentence φ₁) ⊓
    PaperLib.RelLanguage.BoundedFormula.relativizeUnary Q (j₂.onSentence φ₂) ⊓
    (∀' (∀' (∀' (rel3 R 0 1 2 ⟹ P.boundedFormula₁ &0 ⊓ Q.boundedFormula₁ &1)))) ⊓
    (∀' (∀' ((P.boundedFormula₁ &0 ⊓ Q.boundedFormula₁ &1) ⟹
      ∃' (rel3 R 0 1 2 ⊓ ∀' (rel3 R 0 1 3 ⟹ (&(3 : Fin 4) =' &(2 : Fin 4))))))) ⊓
    (∀' (∃' (∃' (rel3 R 1 2 0 ⊓ ∀' (∀' (rel3 R 3 4 0 ⟹
      (&(3 : Fin 5) =' &(1 : Fin 5) ⊓ &(4 : Fin 5) =' &(2 : Fin 5))))))))
  refine ⟨L, hF, hR, φ, Set.ext fun n ↦ ?_⟩
  simp only [mem_finSpectrum_iff, Set.mem_ofPred_eq]
  constructor
  · -- Step 1: Decode a bijection `P × Q ≃ W` from the pairing graph `R`.
    rintro ⟨_, W, iW, fW, hcard, hW⟩
    simp only [φ, Sentence.realize_inf] at hW
    rcases hW with ⟨⟨⟨⟨⟨⟨hs1, hs2⟩, h1⟩, h2⟩, hty⟩, hex⟩, hsurj⟩
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      BoundedFormula.realize_bdEqual, BoundedFormula.realize_rel₁, Function.comp_apply,
      Term.realize_var, Sum.elim_inr, realize_rel3, snoc_at, Fin.val_zero, Fin.val_one,
      Fin.val_two, show (3 : Fin 4).1 = 3 from rfl, show (3 : Fin 5).1 = 3 from rfl,
      show (4 : Fin 5).1 = 4 from rfl, Nat.lt_irrefl, Nat.zero_lt_succ, Nat.succ_lt_succ_iff,
      dite_true, dite_false] at hty hex hsurj
    let S₁ := predSub iW j₁ P hs1
    let S₂ := predSub iW j₂ Q hs2
    have hpair (a : S₁) (b : S₂) : ∃! x : W, Structure.RelMap R ![a.1, b.1, x] :=
      hex a.1 b.1 ⟨a.2, b.2⟩
    have hinv (x : W) : ∃ (a : S₁) (b : S₂), Structure.RelMap R ![a.1, b.1, x] := by
      obtain ⟨a, b, hab, _⟩ := hsurj x
      have ht := hty a b x hab
      exact ⟨⟨a, ht.1⟩, ⟨b, ht.2⟩, hab⟩
    let e : S₁ × S₂ ≃ W :=
      { toFun := fun p ↦ (hpair p.1 p.2).choose
        invFun := fun x ↦ ((hinv x).choose, (hinv x).choose_spec.choose)
        left_inv := fun ⟨a, b⟩ ↦ by
          obtain ⟨_, _, _, hu⟩ := hsurj (hpair a b).choose
          have ha := hu a.1 b.1 (hpair a b).choose_spec.1
          have hb := hu _ _ (hinv (hpair a b).choose).choose_spec.choose_spec
          exact Prod.ext (Subtype.ext (hb.1.trans ha.1.symm)) (Subtype.ext (hb.2.trans ha.2.symm))
        right_inv := fun x ↦ ((hpair _ _).choose_spec.2 x (hinv x).choose_spec.choose_spec).symm }
    exact ⟨Fintype.card S₁, sub_mem_spectrum iW j₁ P hs1 φ₁ h1, Fintype.card S₂,
      sub_mem_spectrum iW j₂ Q hs2 φ₂ h2,
      hcard.symm.trans ((Fintype.card_congr e).symm.trans (Fintype.card_prod _ _))⟩
  · -- Step 2: Interpret `φ` on the Cartesian product `M₁ × M₂` with distinguished fibers.
    rintro ⟨a, ⟨ha, M₁, i1, _, hc1, hM₁⟩, b, ⟨hb, M₂, i2, _, hc2, hM₂⟩, rfl⟩
    obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (hc1 ▸ ha)
    obtain ⟨b₀⟩ := Fintype.card_pos_iff.mp (hc2 ▸ hb)
    let _ : L₁.Structure (M₁ × M₂) :=
      { funMap := fun {_} f₁ xs ↦ (@Structure.funMap L₁ M₁ i1 _ f₁ (fun i ↦ (xs i).1), b₀)
        RelMap := fun {_} r₁ xs ↦ @Structure.RelMap L₁ M₁ i1 _ r₁ (fun i ↦ (xs i).1) }
    let _ : L₂.Structure (M₁ × M₂) :=
      { funMap := fun {_} f₂ xs ↦ (a₀, @Structure.funMap L₂ M₂ i2 _ f₂ (fun i ↦ (xs i).2))
        RelMap := fun {_} r₂ xs ↦ @Structure.RelMap L₂ M₂ i2 _ r₂ (fun i ↦ (xs i).2) }
    let _ : specExtraLang.Structure (M₁ × M₂) :=
      { RelMap := fun {_} r xs ↦ match r with
          | .left => (xs 0).2 = b₀
          | .right => (xs 0).1 = a₀
          | .pair => (xs 0).2 = b₀ ∧ (xs 1).1 = a₀ ∧
              (xs 2).1 = (xs 0).1 ∧ (xs 2).2 = (xs 1).2
          | .mem => False }
    let sW : L.Structure (M₁ × M₂) := inferInstance
    obtain ⟨hs1, h1'⟩ := embed_relativize_sub i1 sW j₁ P φ₁ hM₁ (fun x ↦ (x, b₀))
      (fun _ _ h ↦ (Prod.ext_iff.mp h).1)
      (fun ⟨x, y⟩ ↦ ⟨fun hy ↦ ⟨x, Prod.ext rfl hy⟩, fun ⟨_, hx⟩ ↦ (Prod.ext_iff.mp hx).2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl) a₀
    obtain ⟨hs2, h2'⟩ := embed_relativize_sub i2 sW j₂ Q φ₂ hM₂ (fun y ↦ (a₀, y))
      (fun _ _ h ↦ (Prod.ext_iff.mp h).2)
      (fun ⟨x, y⟩ ↦ ⟨fun hx ↦ ⟨y, Prod.ext hx rfl⟩, fun ⟨_, hy⟩ ↦ (Prod.ext_iff.mp hy).1⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl) b₀
    refine ⟨Nat.mul_pos ha hb, M₁ × M₂, sW, inferInstance,
      by rw [Fintype.card_prod, hc1, hc2], ?_⟩
    simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      BoundedFormula.realize_bdEqual, BoundedFormula.realize_rel₁, Function.comp_apply,
      Term.realize_var, Sum.elim_inr, realize_rel3, snoc_at, Fin.val_zero, Fin.val_one,
      Fin.val_two, show (3 : Fin 4).1 = 3 from rfl, show (3 : Fin 5).1 = 3 from rfl,
      show (4 : Fin 5).1 = 4 from rfl, Nat.lt_irrefl, Nat.zero_lt_succ, Nat.succ_lt_succ_iff,
      dite_true, dite_false]
    exact ⟨⟨⟨⟨⟨⟨hs1, hs2⟩, h1'⟩, h2'⟩, fun _ _ _ ⟨ha', hb', _, _⟩ ↦ ⟨ha', hb'⟩⟩,
        fun x y ⟨hx, hy⟩ ↦ ⟨(x.1, y.2), ⟨hx, hy, rfl, rfl⟩,
          fun z ⟨_, _, hz1, hz2⟩ ↦ Prod.ext hz1 hz2⟩⟩,
      fun x ↦ ⟨(x.1, b₀), (a₀, x.2), ⟨rfl, rfl, rfl, rfl⟩,
        fun u v ⟨hu, hv, hx1, hx2⟩ ↦ ⟨Prod.ext hx1.symm hu, Prod.ext hv hx2.symm⟩⟩⟩

/-- The class of finite spectra is closed under base-2 exponentiation `{2 ^ n | n ∈ S₁}`. -/
theorem IsFiniteSpectrum.two_pow {S₁ : Set ℕ} (h₁ : IsFiniteSpectrum S₁) :
    IsFiniteSpectrum {m : ℕ | ∃ n ∈ S₁, m = 2 ^ n} := by
  classical
  obtain ⟨L₁, _, _, φ₁, rfl⟩ := h₁
  obtain ⟨hFe, hRe⟩ := specExtraLang_finite
  obtain ⟨hF, hR⟩ := sumLang_finite L₁ specExtraLang
  let L := L₁.sum specExtraLang
  let j₁ : L₁ →ᴸ L := LHom.sumInl
  let U : L.Relations 1 := LHom.sumInr.onRelation .left
  let E : L.Relations 2 := LHom.sumInr.onRelation .mem
  let φ : L.Sentence := predSubstructureSentence j₁ U ⊓
    PaperLib.RelLanguage.BoundedFormula.relativizeUnary U (j₁.onSentence φ₁) ⊓
    (∀' (∀' (E.boundedFormula₂ &0 &1 ⟹ U.boundedFormula₁ &0))) ⊓
    (∀' (∀' ((∀' (U.boundedFormula₁ &2 ⟹ ((E.boundedFormula₂ &2 &0 ⟹ E.boundedFormula₂ &2 &1) ⊓
      (E.boundedFormula₂ &2 &1 ⟹ E.boundedFormula₂ &2 &0)))) ⟹ (&(0 : Fin 2) =' &(1 : Fin 2))))) ⊓
    (∃' (∀' (∼(E.boundedFormula₂ &1 &0)))) ⊓
    (∀' (∀' (U.boundedFormula₁ &1 ⟹ ∃' (((E.boundedFormula₂ &1 &2 ⟹ ∼(E.boundedFormula₂ &1 &0)) ⊓
      (∼(E.boundedFormula₂ &1 &0) ⟹ E.boundedFormula₂ &1 &2)) ⊓
      (∀' (∼(&(3 : Fin 4) =' &(1 : Fin 4)) ⟹
        ((E.boundedFormula₂ &3 &2 ⟹ E.boundedFormula₂ &3 &0) ⊓
          (E.boundedFormula₂ &3 &0 ⟹ E.boundedFormula₂ &3 &2))))))))
  refine ⟨L, hF, hR, φ, Set.ext fun m ↦ ?_⟩
  simp only [mem_finSpectrum_iff, Set.mem_ofPred_eq]
  constructor
  · -- Step 1: Show every `x : W` corresponds bijectively to `{u ∈ U | E u x} : U → Bool`.
    rintro ⟨_, W, iW, fW, hcard, hW⟩
    simp only [φ, Sentence.realize_inf] at hW
    rcases hW with ⟨⟨⟨⟨⟨hsub, h1⟩, hU⟩, hext⟩, hem⟩, htog⟩
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, BoundedFormula.realize_rel₁,
      BoundedFormula.realize_rel₂, Function.comp_apply, Term.realize_var, Sum.elim_inr, snoc_at,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl, Nat.lt_irrefl,
      Nat.zero_lt_succ, Nat.succ_lt_succ_iff, dite_true, dite_false] at hU hext hem htog
    let SU := predSub iW j₁ U hsub
    let toFun (x : W) (u : SU) : Bool := decide (Structure.RelMap E ![u.1, x])
    have hinj : Function.Injective toFun := fun x y hxy ↦ hext x y fun u hu ↦
      iff_iff_implies_and_implies.mp (decide_eq_decide.mp (congrFun hxy ⟨u, hu⟩))
    have hsurj : Function.Surjective toFun := fun f ↦ by
      let S : Finset SU := Finset.univ.filter fun u ↦ f u = true
      suffices hexS : ∃ x : W, ∀ u : SU, Structure.RelMap E ![u.1, x] ↔ u ∈ S by
        obtain ⟨x, hx⟩ := hexS
        refine ⟨x, funext fun u ↦ ?_⟩
        by_cases hfu : f u = true
        · simp [toFun, (hx u).mpr (by simp [S, hfu]), hfu]
        · simp [toFun, (hx u).not.mpr (by simp [S, hfu]), Bool.eq_false_iff.mpr hfu]
      induction S using Finset.induction_on with
      | empty =>
        obtain ⟨x₀, hx₀⟩ := hem
        exact ⟨x₀, fun u ↦ by simp [hx₀ u.1]⟩
      | @insert u T huT ih =>
        obtain ⟨x, hx⟩ := ih
        obtain ⟨y, ⟨_, htog2⟩, hother⟩ := htog x u.1 u.2
        refine ⟨y, fun v ↦ ?_⟩
        by_cases hv : v = u
        · subst hv
          simp [htog2 ((hx v).not.mpr huT)]
        · have ho := hother v.1 (fun h ↦ hv (Subtype.ext h))
          rw [Finset.mem_insert, or_iff_right hv, ← hx v]
          exact ⟨ho.1, ho.2⟩
    exact ⟨Fintype.card SU, sub_mem_spectrum iW j₁ U hsub φ₁ h1,
      by rw [← hcard, Fintype.card_congr (Equiv.ofBijective toFun ⟨hinj, hsurj⟩),
        Fintype.card_fun, Fintype.card_bool]⟩
  · -- Step 2: Realize `φ` on `M₁ → Bool` via indicator embeddings `m ↦ (fun m' ↦ m' = m)`.
    rintro ⟨n, ⟨hn, M₁, i1, _, hc1, hM₁⟩, rfl⟩
    obtain ⟨m₀⟩ := Fintype.card_pos_iff.mp (hc1 ▸ hn)
    let W := M₁ → Bool
    let ι (m : M₁) : W := fun m' ↦ decide (m' = m)
    have hι_inj : Function.Injective ι := fun m₁ m₂ h ↦ by
      have hm := congrFun h m₁
      simpa [ι] using hm
    let _ : L₁.Structure W :=
      { funMap := fun {_} f₁ xs ↦ if h : ∀ i, ∃ m : M₁, xs i = ι m then
          ι (@Structure.funMap L₁ M₁ i1 _ f₁ fun i ↦ (h i).choose) else fun _ ↦ false
        RelMap := fun {_} r₁ xs ↦
          ∃ g : Fin _ → M₁, (∀ i, xs i = ι (g i)) ∧ @Structure.RelMap L₁ M₁ i1 _ r₁ g }
    let _ : specExtraLang.Structure W :=
      { RelMap := fun {_} r xs ↦ match r with
          | .left => ∃ m : M₁, xs 0 = ι m
          | .mem => ∃ m : M₁, xs 0 = ι m ∧ xs 1 m = true
          | _ => False }
    let sW : L.Structure W := inferInstance
    have hfun_ι {k : ℕ} (f : L₁.Functions k) (gs : Fin k → M₁) :
        @Structure.funMap L W sW k (j₁.onFunction f) (ι ∘ gs) =
          ι (@Structure.funMap L₁ M₁ i1 k f gs) := by
      have h' : ∀ i : Fin k, ∃ m : M₁, (ι ∘ gs) i = ι m := fun i ↦ ⟨gs i, rfl⟩
      change (if h : ∀ i, ∃ m : M₁, (ι ∘ gs) i = ι m then
        ι (@Structure.funMap L₁ M₁ i1 k f fun i ↦ (h i).choose) else fun _ ↦ false) = _
      split_ifs
      exact congrArg ι (congrArg (@Structure.funMap L₁ M₁ i1 k f)
        (funext fun i ↦ hι_inj (h' i).choose_spec.symm))
    have hrel_ι {k : ℕ} (R : L₁.Relations k) (gs : Fin k → M₁) :
        @Structure.RelMap L W sW k (j₁.onRelation R) (ι ∘ gs) ↔
          @Structure.RelMap L₁ M₁ i1 k R gs := by
      refine ⟨?_, fun hR ↦ ⟨gs, fun _ ↦ rfl, hR⟩⟩
      rintro ⟨g, hg, hR⟩
      have hgs : gs = g := funext fun i ↦ hι_inj (hg i)
      rwa [hgs]
    obtain ⟨hs1, h1'⟩ := embed_relativize_sub i1 sW j₁ U φ₁ hM₁ ι hι_inj (fun _ ↦ .rfl)
      hfun_ι hrel_ι m₀
    refine ⟨Nat.two_pow_pos n, W, sW, inferInstance, by simp [W, hc1], ?_⟩
    simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, BoundedFormula.realize_rel₁,
      BoundedFormula.realize_rel₂, Function.comp_apply, Term.realize_var, Sum.elim_inr, snoc_at,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl, Nat.lt_irrefl,
      Nat.zero_lt_succ, Nat.succ_lt_succ_iff, dite_true, dite_false]
    refine ⟨⟨⟨⟨⟨hs1, h1'⟩, fun _ _ ⟨m, hm, _⟩ ↦ ⟨m, hm⟩⟩, fun x y hxy ↦ funext fun m ↦ ?_⟩,
        ⟨fun _ ↦ false, fun _ ⟨_, _, hf⟩ ↦ Bool.false_ne_true hf⟩⟩, fun x u ⟨m, hu⟩ ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := hxy (ι m) ⟨m, rfl⟩
      exact Bool.eq_iff_iff.mpr
        ⟨fun hx ↦ let ⟨m', hm', hy⟩ := h1 ⟨m, rfl, hx⟩; (hι_inj hm') ▸ hy,
         fun hy ↦ let ⟨m', hm', hx⟩ := h2 ⟨m, rfl, hy⟩; (hι_inj hm') ▸ hx⟩
    · refine ⟨fun m' ↦ if m' = m then !x m else x m', ⟨⟨?_, ?_⟩, ?_⟩⟩
      · rintro ⟨m', hm', hny⟩ ⟨m'', hm'', hx⟩
        rw [hι_inj (hm'.symm.trans hu)] at hny
        rw [hι_inj (hm''.symm.trans hu)] at hx
        dsimp at hx
        simp [hx] at hny
      · intro hnx
        refine ⟨m, hu, ?_⟩
        have hxt : x m = false := Bool.eq_false_iff.mpr fun h ↦ hnx ⟨m, hu, h⟩
        simp [hxt]
      · intro v hv
        refine ⟨fun ⟨m', hm', hy⟩ ↦ ?_, fun ⟨m', hm', hx⟩ ↦ ?_⟩
        · have hne : m' ≠ m := fun h ↦ hv (hm'.trans (h ▸ hu.symm))
          exact ⟨m', hm', by simpa [hne] using hy⟩
        · have hne : m' ≠ m := fun h ↦ hv (hm'.trans (h ▸ hu.symm))
          exact ⟨m', hm', by simpa [hne] using hx⟩

/-- Scholz finite-spectrum closure: the class of finite spectra (`IsFiniteSpectrum`) is closed under
union, intersection, Minkowski sum (`+`), product (`*`), and base-2 exponentiation (`2 ^ ·`). -/
theorem scholzSpectrum_closedUnder_unionInterProdExp :
    (∀ {S₁ S₂ : Set ℕ}, IsFiniteSpectrum S₁ → IsFiniteSpectrum S₂ → IsFiniteSpectrum (S₁ ∪ S₂)) ∧
    (∀ {S₁ S₂ : Set ℕ}, IsFiniteSpectrum S₁ → IsFiniteSpectrum S₂ → IsFiniteSpectrum (S₁ ∩ S₂)) ∧
    (∀ {S₁ S₂ : Set ℕ}, IsFiniteSpectrum S₁ → IsFiniteSpectrum S₂ →
      IsFiniteSpectrum {m : ℕ | ∃ a ∈ S₁, ∃ b ∈ S₂, m = a + b}) ∧
    (∀ {S₁ S₂ : Set ℕ}, IsFiniteSpectrum S₁ → IsFiniteSpectrum S₂ →
      IsFiniteSpectrum {m : ℕ | ∃ a ∈ S₁, ∃ b ∈ S₂, m = a * b}) ∧
    (∀ {S₁ : Set ℕ}, IsFiniteSpectrum S₁ → IsFiniteSpectrum {m : ℕ | ∃ n ∈ S₁, m = 2 ^ n}) :=
  ⟨fun h₁ h₂ ↦ h₁.union h₂, fun h₁ h₂ ↦ h₁.inter h₂, fun h₁ h₂ ↦ h₁.add h₂,
    fun h₁ h₂ ↦ h₁.mul h₂, fun h₁ ↦ h₁.two_pow⟩

-- Concrete non-vacuity check for Scholz finite-spectrum closure over `Language.empty`.
example :
    IsFiniteSpectrum ({1} : Set ℕ) ∧ IsFiniteSpectrum ({n : ℕ | 2 ≤ n}) ∧
    IsFiniteSpectrum ({n : ℕ | 0 < n}) ∧ IsFiniteSpectrum (∅ : Set ℕ) ∧
    IsFiniteSpectrum ({2} : Set ℕ) := by
  have hF : Finite (Σ l, Language.empty.Functions l) := inferInstance
  have hR : Finite (Σ l, Language.empty.Relations l) := inferInstance
  have hs1 : IsFiniteSpectrum ({1} : Set ℕ) := by
    refine ⟨Language.empty, hF, hR, ∀' (∀' (&(0 : Fin 2) =' &(1 : Fin 2))), Set.ext fun n ↦ ?_⟩
    simp only [mem_finSpectrum_iff, Set.mem_singleton_iff, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_all, BoundedFormula.realize_bdEqual, Function.comp_apply,
      Term.realize_var, Sum.elim_inr, snoc_at, Fin.val_zero, Fin.val_one, Nat.lt_irrefl,
      Nat.zero_lt_succ, dite_true, dite_false]
    refine ⟨fun ⟨hn, M, _, _, hc, hall⟩ ↦ hc ▸ (Fintype.card_eq_one_iff.mpr
        (let ⟨m⟩ := Fintype.card_pos_iff.mp (hc ▸ hn); ⟨m, fun x ↦ (hall m x).symm⟩)), ?_⟩
    rintro rfl
    exact ⟨by decide, Unit, Language.emptyStructure, inferInstance, rfl, fun _ _ ↦ rfl⟩
  have hs2 : IsFiniteSpectrum ({n : ℕ | 2 ≤ n}) := by
    refine ⟨Language.empty, hF, hR, ∃' (∃' (∼ (&(0 : Fin 2) =' &(1 : Fin 2)))), Set.ext fun n ↦ ?_⟩
    simp only [mem_finSpectrum_iff, Set.mem_ofPred_eq, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_ex, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, snoc_at, Fin.val_zero, Fin.val_one,
      Nat.lt_irrefl, Nat.zero_lt_succ, dite_true, dite_false]
    exact ⟨fun ⟨_, M, _, _, hc, ⟨x, y, hxy⟩⟩ ↦ hc ▸ Fintype.one_lt_card_iff.mpr ⟨x, y, hxy⟩,
      fun hn ↦ ⟨by omega, Fin n, Language.emptyStructure, inferInstance, Fintype.card_fin n,
        ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩⟩
  have hu : ({1} : Set ℕ) ∪ {n : ℕ | 2 ≤ n} = {n : ℕ | 0 < n} := Set.ext fun n ↦ by
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]; omega
  have hi : ({1} : Set ℕ) ∩ {n : ℕ | 2 ≤ n} = ∅ := Set.ext fun n ↦ by
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_and]; omega
  have he : {m : ℕ | ∃ n ∈ ({1} : Set ℕ), m = 2 ^ n} = {2} := Set.ext fun m ↦ by simp
  exact ⟨hs1, hs2, hu ▸ hs1.union hs2, hi ▸ hs1.inter hs2, he ▸ hs1.two_pow⟩

end PaperLib.Logic.SecondOrder
