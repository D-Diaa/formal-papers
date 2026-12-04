/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.Polarity
public import TauCeti.ModelTheory.Infinitary.Satisfiability

import PaperLib.ModelTheory.Semantics.Interpolation.Lyndon.Interpolation
import TauCeti.ModelTheory.ModelExistence.CountableModel

/-!
# Signed Monotonicity Characterization in $L_{\omega_1\omega}$

This module deduces from Lyndon's polarity-sensitive interpolation theorem the semantic
signed-monotonicity characterization of definability within prescribed function, positive relation,
and negative relation symbol budgets
(`PaperLib.FirstOrder.Language.Sentenceω.exists_equiv_relationsInSigned_subset_inter_iff` and
`PaperLib.FirstOrder.Language.Sentenceω.exists_equiv_relationsInSigned_subset_iff`). All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.FirstOrder.Language.Sentenceω.exists_equiv_relationsInSigned_subset_inter_iff`:
  intersection-sharpened signed monotonicity characterization of equivalence on nonempty structures
  to a sentence with prescribed function, positive relation, and negative relation symbol budgets.
- `PaperLib.FirstOrder.Language.Sentenceω.exists_equiv_relationsInSigned_subset_iff`: signed
  monotonicity characterization of equivalence on nonempty structures to a sentence within
  prescribed function, positive relation, and negative relation symbol budgets.

## References

- R. C. Lyndon, *An interpolation theorem in the predicate calculus* (1959), Pacific Journal of
  Mathematics 9(1), 129–142, `doi:10.2140/pjm.1959.9.129`.
- E. G. K. López–Escobar, *An interpolation theorem for denumerably long formulas* (1965),
  Fundamenta Mathematicae 57(3), 253–272, `doi:10.4064/fm-57-3-253-272`.
- H. J. Keisler, *Model Theory for Infinitary Logic* (1971), Studies in Logic and the Foundations
  of Mathematics 62, North-Holland, Amsterdam, ISBN `0-7204-2258-2`,
  `doi:10.1016/s0049-237x(08)x7034-x`.
- W. Hodges, *Model Theory* (1993), Cambridge University Press, ISBN `978-0-521-30442-9`,
  `doi:10.1017/cbo9780511551574`.
- D. Marker, *Lectures on Infinitary Model Theory* (2016), Cambridge University Press,
  `doi:10.1017/cbo9781316855560`.

## Tags

model theory, infinitary logic, Lyndon interpolation, signed monotonicity, preservation theorem
-/

public section

universe u v w

open FirstOrder FirstOrder.Language
open FirstOrder.Language.BoundedFormulaInf

namespace PaperLib.FirstOrder.Language

/-! ### Signed monotonicity characterization -/

section Monotonicity

variable {L : Language.{u, v}}

private def dupLang (F₀ : Set (Σ k, L.Functions k)) : Language.{u, v} where
  Functions k := {f : L.Functions k // ⟨k, f⟩ ∈ F₀} ⊕ L.Functions k ⊕ L.Functions k
  Relations k := L.Relations k ⊕ L.Relations k

private abbrev dupRelInl (F₀ : Set (Σ k, L.Functions k)) {k : ℕ} (R : L.Relations k) :
    (dupLang F₀).Relations k := Sum.inl R

private abbrev dupRelInr (F₀ : Set (Σ k, L.Functions k)) {k : ℕ} (R : L.Relations k) :
    (dupLang F₀).Relations k := Sum.inr R

private noncomputable def dupFunLeft (F₀ : Set (Σ k, L.Functions k)) {k : ℕ}
    (f : L.Functions k) : (dupLang F₀).Functions k :=
  @dite _ (⟨k, f⟩ ∈ F₀) (Classical.propDecidable _)
    (fun hf ↦ Sum.inl ⟨f, hf⟩) (fun _ ↦ Sum.inr (Sum.inl f))

private noncomputable def dupFunRight (F₀ : Set (Σ k, L.Functions k)) {k : ℕ}
    (f : L.Functions k) : (dupLang F₀).Functions k :=
  @dite _ (⟨k, f⟩ ∈ F₀) (Classical.propDecidable _)
    (fun hf ↦ Sum.inl ⟨f, hf⟩) (fun _ ↦ Sum.inr (Sum.inr f))

private theorem dupFunLeft_of_mem {F₀ : Set (Σ k, L.Functions k)} {k : ℕ} {f : L.Functions k}
    (hf : ⟨k, f⟩ ∈ F₀) : dupFunLeft F₀ f = Sum.inl ⟨f, hf⟩ := dite_eq_left_of_eq_true (eq_true hf)

private theorem dupFunLeft_of_notMem {F₀ : Set (Σ k, L.Functions k)} {k : ℕ} {f : L.Functions k}
    (hf : ⟨k, f⟩ ∉ F₀) : dupFunLeft F₀ f = Sum.inr (.inl f) :=
  dite_eq_right_of_eq_false (eq_false hf)

private theorem dupFunRight_of_mem {F₀ : Set (Σ k, L.Functions k)} {k : ℕ} {f : L.Functions k}
    (hf : ⟨k, f⟩ ∈ F₀) : dupFunRight F₀ f = Sum.inl ⟨f, hf⟩ := dite_eq_left_of_eq_true (eq_true hf)

private theorem dupFunRight_of_notMem {F₀ : Set (Σ k, L.Functions k)} {k : ℕ} {f : L.Functions k}
    (hf : ⟨k, f⟩ ∉ F₀) : dupFunRight F₀ f = Sum.inr (.inr f) :=
  dite_eq_right_of_eq_false (eq_false hf)

private noncomputable def dupLHomLeft (F₀ : Set (Σ k, L.Functions k)) : L →ᴸ dupLang F₀ where
  onFunction {_} f := dupFunLeft F₀ f
  onRelation {_} R := dupRelInl F₀ R

private noncomputable def dupLHomRight (F₀ : Set (Σ k, L.Functions k)) : L →ᴸ dupLang F₀ where
  onFunction {_} f := dupFunRight F₀ f
  onRelation {_} R := dupRelInr F₀ R

private def monoAtomPos {F₀ : Set (Σ k, L.Functions k)} {k : ℕ} (R : L.Relations k) :
    (dupLang F₀).Sentenceω :=
  ((rel (dupRelInl F₀ R) fun i ↦ Term.var (Sum.inr i)).imp
    (rel (dupRelInr F₀ R) fun i ↦ Term.var (Sum.inr i))).alls

private def monoAtomNeg {F₀ : Set (Σ k, L.Functions k)} {k : ℕ} (R : L.Relations k) :
    (dupLang F₀).Sentenceω :=
  ((rel (dupRelInr F₀ R) fun i ↦ Term.var (Sum.inr i)).imp
    (rel (dupRelInl F₀ R) fun i ↦ Term.var (Sum.inr i))).alls

private theorem realize_monoAtomPos {F₀ : Set (Σ k, L.Functions k)} {M : Type w}
    [D : (dupLang F₀).Structure M] {k : ℕ} (R : L.Relations k) :
    BoundedFormulaInf.Realize (monoAtomPos (F₀ := F₀) R) (Empty.elim : Empty → M) default ↔
      ∀ xs : Fin k → M, @Structure.RelMap (dupLang F₀) M D k (dupRelInl F₀ R) xs →
        @Structure.RelMap (dupLang F₀) M D k (dupRelInr F₀ R) xs := by
  simp [monoAtomPos]

private theorem realize_monoAtomNeg {F₀ : Set (Σ k, L.Functions k)} {M : Type w}
    [D : (dupLang F₀).Structure M] {k : ℕ} (R : L.Relations k) :
    BoundedFormulaInf.Realize (monoAtomNeg (F₀ := F₀) R) (Empty.elim : Empty → M) default ↔
      ∀ xs : Fin k → M, @Structure.RelMap (dupLang F₀) M D k (dupRelInr F₀ R) xs →
        @Structure.RelMap (dupLang F₀) M D k (dupRelInl F₀ R) xs := by
  simp [monoAtomNeg]

private noncomputable def monoSentence (F₀ : Set (Σ k, L.Functions k))
    (P₀ N₀ : Set (Σ k, L.Relations k)) (hP₀ : P₀.Countable) (hN₀ : N₀.Countable) :
    (dupLang F₀).Sentenceω :=
  iInfAlong (TauCeti.IndexCoding.ofEncodableWith hP₀.toEncodable)
    (fun r : P₀ ↦ monoAtomPos r.1.2) ⊓
  iInfAlong (TauCeti.IndexCoding.ofEncodableWith hN₀.toEncodable)
    (fun r : N₀ ↦ monoAtomNeg r.1.2)

private theorem functionsIn_monoSentence (F₀ : Set (Σ k, L.Functions k))
    (P₀ N₀ : Set (Σ k, L.Relations k)) (hP₀ : P₀.Countable) (hN₀ : N₀.Countable) :
    (monoSentence F₀ P₀ N₀ hP₀ hN₀).functionsIn = ∅ := by
  simp [monoSentence, monoAtomPos, monoAtomNeg, functionsIn_iInfAlong]

private theorem relationsInSigned_monoSentence_subset (F₀ : Set (Σ k, L.Functions k))
    (P₀ N₀ : Set (Σ k, L.Relations k)) (hP₀ : P₀.Countable) (hN₀ : N₀.Countable) (s : Bool) :
    (monoSentence F₀ P₀ N₀ hP₀ hN₀).relationsInSigned s ⊆
      (fun r : Σ k, L.Relations k ↦ (⟨r.1, dupRelInl F₀ r.2⟩ : Σ k, (dupLang F₀).Relations k)) ''
        (if s then N₀ else P₀) ∪
      (fun r : Σ k, L.Relations k ↦ (⟨r.1, dupRelInr F₀ r.2⟩ : Σ k, (dupLang F₀).Relations k)) ''
        (if s then P₀ else N₀) := by
  simp only [monoSentence, relationsInSigned_inf, relationsInSigned_iInfAlong]
  refine Set.union_subset (Set.iUnion_subset fun ⟨⟨k, R⟩, hR⟩ ↦ ?_)
    (Set.iUnion_subset fun ⟨⟨k, R⟩, hR⟩ ↦ ?_)
  · cases s <;> simp only [monoAtomPos, relationsInSigned_alls, relationsInSigned_imp,
      Bool.not_false, Bool.not_true, relationsInSigned_rel, Bool.false_eq_true, ↓reduceIte,
      Set.union_empty, Set.empty_union, Set.singleton_subset_iff]
    · exact Or.inl ⟨⟨k, R⟩, hR, rfl⟩
    · exact Or.inr ⟨⟨k, R⟩, hR, rfl⟩
  · cases s <;> simp only [monoAtomNeg, relationsInSigned_alls, relationsInSigned_imp,
      Bool.not_false, Bool.not_true, relationsInSigned_rel, Bool.false_eq_true, ↓reduceIte,
      Set.union_empty, Set.empty_union, Set.singleton_subset_iff]
    · exact Or.inr ⟨⟨k, R⟩, hR, rfl⟩
    · exact Or.inl ⟨⟨k, R⟩, hR, rfl⟩

@[instance_reducible]
private def dupDiagStructure {F₀ : Set (Σ k, L.Functions k)} {M : Type w}
    (S : L.Structure M) : (dupLang F₀).Structure M where
  funMap {k}
    | Sum.inl f, xs => @Structure.funMap L M S k f.1 xs
    | Sum.inr (Sum.inl f), xs | Sum.inr (Sum.inr f), xs => @Structure.funMap L M S k f xs
  RelMap {k}
    | Sum.inl R, xs | Sum.inr R, xs => @Structure.RelMap L M S k R xs

private theorem isExpansionOn_dupDiagStructure_left {F₀ : Set (Σ k, L.Functions k)} {M : Type w}
    (S : L.Structure M) :
    @LHom.IsExpansionOn L (dupLang F₀) (dupLHomLeft F₀) M S (dupDiagStructure S) :=
  @LHom.IsExpansionOn.mk L (dupLang F₀) (dupLHomLeft F₀) M S (dupDiagStructure S)
    (fun {_} f xs ↦ by
      change (dupDiagStructure S).funMap (dupFunLeft F₀ f) xs = _
      by_cases hf : ⟨_, f⟩ ∈ F₀
      · rw [dupFunLeft_of_mem hf]; rfl
      · rw [dupFunLeft_of_notMem hf]; rfl) (fun _ _ ↦ rfl)

private theorem isExpansionOn_dupDiagStructure_right {F₀ : Set (Σ k, L.Functions k)} {M : Type w}
    (S : L.Structure M) :
    @LHom.IsExpansionOn L (dupLang F₀) (dupLHomRight F₀) M S (dupDiagStructure S) :=
  @LHom.IsExpansionOn.mk L (dupLang F₀) (dupLHomRight F₀) M S (dupDiagStructure S)
    (fun {_} f xs ↦ by
      change (dupDiagStructure S).funMap (dupFunRight F₀ f) xs = _
      by_cases hf : ⟨_, f⟩ ∈ F₀
      · rw [dupFunRight_of_mem hf]; rfl
      · rw [dupFunRight_of_notMem hf]; rfl) (fun _ _ ↦ rfl)

@[instance_reducible]
private noncomputable def patchOutside {M : Type w}
    (F : Set (Σ k, L.Functions k)) (R : Set (Σ k, L.Relations k))
    (S₀ S₁ : L.Structure M) : L.Structure M where
  funMap {k} f xs :=
    @dite _ (⟨k, f⟩ ∈ F) (Classical.propDecidable _)
      (fun _ ↦ @Structure.funMap L M S₁ k f xs) (fun _ ↦ @Structure.funMap L M S₀ k f xs)
  RelMap {k} r xs :=
    @dite _ (⟨k, r⟩ ∈ R) (Classical.propDecidable _)
      (fun _ ↦ @Structure.RelMap L M S₁ k r xs) (fun _ ↦ @Structure.RelMap L M S₀ k r xs)

private theorem realize_patchOutside_iff {M : Type w} (φ : L.Sentenceω)
    (S₀ S₁ : L.Structure M) :
    @SentenceInf.Realize L ℕ φ M (patchOutside φ.functionsIn φ.relationsIn S₀ S₁) ↔
      @SentenceInf.Realize L ℕ φ M S₁ := by
  let S₁' := patchOutside φ.functionsIn φ.relationsIn S₀ S₁
  rw [@SentenceInf.realize_def L ℕ φ M S₁', @FormulaInf.realize_def L ℕ Empty M S₁' φ,
    @SentenceInf.realize_def L ℕ φ M S₁, @FormulaInf.realize_def L ℕ Empty M S₁ φ]
  exact φ.realize_congr_of_agreeOn S₁' S₁
    (fun {_} _ hf _ ↦ dite_eq_left_of_eq_true (eq_true hf))
    (fun {_} _ hr _ ↦ Iff.of_eq (dite_eq_left_of_eq_true (eq_true hr)))
    Empty.elim default

private theorem signed_pullback_bound {F₀ : Set (Σ k, L.Functions k)}
    {P₀ N₀ : Set (Σ k, L.Relations k)} {hP₀ : P₀.Countable} {hN₀ : N₀.Countable}
    {φ : L.Sentenceω} {θ' : (dupLang F₀).Sentenceω} {B : Set (Σ k, L.Relations k)} (s : Bool)
    (hB : (if s then P₀ else N₀) ⊆ B)
    (hθ' : θ'.relationsInSigned s ⊆
      ((dupLHomLeft F₀).onBoundedFormulaInf φ ⊓
        monoSentence F₀ P₀ N₀ hP₀ hN₀).relationsInSigned s ∩
      ((dupLHomRight F₀).onBoundedFormulaInf φ).relationsInSigned s) :
    θ'.relationsInSigned s ⊆
      (fun r : Σ k, L.Relations k ↦ ⟨r.1, (dupLHomRight F₀).onRelation r.2⟩) ''
        (B ∩ φ.relationsInSigned s) := by
  rintro x hx
  obtain ⟨hx₀, hx₁⟩ := hθ' hx
  rw [relationsInSigned_inf, LHom.relationsInSigned_onBoundedFormulaInf] at hx₀
  rw [LHom.relationsInSigned_onBoundedFormulaInf] at hx₁
  obtain ⟨⟨k₁, R₁⟩, hR₁, rfl⟩ := hx₁
  rcases hx₀ with ⟨⟨k₀, R₀⟩, -, h0⟩ | hmono₀
  · obtain ⟨rfl, hReq⟩ := Sigma.mk.inj_iff.1 h0; cases eq_of_heq hReq
  · rcases relationsInSigned_monoSentence_subset F₀ P₀ N₀ hP₀ hN₀ s hmono₀ with
      ⟨⟨k₀, R₀⟩, -, h0⟩ | ⟨⟨k₀, R₀⟩, hR₀, h0⟩
    · obtain ⟨rfl, hReq⟩ := Sigma.mk.inj_iff.1 h0; cases eq_of_heq hReq
    · obtain ⟨rfl, hReq⟩ := Sigma.mk.inj_iff.1 h0
      obtain rfl := Sum.inr.inj (eq_of_heq hReq)
      exact ⟨⟨k₀, R₀⟩, ⟨hB hR₀, hR₁⟩, rfl⟩

/-- **Intersection-sharpened signed monotonicity characterization.** For any `φ : L.Sentenceω` and
symbol budgets `F : Set (Σ k, L.Functions k)` and `P N : Set (Σ k, L.Relations k)`, `φ` is
equivalent on nonempty structures to some `θ : L.Sentenceω` with
`θ.functionsIn ⊆ F ∩ φ.functionsIn`, `θ.positiveRelationsIn ⊆ P ∩ φ.positiveRelationsIn`, and
`θ.negativeRelationsIn ⊆ N ∩ φ.negativeRelationsIn` if and only if on every nonempty carrier
`M : Type (max u v)`, realization of `φ` transfers from `S` to `S'` whenever `S` and `S'` agree on
`F`, `S'` enlarges every relation in `P`, and `S'` shrinks every relation in `N`. -/
theorem Sentenceω.exists_equiv_relationsInSigned_subset_inter_iff (φ : L.Sentenceω)
    (F : Set (Σ k, L.Functions k)) (P N : Set (Σ k, L.Relations k)) :
    (∃ θ : L.Sentenceω, θ.functionsIn ⊆ F ∩ φ.functionsIn ∧
      θ.positiveRelationsIn ⊆ P ∩ φ.positiveRelationsIn ∧
      θ.negativeRelationsIn ⊆ N ∩ φ.negativeRelationsIn ∧
      φ.Entails θ ∧ θ.Entails φ) ↔
    ∀ (M : Type (max u v)) [Nonempty M] (S S' : L.Structure M),
      (∀ {k} (f : L.Functions k), ⟨k, f⟩ ∈ F →
        ∀ xs, @Structure.funMap L M S k f xs = @Structure.funMap L M S' k f xs) →
      (∀ {k} (R : L.Relations k), ⟨k, R⟩ ∈ P →
        ∀ xs, @Structure.RelMap L M S k R xs → @Structure.RelMap L M S' k R xs) →
      (∀ {k} (R : L.Relations k), ⟨k, R⟩ ∈ N →
        ∀ xs, @Structure.RelMap L M S' k R xs → @Structure.RelMap L M S k R xs) →
      @SentenceInf.Realize L ℕ φ M S → @SentenceInf.Realize L ℕ φ M S' := by
  constructor
  · rintro ⟨θ, hF, hP, hN, hφθ, hθφ⟩ M _ S S' hFS hPS hNS hφS
    exact @Sentenceω.Entails.realize L θ φ hθφ M S' ‹_› <|
      SentenceInf.realize_mono_of_agreeOn_functionsIn θ S S'
        (fun f hf ↦ hFS f (hF hf).1) (fun R hR ↦ hPS R (hP hR).1) (fun R hR ↦ hNS R (hN hR).1)
        (@Sentenceω.Entails.realize L φ θ hφθ M S ‹_› hφS)
  · intro hmono
    let F₀ : Set (Σ k, L.Functions k) := F ∩ φ.functionsIn
    let P₀ : Set (Σ k, L.Relations k) := P ∩ φ.relationsIn
    let N₀ : Set (Σ k, L.Relations k) := N ∩ φ.relationsIn
    have hP₀ : P₀.Countable := φ.relationsIn_countable.mono Set.inter_subset_right
    have hN₀ : N₀.Countable := φ.relationsIn_countable.mono Set.inter_subset_right
    let g₀ := dupLHomLeft F₀
    let g₁ := dupLHomRight F₀
    have hent : Sentenceω.Entails (g₀.onBoundedFormulaInf φ ⊓ monoSentence F₀ P₀ N₀ hP₀ hN₀)
        (g₁.onBoundedFormulaInf φ) := by
      refine Sentenceω.entails_iff.2 fun M iD _ hM ↦ ?_
      obtain ⟨hφ₀M, hmonoM⟩ := SentenceInf.realize_inf.1 hM
      let S₀ : L.Structure M := g₀.reduct M
      let S₁ : L.Structure M := g₁.reduct M
      let S₁' : L.Structure M := patchOutside φ.functionsIn φ.relationsIn S₀ S₁
      have hφS₀ : @SentenceInf.Realize L ℕ φ M S₀ :=
        (@LHom.realize_sentenceInf_onBoundedFormulaInf L (dupLang F₀) ℕ g₀ M S₀ iD
          (LHom.isExpansionOn_reduct g₀ M) φ).1 hφ₀M
      rw [monoSentence, SentenceInf.realize_inf, SentenceInf.realize_def, FormulaInf.realize_def,
        SentenceInf.realize_def, FormulaInf.realize_def, realize_iInfAlong,
        realize_iInfAlong] at hmonoM
      have hφS₁' : @SentenceInf.Realize L ℕ φ M S₁' := by
        refine hmono M S₀ S₁' (fun {k} f hf xs ↦ ?_) (fun {k} R hR xs hR₀ ↦ ?_)
          (fun {k} R hR xs hR₁' ↦ ?_) hφS₀
        · by_cases hfφ : ⟨k, f⟩ ∈ φ.functionsIn
          · have hf₀ : ⟨k, f⟩ ∈ F₀ := ⟨hf, hfφ⟩
            rw [show @Structure.funMap L M S₁' k f xs = @Structure.funMap L M S₁ k f xs from
              dite_eq_left_of_eq_true (eq_true hfφ)]
            change @Structure.funMap (dupLang F₀) M iD k (dupFunLeft F₀ f) xs =
              @Structure.funMap (dupLang F₀) M iD k (dupFunRight F₀ f) xs
            rw [dupFunLeft_of_mem hf₀, dupFunRight_of_mem hf₀]
          · exact (show @Structure.funMap L M S₁' k f xs = @Structure.funMap L M S₀ k f xs from
              dite_eq_right_of_eq_false (eq_false hfφ)).symm
        · by_cases hRφ : ⟨k, R⟩ ∈ φ.relationsIn
          · exact (Iff.of_eq (dite_eq_left_of_eq_true (eq_true hRφ))).2
              ((realize_monoAtomPos R).1 (hmonoM.1 ⟨⟨k, R⟩, ⟨hR, hRφ⟩⟩) xs hR₀)
          · exact (Iff.of_eq (dite_eq_right_of_eq_false (eq_false hRφ))).2 hR₀
        · by_cases hRφ : ⟨k, R⟩ ∈ φ.relationsIn
          · exact (realize_monoAtomNeg R).1 (hmonoM.2 ⟨⟨k, R⟩, ⟨hR, hRφ⟩⟩) xs
              ((Iff.of_eq (dite_eq_left_of_eq_true (eq_true hRφ))).1 hR₁')
          · exact (Iff.of_eq (dite_eq_right_of_eq_false (eq_false hRφ))).1 hR₁'
      exact (@LHom.realize_sentenceInf_onBoundedFormulaInf L (dupLang F₀) ℕ g₁ M S₁ iD
        (LHom.isExpansionOn_reduct g₁ M) φ).2 ((realize_patchOutside_iff φ S₀ S₁).1 hφS₁')
    obtain ⟨θ', hθ'F, hθ'R, h₁, h₂⟩ := lyndon_interpolation_interpolation _ _ hent
    have hF_sub : θ'.functionsIn ⊆
        (fun s : Σ k, L.Functions k ↦ ⟨s.1, g₁.onFunction s.2⟩) '' F₀ := fun x hx ↦ by
      obtain ⟨hx₀, hx₁⟩ := hθ'F hx
      rw [functionsIn_inf, functionsIn_monoSentence, Set.union_empty,
        LHom.functionsIn_onBoundedFormulaInf] at hx₀
      obtain ⟨⟨_, f₀⟩, -, rfl⟩ := hx₀
      obtain ⟨⟨k₁, f₁⟩, -, heq⟩ := (LHom.functionsIn_onBoundedFormulaInf g₁ φ ▸ hx₁ : _)
      obtain ⟨rfl, hfeq⟩ := Sigma.mk.inj_iff.1 heq
      have hfeq' : dupFunRight F₀ f₁ = dupFunLeft F₀ f₀ := eq_of_heq hfeq
      by_cases hm₁ : ⟨k₁, f₁⟩ ∈ F₀
      · exact ⟨⟨k₁, f₁⟩, hm₁, heq⟩
      · rw [dupFunRight_of_notMem hm₁] at hfeq'
        by_cases hm₀ : ⟨k₁, f₀⟩ ∈ F₀
        · rw [dupFunLeft_of_mem hm₀] at hfeq'; cases hfeq'
        · rw [dupFunLeft_of_notMem hm₀] at hfeq'; cases Sum.inr.inj hfeq'
    obtain ⟨θ, rfl, hθF, hθP, hθN⟩ :=
      g₁.exists_eq_onBoundedFormulaInf_of_relationsInSigned_subset θ' hF_sub
        (signed_pullback_bound true Set.inter_subset_left (hθ'R true))
        (signed_pullback_bound false Set.inter_subset_left (hθ'R false))
    refine ⟨θ, hθF, hθP, hθN, ?_, ?_⟩
    · refine Sentenceω.entails_iff.2 fun M iM _ hφM ↦ ?_
      let D := dupDiagStructure (F₀ := F₀) iM
      have hmonoD : @SentenceInf.Realize (dupLang F₀) ℕ (monoSentence F₀ P₀ N₀ hP₀ hN₀) M D := by
        rw [monoSentence, @SentenceInf.realize_inf _ _ M D, @SentenceInf.realize_def _ ℕ _ M D,
          @FormulaInf.realize_def _ ℕ Empty M D, @SentenceInf.realize_def _ ℕ _ M D,
          @FormulaInf.realize_def _ ℕ Empty M D, realize_iInfAlong, realize_iInfAlong]
        exact ⟨fun ⟨⟨k, R⟩, _⟩ ↦ (@realize_monoAtomPos L F₀ M D k R).2 fun _ ↦ id,
          fun ⟨⟨k, R⟩, _⟩ ↦ (@realize_monoAtomNeg L F₀ M D k R).2 fun _ ↦ id⟩
      exact (@LHom.realize_sentenceInf_onBoundedFormulaInf L (dupLang F₀) ℕ g₁ M iM D
          (isExpansionOn_dupDiagStructure_right iM) θ).1 <|
        @Sentenceω.Entails.realize _ _ _ h₁ M D ‹_› <| (@SentenceInf.realize_inf _ _ M D).2
          ⟨(@LHom.realize_sentenceInf_onBoundedFormulaInf L (dupLang F₀) ℕ g₀ M iM D
              (isExpansionOn_dupDiagStructure_left iM) φ).2 hφM, hmonoD⟩
    · refine Sentenceω.entails_iff.2 fun M iM _ hθM ↦ ?_
      let D := dupDiagStructure (F₀ := F₀) iM
      have hexp₁ := isExpansionOn_dupDiagStructure_right (F₀ := F₀) iM
      exact (@LHom.realize_sentenceInf_onBoundedFormulaInf L (dupLang F₀) ℕ g₁ M iM D hexp₁ φ).1
        (@Sentenceω.Entails.realize _ _ _ h₂ M D ‹_›
          ((@LHom.realize_sentenceInf_onBoundedFormulaInf L (dupLang F₀) ℕ g₁ M iM D hexp₁ θ).2
            hθM))

/-- **Signed monotonicity characterization.** For any `φ : L.Sentenceω` and symbol budgets
`F : Set (Σ k, L.Functions k)` and `P N : Set (Σ k, L.Relations k)`, `φ` is equivalent on nonempty
structures to some `θ : L.Sentenceω` with `θ.functionsIn ⊆ F`, `θ.positiveRelationsIn ⊆ P`, and
`θ.negativeRelationsIn ⊆ N` if and only if on every nonempty carrier `M : Type (max u v)`,
realization of `φ` transfers from `S` to `S'` whenever `S` and `S'` agree on `F`, `S'` enlarges
every relation in `P`, and `S'` shrinks every relation in `N`. -/
theorem Sentenceω.exists_equiv_relationsInSigned_subset_iff (φ : L.Sentenceω)
    (F : Set (Σ k, L.Functions k)) (P N : Set (Σ k, L.Relations k)) :
    (∃ θ : L.Sentenceω, θ.functionsIn ⊆ F ∧ θ.positiveRelationsIn ⊆ P ∧
      θ.negativeRelationsIn ⊆ N ∧ φ.Entails θ ∧ θ.Entails φ) ↔
    ∀ (M : Type (max u v)) [Nonempty M] (S S' : L.Structure M),
      (∀ {k} (f : L.Functions k), ⟨k, f⟩ ∈ F →
        ∀ xs, @Structure.funMap L M S k f xs = @Structure.funMap L M S' k f xs) →
      (∀ {k} (R : L.Relations k), ⟨k, R⟩ ∈ P →
        ∀ xs, @Structure.RelMap L M S k R xs → @Structure.RelMap L M S' k R xs) →
      (∀ {k} (R : L.Relations k), ⟨k, R⟩ ∈ N →
        ∀ xs, @Structure.RelMap L M S' k R xs → @Structure.RelMap L M S k R xs) →
      @SentenceInf.Realize L ℕ φ M S → @SentenceInf.Realize L ℕ φ M S' := by
  rw [← Sentenceω.exists_equiv_relationsInSigned_subset_inter_iff]
  refine ⟨fun ⟨θ, hF, hP, hN, hφθ, hθφ⟩ ↦ ?_, fun ⟨θ, hF, hP, hN, hφθ, hθφ⟩ ↦
    ⟨θ, hF.trans Set.inter_subset_left, hP.trans Set.inter_subset_left,
      hN.trans Set.inter_subset_left, hφθ, hθφ⟩⟩
  obtain ⟨χ, hχF, hχR, hφχ, hχφ⟩ := lyndon_interpolation_interpolation φ θ hφθ
  exact ⟨χ, hχF.trans (Set.inter_comm _ _ ▸ Set.inter_subset_inter_left _ hF),
    (hχR true).trans (Set.inter_comm _ _ ▸ Set.inter_subset_inter_left _ hP),
    (hχR false).trans (Set.inter_comm _ _ ▸ Set.inter_subset_inter_left _ hN),
    hφχ, hχφ.trans hθφ⟩

end Monotonicity

end PaperLib.FirstOrder.Language
