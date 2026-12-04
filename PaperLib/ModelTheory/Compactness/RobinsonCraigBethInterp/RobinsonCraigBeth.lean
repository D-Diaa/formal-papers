module

public import Mathlib.ModelTheory.Satisfiability
public import PaperLib.ModelTheory.Semantics.Locality

import PaperLib.ModelTheory.Saturation.ElementaryChain
import TauCeti.ModelTheory.Syntax
import Mathlib.ModelTheory.DirectLimit
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Logic.Equiv.Sum
import Mathlib.Order.Directed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Push

/-!
# Robinson's Joint Consistency, Craig Interpolation, and Beth Definability

This module formalizes elementary amalgamation via alternating elementary chains, Robinson's joint
consistency theorem, Craig's first-order interpolation theorem, Beth's definability theorem, and
Padoa's automorphism non-definability criterion in arbitrary single-sorted first-order languages
without countability hypotheses, under standard Lean axioms.

## Main definitions

- `ImplicitlyDefinesRel`, `ExplicitlyDefinesRel`.

## Main results

- Elementary amalgamation: `exists_elementaryEmbedding_of_elementarilyEquivalent`,
  `exists_elementaryAmalgamation_step`, `exists_jointExpansion_of_elementarilyEquivalent`.
- Robinson joint consistency: `robinsonJointConsistency_compactness_thm`,
  `robinsonJointConsistency_of_subset`, `robinsonJointConsistency_noSeparator`,
  `robinsonJointConsistency_symbols`, `robinsonJointConsistency_symbols_of_complete`.
- Craig interpolation: `craigInterpolation_theory_inconsistent_sumLanguage`,
  `craigInterpolation_theory_sumLanguage`, `craigInterpolation_inconsistent_sumLanguage`,
  `craigInterpolation_sumLanguage`, `craigInterpolation_inconsistent_commonLang`,
  `craigInterpolation_firstOrder_commonLang`, `craigInterpolation_theory`.
- Beth definability and Padoa's method: `bethDefinability_implicitIffExplicit`,
  `ImplicitlyDefinesRel.relMap_iff`, `not_implicitlyDefinesRel_of_automorphism`,
  `not_explicitlyDefinesRel_of_automorphism`.

## References

- A. Robinson, *A Result on Consistency and its Application to the Theory of Definition*,
  Indag. Math. (1956), DOI `10.1016/s1385-7258(56)50008-x`.
- W. Craig, *Three uses of the Herbrand-Gentzen theorem in relating model theory and proof
  theory*, J. Symbolic Logic (1957), DOI `10.2307/2963594`.
- E. W. Beth, *On Padoa's Method in the Theory of Definition*, Indag. Math. (1953),
  DOI `10.1016/s1385-7258(53)50042-3`.
- W. Hodges, *Model Theory*, Cambridge University Press, 1993,
  DOI `10.1017/cbo9780511551574`.
-/

public section

namespace PaperLib.ModelTheory.RobinsonBethEMAxGroth

open _root_.FirstOrder _root_.FirstOrder.Language

universe u v u₀ v₀ u₁ v₁ u₂ v₂ w w₁ w₂

private lemma foldr_inf_realize_sentence {L : Language.{u₀, v₀}} {M : Type w} [L.Structure M]
    (l : List L.Sentence) : (M ⊨ l.foldr (· ⊓ ·) ⊤) ↔ ∀ φ ∈ l, M ⊨ φ := by
  induction l with | nil => simp | cons a t ih => simp [ih]

/-! ### Base elementary amalgamation step -/

/-- **Base step of elementary amalgamation**: given an `L₀`-structure `M` and a nonempty
`(L₀.sum L₂)`-structure `N` with `M ≅[L₀] N`, compactness over the `L₀`-elementary diagram of
`M` together with the `(L₀.sum L₂)`-elementary diagram of `N` produces an elementary extension
`N'` of `N` in `L₀.sum L₂` receiving an `L₀`-elementary embedding from `M`. -/
theorem exists_elementaryEmbedding_of_elementarilyEquivalent
    {L₀ : Language.{u₀, v₀}} {L₂ : Language.{u₂, v₂}}
    {M : Type w₁} {N : Type w₂}
    [L₀.Structure M]
    [L₀.Structure N] [(L₀.sum L₂).Structure N] [(LHom.sumInl : L₀ →ᴸ L₀.sum L₂).IsExpansionOn N]
    [Nonempty N] (hEq : M ≅[L₀] N) :
    ∃ (N' : Type (max u₀ v₀ u₂ v₂ w₁ w₂)) (instN' : (L₀.sum L₂).Structure N'),
      Nonempty N' ∧ @Nonempty (@ElementaryEmbedding (L₀.sum L₂) N N' _ instN') ∧
      @Nonempty (@ElementaryEmbedding L₀ M N' _
        (@LHom.reduct L₀ (L₀.sum L₂) LHom.sumInl N' instN')) := by
  classical
  let φ₀ : L₀ →ᴸ (L₀.sum L₂)[[N]] := ((L₀.sum L₂).lhomWithConstants N).comp LHom.sumInl
  let ι₀ : L₀[[M]] →ᴸ ((L₀.sum L₂)[[N]])[[M]] := φ₀.addConstants M
  let ι₂ : (L₀.sum L₂)[[N]] →ᴸ ((L₀.sum L₂)[[N]])[[M]] := ((L₀.sum L₂)[[N]]).lhomWithConstants M
  have hsat : (ι₀.onTheory (L₀.elementaryDiagram M) ∪
      ι₂.onTheory ((L₀.sum L₂).elementaryDiagram N)).IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro F hF
    let G : Finset L₀[[M]].Sentence :=
      (F.subtype (· ∈ ι₀.onTheory (L₀.elementaryDiagram M))).image (fun x ↦ Classical.choose x.2)
    let τ : L₀[[M]].Sentence := G.toList.foldr (· ⊓ ·) ⊤
    have hM_τ : M ⊨ τ := (foldr_inf_realize_sentence G.toList).mpr fun σ hσ ↦ by
      rcases Finset.mem_image.mp (Finset.mem_toList.mp hσ) with ⟨x, _, rfl⟩
      exact Theory.realize_sentence_of_mem _ (Classical.choose_spec x.2).1
    let χ : L₀.Formula M := Formula.equivSentence.symm τ
    obtain ⟨w, hw⟩ := (Formula.exists_realize_equivSentence_iff_realize_exClosure (M := N)
      (φ := χ)).mpr ((hEq.realize_sentence χ.exClosure).mp
        (Formula.realize_exClosure_of_realize_equivSentence (by simpa [χ] using hM_τ)))
    let _ : (constantsOn M).Structure N := constantsOn.structure w
    let _ : (L₀.sum L₂)[[N]].Structure N := Language.withConstantsSelfStructure (L := L₀.sum L₂)
    have hN_τ : N ⊨ τ := by simpa [χ] using hw
    have _ : φ₀.IsExpansionOn N :=
      ⟨(inferInstance : (LHom.sumInl : L₀ →ᴸ L₀.sum L₂).IsExpansionOn N).map_onFunction,
       (inferInstance : (LHom.sumInl : L₀ →ᴸ L₀.sum L₂).IsExpansionOn N).map_onRelation⟩
    have _ : N ⊨ (F : (((L₀.sum L₂)[[N]])[[M]]).Theory) := ⟨fun σ hσ ↦ by
      rcases hF hσ with h0 | ⟨ρ, hρ, rfl⟩
      · rw [← (Classical.choose_spec h0).2, ι₀.realize_onSentence N]
        exact ((foldr_inf_realize_sentence G.toList).mp hN_τ) _ (Finset.mem_toList.mpr
          (Finset.mem_image.mpr ⟨⟨σ, h0⟩, Finset.mem_subtype.mpr hσ, rfl⟩))
      · rw [ι₂.realize_onSentence N]
        exact Theory.realize_sentence_of_mem ((L₀.sum L₂).elementaryDiagram N) hρ⟩
    exact Theory.Model.isSatisfiable N
  obtain ⟨N₀⟩ := hsat
  let _ : ((L₀.sum L₂)[[N]]).Structure N₀ := ι₂.reduct N₀
  let instN' : (L₀.sum L₂).Structure N₀ := ((L₀.sum L₂).lhomWithConstants N).reduct N₀
  let _ : L₀.Structure N₀ := (LHom.sumInl : L₀ →ᴸ L₀.sum L₂).reduct N₀
  let _ : L₀[[M]].Structure N₀ := ι₀.reduct N₀
  have _ : N₀ ⊨ (L₀.sum L₂).elementaryDiagram N :=
    (ι₂.onTheory_model _).mp (N₀.is_model.mono Set.subset_union_right)
  have _ : N₀ ⊨ L₀.elementaryDiagram M :=
    (ι₀.onTheory_model _).mp (N₀.is_model.mono Set.subset_union_left)
  have _ : (L₀.lhomWithConstants M).IsExpansionOn N₀ := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  exact ⟨N₀, instN', inferInstance,
    ⟨ElementaryEmbedding.ofModelsElementaryDiagram (L₀.sum L₂) N N₀⟩,
    ⟨ElementaryEmbedding.ofModelsElementaryDiagram L₀ M N₀⟩⟩

/-! ### Alternating elementary amalgamation step -/

/-- **Alternating step of elementary amalgamation**: given an `L₀`-elementary embedding
`f : A ↪ₑ[L₀] B` where `A` is a nonempty `(L₀.sum L₁)`-structure and `B` is an `L₀`-structure,
there exist an `(L₀.sum L₁)`-elementary extension `eA : A ↪ₑ[L₀.sum L₁] A'` and an
`L₀`-elementary embedding `g : B ↪ₑ[L₀] A'` satisfying `g (f a) = eA a` for all `a : A`. -/
theorem exists_elementaryAmalgamation_step
    {L₀ : Language.{u₀, v₀}} {L₁ : Language.{u₁, v₁}}
    {A : Type w₁} {B : Type w₂}
    [L₀.Structure A] [(L₀.sum L₁).Structure A] [(LHom.sumInl : L₀ →ᴸ L₀.sum L₁).IsExpansionOn A]
    [L₀.Structure B] [Nonempty A] (f : A ↪ₑ[L₀] B) :
    ∃ (A' : Type (max u₀ v₀ u₁ v₁ w₁ w₂)) (instA' : (L₀.sum L₁).Structure A'),
      Nonempty A' ∧ ∃ (eA : @ElementaryEmbedding (L₀.sum L₁) A A' _ instA')
        (g : @ElementaryEmbedding L₀ B A' _
          (@LHom.reduct L₀ (L₀.sum L₁) LHom.sumInl A' instA')),
        ∀ a : A, g (f a) = eA a := by
  classical
  let φ₀ : L₀ →ᴸ (L₀.sum L₁)[[A]] := ((L₀.sum L₁).lhomWithConstants A).comp LHom.sumInl
  let ι₁ : (L₀.sum L₁)[[A]] →ᴸ ((L₀.sum L₁)[[A]])[[B]] := ((L₀.sum L₁)[[A]]).lhomWithConstants B
  let ι₀ : L₀[[B]] →ᴸ ((L₀.sum L₁)[[A]])[[B]] := φ₀.addConstants B
  let eqSent (a : A) : (((L₀.sum L₁)[[A]])[[B]]).Sentence :=
    (Constants.term (Sum.inl ((L₀.sum L₁).con a))).equal
      (Constants.term (((L₀.sum L₁)[[A]]).con (f a)))
  have hsat : (ι₁.onTheory ((L₀.sum L₁).elementaryDiagram A) ∪
      ι₀.onTheory (L₀.elementaryDiagram B) ∪ Set.range eqSent).IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro F hF
    let G : Finset L₀[[B]].Sentence :=
      (F.subtype (· ∈ ι₀.onTheory (L₀.elementaryDiagram B))).image (fun x ↦ Classical.choose x.2)
    let K : Finset A := (F.subtype (· ∈ Set.range eqSent)).image (fun x ↦ Classical.choose x.2)
    let τ : L₀[[B]].Sentence := G.toList.foldr (· ⊓ ·) ⊤
    have hB_τ : B ⊨ τ := (foldr_inf_realize_sentence G.toList).mpr fun σ hσ ↦ by
      rcases Finset.mem_image.mp (Finset.mem_toList.mp hσ) with ⟨x, _, rfl⟩
      exact Theory.realize_sentence_of_mem _ (Classical.choose_spec x.2).1
    let φ : L₀.Formula B := Formula.equivSentence.symm τ
    have hB_φ : φ.Realize id := (Formula.realize_equivSentence B φ).mp (by simpa [φ] using hB_τ)
    let S : Finset B := φ.freeVarFinset
    let gS : S → K ⊕ S := fun b ↦
      if h : ∃ a ∈ K, f a = b.1 then Sum.inl ⟨h.choose, h.choose_spec.1⟩ else Sum.inr b
    let ψ₀ : L₀.Formula (K ⊕ S) := Formula.relabel gS (φ.restrictFreeVar id)
    have hB_ψ₀ : ψ₀.Realize (Sum.elim (fun a : K ↦ f a.1) (fun b : S ↦ b.1)) := by
      dsimp only [ψ₀]; rw [Formula.realize_relabel]
      rw [show (Sum.elim (fun a : K ↦ f a.1) (fun b : S ↦ b.1)) ∘ gS = (Subtype.val : S → B) by
        ext b; simp only [Function.comp_apply, gS]; split_ifs with h
        · exact h.choose_spec.2
        · rfl]
      exact (BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
        (v := Subtype.val) id (fun _ ↦ rfl)).mpr hB_φ
    obtain ⟨vS, hvS⟩ := Formula.realize_iExs.mp
      ((f.map_formula (ψ₀.iExs S) Subtype.val).mp (Formula.realize_iExs.mpr ⟨Subtype.val, hB_ψ₀⟩))
    let w : B → A := fun b ↦
      if h : ∃ a ∈ K, f a = b then h.choose
      else if hb : b ∈ S then vS ⟨b, hb⟩ else Classical.arbitrary A
    have hw_eq : ∀ a ∈ K, w (f a) = a := fun a ha ↦ by
      have hex : ∃ a' ∈ K, f a' = f a := ⟨a, ha, rfl⟩
      dsimp only [w]; rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact f.injective hex.choose_spec.2
    have hA_φ : φ.Realize w := by
      refine (BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
        (v := w ∘ Subtype.val) w (fun _ ↦ rfl)).mp ?_
      dsimp only [ψ₀] at hvS; rw [Formula.realize_relabel] at hvS
      rwa [show (Sum.elim (Subtype.val : K → A) vS) ∘ gS = w ∘ Subtype.val by
        ext ⟨b, hb⟩; simp only [Function.comp_apply, gS, w]; split_ifs <;> rfl] at hvS
    let _ : (constantsOn B).Structure A := constantsOn.structure w
    let _ : (L₀.sum L₁)[[A]].Structure A := Language.withConstantsSelfStructure (L := L₀.sum L₁)
    have hA_τ : A ⊨ τ := by
      simpa [φ] using (Formula.realize_equivSentence_symm (L := L₀) (M := A)
        (Formula.equivSentence φ) w).mp (by simpa [Equiv.symm_apply_apply] using hA_φ)
    have _ : φ₀.IsExpansionOn A :=
      ⟨(inferInstance : (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).IsExpansionOn A).map_onFunction,
       (inferInstance : (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).IsExpansionOn A).map_onRelation⟩
    have _ : A ⊨ (F : (((L₀.sum L₁)[[A]])[[B]]).Theory) := ⟨fun σ hσ ↦ by
      rcases hF hσ with (⟨ρ, hρ, rfl⟩ | h0) | heq
      · rw [ι₁.realize_onSentence A]
        exact Theory.realize_sentence_of_mem ((L₀.sum L₁).elementaryDiagram A) hρ
      · rw [← (Classical.choose_spec h0).2, ι₀.realize_onSentence A]
        exact ((foldr_inf_realize_sentence G.toList).mp hA_τ) _ (Finset.mem_toList.mpr
          (Finset.mem_image.mpr ⟨⟨σ, h0⟩, Finset.mem_subtype.mpr hσ, rfl⟩))
      · rw [← Classical.choose_spec heq]
        simp only [eqSent, Sentence.Realize, Formula.realize_equal, Term.realize_constants]
        exact (hw_eq _ (Finset.mem_image.mpr ⟨⟨σ, heq⟩, Finset.mem_subtype.mpr hσ, rfl⟩)).symm⟩
    exact Theory.Model.isSatisfiable A
  obtain ⟨A₀⟩ := hsat
  let _ : ((L₀.sum L₁)[[A]]).Structure A₀ := ι₁.reduct A₀
  let instA' : (L₀.sum L₁).Structure A₀ := ((L₀.sum L₁).lhomWithConstants A).reduct A₀
  let _ : L₀.Structure A₀ := (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).reduct A₀
  let _ : L₀[[B]].Structure A₀ := ι₀.reduct A₀
  have _ : A₀ ⊨ (L₀.sum L₁).elementaryDiagram A :=
    (ι₁.onTheory_model _).mp (A₀.is_model.mono (Set.subset_union_left.trans Set.subset_union_left))
  have _ : A₀ ⊨ L₀.elementaryDiagram B :=
    (ι₀.onTheory_model _).mp (A₀.is_model.mono (Set.subset_union_right.trans Set.subset_union_left))
  have _ : (L₀.lhomWithConstants B).IsExpansionOn A₀ := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  let eA : A ↪ₑ[L₀.sum L₁] A₀ := ElementaryEmbedding.ofModelsElementaryDiagram (L₀.sum L₁) A A₀
  let g : B ↪ₑ[L₀] A₀ := ElementaryEmbedding.ofModelsElementaryDiagram L₀ B A₀
  refine ⟨A₀, instA', inferInstance, eA, g, fun a ↦ ?_⟩
  have hEq_a := A₀.is_model.realize_of_mem (eqSent a) (Set.subset_union_right ⟨a, rfl⟩)
  rw [Sentence.Realize, Formula.realize_equal] at hEq_a
  exact (@Term.realize_constants (((L₀.sum L₁)[[A]])[[B]]) A₀ _ Empty
      (((L₀.sum L₁)[[A]]).con (f a)) default).symm.trans (hEq_a.symm.trans
    (@Term.realize_constants (((L₀.sum L₁)[[A]])[[B]]) A₀ _ Empty
      (Sum.inl ((L₀.sum L₁).con a)) default))

/-! ### Alternating elementary chain, direct limit isomorphism, and joint expansion -/

private def elementaryEmbeddingOfEquivRel {L : Language.{u₀, v₀}} {M : Type w₁} {N : Type w₂}
    (iM : L.Structure M) (iN : L.Structure N) (e : M ≃ N)
    (hfun : ∀ {n} (f : L.Functions n) (x : Fin n → M), e (iM.funMap f x) = iN.funMap f (e ∘ x))
    (hrel : ∀ {n} (r : L.Relations n) (x : Fin n → M), iN.RelMap r (e ∘ x) ↔ iM.RelMap r x) :
    @ElementaryEmbedding L M N iM iN :=
  @Language.Equiv.toElementaryEmbedding L M N iM iN
    (@Language.Equiv.mk L M N iM iN e (fun f x ↦ hfun f x) (fun r x ↦ hrel r x))

private noncomputable def alternatingChainDirectLimitEquiv
    {L₀ : Language.{u₀, v₀}} {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (M N : ℕ → Type w) [∀ k, (L₀.sum L₁).Structure (M k)] [∀ k, (L₀.sum L₂).Structure (N k)]
    (eM : ∀ k, M k ↪ₑ[L₀.sum L₁] M (k + 1)) (eN : ∀ k, N k ↪ₑ[L₀.sum L₂] N (k + 1))
    (f : ∀ k, @ElementaryEmbedding L₀ (M k) (N k)
      ((LHom.sumInl : L₀ →ᴸ L₀.sum L₁).reduct (M k))
      ((LHom.sumInl : L₀ →ᴸ L₀.sum L₂).reduct (N k)))
    (g : ∀ k, @ElementaryEmbedding L₀ (N k) (M (k + 1))
      ((LHom.sumInl : L₀ →ᴸ L₀.sum L₂).reduct (N k))
      ((LHom.sumInl : L₀ →ᴸ L₀.sum L₁).reduct (M (k + 1))))
    (hgf : ∀ k (x : M k), g k (f k x) = eM k x) (hfg : ∀ k (y : N k), f (k + 1) (g k y) = eN k y) :
    @Language.Equiv L₀
      (Language.DirectLimit M (fun i j h ↦ (natElementaryChain eM i j h).toEmbedding))
      (Language.DirectLimit N (fun i j h ↦ (natElementaryChain eN i j h).toEmbedding))
      ((LHom.sumInl : L₀ →ᴸ L₀.sum L₁).reduct _) ((LHom.sumInl : L₀ →ᴸ L₀.sum L₂).reduct _) := by
  let fM := fun i j h ↦ (natElementaryChain eM i j h).toEmbedding
  let fN := fun i j h ↦ (natElementaryChain eN i j h).toEmbedding
  let _ : ∀ k, L₀.Structure (M k) := fun k ↦ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).reduct (M k)
  let _ : ∀ k, L₀.Structure (N k) := fun k ↦ (LHom.sumInl : L₀ →ᴸ L₀.sum L₂).reduct (N k)
  let _ : L₀.Structure (Language.DirectLimit M fM) := (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).reduct _
  let _ : L₀.Structure (Language.DirectLimit N fN) := (LHom.sumInl : L₀ →ᴸ L₀.sum L₂).reduct _
  have hf_chain : ∀ {i j : ℕ} (hij : i ≤ j) (x : M i),
      f j (natElementaryChain eM i j hij x) = natElementaryChain eN i j hij (f i x) := by
    intro i j hij x; induction j with
    | zero => obtain rfl := Nat.eq_zero_of_le_zero hij; rfl
    | succ j ih =>
      by_cases hij' : i ≤ j
      · rw [natElementaryChain_succ eM hij', natElementaryChain_succ eN hij']
        simp only [ElementaryEmbedding.comp_apply]; rw [← hgf, hfg, ih hij']
      · obtain rfl : i = j + 1 := by omega
        simp
  have hg_chain : ∀ {i j : ℕ} (hij : i ≤ j) (y : N i),
      g j (natElementaryChain eN i j hij y) =
        natElementaryChain eM (i + 1) (j + 1) (Nat.succ_le_succ hij) (g i y) := by
    intro i j hij y; induction j with
    | zero => obtain rfl := Nat.eq_zero_of_le_zero hij; rfl
    | succ j ih =>
      by_cases hij' : i ≤ j
      · rw [natElementaryChain_succ eN hij', natElementaryChain_succ eM (Nat.succ_le_succ hij')]
        simp only [ElementaryEmbedding.comp_apply]; rw [← hfg, hgf, ih hij']
      · obtain rfl : i = j + 1 := by omega
        simp
  let toFun : Language.DirectLimit M fM → Language.DirectLimit N fN :=
    Quotient.lift (fun s ↦ Language.DirectLimit.of (L₀.sum L₂) ℕ N fN s.1 (f s.1 s.2))
      fun ⟨i, x⟩ ⟨j, y⟩ hxy ↦ by
        obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
        have hxy' := (Language.DirectLimit.equiv_iff (G := M) (f := fM) (i := k) hik hjk).mp hxy
        change Language.DirectLimit.of (L₀.sum L₂) ℕ N fN i (f i x) = _
        rw [← Language.DirectLimit.of_f (L := L₀.sum L₂) (f := fN) (hij := hik),
          ← Language.DirectLimit.of_f (L := L₀.sum L₂) (f := fN) (hij := hjk)]
        change Language.DirectLimit.of (L₀.sum L₂) ℕ N fN k (natElementaryChain eN i k hik (f i x))
          = Language.DirectLimit.of (L₀.sum L₂) ℕ N fN k (natElementaryChain eN j k hjk (f j y))
        rw [← hf_chain hik x, ← hf_chain hjk y]
        exact congrArg (Language.DirectLimit.of (L₀.sum L₂) ℕ N fN k ∘ f k) hxy'
  let invFun : Language.DirectLimit N fN → Language.DirectLimit M fM :=
    Quotient.lift (fun s ↦ Language.DirectLimit.of (L₀.sum L₁) ℕ M fM (s.1 + 1) (g s.1 s.2))
      fun ⟨i, x⟩ ⟨j, y⟩ hxy ↦ by
        obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
        have hxy' := (Language.DirectLimit.equiv_iff (G := N) (f := fN) (i := k) hik hjk).mp hxy
        change Language.DirectLimit.of (L₀.sum L₁) ℕ M fM (i + 1) (g i x) = _
        rw [← Language.DirectLimit.of_f (L := L₀.sum L₁) (f := fM) (hij := Nat.succ_le_succ hik),
          ← Language.DirectLimit.of_f (L := L₀.sum L₁) (f := fM) (hij := Nat.succ_le_succ hjk)]
        change Language.DirectLimit.of (L₀.sum L₁) ℕ M fM (k + 1)
            (natElementaryChain eM (i + 1) (k + 1) (Nat.succ_le_succ hik) (g i x)) =
          Language.DirectLimit.of (L₀.sum L₁) ℕ M fM (k + 1)
            (natElementaryChain eM (j + 1) (k + 1) (Nat.succ_le_succ hjk) (g j y))
        rw [← hg_chain hik x, ← hg_chain hjk y]
        exact congrArg (Language.DirectLimit.of (L₀.sum L₁) ℕ M fM (k + 1) ∘ g k) hxy'
  exact
    { toFun := toFun, invFun := invFun
      left_inv := fun z ↦ Language.DirectLimit.inductionOn z fun i x ↦ by
        change Language.DirectLimit.of (L₀.sum L₁) ℕ M fM (i + 1) (g i (f i x)) = _
        rw [hgf i x, show eM i x = fM i (i + 1) (Nat.le_succ i) x by
          simp [fM, natElementaryChain_succ], Language.DirectLimit.of_f]
      right_inv := fun z ↦ Language.DirectLimit.inductionOn z fun i y ↦ by
        change Language.DirectLimit.of (L₀.sum L₂) ℕ N fN (i + 1) (f (i + 1) (g i y)) = _
        rw [hfg i y, show eN i y = fN i (i + 1) (Nat.le_succ i) y by
          simp [fN, natElementaryChain_succ], Language.DirectLimit.of_f]
      map_fun' := fun {n} F x ↦ by
        obtain ⟨i, y, rfl⟩ := Language.DirectLimit.exists_quotient_mk'_sigma_mk'_eq M fM x
        exact (congrArg toFun (Language.DirectLimit.funMap_quotient_mk'_sigma_mk' (L := L₀.sum L₁)
          (G := M) (f := fM) (F := (Sum.inl F : (L₀.sum L₁).Functions n)) (x := y))).trans
          ((congrArg (fun a ↦ (⟦Language.Structure.Sigma.mk fN i a⟧ : Language.DirectLimit N fN))
            ((f i).map_fun F y)).trans (Language.DirectLimit.funMap_quotient_mk'_sigma_mk'
              (L := L₀.sum L₂) (G := N) (f := fN) (F := (Sum.inl F : (L₀.sum L₂).Functions n))
              (x := f i ∘ y)).symm)
      map_rel' := fun {n} R x ↦ by
        obtain ⟨i, y, rfl⟩ := Language.DirectLimit.exists_quotient_mk'_sigma_mk'_eq M fM x
        exact (Eq.to_iff (Language.DirectLimit.relMap_quotient_mk'_sigma_mk' (L := L₀.sum L₂)
          (G := N) (f := fN) (R := (Sum.inl R : (L₀.sum L₂).Relations n)) (x := f i ∘ y))).trans
          (((f i).map_rel R y).trans (Eq.to_iff (Language.DirectLimit.relMap_quotient_mk'_sigma_mk'
            (L := L₀.sum L₁) (G := M) (f := fM) (R := (Sum.inl R : (L₀.sum L₁).Relations n))
            (x := y))).symm) }

@[instance_reducible]
private def jointExpansionStructure
    {L₀ : Language.{u₀, v₀}} {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {MLim : Type w₁} {NLim : Type w₂} [(L₀.sum L₁).Structure MLim] [(L₀.sum L₂).Structure NLim]
    (e : MLim ≃ NLim) : (L₀.sum (L₁.sum L₂)).Structure MLim where
  funMap {n} s x := match s with
    | Sum.inl f₀ => @Structure.funMap (L₀.sum L₁) MLim _ n (Sum.inl f₀) x
    | Sum.inr (Sum.inl f₁) => @Structure.funMap (L₀.sum L₁) MLim _ n (Sum.inr f₁) x
    | Sum.inr (Sum.inr f₂) => e.symm (@Structure.funMap (L₀.sum L₂) NLim _ n (Sum.inr f₂) (e ∘ x))
  RelMap {n} s x := match s with
    | Sum.inl r₀ => @Structure.RelMap (L₀.sum L₁) MLim _ n (Sum.inl r₀) x
    | Sum.inr (Sum.inl r₁) => @Structure.RelMap (L₀.sum L₁) MLim _ n (Sum.inr r₁) x
    | Sum.inr (Sum.inr r₂) => @Structure.RelMap (L₀.sum L₂) NLim _ n (Sum.inr r₂) (e ∘ x)

private structure AltChainState
    (L₀ : Language.{u₀, v₀}) (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂}) :
    Type (max u₀ v₀ u₁ v₁ u₂ v₂ w + 1) where
  (M N : Type (max u₀ v₀ u₁ v₁ u₂ v₂ w))
  instM : (L₀.sum L₁).Structure M
  instN : (L₀.sum L₂).Structure N
  (neM : Nonempty M) (neN : Nonempty N)
  embed : @ElementaryEmbedding L₀ M N
    ((LHom.sumInl : L₀ →ᴸ L₀.sum L₁).reduct M) ((LHom.sumInl : L₀ →ᴸ L₀.sum L₂).reduct N)

private noncomputable def altChainAdvance
    {L₀ : Language.{u₀, v₀}} {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (s : AltChainState.{u₀, v₀, u₁, v₁, u₂, v₂, w} L₀ L₁ L₂) :
    Σ' (s' : AltChainState.{u₀, v₀, u₁, v₁, u₂, v₂, w} L₀ L₁ L₂)
      (eM : @ElementaryEmbedding (L₀.sum L₁) s.M s'.M s.instM s'.instM)
      (eN : @ElementaryEmbedding (L₀.sum L₂) s.N s'.N s.instN s'.instN)
      (g : @ElementaryEmbedding L₀ s.N s'.M
        (@LHom.reduct L₀ (L₀.sum L₂) LHom.sumInl s.N s.instN)
        (@LHom.reduct L₀ (L₀.sum L₁) LHom.sumInl s'.M s'.instM)),
      (∀ x : s.M, g (s.embed x) = eM x) ∧ (∀ y : s.N, s'.embed (g y) = eN y) := by
  let _ := s.instM; let _ := s.instN; let _ := s.neM; let _ := s.neN
  let _ : L₀.Structure s.M := (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).reduct s.M
  let _ : L₀.Structure s.N := (LHom.sumInl : L₀ →ᴸ L₀.sum L₂).reduct s.N
  have h1 := exists_elementaryAmalgamation_step (L₀ := L₀) (L₁ := L₁) s.embed
  let M' := Classical.choose h1; let instM' := Classical.choose (Classical.choose_spec h1)
  have hr1 := Classical.choose_spec (Classical.choose_spec h1); let _ := instM'; let _ := hr1.1
  let _ : L₀.Structure M' := (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).reduct M'
  let eM := Classical.choose hr1.2; let g := Classical.choose (Classical.choose_spec hr1.2)
  have h2 := exists_elementaryAmalgamation_step (L₀ := L₀) (L₁ := L₂) g
  let N' := Classical.choose h2; let instN' := Classical.choose (Classical.choose_spec h2)
  have hr2 := Classical.choose_spec (Classical.choose_spec h2)
  exact ⟨⟨M', N', instM', instN', hr1.1, hr2.1, Classical.choose (Classical.choose_spec hr2.2)⟩,
    eM, Classical.choose hr2.2, g, Classical.choose_spec (Classical.choose_spec hr1.2),
    Classical.choose_spec (Classical.choose_spec hr2.2)⟩

private noncomputable def altChainSeq
    {L₀ : Language.{u₀, v₀}} {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (s₀ : AltChainState.{u₀, v₀, u₁, v₁, u₂, v₂, w} L₀ L₁ L₂) :
    ℕ → AltChainState.{u₀, v₀, u₁, v₁, u₂, v₂, w} L₀ L₁ L₂
  | 0 => s₀ | k + 1 => (altChainAdvance (altChainSeq s₀ k)).1

/-- **Joint expansion of elementarily equivalent structures**: if `M` (`L₀.sum L₁`-structure) and
`N` (`L₀.sum L₂`-structure) are nonempty and `M ≅[L₀] N`, then there exists a nonempty
`L₀.sum (L₁.sum L₂)`-structure `P` admitting `(L₀.sum L₁)`-elementary embedding from `M` and
`(L₀.sum L₂)`-elementary embedding from `N` (along the canonical inclusions `j₁` and `j₂`). -/
theorem exists_jointExpansion_of_elementarilyEquivalent
    {L₀ : Language.{u₀, v₀}} {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {M : Type w₁} {N : Type w₂}
    [L₀.Structure M] [(L₀.sum L₁).Structure M] [(LHom.sumInl : L₀ →ᴸ L₀.sum L₁).IsExpansionOn M]
    [L₀.Structure N] [(L₀.sum L₂).Structure N] [(LHom.sumInl : L₀ →ᴸ L₀.sum L₂).IsExpansionOn N]
    [Nonempty M] [Nonempty N] (hEq : M ≅[L₀] N) :
    ∃ (P : Type (max u₀ v₀ u₁ v₁ u₂ v₂ w₁ w₂)) (instP : (L₀.sum (L₁.sum L₂)).Structure P),
      Nonempty P ∧
      @Nonempty (@ElementaryEmbedding (L₀.sum L₁) M P _
        (@LHom.reduct (L₀.sum L₁) (L₀.sum (L₁.sum L₂))
          ((LHom.id L₀).sumMap LHom.sumInl) P instP)) ∧
      @Nonempty (@ElementaryEmbedding (L₀.sum L₂) N P _
        (@LHom.reduct (L₀.sum L₂) (L₀.sum (L₁.sum L₂))
          ((LHom.id L₀).sumMap LHom.sumInr) P instP)) := by
  let M₀ := ULift.{max u₀ v₀ u₁ v₁ u₂ v₂ w₂, w₁} M; let N₀ := ULift.{max u₀ v₀ u₁ v₁ u₂ v₂ w₁, w₂} N
  let instM₀ : (L₀.sum L₁).Structure M₀ := (L₀.sum L₁).uliftStructure M
  let instN₀ : (L₀.sum L₂).Structure N₀ := (L₀.sum L₂).uliftStructure N
  let _ : Nonempty M₀ := ⟨⟨Classical.arbitrary M⟩⟩; let _ : Nonempty N₀ := ⟨⟨Classical.arbitrary N⟩⟩
  let eM_lift : M ↪ₑ[L₀.sum L₁] M₀ := ((L₀.sum L₁).uliftStructureEquiv M).toElementaryEmbedding
  let eN_lift : N ↪ₑ[L₀.sum L₂] N₀ := ((L₀.sum L₂).uliftStructureEquiv N).toElementaryEmbedding
  let _ : L₀.Structure M₀ := (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).reduct M₀
  let _ : L₀.Structure N₀ := (LHom.sumInl : L₀ →ᴸ L₀.sum L₂).reduct N₀
  have hEqM₀ : M ≅[L₀] M₀ := elementarilyEquivalent_iff.mpr fun ψ ↦ by
    rw [← (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).realize_onSentence M,
      ← (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).realize_onSentence M₀]
    exact eM_lift.elementarilyEquivalent.realize_sentence _
  have hEqN₀ : N ≅[L₀] N₀ := elementarilyEquivalent_iff.mpr fun ψ ↦ by
    rw [← (LHom.sumInl : L₀ →ᴸ L₀.sum L₂).realize_onSentence N,
      ← (LHom.sumInl : L₀ →ᴸ L₀.sum L₂).realize_onSentence N₀]
    exact eN_lift.elementarilyEquivalent.realize_sentence _
  obtain ⟨N₁, instN₁, neN₁, ⟨eN₀⟩, ⟨f₀⟩⟩ := exists_elementaryEmbedding_of_elementarilyEquivalent
    (L₀ := L₀) (L₂ := L₂) (hEqM₀.symm.trans (hEq.trans hEqN₀))
  let seq := altChainSeq (⟨M₀, N₁, instM₀, instN₁, inferInstance, neN₁, f₀⟩ :
    AltChainState.{u₀, v₀, u₁, v₁, u₂, v₂, max w₁ w₂} L₀ L₁ L₂)
  let Mseq : ℕ → Type _ := fun k ↦ (seq k).M; let Nseq : ℕ → Type _ := fun k ↦ (seq k).N
  let _ : ∀ k, (L₀.sum L₁).Structure (Mseq k) := fun k ↦ (seq k).instM
  let _ : ∀ k, (L₀.sum L₂).Structure (Nseq k) := fun k ↦ (seq k).instN
  let eM : ∀ k, Mseq k ↪ₑ[L₀.sum L₁] Mseq (k + 1) := fun k ↦ (altChainAdvance (seq k)).2.1
  let eN : ∀ k, Nseq k ↪ₑ[L₀.sum L₂] Nseq (k + 1) := fun k ↦ (altChainAdvance (seq k)).2.2.1
  let fM := fun i j h ↦ (natElementaryChain eM i j h).toEmbedding
  let fN := fun i j h ↦ (natElementaryChain eN i j h).toEmbedding
  let MLim := Language.DirectLimit Mseq fM; let NLim := Language.DirectLimit Nseq fN
  let instMLim0 : L₀.Structure MLim := (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).reduct MLim
  let instNLim0 : L₀.Structure NLim := (LHom.sumInl : L₀ →ᴸ L₀.sum L₂).reduct NLim
  let Φ : @Language.Equiv L₀ MLim NLim instMLim0 instNLim0 :=
    alternatingChainDirectLimitEquiv Mseq Nseq eM eN
      (fun k ↦ (seq k).embed) (fun k ↦ (altChainAdvance (seq k)).2.2.2.1)
      (fun k ↦ (altChainAdvance (seq k)).2.2.2.2.1) (fun k ↦ (altChainAdvance (seq k)).2.2.2.2.2)
  let Φeqv : MLim ≃ NLim := @Language.Equiv.toEquiv L₀ MLim NLim instMLim0 instNLim0 Φ
  let instP : (L₀.sum (L₁.sum L₂)).Structure MLim := jointExpansionStructure Φeqv
  let ofM₀ := Language.DirectLimit.ofElementary (L₀.sum L₁) ℕ Mseq (natElementaryChain eM) 0
  let ofN₁ := Language.DirectLimit.ofElementary (L₀.sum L₂) ℕ Nseq (natElementaryChain eN) 0
  let ofM : M ↪ₑ[L₀.sum L₁] MLim := ofM₀.comp eM_lift
  let ofN : N ↪ₑ[L₀.sum L₂] NLim := ofN₁.comp (eN₀.comp eN_lift)
  let instP_L := @LHom.reduct (L₀.sum L₁) (L₀.sum (L₁.sum L₂))
    ((LHom.id L₀).sumMap LHom.sumInl) MLim instP
  let instP_R := @LHom.reduct (L₀.sum L₂) (L₀.sum (L₁.sum L₂))
    ((LHom.id L₀).sumMap LHom.sumInr) MLim instP
  let eIdL := elementaryEmbeddingOfEquivRel (Language.DirectLimit.instStructureDirectLimit Mseq fM)
    instP_L (Equiv.refl MLim) (fun s _ ↦ by cases s <;> rfl) (fun R _ ↦ by cases R <;> rfl)
  let ePhiR := elementaryEmbeddingOfEquivRel (Language.DirectLimit.instStructureDirectLimit Nseq fN)
    instP_R Φeqv.symm (fun s x ↦ by
      cases s with
      | inl f₀ => exact (@Language.Equiv.symm L₀ MLim NLim instMLim0 instNLim0 Φ).map_fun f₀ x
      | inr f₂ =>
        change Φeqv.symm (@Structure.funMap (L₀.sum L₂) NLim _ _ (Sum.inr f₂) x) =
          Φeqv.symm (@Structure.funMap (L₀.sum L₂) NLim _ _ (Sum.inr f₂) (Φeqv ∘ (Φeqv.symm ∘ x)))
        simp only [← Function.comp_assoc, Equiv.self_comp_symm, Function.id_comp])
    (fun R x ↦ by
      cases R with
      | inl R₀ => exact (@Language.Equiv.symm L₀ MLim NLim instMLim0 instNLim0 Φ).map_rel R₀ x
      | inr R₂ =>
        change @Structure.RelMap (L₀.sum L₂) NLim _ _ (Sum.inr R₂) (Φeqv ∘ (Φeqv.symm ∘ x)) ↔
          @Structure.RelMap (L₀.sum L₂) NLim _ _ (Sum.inr R₂) x
        simp only [← Function.comp_assoc, Equiv.self_comp_symm, Function.id_comp])
  exact ⟨MLim, instP, ⟨ofM₀ (ULift.up (Classical.arbitrary M))⟩,
    ⟨@ElementaryEmbedding.comp (L₀.sum L₁) M MLim MLim _
      (Language.DirectLimit.instStructureDirectLimit Mseq fM) instP_L eIdL ofM⟩,
    ⟨@ElementaryEmbedding.comp (L₀.sum L₂) N NLim MLim _
      (Language.DirectLimit.instStructureDirectLimit Nseq fN) instP_R ePhiR ofN⟩⟩

private lemma union_complete_sat
    {L₀ : Language.{u₀, v₀}} {L₁ : Language.{u₁, v₁}}
    {T₀ : L₀.Theory} (M₀ : T₀.ModelType) {T : (L₀.sum L₁).Theory}
    (hmem : ∀ φ : L₀.Sentence, (T ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onSentence φ) → φ ∈ T₀) :
    (T ∪ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onTheory (L₀.completeTheory M₀)).IsSatisfiable := by
  classical
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro F hF
  let G : Finset L₀.Sentence :=
    (F.subtype (· ∈ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onTheory (L₀.completeTheory M₀))).image
      (fun x ↦ Classical.choose x.2)
  let ψ : L₀.Sentence := G.toList.foldr (· ⊓ ·) ⊤
  have hM₀_ψ : M₀ ⊨ ψ := (foldr_inf_realize_sentence G.toList).mpr fun φ hφ ↦ by
    rcases Finset.mem_image.mp (Finset.mem_toList.mp hφ) with ⟨x, _, rfl⟩
    exact Theory.realize_sentence_of_mem _ (Classical.choose_spec x.2).1
  by_contra hF_unsat
  have hT_not_ψ : T ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onSentence ψ.not :=
    Theory.models_sentence_iff.mpr fun M ↦ by
      let _ : L₀.Structure M := (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).reduct M
      rw [LHom.realize_onSentence, Sentence.realize_not]; intro hM_ψ; apply hF_unsat
      have _ : M ⊨ (F : (L₀.sum L₁).Theory) := ⟨fun σ hσ ↦ by
        rcases hF hσ with h1 | h2
        · exact M.is_model.realize_of_mem σ h1
        · rw [← (Classical.choose_spec h2).2, LHom.realize_onSentence]
          exact ((foldr_inf_realize_sentence (M := M) G.toList).mp hM_ψ) _ (Finset.mem_toList.mpr
            (Finset.mem_image.mpr ⟨⟨σ, h2⟩, Finset.mem_subtype.mpr hσ, rfl⟩))⟩
      exact Theory.Model.isSatisfiable M
  exact (Sentence.realize_not M₀).mp
    (M₀.is_model.realize_of_mem ψ.not (hmem ψ.not hT_not_ψ)) hM₀_ψ

/-! ### Robinson's Joint Consistency Theorem -/

/-- **Robinson's Joint Consistency Theorem (semantic-extension form)**: if `T₀ : L₀.Theory` is
complete and satisfiable `T₁, T₂` entail `LHom.sumInl.onSentence φ` for all `φ ∈ T₀`, then
`j₁.onTheory T₁ ∪ j₂.onTheory T₂` is satisfiable in `L₀.sum (L₁.sum L₂)`. -/
theorem robinsonJointConsistency_compactness_thm
    {L₀ : Language.{u₀, v₀}} {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {T₀ : L₀.Theory} (hT₀ : T₀.IsComplete)
    {T₁ : (L₀.sum L₁).Theory} (hT₁ : T₁.IsSatisfiable)
    {T₂ : (L₀.sum L₂).Theory} (hT₂ : T₂.IsSatisfiable)
    (h₁ : ∀ φ ∈ T₀, T₁ ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onSentence φ)
    (h₂ : ∀ φ ∈ T₀, T₂ ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₂).onSentence φ) :
    (((LHom.id L₀).sumMap (LHom.sumInl : L₁ →ᴸ L₁.sum L₂)).onTheory T₁ ∪
      ((LHom.id L₀).sumMap (LHom.sumInr : L₂ →ᴸ L₁.sum L₂)).onTheory T₂).IsSatisfiable := by
  obtain ⟨M⟩ := hT₁; obtain ⟨N⟩ := hT₂
  let _ : L₀.Structure M := (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).reduct M
  let _ : L₀.Structure N := (LHom.sumInl : L₀ →ᴸ L₀.sum L₂).reduct N
  have _ : M ⊨ T₀ := ⟨fun φ hφ ↦
    ((LHom.sumInl : L₀ →ᴸ L₀.sum L₁).realize_onSentence M φ).mp ((h₁ φ hφ).realize_sentence M)⟩
  have _ : N ⊨ T₀ := ⟨fun φ hφ ↦
    ((LHom.sumInl : L₀ →ᴸ L₀.sum L₂).realize_onSentence N φ).mp ((h₂ φ hφ).realize_sentence N)⟩
  obtain ⟨P, instP, _, ⟨eM⟩, ⟨eN⟩⟩ := exists_jointExpansion_of_elementarilyEquivalent
    (L₀ := L₀) (L₁ := L₁) (L₂ := L₂) (hT₀.models_elementarily_equivalent M N)
  let _ := instP
  let j₁ : L₀.sum L₁ →ᴸ L₀.sum (L₁.sum L₂) := (LHom.id L₀).sumMap LHom.sumInl
  let j₂ : L₀.sum L₂ →ᴸ L₀.sum (L₁.sum L₂) := (LHom.id L₀).sumMap LHom.sumInr
  have hP_j₁ : P ⊨ j₁.onTheory T₁ := by
    let _ := j₁.reduct P
    exact (j₁.onTheory_model T₁).mpr ((eM.theory_model_iff T₁).mp inferInstance)
  have hP_j₂ : P ⊨ j₂.onTheory T₂ := by
    let _ := j₂.reduct P
    exact (j₂.onTheory_model T₂).mpr ((eN.theory_model_iff T₂).mp inferInstance)
  have _ := hP_j₁.union hP_j₂; exact Theory.Model.isSatisfiable P

/-- **Robinson's Joint Consistency Theorem (theory-inclusion form)**. -/
theorem robinsonJointConsistency_of_subset
    {L₀ : Language.{u₀, v₀}} {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {T₀ : L₀.Theory} (hT₀ : T₀.IsComplete)
    {T₁ : (L₀.sum L₁).Theory} (hT₁ : T₁.IsSatisfiable)
    {T₂ : (L₀.sum L₂).Theory} (hT₂ : T₂.IsSatisfiable)
    (h₁ : (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onTheory T₀ ⊆ T₁)
    (h₂ : (LHom.sumInl : L₀ →ᴸ L₀.sum L₂).onTheory T₀ ⊆ T₂) :
    (((LHom.id L₀).sumMap (LHom.sumInl : L₁ →ᴸ L₁.sum L₂)).onTheory T₁ ∪
      ((LHom.id L₀).sumMap (LHom.sumInr : L₂ →ᴸ L₁.sum L₂)).onTheory T₂).IsSatisfiable :=
  robinsonJointConsistency_compactness_thm hT₀ hT₁ hT₂
    (fun φ hφ ↦ Theory.models_sentence_of_mem (h₁ ⟨φ, hφ, rfl⟩))
    (fun φ hφ ↦ Theory.models_sentence_of_mem (h₂ ⟨φ, hφ, rfl⟩))

/-- **Robinson's Joint Consistency Theorem (no-separator form)**. -/
theorem robinsonJointConsistency_noSeparator
    {L₀ : Language.{u₀, v₀}} {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {T₁ : (L₀.sum L₁).Theory} {T₂ : (L₀.sum L₂).Theory}
    (hsep : ¬ ∃ θ : L₀.Sentence,
      (T₁ ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onSentence θ) ∧
      (T₂ ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₂).onSentence θ.not)) :
    (((LHom.id L₀).sumMap (LHom.sumInl : L₁ →ᴸ L₁.sum L₂)).onTheory T₁ ∪
      ((LHom.id L₀).sumMap (LHom.sumInr : L₂ →ᴸ L₁.sum L₂)).onTheory T₂).IsSatisfiable := by
  classical
  let T₀ : L₀.Theory :=
    { θ : L₀.Sentence | T₁ ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onSentence θ } ∪
    { θ : L₀.Sentence | T₂ ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₂).onSentence θ }
  have hT₀_sat : T₀.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro F hF
    let F₁ := F.filter (fun θ ↦ T₁ ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onSentence θ)
    let θ₀ : L₀.Sentence := F₁.toList.foldr (· ⊓ ·) ⊤
    have hT₁_θ : T₁ ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onSentence θ₀ :=
      Theory.models_sentence_iff.mpr fun M ↦ by
        let _ : L₀.Structure M := (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).reduct M
        rw [LHom.realize_onSentence, foldr_inf_realize_sentence]
        intro φ hφ; rw [Finset.mem_toList, Finset.mem_filter] at hφ
        exact ((LHom.sumInl : L₀ →ᴸ L₀.sum L₁).realize_onSentence M φ).mp (hφ.2.realize_sentence M)
    by_contra hF_unsat
    refine hsep ⟨θ₀, hT₁_θ, Theory.models_sentence_iff.mpr fun M ↦ ?_⟩
    let _ : L₀.Structure M := (LHom.sumInl : L₀ →ᴸ L₀.sum L₂).reduct M
    rw [LHom.realize_onSentence, Sentence.realize_not]; intro hM_θ; apply hF_unsat
    have _ : M ⊨ (F : L₀.Theory) := ⟨fun φ hφ ↦ by
      rcases hF hφ with h1 | h2
      · exact ((foldr_inf_realize_sentence (M := M) F₁.toList).mp hM_θ) φ
          (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hφ, h1⟩))
      · exact ((LHom.sumInl : L₀ →ᴸ L₀.sum L₂).realize_onSentence M φ).mp
          ((h2 : T₂ ⊨ᵇ _).realize_sentence M)⟩
    exact Theory.Model.isSatisfiable M
  obtain ⟨M₀⟩ := hT₀_sat
  exact (robinsonJointConsistency_of_subset (completeTheory.isComplete L₀ M₀)
    (union_complete_sat M₀ (fun _ h ↦ Or.inl h)) (union_complete_sat M₀ (fun _ h ↦ Or.inr h))
    Set.subset_union_right Set.subset_union_right).mono
    (Set.union_subset_union (Set.image_mono Set.subset_union_left)
      (Set.image_mono Set.subset_union_left))

/-! ### Symbol-sublanguage splitting and Robinson's theorem in a single language -/

private noncomputable def splitSymbolsHom (L : Language.{u₀, v₀})
    (F : Set (Σ k, L.Functions k)) (R : Set (Σ k, L.Relations k)) :
    L →ᴸ (symbSublang F R).sum L where
  onFunction {k} f := by classical exact if hf : ⟨k, f⟩ ∈ F then Sum.inl ⟨f, hf⟩ else Sum.inr f
  onRelation {k} r := by classical exact if hr : ⟨k, r⟩ ∈ R then Sum.inl ⟨r, hr⟩ else Sum.inr r

private def joinSymbolsHom (L : Language.{u₀, v₀})
    (F : Set (Σ k, L.Functions k)) (R : Set (Σ k, L.Relations k)) :
    (symbSublang F R).sum L →ᴸ L :=
  (symbSublangIncl F R).sumElim (LHom.id L)

private lemma joinSymbolsHom_comp_splitSymbolsHom (L : Language.{u₀, v₀})
    (F : Set (Σ k, L.Functions k)) (R : Set (Σ k, L.Relations k)) :
    (joinSymbolsHom L F R).comp (splitSymbolsHom L F R) = LHom.id L := by
  classical
  apply LHom.funext <;> funext k x
  · by_cases h : ⟨k, x⟩ ∈ F <;> simp [joinSymbolsHom, splitSymbolsHom, h,
    symbSublangIncl_onFunction]
  · by_cases h : ⟨k, x⟩ ∈ R <;> simp [joinSymbolsHom, splitSymbolsHom, h,
    symbSublangIncl_onRelation]

private lemma splitSymbolsHom_comp_symbSublangIncl (L : Language.{u₀, v₀})
    (F : Set (Σ k, L.Functions k)) (R : Set (Σ k, L.Relations k)) :
    (splitSymbolsHom L F R).comp (symbSublangIncl F R) =
      (LHom.sumInl : symbSublang F R →ᴸ (symbSublang F R).sum L) := by
  classical
  apply LHom.funext
  · funext k ⟨f, hf⟩; simp [splitSymbolsHom, symbSublangIncl_onFunction, hf]; rfl
  · funext k ⟨r, hr⟩; simp [splitSymbolsHom, symbSublangIncl_onRelation, hr]; rfl

private lemma model_join_reduct_split_iff {L : Language.{u₀, v₀}}
    {F : Set (Σ k, L.Functions k)} {R : Set (Σ k, L.Relations k)}
    (M : Type*) [L.Structure M] (T : L.Theory) :
    @Theory.Model ((symbSublang F R).sum L) M ((joinSymbolsHom L F R).reduct M)
      ((splitSymbolsHom L F R).onTheory T) ↔ M ⊨ T := by
  have hT : (joinSymbolsHom L F R).onTheory ((splitSymbolsHom L F R).onTheory T) = T := by
    rw [← LHom.comp_onTheory, joinSymbolsHom_comp_splitSymbolsHom, LHom.id_onTheory]
  conv_rhs => rw [← hT]
  exact (@LHom.onTheory_model _ _ M ((joinSymbolsHom L F R).reduct M) _ (joinSymbolsHom L F R)
    (@LHom.isExpansionOn_reduct _ _ (joinSymbolsHom L F R) M _) _).symm

private lemma split_entails_sumInl {L : Language.{u₀, v₀}}
    {F : Set (Σ k, L.Functions k)} {R : Set (Σ k, L.Relations k)}
    {T : L.Theory} {θ : (symbSublang F R).Sentence}
    (h : T ⊨ᵇ (symbSublangIncl F R).onSentence θ) :
    (splitSymbolsHom L F R).onTheory T ⊨ᵇ
      (LHom.sumInl : symbSublang F R →ᴸ (symbSublang F R).sum L).onSentence θ :=
  Theory.models_sentence_iff.mpr fun M ↦ by
    let s := splitSymbolsHom L F R; let _ : L.Structure M := s.reduct M
    have _ : M ⊨ T := (s.onTheory_model T).mp M.is_model
    rw [show (LHom.sumInl : symbSublang F R →ᴸ (symbSublang F R).sum L).onSentence θ =
        s.onSentence ((symbSublangIncl F R).onSentence θ) by
      rw [← LHom.comp_onSentence, splitSymbolsHom_comp_symbSublangIncl], s.realize_onSentence M]
    exact h.realize_sentence M

private lemma sumInl_entails_of_split {L : Language.{u₀, v₀}}
    {F : Set (Σ k, L.Functions k)} {R : Set (Σ k, L.Relations k)}
    {T : L.Theory} {θ : (symbSublang F R).Sentence}
    (h : (splitSymbolsHom L F R).onTheory T ⊨ᵇ
      (LHom.sumInl : symbSublang F R →ᴸ (symbSublang F R).sum L).onSentence θ) :
    T ⊨ᵇ (symbSublangIncl F R).onSentence θ :=
  Theory.models_sentence_iff.mpr fun M ↦ by
    let j := joinSymbolsHom L F R; let _ := j.reduct M
    have _ : M ⊨ (splitSymbolsHom L F R).onTheory T :=
      (model_join_reduct_split_iff M T).mpr M.is_model
    rw [show (symbSublangIncl F R).onSentence θ =
        j.onSentence ((LHom.sumInl : symbSublang F R →ᴸ (symbSublang F R).sum L).onSentence θ) by
      rw [← LHom.comp_onSentence]; dsimp only [j, joinSymbolsHom]; rw [LHom.sumElim_comp_inl],
      j.realize_onSentence M]
    exact h.realize_sentence M

private lemma isSatisfiable_union_of_split {L : Language.{u₀, v₀}} (T₁ T₂ : L.Theory)
    (h : (((LHom.id (symbSublang (T₁.functionsIn ∩ T₂.functionsIn)
        (T₁.relationsIn ∩ T₂.relationsIn))).sumMap (LHom.sumInl : L →ᴸ L.sum L)).onTheory
        ((splitSymbolsHom L (T₁.functionsIn ∩ T₂.functionsIn)
          (T₁.relationsIn ∩ T₂.relationsIn)).onTheory T₁) ∪
      ((LHom.id (symbSublang (T₁.functionsIn ∩ T₂.functionsIn)
        (T₁.relationsIn ∩ T₂.relationsIn))).sumMap (LHom.sumInr : L →ᴸ L.sum L)).onTheory
        ((splitSymbolsHom L (T₁.functionsIn ∩ T₂.functionsIn)
          (T₁.relationsIn ∩ T₂.relationsIn)).onTheory T₂)).IsSatisfiable) :
    (T₁ ∪ T₂).IsSatisfiable := by
  classical
  let F₀ := T₁.functionsIn ∩ T₂.functionsIn; let R₀ := T₁.relationsIn ∩ T₂.relationsIn
  let L₀ := symbSublang F₀ R₀; let s := splitSymbolsHom L F₀ R₀
  let j₁ : L₀.sum L →ᴸ L₀.sum (L.sum L) := (LHom.id L₀).sumMap LHom.sumInl
  let j₂ : L₀.sum L →ᴸ L₀.sum (L.sum L) := (LHom.id L₀).sumMap LHom.sumInr
  obtain ⟨P⟩ := h
  let SL : L.Structure P :=
    { funMap := fun {k} f xs ↦
        if hf : ⟨k, f⟩ ∈ F₀ then @Structure.funMap (L₀.sum (L.sum L)) P _ k (Sum.inl ⟨f, hf⟩) xs
        else if ⟨k, f⟩ ∈ T₁.functionsIn then
          @Structure.funMap (L₀.sum (L.sum L)) P _ k (Sum.inr (Sum.inl f)) xs
        else @Structure.funMap (L₀.sum (L.sum L)) P _ k (Sum.inr (Sum.inr f)) xs
      RelMap := fun {k} r xs ↦
        if hr : ⟨k, r⟩ ∈ R₀ then @Structure.RelMap (L₀.sum (L.sum L)) P _ k (Sum.inl ⟨r, hr⟩) xs
        else if ⟨k, r⟩ ∈ T₁.relationsIn then
          @Structure.RelMap (L₀.sum (L.sum L)) P _ k (Sum.inr (Sum.inl r)) xs
        else @Structure.RelMap (L₀.sum (L.sum L)) P _ k (Sum.inr (Sum.inr r)) xs }
  have hP₁ : @Theory.Model L P ((j₁.comp s).reduct P) T₁ := by
    let _ := (j₁.comp s).reduct P; exact ((j₁.comp s).onTheory_model T₁).mp
      (by rw [LHom.comp_onTheory]; exact P.is_model.mono Set.subset_union_left)
  have hP₂ : @Theory.Model L P ((j₂.comp s).reduct P) T₂ := by
    let _ := (j₂.comp s).reduct P; exact ((j₂.comp s).onTheory_model T₂).mp
      (by rw [LHom.comp_onTheory]; exact P.is_model.mono Set.subset_union_right)
  have hSL₁ : @Theory.Model L P SL T₁ := (Theory.model_iff_of_agreeOn T₁ SL ((j₁.comp s).reduct P)
    (fun {k} f hf xs ↦ by
      change (if h0 : ⟨k, f⟩ ∈ F₀ then _ else if ⟨k, f⟩ ∈ T₁.functionsIn then _ else _) =
        @Structure.funMap (L₀.sum (L.sum L)) P _ k ((j₁.comp s).onFunction f) xs
      by_cases h0 : ⟨k, f⟩ ∈ F₀ <;> simp [h0, hf, j₁, s, splitSymbolsHom] <;> rfl)
    (fun {k} r hr xs ↦ by
      change (if h0 : ⟨k, r⟩ ∈ R₀ then _ else if ⟨k, r⟩ ∈ T₁.relationsIn then _ else _) ↔
        @Structure.RelMap (L₀.sum (L.sum L)) P _ k ((j₁.comp s).onRelation r) xs
      by_cases h0 : ⟨k, r⟩ ∈ R₀ <;> simp [h0, hr, j₁, s, splitSymbolsHom] <;> rfl)).mpr hP₁
  have hSL₂ : @Theory.Model L P SL T₂ := (Theory.model_iff_of_agreeOn T₂ SL ((j₂.comp s).reduct P)
    (fun {k} f hf xs ↦ by
      change (if h0 : ⟨k, f⟩ ∈ F₀ then _ else if ⟨k, f⟩ ∈ T₁.functionsIn then _ else _) =
        @Structure.funMap (L₀.sum (L.sum L)) P _ k ((j₂.comp s).onFunction f) xs
      by_cases h0 : ⟨k, f⟩ ∈ F₀
      · simp [h0, j₂, s, splitSymbolsHom]; rfl
      · have h1 : ⟨k, f⟩ ∉ T₁.functionsIn := fun h1 ↦ h0 ⟨h1, hf⟩
        simp [h0, h1, j₂, s, splitSymbolsHom]; rfl)
    (fun {k} r hr xs ↦ by
      change (if h0 : ⟨k, r⟩ ∈ R₀ then _ else if ⟨k, r⟩ ∈ T₁.relationsIn then _ else _) ↔
        @Structure.RelMap (L₀.sum (L.sum L)) P _ k ((j₂.comp s).onRelation r) xs
      by_cases h0 : ⟨k, r⟩ ∈ R₀
      · simp [h0, j₂, s, splitSymbolsHom]; rfl
      · have h1 : ⟨k, r⟩ ∉ T₁.relationsIn := fun h1 ↦ h0 ⟨h1, hr⟩
        simp [h0, h1, j₂, s, splitSymbolsHom]; rfl)).mpr hP₂
  have _ := hSL₁.union hSL₂; exact Theory.Model.isSatisfiable P

/-- **Robinson's Joint Consistency Theorem (symbol-sublanguage no-separator form)**: if no
`L`-sentence in the common symbols of `T₁` and `T₂` separates them, `T₁ ∪ T₂` is satisfiable. -/
theorem robinsonJointConsistency_symbols {L : Language.{u₀, v₀}} {T₁ T₂ : L.Theory}
    (hsep : ¬ ∃ θ : L.Sentence,
      θ.functionsIn ⊆ T₁.functionsIn ∩ T₂.functionsIn ∧
      θ.relationsIn ⊆ T₁.relationsIn ∩ T₂.relationsIn ∧ (T₁ ⊨ᵇ θ) ∧ (T₂ ⊨ᵇ θ.not)) :
    (T₁ ∪ T₂).IsSatisfiable := by
  refine isSatisfiable_union_of_split T₁ T₂ (robinsonJointConsistency_noSeparator ?_)
  rintro ⟨θ₀, h1, h2⟩
  refine hsep ⟨(symbSublangIncl _ _).onSentence θ₀, ?_, ?_,
    sumInl_entails_of_split h1, sumInl_entails_of_split h2⟩
  · change ((symbSublangIncl _ _).onBoundedFormula θ₀).functionsIn ⊆ _
    rw [LHom.functionsIn_onBoundedFormula]
    rintro _ ⟨⟨_, f⟩, -, rfl⟩; simp only [symbSublangIncl_onFunction]; exact f.2
  · change ((symbSublangIncl _ _).onBoundedFormula θ₀).relationsIn ⊆ _
    rw [LHom.relationsIn_onBoundedFormula]
    rintro _ ⟨⟨_, r⟩, -, rfl⟩; simp only [symbSublangIncl_onRelation]; exact r.2

/-- **Robinson's Joint Consistency Theorem (complete common-sublanguage form)**. -/
theorem robinsonJointConsistency_symbols_of_complete {L : Language.{u₀, v₀}} {T₁ T₂ : L.Theory}
    (hT₁ : T₁.IsSatisfiable) (hT₂ : T₂.IsSatisfiable)
    {T₀ : (symbSublang (T₁.functionsIn ∩ T₂.functionsIn)
      (T₁.relationsIn ∩ T₂.relationsIn)).Theory} (hT₀ : T₀.IsComplete)
    (h₁ : ∀ φ ∈ T₀, T₁ ⊨ᵇ (symbSublangIncl _ _).onSentence φ)
    (h₂ : ∀ φ ∈ T₀, T₂ ⊨ᵇ (symbSublangIncl _ _).onSentence φ) :
    (T₁ ∪ T₂).IsSatisfiable := by
  let F₀ := T₁.functionsIn ∩ T₂.functionsIn; let R₀ := T₁.relationsIn ∩ T₂.relationsIn
  let s := splitSymbolsHom L F₀ R₀; let join := joinSymbolsHom L F₀ R₀
  have hsat : ∀ {T : L.Theory}, T.IsSatisfiable → (s.onTheory T).IsSatisfiable := fun hT ↦ by
    obtain ⟨M⟩ := hT; let _ := join.reduct M
    have _ : M ⊨ s.onTheory _ := (model_join_reduct_split_iff M _).mpr M.is_model
    exact Theory.Model.isSatisfiable M
  exact isSatisfiable_union_of_split T₁ T₂
    (robinsonJointConsistency_compactness_thm hT₀ (hsat hT₁) (hsat hT₂)
      (fun φ hφ ↦ split_entails_sumInl (h₁ φ hφ)) (fun φ hφ ↦ split_entails_sumInl (h₂ φ hφ)))

/-! ### Craig's First-Order Interpolation Theorem -/

/-- **Craig Interpolation (theory-level sum-language inconsistent form)**. -/
theorem craigInterpolation_theory_inconsistent_sumLanguage
    {L₀ : Language.{u₀, v₀}} {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (T₁ : (L₀.sum L₁).Theory) (T₂ : (L₀.sum L₂).Theory)
    (h : ¬ (((LHom.id L₀).sumMap (LHom.sumInl : L₁ →ᴸ L₁.sum L₂)).onTheory T₁ ∪
      ((LHom.id L₀).sumMap (LHom.sumInr : L₂ →ᴸ L₁.sum L₂)).onTheory T₂).IsSatisfiable) :
    ∃ θ : L₀.Sentence,
      (T₁ ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onSentence θ) ∧
      (T₂ ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₂).onSentence θ.not) := by
  by_contra hnone; exact h (robinsonJointConsistency_noSeparator hnone)

/-- **Craig Interpolation (theory-level sum-language implication form)**. -/
theorem craigInterpolation_theory_sumLanguage
    {L₀ : Language.{u₀, v₀}} {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (T₁ : (L₀.sum L₁).Theory) (ψ : (L₀.sum L₂).Sentence)
    (h : (((LHom.id L₀).sumMap (LHom.sumInl : L₁ →ᴸ L₁.sum L₂)).onTheory T₁) ⊨ᵇ
      ((LHom.id L₀).sumMap (LHom.sumInr : L₂ →ᴸ L₁.sum L₂)).onSentence ψ) :
    ∃ θ : L₀.Sentence,
      (T₁ ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onSentence θ) ∧
      ({(LHom.sumInl : L₀ →ᴸ L₀.sum L₂).onSentence θ} ⊨ᵇ ψ) := by
  have hunsat : ¬ (((LHom.id L₀).sumMap (LHom.sumInl : L₁ →ᴸ L₁.sum L₂)).onTheory T₁ ∪
      ((LHom.id L₀).sumMap (LHom.sumInr : L₂ →ᴸ L₁.sum L₂)).onTheory {ψ.not}).IsSatisfiable := by
    rw [Theory.models_iff_not_satisfiable] at h
    simpa [LHom.onTheory_singleton, LHom.onSentence_not] using h
  obtain ⟨θ, h1, h2⟩ := craigInterpolation_theory_inconsistent_sumLanguage T₁ {ψ.not} hunsat
  refine ⟨θ, h1, Theory.models_sentence_iff.mpr fun M ↦ by_contra fun hnot ↦ ?_⟩
  have _ : M ⊨ ({ψ.not} : (L₀.sum L₂).Theory) := Theory.model_singleton_iff.mpr hnot
  exact (Sentence.realize_not M).mp (h2.realize_sentence M)
    (M.is_model.realize_of_mem _ (Set.mem_singleton _))

/-- **Craig Interpolation (inconsistent-pair sum-language form)**. -/
theorem craigInterpolation_inconsistent_sumLanguage
    {L₀ : Language.{u₀, v₀}} {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (φ : (L₀.sum L₁).Sentence) (ψ : (L₀.sum L₂).Sentence)
    (h : ¬ (((LHom.id L₀).sumMap (LHom.sumInl : L₁ →ᴸ L₁.sum L₂)).onTheory {φ} ∪
      ((LHom.id L₀).sumMap (LHom.sumInr : L₂ →ᴸ L₁.sum L₂)).onTheory {ψ}).IsSatisfiable) :
    ∃ θ : L₀.Sentence,
      ({φ} ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onSentence θ) ∧
      ({ψ} ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₂).onSentence θ.not) :=
  craigInterpolation_theory_inconsistent_sumLanguage {φ} {ψ} h

/-- **Craig's First-Order Interpolation Theorem (sum-language implication form)**. -/
theorem craigInterpolation_sumLanguage
    {L₀ : Language.{u₀, v₀}} {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (φ : (L₀.sum L₁).Sentence) (ψ : (L₀.sum L₂).Sentence)
    (h : ({((LHom.id L₀).sumMap (LHom.sumInl : L₁ →ᴸ L₁.sum L₂)).onSentence φ} :
        (L₀.sum (L₁.sum L₂)).Theory) ⊨ᵇ
      ((LHom.id L₀).sumMap (LHom.sumInr : L₂ →ᴸ L₁.sum L₂)).onSentence ψ) :
    ∃ θ : L₀.Sentence,
      ({φ} ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onSentence θ) ∧
      ({(LHom.sumInl : L₀ →ᴸ L₀.sum L₂).onSentence θ} ⊨ᵇ ψ) :=
  craigInterpolation_theory_sumLanguage {φ} ψ (by simpa [LHom.onTheory_singleton] using h)

/-- **Craig Interpolation (inconsistent-pair common-symbol form)**. -/
theorem craigInterpolation_inconsistent_commonLang
    {L : Language.{u₀, v₀}} (φ ψ : L.Sentence) (h : ¬ ({φ, ψ} : L.Theory).IsSatisfiable) :
    ∃ θ : L.Sentence,
      θ.functionsIn ⊆ φ.functionsIn ∩ ψ.functionsIn ∧
      θ.relationsIn ⊆ φ.relationsIn ∩ ψ.relationsIn ∧
      (({φ} : L.Theory) ⊨ᵇ θ) ∧ (({ψ} : L.Theory) ⊨ᵇ θ.not) := by
  by_contra hnone; apply h
  have hsat := robinsonJointConsistency_symbols (T₁ := {φ}) (T₂ := {ψ}) (by
    simpa [Theory.functionsIn_singleton, Theory.relationsIn_singleton] using hnone)
  simpa [Set.union_singleton, Set.pair_comm] using hsat

/-- **Craig's First-Order Interpolation Theorem (common-symbol form)**: if `{φ} ⊨ᵇ ψ`, there is
`θ : L.Sentence` using only symbols common to `φ` and `ψ` with `{φ} ⊨ᵇ θ` and `{θ} ⊨ᵇ ψ`. -/
theorem craigInterpolation_firstOrder_commonLang
    {L : Language.{u₀, v₀}} (φ ψ : L.Sentence) (h : ({φ} : L.Theory) ⊨ᵇ ψ) :
    ∃ θ : L.Sentence,
      θ.functionsIn ⊆ φ.functionsIn ∩ ψ.functionsIn ∧
      θ.relationsIn ⊆ φ.relationsIn ∩ ψ.relationsIn ∧
      (({φ} : L.Theory) ⊨ᵇ θ) ∧ (({θ} : L.Theory) ⊨ᵇ ψ) := by
  have hunsat : ¬ ({φ, ψ.not} : L.Theory).IsSatisfiable := by
    rw [Theory.models_iff_not_satisfiable] at h; simpa [Set.pair_comm] using h
  obtain ⟨θ, hF, hR, h1, h2⟩ := craigInterpolation_inconsistent_commonLang φ ψ.not hunsat
  refine ⟨θ, by simpa [BoundedFormula.functionsIn_not] using hF,
    by simpa [BoundedFormula.relationsIn_not] using hR, h1,
    Theory.models_sentence_iff.mpr fun M ↦ by_contra fun hnot ↦ ?_⟩
  have _ : M ⊨ ({ψ.not} : L.Theory) := Theory.model_singleton_iff.mpr hnot
  exact (Sentence.realize_not M).mp (h2.realize_sentence M)
    (Theory.model_singleton_iff.mp M.is_model)

private lemma foldr_inf_functionsIn_subset {L : Language.{u₀, v₀}} (l : List L.Sentence)
    {F : Set (Σ k, L.Functions k)} (h : ∀ φ ∈ l, φ.functionsIn ⊆ F) :
    (l.foldr (· ⊓ ·) ⊤).functionsIn ⊆ F := by
  induction l with | nil => simp | cons a t ih => simpa [BoundedFormula.functionsIn_inf] using
    ⟨h a List.mem_cons_self, ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)⟩

private lemma foldr_inf_relationsIn_subset {L : Language.{u₀, v₀}} (l : List L.Sentence)
    {R : Set (Σ k, L.Relations k)} (h : ∀ φ ∈ l, φ.relationsIn ⊆ R) :
    (l.foldr (· ⊓ ·) ⊤).relationsIn ⊆ R := by
  induction l with | nil => simp | cons a t ih => simpa [BoundedFormula.relationsIn_inf] using
    ⟨h a List.mem_cons_self, ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)⟩

/-- **Craig Interpolation (theory-level common-symbol form)**: if `T ⊨ᵇ ψ`, there exists
`θ : L.Sentence` with `θ.functionsIn ⊆ T.functionsIn ∩ ψ.functionsIn`,
`θ.relationsIn ⊆ T.relationsIn ∩ ψ.relationsIn`, `T ⊨ᵇ θ`, and `{θ} ⊨ᵇ ψ`. -/
theorem craigInterpolation_theory {L : Language.{u₀, v₀}} (T : L.Theory) (ψ : L.Sentence)
    (h : T ⊨ᵇ ψ) :
    ∃ θ : L.Sentence,
      θ.functionsIn ⊆ T.functionsIn ∩ ψ.functionsIn ∧
      θ.relationsIn ⊆ T.relationsIn ∩ ψ.relationsIn ∧ (T ⊨ᵇ θ) ∧ (({θ} : L.Theory) ⊨ᵇ ψ) := by
  obtain ⟨T₀, hT₀_sub, hT₀_mod⟩ := Theory.models_iff_finset_models.mp h
  let φ : L.Sentence := T₀.toList.foldr (· ⊓ ·) ⊤
  have hφ_ent : ({φ} : L.Theory) ⊨ᵇ ψ := Theory.models_sentence_iff.mpr fun M ↦ by
    have _ : M ⊨ (T₀ : L.Theory) := ⟨fun σ hσ ↦
      ((foldr_inf_realize_sentence (M := M) T₀.toList).mp
        (Theory.model_singleton_iff.mp M.is_model)) σ (Finset.mem_toList.mpr hσ)⟩
    exact hT₀_mod.realize_sentence M
  obtain ⟨θ, hF, hR, h1, h2⟩ := craigInterpolation_firstOrder_commonLang φ ψ hφ_ent
  refine ⟨θ, hF.trans (Set.inter_subset_inter_left _ (foldr_inf_functionsIn_subset T₀.toList
      fun σ hσ ↦ Set.subset_biUnion_of_mem (hT₀_sub (Finset.mem_toList.mp hσ)))),
    hR.trans (Set.inter_subset_inter_left _ (foldr_inf_relationsIn_subset T₀.toList
      fun σ hσ ↦ Set.subset_biUnion_of_mem (hT₀_sub (Finset.mem_toList.mp hσ)))),
    Theory.models_sentence_iff.mpr fun M ↦ ?_, h2⟩
  have _ : M ⊨ ({φ} : L.Theory) := Theory.model_singleton_iff.mpr
    ((foldr_inf_realize_sentence (M := M) T₀.toList).mpr fun σ hσ ↦
      M.is_model.realize_of_mem σ (hT₀_sub (Finset.mem_toList.mp hσ)))
  exact h1.realize_sentence M

/-! ### Beth's Definability Theorem and Padoa's Method -/

/-- A theory `T : (L.sum L₁).Theory` **implicitly defines** a relation symbol `P : L₁.Relations n`
over `L` if any two `(L.sum L₁)`-models of `T` sharing the same carrier and `L`-reduct interpret
`Sum.inr P` identically. -/
@[expose] def ImplicitlyDefinesRel {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}}
    (T : (L.sum L₁).Theory) {n : ℕ} (P : L₁.Relations n) : Prop :=
  ∀ (M : Type (max u v u₁ v₁)) [Nonempty M] (iM : L.Structure M) (S₁ S₂ : (L.sum L₁).Structure M),
    @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₁ →
    @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₂ →
    @Theory.Model (L.sum L₁) M S₁ T → @Theory.Model (L.sum L₁) M S₂ T → ∀ x : Fin n → M,
      @Structure.RelMap (L.sum L₁) M S₁ n (Sum.inr P) x ↔
      @Structure.RelMap (L.sum L₁) M S₂ n (Sum.inr P) x

/-- Definitional equation for `ImplicitlyDefinesRel`. -/
theorem implicitlyDefinesRel_def {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}}
    (T : (L.sum L₁).Theory) {n : ℕ} (P : L₁.Relations n) :
    ImplicitlyDefinesRel T P = (∀ (M : Type (max u v u₁ v₁)) [Nonempty M] (iM : L.Structure M)
      (S₁ S₂ : (L.sum L₁).Structure M), @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₁ →
      @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₂ → @Theory.Model (L.sum L₁) M S₁ T →
      @Theory.Model (L.sum L₁) M S₂ T → ∀ x : Fin n → M,
        @Structure.RelMap (L.sum L₁) M S₁ n (Sum.inr P) x ↔
        @Structure.RelMap (L.sum L₁) M S₂ n (Sum.inr P) x) := rfl

/-- Characterization of `ImplicitlyDefinesRel`. -/
@[grind =]
theorem implicitlyDefinesRel_iff {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}}
    (T : (L.sum L₁).Theory) {n : ℕ} (P : L₁.Relations n) :
    ImplicitlyDefinesRel T P ↔ (∀ (M : Type (max u v u₁ v₁)) [Nonempty M] (iM : L.Structure M)
      (S₁ S₂ : (L.sum L₁).Structure M), @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₁ →
      @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₂ → @Theory.Model (L.sum L₁) M S₁ T →
      @Theory.Model (L.sum L₁) M S₂ T → ∀ x : Fin n → M,
        @Structure.RelMap (L.sum L₁) M S₁ n (Sum.inr P) x ↔
        @Structure.RelMap (L.sum L₁) M S₂ n (Sum.inr P) x) := Iff.rfl

/-- Monotonicity of `ImplicitlyDefinesRel` under theory inclusion. -/
theorem ImplicitlyDefinesRel.mono {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}}
    {T T' : (L.sum L₁).Theory} (hsub : T ⊆ T') {n : ℕ} {P : L₁.Relations n}
    (h : ImplicitlyDefinesRel T P) : ImplicitlyDefinesRel T' P :=
  fun M _ iM S₁ S₂ e₁ e₂ m₁ m₂ x ↦
    h M iM S₁ S₂ e₁ e₂ (@Theory.Model.mono _ _ S₁ _ _ m₁ hsub)
      (@Theory.Model.mono _ _ S₂ _ _ m₂ hsub) x

/-- A theory `T : (L.sum L₁).Theory` **explicitly defines** a relation symbol `P : L₁.Relations n`
over `L` if there exists an `L`-formula `δ : L.Formula (Fin n)` equivalent to `P` modulo `T`. -/
@[expose] def ExplicitlyDefinesRel {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}}
    (T : (L.sum L₁).Theory) {n : ℕ} (P : L₁.Relations n) : Prop :=
  ∃ δ : L.Formula (Fin n),
    T ⊨ᵇ (Relations.formula (Sum.inr P : (L.sum L₁).Relations n) Term.var).iff
      ((LHom.sumInl : L →ᴸ L.sum L₁).onFormula δ)

/-- Definitional equation for `ExplicitlyDefinesRel`. -/
theorem explicitlyDefinesRel_def {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}}
    (T : (L.sum L₁).Theory) {n : ℕ} (P : L₁.Relations n) :
    ExplicitlyDefinesRel T P = (∃ δ : L.Formula (Fin n),
      T ⊨ᵇ (Relations.formula (Sum.inr P : (L.sum L₁).Relations n) Term.var).iff
        ((LHom.sumInl : L →ᴸ L.sum L₁).onFormula δ)) := rfl

/-- Characterization of `ExplicitlyDefinesRel`. -/
@[grind =]
theorem explicitlyDefinesRel_iff {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}}
    (T : (L.sum L₁).Theory) {n : ℕ} (P : L₁.Relations n) :
    ExplicitlyDefinesRel T P ↔ (∃ δ : L.Formula (Fin n),
      T ⊨ᵇ (Relations.formula (Sum.inr P : (L.sum L₁).Relations n) Term.var).iff
        ((LHom.sumInl : L →ᴸ L.sum L₁).onFormula δ)) := Iff.rfl

/-- Monotonicity of `ExplicitlyDefinesRel` under theory inclusion. -/
theorem ExplicitlyDefinesRel.mono {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}}
    {T T' : (L.sum L₁).Theory} (hsub : T ⊆ T') {n : ℕ} {P : L₁.Relations n}
    (h : ExplicitlyDefinesRel T P) : ExplicitlyDefinesRel T' P := by
  rcases h with ⟨δ, hδ⟩; refine ⟨δ, Theory.models_formula_iff.mpr fun M _ ↦ ?_⟩
  have _ : M ⊨ T := M.is_model.mono hsub; exact hδ.realize_formula M

/-- Explicit relation definability implies agreement across all expansions of an `L`-structure in
any universe `Type w`. -/
theorem ExplicitlyDefinesRel.relMap_iff {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}}
    {T : (L.sum L₁).Theory} {n : ℕ} {P : L₁.Relations n} (h : ExplicitlyDefinesRel T P)
    (M : Type w) [Nonempty M] (iM : L.Structure M) (S₁ S₂ : (L.sum L₁).Structure M)
    (e₁ : @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₁)
    (e₂ : @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₂)
    (m₁ : @Theory.Model (L.sum L₁) M S₁ T) (m₂ : @Theory.Model (L.sum L₁) M S₂ T)
    (x : Fin n → M) :
    @Structure.RelMap (L.sum L₁) M S₁ n (Sum.inr P) x ↔
      @Structure.RelMap (L.sum L₁) M S₂ n (Sum.inr P) x := by
  rcases h with ⟨δ, hδ⟩
  have hRel : ∀ (S : (L.sum L₁).Structure M),
      @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S → @Theory.Model (L.sum L₁) M S T →
      (@Structure.RelMap (L.sum L₁) M S n (Sum.inr P) x ↔ @Formula.Realize L M iM (Fin n) δ x) :=
    fun S eS mS ↦ by
      have h0 := @Theory.ModelsBoundedFormula.realize_formula (L.sum L₁) T (Fin n) _ hδ M S mS
        inferInstance x
      let _ := S
      rw [Formula.realize_iff,
        @LHom.realize_onFormula L (L.sum L₁) M iM (Fin n) S LHom.sumInl eS] at h0
      simp only [Relations.formula, Formula.Realize] at h0; exact h0
  exact (hRel S₁ e₁ m₁).trans (hRel S₂ e₂ m₂).symm

/-- Explicit relation definability implies implicit relation definability. -/
theorem ExplicitlyDefinesRel.implicitlyDefinesRel {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}}
    {T : (L.sum L₁).Theory} {n : ℕ} {P : L₁.Relations n}
    (h : ExplicitlyDefinesRel T P) : ImplicitlyDefinesRel T P :=
  fun M _ iM S₁ S₂ e₁ e₂ m₁ m₂ x ↦ h.relMap_iff M iM S₁ S₂ e₁ e₂ m₁ m₂ x

private def sumWithConstantsLEquiv (L₀ : Language.{u, v}) (L₁ : Language.{u₁, v₁})
    (α : Type*) : (L₀.sum L₁)[[α]] ≃ᴸ (L₀[[α]]).sum L₁ where
  toLHom :=
    { onFunction := fun {_} f ↦ match f with
        | Sum.inl (Sum.inl f₀) => Sum.inl (Sum.inl f₀)
        | Sum.inl (Sum.inr f₁) => Sum.inr f₁ | Sum.inr c => Sum.inl (Sum.inr c)
      onRelation := fun {_} r ↦ match r with
        | Sum.inl (Sum.inl r₀) => Sum.inl (Sum.inl r₀)
        | Sum.inl (Sum.inr r₁) => Sum.inr r₁ | Sum.inr r => isEmptyElim r }
  invLHom :=
    { onFunction := fun {_} f ↦ match f with
        | Sum.inl (Sum.inl f₀) => Sum.inl (Sum.inl f₀)
        | Sum.inl (Sum.inr c) => Sum.inr c | Sum.inr f₁ => Sum.inl (Sum.inr f₁)
      onRelation := fun {_} r ↦ match r with
        | Sum.inl (Sum.inl r₀) => Sum.inl (Sum.inl r₀)
        | Sum.inl (Sum.inr r) => isEmptyElim r | Sum.inr r₁ => Sum.inl (Sum.inr r₁) }
  left_inv := by
    apply LHom.funext <;> funext _ x
    · rcases x with (x₀ | x₁) | c <;> rfl
    · rcases x with (x₀ | x₁) | r <;> [rfl; rfl; exact isEmptyElim r]
  right_inv := by
    apply LHom.funext <;> funext _ x
    · rcases x with (x₀ | c) | x₁ <;> rfl
    · rcases x with (x₀ | r) | x₁ <;> [rfl; exact isEmptyElim r; rfl]

/-- **Beth's Definability Theorem (relation symbols)**: in any single-sorted first-order language
`L.sum L₁` (with no countability hypothesis), a theory `T` implicitly defines a relation symbol
`P : L₁.Relations n` over `L` if and only if `T` explicitly defines `P` over `L`. -/
theorem bethDefinability_implicitIffExplicit {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}}
    (T : (L.sum L₁).Theory) {n : ℕ} (P : L₁.Relations n) :
    ImplicitlyDefinesRel T P ↔ ExplicitlyDefinesRel T P := by
  refine ⟨fun hImp ↦ ?_, ExplicitlyDefinesRel.implicitlyDefinesRel⟩
  let target : (L.sum L₁).Formula (Fin n) :=
    Relations.formula (Sum.inr P : (L.sum L₁).Relations n) Term.var
  let eC := sumWithConstantsLEquiv L L₁ (Fin n); let cHom := (L.sum L₁).lhomWithConstants (Fin n)
  let T_c : ((L[[Fin n]]).sum L₁).Theory := eC.toLHom.onTheory (cHom.onTheory T)
  let σ_c : ((L[[Fin n]]).sum L₁).Sentence := eC.toLHom.onSentence (Formula.equivSentence target)
  let j₁ : (L[[Fin n]]).sum L₁ →ᴸ (L[[Fin n]]).sum (L₁.sum L₁) :=
    (LHom.id (L[[Fin n]])).sumMap LHom.sumInl
  let j₂ : (L[[Fin n]]).sum L₁ →ᴸ (L[[Fin n]]).sum (L₁.sum L₁) :=
    (LHom.id (L[[Fin n]])).sumMap LHom.sumInr
  have hunsat : ¬ (j₁.onTheory (T_c ∪ {σ_c}) ∪ j₂.onTheory (T_c ∪ {σ_c.not})).IsSatisfiable := by
    rintro ⟨M⟩
    let Lbig := (L[[Fin n]]).sum (L₁.sum L₁)
    let iM : L.Structure M :=
      ((LHom.sumInl : L[[Fin n]] →ᴸ Lbig).comp (L.lhomWithConstants (Fin n))).reduct M
    let x : Fin n → M := fun i ↦ @constantMap Lbig M _ (Sum.inl (Sum.inr i))
    let S₁c := (j₁.comp eC.toLHom).reduct M; let S₂c := (j₂.comp eC.toLHom).reduct M
    let S₁ : (L.sum L₁).Structure M := @LHom.reduct _ _ cHom M S₁c
    let S₂ : (L.sum L₁).Structure M := @LHom.reduct _ _ cHom M S₂c
    have hExp₁ := @LHom.IsExpansionOn.mk L (L.sum L₁) LHom.sumInl M iM S₁ (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)
    have hExp₂ := @LHom.IsExpansionOn.mk L (L.sum L₁) LHom.sumInl M iM S₂ (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)
    have hST : ∀ (j : (L[[Fin n]]).sum L₁ →ᴸ Lbig), M ⊨ j.onTheory T_c →
        @Theory.Model (L.sum L₁) M (@LHom.reduct _ _ cHom M ((j.comp eC.toLHom).reduct M)) T :=
      fun j hj ↦ by
        let Sc := (j.comp eC.toLHom).reduct M; let _ := Sc; let _ := @LHom.reduct _ _ cHom M Sc
        have hSc : @Theory.Model (L.sum L₁)[[Fin n]] M Sc (cHom.onTheory T) :=
          ((j.comp eC.toLHom).onTheory_model _).mp (by rwa [LHom.comp_onTheory])
        exact (cHom.onTheory_model T).mp hSc
    have hS₁T := hST j₁ (M.is_model.mono
      ((Set.image_mono Set.subset_union_left).trans Set.subset_union_left))
    have hS₂T := hST j₂ (M.is_model.mono
      ((Set.image_mono Set.subset_union_left).trans Set.subset_union_right))
    have hP₁ : @Structure.RelMap (L.sum L₁) M S₁ n (Sum.inr P) x := by
      let _ := S₁c; let _ := S₁
      have h1 : M ⊨ (j₁.comp eC.toLHom).onSentence (Formula.equivSentence target) := by
        rw [LHom.comp_onSentence]
        exact M.is_model.realize_of_mem _
          (Set.subset_union_left ⟨σ_c, Set.subset_union_right rfl, rfl⟩)
      exact (Formula.realize_equivSentence M target).mp
        (((j₁.comp eC.toLHom).realize_onSentence M _).mp h1)
    have hP₂ : ¬ @Structure.RelMap (L.sum L₁) M S₂ n (Sum.inr P) x := by
      let _ := S₂c; let _ := S₂
      have h2 : M ⊨ (j₂.comp eC.toLHom).onSentence (Formula.equivSentence target).not := by
        simpa [σ_c, LHom.onSentence_not, LHom.comp_onSentence] using M.is_model.realize_of_mem
          (j₂.onSentence σ_c.not)
          (Set.subset_union_right ⟨σ_c.not, Set.subset_union_right rfl, rfl⟩)
      exact fun hp ↦ (Sentence.realize_not M).mp
        (((j₂.comp eC.toLHom).realize_onSentence M _).mp h2)
        ((Formula.realize_equivSentence M target).mpr hp)
    exact hP₂ ((hImp M iM S₁ S₂ hExp₁ hExp₂ hS₁T hS₂T x).mp hP₁)
  obtain ⟨θ, hθ₁, hθ₂⟩ :=
    craigInterpolation_theory_inconsistent_sumLanguage (T_c ∪ {σ_c}) (T_c ∪ {σ_c.not}) hunsat
  let δ : L.Formula (Fin n) := Formula.equivSentence.symm θ
  refine ⟨δ, Theory.models_formula_iff.mpr fun M v ↦ ?_⟩
  let _ : (constantsOn (Fin n)).Structure M := constantsOn.structure v
  let S_ext : ((L[[Fin n]]).sum L₁).Structure M := eC.invLHom.reduct M
  have heC_inv : eC.invLHom.comp (LHom.sumInl : L[[Fin n]] →ᴸ (L[[Fin n]]).sum L₁) =
      (LHom.sumInl : L →ᴸ L.sum L₁).addConstants (Fin n) := by
    apply LHom.funext <;> funext _ s
    · rcases s with s₀ | c <;> rfl
    · rcases s with s₀ | r <;> [rfl; exact isEmptyElim r]
  have hθ_iff : @Sentence.Realize ((L[[Fin n]]).sum L₁) M S_ext
      ((LHom.sumInl : L[[Fin n]] →ᴸ (L[[Fin n]]).sum L₁).onSentence θ) ↔
      ((LHom.sumInl : L →ᴸ L.sum L₁).onFormula δ).Realize v := by
    let _ := S_ext; let _ : L.Structure M := (LHom.sumInl : L →ᴸ L.sum L₁).reduct M
    have h0 := (eC.invLHom.realize_onSentence M
      ((LHom.sumInl : L[[Fin n]] →ᴸ (L[[Fin n]]).sum L₁).onSentence θ)).symm
    rw [← LHom.comp_onSentence, heC_inv] at h0
    exact h0.trans ((((LHom.sumInl : L →ᴸ L.sum L₁).addConstants (Fin n)).realize_onSentence M
      θ).trans ((Formula.realize_equivSentence_symm (L := L) (M := M) θ v).symm.trans
      ((LHom.sumInl : L →ᴸ L.sum L₁).realize_onFormula (M := M) δ).symm))
  have hM_Tc : @Theory.Model ((L[[Fin n]]).sum L₁) M S_ext T_c := by
    let _ := S_ext; refine (eC.invLHom.onTheory_model T_c).mp ?_
    have hTc : eC.invLHom.onTheory T_c = cHom.onTheory T := by
      dsimp only [T_c]; rw [← LHom.comp_onTheory, eC.left_inv, LHom.id_onTheory]
    rw [hTc]; exact (cHom.onTheory_model T).mpr M.is_model
  have hσ_iff : @Sentence.Realize ((L[[Fin n]]).sum L₁) M S_ext σ_c ↔ target.Realize v := by
    let _ := S_ext; have h0 := (eC.invLHom.realize_onSentence M σ_c).symm
    have hσ : eC.invLHom.onSentence σ_c = Formula.equivSentence target := by
      dsimp only [σ_c]; rw [← LHom.comp_onSentence, eC.left_inv, LHom.id_onSentence]
    rw [hσ, Formula.realize_equivSentence] at h0; exact h0
  rw [Formula.realize_iff]; refine ⟨fun ht ↦ ?_, fun hδ ↦ by_contra fun ht ↦ ?_⟩
  · let _ := S_ext
    have _ : M ⊨ (T_c ∪ {σ_c}) := hM_Tc.union (Theory.model_singleton_iff.mpr (hσ_iff.mpr ht))
    exact hθ_iff.mp (hθ₁.realize_sentence M)
  · let _ := S_ext
    have _ : M ⊨ (T_c ∪ {σ_c.not}) :=
      hM_Tc.union (Theory.model_singleton_iff.mpr ((Sentence.realize_not M).mpr (ht ∘ hσ_iff.mp)))
    have hnotθ := hθ₂.realize_sentence M
    rw [LHom.onSentence_not, Sentence.realize_not] at hnotθ; exact hnotθ (hθ_iff.mpr hδ)

/-- **Universe-polymorphic transfer of implicit relation definability**: if `T` implicitly defines
`P` over `L`, then any two `(L.sum L₁)`-models of `T` on any carrier `M : Type w` sharing the same
`L`-reduct interpret `Sum.inr P` identically. -/
theorem ImplicitlyDefinesRel.relMap_iff {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}}
    {T : (L.sum L₁).Theory} {n : ℕ} {P : L₁.Relations n} (h : ImplicitlyDefinesRel T P)
    (M : Type w) [Nonempty M] (iM : L.Structure M) (S₁ S₂ : (L.sum L₁).Structure M)
    (e₁ : @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₁)
    (e₂ : @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S₂)
    (m₁ : @Theory.Model (L.sum L₁) M S₁ T) (m₂ : @Theory.Model (L.sum L₁) M S₂ T)
    (x : Fin n → M) :
    @Structure.RelMap (L.sum L₁) M S₁ n (Sum.inr P) x ↔
      @Structure.RelMap (L.sum L₁) M S₂ n (Sum.inr P) x :=
  ((bethDefinability_implicitIffExplicit T P).mp h).relMap_iff M iM S₁ S₂ e₁ e₂ m₁ m₂ x

private lemma inducedStructure_isExpansionOn_inl
    {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}} {M : Type w}
    (iM : L.Structure M) (S : (L.sum L₁).Structure M)
    (hExp : @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S)
    (σ : @Language.Equiv L M M iM iM) :
    @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM
      (@Equiv.inducedStructure (L.sum L₁) M M S σ.toEquiv) :=
  @LHom.IsExpansionOn.mk L (L.sum L₁) LHom.sumInl M iM
    (@Equiv.inducedStructure (L.sum L₁) M M S σ.toEquiv)
    (fun {_} f x ↦ by
      change σ (S.funMap (LHom.sumInl.onFunction f) (σ.symm ∘ x)) = iM.funMap f x
      rw [hExp.map_onFunction f (σ.symm ∘ x), σ.map_fun f (σ.symm ∘ x)]
      congr 1; ext i; exact σ.toEquiv.apply_symm_apply (x i))
    (fun {_} r x ↦ by
      change S.RelMap (LHom.sumInl.onRelation r) (σ.symm ∘ x) = iM.RelMap r x
      rw [hExp.map_onRelation r (σ.symm ∘ x)]
      have h' := (σ.map_rel r (σ.symm ∘ x)).symm
      rw [show σ ∘ (σ.symm ∘ x) = x by ext i; exact σ.toEquiv.apply_symm_apply (x i)] at h'
      exact propext h')

/-- **Padoa's Method (relation symbols)**: if a model `(M, S) ⊨ T` admits an `L`-automorphism `σ`
that does not preserve `Sum.inr P` at some tuple `x : Fin n → M`, then `T` does not implicitly
define `P` over `L`. -/
theorem not_implicitlyDefinesRel_of_automorphism
    {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}}
    {T : (L.sum L₁).Theory} {n : ℕ} {P : L₁.Relations n}
    {M : Type w} [Nonempty M] (iM : L.Structure M) (S : (L.sum L₁).Structure M)
    (hExp : @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S)
    (hMod : @Theory.Model (L.sum L₁) M S T) (σ : @Language.Equiv L M M iM iM) {x : Fin n → M}
    (hnot : ¬ (@Structure.RelMap (L.sum L₁) M S n (Sum.inr P) x ↔
      @Structure.RelMap (L.sum L₁) M S n (Sum.inr P) (σ ∘ x))) :
    ¬ ImplicitlyDefinesRel T P := fun hImp ↦ by
  let S₂ := @Equiv.inducedStructure (L.sum L₁) M M S σ.toEquiv
  have hMod₂ : @Theory.Model (L.sum L₁) M S₂ T :=
    (@ElementaryEmbedding.theory_model_iff (L.sum L₁) M M S S₂
      (@Language.Equiv.toElementaryEmbedding _ M M S S₂
        (@Equiv.inducedStructureEquiv _ M M S σ.toEquiv)) T).mp hMod
  have hSame := hImp.relMap_iff M iM S S₂ hExp (inducedStructure_isExpansionOn_inl iM S hExp σ)
    hMod hMod₂ (σ ∘ x)
  have hS₂ : @Structure.RelMap (L.sum L₁) M S₂ n (Sum.inr P) (σ ∘ x) ↔
      @Structure.RelMap (L.sum L₁) M S n (Sum.inr P) x := by
    change S.RelMap (Sum.inr P) (σ.toEquiv.symm ∘ (σ.toEquiv ∘ x)) ↔ _
    rw [show σ.toEquiv.symm ∘ (σ.toEquiv ∘ x) = x by ext i; simp]
  exact hnot (hSame.trans hS₂).symm

/-- **Padoa's Method (explicit form for relation symbols)**. -/
theorem not_explicitlyDefinesRel_of_automorphism
    {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}}
    {T : (L.sum L₁).Theory} {n : ℕ} {P : L₁.Relations n}
    {M : Type w} [Nonempty M] (iM : L.Structure M) (S : (L.sum L₁).Structure M)
    (hExp : @LHom.IsExpansionOn L (L.sum L₁) LHom.sumInl M iM S)
    (hMod : @Theory.Model (L.sum L₁) M S T) (σ : @Language.Equiv L M M iM iM) {x : Fin n → M}
    (hnot : ¬ (@Structure.RelMap (L.sum L₁) M S n (Sum.inr P) x ↔
      @Structure.RelMap (L.sum L₁) M S n (Sum.inr P) (σ ∘ x))) :
    ¬ ExplicitlyDefinesRel T P :=
  fun hExpDef ↦ not_implicitlyDefinesRel_of_automorphism iM S hExp hMod σ hnot
    hExpDef.implicitlyDefinesRel

/-! ### Non-degenerate positive and negative witnesses -/

private abbrev unaryPredLang : Language.{0, 0} where
  Functions _ := Empty
  Relations | 1 => Unit | _ => Empty

private abbrev pred1BRel {L : Language.{0, 0}} (R : L.Relations 1) : L.BoundedFormula Empty 1 :=
  R.boundedFormula (fun _ ↦ Term.var (Sum.inr 0))

@[instance_reducible]
private noncomputable def unaryPredSumStruct {M : Type} (p q : M → Prop) :
    (unaryPredLang.sum unaryPredLang).Structure M where
  funMap {_} f _ := Sum.casesOn f Empty.elim Empty.elim
  RelMap {n} r x :=
    match n, r with | 1, Sum.inl _ => p (x 0) | 1, Sum.inr _ => q (x 0) | _, _ => False

private noncomputable def uPl : (unaryPredLang.sum unaryPredLang).Relations 1 :=
  (LHom.sumInl : unaryPredLang →ᴸ unaryPredLang.sum unaryPredLang).onRelation ()

private noncomputable def uPr : (unaryPredLang.sum unaryPredLang).Relations 1 :=
  (LHom.sumInr : unaryPredLang →ᴸ unaryPredLang.sum unaryPredLang).onRelation ()

/-- Non-degenerate positive witness for Robinson's joint consistency on `Fin 2` with a complete
base theory `T₀` and distinct unary predicates `Q ↔ ¬P` and `R ↔ P`. -/
private theorem exists_robinsonJointConsistency_witness :
    ∃ (L₀ L₁ L₂ : Language.{0, 0}) (T₀ : L₀.Theory) (T₁ : (L₀.sum L₁).Theory)
      (T₂ : (L₀.sum L₂).Theory),
      T₀.IsComplete ∧ T₁.IsSatisfiable ∧ T₂.IsSatisfiable ∧
      (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onTheory T₀ ⊆ T₁ ∧
      (LHom.sumInl : L₀ →ᴸ L₀.sum L₂).onTheory T₀ ⊆ T₂ ∧
      (((LHom.id L₀).sumMap (LHom.sumInl : L₁ →ᴸ L₁.sum L₂)).onTheory T₁ ∪
        ((LHom.id L₀).sumMap (LHom.sumInr : L₂ →ᴸ L₁.sum L₂)).onTheory T₂).IsSatisfiable := by
  let S₀ : unaryPredLang.Structure (Fin 2) :=
    ⟨fun {_} f _ ↦ f.elim, fun {n} _ x ↦ match n with | 1 => x 0 = 0 | _ => False⟩
  let T₀ := @Language.completeTheory unaryPredLang (Fin 2) S₀
  let T₁ := (LHom.sumInl : unaryPredLang →ᴸ unaryPredLang.sum unaryPredLang).onTheory T₀ ∪
    {((pred1BRel uPl).not.iff (pred1BRel uPr)).alls}
  let T₂ := (LHom.sumInl : unaryPredLang →ᴸ unaryPredLang.sum unaryPredLang).onTheory T₀ ∪
    {((pred1BRel uPl).iff (pred1BRel uPr)).alls}
  have hExp : ∀ q : Fin 2 → Prop,
      @LHom.IsExpansionOn unaryPredLang (unaryPredLang.sum unaryPredLang) LHom.sumInl (Fin 2) S₀
        (unaryPredSumStruct (fun a : Fin 2 ↦ a = 0) q) := fun q ↦
    @LHom.IsExpansionOn.mk unaryPredLang (unaryPredLang.sum unaryPredLang) LHom.sumInl (Fin 2) S₀
      (unaryPredSumStruct (fun a : Fin 2 ↦ a = 0) q) (fun f _ ↦ f.elim)
      (fun {n} _ _ ↦ by cases n with | zero => rfl | succ m => cases m <;> rfl)
  have hSat₁ : T₁.IsSatisfiable := by
    let S₁ := unaryPredSumStruct (fun a : Fin 2 ↦ a = 0) (fun a : Fin 2 ↦ a ≠ 0)
    exact @Theory.Model.isSatisfiable _ T₁ (Fin 2) _ S₁
      (((@LHom.onTheory_model _ _ (Fin 2) S₀ S₁ LHom.sumInl (hExp _) T₀).mpr
        (@Language.model_completeTheory _ _ S₀)).union (by
          let _ := S₁; rw [Theory.model_singleton_iff, Sentence.Realize,
            BoundedFormula.realize_alls]
          intro x; simp only [pred1BRel, BoundedFormula.realize_iff, BoundedFormula.realize_not,
            BoundedFormula.realize_rel, Term.realize_var, Sum.elim_inr]; rfl))
  have hSat₂ : T₂.IsSatisfiable := by
    let S₂ := unaryPredSumStruct (fun a : Fin 2 ↦ a = 0) (fun a : Fin 2 ↦ a = 0)
    exact @Theory.Model.isSatisfiable _ T₂ (Fin 2) _ S₂
      (((@LHom.onTheory_model _ _ (Fin 2) S₀ S₂ LHom.sumInl (hExp _) T₀).mpr
        (@Language.model_completeTheory _ _ S₀)).union (by
          let _ := S₂; rw [Theory.model_singleton_iff, Sentence.Realize,
            BoundedFormula.realize_alls]
          intro x; simp only [pred1BRel, BoundedFormula.realize_iff, BoundedFormula.realize_rel,
            Term.realize_var, Sum.elim_inr]; rfl))
  have hT₀ := @completeTheory.isComplete unaryPredLang (Fin 2) S₀ _
  exact ⟨unaryPredLang, unaryPredLang, unaryPredLang, T₀, T₁, T₂, hT₀, hSat₁, hSat₂,
    Set.subset_union_left, Set.subset_union_left,
    robinsonJointConsistency_of_subset hT₀ hSat₁ hSat₂ Set.subset_union_left Set.subset_union_left⟩

/-- Sharpness witness for Robinson's joint consistency: completeness of `T₀` is essential; when
`T₀ = ∅`, two satisfiable extensions can fail to be jointly consistent. -/
theorem exists_robinsonJointConsistency_incomplete_counterexample :
    ∃ (L₀ L₁ L₂ : Language.{0, 0}) (T₀ : L₀.Theory) (T₁ : (L₀.sum L₁).Theory)
      (T₂ : (L₀.sum L₂).Theory),
      T₁.IsSatisfiable ∧ T₂.IsSatisfiable ∧
      (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onTheory T₀ ⊆ T₁ ∧
      (LHom.sumInl : L₀ →ᴸ L₀.sum L₂).onTheory T₀ ⊆ T₂ ∧
      ¬ (((LHom.id L₀).sumMap (LHom.sumInl : L₁ →ᴸ L₁.sum L₂)).onTheory T₁ ∪
        ((LHom.id L₀).sumMap (LHom.sumInr : L₂ →ᴸ L₁.sum L₂)).onTheory T₂).IsSatisfiable := by
  let T₁ : (unaryPredLang.sum unaryPredLang).Theory := {(pred1BRel uPl).exs}
  let T₂ : (unaryPredLang.sum unaryPredLang).Theory := {(pred1BRel uPl).not.alls}
  have hs₁ : T₁.IsSatisfiable := by
    let _ := unaryPredSumStruct (fun a : Fin 2 ↦ a = 0) (fun _ ↦ False)
    have _ : (Fin 2) ⊨ T₁ := Theory.model_singleton_iff.mpr
      (BoundedFormula.realize_exs.mpr ⟨0, by rw [BoundedFormula.realize_rel]; rfl⟩)
    exact Theory.Model.isSatisfiable (Fin 2)
  have hs₂ : T₂.IsSatisfiable := by
    let _ := unaryPredSumStruct (fun _ : Fin 2 ↦ False) (fun _ ↦ False)
    have _ : (Fin 2) ⊨ T₂ := Theory.model_singleton_iff.mpr (BoundedFormula.realize_alls.mpr
      fun _ ↦ by rw [BoundedFormula.realize_not, BoundedFormula.realize_rel]; exact id)
    exact Theory.Model.isSatisfiable (Fin 2)
  refine ⟨unaryPredLang, unaryPredLang, unaryPredLang, ∅, T₁, T₂, hs₁, hs₂, by simp, by simp, ?_⟩
  rintro ⟨P⟩
  let P0' : (unaryPredLang.sum (unaryPredLang.sum unaryPredLang)).Relations 1 :=
    (LHom.sumInl : unaryPredLang →ᴸ _).onRelation ()
  obtain ⟨x, hx⟩ := BoundedFormula.realize_exs.mp
    (P.is_model.realize_of_mem ((pred1BRel P0').exs) (Set.subset_union_left ⟨_, rfl, rfl⟩))
  exact (BoundedFormula.realize_alls.mp
    (P.is_model.realize_of_mem ((pred1BRel P0').not.alls) (Set.subset_union_right ⟨_, rfl, rfl⟩)) x)
    hx

/-- Concrete non-trivial Craig interpolation witness: non-tautological sentences `φ` and `ψ` sharing
one unary predicate `P` and having private predicates `Q, R`, with explicit interpolant `θ`. -/
private theorem exists_craigInterpolation_witness :
    ∃ (L₀ L₁ L₂ : Language.{0, 0})
      (φ : (L₀.sum L₁).Sentence) (ψ : (L₀.sum L₂).Sentence) (θ : L₀.Sentence),
      (¬ ({⊤} ⊨ᵇ φ)) ∧ (¬ ({ψ} ⊨ᵇ (⊥ : (L₀.sum L₂).Sentence))) ∧
      ({((LHom.id L₀).sumMap (LHom.sumInl : L₁ →ᴸ L₁.sum L₂)).onSentence φ} ⊨ᵇ
        ((LHom.id L₀).sumMap (LHom.sumInr : L₂ →ᴸ L₁.sum L₂)).onSentence ψ) ∧
      ({φ} ⊨ᵇ (LHom.sumInl : L₀ →ᴸ L₀.sum L₁).onSentence θ) ∧
      ({(LHom.sumInl : L₀ →ᴸ L₀.sum L₂).onSentence θ} ⊨ᵇ ψ) := by
  let φ : (unaryPredLang.sum unaryPredLang).Sentence := ((pred1BRel uPl) ⊓ (pred1BRel uPr)).exs
  let ψ : (unaryPredLang.sum unaryPredLang).Sentence := ((pred1BRel uPl) ⊔ (pred1BRel uPr)).exs
  let θ : unaryPredLang.Sentence := (pred1BRel (() : unaryPredLang.Relations 1)).exs
  refine ⟨unaryPredLang, unaryPredLang, unaryPredLang, φ, ψ, θ, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; let _ := unaryPredSumStruct (fun _ : Fin 2 ↦ False) (fun _ ↦ False)
    have _ : (Fin 2) ⊨ ({⊤} : (unaryPredLang.sum unaryPredLang).Theory) :=
      Theory.model_singleton_iff.mpr (by simp)
    obtain ⟨_, hx⟩ := BoundedFormula.realize_exs.mp (h.realize_sentence (Fin 2))
    exact (BoundedFormula.realize_inf.mp hx).1
  · intro h; let _ := unaryPredSumStruct (fun _ : Fin 2 ↦ True) (fun _ ↦ True)
    have _ : (Fin 2) ⊨ ({ψ} : (unaryPredLang.sum unaryPredLang).Theory) :=
      Theory.model_singleton_iff.mpr
        (BoundedFormula.realize_exs.mpr ⟨0, BoundedFormula.realize_sup.mpr (Or.inl trivial)⟩)
    exact h.realize_sentence (Fin 2)
  · refine Theory.models_sentence_iff.mpr fun M ↦ ?_
    let j₁ : _ →ᴸ unaryPredLang.sum (unaryPredLang.sum unaryPredLang) :=
      (LHom.id unaryPredLang).sumMap LHom.sumInl
    let j₂ : _ →ᴸ unaryPredLang.sum (unaryPredLang.sum unaryPredLang) :=
      (LHom.id unaryPredLang).sumMap LHom.sumInr
    let S₁ := j₁.reduct M; let S₂ := j₂.reduct M
    obtain ⟨x, hx⟩ := (@BoundedFormula.realize_exs _ M S₁ Empty 1 _ default).mp
      ((@LHom.realize_onSentence _ _ M S₁ _ j₁ (@LHom.isExpansionOn_reduct _ _ j₁ M _) φ).mp
        (Theory.model_singleton_iff.mp M.is_model))
    exact (@LHom.realize_onSentence _ _ M S₂ _ j₂ (@LHom.isExpansionOn_reduct _ _ j₂ M _) ψ).mpr
      ((@BoundedFormula.realize_exs _ M S₂ Empty 1 _ default).mpr ⟨x,
        (@BoundedFormula.realize_sup _ M S₂ _ _ _ _ _ _).mpr
          (Or.inl ((@BoundedFormula.realize_inf _ M S₁ _ _ _ _ _ _).mp hx).1)⟩)
  · refine Theory.models_sentence_iff.mpr fun M ↦ ?_
    obtain ⟨x, hx⟩ := BoundedFormula.realize_exs.mp (Theory.model_singleton_iff.mp M.is_model)
    let _ := (LHom.sumInl : unaryPredLang →ᴸ unaryPredLang.sum unaryPredLang).reduct M
    rw [LHom.realize_onSentence]
    exact BoundedFormula.realize_exs.mpr ⟨x, (BoundedFormula.realize_inf.mp hx).1⟩
  · refine Theory.models_sentence_iff.mpr fun M ↦ ?_
    let _ := (LHom.sumInl : unaryPredLang →ᴸ unaryPredLang.sum unaryPredLang).reduct M
    obtain ⟨x, hx⟩ := BoundedFormula.realize_exs.mp
      (((LHom.sumInl : unaryPredLang →ᴸ unaryPredLang.sum unaryPredLang).realize_onSentence M θ).mp
        (Theory.model_singleton_iff.mp M.is_model))
    exact BoundedFormula.realize_exs.mpr ⟨x, BoundedFormula.realize_sup.mpr (Or.inl hx)⟩

/-- Positive Beth witness (relations): on `Fin 2`, `Q(x) ↔ ¬P(x)` explicitly (hence implicitly)
defines `Q` over `L = {P}`. -/
private theorem exists_beth_rel_positive_witness :
    ∃ (L L₁ : Language.{0, 0}) (T : (L.sum L₁).Theory) (P : L₁.Relations 1),
      T.IsSatisfiable ∧ ExplicitlyDefinesRel T P ∧ ImplicitlyDefinesRel T P := by
  let T : (unaryPredLang.sum unaryPredLang).Theory :=
    {((pred1BRel uPr).iff (pred1BRel uPl).not).alls}
  let S := unaryPredSumStruct (fun a : Fin 2 ↦ a = 0) (fun a : Fin 2 ↦ a ≠ 0)
  have hM : @Theory.Model _ (Fin 2) S T := by
    let _ := S; rw [Theory.model_singleton_iff, Sentence.Realize, BoundedFormula.realize_alls]
    intro x; simp only [pred1BRel, BoundedFormula.realize_iff, BoundedFormula.realize_not,
      BoundedFormula.realize_rel, Term.realize_var, Sum.elim_inr]; rfl
  have hExp : ExplicitlyDefinesRel (n := 1) T () := by
    refine ⟨(Relations.formula (L := unaryPredLang) (n := 1) (α := Fin 1) ()
      (fun _ ↦ Term.var 0)).not, Theory.models_formula_iff.mpr fun M v ↦ ?_⟩
    have hM' := BoundedFormula.realize_alls.mp
      (Theory.model_singleton_iff.mp M.is_model) (fun _ ↦ v 0)
    simp only [pred1BRel, BoundedFormula.realize_iff, BoundedFormula.realize_not,
      BoundedFormula.realize_rel, Term.realize_var, Sum.elim_inr] at hM'
    let _ := (LHom.sumInl : unaryPredLang →ᴸ unaryPredLang.sum unaryPredLang).reduct M
    rw [Formula.realize_iff, LHom.realize_onFormula, Formula.realize_not]
    change (@Structure.RelMap _ M _ 1 uPr v) ↔ ¬ @Structure.RelMap _ M _ 1 uPl (fun _ ↦ v 0)
    rwa [show v = fun _ ↦ v 0 from funext fun i ↦ by fin_cases i; rfl]
  exact ⟨unaryPredLang, unaryPredLang, T, (() : unaryPredLang.Relations 1),
    @Theory.Model.isSatisfiable _ T (Fin 2) _ S hM, hExp, hExp.implicitlyDefinesRel⟩

/-- Negative Padoa/Beth witness (relations): on `Fin 2`, `T = {∃ x, Q(x), ∃ x, ¬Q(x)}` fails
implicit and explicit definability via the swap automorphism `0 ↔ 1`. -/
private theorem exists_beth_padoa_negative_witness :
    ∃ (L L₁ : Language.{0, 0}) (T : (L.sum L₁).Theory) (P : L₁.Relations 1),
      T.IsSatisfiable ∧ ¬ ImplicitlyDefinesRel T P ∧ ¬ ExplicitlyDefinesRel T P := by
  let Q : (Language.empty.sum unaryPredLang).Relations 1 :=
    (LHom.sumInr : unaryPredLang →ᴸ Language.empty.sum unaryPredLang).onRelation ()
  let T : (Language.empty.sum unaryPredLang).Theory := {(pred1BRel Q).exs, (pred1BRel Q).not.exs}
  let iM : Language.empty.Structure (Fin 2) := ⟨fun e _ ↦ e.elim, fun e _ ↦ e.elim⟩
  let S : (Language.empty.sum unaryPredLang).Structure (Fin 2) :=
    ⟨fun f _ ↦ Sum.casesOn f Empty.elim Empty.elim,
     fun {n} r x ↦ match n, r with | 1, Sum.inr _ => x 0 = 0 | _, _ => False⟩
  have hExp : @LHom.IsExpansionOn Language.empty (Language.empty.sum unaryPredLang)
      LHom.sumInl (Fin 2) iM S := ⟨fun e _ ↦ e.elim, fun e _ ↦ e.elim⟩
  have hMod : @Theory.Model _ (Fin 2) S T := ⟨fun σ hσ ↦ by
    let _ := S; rcases hσ with rfl | hσ
    · exact BoundedFormula.realize_exs.mpr ⟨0, by rw [BoundedFormula.realize_rel]; rfl⟩
    · rcases hσ with rfl; refine BoundedFormula.realize_exs.mpr ⟨1, ?_⟩
      simp only [pred1BRel, BoundedFormula.realize_not, BoundedFormula.realize_rel,
        Term.realize_var, Sum.elim_inr]; exact (by decide : (1 : Fin 2) ≠ 0)⟩
  let σ : @Language.Equiv Language.empty (Fin 2) (Fin 2) iM iM :=
    ⟨Equiv.swap 0 1, fun e _ ↦ e.elim, fun e _ ↦ e.elim⟩
  have hnot : ¬ (@Structure.RelMap _ (Fin 2) S 1 Q (fun _ ↦ (0 : Fin 2)) ↔
      @Structure.RelMap _ (Fin 2) S 1 Q (σ ∘ fun _ ↦ (0 : Fin 2))) := by
    change ¬ ((0 : Fin 2) = 0 ↔ Equiv.swap 0 1 0 = 0); decide
  exact ⟨Language.empty, unaryPredLang, T, (() : unaryPredLang.Relations 1),
    @Theory.Model.isSatisfiable _ T (Fin 2) _ S hMod,
    not_implicitlyDefinesRel_of_automorphism iM S hExp hMod σ hnot,
    not_explicitlyDefinesRel_of_automorphism iM S hExp hMod σ hnot⟩

end PaperLib.ModelTheory.RobinsonBethEMAxGroth
