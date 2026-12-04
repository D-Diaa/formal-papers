/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Infinitary.MorleyReduction
public import TauCeti.ModelTheory.Infinitary.FormationClosed

import TauCeti.ModelTheory.ModelExistence.ElementaryEmbedding
import TauCeti.ModelTheory.ModelExistence.OmittingTypes

/-!
# First-Order Elementary Embeddings of Morley Expansions, Atomic Reduction, and Non-Isolation

This module establishes the correspondence between fragment-elementary embeddings in
$L_{\omega_1\omega}$ and finitary first-order elementary embeddings between canonical Morley
expansions, the atomic reduction of full-fragment formulas over `⊤ : Fragment L`, and the
non-isolation of Morley obstruction types over complete canonical theories:

- **Rigidity and `A`-elementary restriction**: Every quantifier-free `(morleyize L A)`-embedding
  between `morleyExpansion A N` and `morleyExpansion A M` restricts along `lhomMorleyize A` to an
  `A`-elementary `L`-embedding
  (`PaperLib.FirstOrder.Language.aElementary_embeddingReduct_of_morleyEmbedding`). More strongly,
  any `(morleyize L A)`-structure `S` on `N` admitting a finitary `ElementaryEmbedding` into
  `morleyExpansion A M` coincides literally with the canonical expansion of its `L`-reduct and
  restricts to an `A`-elementary `L`-embedding
  (`PaperLib.FirstOrder.Language.eq_morleyExpansion_reduct_of_elementaryEmbedding`,
  `PaperLib.FirstOrder.Language.aElementary_embeddingReduct_of_elementaryEmbedding`,
  `PaperLib.FirstOrder.Language.aElementary_reduct_of_elementarySubstructure`).
- **Formation-closed converse and full-fragment atomic reduction**: When `A.FormationClosed` holds,
  every finitary bounded `(morleyize L A)`-formula translates to an equivalent formula inside `A`,
  lifting any `A`-elementary `L`-embedding `f : N ↪[L] M` to a unique finitary
  `ElementaryEmbedding` between `morleyExpansion A N` and `morleyExpansion A M`
  (`Fragment.FormationClosed.morleyElementaryEmbedding`,
  `Fragment.FormationClosed.aElementary_iff_exists_morleyElementaryEmbedding` inside
  `PaperLib.FirstOrder.Language`). At `⊤ : Fragment L`, every infinitary formula
  `χ : (morleyize L ⊤).BoundedFormulaω Empty n` (and every finitary formula) reduces in
  `morleyExpansion ⊤ M` to a single Morley atom
  (`PaperLib.FirstOrder.Language.realize_morleyRel_unMorleyize_top`,
  `PaperLib.FirstOrder.Language.realize_morleyAtom_unMorleyize_top`), specializing the elementary
  embedding characterization to `⊤`
  (`PaperLib.FirstOrder.Language.aElementary_top_iff_exists_morleyElementaryEmbedding`).
- **Non-isolation over complete canonical theories**: For any nonempty `M`, no obstruction type in
  `morleyTypes A` is isolated over the complete first-order theory of `morleyExpansion A M`
  (`PaperLib.FirstOrder.Language.not_exists_isolates_morleyTypes_completeTheory`), yielding
  countable `A`-equivalent models in any universe via `Theory.exists_countable_model_omitting`
  (`PaperLib.FirstOrder.Language.exists_countable_model_completeTheory_morleyExpansion_omitting`,
  `PaperLib.FirstOrder.Language.exists_countable_aEquivalent_model`).

All results are proved under standard Lean axioms.

## Main definitions

Inside `PaperLib.FirstOrder.Language`:

- `Fragment.FormationClosed.morleyElementaryEmbedding`: canonical finitary `ElementaryEmbedding`
  lift of an `A`-elementary `L`-embedding over a formation-closed fragment `A`.
- `AElementary.morleyElementaryEmbedding`: specialization of the canonical elementary lift to
  `⊤ : Fragment L`.

## Main results

Inside `PaperLib.FirstOrder.Language`:

- `aElementary_embeddingReduct_of_morleyEmbedding`,
  `eq_morleyExpansion_reduct_of_elementaryEmbedding`,
  `aElementary_embeddingReduct_of_elementaryEmbedding`,
  `aElementary_reduct_of_elementarySubstructure`: rigidity of canonical Morley expansions and
  `A`-elementarity of reducts under finitary elementary embeddings and substructures.
- `Fragment.FormationClosed.aElementary_iff_exists_morleyElementaryEmbedding`,
  `Fragment.FormationClosed.existsUnique_morleyElementaryEmbedding`: characterization and
  uniqueness of finitary elementary lifts over formation-closed fragments.
- `realize_morleyRel_unMorleyize_top`, `realize_morleyAtom_unMorleyize_top`,
  `aElementary_top_iff_exists_morleyElementaryEmbedding`,
  `existsUnique_morleyElementaryEmbedding_of_aElementary_top`: full-fragment atomic reduction and
  characterization of `L_{ω₁ω}`-elementary embeddings.
- `not_exists_isolates_morleyTypes_completeTheory`,
  `exists_countable_model_completeTheory_morleyExpansion_omitting`,
  `exists_countable_aEquivalent_model`: non-isolation of Morley obstruction types over complete
  canonical theories and existence of countable `A`-equivalent models in arbitrary universes.

## References

* D. Marker, *Lectures on Infinitary Model Theory*, Cambridge University Press, 2016,
  Chapters 1 & 4.
* H. J. Keisler, *Model Theory for Infinitary Logic*, North-Holland, 1971.
* M. Morley, *Omitting classes of elements*, in *The Theory of Models*, North-Holland, 1965,
  265–273.
* [W. Hodges, *A Shorter Model Theory*][Hodges97] (1997), Cambridge University Press,
  ISBN 0521587131.
* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler] (2012), Lecture Notes in
  Logic, Cambridge University Press, doi:10.1017/CBO9781139015417.

## Tags

model theory, infinitary logic, Morleyization, elementary embeddings, omitting types
-/

public section

universe u v w w'

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

/-! ### Embeddings and elementary embeddings into `morleyExpansion` -/

section ElementaryIntoMorleyExpansion

variable {L : Language.{u, v}} {A : Fragment L} {M : Type w} [L.Structure M] {N : Type w'}

/-- Every quantifier-free `(morleyize L A)`-embedding between canonical Morley expansions
`morleyExpansion A N` and `morleyExpansion A M` restricts along `lhomMorleyize A` to an
`A`-elementary `L`-embedding `N ↪[L] M`. -/
theorem aElementary_embeddingReduct_of_morleyEmbedding [L.Structure N]
    (g : @Embedding (morleyize L A) N M
      (morleyExpansion (L := L) A N) (morleyExpansion (L := L) A M)) :
    AElementary A
      (@LHom.embeddingReduct L (morleyize L A) (lhomMorleyize (L := L) A) M N _
        (morleyExpansion (L := L) A M) isExpansionOn_morleyExpansion _
        (morleyExpansion (L := L) A N) isExpansionOn_morleyExpansion g) := by
  let := morleyExpansion (L := L) A N
  let := morleyExpansion (L := L) A M
  exact (exists_morleyEmbedding_iff_aElementary A
    (LHom.embeddingReduct (lhomMorleyize (L := L) A) g)).1
    ⟨g, (LHom.coe_embeddingReduct _ g).symm⟩

/-- Any `(morleyize L A)`-structure `S` admitting a finitary first-order `ElementaryEmbedding` into
`morleyExpansion A M` models `morleyTheory A`. -/
theorem model_morleyTheory_of_elementaryEmbedding [S : (morleyize L A).Structure N]
    (g : @ElementaryEmbedding (morleyize L A) N M S (morleyExpansion (L := L) A M)) :
    @Theory.Model (morleyize L A) N S (morleyTheory A) := by
  let := morleyExpansion (L := L) A M
  exact (g.theory_model_iff (morleyTheory A)).2 (morleyTheory_model A)

/-- If `M` models an `L_{ω₁ω}` theory `T` in `A`, any `(morleyize L A)`-structure `S` admitting
a finitary `ElementaryEmbedding` into `morleyExpansion A M` models `morleyTheoryOf A T hT`. -/
theorem model_morleyTheoryOf_of_elementaryEmbedding {T : L.Theoryω}
    (hT : ∀ φ ∈ T, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) (hM : T.Model M)
    [S : (morleyize L A).Structure N]
    (g : @ElementaryEmbedding (morleyize L A) N M S (morleyExpansion (L := L) A M)) :
    @Theory.Model (morleyize L A) N S (morleyTheoryOf A T hT) := by
  let := morleyExpansion (L := L) A M
  exact (g.theory_model_iff (morleyTheoryOf A T hT)).2
    ((morleyExpansion_model_morleyTheoryOf_iff hT).2 hM)

/-- Any `(morleyize L A)`-structure `S` admitting a finitary first-order `ElementaryEmbedding` into
`morleyExpansion A M` omits `BoundedFormula.toOmega '' p.2` for every `p ∈ morleyTypes A`. -/
theorem omitsType_morleyTypes_of_elementaryEmbedding [S : (morleyize L A).Structure N]
    (g : @ElementaryEmbedding (morleyize L A) N M S (morleyExpansion (L := L) A M))
    {p : Σ n, Set ((morleyize L A).BoundedFormula Empty n)} (hp : p ∈ morleyTypes A) :
    @OmitsType (morleyize L A) N S p.1 (BoundedFormula.toOmega '' p.2) := by
  let := morleyExpansion (L := L) A M
  exact OmitsType.of_aElementary g.aElementary_firstOrder
    (fun _ ⟨ψ, _, hψ⟩ ↦ hψ ▸ Fragment.toOmega_mem_firstOrder ψ)
    (morleyExpansion_omitsType_of_mem_morleyTypes A hp)

/-- If `S` expands an `L`-structure on `N` and admits a finitary `ElementaryEmbedding` into
`morleyExpansion A M`, then `S` equals `morleyExpansion A N`. -/
theorem eq_morleyExpansion_of_elementaryEmbedding [Language.Structure L N]
    [S : Language.Structure (morleyize L A) N]
    [@LHom.IsExpansionOn L (morleyize L A) (lhomMorleyize (L := L) A) N _ S]
    (g : @ElementaryEmbedding (morleyize L A) N M S (morleyExpansion (L := L) A M)) :
    S = morleyExpansion (L := L) A N :=
  (model_morleyTheory_and_omitsType_iff_eq_morleyExpansion A).1
    ⟨model_morleyTheory_of_elementaryEmbedding g,
      fun _ hp ↦ omitsType_morleyTypes_of_elementaryEmbedding g hp⟩

/-- If `S` expands an `L`-structure on `N` and `g` is a finitary `ElementaryEmbedding` from `(N, S)`
into `morleyExpansion A M`, then the restricted `L`-embedding of `g` is `A`-elementary. -/
theorem aElementary_embeddingReduct_of_elementaryEmbedding [Language.Structure L N]
    [S : Language.Structure (morleyize L A) N]
    [hS : @LHom.IsExpansionOn L (morleyize L A) (lhomMorleyize (L := L) A) N _ S]
    (g : @ElementaryEmbedding (morleyize L A) N M S (morleyExpansion (L := L) A M)) :
    AElementary A
      (@LHom.embeddingReduct L (morleyize L A) (lhomMorleyize (L := L) A) M N _
        (morleyExpansion (L := L) A M) isExpansionOn_morleyExpansion _ S hS
        (@ElementaryEmbedding.toEmbedding (morleyize L A) N M S
          (morleyExpansion (L := L) A M) g)) := by
  let := morleyExpansion (L := L) A M
  have hSeq : S = morleyExpansion (L := L) A N := eq_morleyExpansion_of_elementaryEmbedding g
  rw [aElementary_iff]
  intro n φ hφ a
  have hrel := g.map_rel (morleyRel φ hφ) a
  subst hSeq
  simpa only [morleyExpansion_relMap_morleyRel, LHom.coe_embeddingReduct,
    ElementaryEmbedding.coe_toEmbedding] using hrel

/-- **Rigidity of canonical expansions under first-order elementary embeddings.** Any
`(morleyize L A)`-structure `S` on `N` admitting a finitary `ElementaryEmbedding` into
`morleyExpansion A M` coincides literally with the canonical Morley expansion of its `L`-reduct. -/
theorem eq_morleyExpansion_reduct_of_elementaryEmbedding [S : (morleyize L A).Structure N]
    (g : @ElementaryEmbedding (morleyize L A) N M S (morleyExpansion (L := L) A M)) :
    S = @morleyExpansion L A N
      (@LHom.reduct L (morleyize L A) (lhomMorleyize (L := L) A) N S) := by
  let : L.Structure N := (lhomMorleyize (L := L) A).reduct N
  exact eq_morleyExpansion_of_elementaryEmbedding g

/-- **Canonical expansion and `A`-elementary restriction for first-order elementary embeddings.**
For any `(morleyize L A)`-structure `S` on `N` and any finitary `ElementaryEmbedding` `g` from
`(N, S)` into `morleyExpansion A M`, `S` equals the canonical expansion of its `L`-reduct and `g`
restricts to an `L`-embedding `g_L` with the same underlying function satisfying
`AElementary A g_L`. -/
theorem exists_aElementary_reduct_of_elementaryEmbedding [S : (morleyize L A).Structure N]
    (g : @ElementaryEmbedding (morleyize L A) N M S (morleyExpansion (L := L) A M)) :
    S = @morleyExpansion L A N
      (@LHom.reduct L (morleyize L A) (lhomMorleyize (L := L) A) N S) ∧
      ∃ g_L : @Embedding L N M
        (@LHom.reduct L (morleyize L A) (lhomMorleyize (L := L) A) N S) _,
        ⇑g_L = @ElementaryEmbedding.toFun (morleyize L A) N M S
          (morleyExpansion (L := L) A M) g ∧
        @AElementary L M N _
          (@LHom.reduct L (morleyize L A) (lhomMorleyize (L := L) A) N S) A g_L := by
  let R : L.Structure N := (lhomMorleyize (L := L) A).reduct N
  let : L.Structure N := R
  let := morleyExpansion (L := L) A M
  refine ⟨eq_morleyExpansion_reduct_of_elementaryEmbedding g,
    LHom.embeddingReduct (lhomMorleyize (L := L) A) g.toEmbedding,
    LHom.coe_embeddingReduct _ g.toEmbedding,
    aElementary_embeddingReduct_of_elementaryEmbedding g⟩

/-- **Reducts of finitary elementary substructures are `A`-elementary.** For every finitary
`ElementarySubstructure` `E` of `morleyExpansion A M`, its `L`-reduct substructure in `M` has an
`A`-elementary subtype inclusion. -/
theorem aElementary_reduct_of_elementarySubstructure (A : Fragment L)
    (E : @ElementarySubstructure (morleyize L A) M (morleyExpansion (L := L) A M)) :
    AElementary A
      ((@LHom.substructureReduct L M _ (morleyize L A) (morleyExpansion (L := L) A M)
        (lhomMorleyize (L := L) A) isExpansionOn_morleyExpansion
        (@ElementarySubstructure.toSubstructure (morleyize L A) M
          (morleyExpansion (L := L) A M) E)).subtype) := by
  let := morleyExpansion (L := L) A M
  let E_L : L.Substructure M := (lhomMorleyize (L := L) A).substructureReduct E.toSubstructure
  have he : @LHom.IsExpansionOn L (morleyize L A) (lhomMorleyize (L := L) A) E
      E_L.inducedStructure E.inducedStructure :=
    @LHom.IsExpansionOn.mk L (morleyize L A) (lhomMorleyize (L := L) A) E
      E_L.inducedStructure E.inducedStructure
      (fun f x ↦ Subtype.ext ((lhomMorleyize (L := L) A).map_onFunction f fun i ↦ (x i : M)))
      (fun R x ↦ (lhomMorleyize (L := L) A).map_onRelation R fun i ↦ (x i : M))
  have hsub : E_L.subtype =
      @LHom.embeddingReduct L (morleyize L A) (lhomMorleyize (L := L) A) M E _
        (morleyExpansion (L := L) A M) isExpansionOn_morleyExpansion
        E_L.inducedStructure E.inducedStructure he E.subtype.toEmbedding := by
    ext x
    exact (@LHom.embeddingReduct_apply L (morleyize L A) (lhomMorleyize (L := L) A) M E _
      (morleyExpansion (L := L) A M) isExpansionOn_morleyExpansion
      E_L.inducedStructure E.inducedStructure he E.subtype.toEmbedding x).symm
  rw [hsub]
  exact @aElementary_embeddingReduct_of_elementaryEmbedding L A M _ E
    E_L.inducedStructure E.inducedStructure he E.subtype

end ElementaryIntoMorleyExpansion

/-! ### Formation-closed converse and full-fragment atomic reduction -/

section FormationClosedAndTopFragment

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Structural translation of a finitary bounded `(morleyize L A)`-formula into `L_{ω₁ω}` using
only formation-closed operations (existentially quantifying term values at Morley atoms). -/
private def unMorleyizeFin {A : Fragment L} :
    ∀ {n : ℕ}, (morleyize L A).BoundedFormula Empty n → L.BoundedFormulaω Empty n
  | _, .falsum => ⊥
  | _, .equal t₁ t₂ => BoundedFormulaInf.equal t₁.unMorleyize t₂.unMorleyize
  | _, .rel (Sum.inl R) ts => BoundedFormulaInf.rel R fun i ↦ (ts i).unMorleyize
  | n, .rel (Sum.inr ⟨φ, _⟩) ts =>
      BoundedFormulaInf.exsLast
        ((((List.finRange _).map fun j ↦
            BoundedFormulaInf.equal (Term.var (Sum.inr (Fin.natAdd n j)))
              ((ts j).unMorleyize.relabel (Sum.map id (Fin.castAdd _)))).foldr (· ⊓ ·) ⊤) ⊓
          φ.mapBound (Fin.natAdd n))
  | _, .imp χ₁ χ₂ => (unMorleyizeFin χ₁).imp (unMorleyizeFin χ₂)
  | _, .all χ => (unMorleyizeFin χ).all

private theorem unMorleyizeFin_mem {A : Fragment L} (hA : A.FormationClosed) :
    ∀ {n : ℕ} (χ : (morleyize L A).BoundedFormula Empty n),
      (⟨n, unMorleyizeFin χ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A
  | n, .falsum => hA.bot_mem n
  | _, .equal _ _ => hA.atomic_mem (.equal _ _)
  | _, .rel (Sum.inl _) _ => hA.atomic_mem (.rel _ _)
  | _, .rel (Sum.inr ⟨_, hφ⟩) _ => by
      refine hA.exsLast_mem (hA.inf_mem (hA.foldr_inf_mem _ ?_) (hA.mapBound_mem _ hφ))
      intro ψ hψ
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hψ
      exact hA.atomic_mem (.equal _ _)
  | _, .imp χ₁ χ₂ => hA.imp_mem (unMorleyizeFin_mem hA χ₁) (unMorleyizeFin_mem hA χ₂)
  | _, .all χ => hA.all_mem (unMorleyizeFin_mem hA χ)

private theorem realize_unMorleyizeFin {A : Fragment L} {P : Type*} [L.Structure P] :
    ∀ {n : ℕ} (χ : (morleyize L A).BoundedFormula Empty n) (c : Fin n → P),
      @BoundedFormula.Realize (morleyize L A) P (morleyExpansion (L := L) A P)
        Empty n χ Empty.elim c ↔
        (unMorleyizeFin χ).Realize Empty.elim c
  | _, .falsum, _ => by
      let := morleyExpansion (L := L) A P
      simp only [BoundedFormula.Realize, unMorleyizeFin, BoundedFormulaInf.realize_bot]
  | _, .equal t₁ t₂, c => by
      let := morleyExpansion (L := L) A P
      simp only [BoundedFormula.Realize, unMorleyizeFin, BoundedFormulaInf.realize_equal,
        Term.realize_unMorleyize]
  | _, .rel (Sum.inl R) ts, c => by
      let := morleyExpansion (L := L) A P
      simp only [BoundedFormula.Realize, morleyExpansion_relMap_inl, unMorleyizeFin,
        BoundedFormulaInf.realize_rel, Term.realize_unMorleyize]
  | n, .rel (Sum.inr ⟨φ, hφ⟩) ts, c => by
      let := morleyExpansion (L := L) A P
      have hsub {k : ℕ} (z : Fin k → P) :
          Sum.elim Empty.elim (Fin.append c z) ∘ Sum.map id (Fin.castAdd k) =
            Sum.elim Empty.elim c := by
        ext x
        rcases x with e | i
        · exact Empty.elim e
        · exact Fin.append_left c z i
      have hright {k : ℕ} (z : Fin k → P) : Fin.append c z ∘ Fin.natAdd n = z :=
        funext (Fin.append_right c z)
      simp only [BoundedFormula.Realize, morleyExpansion_relMap_morleyRel,
        ← Term.realize_unMorleyize, unMorleyizeFin, BoundedFormulaInf.realize_exsLast,
        BoundedFormulaInf.realize_inf, BoundedFormulaInf.realize_foldr_inf, List.forall_mem_map,
        List.mem_finRange, forall_const, BoundedFormulaInf.realize_equal, Term.realize_var,
        Sum.elim_inr, Fin.append_right, Term.realize_relabel, BoundedFormulaInf.realize_mapBound]
      refine ⟨fun h ↦ ⟨fun j ↦ (ts j).unMorleyize.realize (Sum.elim Empty.elim c),
        fun j ↦ by rw [hsub], by rwa [hright]⟩, ?_⟩
      rintro ⟨z, hz, hφz⟩
      have hzeq : z = fun j ↦ (ts j).unMorleyize.realize (Sum.elim Empty.elim c) := by
        ext j
        exact (hz j).trans (by rw [hsub])
      exact hzeq ▸ (hright z ▸ hφz)
  | _, .imp χ₁ χ₂, c => by
      let := morleyExpansion (L := L) A P
      simp only [BoundedFormula.realize_imp, unMorleyizeFin, BoundedFormulaInf.realize_imp,
        realize_unMorleyizeFin χ₁, realize_unMorleyizeFin χ₂]
  | _, .all χ, c => by
      let := morleyExpansion (L := L) A P
      simp only [BoundedFormula.realize_all, unMorleyizeFin, BoundedFormulaInf.realize_all,
        realize_unMorleyizeFin χ]

/-- Lifts an `A`-elementary `L`-embedding `f : N ↪[L] M` over a formation-closed fragment `A` to a
finitary first-order `ElementaryEmbedding` between `morleyExpansion A N` and
`morleyExpansion A M`. -/
def Fragment.FormationClosed.morleyElementaryEmbedding {A : Fragment L}
    (hA : A.FormationClosed) {f : N ↪[L] M} (hf : AElementary A f) :
    @ElementaryEmbedding (morleyize L A) N M
      (morleyExpansion (L := L) A N)
      (morleyExpansion (L := L) A M) :=
  let := morleyExpansion (L := L) A N
  let := morleyExpansion (L := L) A M
  { toFun := f
    map_formula' := fun _ φ x ↦ by
      rw [← Formula.realize_relabel_sumInr (v := Empty.elim),
        ← Formula.realize_relabel_sumInr (v := Empty.elim),
        realize_unMorleyizeFin, realize_unMorleyizeFin]
      exact hf.realize_iff (unMorleyizeFin_mem hA _) x }

/-- Unfolding lemma for the underlying function field of
`Fragment.FormationClosed.morleyElementaryEmbedding`. -/
theorem Fragment.FormationClosed.morleyElementaryEmbedding_def {A : Fragment L}
    (hA : A.FormationClosed) {f : N ↪[L] M} (hf : AElementary A f) :
    @ElementaryEmbedding.toFun (morleyize L A) N M
      (morleyExpansion (L := L) A N) (morleyExpansion (L := L) A M)
      (Fragment.FormationClosed.morleyElementaryEmbedding hA hf) = ⇑f := by rfl

/-- Coercing `Fragment.FormationClosed.morleyElementaryEmbedding hA hf` to a function yields
`⇑f`. -/
@[simp, grind =]
theorem Fragment.FormationClosed.coe_morleyElementaryEmbedding {A : Fragment L}
    (hA : A.FormationClosed) {f : N ↪[L] M} (hf : AElementary A f) :
    @DFunLike.coe _ N (fun _ ↦ M)
      (@ElementaryEmbedding.instFunLike (morleyize L A) N M
        (morleyExpansion (L := L) A N) (morleyExpansion (L := L) A M))
      (Fragment.FormationClosed.morleyElementaryEmbedding hA hf) = ⇑f := by rfl

/-- Evaluating `Fragment.FormationClosed.morleyElementaryEmbedding hA hf` at `x : N` returns
`f x`. -/
@[simp, grind =]
theorem Fragment.FormationClosed.morleyElementaryEmbedding_apply {A : Fragment L}
    (hA : A.FormationClosed) {f : N ↪[L] M} (hf : AElementary A f) (x : N) :
    @DFunLike.coe _ N (fun _ ↦ M)
      (@ElementaryEmbedding.instFunLike (morleyize L A) N M
        (morleyExpansion (L := L) A N) (morleyExpansion (L := L) A M))
      (Fragment.FormationClosed.morleyElementaryEmbedding hA hf) x = f x := by rfl

/-- `Fragment.FormationClosed.morleyElementaryEmbedding` sends `AElementary.refl A` to
`ElementaryEmbedding.refl`. -/
@[simp]
theorem Fragment.FormationClosed.morleyElementaryEmbedding_refl {A : Fragment L}
    (hA : A.FormationClosed) :
    Fragment.FormationClosed.morleyElementaryEmbedding hA (AElementary.refl A (M := M)) =
      @ElementaryEmbedding.refl (morleyize L A) M (morleyExpansion (L := L) A M) := by rfl

/-- `Fragment.FormationClosed.morleyElementaryEmbedding` preserves composition of `A`-elementary
embeddings. -/
@[simp]
theorem Fragment.FormationClosed.morleyElementaryEmbedding_comp {A : Fragment L}
    (hA : A.FormationClosed) {P : Type*} [L.Structure P]
    {f : N ↪[L] M} {g : P ↪[L] N} (hf : AElementary A f) (hg : AElementary A g) :
    Fragment.FormationClosed.morleyElementaryEmbedding hA (hf.comp hg) =
      @ElementaryEmbedding.comp (morleyize L A) P N M
        (morleyExpansion (L := L) A P)
        (morleyExpansion (L := L) A N)
        (morleyExpansion (L := L) A M)
        (Fragment.FormationClosed.morleyElementaryEmbedding hA hf)
        (Fragment.FormationClosed.morleyElementaryEmbedding hA hg) := by rfl

/-- **Characterization of `A`-elementary embeddings for formation-closed fragments.** When `A` is
formation-closed, an `L`-embedding `f : N ↪[L] M` is `A`-elementary if and only if `f` lifts to a
finitary first-order `ElementaryEmbedding` between `morleyExpansion A N` and `morleyExpansion A M`
with the same underlying map. -/
theorem Fragment.FormationClosed.aElementary_iff_exists_morleyElementaryEmbedding
    {A : Fragment L} (hA : A.FormationClosed) (f : N ↪[L] M) :
    AElementary A f ↔
      ∃ g : @ElementaryEmbedding (morleyize L A) N M
        (morleyExpansion (L := L) A N)
        (morleyExpansion (L := L) A M),
        @DFunLike.coe _ N (fun _ ↦ M)
          (@ElementaryEmbedding.instFunLike (morleyize L A) N M
            (morleyExpansion (L := L) A N)
            (morleyExpansion (L := L) A M)) g = ⇑f := by
  let := morleyExpansion (L := L) A N
  let := morleyExpansion (L := L) A M
  refine ⟨fun hf ↦ ⟨Fragment.FormationClosed.morleyElementaryEmbedding hA hf, rfl⟩, ?_⟩
  rintro ⟨g, hg⟩
  have hf : LHom.embeddingReduct (lhomMorleyize (L := L) A) g.toEmbedding = f := by
    ext x
    rw [LHom.embeddingReduct_apply, ElementaryEmbedding.coe_toEmbedding]
    exact congrFun hg x
  rw [← hf]
  exact aElementary_embeddingReduct_of_morleyEmbedding g.toEmbedding

/-- Over a formation-closed fragment `A`, the lifting finitary `ElementaryEmbedding` of an
`A`-elementary `L`-embedding `f : N ↪[L] M` between canonical Morley expansions is unique. -/
theorem Fragment.FormationClosed.existsUnique_morleyElementaryEmbedding
    {A : Fragment L} (hA : A.FormationClosed) {f : N ↪[L] M} (hf : AElementary A f) :
    ∃! g : @ElementaryEmbedding (morleyize L A) N M
      (morleyExpansion (L := L) A N)
      (morleyExpansion (L := L) A M),
      @DFunLike.coe _ N (fun _ ↦ M)
        (@ElementaryEmbedding.instFunLike (morleyize L A) N M
          (morleyExpansion (L := L) A N)
          (morleyExpansion (L := L) A M)) g = ⇑f := by
  let := morleyExpansion (L := L) A N
  let := morleyExpansion (L := L) A M
  refine ⟨Fragment.FormationClosed.morleyElementaryEmbedding hA hf, rfl, fun g hg ↦ ?_⟩
  ext x; exact congrFun hg x

/-- **Full-fragment infinitary atomic reduction.** In `morleyExpansion (⊤ : Fragment L) M`, every
`L_{ω₁ω}` bounded formula `χ` of `morleyize L (⊤ : Fragment L)` without free variables is
equivalent at every tuple `a : Fin n → M` to the single atomic formula
`BoundedFormulaInf.rel (morleyRel χ.unMorleyize (Fragment.mem_top _)) (fun i ↦ Term.var (.inr i))`.
-/
theorem realize_morleyRel_unMorleyize_top {n : ℕ}
    (χ : (morleyize L (⊤ : Fragment L)).BoundedFormulaω Empty n) (a : Fin n → M) :
    @BoundedFormulaInf.Realize (morleyize L (⊤ : Fragment L)) ℕ Empty M
      (morleyExpansion (L := L) (⊤ : Fragment L) M) n χ Empty.elim a ↔
      @BoundedFormulaInf.Realize (morleyize L (⊤ : Fragment L)) ℕ Empty M
        (morleyExpansion (L := L) (⊤ : Fragment L) M) n
        (BoundedFormulaInf.rel (morleyRel χ.unMorleyize (Fragment.mem_top _))
          fun i ↦ Term.var (Sum.inr i))
        Empty.elim a := by
  let := morleyExpansion (L := L) (⊤ : Fragment L) M
  rw [← BoundedFormulaInf.realize_unMorleyize, BoundedFormulaInf.realize_rel,
    morleyExpansion_relMap_morleyRel]
  simp only [Term.realize_var, Sum.elim_inr]

/-- **Full-fragment finitary atomic reduction.** In `morleyExpansion (⊤ : Fragment L) M`, every
finitary bounded formula `ψ` of `morleyize L (⊤ : Fragment L)` without free variables is equivalent
at every tuple `a : Fin n → M` to `morleyAtom ⊤ ψ.toOmega.unMorleyize (Fragment.mem_top _)`. -/
theorem realize_morleyAtom_unMorleyize_top {n : ℕ}
    (ψ : (morleyize L (⊤ : Fragment L)).BoundedFormula Empty n) (a : Fin n → M) :
    @BoundedFormula.Realize (morleyize L (⊤ : Fragment L)) M
      (morleyExpansion (L := L) (⊤ : Fragment L) M) Empty n ψ Empty.elim a ↔
      @BoundedFormula.Realize (morleyize L (⊤ : Fragment L)) M
        (morleyExpansion (L := L) (⊤ : Fragment L) M) Empty n
        (morleyAtom (⊤ : Fragment L) ψ.toOmega.unMorleyize (Fragment.mem_top _))
        Empty.elim a := by
  let := morleyExpansion (L := L) (⊤ : Fragment L) M
  rw [← BoundedFormula.realize_toInf (ι := ℕ), realize_morleyRel_unMorleyize_top,
    BoundedFormulaInf.realize_rel, realize_morleyAtom]
  simp only [Term.realize_var, Sum.elim_inr]

/-- In `morleyExpansion (⊤ : Fragment L) M`, realization of any formula
`φ : (morleyize L ⊤).Formula (Fin n)` at `x` agrees with
`(BoundedFormula.relabel Sum.inr φ).toOmega.unMorleyize`. -/
theorem realize_formula_morleyExpansion_top_iff {n : ℕ}
    (φ : (morleyize L (⊤ : Fragment L)).Formula (Fin n)) (x : Fin n → M) :
    @Formula.Realize (morleyize L (⊤ : Fragment L)) M
      (morleyExpansion (L := L) (⊤ : Fragment L) M) (Fin n) φ x ↔
      (BoundedFormula.relabel Sum.inr φ).toOmega.unMorleyize.Realize Empty.elim x := by
  let := morleyExpansion (L := L) (⊤ : Fragment L) M
  rw [← Formula.realize_relabel_sumInr, ← BoundedFormula.realize_toInf (ι := ℕ),
    ← BoundedFormulaInf.realize_unMorleyize]

/-- Lifts a `⊤`-elementary `L`-embedding `f : N ↪[L] M` to a finitary first-order
`ElementaryEmbedding` between `morleyExpansion ⊤ N` and `morleyExpansion ⊤ M`. -/
def AElementary.morleyElementaryEmbedding {f : N ↪[L] M} (h : AElementary (⊤ : Fragment L) f) :
    @ElementaryEmbedding (morleyize L (⊤ : Fragment L)) N M
      (morleyExpansion (L := L) (⊤ : Fragment L) N)
      (morleyExpansion (L := L) (⊤ : Fragment L) M) :=
  Fragment.FormationClosed.morleyElementaryEmbedding Fragment.formationClosed_top h

/-- Unfolding lemma for the underlying function field of `AElementary.morleyElementaryEmbedding`. -/
theorem AElementary.morleyElementaryEmbedding_def {f : N ↪[L] M}
    (h : AElementary (⊤ : Fragment L) f) :
    @ElementaryEmbedding.toFun (morleyize L (⊤ : Fragment L)) N M
      (morleyExpansion (L := L) (⊤ : Fragment L) N)
      (morleyExpansion (L := L) (⊤ : Fragment L) M)
      (AElementary.morleyElementaryEmbedding h) = ⇑f := by rfl

/-- Coercing `AElementary.morleyElementaryEmbedding h` to a function yields `⇑f`. -/
@[simp, grind =]
theorem AElementary.coe_morleyElementaryEmbedding {f : N ↪[L] M}
    (h : AElementary (⊤ : Fragment L) f) :
    @DFunLike.coe _ N (fun _ ↦ M)
      (@ElementaryEmbedding.instFunLike (morleyize L (⊤ : Fragment L)) N M
        (morleyExpansion (L := L) (⊤ : Fragment L) N)
        (morleyExpansion (L := L) (⊤ : Fragment L) M))
      (AElementary.morleyElementaryEmbedding h) = ⇑f := by rfl

/-- Evaluating `AElementary.morleyElementaryEmbedding h` at `x : N` returns `f x`. -/
@[simp, grind =]
theorem AElementary.morleyElementaryEmbedding_apply {f : N ↪[L] M}
    (h : AElementary (⊤ : Fragment L) f) (x : N) :
    @DFunLike.coe _ N (fun _ ↦ M)
      (@ElementaryEmbedding.instFunLike (morleyize L (⊤ : Fragment L)) N M
        (morleyExpansion (L := L) (⊤ : Fragment L) N)
        (morleyExpansion (L := L) (⊤ : Fragment L) M))
      (AElementary.morleyElementaryEmbedding h) x = f x := by rfl

/-- `AElementary.morleyElementaryEmbedding` sends `AElementary.refl ⊤` to
`ElementaryEmbedding.refl`. -/
@[simp]
theorem AElementary.morleyElementaryEmbedding_refl :
    AElementary.morleyElementaryEmbedding (AElementary.refl (⊤ : Fragment L) (M := M)) =
      @ElementaryEmbedding.refl (morleyize L (⊤ : Fragment L)) M
        (morleyExpansion (L := L) (⊤ : Fragment L) M) := by rfl

/-- `AElementary.morleyElementaryEmbedding` preserves composition of `⊤`-elementary embeddings. -/
@[simp]
theorem AElementary.morleyElementaryEmbedding_comp {P : Type*} [L.Structure P]
    {f : N ↪[L] M} {g : P ↪[L] N}
    (hf : AElementary (⊤ : Fragment L) f) (hg : AElementary (⊤ : Fragment L) g) :
    AElementary.morleyElementaryEmbedding (hf.comp hg) =
      @ElementaryEmbedding.comp (morleyize L (⊤ : Fragment L)) P N M
        (morleyExpansion (L := L) (⊤ : Fragment L) P)
        (morleyExpansion (L := L) (⊤ : Fragment L) N)
        (morleyExpansion (L := L) (⊤ : Fragment L) M)
        (AElementary.morleyElementaryEmbedding hf)
        (AElementary.morleyElementaryEmbedding hg) := by rfl

/-- **Characterization of `L_{ω₁ω}`-elementary embeddings via canonical Morleyizations.** An
`L`-embedding `f : N ↪[L] M` satisfies `AElementary ⊤ f` iff `f` lifts to a finitary first-order
`ElementaryEmbedding` between `morleyExpansion ⊤ N` and `morleyExpansion ⊤ M` with the same
underlying map. -/
theorem aElementary_top_iff_exists_morleyElementaryEmbedding (f : N ↪[L] M) :
    AElementary (⊤ : Fragment L) f ↔
      ∃ g : @ElementaryEmbedding (morleyize L (⊤ : Fragment L)) N M
        (morleyExpansion (L := L) (⊤ : Fragment L) N)
        (morleyExpansion (L := L) (⊤ : Fragment L) M),
        @DFunLike.coe _ N (fun _ ↦ M)
          (@ElementaryEmbedding.instFunLike (morleyize L (⊤ : Fragment L)) N M
            (morleyExpansion (L := L) (⊤ : Fragment L) N)
            (morleyExpansion (L := L) (⊤ : Fragment L) M)) g = ⇑f :=
  Fragment.FormationClosed.aElementary_iff_exists_morleyElementaryEmbedding
    Fragment.formationClosed_top f

/-- When `AElementary ⊤ f` holds, the lifting finitary `ElementaryEmbedding` between
`morleyExpansion ⊤ N` and `morleyExpansion ⊤ M` is unique. -/
theorem existsUnique_morleyElementaryEmbedding_of_aElementary_top {f : N ↪[L] M}
    (h : AElementary (⊤ : Fragment L) f) :
    ∃! g : @ElementaryEmbedding (morleyize L (⊤ : Fragment L)) N M
      (morleyExpansion (L := L) (⊤ : Fragment L) N)
      (morleyExpansion (L := L) (⊤ : Fragment L) M),
      @DFunLike.coe _ N (fun _ ↦ M)
        (@ElementaryEmbedding.instFunLike (morleyize L (⊤ : Fragment L)) N M
          (morleyExpansion (L := L) (⊤ : Fragment L) N)
          (morleyExpansion (L := L) (⊤ : Fragment L) M)) g = ⇑f :=
  Fragment.FormationClosed.existsUnique_morleyElementaryEmbedding
    Fragment.formationClosed_top h

end FormationClosedAndTopFragment

/-! ### Non-isolation of Morley obstruction types over complete canonical theories -/

section NonIsolation

variable {L : Language.{u, v}} (A : Fragment L) {M : Type w} [L.Structure M]

/-- The structural Morley theory `morleyTheory A` is contained in the complete first-order theory
of `morleyExpansion A M`. -/
theorem morleyTheory_subset_completeTheory_morleyExpansion :
    morleyTheory A ⊆ @completeTheory (morleyize L A) M (morleyExpansion (L := L) A M) := by
  let := morleyExpansion (L := L) A M
  exact Theory.model_iff_subset_completeTheory.1 (morleyTheory_model A)

variable {A} in
/-- Whenever `M` models `T : L.Theoryω` in `A`, `morleyTheoryOf A T hT` is contained in the
complete first-order theory of `morleyExpansion A M`. -/
theorem morleyTheoryOf_subset_completeTheory_morleyExpansion {T : L.Theoryω}
    (hT : ∀ φ ∈ T, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) (hM : T.Model M) :
    morleyTheoryOf A T hT ⊆ @completeTheory (morleyize L A) M (morleyExpansion (L := L) A M) := by
  let := morleyExpansion (L := L) A M
  exact Theory.model_iff_subset_completeTheory.1
    ((morleyExpansion_model_morleyTheoryOf_iff hT).2 hM)

/-- For any nonempty `M`, the complete first-order theory of `morleyExpansion A M` is
satisfiable. -/
theorem isSatisfiable_completeTheory_morleyExpansion [Nonempty M] :
    (@completeTheory (morleyize L A) M (morleyExpansion (L := L) A M)).IsSatisfiable := by
  let := morleyExpansion (L := L) A M
  exact completeTheory.isSatisfiable (morleyize L A) M

/-- For any nonempty `M`, the complete first-order theory of `morleyExpansion A M` is complete. -/
theorem isComplete_completeTheory_morleyExpansion [Nonempty M] :
    (@completeTheory (morleyize L A) M (morleyExpansion (L := L) A M)).IsComplete := by
  let := morleyExpansion (L := L) A M
  exact completeTheory.isComplete (morleyize L A) M

variable {A} in
/-- **Non-isolation of Morley obstruction types over complete canonical theories.** For any
nonempty `L`-structure `M` and every `p ∈ morleyTypes A`, no finitary formula `θ` of
`morleyize L A` isolates `p.2` modulo the complete first-order theory of `morleyExpansion A M`. -/
theorem not_exists_isolates_morleyTypes_completeTheory [Nonempty M]
    {p : Σ n, Set ((morleyize L A).BoundedFormula Empty n)} (hp : p ∈ morleyTypes A) :
    ¬ ∃ θ : (morleyize L A).BoundedFormula Empty p.1,
      (insert θ.exs
        (@completeTheory (morleyize L A) M (morleyExpansion (L := L) A M))).IsSatisfiable ∧
      ∀ ψ ∈ p.2,
        (@completeTheory (morleyize L A) M (morleyExpansion (L := L) A M)) ⊨ᵇ
          (θ.imp ψ).alls := by
  let := morleyExpansion (L := L) A M
  set T_M : (morleyize L A).Theory := (morleyize L A).completeTheory M
  rintro ⟨θ, hsat, himp⟩
  have hθM : M ⊨ θ.exs := by
    by_contra hnot
    have hnotMem : θ.exs.not ∈ T_M :=
      (mem_completeTheory (L := morleyize L A) (M := M)).2 ((Sentence.realize_not M).2 hnot)
    obtain ⟨K⟩ := hsat
    have hK1 : K ⊨ θ.exs :=
      Theory.realize_sentence_of_mem (insert θ.exs T_M) (Set.mem_insert _ _)
    have hK2 : K ⊨ θ.exs.not :=
      Theory.realize_sentence_of_mem (insert θ.exs T_M) (Set.mem_insert_of_mem _ hnotMem)
    exact (Sentence.realize_not K).1 hK2 hK1
  rw [Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_exs] at hθM
  obtain ⟨a, ha⟩ := hθM
  have homit := morleyExpansion_omitsType_of_mem_morleyTypes A hp (M := M)
  obtain ⟨_, ⟨ψ, hψ, rfl⟩, hnotψ⟩ := omitsType_iff.1 homit a
  rw [BoundedFormula.realize_toInf] at hnotψ
  have hall : M ⊨ (θ.imp ψ).alls := (himp ψ hψ).realize_sentence M
  rw [Sentence.realize_alls] at hall
  exact hnotψ ((BoundedFormula.realize_imp.1 (hall a)) ha)

variable {A} in
/-- **Countable `A`-equivalent models via first-order omitting types.** Over a language `L` with
countably many function and relation symbols and a countable fragment `A`, for every nonempty
`L`-structure `M` and target universe `w'`, the complete first-order theory of
`morleyExpansion A M` has a countable nonempty model `(N, S)` in `Type w'` omitting all
`morleyTypes A`, coinciding with the canonical expansion of its `L`-reduct, and agreeing with `M`
on all sentences of `A`. -/
theorem exists_countable_model_completeTheory_morleyExpansion_omitting
    [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)]
    (hA : (A : Set (Σ n, L.BoundedFormulaω Empty n)).Countable) [Nonempty M] :
    ∃ (N : Type w') (S : (morleyize L A).Structure N),
      Countable N ∧ Nonempty N ∧
      @Theory.Model (morleyize L A) N S
        (@completeTheory (morleyize L A) M (morleyExpansion (L := L) A M)) ∧
      (∀ p ∈ morleyTypes A,
        @OmitsType (morleyize L A) N S p.1 (BoundedFormula.toOmega '' p.2)) ∧
      S = @morleyExpansion L A N
        (@LHom.reduct L (morleyize L A) (lhomMorleyize (L := L) A) N S) ∧
      ∀ φ : L.Sentenceω, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A →
        (@SentenceInf.Realize L ℕ φ N
          (@LHom.reduct L (morleyize L A) (lhomMorleyize (L := L) A) N S) ↔
          SentenceInf.Realize φ M) := by
  let := morleyExpansion (L := L) A M
  set T_M : (morleyize L A).Theory := (morleyize L A).completeTheory M
  have : Countable (Σ n, (morleyize L A).Relations n) := countable_relations_morleyize hA
  have : Countable (morleyTypes A) := (countable_morleyTypes A hA).to_subtype
  obtain ⟨N, S, hNc, hNne, hNT, hNo⟩ :=
    Theory.exists_countable_model_omitting.{u, max u v, w'}
      (L := morleyize L A) (T := T_M)
      (isSatisfiable_completeTheory_morleyExpansion A)
      (fun i : morleyTypes A ↦ i.1.2)
      (fun i ↦ not_exists_isolates_morleyTypes_completeTheory i.2)
  let : (morleyize L A).Structure N := S
  have homit : ∀ p ∈ morleyTypes A, OmitsType N (BoundedFormula.toOmega '' p.2) := by
    intro p hp
    refine omitsType_iff.2 fun a ↦ ?_
    obtain ⟨ψ, hψ, hnotψ⟩ := hNo ⟨p, hp⟩ a
    refine ⟨ψ.toOmega, ⟨ψ, hψ, rfl⟩, fun hr ↦ ?_⟩
    exact hnotψ ((BoundedFormula.realize_toInf ψ _ a).1 hr)
  let R : L.Structure N := (lhomMorleyize (L := L) A).reduct N
  let : L.Structure N := R
  have hMT : N ⊨ morleyTheory A :=
    hNT.mono (morleyTheory_subset_completeTheory_morleyExpansion A)
  have hSeq : S = morleyExpansion (L := L) A N :=
    (model_morleyTheory_and_omitsType_iff_eq_morleyExpansion A).1 ⟨hMT, homit⟩
  refine ⟨N, S, hNc, hNne, hNT, homit, hSeq, fun φ hφ ↦ ?_⟩
  have hiff : @Sentence.Realize _ N S (morleyAtom A φ hφ).alls ↔
      M ⊨ (morleyAtom A φ hφ).alls :=
    realize_iff_of_model_completeTheory M N (morleyAtom A φ hφ).alls
  rw [hSeq, realize_morleyAtom_alls_morleyExpansion_iff hφ,
    realize_morleyAtom_alls_morleyExpansion_iff hφ] at hiff
  exact hiff

variable {A} in
/-- Over a countable language and a countable fragment `A`, every nonempty `L`-structure `M` admits
a countable nonempty `L`-structure `N` in any universe `w'` agreeing with `M` on all sentences of
`A`. -/
theorem exists_countable_aEquivalent_model
    [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)]
    (hA : (A : Set (Σ n, L.BoundedFormulaω Empty n)).Countable) [Nonempty M] :
    ∃ (N : Type w') (_ : L.Structure N),
      Countable N ∧ Nonempty N ∧
      ∀ φ : L.Sentenceω, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A →
        (SentenceInf.Realize φ N ↔ SentenceInf.Realize φ M) := by
  obtain ⟨N, S, hNc, hNne, -, -, -, hφiff⟩ :=
    exists_countable_model_completeTheory_morleyExpansion_omitting.{u, v, w, w'} hA (M := M)
  exact ⟨N, @LHom.reduct L (morleyize L A) (lhomMorleyize (L := L) A) N S, hNc, hNne, hφiff⟩

end NonIsolation

section Witnesses

-- Non-vacuity witness on nontrivial `Fin 2`: the swap automorphism lifts to a finitary
-- first-order elementary embedding on `morleyExpansion ⊤ (Fin 2)` whose underlying map agrees
-- with `Equiv.swap (0 : Fin 2) 1`.
example :
    let : Language.empty.Structure (Fin 2) := Language.emptyStructure
    let e : Fin 2 ≃[Language.empty] Fin 2 :=
      { toEquiv := Equiv.swap (0 : Fin 2) 1
        map_fun' := fun f _ ↦ Empty.elim f
        map_rel' := fun R _ ↦ Empty.elim R }
    ∃ g : @ElementaryEmbedding (morleyize Language.empty (⊤ : Fragment Language.empty))
      (Fin 2) (Fin 2)
      (morleyExpansion (L := Language.empty) (⊤ : Fragment Language.empty) (Fin 2))
      (morleyExpansion (L := Language.empty) (⊤ : Fragment Language.empty) (Fin 2)),
      @DFunLike.coe _ (Fin 2) (fun _ ↦ Fin 2)
        (@ElementaryEmbedding.instFunLike
          (morleyize Language.empty (⊤ : Fragment Language.empty)) (Fin 2) (Fin 2)
          (morleyExpansion (L := Language.empty) (⊤ : Fragment Language.empty) (Fin 2))
          (morleyExpansion (L := Language.empty) (⊤ : Fragment Language.empty) (Fin 2))) g =
        ⇑e.toEmbedding := by
  let : Language.empty.Structure (Fin 2) := Language.emptyStructure
  let e : Fin 2 ≃[Language.empty] Fin 2 :=
    { toEquiv := Equiv.swap (0 : Fin 2) 1
      map_fun' := fun f _ ↦ Empty.elim f
      map_rel' := fun R _ ↦ Empty.elim R }
  exact (aElementary_top_iff_exists_morleyElementaryEmbedding e.toEmbedding).1
    (Equiv.aElementary (⊤ : Fragment Language.empty) e)

-- Non-vacuity witness on infinite `ℕ`: over `Language.empty` and `Fragment.firstOrder`, `ℕ`
-- admits a countable nonempty model in any universe `w'` agreeing on all sentences of the
-- fragment.
example :
    let : Language.empty.Structure ℕ := Language.emptyStructure
    ∃ (N : Type) (_ : Language.empty.Structure N),
      Countable N ∧ Nonempty N ∧
      ∀ φ : Language.empty.Sentenceω,
        (⟨0, φ⟩ : Σ n, Language.empty.BoundedFormulaω Empty n) ∈
          Fragment.firstOrder Language.empty →
        (SentenceInf.Realize φ N ↔ SentenceInf.Realize φ ℕ) := by
  let : Language.empty.Structure ℕ := Language.emptyStructure
  exact exists_countable_aEquivalent_model.{0, 0, 0, 0} Fragment.firstOrder_countable

end Witnesses

end PaperLib.FirstOrder.Language

end
