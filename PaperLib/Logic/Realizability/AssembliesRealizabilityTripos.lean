module

public import PaperLib.CategoryTheory.Logic.TriposToTopos
public import PaperLib.Computability.Realizability.Projectivity
public import PaperLib.Computability.Realizability.Kleene
public import PaperLib.Computability.Realizability.Logic

import PaperLib.Logic.Realizability.AssembliesModestCategory
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Extensive
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.WalkingPair
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.VanKampen
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Find
import Mathlib.Data.Part
import Mathlib.Data.Quot
import Mathlib.Order.Heyting.Basic

/-!
# Partitioned Assemblies, Realizability Tripos, and Internal Markov/Church Principles

This module continues the categorical and internal logic of relative assemblies
$\mathsf{Asm}(A, A')$ (building on `AssembliesModestCategory`) over an arbitrary partial
combinatory algebra `A` and elementary sub-PCA `A'`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Partitioned assemblies, regular/Heyting structure, and realizability tripos**:
   - Full subcategory `PAsmCat` (`pasmInclusion`), regular epimorphisms as effective surjections
     (`IsEffectiveSurj`, `isRegularEpi_iff_isEffectiveSurj`), regular-projectivity and covers
     (`partCoverProjHom`), and non-projectivity of `natAsm` (`not_projective_natAsm_asmCat`).
   - Regularity (`asmCatRegular`), finitary extensivity (`asmCatFinitaryExtensive`), and Heyting
     structure (`asmCatIsHeytingCategory`) of `AsmCat`.
   - Set-based realizability tripos `realizabilitySetTripos` and full faithful embedding
     `rtObjToTriposSetFunctor` (`partitionedAssemblies_projectiveCover_regular`).
2. **Internal Markov's Principle, Church's Thesis, and non-classicality**:
   - Unbounded search `markovSearchComb` (`papp_markovSearchComb_natFind`), uniform internal
     Church's Thesis over `KleeneFirst` (`kleeneFirst_internalChurchThesis_uniform`), and
     non-classicality results (`assemblies_churchThesis_internalValid`).

## Main definitions

* `PaperLib.Logic.Realizability.Assemblies.PAsmCat`,
  `PaperLib.Logic.Realizability.Assemblies.pasmInclusion`:
  full subcategory of partitioned assemblies.
* `PaperLib.Logic.Realizability.Assemblies.IsEffectiveSurj`,
  `PaperLib.Logic.Realizability.Assemblies.coeqRel`,
  `PaperLib.Logic.Realizability.Assemblies.coeqAsm`,
  `PaperLib.Logic.Realizability.Assemblies.coeqPiHom`,
  `PaperLib.Logic.Realizability.Assemblies.coeqDescHom`,
  `PaperLib.Logic.Realizability.Assemblies.isColimitCoeqAsm`,
  `PaperLib.Logic.Realizability.Assemblies.partCoverProjHom`:
  effective surjections, coequalizers, and partitioned covers.
* `PaperLib.Logic.Realizability.Assemblies.isInitialEmptyAsm`,
  `PaperLib.Logic.Realizability.Assemblies.isColimitSumAsm`:
  initial object and binary coproducts in `AsmCat`.
* `PaperLib.Logic.Realizability.Assemblies.exPred`,
  `PaperLib.Logic.Realizability.Assemblies.faPred`,
  `PaperLib.Logic.Realizability.Assemblies.realizabilitySetTripos`,
  `PaperLib.Logic.Realizability.Assemblies.rtObjToTriposSetFunctor`:
  set-based realizability tripos $\mathrm{Pred}_{A'}(\nabla -)$ and $\mathsf{RT}(A, A')$
  embedding.
* `PaperLib.Logic.Realizability.Assemblies.boolAsm`,
  `PaperLib.Logic.Realizability.Assemblies.markovSearchComb`:
  partitioned Boolean assembly and unbounded search combinator.

## Main results

* `PaperLib.Logic.Realizability.Assemblies.isEffectiveSurj_iff_toRTHom_isCover`,
  `PaperLib.Logic.Realizability.Assemblies.asmCatHasCoequalizers`,
  `PaperLib.Logic.Realizability.Assemblies.isRegularEpi_iff_isEffectiveSurj`,
  `PaperLib.Logic.Realizability.Assemblies.isPartitioned_regularProjective_asmCat`,
  `PaperLib.Logic.Realizability.Assemblies.isRegularEpi_partCoverProjHom`:
  regular epimorphisms, regular-projectivity, and partitioned covers.
* `PaperLib.Logic.Realizability.Assemblies.not_isRegularEpi_natToNablaHom`,
  `PaperLib.Logic.Realizability.Assemblies.not_projective_natAsm_asmCat`,
  `PaperLib.Logic.Realizability.Assemblies.asmCatRegular`,
  `PaperLib.Logic.Realizability.Assemblies.asmCatFinitaryExtensive`,
  `PaperLib.Logic.Realizability.Assemblies.asmCatIsHeytingCategory`,
  `PaperLib.Logic.Realizability.Assemblies.partitionedAssemblies_projectiveCover_regular`:
  regular, finitary extensive, and Heyting structure of `AsmCat` and tripos embedding.
* `PaperLib.Logic.Realizability.Assemblies.papp_markovSearchComb_natFind`,
  `PaperLib.Logic.Realizability.Assemblies.kleeneFirst_internalChurchThesis_uniform`,
  `PaperLib.Logic.Realizability.Assemblies.assemblies_churchThesis_internalValid`:
  Markov's Principle, uniform internal Church's Thesis, and non-classicality over
  `KleeneFirst`.

## References

* J. van Oosten, *Realizability: An Introduction to its Categorical Side*, Studies in Logic and the
  Foundations of Mathematics, Vol. 152, Elsevier, Amsterdam (2008), Ch. 1–3,
  ISBN 978-0-444-51584-1.
* L. Birkedal and J. van Oosten, *Relative and modified relative realizability*, Annals of Pure
  and Applied Logic **118** (2002), no. 1–2, 115–132, doi:10.1016/s0168-0072(01)00122-1.
* P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Oxford Logic Guides
  **43–44**, Oxford University Press (2002), doi:10.1093/oso/9780198515982.001.0001.
* A. Carboni, S. Lack, and R. F. C. Walters, *Introduction to extensive and distributive
  categories*, Journal of Pure and Applied Algebra **84** (1993), no. 2, 145–158,
  doi:10.1016/0022-4049(93)90035-r.
* J. M. E. Hyland, *The effective topos*, in *The L. E. J. Brouwer Centenary Symposium*, Studies in
  Logic and the Foundations of Mathematics **110**, North-Holland, Amsterdam (1982), 165–216,
  doi:10.1016/s0049-237x(09)70129-6, MR717245.

## Tags

realizability, partitioned assemblies, regular category, heyting category, tripos,
markov principle, church thesis
-/

public section

open Realizability Realizability.PartialCombinatoryAlgebra CategoryTheory CategoryTheory.Limits

namespace PaperLib.Logic.Realizability.Assemblies

universe u v w z

section TermCombinators

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

private lemma mem_eval_app {n : ℕ} {t₁ t₂ : PCATerm A n} {env : Fin n → A} {a b c : A}
    (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env) (hc : c ∈ papp a b) :
    c ∈ (t₁.app t₂).eval env := mem_pappPart_iff.mpr ⟨a, ha, b, hb, hc⟩

private lemma mem_eval_app₂ {n : ℕ} {t₀ t₁ t₂ : PCATerm A n} {env : Fin n → A} {f a b c : A}
    (hf : f ∈ t₀.eval env) (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env)
    (hc : c ∈ papp₂ f a b) : c ∈ ((t₀.app t₁).app t₂).eval env :=
  let ⟨_, hu, huc⟩ := mem_papp₂_iff.mp hc
  mem_eval_app (mem_eval_app hf ha hu) hb huc

private lemma mem_eval_pair_term {n : ℕ} {t₁ t₂ : PCATerm A n} {env : Fin n → A} {a b : A}
    (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env) :
    pair a b ∈ ((PCATerm.const pairComb).app t₁ |>.app t₂).eval env :=
  mem_eval_app₂ (Part.mem_some pairComb) ha hb (by simp only [papp₂_pairComb, Part.mem_some_iff])

private lemma mem_eval_capp {n : ℕ} (c : A) {t : PCATerm A n} {env : Fin n → A} {a b : A}
    (ha : a ∈ t.eval env) (hb : b ∈ papp c a) : b ∈ ((PCATerm.const c).app t).eval env :=
  mem_eval_app (Part.mem_some c) ha hb

private def pairSplitComb (f g : A) : A :=
  abst₁ (.app (.app (.const pairComb) (.app (.const f) (.var 0))) (.app (.const g) (.var 0)))

private lemma pairSplitComb_mem {f g : A} (hf : f ∈ A') (hg : g ∈ A') : pairSplitComb f g ∈ A' :=
  abst₁_mem ⟨⟨pairComb_mem A', hf, trivial⟩, hg, trivial⟩

private lemma mem_papp_pairSplitComb {f g x a b : A} (ha : a ∈ papp f x) (hb : b ∈ papp g x) :
    pair a b ∈ papp (pairSplitComb f g) x :=
  mem_papp_abst₁ (mem_eval_pair_term (mem_eval_capp _ (Part.mem_some x) ha)
    (mem_eval_capp _ (Part.mem_some x) hb))

end TermCombinators

/-! ### 1. Partitioned Assemblies, Regular/Heyting Structure, and Realizability Tripos -/

/-- Category $\mathsf{PAsm}(A, A')$ of partitioned assemblies over `A` relative to `A'`. -/
@[ext] structure PAsmCat.{u', v'} {A : Type u'} [PartialCombinatoryAlgebra A]
    (A' : ElementarySubPCA A) : Type (max u' (v' + 1)) where
  /-- Underlying assembly object in `AsmCat A'`. -/
  obj : AsmCat.{u', v'} A'
  /-- Partitionedness predicate: each element has a unique realizer. -/
  isPartitioned : obj.toAsm.IsPartitioned

section PartitionedAndRegular

variable {A : Type u} [PartialCombinatoryAlgebra A]

namespace PAsmCat
instance instCategory (A' : ElementarySubPCA A) : Category.{max u v} (PAsmCat.{u, v} A') where
  Hom P Q := P.obj ⟶ Q.obj
  id P := 𝟙 P.obj
  comp f g := f ≫ g

@[grind =] lemma id_def (A' : ElementarySubPCA A) (P : PAsmCat.{u, v} A') :
    (𝟙 P : P ⟶ P) = 𝟙 P.obj := rfl
end PAsmCat

/-- Full and faithful inclusion functor `PAsmCat.{u, v} A' ⥤ AsmCat.{u, v} A'`. -/
@[expose] def pasmInclusion (A' : ElementarySubPCA A) : PAsmCat.{u, v} A' ⥤ AsmCat.{u, v} A' where
  obj P := P.obj; map f := f; map_id _ := rfl; map_comp _ _ := rfl

@[simp, grind =] lemma pasmInclusion_obj (A' : ElementarySubPCA A) (P : PAsmCat.{u, v} A') :
    (pasmInclusion A').obj P = P.obj := rfl

@[simp, grind =] lemma pasmInclusion_map {A' : ElementarySubPCA A} {P Q : PAsmCat.{u, v} A'}
    (f : P ⟶ Q) : (pasmInclusion A').map f = f := rfl

/-- `pasmInclusion A'` is full and faithful. -/
def pasmInclusionFullyFaithful (A' : ElementarySubPCA A) :
    (pasmInclusion.{u, v} A').FullyFaithful where
  preimage f := f; map_preimage _ := rfl; preimage_map _ := rfl

instance instFullPAsmInclusion (A' : ElementarySubPCA A) : (pasmInclusion.{u, v} A').Full :=
  (pasmInclusionFullyFaithful A').full

instance instFaithfulPAsmInclusion (A' : ElementarySubPCA A) :
    (pasmInclusion.{u, v} A').Faithful := (pasmInclusionFullyFaithful A').faithful

variable {A' : ElementarySubPCA A}

/-- Effective surjection in `AsmCat.{u, v} A'`: `r ∈ A'` selects preimage realizers. -/
@[expose] def IsEffectiveSurj {X Y : AsmCat.{u, v} A'} (f : X ⟶ Y) : Prop :=
  ∃ r ∈ A', ∀ (y : Y.toAsm.carrier) (q : A),
    Y.toAsm.Realizes q y → ∃ x : X.toAsm.carrier, ∃ u ∈ papp r q,
      X.toAsm.Realizes u x ∧ AsmCat.hom f x = y

lemma isEffectiveSurj_def {X Y : AsmCat.{u, v} A'} (f : X ⟶ Y) :
    IsEffectiveSurj f = (∃ r ∈ A', ∀ (y : Y.toAsm.carrier) (q : A),
      Y.toAsm.Realizes q y → ∃ x : X.toAsm.carrier, ∃ u ∈ papp r q,
        X.toAsm.Realizes u x ∧ AsmCat.hom f x = y) := rfl

@[grind =] lemma isEffectiveSurj_iff {X Y : AsmCat.{u, v} A'} {f : X ⟶ Y} :
    IsEffectiveSurj f ↔ ∃ r ∈ A', ∀ (y : Y.toAsm.carrier) (q : A),
      Y.toAsm.Realizes q y → ∃ x : X.toAsm.carrier, ∃ u ∈ papp r q,
        X.toAsm.Realizes u x ∧ AsmCat.hom f x = y := Iff.rfl

private lemma toRTFunctor_map_isCover_iff {X Y : AsmCat.{u, v} A'} (f : X ⟶ Y) :
    ((AsmCat.toRTFunctor.{u, v} A').map f).IsCover ↔ ((AsmCat.hom f).toRTHom).IsCover := Iff.rfl

/-- Effective surjectivity in `AsmCat A'` matches `RTHom.IsCover` under `AsmCat.toRTFunctor A'`. -/
theorem isEffectiveSurj_iff_toRTHom_isCover {X Y : AsmCat.{u, v} A'} (f : X ⟶ Y) :
    IsEffectiveSurj f ↔ ((AsmCat.toRTFunctor.{u, v} A').map f).IsCover := by
  rw [toRTFunctor_map_isCover_iff, AssemblyHom.toRTHom_def, RTHom.isCover_mk_iff,
    RTFuncRel.isCover_iff]
  refine ⟨fun ⟨r, hr, h⟩ ↦ ⟨r, hr, fun y q hq ↦ ?_⟩, fun ⟨r, hr, h⟩ ↦ ⟨r, hr, fun y q hq ↦ ?_⟩⟩
  · obtain ⟨x, u, hu, hux, hfx⟩ := h y q (Assembly.mem_extent_toRTObj_iff.mp hq)
    exact ⟨x, u, hu, AssemblyHom.mem_rel_toRTFuncRel_iff.mpr ⟨hfx, hux⟩⟩
  · obtain ⟨x, u, hu, hux⟩ := h y q (Assembly.mem_extent_toRTObj_iff.mpr hq)
    obtain ⟨hfx, hrx⟩ := AssemblyHom.mem_rel_toRTFuncRel_iff.mp hux; exact ⟨x, u, hu, hrx, hfx⟩

lemma IsEffectiveSurj.surjective {X Y : AsmCat.{u, v} A'} {f : X ⟶ Y}
    (hf : IsEffectiveSurj f) : Function.Surjective (AsmCat.hom f) := fun y ↦
  let ⟨_, _, h⟩ := hf; let ⟨q, hq⟩ := Y.toAsm.exists_realizer y
  let ⟨x, _, _, _, hfx⟩ := h y q hq; ⟨x, hfx⟩

lemma IsEffectiveSurj.epi {X Y : AsmCat.{u, v} A'} {f : X ⟶ Y} (hf : IsEffectiveSurj f) : Epi f :=
  ⟨fun _ _ h ↦ ConcreteCategory.ext <| AssemblyHom.ext fun y ↦
    let ⟨x, hx⟩ := hf.surjective y; hx ▸ DFunLike.congr_fun (congrArg AsmCat.hom h) x⟩

/-- Generating relation on `T.carrier` for the coequalizer of `g₁ g₂ : S → T`. -/
@[expose] def coeqRel {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    (g₁ g₂ : AssemblyHom A' S T) (y₁ y₂ : T.carrier) : Prop :=
  ∃ x : S.carrier, g₁ x = y₁ ∧ g₂ x = y₂

/-- Coequalizer assembly on `Quot (coeqRel g₁ g₂)` with existential realizers from `T`. -/
@[expose] def coeqAsm {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    (g₁ g₂ : AssemblyHom A' S T) : Assembly.{u, w} A where
  carrier := Quot (coeqRel g₁ g₂)
  Realizes r q := ∃ y : T.carrier, Quot.mk (coeqRel g₁ g₂) y = q ∧ T.Realizes r y
  exists_realizer := Quot.ind fun y ↦ let ⟨r, hr⟩ := T.exists_realizer y; ⟨r, y, rfl, hr⟩

@[grind =] lemma realizes_coeqAsm_iff {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    {g₁ g₂ : AssemblyHom A' S T} {r : A} {q : (coeqAsm g₁ g₂).carrier} :
    (coeqAsm g₁ g₂).Realizes r q ↔
      ∃ y : T.carrier, Quot.mk (coeqRel g₁ g₂) y = q ∧ T.Realizes r y := Iff.rfl

/-- Canonical coequalizer projection `T → coeqAsm g₁ g₂`, tracked by `iComb ∈ A'`. -/
@[expose] def coeqPiHom {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    (g₁ g₂ : AssemblyHom A' S T) : AssemblyHom A' T (coeqAsm g₁ g₂) :=
  ⟨Quot.mk (coeqRel g₁ g₂), ⟨iComb, iComb_mem A', fun y s hs ↦ ⟨s, by simp, y, rfl, hs⟩⟩⟩

@[simp, grind =] lemma coeqPiHom_apply {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    (g₁ g₂ : AssemblyHom A' S T) (y : T.carrier) :
    coeqPiHom g₁ g₂ y = Quot.mk (coeqRel g₁ g₂) y := rfl

/-- Universal descent morphism out of `coeqAsm g₁ g₂` for `h : T → U` coequalizing `g₁, g₂`. -/
@[expose] noncomputable def coeqDescHom {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    {U : Assembly.{u, z} A} {g₁ g₂ : AssemblyHom A' S T} (h : AssemblyHom A' T U)
    (hw : h.comp g₁ = h.comp g₂) : AssemblyHom A' (coeqAsm g₁ g₂) U where
  toFun := Quot.lift h fun _ _ ⟨x, hx₁, hx₂⟩ ↦ by rw [← hx₁, ← hx₂]; exact DFunLike.congr_fun hw x
  exists_tracker := ⟨h.tracker, h.tracker_mem, fun _ _ ⟨_, hyq, hy⟩ ↦ by
    rw [← hyq]; exact h.tracker_realizes hy⟩

@[simp, grind =] lemma coeqDescHom_mk {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    {U : Assembly.{u, z} A} {g₁ g₂ : AssemblyHom A' S T} (h : AssemblyHom A' T U)
    (hw : h.comp g₁ = h.comp g₂) (y : T.carrier) :
    coeqDescHom h hw (Quot.mk (coeqRel g₁ g₂) y) = h y := rfl

/-- Coequalizer colimit cocone witness in `AsmCat.{u, v} A'`. -/
noncomputable def isColimitCoeqAsm {X Y : AsmCat.{u, v} A'} (g₁ g₂ : X ⟶ Y) :
    IsColimit (Cofork.ofπ (AsmCat.ofHom (coeqPiHom (AsmCat.hom g₁) (AsmCat.hom g₂)))
      (ConcreteCategory.ext (AssemblyHom.ext fun x ↦ Quot.sound ⟨x, rfl, rfl⟩))) :=
  Cofork.IsColimit.mk _
    (fun s ↦ AsmCat.ofHom (coeqDescHom (AsmCat.hom s.π) (congrArg AsmCat.hom s.condition)))
    (fun _ ↦ ConcreteCategory.ext (by ext; rfl))
    (fun _ _ hm ↦ ConcreteCategory.ext <| AssemblyHom.ext <| Quot.ind fun y ↦
      DFunLike.congr_fun (congrArg AsmCat.hom hm) y)

/-- `AsmCat.{u, v} A'` has all coequalizers. -/
theorem asmCatHasCoequalizers (A' : ElementarySubPCA A) :
    HasCoequalizers (AsmCat.{u, v} A') where
  has_colimit F :=
    have : HasColimit (parallelPair (F.map WalkingParallelPairHom.left)
        (F.map WalkingParallelPairHom.right)) :=
      HasColimit.mk ⟨_, isColimitCoeqAsm (F.map WalkingParallelPairHom.left)
        (F.map WalkingParallelPairHom.right)⟩
    hasColimit_of_iso (diagramIsoParallelPair F)

/-- In `AsmCat.{u, v} A'`, regular epimorphisms are precisely the effective surjections. -/
theorem isRegularEpi_iff_isEffectiveSurj {X Y : AsmCat.{u, v} A'} (f : X ⟶ Y) :
    IsRegularEpi f ↔ IsEffectiveSurj f := by
  refine ⟨fun ⟨⟨re⟩⟩ ↦ ?_, fun hf ↦ ?_⟩
  · let π := AsmCat.ofHom (coeqPiHom (AsmCat.hom re.left) (AsmCat.hom re.right))
    have hc : re.left ≫ π = re.right ≫ π :=
      ConcreteCategory.ext (AssemblyHom.ext fun x ↦ Quot.sound ⟨x, rfl, rfl⟩)
    let e := re.isColimit.desc (Cofork.ofπ π hc)
    let d : AsmCat.ofAsm (coeqAsm (AsmCat.hom re.left) (AsmCat.hom re.right)) ⟶ Y :=
      AsmCat.ofHom (coeqDescHom (AsmCat.hom f) (congrArg AsmCat.hom re.w))
    have hπd : π ≫ d = f := ConcreteCategory.ext (by ext; rfl)
    have hfac : f ≫ e = π := re.isColimit.fac (Cofork.ofπ π hc) .one
    have hed : e ≫ d = 𝟙 Y := Cofork.IsColimit.hom_ext re.isColimit (by
      change f ≫ (e ≫ d) = f ≫ 𝟙 Y
      rw [← Category.assoc, hfac, hπd, Category.comp_id])
    refine ⟨(AsmCat.hom e).tracker, (AsmCat.hom e).tracker_mem, fun y q hq ↦ ?_⟩
    obtain ⟨t, ht, hqt⟩ := (AsmCat.hom e).tracker_realizes hq
    obtain ⟨x, hxqt, htx⟩ := realizes_coeqAsm_iff.mp hqt
    exact ⟨x, t, ht, htx,
      (by simpa [π, d, AsmCat.hom_comp, AsmCat.hom_ofHom] using
        DFunLike.congr_fun (congrArg AsmCat.hom hπd.symm) x :
        AsmCat.hom f x = AsmCat.hom d (Quot.mk _ x)).trans
      (hxqt ▸ by simpa [AsmCat.hom_comp] using DFunLike.congr_fun (congrArg AsmCat.hom hed) y)⟩
  · have hsurj_fn := hf.surjective; obtain ⟨r, hr, hsurj⟩ := hf
    let pre : Y.toAsm.carrier → X.toAsm.carrier := fun y ↦ Classical.choose (hsurj_fn y)
    have hpre : ∀ y, AsmCat.hom f (pre y) = y := fun y ↦ Classical.choose_spec (hsurj_fn y)
    refine ⟨⟨⟨AsmCat.ofAsm (A' := A') (pbAsm (AsmCat.hom f) (AsmCat.hom f)),
      AsmCat.ofHom (pbFstHom (AsmCat.hom f) (AsmCat.hom f)),
      AsmCat.ofHom (pbSndHom (AsmCat.hom f) (AsmCat.hom f)),
      ConcreteCategory.ext (by ext p; exact p.2),
      Cofork.IsColimit.mk _ (fun s ↦ AsmCat.ofHom ⟨fun y ↦ AsmCat.hom s.π (pre y),
        ⟨bCombApp₂ (AsmCat.hom s.π).tracker r, bCombApp₂_mem (AsmCat.hom s.π).tracker_mem hr,
          fun y q hq ↦ by
            have hk : ∀ x₁ x₂ : X.toAsm.carrier, AsmCat.hom f x₁ = AsmCat.hom f x₂ →
                AsmCat.hom s.π x₁ = AsmCat.hom s.π x₂ := fun x₁ x₂ heq ↦
              DFunLike.congr_fun (congrArg AsmCat.hom s.condition) ⟨(x₁, x₂), heq⟩
            obtain ⟨x, u, hu, hux, rfl⟩ := hsurj y q hq
            obtain ⟨w, hw, _⟩ := (AsmCat.hom s.π).tracker_realizes hux
            dsimp only; exact ⟨w, mem_papp_bCombApp₂ hu hw, by rwa [hk _ x (hpre _)]⟩⟩⟩)
        (fun s ↦ ConcreteCategory.ext (AssemblyHom.ext fun x ↦
          DFunLike.congr_fun (congrArg AsmCat.hom s.condition) ⟨(pre (AsmCat.hom f x), x), hpre _⟩))
        (fun s m hm ↦ ConcreteCategory.ext (AssemblyHom.ext fun y ↦ by
          obtain ⟨x, rfl⟩ := hsurj_fn y
          exact (DFunLike.congr_fun (congrArg AsmCat.hom hm) x).trans
            (DFunLike.congr_fun (congrArg AsmCat.hom s.condition)
              ⟨(pre (AsmCat.hom f x), x), hpre _⟩).symm))⟩⟩⟩

/-- Every partitioned assembly is regular-projective in `AsmCat.{u, v} A'`. -/
theorem isPartitioned_regularProjective_asmCat {P : AsmCat.{u, v} A'}
    (hP : P.toAsm.IsPartitioned) {E X : AsmCat.{u, v} A'} (f : P ⟶ X) (e : E ⟶ X)
    (he : IsRegularEpi e) : ∃ f' : P ⟶ E, f' ≫ e = f := by
  have hec : ((AsmCat.hom e).toRTHom).IsCover := (toRTFunctor_map_isCover_iff e).mp
    ((isEffectiveSurj_iff_toRTHom_isCover e).mp ((isRegularEpi_iff_isEffectiveSurj e).mp he))
  obtain ⟨h, hh⟩ := hP.exists_lift_of_isCover hec (AsmCat.hom f).toRTHom
  refine ⟨AsmCat.ofHom (Assembly.ofRTHom h),
    ConcreteCategory.ext (AssemblyHom.toRTHom_injective ?_)⟩
  change ((AsmCat.hom e).comp (Assembly.ofRTHom h)).toRTHom = (AsmCat.hom f).toRTHom
  rw [AssemblyHom.toRTHom_comp, Assembly.toRTHom_ofRTHom, hh]

/-- Canonical regular-epimorphic partitioned cover `partCoverAsm (S.toRTObj A') → S`. -/
@[expose] def partCoverProjHom (A' : ElementarySubPCA A) (S : Assembly.{u, v} A) :
    AssemblyHom A' (S.toRTObj A').partCoverAsm S where
  toFun xp := xp.1.1
  exists_tracker := ⟨iComb, iComb_mem A', fun xp r hr ↦ ⟨r, by simp, by
    rw [RTObj.realizes_partCoverAsm_iff] at hr
    exact hr ▸ (Assembly.mem_extent_toRTObj_iff).mp xp.2⟩⟩

@[simp, grind =] lemma partCoverProjHom_apply (A' : ElementarySubPCA A) (S : Assembly.{u, v} A)
    (xp : (S.toRTObj A').partCoverAsm.carrier) : partCoverProjHom A' S xp = xp.1.1 := rfl

/-- The partitioned cover projection `partCoverProjHom` is a regular epimorphism in `AsmCat`. -/
theorem isRegularEpi_partCoverProjHom (A' : ElementarySubPCA A) (X : AsmCat.{u, max u v} A') :
    IsRegularEpi (AsmCat.ofHom (partCoverProjHom A' X.toAsm) :
      AsmCat.ofAsm (X.toAsm.toRTObj A').partCoverAsm ⟶ X) :=
  (isRegularEpi_iff_isEffectiveSurj _).mpr ⟨iComb, iComb_mem A', fun x q hq ↦
    ⟨⟨(x, q), (Assembly.mem_extent_toRTObj_iff).mpr hq⟩, q, by simp, rfl, rfl⟩⟩

/-- `natToNablaHom A'` is a monomorphism in `AsmCat.{u, 0} A'`. -/
theorem natToNablaHom_mono (A' : ElementarySubPCA A) :
    Mono (AsmCat.ofHom (Assembly.natToNablaHom A') :
      AsmCat.ofAsm (Assembly.natAsm A) ⟶ AsmCat.ofAsm (Assembly.nabla A ℕ)) :=
  ⟨fun {_} x₁ x₂ h ↦ ConcreteCategory.ext <| AssemblyHom.ext fun z ↦
    show (AsmCat.hom x₁ z : ℕ) = AsmCat.hom x₂ z from DFunLike.congr_fun (congrArg AsmCat.hom h) z⟩

/-- `natToNablaHom A'` is an epimorphism in `AsmCat.{u, 0} A'`. -/
theorem natToNablaHom_epi (A' : ElementarySubPCA A) :
    Epi (AsmCat.ofHom (Assembly.natToNablaHom A') :
      AsmCat.ofAsm (Assembly.natAsm A) ⟶ AsmCat.ofAsm (Assembly.nabla A ℕ)) :=
  ⟨fun {_} _ _ h ↦ ConcreteCategory.ext <| AssemblyHom.ext fun n ↦
    DFunLike.congr_fun (congrArg AsmCat.hom h) (n : ℕ)⟩

/-- Over any nontrivial PCA `A`, `natToNablaHom A'` is NOT a regular epimorphism. -/
theorem not_isRegularEpi_natToNablaHom [Nontrivial A] (A' : ElementarySubPCA A) :
    ¬ IsRegularEpi (AsmCat.ofHom (Assembly.natToNablaHom A') :
      AsmCat.ofAsm (Assembly.natAsm A) ⟶ AsmCat.ofAsm (Assembly.nabla A ℕ)) := by
  rw [isRegularEpi_iff_isEffectiveSurj]; rintro ⟨r, _, h⟩
  obtain ⟨x₀, u₀, hu₀, hx₀, hfx₀⟩ := h (0 : ℕ) kComb trivial
  obtain ⟨x₁, u₁, hu₁, hx₁, hfx₁⟩ := h (1 : ℕ) kComb trivial
  cases Part.mem_unique hu₀ hu₁
  exact Nat.zero_ne_one (hfx₀.symm.trans (numeral_injective (hx₀.symm.trans hx₁) ▸ hfx₁))

/-- Over `KleeneFirst` (`A' = ⊤`), `natAsm` is regular-projective yet NOT `Projective` in
`AsmCat`: `KleeneSecond.diagSeq` cannot factor through `natToNablaHom`. -/
theorem not_projective_natAsm_asmCat :
    ¬ Projective (AsmCat.ofAsm (A' := (⊤ : ElementarySubPCA KleeneFirst))
      (Assembly.natAsm KleeneFirst)) := by
  intro hp
  let f : AsmCat.ofAsm (A' := (⊤ : ElementarySubPCA KleeneFirst)) (Assembly.natAsm KleeneFirst) ⟶
      AsmCat.ofAsm (Assembly.nabla KleeneFirst ℕ) :=
    AsmCat.ofHom ⟨KleeneSecond.diagSeq, ⟨iComb, ElementarySubPCA.mem_top _,
      fun _ s _ ↦ ⟨s, by simp, trivial⟩⟩⟩
  let e : AsmCat.ofAsm (A' := (⊤ : ElementarySubPCA KleeneFirst)) (Assembly.natAsm KleeneFirst) ⟶
      AsmCat.ofAsm (Assembly.nabla KleeneFirst ℕ) :=
    AsmCat.ofHom (Assembly.natToNablaHom (⊤ : ElementarySubPCA KleeneFirst))
  obtain ⟨g, hg⟩ := @hp.factors _ _ f e (natToNablaHom_epi (⊤ : ElementarySubPCA KleeneFirst))
  exact KleeneSecond.not_computable_diagSeq <| KleeneFirst.exists_realizer_natFun_iff_computable.mp
    ⟨(AsmCat.hom g).tracker, fun n ↦ by
      obtain ⟨t, ht, htn⟩ := (AsmCat.hom g).tracker_realizes (x := n) (s := numeral n) rfl
      have hgn : (AsmCat.hom g n : ℕ) = KleeneSecond.diagSeq n :=
        DFunLike.congr_fun (congrArg AsmCat.hom hg) n
      have htn' : (Assembly.natAsm KleeneFirst).Realizes t (KleeneSecond.diagSeq n) := hgn ▸ htn
      rw [Assembly.realizes_natAsm_iff] at htn'; exact Part.eq_some_iff.mpr (htn' ▸ ht)⟩

private lemma isEffectiveSurj_of_isPullback {W X Y Z : AsmCat.{u, v} A'}
    {fst : W ⟶ X} {snd : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g)
    (hg : IsEffectiveSurj g) : IsEffectiveSurj fst := by
  obtain ⟨r, hr, hsurj⟩ := hg
  let iso : AsmCat.ofAsm (pbAsm (AsmCat.hom f) (AsmCat.hom g)) ≅ W :=
    (isPullbackPbAsm f g).isLimit.conePointUniqueUpToIso h.isLimit
  have hfst : iso.hom ≫ fst = AsmCat.ofHom (pbFstHom (AsmCat.hom f) (AsmCat.hom g)) :=
    (isPullbackPbAsm f g).isLimit.conePointUniqueUpToIso_hom_comp h.isLimit .left
  let t : PCATerm A 1 := .app (.const (AsmCat.hom iso.hom).tracker)
    (.app (.app (.const pairComb) (.var 0))
      (.app (.const r) (.app (.const (AsmCat.hom f).tracker) (.var 0))))
  refine ⟨abst₁ t, abst₁_mem ⟨(AsmCat.hom iso.hom).tracker_mem, ⟨pairComb_mem A', trivial⟩,
    hr, (AsmCat.hom f).tracker_mem, trivial⟩, fun x q hq ↦ ?_⟩
  obtain ⟨a, ha, hfx⟩ := (AsmCat.hom f).tracker_realizes hq
  obtain ⟨y, b, hb, hy, hgy⟩ := hsurj (AsmCat.hom f x) a hfx
  let p : (pbAsm (AsmCat.hom f) (AsmCat.hom g)).carrier := ⟨(x, y), hgy.symm⟩
  obtain ⟨u, hu, huw⟩ := (AsmCat.hom iso.hom).tracker_realizes (realizes_pbAsm_pair (p := p) hq hy)
  exact ⟨AsmCat.hom iso.hom p, u,
    mem_papp_abst₁ (mem_eval_capp _ (mem_eval_pair_term (Part.mem_some q)
    (mem_eval_capp _ (mem_eval_capp _ (Part.mem_some q) ha) hb)) hu), huw, by
    simpa [AsmCat.hom_comp, AsmCat.hom_ofHom] using DFunLike.congr_fun (congrArg AsmCat.hom hfst) p⟩

/-- `AsmCat.{u, v} A'` is a regular category. -/
theorem asmCatRegular (A' : ElementarySubPCA A) : Regular (AsmCat.{u, v} A') where
  toHasFiniteLimits := asmCatHasFiniteLimits.{u, v} A'
  hasCoequalizer_of_isKernelPair _ := by
    have := asmCatHasCoequalizers.{u, v} A'; infer_instance
  regularEpiIsStableUnderBaseChange :=
    { of_isPullback := fun sq hg ↦ by
        rw [MorphismProperty.regularEpi_iff, isRegularEpi_iff_isEffectiveSurj] at hg ⊢
        exact isEffectiveSurj_of_isPullback sq.flip hg }

end PartitionedAndRegular

section ExtensiveAndHeyting

variable {A : Type u} [PartialCombinatoryAlgebra A]

/-- Initial object witness `emptyAsm` in `AsmCat.{u, v} A'`. -/
def isInitialEmptyAsm (A' : ElementarySubPCA A) :
    IsInitial (AsmCat.ofAsm (A' := A') (Assembly.emptyAsm.{u, v} A)) :=
  IsInitial.ofUnique (h := fun X ↦ ⟨⟨AsmCat.ofHom (Assembly.initialHom A' X.toAsm)⟩,
    fun f ↦ ConcreteCategory.ext (Assembly.initialHom_unique (AsmCat.hom f))⟩)

/-- `AsmCat.{u, v} A'` has an initial object. -/
theorem asmCatHasInitial (A' : ElementarySubPCA A) : HasInitial (AsmCat.{u, v} A') :=
  (isInitialEmptyAsm.{u, v} A').hasInitial

/-- Binary coproduct colimit cocone witness `X.sumAsm Y` in `AsmCat.{u, v} A'`. -/
def isColimitSumAsm (A' : ElementarySubPCA A) (X Y : AsmCat.{u, v} A') :
    IsColimit (BinaryCofan.mk (P := AsmCat.ofAsm (A' := A') (X.toAsm.sumAsm Y.toAsm))
      (AsmCat.ofHom (Assembly.inlHom A' X.toAsm Y.toAsm))
      (AsmCat.ofHom (Assembly.inrHom A' X.toAsm Y.toAsm))) :=
  BinaryCofan.isColimitMk
    (fun s ↦ AsmCat.ofHom (Assembly.sumDesc (AsmCat.hom s.inl) (AsmCat.hom s.inr)))
    (fun _ ↦ ConcreteCategory.ext (Assembly.sumDesc_comp_inlHom _ _))
    (fun _ ↦ ConcreteCategory.ext (Assembly.sumDesc_comp_inrHom _ _))
    (fun _ _ hm₁ hm₂ ↦ ConcreteCategory.ext <| AssemblyHom.ext fun p ↦ by
      rcases p with x | y <;> [exact DFunLike.congr_fun (congrArg AsmCat.hom hm₁) x;
        exact DFunLike.congr_fun (congrArg AsmCat.hom hm₂) y])

/-- `AsmCat.{u, v} A'` has binary coproducts. -/
theorem asmCatHasBinaryCoproducts (A' : ElementarySubPCA A) :
    HasBinaryCoproducts (AsmCat.{u, v} A') where
  has_colimit F :=
    have := HasColimit.mk ⟨_, isColimitSumAsm A' (F.obj ⟨.left⟩) (F.obj ⟨.right⟩)⟩
    hasColimit_of_iso (diagramIsoPair F)

/-- `AsmCat.{u, v} A'` has finite coproducts. -/
theorem asmCatHasFiniteCoproducts (A' : ElementarySubPCA A) :
    HasFiniteCoproducts (AsmCat.{u, v} A') :=
  have := asmCatHasInitial.{u, v} A'; have := asmCatHasBinaryCoproducts.{u, v} A'
  hasFiniteCoproducts_of_has_binary_and_initial

/-- Initial morphisms in `AsmCat.{u, v} A'` are monomorphisms. -/
theorem asmCatInitialMonoClass (A' : ElementarySubPCA A) :
    InitialMonoClass (AsmCat.{u, v} A') :=
  have := asmCatHasInitial.{u, v} A'
  InitialMonoClass.of_isInitial (isInitialEmptyAsm.{u, v} A') fun _ ↦ ⟨fun {_} g _ _ ↦
    ConcreteCategory.ext (AssemblyHom.ext fun z ↦ PEmpty.elim (AsmCat.hom g z))⟩

private def extBranchThunk (r : A) : PCATerm A 1 :=
  (PCATerm.app (.const r) (.app (.app (.const pairComb) (.var (0 : Fin 1).castSucc))
    (.const kComb)) : PCATerm A 2).abstractLast

private lemma mem_papp_extBranchThunk {r p u : A} (hu : u ∈ papp r (pair p kComb)) :
    ∃ th ∈ (extBranchThunk r).eval ![p], u ∈ papp th iComb := by
  let t : PCATerm A 2 :=
    .app (.const r) (.app (.app (.const pairComb) (.var (0 : Fin 1).castSucc)) (.const kComb))
  obtain ⟨th, hth⟩ := Part.dom_iff_mem.mp (PCATerm.dom_eval_abstractLast t ![p])
  have hm := PCATerm.mem_eval_abstractLast_papp
    (mem_eval_capp r (mem_eval_pair_term (Part.mem_some p) (Part.mem_some kComb)) hu :
      u ∈ t.eval (Fin.snoc ![p] iComb))
  rw [Part.eq_some_iff.mpr hth, Part.bind_some] at hm; exact ⟨th, hth, hm⟩

private abbrev twoUnitAsm : Assembly.{u, v} A :=
  (Assembly.unitAsm.{u, v} A).sumAsm (Assembly.unitAsm.{u, v} A)

private lemma extSum_eq {A' : ElementarySubPCA A} {X' Y' : AsmCat.{u, v} A'}
    {f : AsmCat.ofAsm (A' := A') (X'.toAsm.sumAsm Y'.toAsm) ⟶
      AsmCat.ofAsm (twoUnitAsm.{u, v} (A := A))}
    {g : AsmCat.ofAsm (A' := A') (Assembly.unitAsm.{u, v} A) ⟶
      AsmCat.ofAsm (twoUnitAsm.{u, v} (A := A))}
    {s : PullbackCone f g} {z : s.pt.toAsm.carrier} {a : X'.toAsm.carrier ⊕ Y'.toAsm.carrier}
    (ha : AsmCat.hom s.fst z = a) : AsmCat.hom f a = AsmCat.hom g (AsmCat.hom s.snd z) := by
  have hc := DFunLike.congr_fun (congrArg AsmCat.hom s.condition) z
  rwa [AsmCat.hom_comp, AsmCat.hom_comp, AssemblyHom.comp_apply, AssemblyHom.comp_apply, ha] at hc

private abbrev unitInl (A' : ElementarySubPCA A) :
    AssemblyHom A' (Assembly.unitAsm.{u, v} A) (twoUnitAsm.{u, v} (A := A)) :=
  Assembly.inlHom A' (Assembly.unitAsm.{u, v} A) (Assembly.unitAsm.{u, v} A)

private abbrev unitInr (A' : ElementarySubPCA A) :
    AssemblyHom A' (Assembly.unitAsm.{u, v} A) (twoUnitAsm.{u, v} (A := A)) :=
  Assembly.inrHom A' (Assembly.unitAsm.{u, v} A) (Assembly.unitAsm.{u, v} A)

private lemma extSum_isLeft {A' : ElementarySubPCA A} {X' Y' : AsmCat.{u, v} A'}
    {f : AsmCat.ofAsm (A' := A') (X'.toAsm.sumAsm Y'.toAsm) ⟶
      AsmCat.ofAsm (twoUnitAsm.{u, v} (A := A))}
    (hfr : ∀ y' : Y'.toAsm.carrier, AsmCat.hom f (Sum.inr y') = Sum.inr PUnit.unit)
    (s : PullbackCone f (AsmCat.ofHom (unitInl.{u, v} A'))) (z : s.pt.toAsm.carrier) :
    (AsmCat.hom s.fst z).isLeft := by
  rcases hfz : AsmCat.hom s.fst z with _ | y'
  · simp
  · cases (show Sum.inr PUnit.unit = Sum.inl (AsmCat.hom s.snd z) from
      (hfr y').symm.trans (extSum_eq hfz))

private lemma extSum_isRight {A' : ElementarySubPCA A} {X' Y' : AsmCat.{u, v} A'}
    {f : AsmCat.ofAsm (A' := A') (X'.toAsm.sumAsm Y'.toAsm) ⟶
      AsmCat.ofAsm (twoUnitAsm.{u, v} (A := A))}
    (hfl : ∀ x' : X'.toAsm.carrier, AsmCat.hom f (Sum.inl x') = Sum.inl PUnit.unit)
    (s : PullbackCone f (AsmCat.ofHom (unitInr.{u, v} A'))) (z : s.pt.toAsm.carrier) :
    (AsmCat.hom s.fst z).isRight := by
  rcases hfz : AsmCat.hom s.fst z with x' | _
  · cases (show Sum.inl PUnit.unit = Sum.inr (AsmCat.hom s.snd z) from
      (hfl x').symm.trans (extSum_eq hfz))
  · simp

private noncomputable def extSumLeftHom {A' : ElementarySubPCA A} {X' Y' : AsmCat.{u, v} A'}
    {f : AsmCat.ofAsm (A' := A') (X'.toAsm.sumAsm Y'.toAsm) ⟶
      AsmCat.ofAsm (twoUnitAsm.{u, v} (A := A))}
    (hfr : ∀ y' : Y'.toAsm.carrier, AsmCat.hom f (Sum.inr y') = Sum.inr PUnit.unit)
    (s : PullbackCone f (AsmCat.ofHom (unitInl.{u, v} A'))) : s.pt ⟶ X' :=
  AsmCat.ofHom ⟨fun z ↦ (AsmCat.hom s.fst z).getLeft (extSum_isLeft hfr s z),
    ⟨bCombApp₂ sndComb (AsmCat.hom s.fst).tracker,
      bCombApp₂_mem (sndComb_mem A') (AsmCat.hom s.fst).tracker_mem, fun z _ hq ↦ by
        obtain ⟨_, hp, hps⟩ := (AsmCat.hom s.fst).tracker_realizes hq
        have hl := extSum_isLeft hfr s z
        rcases hs : AsmCat.hom s.fst z with x' | y'
        · rw [hs] at hps; obtain ⟨a, ha, hax⟩ := hps.2
          have hget : (AsmCat.hom s.fst z).getLeft hl = x' := by
            revert hl; rw [hs]; exact fun _ ↦ rfl
          exact ⟨a, mem_papp_bCombApp₂ hp ha, by dsimp only; rw [hget]; exact hax⟩
        · simp [hs] at hl⟩⟩

private lemma sum_inl_extSumLeftHom {A' : ElementarySubPCA A} {X' Y' : AsmCat.{u, v} A'}
    {f : AsmCat.ofAsm (A' := A') (X'.toAsm.sumAsm Y'.toAsm) ⟶
      AsmCat.ofAsm (twoUnitAsm.{u, v} (A := A))}
    (hfr : ∀ y' : Y'.toAsm.carrier, AsmCat.hom f (Sum.inr y') = Sum.inr PUnit.unit)
    (s : PullbackCone f (AsmCat.ofHom (unitInl.{u, v} A'))) (z : s.pt.toAsm.carrier) :
    Sum.inl (AsmCat.hom (extSumLeftHom hfr s) z) = AsmCat.hom s.fst z := by
  have hl := extSum_isLeft hfr s z
  change Sum.inl ((AsmCat.hom s.fst z).getLeft hl) = AsmCat.hom s.fst z
  revert hl; cases AsmCat.hom s.fst z <;> simp

private noncomputable def extSumRightHom {A' : ElementarySubPCA A} {X' Y' : AsmCat.{u, v} A'}
    {f : AsmCat.ofAsm (A' := A') (X'.toAsm.sumAsm Y'.toAsm) ⟶
      AsmCat.ofAsm (twoUnitAsm.{u, v} (A := A))}
    (hfl : ∀ x' : X'.toAsm.carrier, AsmCat.hom f (Sum.inl x') = Sum.inl PUnit.unit)
    (s : PullbackCone f (AsmCat.ofHom (unitInr.{u, v} A'))) : s.pt ⟶ Y' :=
  AsmCat.ofHom ⟨fun z ↦ (AsmCat.hom s.fst z).getRight (extSum_isRight hfl s z),
    ⟨bCombApp₂ sndComb (AsmCat.hom s.fst).tracker,
      bCombApp₂_mem (sndComb_mem A') (AsmCat.hom s.fst).tracker_mem, fun z _ hq ↦ by
        obtain ⟨_, hp, hps⟩ := (AsmCat.hom s.fst).tracker_realizes hq
        have hr := extSum_isRight hfl s z
        rcases hs : AsmCat.hom s.fst z with x' | y'
        · simp [hs] at hr
        · rw [hs] at hps; obtain ⟨b, hb, hby⟩ := hps.2
          have hget : (AsmCat.hom s.fst z).getRight hr = y' := by
            revert hr; rw [hs]; exact fun _ ↦ rfl
          exact ⟨b, mem_papp_bCombApp₂ hp hb, by dsimp only; rw [hget]; exact hby⟩⟩⟩

private lemma sum_inr_extSumRightHom {A' : ElementarySubPCA A} {X' Y' : AsmCat.{u, v} A'}
    {f : AsmCat.ofAsm (A' := A') (X'.toAsm.sumAsm Y'.toAsm) ⟶
      AsmCat.ofAsm (twoUnitAsm.{u, v} (A := A))}
    (hfl : ∀ x' : X'.toAsm.carrier, AsmCat.hom f (Sum.inl x') = Sum.inl PUnit.unit)
    (s : PullbackCone f (AsmCat.ofHom (unitInr.{u, v} A'))) (z : s.pt.toAsm.carrier) :
    Sum.inr (AsmCat.hom (extSumRightHom hfl s) z) = AsmCat.hom s.fst z := by
  have hr := extSum_isRight hfl s z
  change Sum.inr ((AsmCat.hom s.fst z).getRight hr) = AsmCat.hom s.fst z
  revert hr; cases AsmCat.hom s.fst z <;> simp

private lemma mem_papp_extBranch (r₀ r₁ rF q w th₀ th₁ : A) {m : ℕ} (h01 : m = 0 ∨ m = 1)
    (hfm : pappPart (Part.some fstComb) (pappPart (Part.some rF) (Part.some q)) =
      Part.some (numeral m))
    (h₀ : th₀ ∈ (extBranchThunk r₀).eval ![q]) (h₁ : th₁ ∈ (extBranchThunk r₁).eval ![q])
    (hw : (m = 0 → w ∈ papp th₀ iComb) ∧ (m = 1 → w ∈ papp th₁ iComb)) :
    w ∈ (PCATerm.app (.app (.app (.const branchZeroComb)
      (.app (.const fstComb) (.app (.const rF) (.var 0)))) (extBranchThunk r₀))
      (extBranchThunk r₁)).eval ![q] := by
  have hbr : w ∈ papp₃ branchZeroComb (numeral m) th₀ th₁ := by
    rcases h01 with rfl | rfl
    · exact mem_papp₃_branchZeroComb_zero (hw.1 rfl)
    · exact mem_papp₃_branchZeroComb_succ (hw.2 rfl)
  obtain ⟨u₂, hu₂, hwu⟩ := mem_papp₃_iff.mp hbr; obtain ⟨u₁, hu₁, hu₁₂⟩ := mem_papp₂_iff.mp hu₂
  simp only [PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var, Matrix.cons_val_zero]
  rw [hfm, pappPart_some_some]
  exact mem_pappPart_iff.mpr ⟨u₂, mem_pappPart_iff.mpr ⟨u₁, hu₁, th₀, h₀, hu₁₂⟩, th₁, h₁, hwu⟩

private noncomputable def extVanKampenDescFun {A' : ElementarySubPCA A} {Z P : AsmCat.{u, v} A'}
    (f : Z ⟶ AsmCat.ofAsm (twoUnitAsm.{u, v} (A := A)))
    (inl : AsmCat.ofAsm (pbAsm (AsmCat.hom f) (unitInl.{u, v} A')) ⟶ P)
    (inr : AsmCat.ofAsm (pbAsm (AsmCat.hom f) (unitInr.{u, v} A')) ⟶ P)
    (z : Z.toAsm.carrier) : P.toAsm.carrier := by
  classical
  exact if h : AsmCat.hom f z = Sum.inl PUnit.unit then AsmCat.hom inl ⟨(z, PUnit.unit), h⟩
  else AsmCat.hom inr ⟨(z, PUnit.unit), by
    rcases hfz : AsmCat.hom f z with u | u <;> cases u
    · exact absurd hfz h
    · rfl⟩

private lemma extVanKampenDescFun_inl {A' : ElementarySubPCA A} {Z P : AsmCat.{u, v} A'}
    (f : Z ⟶ AsmCat.ofAsm (twoUnitAsm.{u, v} (A := A)))
    (inl : AsmCat.ofAsm (pbAsm (AsmCat.hom f) (unitInl.{u, v} A')) ⟶ P)
    (inr : AsmCat.ofAsm (pbAsm (AsmCat.hom f) (unitInr.{u, v} A')) ⟶ P)
    {z : Z.toAsm.carrier} (hz : AsmCat.hom f z = Sum.inl PUnit.unit) :
    extVanKampenDescFun f inl inr z = AsmCat.hom inl ⟨(z, PUnit.unit), hz⟩ := by
  classical
  dsimp only [extVanKampenDescFun]; split_ifs with h
  · rfl
  · exact absurd hz h

private lemma extVanKampenDescFun_inr {A' : ElementarySubPCA A} {Z P : AsmCat.{u, v} A'}
    (f : Z ⟶ AsmCat.ofAsm (twoUnitAsm.{u, v} (A := A)))
    (inl : AsmCat.ofAsm (pbAsm (AsmCat.hom f) (unitInl.{u, v} A')) ⟶ P)
    (inr : AsmCat.ofAsm (pbAsm (AsmCat.hom f) (unitInr.{u, v} A')) ⟶ P)
    {z : Z.toAsm.carrier} (hz : AsmCat.hom f z = Sum.inr PUnit.unit) :
    extVanKampenDescFun f inl inr z = AsmCat.hom inr ⟨(z, PUnit.unit), hz⟩ := by
  classical
  dsimp only [extVanKampenDescFun]; split_ifs with h
  · cases hz.symm.trans h
  · rfl

private noncomputable def extVanKampenDescHom {A' : ElementarySubPCA A} {Z P : AsmCat.{u, v} A'}
    (f : Z ⟶ AsmCat.ofAsm (twoUnitAsm.{u, v} (A := A)))
    (inl : AsmCat.ofAsm (pbAsm (AsmCat.hom f) (unitInl.{u, v} A')) ⟶ P)
    (inr : AsmCat.ofAsm (pbAsm (AsmCat.hom f) (unitInr.{u, v} A')) ⟶ P) : Z ⟶ P :=
  AsmCat.ofHom ⟨extVanKampenDescFun f inl inr,
    ⟨abst₁ (.app (.app (.app (.const branchZeroComb)
      (.app (.const fstComb) (.app (.const (AsmCat.hom f).tracker) (.var 0))))
      (extBranchThunk (AsmCat.hom inl).tracker)) (extBranchThunk (AsmCat.hom inr).tracker)),
      abst₁_mem ⟨⟨⟨branchZeroComb_mem A', fstComb_mem A', (AsmCat.hom f).tracker_mem, trivial⟩,
        PCATerm.constsIn_abstractLast
          ⟨(AsmCat.hom inl).tracker_mem, ⟨pairComb_mem A', trivial⟩, A'.kComb_mem⟩⟩,
        PCATerm.constsIn_abstractLast
          ⟨(AsmCat.hom inr).tracker_mem, ⟨pairComb_mem A', trivial⟩, A'.kComb_mem⟩⟩,
      fun z q hq ↦ by
      obtain ⟨p, hp, hfp⟩ := (AsmCat.hom f).tracker_realizes hq
      rcases hfz : AsmCat.hom f z with u | u <;> cases u <;> rw [hfz] at hfp <;>
        rcases hfp with ⟨hm, _⟩
      · obtain ⟨w, hw, hws⟩ := (AsmCat.hom inl).tracker_realizes
          (realizes_pbAsm_pair (p := ⟨(z, PUnit.unit), hfz⟩) hq trivial)
        obtain ⟨th₀, h₀, hw₀⟩ := mem_papp_extBranchThunk hw
        obtain ⟨th₁, h₁⟩ := Part.dom_iff_mem.mp (PCATerm.dom_eval_abstractLast _ ![q])
        exact ⟨w, mem_papp_abst₁ (mem_papp_extBranch _ _ _ q w th₀ th₁ (Or.inl rfl)
          (by rw [pappPart_some_some, Part.eq_some_iff.mpr hp, pappPart_some_some, hm]) h₀ h₁
          ⟨fun _ ↦ hw₀, fun h ↦ by omega⟩),
            by rw [extVanKampenDescFun_inl f inl inr hfz]; exact hws⟩
      · obtain ⟨w, hw, hws⟩ := (AsmCat.hom inr).tracker_realizes
          (realizes_pbAsm_pair (p := ⟨(z, PUnit.unit), hfz⟩) hq trivial)
        obtain ⟨th₀, h₀⟩ := Part.dom_iff_mem.mp (PCATerm.dom_eval_abstractLast _ ![q])
        obtain ⟨th₁, h₁, hw₁⟩ := mem_papp_extBranchThunk hw
        exact ⟨w, mem_papp_abst₁ (mem_papp_extBranch _ _ _ q w th₀ th₁ (Or.inr rfl)
          (by rw [pappPart_some_some, Part.eq_some_iff.mpr hp, pappPart_some_some, hm]) h₀ h₁
          ⟨fun h ↦ by omega, fun _ ↦ hw₁⟩),
            by rw [extVanKampenDescFun_inr f inl inr hfz]; exact hws⟩⟩⟩

/-- `AsmCat.{u, v} A'` is a finitary extensive category. -/
theorem asmCatFinitaryExtensive (A' : ElementarySubPCA A) :
    FinitaryExtensive (AsmCat.{u, v} A') := by
  have := asmCatHasFiniteLimits.{u, v} A'; have := asmCatHasFiniteCoproducts.{u, v} A'
  let T := AsmCat.ofAsm (A' := A') (Assembly.unitAsm.{u, v} A)
  let c₀ := BinaryCofan.mk (AsmCat.ofHom (unitInl.{u, v} A')) (AsmCat.ofHom (unitInr.{u, v} A'))
  rw [finitaryExtensive_iff_of_isTerminal (AsmCat.{u, v} A') T (isTerminalUnitAsm A') c₀
    (isColimitSumAsm A' T T)]
  refine BinaryCofan.isVanKampen_mk c₀
    (fun X Y ↦ BinaryCofan.mk (AsmCat.ofHom (Assembly.inlHom A' X.toAsm Y.toAsm))
      (AsmCat.ofHom (Assembly.inrHom A' X.toAsm Y.toAsm)))
    (isColimitSumAsm A') (fun f g ↦ (isPullbackPbAsm f g).cone)
    (fun f g ↦ (isPullbackPbAsm f g).isLimit) (fun {X' Y'} _ _ f hX hY ↦ ?_) (fun {Z} f ↦ ?_)
  · have hfl : ∀ x', AsmCat.hom f (Sum.inl x') = Sum.inl PUnit.unit := fun x' ↦
      (DFunLike.congr_fun (congrArg AsmCat.hom hX) x').symm
    have hfr : ∀ y', AsmCat.hom f (Sum.inr y') = Sum.inr PUnit.unit := fun y' ↦
      (DFunLike.congr_fun (congrArg AsmCat.hom hY) y').symm
    refine ⟨⟨⟨hX.symm⟩, ⟨PullbackCone.IsLimit.mk _ (extSumLeftHom hfr)
      (fun s ↦ ConcreteCategory.ext (AssemblyHom.ext fun z ↦ sum_inl_extSumLeftHom hfr s z))
      (fun _ ↦ ConcreteCategory.ext (by ext; rfl))
      (fun s m hm _ ↦ ConcreteCategory.ext (AssemblyHom.ext fun z ↦ Sum.inl.inj
        ((DFunLike.congr_fun (congrArg AsmCat.hom hm) z).trans
          (sum_inl_extSumLeftHom hfr s z).symm)))⟩⟩,
      ⟨⟨hY.symm⟩, ⟨PullbackCone.IsLimit.mk _ (extSumRightHom hfl)
      (fun s ↦ ConcreteCategory.ext (AssemblyHom.ext fun z ↦ sum_inr_extSumRightHom hfl s z))
      (fun _ ↦ ConcreteCategory.ext (by ext; rfl))
      (fun s m hm _ ↦ ConcreteCategory.ext (AssemblyHom.ext fun z ↦ Sum.inr.inj
        ((DFunLike.congr_fun (congrArg AsmCat.hom hm) z).trans
          (sum_inr_extSumRightHom hfl s z).symm)))⟩⟩⟩
  · refine BinaryCofan.isColimitMk (fun s ↦ extVanKampenDescHom f s.inl s.inr)
      (fun s ↦ ConcreteCategory.ext (AssemblyHom.ext fun p ↦ by
        exact extVanKampenDescFun_inl f s.inl s.inr p.2))
      (fun s ↦ ConcreteCategory.ext (AssemblyHom.ext fun p ↦ by
        exact extVanKampenDescFun_inr f s.inl s.inr p.2))
      (fun s m hm₁ hm₂ ↦ ConcreteCategory.ext (AssemblyHom.ext fun z ↦ by
        change AsmCat.hom m z = extVanKampenDescFun f s.inl s.inr z
        rcases hfz : AsmCat.hom f z with u | u <;> cases u
        · rw [extVanKampenDescFun_inl f s.inl s.inr hfz]
          exact DFunLike.congr_fun (congrArg AsmCat.hom hm₁) ⟨(z, PUnit.unit), hfz⟩
        · rw [extVanKampenDescFun_inr f s.inl s.inr hfz]
          exact DFunLike.congr_fun (congrArg AsmCat.hom hm₂) ⟨(z, PUnit.unit), hfz⟩))

/-- `AsmCat.{u, v} A'` is a Heyting category. -/
theorem asmCatIsHeytingCategory (A' : ElementarySubPCA A) :
    @IsHeytingCategory (AsmCat.{u, v} A') _ (asmCatRegular A')
      (asmCatHasFiniteCoproducts A') (asmCatInitialMonoClass A') :=
  @isHeytingCategory_of_finitaryExtensive_of_isLocallyCartesianClosed
    (AsmCat.{u, v} A') _ (asmCatChosenPullbacks A') (asmCatRegular A')
    (asmCatFinitaryExtensive A') (asmCatIsLocallyCartesianClosed A')

end ExtensiveAndHeyting

section RealizabilityTriposSection

variable {A : Type u} [PartialCombinatoryAlgebra A]

private def nablaPred {α : Type u} (P : α → Set A) : RzPred (Assembly.nabla A α) := ⟨P⟩

/-- Existential quantification on realizability predicates over `Assembly.nabla A X`. -/
@[expose] def exPred {X Y : Type u} (f : X → Y) (φ : RzPred (Assembly.nabla A X)) :
    RzPred (Assembly.nabla A Y) where
  toFun y := {r : A | ∃ x : X, f x = y ∧ r ∈ φ x}

@[grind =] lemma mem_exPred_iff {X Y : Type u} (f : X → Y)
    (φ : RzPred (Assembly.nabla A X)) {y : Y} {r : A} :
    r ∈ exPred f φ y ↔ ∃ x : X, f x = y ∧ r ∈ φ x := Iff.rfl

/-- Thunked universal quantification on realizability predicates over `Assembly.nabla A X`. -/
@[expose] def faPred {X Y : Type u} (f : X → Y) (φ : RzPred (Assembly.nabla A X)) :
    RzPred (Assembly.nabla A Y) where
  toFun y := {u : A | ∀ x : X, f x = y → ∃ w ∈ papp u kComb, w ∈ φ x}

@[grind =] lemma mem_faPred_iff {X Y : Type u} (f : X → Y)
    (φ : RzPred (Assembly.nabla A X)) {y : Y} {u : A} :
    u ∈ faPred f φ y ↔ ∀ x : X, f x = y → ∃ w ∈ papp u kComb, w ∈ φ x := Iff.rfl

private lemma entails_exPred_iff {A' : ElementarySubPCA A} {X Y : Type u} (f : X → Y)
    (φ : RzPred (Assembly.nabla A X)) (ψ : RzPred (Assembly.nabla A Y)) :
    (exPred f φ).Entails A' ψ ↔ φ.Entails A' (ψ.reindex (Assembly.nablaMap A' f)) := by
  simp only [RzPred.entails_iff, RzPred.reindex_apply]
  exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨r, hr, fun x s _ t ht ↦ h (f x) s trivial t ⟨x, rfl, ht⟩⟩,
    fun ⟨r, hr, h⟩ ↦ ⟨r, hr, fun y s _ t ⟨x, hfx, ht⟩ ↦ hfx ▸ h x s trivial t ht⟩⟩

private lemma entails_faPred_iff {A' : ElementarySubPCA A} {X Y : Type u} (f : X → Y)
    (ψ : RzPred (Assembly.nabla A Y)) (φ : RzPred (Assembly.nabla A X)) :
    ψ.Entails A' (faPred f φ) ↔ (ψ.reindex (Assembly.nablaMap A' f)).Entails A' φ := by
  simp only [RzPred.entails_iff, RzPred.reindex_apply]
  refine ⟨fun ⟨r, hr, h⟩ ↦ ?_, fun ⟨r, hr, h⟩ ↦ ?_⟩
  · let t : PCATerm A 2 := .app (.app (.app (.const r) (.var 0)) (.var 1)) (.const kComb)
    refine ⟨abst₂ t, abst₂_mem ⟨⟨⟨hr, trivial⟩, trivial⟩, A'.kComb_mem⟩, fun x s _ u hu ↦ ?_⟩
    obtain ⟨v, hv, hvf⟩ := h (f x) s trivial u hu; obtain ⟨w, hw, hwφ⟩ := hvf x rfl
    exact ⟨w, mem_papp₂_abst₂ (mem_eval_app (mem_eval_app₂ (Part.mem_some r)
      (Part.mem_some s) (Part.mem_some u) hv) (Part.mem_some kComb) hw), hwφ⟩
  · let t : PCATerm A 3 := .app (.app (.const r) (.var 0)) (.var 1)
    refine ⟨abst₃ t, abst₃_mem ⟨⟨hr, trivial⟩, trivial⟩, fun y s _ u hu ↦
      ⟨abst₃App₂ t s u, by simp [papp₂_abst₃], fun x hfx ↦ ?_⟩⟩
    rw [← hfx] at hu; obtain ⟨w, hw, hwφ⟩ := h x s trivial u hu
    exact ⟨w, mem_papp_abst₃App₂ (mem_eval_app₂ (Part.mem_some r) (Part.mem_some s)
      (Part.mem_some u) hw), hwφ⟩

private lemma exPred_mono {A' : ElementarySubPCA A} {X Y : Type u} (f : X → Y)
    {φ₁ φ₂ : RzPred (Assembly.nabla A X)} (h : φ₁.Entails A' φ₂) :
    (exPred f φ₁).Entails A' (exPred f φ₂) := by
  obtain ⟨r, hr, hφ⟩ := RzPred.entails_iff.mp h
  exact RzPred.entails_iff.mpr ⟨r, hr, fun _ s _ t ⟨x, hfx, hx⟩ ↦
    let ⟨w, hw, hwφ⟩ := hφ x s trivial t hx; ⟨w, hw, x, hfx, hwφ⟩⟩

private lemma faPred_mono {A' : ElementarySubPCA A} {X Y : Type u} (f : X → Y)
    {φ₁ φ₂ : RzPred (Assembly.nabla A X)} (h : φ₁.Entails A' φ₂) :
    (faPred f φ₁).Entails A' (faPred f φ₂) := by
  rw [RzPred.entails_iff] at h ⊢; obtain ⟨r, hr, hφ⟩ := h
  let t : PCATerm A 3 := .app (.app (.const r) (.const kComb)) (.app (.var 1) (.const kComb))
  refine ⟨abst₃ t, abst₃_mem ⟨⟨hr, A'.kComb_mem⟩, trivial, A'.kComb_mem⟩, fun y s _ u hu ↦
    ⟨abst₃App₂ t s u, by simp [papp₂_abst₃], fun x hfx ↦ ?_⟩⟩
  obtain ⟨v, hv, hvφ⟩ := hu x hfx; obtain ⟨w, hw, hwφ⟩ := hφ x kComb trivial v hvφ
  exact ⟨w, mem_papp_abst₃App₂ (mem_eval_app₂ (Part.mem_some r) (Part.mem_some kComb)
    (mem_eval_app (Part.mem_some u) (Part.mem_some kComb) hv) hw), hwφ⟩

/-- The realizability set-based tripos $\mathrm{Pred}_{A'}(\nabla -)$ over `Type u` with generic
predicate `id` on `Set A`. -/
@[expose] noncomputable def realizabilitySetTripos (A' : ElementarySubPCA A) :
    SetTripos.{u, u} where
  toHyperdoctrine :=
    { fiber := fun X ↦ RzPredQuot A' (Assembly.nabla A X)
      instHeytingAlgebra := fun _ ↦ inferInstance
      reindex := fun f ↦ RzPredQuot.reindexHom (Assembly.nablaMap A' f)
      reindex_id := fun _ q ↦ RzPredQuot.inductionOn q fun φ ↦ by
        change RzPredQuot.reindexHom _ (RzPredQuot.mk A' φ) = RzPredQuot.mk A' φ
        rw [RzPredQuot.reindexHom_mk]; congr 1
        exact RzPred.ext_apply fun _ ↦ RzPred.reindex_apply _ _ _
      reindex_comp := fun _ _ q ↦ RzPredQuot.inductionOn q fun φ ↦ by
        change RzPredQuot.reindexHom _ (RzPredQuot.mk A' φ) =
          RzPredQuot.reindexHom _ (RzPredQuot.reindexHom _ (RzPredQuot.mk A' φ))
        simp only [RzPredQuot.reindexHom_mk]; congr 1
        exact RzPred.ext_apply fun _ ↦ by simp only [RzPred.reindex_apply]; rfl
      existsQuant := fun f ↦ Quotient.lift (fun φ ↦ RzPredQuot.mk A' (exPred f φ)) fun _ _ h ↦ by
        change (rzPredSetoid A' _).r _ _ at h; rw [rzPredSetoid_r, RzPred.rzEquiv_iff] at h
        exact Quotient.sound (rzPredSetoid_r.mpr (RzPred.rzEquiv_iff.mpr
          ⟨exPred_mono f h.1, exPred_mono f h.2⟩))
      gc_exists := fun f q₁ q₂ ↦ RzPredQuot.inductionOn₂ q₁ q₂ fun φ ψ ↦ by
        change RzPredQuot.mk A' (exPred f φ) ≤ RzPredQuot.mk A' ψ ↔
          RzPredQuot.mk A' φ ≤ RzPredQuot.reindexHom (Assembly.nablaMap A' f) (RzPredQuot.mk A' ψ)
        rw [RzPredQuot.reindexHom_mk, RzPredQuot.mk_le_mk_iff, RzPredQuot.mk_le_mk_iff]
        exact entails_exPred_iff f φ ψ
      forallQuant := fun f ↦ Quotient.lift (fun φ ↦ RzPredQuot.mk A' (faPred f φ)) fun _ _ h ↦ by
        change (rzPredSetoid A' _).r _ _ at h; rw [rzPredSetoid_r, RzPred.rzEquiv_iff] at h
        exact Quotient.sound (rzPredSetoid_r.mpr (RzPred.rzEquiv_iff.mpr
          ⟨faPred_mono f h.1, faPred_mono f h.2⟩))
      gc_forall := fun f q₁ q₂ ↦ RzPredQuot.inductionOn₂ q₁ q₂ fun ψ φ ↦ by
        change RzPredQuot.reindexHom (Assembly.nablaMap A' f) (RzPredQuot.mk A' ψ) ≤
            RzPredQuot.mk A' φ ↔ RzPredQuot.mk A' ψ ≤ RzPredQuot.mk A' (faPred f φ)
        rw [RzPredQuot.reindexHom_mk, RzPredQuot.mk_le_mk_iff, RzPredQuot.mk_le_mk_iff]
        exact (entails_faPred_iff f ψ φ).symm }
  hasFrobenius := fun X Y f q₁ q₂ ↦ RzPredQuot.inductionOn₂ q₁ q₂ fun φ ψ ↦ by
    have hlhs : RzPredQuot.mk A' φ ⊓
        RzPredQuot.reindexHom (Assembly.nablaMap A' f) (RzPredQuot.mk A' ψ) =
        RzPredQuot.mk A' (φ.andPred (ψ.reindex (Assembly.nablaMap A' f))) := by
      rw [RzPredQuot.reindexHom_mk, ← RzPredQuot.mk_andPred]
    refine Eq.trans (congrArg _ hlhs) ?_
    change RzPredQuot.mk A' (exPred f (φ.andPred (ψ.reindex (Assembly.nablaMap A' f)))) =
      RzPredQuot.mk A' (exPred f φ) ⊓ RzPredQuot.mk A' ψ
    rw [← RzPredQuot.mk_andPred]; congr 1; apply RzPred.ext_apply; intro y; ext r
    change (∃ x : (Assembly.nabla A X).carrier, f x = y ∧
        r ∈ (φ.andPred (ψ.reindex (Assembly.nablaMap A' f))).toFun x) ↔
      r ∈ ((exPred f φ).andPred ψ).toFun (y : (Assembly.nabla A Y).carrier)
    simp only [RzPred.mem_andPred_iff]
    exact ⟨fun ⟨x, hfx, ⟨u, hu, hux⟩, ⟨v, hv, hvx⟩⟩ ↦ ⟨⟨u, hu, x, hfx, hux⟩,
        ⟨v, hv, hfx ▸ (RzPred.reindex_apply (Assembly.nablaMap A' f) ψ
          (x : (Assembly.nabla A X).carrier)).symm ▸ hvx⟩⟩,
      fun ⟨⟨u, hu, x, hfx, hux⟩, ⟨v, hv, hvy⟩⟩ ↦ ⟨x, hfx, ⟨u, hu, hux⟩,
        ⟨v, hv, (RzPred.reindex_apply (Assembly.nablaMap A' f) ψ
          (x : (Assembly.nabla A X).carrier)) ▸ (hfx.symm ▸ hvy)⟩⟩⟩
  hasPullbackBeckChevalley := fun {W X _ Y} g' f' f g h ↦
    ⟨fun q ↦ RzPredQuot.inductionOn q fun φ ↦ by
      have hrhs : RzPredQuot.reindexHom (Assembly.nablaMap A' g') (RzPredQuot.mk A' φ) =
          RzPredQuot.mk A' (φ.reindex (Assembly.nablaMap A' g')) := RzPredQuot.reindexHom_mk _ _
      refine Eq.trans ?_ (congrArg _ hrhs.symm)
      change RzPredQuot.reindexHom (Assembly.nablaMap A' g) (RzPredQuot.mk A' (exPred f φ)) =
        RzPredQuot.mk A' (exPred f' (φ.reindex (Assembly.nablaMap A' g')))
      rw [RzPredQuot.reindexHom_mk]; congr 1; apply RzPred.ext_apply; intro y'; ext r
      obtain ⟨hcomm, _, hex⟩ := (Types.isPullback_iff g' f f' g).mp h
      rw [RzPred.reindex_apply]
      change (∃ x, f x = (Assembly.nablaMap A' g) y' ∧ r ∈ φ.toFun x) ↔
        ∃ w, f' w = y' ∧ r ∈ (φ.reindex (Assembly.nablaMap A' g')).toFun w
      refine ⟨fun ⟨x, hfx, hx⟩ ↦ let ⟨w, hgw, hfw⟩ := hex x y' hfx; ⟨w, hfw,
          (RzPred.reindex_apply (Assembly.nablaMap A' g') φ
            (w : (Assembly.nabla A W).carrier)) ▸ hgw.symm ▸ hx⟩,
        fun ⟨w, hfw, hw⟩ ↦ ⟨g' w,
          ((types_comp_apply g' f w).symm.trans ((congrArg (fun (k : W ⟶ Y) ↦ k w) hcomm).trans
            (types_comp_apply f' g w))).trans (congrArg (ConcreteCategory.hom g) hfw),
          (RzPred.reindex_apply (Assembly.nablaMap A' g') φ
            (w : (Assembly.nabla A W).carrier)).symm ▸ hw⟩⟩⟩
  genericCarrier := Set A
  genericPred := RzPredQuot.mk A' ⟨_root_.id⟩
  classifies := fun {X} q ↦ RzPredQuot.inductionOn q fun φ ↦ ⟨fun x : X ↦ φ x, by
    change RzPredQuot.reindexHom (Assembly.nablaMap A' (TypeCat.ofHom fun x : X ↦ φ x))
      (RzPredQuot.mk A' ⟨_root_.id⟩) = RzPredQuot.mk A' φ
    rw [RzPredQuot.reindexHom_mk]; congr 1
    exact RzPred.ext_apply fun _ ↦ RzPred.reindex_apply _ _ _⟩

lemma realizabilitySetTripos_fiber (A' : ElementarySubPCA A) (X : Type u) :
    (realizabilitySetTripos A').fiber X = RzPredQuot A' (Assembly.nabla A X) := rfl

@[simp] lemma realizabilitySetTripos_subst_mk (A' : ElementarySubPCA A) {X Y : Type u}
    (f : X → Y) (φ : RzPred (Assembly.nabla A Y)) :
    (realizabilitySetTripos A').subst f (RzPredQuot.mk A' φ) =
      RzPredQuot.mk A' (φ.reindex (Assembly.nablaMap A' f)) :=
  RzPredQuot.reindexHom_mk _ _

@[simp] lemma realizabilitySetTripos_ex_mk (A' : ElementarySubPCA A) {X Y : Type u}
    (f : X → Y) (φ : RzPred (Assembly.nabla A X)) :
    (realizabilitySetTripos A').ex f (RzPredQuot.mk A' φ) = RzPredQuot.mk A' (exPred f φ) := rfl

@[simp] lemma realizabilitySetTripos_fa_mk (A' : ElementarySubPCA A) {X Y : Type u}
    (f : X → Y) (φ : RzPred (Assembly.nabla A X)) :
    (realizabilitySetTripos A').fa f (RzPredQuot.mk A' φ) = RzPredQuot.mk A' (faPred f φ) := rfl

end RealizabilityTriposSection

section TriposSetEmbedding

variable {A : Type u} [PartialCombinatoryAlgebra A]

private lemma exists_unary_of_nabla_entails {A' : ElementarySubPCA A} {α : Type u} {P : α → Set A}
    {Q : α → A → Prop}
    (h : ∃ r ∈ A', ∀ (x : α) (s : A), (Assembly.nabla A α).Realizes s x →
      ∀ u ∈ P x, ∃ v ∈ papp₂ r s u, Q x v) :
    ∃ f ∈ A', ∀ x, ∀ u ∈ P x, ∃ v ∈ papp f u, Q x v := by
  by_cases hne : ∃ x, ∃ u, u ∈ P x
  · obtain ⟨r, hr, hrp⟩ := h; obtain ⟨x₀, u₀, hu₀⟩ := hne
    obtain ⟨v₀, hv₀, _⟩ := hrp x₀ kComb trivial u₀ hu₀; obtain ⟨f, hf, _⟩ := mem_papp₂_iff.mp hv₀
    refine ⟨f, A'.papp_mem hr A'.kComb_mem hf, fun x u hu ↦ ?_⟩
    obtain ⟨v, hv, hqv⟩ := hrp x kComb trivial u hu
    rw [papp₂_def, Part.eq_some_iff.mpr hf, Part.bind_some] at hv; exact ⟨v, hv, hqv⟩
  · exact ⟨iComb, iComb_mem A', fun x u hu ↦ False.elim (hne ⟨x, u, hu⟩)⟩

private lemma le_subst₂_of {A' : ElementarySubPCA A} {α β₁ β₂ : Type u} (f₁ : α → β₁)
    (f₂ : α → β₂) (φ : RzPred (Assembly.nabla A α)) (ψ₁ : RzPred (Assembly.nabla A β₁))
    (ψ₂ : RzPred (Assembly.nabla A β₂)) :
    (φ.Entails A' ((ψ₁.reindex (Assembly.nablaMap A' f₁)).andPred
        (ψ₂.reindex (Assembly.nablaMap A' f₂)))) →
      RzPredQuot.mk A' φ ≤ (realizabilitySetTripos A').subst f₁ (RzPredQuot.mk A' ψ₁) ⊓
        (realizabilitySetTripos A').subst f₂ (RzPredQuot.mk A' ψ₂) := by
  rw [realizabilitySetTripos_subst_mk, realizabilitySetTripos_subst_mk]
  change _ → RzPredQuot.mk A' _ ≤ RzPredQuot.mk A' _ ⊓ RzPredQuot.mk A' _
  rw [← RzPredQuot.mk_andPred, RzPredQuot.mk_le_mk_iff]; exact id

@[reducible] private def rtObjToTriposSetObj {A' : ElementarySubPCA A} (X : RTObj.{u, u} A') :
    TriposSet (realizabilitySetTripos A') where
  carrier := X.carrier
  rel := RzPredQuot.mk A' (nablaPred fun p ↦ X.eqRel p.1 p.2)
  symm := by
    rw [realizabilitySetTripos_subst_mk]
    change RzPredQuot.mk A' _ ≤ RzPredQuot.mk A' (nablaPred fun p : X.carrier × X.carrier ↦ _)
    rw [RzPredQuot.mk_le_mk_iff, RzPred.entails_iff]
    refine ⟨kApp X.symmComb, A'.kApp_mem X.symmComb_mem, fun p _ _ t ht ↦ ?_⟩
    rw [RzPred.reindex_apply] at ht; obtain ⟨q, hq, hqp⟩ := X.symm_eqRel ht
    exact ⟨q, by simpa [papp₂_def, papp_kApp] using hq, hqp⟩
  trans := by
    rw [realizabilitySetTripos_subst_mk, realizabilitySetTripos_subst_mk,
      realizabilitySetTripos_subst_mk]
    change RzPredQuot.mk A' _ ⊓ RzPredQuot.mk A' _ ≤ RzPredQuot.mk A' _
    rw [← RzPredQuot.mk_andPred, RzPredQuot.mk_le_mk_iff, RzPred.entails_iff]
    refine ⟨abst₂ (.app (.app (.const X.transComb) (.app (.const fstComb) (.var 1)))
        (.app (.const sndComb) (.var 1))),
      abst₂_mem ⟨⟨X.transComb_mem, fstComb_mem A', trivial⟩, sndComb_mem A', trivial⟩,
      fun _ _ _ u hu ↦ by
        obtain ⟨⟨p, hp, hpt⟩, ⟨q, hq, hqt⟩⟩ := RzPred.mem_andPred_iff.mp hu
        rw [RzPred.reindex_apply] at hpt hqt; obtain ⟨d, hd, hdt⟩ := X.trans_eqRel hpt hqt
        refine ⟨d, mem_papp₂_abst₂ (mem_eval_app₂ (Part.mem_some X.transComb)
          (mem_eval_capp _ (Part.mem_some u) hp) (mem_eval_capp _ (Part.mem_some u) hq) hd), ?_⟩
        rw [RzPred.reindex_apply]; exact hdt⟩

@[simp] private lemma rtObjToTriposSetObj_carrier {A' : ElementarySubPCA A}
    (X : RTObj.{u, u} A') : (rtObjToTriposSetObj X).carrier = X.carrier := rfl

@[simp] private lemma rtObjToTriposSetObj_rel {A' : ElementarySubPCA A} (X : RTObj.{u, u} A') :
    (rtObjToTriposSetObj X).rel = RzPredQuot.mk A' (nablaPred fun p ↦ X.eqRel p.1 p.2) := rfl

private lemma rtObjToTriposSetObj_eqDiag {A' : ElementarySubPCA A} (X : RTObj.{u, u} A') :
    (rtObjToTriposSetObj X).eqDiag = RzPredQuot.mk A' (nablaPred fun x ↦ X.extent x) := by
  rw [TriposSet.eqDiag_def, rtObjToTriposSetObj_rel, realizabilitySetTripos_subst_mk]
  congr 1; exact RzPred.ext_apply fun _ ↦ by rw [RzPred.reindex_apply]; rfl

@[reducible] private def rtFuncRelToTriposRel {A' : ElementarySubPCA A} {X Y : RTObj.{u, u} A'}
    (F : RTFuncRel X Y) : (rtObjToTriposSetObj X).FunctionalRel (rtObjToTriposSetObj Y) where
  rel := RzPredQuot.mk A' (nablaPred fun p ↦ F.rel p.1 p.2)
  strict := by
    rw [rtObjToTriposSetObj_eqDiag, rtObjToTriposSetObj_eqDiag]
    exact le_subst₂_of (Prod.fst : X.carrier × Y.carrier → X.carrier)
      (Prod.snd : X.carrier × Y.carrier → Y.carrier) _ _ _ (RzPred.entails_iff.mpr
      ⟨kApp (pairSplitComb F.strictLeftComb F.strictRightComb),
        A'.kApp_mem (pairSplitComb_mem F.strictLeftComb_mem F.strictRightComb_mem),
        fun _ _ _ u hu ↦ by
          obtain ⟨a, ha, hax⟩ := F.strict_left hu; obtain ⟨b, hb, hby⟩ := F.strict_right hu
          exact ⟨pair a b, by simpa [papp₂_def, papp_kApp] using mem_papp_pairSplitComb ha hb,
            RzPred.mem_andPred_iff.mpr ⟨⟨a, by simp, by rw [RzPred.reindex_apply]; exact hax⟩,
              ⟨b, by simp, by rw [RzPred.reindex_apply]; exact hby⟩⟩⟩⟩)
  relExt := by
    rw [realizabilitySetTripos_subst_mk, realizabilitySetTripos_subst_mk,
      realizabilitySetTripos_subst_mk, realizabilitySetTripos_subst_mk]
    change RzPredQuot.mk A' _ ⊓ RzPredQuot.mk A' _ ⊓ RzPredQuot.mk A' _ ≤ RzPredQuot.mk A' _
    rw [← RzPredQuot.mk_andPred, ← RzPredQuot.mk_andPred, RzPredQuot.mk_le_mk_iff,
      RzPred.entails_iff]
    refine ⟨abst₂ (.app (.app (.app (.const F.extensionalComb)
        (.app (.const X.symmComb) (.app (.const fstComb) (.app (.const fstComb) (.var 1)))))
        (.app (.const sndComb) (.var 1))) (.app (.const sndComb) (.app (.const fstComb) (.var 1)))),
      abst₂_mem ⟨⟨⟨F.extensionalComb_mem, X.symmComb_mem, fstComb_mem A', fstComb_mem A',
        trivial⟩, sndComb_mem A', trivial⟩, sndComb_mem A', fstComb_mem A', trivial⟩,
      fun _ _ _ r hr ↦ ?_⟩
    simp only [RzPred.mem_andPred_iff] at hr
    obtain ⟨⟨u₁₂, hu₁₂, ⟨p₀, hp₀, hpx⟩, ⟨u, hu, huf⟩⟩, ⟨q, hq, hqy⟩⟩ := hr
    rw [RzPred.reindex_apply] at hpx huf hqy
    obtain ⟨p, hp, hpx'⟩ := X.symm_eqRel hpx; obtain ⟨d, hd, hdf⟩ := F.extensional hpx' hqy huf
    obtain ⟨v₂, hv₂, hvd⟩ := mem_papp₃_iff.mp hd; obtain ⟨v₁, hv₁, hv₁₂⟩ := mem_papp₂_iff.mp hv₂
    refine ⟨d, mem_papp₂_abst₂ (mem_eval_app (mem_eval_app (mem_eval_app (Part.mem_some _)
      (mem_eval_capp _ (mem_eval_capp _ (mem_eval_capp _ (Part.mem_some r) hu₁₂) hp₀) hp) hv₁)
      (mem_eval_capp _ (Part.mem_some r) hq) hv₁₂)
      (mem_eval_capp _ (mem_eval_capp _ (Part.mem_some r) hu₁₂) hu) hvd), ?_⟩
    rw [RzPred.reindex_apply]; exact hdf
  singleValued := by
    rw [realizabilitySetTripos_subst_mk, realizabilitySetTripos_subst_mk,
      realizabilitySetTripos_subst_mk]
    change RzPredQuot.mk A' _ ⊓ RzPredQuot.mk A' _ ≤ RzPredQuot.mk A' _
    rw [← RzPredQuot.mk_andPred, RzPredQuot.mk_le_mk_iff, RzPred.entails_iff]
    refine ⟨abst₂ (.app (.app (.const F.singleValuedComb) (.app (.const fstComb) (.var 1)))
        (.app (.const sndComb) (.var 1))),
      abst₂_mem ⟨⟨F.singleValuedComb_mem, fstComb_mem A', trivial⟩, sndComb_mem A', trivial⟩,
      fun _ _ _ r hr ↦ ?_⟩
    rw [RzPred.mem_andPred_iff] at hr; obtain ⟨⟨u, hu, huf⟩, ⟨v, hv, hvf⟩⟩ := hr
    rw [RzPred.reindex_apply] at huf hvf; obtain ⟨d, hd, hdy⟩ := F.singleValued huf hvf
    refine ⟨d, mem_papp₂_abst₂ (mem_eval_app₂ (Part.mem_some F.singleValuedComb)
      (mem_eval_capp _ (Part.mem_some r) hu) (mem_eval_capp _ (Part.mem_some r) hv) hd), ?_⟩
    rw [RzPred.reindex_apply]; exact hdy
  total := by
    rw [rtObjToTriposSetObj_eqDiag]
    change RzPredQuot.mk A' (nablaPred fun x : X.carrier ↦ X.extent x) ≤
      (realizabilitySetTripos A').ex (Prod.fst : X.carrier × Y.carrier → X.carrier)
        (RzPredQuot.mk A' (nablaPred fun p ↦ F.rel p.1 p.2))
    rw [realizabilitySetTripos_ex_mk, RzPredQuot.mk_le_mk_iff, RzPred.entails_iff]
    refine ⟨kApp F.totalComb, A'.kApp_mem F.totalComb_mem, fun x _ _ _ hp ↦ ?_⟩
    obtain ⟨y, u, hu, huf⟩ := F.total hp
    exact ⟨u, by simpa [papp₂_def, papp_kApp] using hu, ⟨(x, y), rfl, huf⟩⟩

@[simp] private lemma rtFuncRelToTriposRel_rel {A' : ElementarySubPCA A} {X Y : RTObj.{u, u} A'}
    (F : RTFuncRel X Y) :
    (rtFuncRelToTriposRel F).rel = RzPredQuot.mk A' (nablaPred fun p ↦ F.rel p.1 p.2) := rfl

private lemma rtFuncRel_entails_iff_mk_eq {A' : ElementarySubPCA A} {X Y : RTObj.{u, u} A'}
    (F G : RTFuncRel X Y) :
    F.Entails G ↔
      RzPredQuot.mk A' (nablaPred fun p : X.carrier × Y.carrier ↦ F.rel p.1 p.2) =
        RzPredQuot.mk A' (nablaPred fun p : X.carrier × Y.carrier ↦ G.rel p.1 p.2) := by
  rw [RzPredQuot.mk_eq_mk_iff, RzPred.rzEquiv_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, _⟩ ↦ ?_⟩
  · obtain ⟨r, hr, hrp⟩ := RTFuncRel.entails_iff.mp h; rw [RzPred.entails_iff]
    exact ⟨kApp r, A'.kApp_mem hr, fun p _ _ u hu ↦
      let ⟨v, hv, hvg⟩ := hrp p.1 p.2 u hu; ⟨v, by simpa [papp₂_def, papp_kApp] using hv, hvg⟩⟩
  · obtain ⟨r, hr, hrp⟩ := RTFuncRel.entails_iff.mp (RTFuncRel.entails_comm.mp h)
    rw [RzPred.entails_iff]
    exact ⟨kApp r, A'.kApp_mem hr, fun p _ _ u hu ↦
      let ⟨v, hv, hvf⟩ := hrp p.1 p.2 u hu; ⟨v, by simpa [papp₂_def, papp_kApp] using hv, hvf⟩⟩
  · rw [RzPred.entails_iff] at h₁; obtain ⟨f, hf, hfp⟩ := exists_unary_of_nabla_entails h₁
    exact RTFuncRel.entails_iff.mpr ⟨f, hf, fun x y u hu ↦ hfp (x, y) u hu⟩

private lemma functionalRel_strict_unary {A' : ElementarySubPCA A} {X Y : RTObj.{u, u} A'}
    (H : (rtObjToTriposSetObj X).FunctionalRel (rtObjToTriposSetObj Y))
    (φ : RzPred (Assembly.nabla A (X.carrier × Y.carrier))) (hφ : RzPredQuot.mk A' φ = H.rel) :
    ∃ f ∈ A', ∀ x y u, u ∈ φ (x, y) → ∃ d ∈ papp f u,
      (∃ a ∈ papp fstComb d, a ∈ X.extent x) ∧ (∃ b ∈ papp sndComb d, b ∈ Y.extent y) := by
  have hs := H.strict
  rw [← hφ, rtObjToTriposSetObj_eqDiag, rtObjToTriposSetObj_eqDiag, realizabilitySetTripos_subst_mk,
    realizabilitySetTripos_subst_mk] at hs
  change RzPredQuot.mk A' φ ≤ RzPredQuot.mk A' _ ⊓ RzPredQuot.mk A' _ at hs
  rw [← RzPredQuot.mk_andPred, RzPredQuot.mk_le_mk_iff, RzPred.entails_iff] at hs
  obtain ⟨f, hf, hfp⟩ := exists_unary_of_nabla_entails hs; refine ⟨f, hf, fun x y u hu ↦ ?_⟩
  let pt : (Assembly.nabla A (X.carrier × Y.carrier)).carrier := (x, y)
  obtain ⟨d, hd, hmem⟩ := hfp pt u hu; rw [RzPred.mem_andPred_iff] at hmem
  obtain ⟨⟨a, ha, hax⟩, ⟨b, hb, hby⟩⟩ := hmem; rw [RzPred.reindex_apply] at hax hby
  exact ⟨d, hd, ⟨a, ha, hax⟩, ⟨b, hb, hby⟩⟩

private def rtFuncRelOfFunctionalRel {A' : ElementarySubPCA A} {X Y : RTObj.{u, u} A'}
    (H : (rtObjToTriposSetObj X).FunctionalRel (rtObjToTriposSetObj Y))
    (φ : RzPred (Assembly.nabla A (X.carrier × Y.carrier))) (hφ : RzPredQuot.mk A' φ = H.rel) :
    RTFuncRel X Y where
  rel x y := φ (x, y)
  exists_strict_left :=
    let ⟨f, hf, hfp⟩ := functionalRel_strict_unary H φ hφ
    ⟨bCombApp₂ fstComb f, bCombApp₂_mem (fstComb_mem A') hf, fun x y u hu ↦
      let ⟨_, hd, ⟨a, ha, hax⟩, _⟩ := hfp x y u hu; ⟨a, mem_papp_bCombApp₂ hd ha, hax⟩⟩
  exists_strict_right :=
    let ⟨f, hf, hfp⟩ := functionalRel_strict_unary H φ hφ
    ⟨bCombApp₂ sndComb f, bCombApp₂_mem (sndComb_mem A') hf, fun x y u hu ↦
      let ⟨_, hd, _, ⟨b, hb, hby⟩⟩ := hfp x y u hu; ⟨b, mem_papp_bCombApp₂ hd hb, hby⟩⟩
  exists_extensional := by
    have he := H.relExt
    rw [← hφ, rtObjToTriposSetObj_rel, rtObjToTriposSetObj_rel, realizabilitySetTripos_subst_mk,
      realizabilitySetTripos_subst_mk, realizabilitySetTripos_subst_mk,
      realizabilitySetTripos_subst_mk] at he
    change RzPredQuot.mk A' _ ⊓ RzPredQuot.mk A' _ ⊓ RzPredQuot.mk A' _ ≤ RzPredQuot.mk A' _ at he
    rw [← RzPredQuot.mk_andPred, ← RzPredQuot.mk_andPred, RzPredQuot.mk_le_mk_iff,
      RzPred.entails_iff] at he
    obtain ⟨f, hf, hfp⟩ := exists_unary_of_nabla_entails he
    refine ⟨abst₃ (.app (.const f) (.app (.app (.const pairComb)
        (.app (.app (.const pairComb) (.app (.const X.symmComb) (.var 0))) (.var 2))) (.var 1))),
      abst₃_mem ⟨hf, ⟨pairComb_mem A', ⟨pairComb_mem A', X.symmComb_mem, trivial⟩, trivial⟩,
        trivial⟩, fun x x' y y' p q u hp hq hu ↦ ?_⟩
    obtain ⟨p₀, hp₀, hp₀x⟩ := X.symm_eqRel hp
    let pt : (Assembly.nabla A (X.carrier × X.carrier × Y.carrier × Y.carrier)).carrier :=
      (x', x, y, y')
    obtain ⟨d, hd, hdf⟩ := hfp pt (pair (pair p₀ u) q) (RzPred.mem_andPred_iff.mpr
      ⟨⟨pair p₀ u, by simp, RzPred.mem_andPred_iff.mpr
          ⟨⟨p₀, by simp, by rw [RzPred.reindex_apply]; exact hp₀x⟩,
            ⟨u, by simp, by rw [RzPred.reindex_apply]; exact hu⟩⟩⟩,
        ⟨q, by simp, by rw [RzPred.reindex_apply]; exact hq⟩⟩)
    rw [RzPred.reindex_apply] at hdf
    exact ⟨d, mem_papp₃_abst₃ (mem_eval_capp _ (mem_eval_pair_term (mem_eval_pair_term
      (mem_eval_capp _ (Part.mem_some p) hp₀) (Part.mem_some u)) (Part.mem_some q)) hd), hdf⟩
  exists_singleValued := by
    have hsv := H.singleValued
    rw [← hφ, rtObjToTriposSetObj_rel, realizabilitySetTripos_subst_mk,
      realizabilitySetTripos_subst_mk, realizabilitySetTripos_subst_mk] at hsv
    change RzPredQuot.mk A' _ ⊓ RzPredQuot.mk A' _ ≤ RzPredQuot.mk A' _ at hsv
    rw [← RzPredQuot.mk_andPred, RzPredQuot.mk_le_mk_iff, RzPred.entails_iff] at hsv
    obtain ⟨f, hf, hfp⟩ := exists_unary_of_nabla_entails hsv
    refine ⟨abst₂ (.app (.const f) (.app (.app (.const pairComb) (.var 0)) (.var 1))),
      abst₂_mem ⟨hf, ⟨pairComb_mem A', trivial⟩, trivial⟩, fun x y y' u v hu hv ↦ ?_⟩
    let pt : (Assembly.nabla A (X.carrier × Y.carrier × Y.carrier)).carrier := (x, y, y')
    obtain ⟨d, hd, hdy⟩ := hfp pt (pair u v) (RzPred.mem_andPred_iff.mpr
      ⟨⟨u, by simp, by rw [RzPred.reindex_apply]; exact hu⟩,
        ⟨v, by simp, by rw [RzPred.reindex_apply]; exact hv⟩⟩)
    rw [RzPred.reindex_apply] at hdy
    exact ⟨d, mem_papp₂_abst₂ (mem_eval_capp _ (mem_eval_pair_term (Part.mem_some u)
      (Part.mem_some v)) hd), hdy⟩
  exists_total := by
    have ht := H.total; rw [← hφ, rtObjToTriposSetObj_eqDiag] at ht
    change RzPredQuot.mk A' (nablaPred fun x : X.carrier ↦ X.extent x) ≤
      RzPredQuot.mk A' (exPred (Prod.fst : X.carrier × Y.carrier → X.carrier) φ) at ht
    rw [RzPredQuot.mk_le_mk_iff, RzPred.entails_iff] at ht
    obtain ⟨f, hf, hfp⟩ := exists_unary_of_nabla_entails ht
    refine ⟨f, hf, fun x p hp ↦ ?_⟩
    obtain ⟨u, hu, ⟨⟨x', y⟩, hx', huf⟩⟩ := hfp x p hp
    exact ⟨y, u, hu, (Prod.ext hx' rfl : (x', y) = (x, y)) ▸ huf⟩

/-- Full and faithful functor from quotiented realizability objects `RTObj.{u, u} A'` into
`TriposSet (realizabilitySetTripos A')`. -/
noncomputable def rtObjToTriposSetFunctor (A' : ElementarySubPCA A) :
    RTObj.{u, u} A' ⥤ TriposSet (realizabilitySetTripos A') where
  obj X := rtObjToTriposSetObj X
  map {X Y} := RTHom.lift (fun F ↦ ⟦rtFuncRelToTriposRel F⟧) fun F G hFG ↦
    Quotient.sound <| have hrel := (rtFuncRel_entails_iff_mk_eq F G).mp hFG
      ⟨le_of_eq hrel, le_of_eq hrel.symm⟩
  map_id X := by
    change RTHom.lift _ _ (RTHom.id X) = ⟦TriposSet.FunctionalRel.id (rtObjToTriposSetObj X)⟧
    rw [RTHom.id_def, RTHom.lift_mk]; apply Quotient.sound
    have hrel : (rtFuncRelToTriposRel (RTFuncRel.id X)).rel =
        (TriposSet.FunctionalRel.id (rtObjToTriposSetObj X)).rel := by
      rw [TriposSet.FunctionalRel.id_rel, rtFuncRelToTriposRel_rel, rtObjToTriposSetObj_rel]
      congr 1; exact RzPred.ext_apply fun _ ↦ Set.ext fun _ ↦ RTFuncRel.mem_rel_id_iff
    exact ⟨le_of_eq hrel, le_of_eq hrel.symm⟩
  map_comp {X Y Z} f g := RTHom.ind₂ (fun F G ↦ by
    rw [show (RTHom.mk F ≫ RTHom.mk G : X ⟶ Z) = RTHom.mk (G.comp F) from RTHom.comp_mk G F,
      RTHom.lift_mk, RTHom.lift_mk, RTHom.lift_mk]
    apply Quotient.sound
    have hrel : (rtFuncRelToTriposRel (G.comp F)).rel =
        ((rtFuncRelToTriposRel F).comp (rtFuncRelToTriposRel G)).rel := by
      have hinf : ∀ (φ₁ φ₂ : RzPred (Assembly.nabla A (X.carrier × Y.carrier × Z.carrier))),
          (RzPredQuot.mk A' φ₁ ⊓ RzPredQuot.mk A' φ₂ :
            (realizabilitySetTripos A').fiber (X.carrier × Y.carrier × Z.carrier)) =
            RzPredQuot.mk A' (φ₁.andPred φ₂) := fun _ _ ↦ (RzPredQuot.mk_andPred _ _).symm
      rw [TriposSet.FunctionalRel.comp_rel, rtFuncRelToTriposRel_rel, rtFuncRelToTriposRel_rel,
        rtFuncRelToTriposRel_rel, realizabilitySetTripos_subst_mk,
        realizabilitySetTripos_subst_mk, hinf, realizabilitySetTripos_ex_mk]
      congr 1; apply RzPred.ext_apply; intro ⟨x, z⟩; ext d
      rw [mem_exPred_iff]; change d ∈ (G.comp F).rel x z ↔ _; rw [RTFuncRel.mem_rel_comp_iff]
      refine ⟨fun ⟨y, ⟨u, hu, hux⟩, ⟨v, hv, hvz⟩⟩ ↦ by
          let pt : (Assembly.nabla A (X.carrier × Y.carrier × Z.carrier)).carrier := (x, y, z)
          exact ⟨pt, rfl, RzPred.mem_andPred_iff.mpr
            ⟨⟨u, hu, by rw [RzPred.reindex_apply]; exact hux⟩,
              ⟨v, hv, by rw [RzPred.reindex_apply]; exact hvz⟩⟩⟩,
        fun ⟨pt, hxz, ht⟩ ↦ by
          let pt' : (Assembly.nabla A (X.carrier × Y.carrier × Z.carrier)).carrier := pt
          change d ∈ ((RzPred.reindex (Assembly.nablaMap A' fun t ↦ (t.1, t.2.1))
            (nablaPred fun p ↦ F.rel p.1 p.2)).andPred
            (RzPred.reindex (Assembly.nablaMap A' fun t ↦ (t.2.1, t.2.2))
            (nablaPred fun p ↦ G.rel p.1 p.2))).toFun pt' at ht
          obtain ⟨⟨u, hu, hux⟩, ⟨v, hv, hvz⟩⟩ := RzPred.mem_andPred_iff.mp ht
          rw [RzPred.reindex_apply] at hux hvz; rcases pt with ⟨_, y, _⟩; cases hxz
          exact ⟨y, ⟨u, hu, hux⟩, ⟨v, hv, hvz⟩⟩⟩
    exact ⟨le_of_eq hrel, le_of_eq hrel.symm⟩) f g

/-- `rtObjToTriposSetFunctor A'` is full. -/
instance instFullRtObjToTriposSetFunctor (A' : ElementarySubPCA A) :
    (rtObjToTriposSetFunctor A').Full where
  map_surjective {X Y} h := by
    dsimp only [rtObjToTriposSetFunctor] at h; refine Quotient.inductionOn h fun H ↦ ?_
    obtain ⟨φ, hφ⟩ := Quotient.exists_rep H.rel
    refine ⟨RTHom.mk (rtFuncRelOfFunctionalRel H φ hφ), ?_⟩
    change RTHom.lift _ _ (RTHom.mk _) = ⟦H⟧
    rw [RTHom.lift_mk]; exact Quotient.sound ⟨le_of_eq hφ, le_of_eq hφ.symm⟩

/-- `rtObjToTriposSetFunctor A'` is faithful. -/
instance instFaithfulRtObjToTriposSetFunctor (A' : ElementarySubPCA A) :
    (rtObjToTriposSetFunctor A').Faithful where
  map_injective {X Y f g} hfg := RTHom.ind₂ (fun F G h ↦ by
    dsimp only [rtObjToTriposSetFunctor] at h
    change RTHom.lift _ _ (RTHom.mk F) = RTHom.lift _ _ (RTHom.mk G) at h
    rw [RTHom.lift_mk, RTHom.lift_mk, Quotient.eq] at h
    exact RTHom.mk_eq_mk_iff.mpr ((rtFuncRel_entails_iff_mk_eq F G).mpr
      (congrArg TriposSet.FunctionalRel.rel (TriposSet.functionalRelSetoid_rel_eq h)))) f g hfg

/-- **Part 3 Headline Theorem**: `PAsmCat A'` embeds fully faithfully into `AsmCat A'`, regular
epimorphisms are effective surjections, partitioned assemblies are regular-projective covers,
`AsmCat A'` is regular and Heyting, and `RTObj A'` embeds fully faithfully into
`TriposSet (realizabilitySetTripos A')`. -/
theorem partitionedAssemblies_projectiveCover_regular (A' : ElementarySubPCA A) :
    (pasmInclusion.{u, u} A').Full ∧
      (pasmInclusion.{u, u} A').Faithful ∧
      (∀ {X Y : AsmCat.{u, u} A'} (f : X ⟶ Y), IsRegularEpi f ↔ IsEffectiveSurj f) ∧
      (∀ {P E X : AsmCat.{u, u} A'}, P.toAsm.IsPartitioned →
        ∀ (f : P ⟶ X) (e : E ⟶ X), IsRegularEpi e → ∃ f' : P ⟶ E, f' ≫ e = f) ∧
      (∀ X : AsmCat.{u, u} A',
        (X.toAsm.toRTObj A').partCoverAsm.IsPartitioned ∧
        IsRegularEpi (AsmCat.ofHom (partCoverProjHom A' X.toAsm) :
          AsmCat.ofAsm (X.toAsm.toRTObj A').partCoverAsm ⟶ X)) ∧
      Regular (AsmCat.{u, u} A') ∧
      @IsHeytingCategory (AsmCat.{u, u} A') _ (asmCatRegular.{u, u} A')
        (asmCatHasFiniteCoproducts.{u, u} A') (asmCatInitialMonoClass.{u, u} A') ∧
      Nonempty (SetTripos.{u, u}) ∧
      (rtObjToTriposSetFunctor A').Full ∧
      (rtObjToTriposSetFunctor A').Faithful :=
  ⟨inferInstance, inferInstance, fun f ↦ isRegularEpi_iff_isEffectiveSurj f,
    fun hP f e he ↦ isPartitioned_regularProjective_asmCat hP f e he,
    fun X ↦ ⟨RTObj.isPartitioned_partCoverAsm _, isRegularEpi_partCoverProjHom A' X⟩,
    asmCatRegular A', asmCatIsHeytingCategory A',
    ⟨realizabilitySetTripos A'⟩, inferInstance, inferInstance⟩

end TriposSetEmbedding

/-! ### 2. Internal Markov's Principle, Church's Thesis, and Separation Witnesses -/

section MarkovAndChurchThesis

/-- Partitioned Boolean assembly over any PCA `A`, realizing `true ↦ trueComb` and
`false ↦ falseComb`. -/
@[expose] def boolAsm (A : Type u) [PartialCombinatoryAlgebra A] : Assembly.{u, 0} A where
  carrier := Bool
  Realizes r b := r = cond b trueComb falseComb
  exists_realizer b := ⟨cond b trueComb falseComb, rfl⟩

@[simp, grind =] lemma realizes_boolAsm_iff {A : Type u} [PartialCombinatoryAlgebra A]
    {r : A} {b : Bool} : (boolAsm A).Realizes r b ↔ r = cond b trueComb falseComb := Iff.rfl

section GeneralMarkov

variable {A : Type u} [PartialCombinatoryAlgebra A]

private def markovThenTerm : PCATerm A 4 := .var 2

private def markovElseTerm : PCATerm A 4 :=
  .app (.app (.var 0) (.var 1)) (.app (.const succComb) (.var 2))

private def markovStepTerm : PCATerm A 3 :=
  .app (.app (.app (.app (.var 1) (.var 2)) markovThenTerm.abstractLast)
    markovElseTerm.abstractLast) (.const iComb)

/-- Unbounded search combinator realizing Markov's Principle over an arbitrary PCA `A` via
`fixElem` and `iComb`-thunked branches. -/
def markovSearchComb : A := fixElem (abst₃ markovStepTerm)

/-- `markovSearchComb` belongs to every elementary sub-PCA `A'`. -/
theorem markovSearchComb_mem (A' : ElementarySubPCA A) : (markovSearchComb : A) ∈ A' :=
  fixElem_mem (abst₃_mem (by
    simp [markovStepTerm, PCATerm.constsIn_abstractLast, markovThenTerm, markovElseTerm,
      succComb_mem A', iComb_mem A']))

private lemma mem_papp₂_markov_branch {r : A} {k w : ℕ} {b : Bool}
    (hrk : papp r (numeral k) = Part.some (if b then trueComb else falseComb))
    (hth : ∀ th₁ th₂ : A,
      th₁ ∈ markovThenTerm.abstractLast.eval ![markovSearchComb, r, numeral k] →
      th₂ ∈ markovElseTerm.abstractLast.eval ![markovSearchComb, r, numeral k] →
      (numeral w : A) ∈ papp (if b then th₁ else th₂) iComb) :
    (numeral w : A) ∈ papp₂ markovSearchComb r (numeral k) := by
  obtain ⟨th₁, h₁⟩ := Part.dom_iff_mem.mp
    (PCATerm.dom_eval_abstractLast markovThenTerm ![markovSearchComb, r, numeral k])
  obtain ⟨th₂, h₂⟩ := Part.dom_iff_mem.mp
    (PCATerm.dom_eval_abstractLast markovElseTerm ![markovSearchComb, r, numeral k])
  have h1 : abst₃App₂ markovStepTerm markovSearchComb r ∈ papp markovSearchComb r :=
    mem_papp_fixElem (by simp [markovSearchComb, papp₂_abst₃])
  rw [papp₂_def, Part.eq_some_iff.mpr h1, Part.bind_some]; apply mem_papp_abst₃App₂
  have hbr : (if b then th₁ else th₂) ∈ papp₂ (if b then trueComb else falseComb) th₁ th₂ := by
    cases b <;> simp
  obtain ⟨u₁, hu₁, hwu⟩ := mem_papp₂_iff.mp hbr
  have hv1 : (![markovSearchComb, r, numeral k] : Fin 3 → A) 1 = r := rfl
  have hv2 : (![markovSearchComb, r, numeral k] : Fin 3 → A) 2 = numeral k := rfl
  simp only [markovStepTerm, PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var]
  rw [hv1, hv2, pappPart_some_some, hrk]
  exact mem_pappPart_iff.mpr ⟨_, mem_pappPart_iff.mpr
    ⟨u₁, mem_pappPart_iff.mpr ⟨_, Part.mem_some _, th₁, h₁, hu₁⟩, th₂, h₂, hwu⟩,
    iComb, Part.mem_some iComb, hth th₁ th₂ h₁ h₂⟩

/-- If `r` realizes a total boolean predicate `p : ℕ → Bool` on numerals (`trueComb`/`falseComb`)
and `h : ∃ n, p n = true`, then `markovSearchComb` applied to `r` and `numeral 0` terminates at
`numeral (Nat.find h)`. -/
theorem papp_markovSearchComb_natFind {r : A} {p : ℕ → Bool}
    (hr : ∀ k : ℕ, papp r (numeral k) = Part.some (if p k then trueComb else falseComb))
    (h : ∃ n : ℕ, p n = true) :
    papp₂ markovSearchComb r (numeral 0) = Part.some (numeral (Nat.find h)) := by
  have hstep : ∀ d k : ℕ, k + d = Nat.find h →
      (numeral (Nat.find h) : A) ∈ papp₂ markovSearchComb r (numeral k) := by
    intro d; induction d with
    | zero =>
      intro k hk; have hkeq : k = Nat.find h := by omega
      have hpk : p k = true := hkeq ▸ Nat.find_spec h
      refine mem_papp₂_markov_branch (b := true) (hpk ▸ hr k) fun th₁ _ h₁ _ ↦ ?_
      have hm := PCATerm.mem_eval_abstractLast_papp (t := markovThenTerm)
        (init := ![markovSearchComb, r, numeral k]) (x := iComb)
        (by rw [markovThenTerm, PCATerm.eval_var, hkeq]; exact Part.mem_some _)
      rwa [Part.eq_some_iff.mpr h₁, Part.bind_some] at hm
    | succ d ih =>
      intro k hk; have hklt : k < Nat.find h := by omega
      have hpk : p k = false := by
        cases hpk' : p k <;> [rfl; exact absurd hpk' (Nat.find_min h hklt)]
      refine mem_papp₂_markov_branch (b := false) (hpk ▸ hr k) fun _ th₂ _ h₂ ↦ ?_
      have hm := PCATerm.mem_eval_abstractLast_papp (t := markovElseTerm)
        (init := ![markovSearchComb, r, numeral k]) (x := iComb)
        (mem_eval_app₂ (Part.mem_some markovSearchComb) (Part.mem_some r)
          (mem_eval_capp _ (Part.mem_some (numeral k))
            (by rw [papp_succComb_numeral]; exact Part.mem_some _)) (ih (k + 1) (by omega)))
      rwa [Part.eq_some_iff.mpr h₂, Part.bind_some] at hm
  exact Part.eq_some_iff.mpr (hstep (Nat.find h) 0 (Nat.zero_add _))

end GeneralMarkov

/-- Over `KleeneFirst` (`A' = ⊤`), `KleeneFirst.realizerToCodeComb` uniformly witnesses internal
Church's Thesis on `natAsm ⟹ natAsm` both operationally and in `RzPred`. -/
theorem kleeneFirst_internalChurchThesis_uniform :
    (∃ c ∈ (⊤ : ElementarySubPCA KleeneFirst),
      ∀ (f : ((Assembly.natAsm KleeneFirst).expAsm (Assembly.natAsm KleeneFirst)).carrier)
        (r : KleeneFirst),
        ((Assembly.natAsm KleeneFirst).expAsm (Assembly.natAsm KleeneFirst)).Realizes r f →
          ∃ m : ℕ, papp c r = Part.some (numeral m) ∧
            ∀ k : ℕ, (Nat.Partrec.Code.ofNatCode m).eval k = Part.some (f.1 k)) ∧
    (RzPred.top ((Assembly.natAsm KleeneFirst).expAsm (Assembly.natAsm KleeneFirst))).Entails
      (⊤ : ElementarySubPCA KleeneFirst)
      ⟨fun f ↦ {u : KleeneFirst | ∃ m : ℕ, u = numeral m ∧
        ∀ k : ℕ, (Nat.Partrec.Code.ofNatCode m).eval k = Part.some (f.1 k)}⟩ := by
  have hr_fun : ∀ (f : ((Assembly.natAsm KleeneFirst).expAsm
      (Assembly.natAsm KleeneFirst)).carrier) (r : KleeneFirst),
      ((Assembly.natAsm KleeneFirst).expAsm (Assembly.natAsm KleeneFirst)).Realizes r f →
        ∀ k : ℕ, papp r (numeral k) = Part.some (numeral (f.1 k)) := fun f r hr k ↦ by
    rw [Assembly.realizes_expAsm_iff] at hr
    obtain ⟨t, ht, htk⟩ := hr (x := k) (s := numeral k) rfl
    exact Part.eq_some_iff.mpr (Assembly.realizes_natAsm_iff.mp htk ▸ ht)
  refine ⟨⟨KleeneFirst.realizerToCodeComb, ElementarySubPCA.mem_top _, fun f r hr ↦
    KleeneFirst.exists_code_of_realizer (hr_fun f r hr)⟩, ?_⟩
  rw [RzPred.entails_iff]
  refine ⟨abst₂ (.app (.const KleeneFirst.realizerToCodeComb) (.var 0)),
    ElementarySubPCA.mem_top _, fun f r hr _ _ ↦ ?_⟩
  obtain ⟨m, hm, hcode⟩ := KleeneFirst.exists_code_of_realizer (hr_fun f r hr)
  exact ⟨numeral m, mem_papp₂_abst₂ (mem_eval_capp _ (Part.mem_some r) (Part.eq_some_iff.mp hm)),
    ⟨m, rfl, hcode⟩⟩

/-- **Part 4 Headline Theorem**: Over `KleeneFirst` (`A' = ⊤`), `AsmCat` internally validates
Markov's Principle (uniformly via `markovSearchComb` on `natAsm → boolAsm`) and Church's Thesis
(uniformly via `KleeneFirst.realizerToCodeComb`), while separating `∇ℕ` from `natAsm`, showing
`∇Bool` is neither modest nor partitioned, and falsifying the Law of Excluded Middle in the
internal logic `RzPredQuot`. -/
theorem assemblies_churchThesis_internalValid :
    (∀ (f : AssemblyHom (⊤ : ElementarySubPCA KleeneFirst)
        (Assembly.natAsm KleeneFirst) (boolAsm KleeneFirst))
      (h : ∃ n : ℕ, (show Bool from f n) = true),
      papp₂ markovSearchComb f.tracker (numeral 0) = Part.some (numeral (Nat.find h))) ∧
    ((∃ c ∈ (⊤ : ElementarySubPCA KleeneFirst),
      ∀ (f : ((Assembly.natAsm KleeneFirst).expAsm (Assembly.natAsm KleeneFirst)).carrier)
        (r : KleeneFirst),
        ((Assembly.natAsm KleeneFirst).expAsm (Assembly.natAsm KleeneFirst)).Realizes r f →
          ∃ m : ℕ, papp c r = Part.some (numeral m) ∧
            ∀ k : ℕ, (Nat.Partrec.Code.ofNatCode m).eval k = Part.some (f.1 k)) ∧
      (RzPred.top ((Assembly.natAsm KleeneFirst).expAsm (Assembly.natAsm KleeneFirst))).Entails
        (⊤ : ElementarySubPCA KleeneFirst)
        ⟨fun f ↦ {u : KleeneFirst | ∃ m : ℕ, u = numeral m ∧
          ∀ k : ℕ, (Nat.Partrec.Code.ofNatCode m).eval k = Part.some (f.1 k)}⟩) ∧
    ¬ Nonempty (AsmCat.ofAsm (A' := (⊤ : ElementarySubPCA KleeneFirst))
        (Assembly.nabla KleeneFirst ℕ) ≅ AsmCat.ofAsm (Assembly.natAsm KleeneFirst)) ∧
    ¬ (Assembly.nabla KleeneFirst Bool).IsModest ∧
    ¬ (Assembly.nabla KleeneFirst Bool).IsPartitioned ∧
    (∃ q : RzPredQuot (⊤ : ElementarySubPCA KleeneFirst) (Assembly.nabla KleeneFirst Bool),
      q ⊔ qᶜ ≠ ⊤) := by
  refine ⟨fun f h ↦ papp_markovSearchComb_natFind (fun k ↦ ?_) h,
    kleeneFirst_internalChurchThesis_uniform,
    Assembly.not_nonempty_iso_nablaNat_natAsm (⊤ : ElementarySubPCA KleeneFirst),
    fun hmod ↦ Bool.noConfusion (hmod (Assembly.realizes_nabla kComb true)
      (Assembly.realizes_nabla kComb false)),
    Assembly.not_isPartitioned_nabla,
    RzPredQuot.exists_sup_compl_ne_top_nabla (⊤ : ElementarySubPCA KleeneFirst)⟩
  obtain ⟨t, ht, htf⟩ := f.tracker_realizes (x := k) (s := numeral k) rfl
  rw [realizes_boolAsm_iff.mp htf] at ht
  cases hb : show Bool from f k <;> exact Part.eq_some_iff.mpr (by simpa [hb] using ht)

end MarkovAndChurchThesis

end PaperLib.Logic.Realizability.Assemblies
