/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Closed.LocallyCartesianClosed.Over
public import PaperLib.Computability.Realizability.Assembly

import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Relative Assemblies and Modest Sets: Finite Limits, Local Cartesian Closure, and Reflection

This module develops the exact categorical structure of relative assemblies $\mathsf{Asm}(A, A')$
and modest sets $\mathsf{Mod}(A, A')$ over an arbitrary partial combinatory algebra `A` and
elementary sub-PCA `A'`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Finite limits, local Cartesian closure, and codiscrete embedding in `AsmCat`**:
   - Explicit terminal (`isTerminalUnitAsm`), binary product (`isLimitProdAsm`), equalizer
     (`eqAsm`, `isLimitEqAsm`), and pullback (`pbAsm`, `isPullbackPbAsm`) constructions yielding
     `HasFiniteLimits (AsmCat.{u, v} A')` (`asmCatHasFiniteLimits`).
   - Chosen pullback functors (`pbFunctor`, `mapPbAdj`, `asmCatChosenPullbacks`) and dependent
     product assemblies $\Pi_f E$ (`PiSection`, `piAsm`, `piFunctor`, `pbPiAdj`,
     `asmCatExponentiable`) establishing `@PaperLib.CategoryTheory.IsLocallyCartesianClosed`
     (`asmCatIsLocallyCartesianClosed`).
   - Adjunction `forgetFunctor A' ⊣ AsmCat.nablaFunctor A'` (`forgetNablaAdj`) proving that the
     full and faithful codiscrete embedding preserves all finite limits
     (`nablaFunctor_preservesFiniteLimits`, `assembliesCategory_finiteLimits_locallyCCC`).
2. **Modest sets `ModCat`, reflection, exponential ideal, and orthogonality**:
   - The full subcategory `ModCat.{u, v} A'` (`modestInclusion`, `instFullModestInclusion`,
     `instFaithfulModestInclusion`).
   - The co-realizability quotient reflector (`modestRel`, `modestObj`, `modestUnitHom`,
     `modestLift`, `modestReflector`, `modestAdj`), characterizing modest assemblies by
     isomorphism of the reflection unit (`isModest_iff_isIso_unit`), proving preservation of
     binary products (`modestObjProdAsmIso`), and proving orthogonality to codiscrete maps
     (`modest_orthogonal_nabla`, `modestSets_reflectiveOrthogonal_inAssemblies`).

## Main definitions

* `PaperLib.Logic.Realizability.Assemblies.eqAsm`,
  `PaperLib.Logic.Realizability.Assemblies.eqIotaHom`,
  `PaperLib.Logic.Realizability.Assemblies.eqLiftHom`:
  equalizer assemblies and universal morphisms.
* `PaperLib.Logic.Realizability.Assemblies.pbAsm`,
  `PaperLib.Logic.Realizability.Assemblies.pbFstHom`,
  `PaperLib.Logic.Realizability.Assemblies.pbSndHom`,
  `PaperLib.Logic.Realizability.Assemblies.pbLift`,
  `PaperLib.Logic.Realizability.Assemblies.pbFunctor`,
  `PaperLib.Logic.Realizability.Assemblies.mapPbAdj`,
  `PaperLib.Logic.Realizability.Assemblies.asmCatChosenPullbacks`:
  pullback assemblies and chosen pullbacks.
* `PaperLib.Logic.Realizability.Assemblies.PiSection`,
  `PaperLib.Logic.Realizability.Assemblies.piAsm`,
  `PaperLib.Logic.Realizability.Assemblies.piProjHom`,
  `PaperLib.Logic.Realizability.Assemblies.piFunctor`,
  `PaperLib.Logic.Realizability.Assemblies.pbPiAdj`,
  `PaperLib.Logic.Realizability.Assemblies.asmCatExponentiable`:
  dependent product assemblies $\Pi_f E$ and pushforward right adjoints.
* `PaperLib.Logic.Realizability.Assemblies.forgetFunctor`,
  `PaperLib.Logic.Realizability.Assemblies.forgetNablaAdj`:
  underlying-set functor $\Gamma$ and geometric embedding adjunction $\Gamma \dashv \nabla$.
* `PaperLib.Logic.Realizability.Assemblies.ModCat`,
  `PaperLib.Logic.Realizability.Assemblies.modestInclusion`,
  `PaperLib.Logic.Realizability.Assemblies.modestRel`,
  `PaperLib.Logic.Realizability.Assemblies.modestObj`,
  `PaperLib.Logic.Realizability.Assemblies.modestUnitHom`,
  `PaperLib.Logic.Realizability.Assemblies.modestLift`,
  `PaperLib.Logic.Realizability.Assemblies.modestReflector`,
  `PaperLib.Logic.Realizability.Assemblies.modestAdj`,
  `PaperLib.Logic.Realizability.Assemblies.modestObjProdAsmIso`:
  modest sets and co-realizability reflection.

## Main results

* `PaperLib.Logic.Realizability.Assemblies.isTerminalUnitAsm`,
  `PaperLib.Logic.Realizability.Assemblies.asmCatHasTerminal`,
  `PaperLib.Logic.Realizability.Assemblies.isLimitProdAsm`,
  `PaperLib.Logic.Realizability.Assemblies.asmCatHasBinaryProducts`,
  `PaperLib.Logic.Realizability.Assemblies.asmCatHasFiniteProducts`,
  `PaperLib.Logic.Realizability.Assemblies.isLimitEqAsm`,
  `PaperLib.Logic.Realizability.Assemblies.asmCatHasEqualizers`,
  `PaperLib.Logic.Realizability.Assemblies.asmCatHasFiniteLimits`,
  `PaperLib.Logic.Realizability.Assemblies.isPullbackPbAsm`:
  finite limits and pullbacks in `AsmCat`.
* `PaperLib.Logic.Realizability.Assemblies.asmCatIsLocallyCartesianClosed`,
  `PaperLib.Logic.Realizability.Assemblies.forgetFunctor_preservesFiniteLimits`,
  `PaperLib.Logic.Realizability.Assemblies.nablaFunctor_preservesFiniteLimits`,
  `PaperLib.Logic.Realizability.Assemblies.assembliesCategory_finiteLimits_locallyCCC`:
  local Cartesian closure and finite-limit preservation for the geometric embedding
  $\Gamma \dashv \nabla$.
* `PaperLib.Logic.Realizability.Assemblies.isModest_modestObj`,
  `PaperLib.Logic.Realizability.Assemblies.modestLift_unique`,
  `PaperLib.Logic.Realizability.Assemblies.isModest_iff_isIso_unit`,
  `PaperLib.Logic.Realizability.Assemblies.modest_orthogonal_nabla`,
  `PaperLib.Logic.Realizability.Assemblies.modestSets_reflectiveOrthogonal_inAssemblies`:
  reflective exponential-ideal structure and orthogonality characterization of modest sets.

## References

* J. van Oosten, *Realizability: An Introduction to its Categorical Side*, Studies in Logic and the
  Foundations of Mathematics, Vol. 152, Elsevier (2008), Ch. 1 and Ch. 3.
* [P. Johnstone, *Sketches of an Elephant – A Topos Theory Compendium*][Elephant] (2002), Oxford
  University Press.
* S. Mac Lane, *Categories for the Working Mathematician* (1998), 2nd ed., Graduate Texts in
  Mathematics **5**, Springer-Verlag, New York, Ch. III–V, doi:10.1007/978-1-4757-4721-8,
  ISBN 978-0-387-98403-2, MR1712872.
* [F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*][borceux-vol1]
  (1994), Encyclopedia of Mathematics **50**, Cambridge University Press, Ch. 2–3,
  ISBN 0-521-44178-1.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Ch. 3–4,
  ISBN 048680903X.

## Tags

realizability, assemblies, modest sets, locally cartesian closed category, reflective subcategory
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

private def pairMapComb (f g : A) : A :=
  abst₁ (.app (.app (.const pairComb) (.app (.const f) (.app (.const fstComb) (.var 0))))
    (.app (.const g) (.app (.const sndComb) (.var 0))))

private lemma pairMapComb_mem {f g : A} (hf : f ∈ A') (hg : g ∈ A') : pairMapComb f g ∈ A' :=
  abst₁_mem ⟨⟨pairComb_mem A', hf, fstComb_mem A', trivial⟩, hg, sndComb_mem A', trivial⟩

private lemma mem_papp_pairMapComb {f g p u v a b : A} (hu : u ∈ papp fstComb p)
    (hv : v ∈ papp sndComb p) (ha : a ∈ papp f u) (hb : b ∈ papp g v) :
    pair a b ∈ papp (pairMapComb f g) p :=
  mem_papp_abst₁ (mem_eval_pair_term (mem_eval_capp _ (mem_eval_capp _ (Part.mem_some p) hu) ha)
    (mem_eval_capp _ (mem_eval_capp _ (Part.mem_some p) hv) hb))

private def pairSplitComb (f g : A) : A :=
  abst₁ (.app (.app (.const pairComb) (.app (.const f) (.var 0))) (.app (.const g) (.var 0)))

private lemma pairSplitComb_mem {f g : A} (hf : f ∈ A') (hg : g ∈ A') : pairSplitComb f g ∈ A' :=
  abst₁_mem ⟨⟨pairComb_mem A', hf, trivial⟩, hg, trivial⟩

private lemma mem_papp_pairSplitComb {f g x a b : A} (ha : a ∈ papp f x) (hb : b ∈ papp g x) :
    pair a b ∈ papp (pairSplitComb f g) x :=
  mem_papp_abst₁
    (mem_eval_pair_term (mem_eval_capp _ (Part.mem_some x) ha)
      (mem_eval_capp _ (Part.mem_some x) hb))

private def swapPairComb : A :=
  abst₁ (.app (.app (.const pairComb) (.app (.const sndComb) (.var 0)))
    (.app (.const fstComb) (.var 0)))

private lemma swapPairComb_mem (A' : ElementarySubPCA A) : (swapPairComb : A) ∈ A' :=
  abst₁_mem ⟨⟨pairComb_mem A', sndComb_mem A', trivial⟩, fstComb_mem A', trivial⟩

private lemma mem_papp_swapPairComb {p a b : A}
    (ha : a ∈ papp fstComb p) (hb : b ∈ papp sndComb p) : pair b a ∈ papp swapPairComb p :=
  mem_papp_abst₁ (mem_eval_pair_term (mem_eval_capp _ (Part.mem_some p) hb)
    (mem_eval_capp _ (Part.mem_some p) ha))

end TermCombinators

/-! ### 1. Finite Limits, Local Cartesian Closure, and Codiscrete Embedding in `Asm(A, A')` -/

section FiniteLimitsAndPullbacks

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- Terminal object witness `unitAsm` in `AsmCat.{u, v} A'`. -/
def isTerminalUnitAsm (A' : ElementarySubPCA A) :
    IsTerminal (AsmCat.ofAsm (A' := A') (Assembly.unitAsm.{u, v} A)) :=
  IsTerminal.ofUnique (h := fun X ↦
    { default := AsmCat.ofHom (Assembly.terminalHom A' X.toAsm)
      uniq := fun f ↦ ConcreteCategory.ext (Assembly.terminalHom_unique (AsmCat.hom f)) })

/-- `AsmCat.{u, v} A'` has a terminal object. -/
theorem asmCatHasTerminal (A' : ElementarySubPCA A) : HasTerminal (AsmCat.{u, v} A') :=
  (isTerminalUnitAsm.{u, v} A').hasTerminal

/-- Binary product limit cone witness `S.prodAsm T` in `AsmCat.{u, v} A'`. -/
def isLimitProdAsm (A' : ElementarySubPCA A) (X Y : AsmCat.{u, v} A') :
    IsLimit (BinaryFan.mk (P := AsmCat.ofAsm (A' := A') (X.toAsm.prodAsm Y.toAsm))
      (AsmCat.ofHom (Assembly.fstHom A' X.toAsm Y.toAsm))
      (AsmCat.ofHom (Assembly.sndHom A' X.toAsm Y.toAsm))) :=
  BinaryFan.isLimitMk
    (fun s ↦ AsmCat.ofHom (Assembly.prodLift (AsmCat.hom s.fst) (AsmCat.hom s.snd)))
    (fun _ ↦ ConcreteCategory.ext (Assembly.fstHom_comp_prodLift _ _))
    (fun _ ↦ ConcreteCategory.ext (Assembly.sndHom_comp_prodLift _ _))
    (fun _ _ hm₁ hm₂ ↦ ConcreteCategory.ext <| AssemblyHom.ext fun u ↦
      Prod.ext (DFunLike.congr_fun (congrArg AsmCat.hom hm₁) u)
        (DFunLike.congr_fun (congrArg AsmCat.hom hm₂) u))

/-- `AsmCat.{u, v} A'` has binary products. -/
theorem asmCatHasBinaryProducts (A' : ElementarySubPCA A) :
    HasBinaryProducts (AsmCat.{u, v} A') where
  has_limit F :=
    have : HasLimit (pair (F.obj ⟨.left⟩) (F.obj ⟨.right⟩)) :=
      HasLimit.mk ⟨_, isLimitProdAsm A' (F.obj ⟨.left⟩) (F.obj ⟨.right⟩)⟩
    hasLimit_of_iso (diagramIsoPair F).symm

/-- `AsmCat.{u, v} A'` has finite products. -/
theorem asmCatHasFiniteProducts (A' : ElementarySubPCA A) : HasFiniteProducts (AsmCat.{u, v} A') :=
  have := asmCatHasTerminal.{u, v} A'; have := asmCatHasBinaryProducts.{u, v} A'
  hasFiniteProducts_of_has_binary_and_terminal

/-- Equalizer assembly `{x : S.carrier // f x = g x}` with realizers inherited from `S`. -/
@[expose] def eqAsm {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    (f g : AssemblyHom A' S T) : Assembly.{u, v} A where
  carrier := {x : S.carrier // f x = g x}
  Realizes r x := S.Realizes r x.1
  exists_realizer x := S.exists_realizer x.1

lemma eqAsm_def {S : Assembly.{u, v} A} {T : Assembly.{u, w} A} (f g : AssemblyHom A' S T) :
    eqAsm f g = ⟨{x : S.carrier // f x = g x}, fun r x ↦ S.Realizes r x.1,
      fun x ↦ S.exists_realizer x.1⟩ := rfl

@[simp, grind =] lemma realizes_eqAsm_iff {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    {f g : AssemblyHom A' S T} {r : A} {x : (eqAsm f g).carrier} :
    (eqAsm f g).Realizes r x ↔ S.Realizes r x.1 := Iff.rfl

/-- Canonical equalizer inclusion `eqAsm f g → S`, tracked by `iComb ∈ A'`. -/
@[expose] def eqIotaHom {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    (f g : AssemblyHom A' S T) : AssemblyHom A' (eqAsm f g) S :=
  ⟨Subtype.val, ⟨iComb, iComb_mem A', fun _ s hs ↦ ⟨s, by simp, hs⟩⟩⟩

@[simp, grind =] lemma eqIotaHom_apply {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    (f g : AssemblyHom A' S T) (x : (eqAsm f g).carrier) : eqIotaHom f g x = x.1 := rfl

/-- Universal equalizer lift `U → eqAsm f g` for any `h : U → S` equalizing `f` and `g`. -/
@[expose] noncomputable def eqLiftHom {U : Assembly.{u, z} A} {S : Assembly.{u, v} A}
    {T : Assembly.{u, w} A} {f g : AssemblyHom A' S T} (h : AssemblyHom A' U S)
    (hh : f.comp h = g.comp h) : AssemblyHom A' U (eqAsm f g) where
  toFun u := ⟨h u, DFunLike.congr_fun hh u⟩
  exists_tracker := ⟨h.tracker, h.tracker_mem, fun _ _ hs ↦ h.tracker_realizes hs⟩

@[simp, grind =] lemma eqLiftHom_apply {U : Assembly.{u, z} A} {S : Assembly.{u, v} A}
    {T : Assembly.{u, w} A} {f g : AssemblyHom A' S T} (h : AssemblyHom A' U S)
    (hh : f.comp h = g.comp h) (u : U.carrier) : (eqLiftHom h hh u).1 = h u := rfl

lemma eqIotaHom_comp_eq {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}
    (f g : AssemblyHom A' S T) : f.comp (eqIotaHom f g) = g.comp (eqIotaHom f g) :=
  AssemblyHom.ext fun x ↦ x.2

/-- Equalizer limit cone witness for `eqAsm` in `AsmCat.{u, v} A'`. -/
noncomputable def isLimitEqAsm {X Y : AsmCat.{u, v} A'} (f g : X ⟶ Y) :
    IsLimit (Fork.ofι (AsmCat.ofHom (eqIotaHom (AsmCat.hom f) (AsmCat.hom g)))
      (ConcreteCategory.ext (eqIotaHom_comp_eq (AsmCat.hom f) (AsmCat.hom g)))) :=
  Fork.IsLimit.mk _
    (fun s ↦ AsmCat.ofHom (eqLiftHom (AsmCat.hom s.ι) (congrArg AsmCat.hom s.condition)))
    (fun _ ↦ ConcreteCategory.ext (by ext; rfl))
    (fun _ _ hm ↦ ConcreteCategory.ext (by
      ext u; exact Subtype.ext (DFunLike.congr_fun (congrArg AsmCat.hom hm) u)))

/-- `AsmCat.{u, v} A'` has equalizers. -/
theorem asmCatHasEqualizers (A' : ElementarySubPCA A) : HasEqualizers (AsmCat.{u, v} A') where
  has_limit F :=
    have : HasLimit (parallelPair (F.map WalkingParallelPairHom.left)
        (F.map WalkingParallelPairHom.right)) :=
      HasLimit.mk ⟨_, isLimitEqAsm (F.map WalkingParallelPairHom.left)
        (F.map WalkingParallelPairHom.right)⟩
    hasLimit_of_iso (diagramIsoParallelPair F).symm

/-- `AsmCat.{u, v} A'` has all finite limits. -/
theorem asmCatHasFiniteLimits (A' : ElementarySubPCA A) : HasFiniteLimits (AsmCat.{u, v} A') :=
  have := asmCatHasFiniteProducts.{u, v} A'; have := asmCatHasEqualizers.{u, v} A'
  hasFiniteLimits_of_hasEqualizers_and_finite_products

/-- Explicit pullback assembly `X ×_Z Y` with carrier `{p : X × Y // f p.1 = g p.2}`. -/
@[expose] def pbAsm {X : Assembly.{u, v} A} {Y : Assembly.{u, w} A} {Z : Assembly.{u, z} A}
    (f : AssemblyHom A' X Z) (g : AssemblyHom A' Y Z) : Assembly.{u, max v w} A where
  carrier := {p : X.carrier × Y.carrier // f p.1 = g p.2}
  Realizes r p :=
    (∃ a ∈ papp fstComb r, X.Realizes a p.1.1) ∧ (∃ b ∈ papp sndComb r, Y.Realizes b p.1.2)
  exists_realizer p :=
    let ⟨a, ha⟩ := X.exists_realizer p.1.1; let ⟨b, hb⟩ := Y.exists_realizer p.1.2
    ⟨pair a b, ⟨a, by simp, ha⟩, ⟨b, by simp, hb⟩⟩

@[grind =] lemma realizes_pbAsm_iff {X : Assembly.{u, v} A} {Y : Assembly.{u, w} A}
    {Z : Assembly.{u, z} A} {f : AssemblyHom A' X Z} {g : AssemblyHom A' Y Z}
    {r : A} {p : (pbAsm f g).carrier} :
    (pbAsm f g).Realizes r p ↔
      (∃ a ∈ papp fstComb r, X.Realizes a p.1.1) ∧
        (∃ b ∈ papp sndComb r, Y.Realizes b p.1.2) := Iff.rfl

lemma realizes_pbAsm_pair {X : Assembly.{u, v} A} {Y : Assembly.{u, w} A}
    {Z : Assembly.{u, z} A} {f : AssemblyHom A' X Z} {g : AssemblyHom A' Y Z}
    {a b : A} {p : (pbAsm f g).carrier} (ha : X.Realizes a p.1.1) (hb : Y.Realizes b p.1.2) :
    (pbAsm f g).Realizes (pair a b) p := ⟨⟨a, by simp, ha⟩, ⟨b, by simp, hb⟩⟩

/-- First projection `pbAsm f g → X`, tracked by `fstComb ∈ A'`. -/
@[expose] def pbFstHom {X : Assembly.{u, v} A} {Y : Assembly.{u, w} A} {Z : Assembly.{u, z} A}
    (f : AssemblyHom A' X Z) (g : AssemblyHom A' Y Z) : AssemblyHom A' (pbAsm f g) X :=
  ⟨fun p ↦ p.1.1, ⟨fstComb, fstComb_mem A', fun _ _ hp ↦ hp.1⟩⟩

@[simp, grind =] lemma pbFstHom_apply {X : Assembly.{u, v} A} {Y : Assembly.{u, w} A}
    {Z : Assembly.{u, z} A} (f : AssemblyHom A' X Z) (g : AssemblyHom A' Y Z)
    (p : (pbAsm f g).carrier) : pbFstHom f g p = p.1.1 := rfl

/-- Second projection `pbAsm f g → Y`, tracked by `sndComb ∈ A'`. -/
@[expose] def pbSndHom {X : Assembly.{u, v} A} {Y : Assembly.{u, w} A} {Z : Assembly.{u, z} A}
    (f : AssemblyHom A' X Z) (g : AssemblyHom A' Y Z) : AssemblyHom A' (pbAsm f g) Y :=
  ⟨fun p ↦ p.1.2, ⟨sndComb, sndComb_mem A', fun _ _ hp ↦ hp.2⟩⟩

@[simp, grind =] lemma pbSndHom_apply {X : Assembly.{u, v} A} {Y : Assembly.{u, w} A}
    {Z : Assembly.{u, z} A} (f : AssemblyHom A' X Z) (g : AssemblyHom A' Y Z)
    (p : (pbAsm f g).carrier) : pbSndHom f g p = p.1.2 := rfl

/-- Universal lift into the pullback assembly `pbAsm f g`. -/
@[expose] noncomputable def pbLift {U : Assembly.{u, v} A} {X : Assembly.{u, w} A}
    {Y : Assembly.{u, z} A} {Z : Assembly.{u, z} A} {f : AssemblyHom A' X Z}
    {g : AssemblyHom A' Y Z} (h₁ : AssemblyHom A' U X) (h₂ : AssemblyHom A' U Y)
    (w : f.comp h₁ = g.comp h₂) : AssemblyHom A' U (pbAsm f g) where
  toFun u := ⟨(h₁ u, h₂ u), DFunLike.congr_fun w u⟩
  exists_tracker := by
    refine ⟨pairSplitComb h₁.tracker h₂.tracker,
      pairSplitComb_mem h₁.tracker_mem h₂.tracker_mem, fun _ _ hq ↦ ?_⟩
    obtain ⟨a, ha, hfa⟩ := h₁.tracker_realizes hq
    obtain ⟨b, hb, hgb⟩ := h₂.tracker_realizes hq
    exact ⟨pair a b, mem_papp_pairSplitComb ha hb, realizes_pbAsm_pair hfa hgb⟩

@[simp, grind =] lemma pbLift_apply {U : Assembly.{u, v} A} {X : Assembly.{u, w} A}
    {Y : Assembly.{u, z} A} {Z : Assembly.{u, z} A} {f : AssemblyHom A' X Z}
    {g : AssemblyHom A' Y Z} (h₁ : AssemblyHom A' U X) (h₂ : AssemblyHom A' U Y)
    (w : f.comp h₁ = g.comp h₂) (u : U.carrier) : (pbLift h₁ h₂ w u).1 = (h₁ u, h₂ u) := rfl

/-- Pullback square witness for `pbAsm` in `AsmCat.{u, v} A'`. -/
theorem isPullbackPbAsm {X Y Z : AsmCat.{u, v} A'} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (AsmCat.ofHom (pbFstHom (AsmCat.hom f) (AsmCat.hom g)))
      (AsmCat.ofHom (pbSndHom (AsmCat.hom f) (AsmCat.hom g))) f g where
  w := ConcreteCategory.ext (by ext p; exact p.2)
  isLimit' := ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ AsmCat.ofHom (pbLift (AsmCat.hom s.fst) (AsmCat.hom s.snd)
      (congrArg AsmCat.hom s.condition)))
    (fun _ ↦ ConcreteCategory.ext (by ext; rfl)) (fun _ ↦ ConcreteCategory.ext (by ext; rfl))
    (fun _ _ hm₁ hm₂ ↦ ConcreteCategory.ext (by
      ext u; exact Subtype.ext (Prod.ext (DFunLike.congr_fun (congrArg AsmCat.hom hm₁) u)
        (DFunLike.congr_fun (congrArg AsmCat.hom hm₂) u))))⟩

/-- Explicit chosen pullback functor `Over Y ⥤ Over X` along `f : X ⟶ Y` in `AsmCat.{u, v} A'`. -/
@[expose] noncomputable def pbFunctor {X Y : AsmCat.{u, v} A'} (f : X ⟶ Y) : Over Y ⥤ Over X where
  obj E := Over.mk (AsmCat.ofHom (pbFstHom (AsmCat.hom f) (AsmCat.hom E.hom)))
  map {E₁ E₂} α := Over.homMk (AsmCat.ofHom {
    toFun p := ⟨(p.1.1, AsmCat.hom α.left p.1.2),
      p.2.trans (DFunLike.congr_fun (congrArg AsmCat.hom α.w) p.1.2).symm⟩
    exists_tracker := by
      refine ⟨pairMapComb iComb (AsmCat.hom α.left).tracker,
        pairMapComb_mem (iComb_mem A') (AsmCat.hom α.left).tracker_mem,
        fun _ _ ⟨⟨a, ha, hax⟩, ⟨b, hb, hbe⟩⟩ ↦ ?_⟩
      obtain ⟨b', hb', hbb'⟩ := (AsmCat.hom α.left).tracker_realizes hbe
      exact ⟨pair a b', mem_papp_pairMapComb ha hb (by simp) hb', realizes_pbAsm_pair hax hbb'⟩ })
    (ConcreteCategory.ext (by ext; rfl))
  map_id _ := Over.OverMorphism.ext (ConcreteCategory.ext (by ext; rfl))
  map_comp _ _ := Over.OverMorphism.ext (ConcreteCategory.ext (by ext; rfl))

/-- Adjunction `Over.map f ⊣ pbFunctor f` in `AsmCat.{u, v} A'`. -/
@[expose] noncomputable def mapPbAdj {X Y : AsmCat.{u, v} A'} (f : X ⟶ Y) :
    Over.map f ⊣ pbFunctor f where
  unit :=
    { app U := Over.homMk (AsmCat.ofHom (pbLift (AsmCat.hom U.hom) (AssemblyHom.id A' U.left.toAsm)
        rfl)) (ConcreteCategory.ext (by ext; rfl))
      naturality _ _ α := Over.OverMorphism.ext (ConcreteCategory.ext (by
        ext u; exact Subtype.ext (Prod.ext (DFunLike.congr_fun (congrArg AsmCat.hom α.w) u) rfl))) }
  counit :=
    { app E := Over.homMk (AsmCat.ofHom (pbSndHom (AsmCat.hom f) (AsmCat.hom E.hom)))
        (ConcreteCategory.ext (by ext p; exact p.2.symm))
      naturality _ _ _ := Over.OverMorphism.ext (ConcreteCategory.ext (by ext; rfl)) }
  left_triangle_components _ := Over.OverMorphism.ext (ConcreteCategory.ext (by ext; rfl))
  right_triangle_components _ := Over.OverMorphism.ext (ConcreteCategory.ext (by
    ext; exact Subtype.ext rfl))

/-- `AsmCat.{u, v} A'` admits functorial chosen pullbacks along every morphism. -/
@[expose, instance_reducible]
noncomputable def asmCatChosenPullbacks (A' : ElementarySubPCA A) :
    ChosenPullbacks (AsmCat.{u, v} A') := fun f ↦ ⟨pbFunctor f, mapPbAdj f⟩

end FiniteLimitsAndPullbacks

section LocalCartesianClosure

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- Fiberwise tracked section `(y, s)` over `y : Y.carrier` in the dependent product $\Pi_f E$. -/
structure PiSection {X Y E : Assembly.{u, v} A} (f : AssemblyHom A' X Y)
    (g : AssemblyHom A' E X) : Type v where
  /-- Base point `y` in `Y`. -/
  base : Y.carrier
  /-- Fiberwise section mapping `x` with `f x = base` into `E`. -/
  sec : ∀ x : X.carrier, f x = base → E.carrier
  /-- Section condition `g (sec x hx) = x` for every `x` in the fiber over `base`. -/
  sec_mem : ∀ (x : X.carrier) (hx : f x = base), g (sec x hx) = x
  /-- Ambient PCA realizer tracking the fiberwise section `sec`. -/
  exists_tracker : ∃ c : A, ∀ (x : X.carrier) (hx : f x = base) (a : A),
    X.Realizes a x → ∃ t ∈ papp c a, E.Realizes t (sec x hx)

/-- Extensionality for fiberwise tracked sections `PiSection`. -/
@[ext] theorem PiSection.ext {X Y E : Assembly.{u, v} A} {f : AssemblyHom A' X Y}
    {g : AssemblyHom A' E X} {p q : PiSection f g} (hb : p.base = q.base)
    (hs : ∀ (x : X.carrier) (hp : f x = p.base) (hq : f x = q.base), p.sec x hp = q.sec x hq) :
    p = q := by
  cases p; cases q; dsimp at hb; subst hb; congr; funext x hx; exact hs x hx hx

/-- Dependent product assembly $\Pi_f E$ over `Y` for `f : X → Y` and `g : E → X`. -/
@[expose] def piAsm {X Y E : Assembly.{u, v} A} (f : AssemblyHom A' X Y)
    (g : AssemblyHom A' E X) : Assembly.{u, v} A where
  carrier := PiSection f g
  Realizes p s := (∃ u ∈ papp fstComb p, Y.Realizes u s.base) ∧
    (∃ c ∈ papp sndComb p, ∀ (x : X.carrier) (hx : f x = s.base) (a : A),
      X.Realizes a x → ∃ t ∈ papp c a, E.Realizes t (s.sec x hx))
  exists_realizer s := let ⟨u, hu⟩ := Y.exists_realizer s.base; let ⟨c, hc⟩ := s.exists_tracker
    ⟨pair u c, ⟨u, by simp, hu⟩, ⟨c, by simp, hc⟩⟩

@[grind =] lemma realizes_piAsm_iff {X Y E : Assembly.{u, v} A} {f : AssemblyHom A' X Y}
    {g : AssemblyHom A' E X} {p : A} {s : (piAsm f g).carrier} :
    (piAsm f g).Realizes p s ↔ (∃ u ∈ papp fstComb p, Y.Realizes u s.base) ∧
      (∃ c ∈ papp sndComb p, ∀ (x : X.carrier) (hx : f x = s.base) (a : A),
        X.Realizes a x → ∃ t ∈ papp c a, E.Realizes t (s.sec x hx)) := Iff.rfl

lemma realizes_piAsm_pair {X Y E : Assembly.{u, v} A} {f : AssemblyHom A' X Y}
    {g : AssemblyHom A' E X} {u c : A} {s : (piAsm f g).carrier} (hu : Y.Realizes u s.base)
    (hc : ∀ (x : X.carrier) (hx : f x = s.base) (a : A),
      X.Realizes a x → ∃ t ∈ papp c a, E.Realizes t (s.sec x hx)) :
    (piAsm f g).Realizes (pair u c) s := ⟨⟨u, by simp, hu⟩, ⟨c, by simp, hc⟩⟩

/-- Canonical bundle projection `piAsm f g → Y`, tracked by `fstComb ∈ A'`. -/
@[expose] def piProjHom {X Y E : Assembly.{u, v} A} (f : AssemblyHom A' X Y)
    (g : AssemblyHom A' E X) : AssemblyHom A' (piAsm f g) Y :=
  ⟨PiSection.base, ⟨fstComb, fstComb_mem A', fun _ _ hp ↦ hp.1⟩⟩

@[simp, grind =] lemma piProjHom_apply {X Y E : Assembly.{u, v} A} (f : AssemblyHom A' X Y)
    (g : AssemblyHom A' E X) (s : (piAsm f g).carrier) : piProjHom f g s = s.base := rfl

private def piMapSecComb (r : A) : A :=
  abst₁ (.app (.app (.const pairComb) (.app (.const fstComb) (.var 0)))
    (.app (.app (.const bComb) (.const r)) (.app (.const sndComb) (.var 0))))

private lemma piMapSecComb_mem {r : A} (hr : r ∈ A') : piMapSecComb r ∈ A' :=
  abst₁_mem ⟨⟨pairComb_mem A', fstComb_mem A', trivial⟩, ⟨bComb_mem A', hr⟩, sndComb_mem A',
    trivial⟩

private lemma mem_papp_piMapSecComb {r p u c : A} (hu : u ∈ papp fstComb p)
    (hc : c ∈ papp sndComb p) : pair u (bCombApp₂ r c) ∈ papp (piMapSecComb r) p :=
  mem_papp_abst₁ (mem_eval_pair_term (mem_eval_capp _ (Part.mem_some p) hu)
    (mem_eval_app₂ (Part.mem_some bComb) (Part.mem_some r) (mem_eval_capp _ (Part.mem_some p) hc)
      (by simp)))

/-- Dependent pushforward functor `Over X ⥤ Over Y` along `f : X ⟶ Y` in `AsmCat.{u, v} A'`. -/
@[expose] noncomputable def piFunctor {X Y : AsmCat.{u, v} A'} (f : X ⟶ Y) : Over X ⥤ Over Y where
  obj E := Over.mk (AsmCat.ofHom (piProjHom (AsmCat.hom f) (AsmCat.hom E.hom)))
  map {E₁ E₂} α := Over.homMk (AsmCat.ofHom {
    toFun s :=
      { base := s.base
        sec x hx := AsmCat.hom α.left (s.sec x hx)
        sec_mem x hx :=
          (DFunLike.congr_fun (congrArg AsmCat.hom α.w) (s.sec x hx)).trans (s.sec_mem x hx)
        exists_tracker := let ⟨c, hc⟩ := s.exists_tracker
          ⟨bCombApp₂ (AsmCat.hom α.left).tracker c, fun x hx a ha ↦
            let ⟨t, ht, hte⟩ := hc x hx a ha
            let ⟨w, hw, hwe⟩ := (AsmCat.hom α.left).tracker_realizes hte
            ⟨w, mem_papp_bCombApp₂ ht hw, hwe⟩⟩ }
    exists_tracker := by
      refine ⟨piMapSecComb (AsmCat.hom α.left).tracker,
        piMapSecComb_mem (AsmCat.hom α.left).tracker_mem,
        fun _ _ ⟨⟨u, hu, huy⟩, ⟨c, hc, hcs⟩⟩ ↦ ?_⟩
      exact ⟨pair u (bCombApp₂ (AsmCat.hom α.left).tracker c), mem_papp_piMapSecComb hu hc,
        realizes_piAsm_pair huy fun x hx a ha ↦
          let ⟨t, ht, hte⟩ := hcs x hx a ha
          let ⟨w, hw, hwe⟩ := (AsmCat.hom α.left).tracker_realizes hte
          ⟨w, mem_papp_bCombApp₂ ht hw, hwe⟩⟩ }) (ConcreteCategory.ext (by ext; rfl))
  map_id _ := Over.OverMorphism.ext (ConcreteCategory.ext (by
    ext; exact PiSection.ext rfl fun _ _ _ ↦ rfl))
  map_comp _ _ := Over.OverMorphism.ext (ConcreteCategory.ext (by
    ext; exact PiSection.ext rfl fun _ _ _ ↦ rfl))

private def piEvalComb : A :=
  abst₁ (.app (.app (.const sndComb) (.app (.const sndComb) (.var 0)))
    (.app (.const fstComb) (.var 0)))

private lemma mem_papp_pairRightAbst (a b : A) :
    pair a b ∈ papp (abst₂App₁ (.app (.app (.const pairComb) (.var 1)) (.var 0)) b) a := by
  rcases mem_papp₂_iff.mp (show pair a b ∈ papp₂ pairComb a b by simp) with ⟨v, hv, hvb⟩
  exact mem_papp_abst₂App₁ (mem_pappPart_iff.mpr ⟨v, by simpa using hv, b, Part.mem_some b, hvb⟩)

/-- Adjunction `pbFunctor f ⊣ piFunctor f` witnessing exponentiability in `AsmCat.{u, v} A'`. -/
noncomputable def pbPiAdj {X Y : AsmCat.{u, v} A'} (f : X ⟶ Y) :
    @ChosenPullbacksAlong.pullback (AsmCat.{u, v} A') _ _ _ f (asmCatChosenPullbacks A' f) ⊣
      piFunctor f where
  unit :=
    { app Z := Over.homMk (AsmCat.ofHom {
        toFun z :=
          { base := AsmCat.hom Z.hom z
            sec x hx := ⟨(x, z), hx⟩
            sec_mem _ _ := rfl
            exists_tracker := let ⟨b, hb⟩ := Z.left.toAsm.exists_realizer z
              ⟨abst₂App₁ (.app (.app (.const pairComb) (.var 1)) (.var 0)) b, fun _ _ _ ha ↦
                ⟨pair _ b, mem_papp_pairRightAbst _ b, realizes_pbAsm_pair ha hb⟩⟩ }
        exists_tracker := by
          let tPair : PCATerm A 2 := .app (.app (.const pairComb) (.var 1)) (.var 0)
          refine ⟨pairSplitComb (AsmCat.hom Z.hom).tracker (abst₂ tPair),
            pairSplitComb_mem (AsmCat.hom Z.hom).tracker_mem
              (abst₂_mem ⟨⟨pairComb_mem A', trivial⟩, trivial⟩), fun z b hb ↦ ?_⟩
          obtain ⟨u, hu, huy⟩ := (AsmCat.hom Z.hom).tracker_realizes hb
          exact ⟨pair u (abst₂App₁ tPair b), mem_papp_pairSplitComb hu (by simp),
            realizes_piAsm_pair huy fun _ _ _ ha ↦
              ⟨pair _ b, mem_papp_pairRightAbst _ b, realizes_pbAsm_pair ha hb⟩⟩ })
        (ConcreteCategory.ext (by ext; rfl))
      naturality {Z₁ Z₂} α := Over.OverMorphism.ext (ConcreteCategory.ext (AssemblyHom.ext fun z ↦
        PiSection.ext (DFunLike.congr_fun (congrArg AsmCat.hom α.w) z)
          fun _ _ _ ↦ Subtype.ext rfl)) }
  counit :=
    { app E := Over.homMk (AsmCat.ofHom {
        toFun p := p.1.2.sec p.1.1 p.2
        exists_tracker := by
          refine ⟨piEvalComb,
            abst₁_mem ⟨⟨sndComb_mem A', sndComb_mem A', trivial⟩, fstComb_mem A', trivial⟩,
            fun ⟨⟨x, s⟩, hx⟩ q ⟨⟨a, ha, hax⟩, ⟨p, hp, ⟨_, _⟩, ⟨c, hc, hcs⟩⟩⟩ ↦ ?_⟩
          obtain ⟨t, ht, hte⟩ := hcs x hx a hax
          exact ⟨t, mem_papp_abst₁ (mem_eval_app
            (mem_eval_capp _ (mem_eval_capp _ (Part.mem_some q) hp) hc)
            (mem_eval_capp _ (Part.mem_some q) ha) ht), hte⟩ })
        (ConcreteCategory.ext (by ext p; exact p.1.2.sec_mem p.1.1 p.2))
      naturality _ _ _ := Over.OverMorphism.ext (ConcreteCategory.ext (by ext; rfl)) }
  left_triangle_components _ := Over.OverMorphism.ext (ConcreteCategory.ext (by
    ext; exact Subtype.ext rfl))
  right_triangle_components _ :=
    Over.OverMorphism.ext (ConcreteCategory.ext (by ext; exact PiSection.ext rfl fun _ _ _ ↦ rfl))

/-- Every morphism in `AsmCat.{u, v} A'` is exponentiable wrt `asmCatChosenPullbacks A'`. -/
@[instance_reducible]
noncomputable def asmCatExponentiable {X Y : AsmCat.{u, v} A'} (f : X ⟶ Y) :
    @ExponentiableMorphism (AsmCat.{u, v} A') _ _ _ f (asmCatChosenPullbacks A' f) :=
  @ExponentiableMorphism.mk _ _ _ _ f (asmCatChosenPullbacks A' f) (piFunctor f) (pbPiAdj f)

/-- `AsmCat.{u, v} A'` is locally Cartesian closed with respect to `asmCatChosenPullbacks A'`. -/
theorem asmCatIsLocallyCartesianClosed (A' : ElementarySubPCA A) :
    @PaperLib.CategoryTheory.IsLocallyCartesianClosed (AsmCat.{u, v} A') _
      (asmCatChosenPullbacks A') :=
  (@PaperLib.CategoryTheory.isLocallyCartesianClosed_iff (AsmCat.{u, v} A') _
    (asmCatChosenPullbacks A')).mpr fun _ _ f ↦ ⟨piFunctor f, ⟨pbPiAdj f⟩⟩

/-- Forgetful functor `AsmCat.{u, v} A' ⥤ Type v` extracting underlying carrier types. -/
@[expose] def forgetFunctor (A' : ElementarySubPCA A) : AsmCat.{u, v} A' ⥤ Type v where
  obj X := X.toAsm.carrier
  map f := TypeCat.ofHom (fun x ↦ AsmCat.hom f x)
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp, grind =] lemma forgetFunctor_obj (A' : ElementarySubPCA A) (X : AsmCat.{u, v} A') :
    (forgetFunctor.{u, v} A').obj X = X.toAsm.carrier := rfl

lemma forgetFunctor_map (A' : ElementarySubPCA A) {X Y : AsmCat.{u, v} A'}
    (f : X ⟶ Y) (x : X.toAsm.carrier) : (forgetFunctor.{u, v} A').map f x = AsmCat.hom f x := rfl

/-- Geometric left-exactness adjunction `forgetFunctor A' ⊣ AsmCat.nablaFunctor A'`. -/
def forgetNablaAdj (A' : ElementarySubPCA A) :
    forgetFunctor.{u, v} A' ⊣ AsmCat.nablaFunctor.{u, v} A' where
  unit :=
    { app X := AsmCat.ofHom ⟨_root_.id, ⟨iComb, iComb_mem A', fun _ s _ ↦ ⟨s, by simp, trivial⟩⟩⟩
      naturality _ _ _ := ConcreteCategory.ext (by ext; rfl) }
  counit := { app _ := TypeCat.ofHom _root_.id, naturality _ _ _ := rfl }
  left_triangle_components _ := rfl
  right_triangle_components _ := ConcreteCategory.ext (by ext; rfl)

/-- The forgetful functor `forgetFunctor A' : AsmCat.{u, v} A' ⥤ Type v` preserves all finite
limits, making `forgetFunctor A' ⊣ AsmCat.nablaFunctor A'` a genuine geometric embedding. -/
theorem forgetFunctor_preservesFiniteLimits (A' : ElementarySubPCA A) :
    PreservesFiniteLimits (forgetFunctor.{u, v} A') := by
  let F := forgetFunctor.{u, v} A'
  have := asmCatHasEqualizers.{u, v} A'
  have := asmCatHasFiniteProducts.{u, v} A'
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) F :=
    ⟨fun {K} ↦
      have : PreservesLimit (Functor.empty.{0} (AsmCat.{u, v} A')) F :=
        preservesLimit_of_preserves_limit_cone (isTerminalUnitAsm.{u, v} A')
          { lift _ := TypeCat.ofHom fun _ ↦ PUnit.unit
            fac _ j := PEmpty.elim j.as
            uniq _ _ _ := rfl }
      preservesLimit_of_iso_diagram F (Functor.emptyExt (Functor.empty.{0} _) K)⟩
  have : PreservesLimitsOfShape (Discrete WalkingPair) F :=
    ⟨fun {K} ↦
      let X := K.obj ⟨.left⟩; let Y := K.obj ⟨.right⟩
      have : PreservesLimit (pair X Y) F :=
        preservesLimit_of_preserves_limit_cone (isLimitProdAsm A' X Y)
          { lift s := TypeCat.ofHom fun t ↦ (s.π.app ⟨.left⟩ t, s.π.app ⟨.right⟩ t)
            fac _ j := by rcases j with ⟨_ | _⟩ <;> rfl
            uniq s m hm := by
              ext t
              exact Prod.ext (congrArg (fun k ↦ k t) (hm ⟨.left⟩))
                (congrArg (fun k ↦ k t) (hm ⟨.right⟩)) }
      preservesLimit_of_iso_diagram F (diagramIsoPair K).symm⟩
  have : PreservesFiniteProducts F :=
    PreservesFiniteProducts.of_preserves_binary_and_terminal F
  have : PreservesLimitsOfShape WalkingParallelPair F :=
    ⟨fun {K} ↦
      let f := K.map WalkingParallelPairHom.left; let g := K.map WalkingParallelPairHom.right
      have : PreservesLimit (parallelPair f g) F :=
        preservesLimit_of_preserves_limit_cone (isLimitEqAsm f g)
          { lift s := TypeCat.ofHom fun t ↦
              ⟨s.π.app .zero t,
                congrArg (fun k ↦ k t)
                  ((s.w WalkingParallelPairHom.left).trans
                    (s.w WalkingParallelPairHom.right).symm)⟩
            fac s j := by
              cases j
              · rfl
              · exact s.w WalkingParallelPairHom.left
            uniq s m hm := by
              ext t
              exact Subtype.ext (congrArg (fun k ↦ k t) (hm .zero)) }
      preservesLimit_of_iso_diagram F (diagramIsoParallelPair K).symm⟩
  exact preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts F

/-- The codiscrete embedding `AsmCat.nablaFunctor A'` preserves all finite limits. -/
theorem nablaFunctor_preservesFiniteLimits (A' : ElementarySubPCA A) :
    PreservesFiniteLimits (AsmCat.nablaFunctor.{u, v} A') :=
  have : PreservesLimitsOfSize.{0, 0} (AsmCat.nablaFunctor.{u, v} A') :=
    (forgetNablaAdj.{u, v} A').rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

/-- **Part 1 Headline Theorem**: Over any PCA `A` and elementary sub-PCA `A'`, `AsmCat.{u, v} A'`
has all finite limits, is locally Cartesian closed (wrt `asmCatChosenPullbacks A'`), and embeds
`Type v` via the geometric embedding `forgetFunctor A' ⊣ AsmCat.nablaFunctor A'`, with both
`forgetFunctor A'` (inverse image) and `AsmCat.nablaFunctor A'` (full faithful direct image)
preserving all finite limits. -/
theorem assembliesCategory_finiteLimits_locallyCCC (A' : ElementarySubPCA A) :
    HasFiniteLimits (AsmCat.{u, v} A') ∧
      @PaperLib.CategoryTheory.IsLocallyCartesianClosed (AsmCat.{u, v} A') _
        (asmCatChosenPullbacks A') ∧
      Nonempty (forgetFunctor.{u, v} A' ⊣ AsmCat.nablaFunctor.{u, v} A') ∧
      PreservesFiniteLimits (forgetFunctor.{u, v} A') ∧
      PreservesFiniteLimits (AsmCat.nablaFunctor.{u, v} A') ∧
      (AsmCat.nablaFunctor.{u, v} A').Full ∧
      (AsmCat.nablaFunctor.{u, v} A').Faithful :=
  ⟨asmCatHasFiniteLimits A', asmCatIsLocallyCartesianClosed A', ⟨forgetNablaAdj A'⟩,
    forgetFunctor_preservesFiniteLimits A', nablaFunctor_preservesFiniteLimits A',
    inferInstance, inferInstance⟩

end LocalCartesianClosure

/-! ### 2. Modest Sets `Mod(A, A')`, Reflection, Exponential Ideal, and Orthogonality -/

/-- Category $\mathsf{Mod}(A, A')$ of modest assemblies over `A` relative to `A'`. -/
@[ext] structure ModCat.{u', v'} {A : Type u'} [PartialCombinatoryAlgebra A]
    (A' : ElementarySubPCA A) : Type (max u' (v' + 1)) where
  /-- Underlying assembly object in `AsmCat A'`. -/
  obj : AsmCat.{u', v'} A'
  /-- Modesty predicate: every realizer determines at most one carrier element. -/
  isModest : obj.toAsm.IsModest

section ModestSets

variable {A : Type u} [PartialCombinatoryAlgebra A]

namespace ModCat

instance instCategory (A' : ElementarySubPCA A) : Category.{max u v} (ModCat.{u, v} A') where
  Hom M N := M.obj ⟶ N.obj
  id M := 𝟙 M.obj
  comp f g := f ≫ g

@[grind =] lemma id_def (A' : ElementarySubPCA A) (M : ModCat.{u, v} A') :
    (𝟙 M : M ⟶ M) = 𝟙 M.obj := rfl

end ModCat

/-- Full and faithful inclusion functor `ModCat.{u, v} A' ⥤ AsmCat.{u, v} A'`. -/
@[expose] def modestInclusion (A' : ElementarySubPCA A) : ModCat.{u, v} A' ⥤ AsmCat.{u, v} A' where
  obj M := M.obj
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp, grind =] lemma modestInclusion_obj (A' : ElementarySubPCA A) (M : ModCat.{u, v} A') :
    (modestInclusion A').obj M = M.obj := rfl

@[simp, grind =] lemma modestInclusion_map {A' : ElementarySubPCA A} {M N : ModCat.{u, v} A'}
    (f : M ⟶ N) : (modestInclusion A').map f = f := rfl

/-- `modestInclusion A'` is full and faithful. -/
def modestInclusionFullyFaithful (A' : ElementarySubPCA A) :
    (modestInclusion.{u, v} A').FullyFaithful where
  preimage f := f
  map_preimage _ := rfl
  preimage_map _ := rfl

instance instFullModestInclusion (A' : ElementarySubPCA A) : (modestInclusion.{u, v} A').Full :=
  (modestInclusionFullyFaithful A').full

instance instFaithfulModestInclusion (A' : ElementarySubPCA A) :
    (modestInclusion.{u, v} A').Faithful :=
  (modestInclusionFullyFaithful A').faithful

/-- Generating co-realizability relation on `S.carrier`: `x` and `y` share a realizer. -/
@[expose] def modestRel (S : Assembly.{u, v} A) (x y : S.carrier) : Prop :=
  ∃ r : A, S.Realizes r x ∧ S.Realizes r y

lemma modestRel_def (S : Assembly.{u, v} A) (x y : S.carrier) :
    modestRel S x y = ∃ r : A, S.Realizes r x ∧ S.Realizes r y := rfl

@[grind =] lemma modestRel_iff {S : Assembly.{u, v} A} {x y : S.carrier} :
    modestRel S x y ↔ ∃ r : A, S.Realizes r x ∧ S.Realizes r y := Iff.rfl

/-- Modest quotient assembly `modestObj S` on `Quot (modestRel S)`. -/
@[expose] def modestObj (S : Assembly.{u, v} A) : Assembly.{u, v} A where
  carrier := Quot (modestRel S)
  Realizes r q := ∃ x : S.carrier, Quot.mk (modestRel S) x = q ∧ S.Realizes r x
  exists_realizer := Quot.ind fun x ↦ let ⟨r, hr⟩ := S.exists_realizer x; ⟨r, x, rfl, hr⟩

@[grind =] lemma realizes_modestObj_iff {S : Assembly.{u, v} A} {r : A}
    {q : (modestObj S).carrier} :
    (modestObj S).Realizes r q ↔ ∃ x : S.carrier, Quot.mk (modestRel S) x = q ∧ S.Realizes r x :=
  Iff.rfl

/-- `modestObj S` is always a modest assembly. -/
theorem isModest_modestObj (S : Assembly.{u, v} A) : (modestObj S).IsModest :=
  fun r _ _ ⟨_, h₁, hx₁⟩ ⟨_, h₂, hx₂⟩ ↦ h₁ ▸ h₂ ▸ Quot.sound ⟨r, hx₁, hx₂⟩

/-- Canonical quotient unit morphism `S → modestObj S`, tracked by `iComb ∈ A'`. -/
@[expose] def modestUnitHom (A' : ElementarySubPCA A) (S : Assembly.{u, v} A) :
    AssemblyHom A' S (modestObj S) :=
  ⟨Quot.mk (modestRel S), ⟨iComb, iComb_mem A', fun x s hs ↦ ⟨s, by simp, x, rfl, hs⟩⟩⟩

@[simp, grind =] lemma modestUnitHom_apply (A' : ElementarySubPCA A) (S : Assembly.{u, v} A)
    (x : S.carrier) : modestUnitHom A' S x = Quot.mk (modestRel S) x := rfl

/-- Universal factorization of any morphism `f : S → M` into a modest assembly `M`. -/
@[expose] noncomputable def modestLift {A' : ElementarySubPCA A} {S : Assembly.{u, v} A}
    {M : Assembly.{u, w} A} (f : AssemblyHom A' S M) (hM : M.IsModest) :
    AssemblyHom A' (modestObj S) M where
  toFun := Quot.lift f fun _ _ ⟨_, hx, hy⟩ ↦ by
    obtain ⟨t₁, ht₁, hfx⟩ := f.tracker_realizes hx
    obtain ⟨t₂, ht₂, hfy⟩ := f.tracker_realizes hy
    cases Part.mem_unique ht₁ ht₂; exact hM hfx hfy
  exists_tracker := ⟨f.tracker, f.tracker_mem, fun _ _ ⟨_, hxq, hx⟩ ↦ by
    subst hxq; exact f.tracker_realizes hx⟩

@[simp, grind =] lemma modestLift_mk {A' : ElementarySubPCA A} {S : Assembly.{u, v} A}
    {M : Assembly.{u, w} A} (f : AssemblyHom A' S M) (hM : M.IsModest) (x : S.carrier) :
    modestLift f hM (Quot.mk (modestRel S) x) = f x := rfl

@[simp] lemma modestLift_comp_modestUnitHom {A' : ElementarySubPCA A} {S : Assembly.{u, v} A}
    {M : Assembly.{u, w} A} (f : AssemblyHom A' S M) (hM : M.IsModest) :
    (modestLift f hM).comp (modestUnitHom A' S) = f := by ext; rfl

lemma modestLift_unique {A' : ElementarySubPCA A} {S : Assembly.{u, v} A} {M : Assembly.{u, w} A}
    (f : AssemblyHom A' S M) (hM : M.IsModest) (g : AssemblyHom A' (modestObj S) M)
    (hg : g.comp (modestUnitHom A' S) = f) : g = modestLift f hM :=
  AssemblyHom.ext <| Quot.ind fun x ↦ DFunLike.congr_fun hg x

/-- Modest reflection functor `AsmCat.{u, v} A' ⥤ ModCat.{u, v} A'`. -/
@[expose] noncomputable def modestReflector (A' : ElementarySubPCA A) :
    AsmCat.{u, v} A' ⥤ ModCat.{u, v} A' where
  obj X := ⟨AsmCat.ofAsm (modestObj X.toAsm), isModest_modestObj X.toAsm⟩
  map {X Y} f := AsmCat.ofHom (modestLift ((modestUnitHom A' Y.toAsm).comp (AsmCat.hom f))
    (isModest_modestObj Y.toAsm))
  map_id _ := by
    change (AsmCat.ofHom _ : AsmCat.ofAsm _ ⟶ AsmCat.ofAsm _) = 𝟙 _
    exact ConcreteCategory.ext (AssemblyHom.ext <| Quot.ind fun _ ↦ rfl)
  map_comp _ _ := by
    change (AsmCat.ofHom _ : AsmCat.ofAsm _ ⟶ AsmCat.ofAsm _) = _
    exact ConcreteCategory.ext (AssemblyHom.ext <| Quot.ind fun _ ↦ rfl)

@[simp, grind =] lemma modestReflector_obj_obj (A' : ElementarySubPCA A)
    (X : AsmCat.{u, v} A') : ((modestReflector A').obj X).obj = AsmCat.ofAsm (modestObj X.toAsm) :=
  rfl

/-- Reflective adjunction `modestReflector A' ⊣ modestInclusion A'`. -/
@[expose] noncomputable def modestAdj (A' : ElementarySubPCA A) :
    modestReflector.{u, v} A' ⊣ modestInclusion.{u, v} A' where
  unit :=
    { app X := AsmCat.ofHom (modestUnitHom A' X.toAsm)
      naturality _ _ _ := ConcreteCategory.ext (by ext; rfl) }
  counit :=
    { app M := AsmCat.ofHom (modestLift (AssemblyHom.id A' M.obj.toAsm) M.isModest)
      naturality _ _ _ := by
        change (AsmCat.ofHom _ : AsmCat.ofAsm _ ⟶ _) ≫ _ = _
        exact ConcreteCategory.ext (AssemblyHom.ext <| Quot.ind fun _ ↦ rfl) }
  left_triangle_components _ := by
    change (AsmCat.ofHom _ : AsmCat.ofAsm _ ⟶ _) ≫ _ = 𝟙 _
    exact ConcreteCategory.ext (AssemblyHom.ext <| Quot.ind fun _ ↦ rfl)
  right_triangle_components _ := ConcreteCategory.ext (by ext; rfl)

/-- An assembly is modest if and only if the modest reflection unit is an isomorphism. -/
theorem isModest_iff_isIso_unit (A' : ElementarySubPCA A) (X : AsmCat.{u, v} A') :
    X.toAsm.IsModest ↔ IsIso ((modestAdj.{u, v} A').unit.app X) := by
  refine ⟨fun hX ↦ ⟨⟨AsmCat.ofHom (modestLift (AssemblyHom.id A' X.toAsm) hX),
      ConcreteCategory.ext (by ext; rfl),
      ConcreteCategory.ext (AssemblyHom.ext <| Quot.ind fun _ ↦ rfl)⟩⟩,
    fun _ r x y hrx hry ↦ ?_⟩
  have hq : AsmCat.hom ((modestAdj A').unit.app X) x =
      AsmCat.hom ((modestAdj A').unit.app X) y := Quot.sound ⟨r, hrx, hry⟩
  have hx := DFunLike.congr_fun
    (congrArg AsmCat.hom (IsIso.hom_inv_id ((modestAdj A').unit.app X))) x
  have hy := DFunLike.congr_fun
    (congrArg AsmCat.hom (IsIso.hom_inv_id ((modestAdj A').unit.app X))) y
  exact hx.symm.trans ((congrArg (AsmCat.hom (inv ((modestAdj A').unit.app X))) hq).trans hy)

private def prodSwapHom (A' : ElementarySubPCA A) (S : Assembly.{u, v} A)
    (T : Assembly.{u, w} A) : AssemblyHom A' (S.prodAsm T) (T.prodAsm S) where
  toFun p := (p.2, p.1)
  exists_tracker := ⟨swapPairComb, swapPairComb_mem A', fun _ _ ⟨⟨_, ha, hx⟩, ⟨_, hb, hy⟩⟩ ↦
    ⟨pair _ _, mem_papp_swapPairComb ha hb, Assembly.realizes_prodAsm_pair hy hx⟩⟩

/-- The modest reflector preserves binary products:
`modestObj (S.prodAsm T) ≅ (modestObj S).prodAsm (modestObj T)` in `AsmCat A'`. -/
noncomputable def modestObjProdAsmIso (A' : ElementarySubPCA A) (S T : Assembly.{u, v} A) :
    AsmCat.ofAsm (A' := A') (modestObj (S.prodAsm T)) ≅
      AsmCat.ofAsm (A' := A') ((modestObj S).prodAsm (modestObj T)) := by
  let fwd : AssemblyHom A' (modestObj (S.prodAsm T)) ((modestObj S).prodAsm (modestObj T)) :=
    modestLift (Assembly.prodLift ((modestUnitHom A' S).comp (Assembly.fstHom A' S T))
      ((modestUnitHom A' T).comp (Assembly.sndHom A' S T)))
      ((isModest_modestObj S).prodAsm (isModest_modestObj T))
  let k1 : AssemblyHom A' (modestObj S) (T.expAsm (modestObj (S.prodAsm T))) :=
    modestLift (Assembly.curryHom (modestUnitHom A' (S.prodAsm T)))
      (isModest_modestObj (S.prodAsm T)).expAsm
  let k2 : AssemblyHom A' (modestObj T) ((modestObj S).expAsm (modestObj (S.prodAsm T))) :=
    modestLift (Assembly.curryHom ((Assembly.uncurryHom k1).comp (prodSwapHom A' T (modestObj S))))
      (isModest_modestObj (S.prodAsm T)).expAsm
  let bwd : AssemblyHom A' ((modestObj S).prodAsm (modestObj T)) (modestObj (S.prodAsm T)) :=
    (Assembly.uncurryHom k2).comp (prodSwapHom A' (modestObj S) (modestObj T))
  refine ⟨AsmCat.ofHom fwd, AsmCat.ofHom bwd, ConcreteCategory.ext (AssemblyHom.ext fun q ↦ ?_),
    ConcreteCategory.ext (AssemblyHom.ext fun p ↦ ?_)⟩
  · rcases Quot.exists_rep q with ⟨⟨_, _⟩, rfl⟩; rfl
  · rcases p with ⟨q₁, q₂⟩
    rcases Quot.exists_rep q₁ with ⟨_, rfl⟩; rcases Quot.exists_rep q₂ with ⟨_, rfl⟩; rfl

private theorem modest_orthogonal_nabla_aux {A'' : ElementarySubPCA A}
    {M : Assembly.{u, v} A} (hM : M.IsModest) (X : Type z)
    (f : AssemblyHom A'' (Assembly.nabla A X) M) :
    (∀ x₁ x₂ : X, f x₁ = f x₂) ∧
    (∀ [Nonempty X], ∃! g : AssemblyHom A'' (Assembly.unitAsm.{u, z} A) M,
      g.comp (Assembly.terminalHom A'' (Assembly.nabla A X)) = f) := by
  have hconst : ∀ x₁ x₂ : X, f x₁ = f x₂ := fun x₁ x₂ ↦ by
    obtain ⟨t₁, ht₁, hm₁⟩ := f.tracker_realizes (x := x₁) (s := kComb) trivial
    obtain ⟨t₂, ht₂, hm₂⟩ := f.tracker_realizes (x := x₂) (s := kComb) trivial
    cases Part.mem_unique ht₁ ht₂; exact hM hm₁ hm₂
  refine ⟨hconst, fun [Nonempty X] ↦ ?_⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨t₀, ht₀, hm₀⟩ := f.tracker_realizes (x := x₀) (s := kComb) trivial
  refine ⟨⟨fun _ ↦ f x₀, ⟨kApp t₀, A''.kApp_mem (A''.papp_mem f.tracker_mem A''.kComb_mem ht₀),
    fun _ _ _ ↦ ⟨t₀, by simp, hm₀⟩⟩⟩, AssemblyHom.ext fun x ↦ hconst x₀ x,
    fun _ hg ↦ AssemblyHom.ext fun ⟨⟩ ↦ DFunLike.congr_fun hg x₀⟩

/-- Every morphism `nabla A X ⟶ M` into a modest assembly `M` is constant, and when `[Nonempty X]`
factors uniquely through `terminalHom`. For `A' = ⊤`, modesty is orthogonality to `∇Bool ⟶ 1`. -/
theorem modest_orthogonal_nabla (A' : ElementarySubPCA A) (M : Assembly.{u, v} A) :
    (M.IsModest → ∀ (X : Type w) (f : AssemblyHom A' (Assembly.nabla A X) M),
      (∀ x₁ x₂ : X, f x₁ = f x₂) ∧
      (∀ [Nonempty X], ∃! g : AssemblyHom A' (Assembly.unitAsm.{u, w} A) M,
        g.comp (Assembly.terminalHom A' (Assembly.nabla A X)) = f)) ∧
    (M.IsModest ↔
      (∀ f : AssemblyHom (⊤ : ElementarySubPCA A) (Assembly.nabla A Bool) M, f true = f false) ∧
      Function.Bijective (fun g : AssemblyHom (⊤ : ElementarySubPCA A)
        (Assembly.unitAsm.{u, 0} A) M ↦
        g.comp (Assembly.terminalHom (⊤ : ElementarySubPCA A) (Assembly.nabla A Bool)))) :=
  ⟨fun hM X f ↦ modest_orthogonal_nabla_aux hM X f,
    ⟨fun hM ↦ ⟨fun f ↦ (modest_orthogonal_nabla_aux hM Bool f).1 true false,
      ⟨fun _ _ heq ↦ AssemblyHom.ext fun ⟨⟩ ↦ DFunLike.congr_fun heq true,
      fun f ↦ let ⟨g, hg, _⟩ := (modest_orthogonal_nabla_aux hM Bool f).2; ⟨g, hg⟩⟩⟩,
    fun ⟨hbool, _⟩ r x y hrx hry ↦ hbool ⟨fun b ↦ cond b x y,
      ⟨kApp r, ElementarySubPCA.mem_top _, fun b _ _ ↦ ⟨r, by simp, by cases b <;> assumption⟩⟩⟩⟩⟩

/-- **Part 2 Headline Theorem**: `ModCat.{u, v} A'` is a full reflective exponential-ideal
subcategory of `AsmCat.{u, v} A'` whose reflector preserves binary products and whose objects are
precisely the assemblies orthogonal to codiscrete maps. -/
theorem modestSets_reflectiveOrthogonal_inAssemblies (A' : ElementarySubPCA A) :
    Nonempty (modestReflector.{u, v} A' ⊣ modestInclusion.{u, v} A') ∧
      (modestInclusion.{u, v} A').Full ∧
      (modestInclusion.{u, v} A').Faithful ∧
      (∀ X : AsmCat.{u, v} A', X.toAsm.IsModest ↔ IsIso ((modestAdj.{u, v} A').unit.app X)) ∧
      (∀ S T : Assembly.{u, v} A,
        Nonempty (AsmCat.ofAsm (A' := A') (modestObj (S.prodAsm T)) ≅
          AsmCat.ofAsm (A' := A') ((modestObj S).prodAsm (modestObj T)))) ∧
      (∀ (S : Assembly.{u, v} A) (T : Assembly.{u, w} A), T.IsModest → (S.expAsm T).IsModest) ∧
      (∀ M : Assembly.{u, v} A,
        (M.IsModest → ∀ (X : Type w) (f : AssemblyHom A' (Assembly.nabla A X) M),
          (∀ x₁ x₂ : X, f x₁ = f x₂) ∧
          (∀ [Nonempty X], ∃! g : AssemblyHom A' (Assembly.unitAsm.{u, w} A) M,
            g.comp (Assembly.terminalHom A' (Assembly.nabla A X)) = f)) ∧
        (M.IsModest ↔
          (∀ f : AssemblyHom (⊤ : ElementarySubPCA A) (Assembly.nabla A Bool) M,
            f true = f false) ∧
          Function.Bijective (fun g : AssemblyHom (⊤ : ElementarySubPCA A)
            (Assembly.unitAsm.{u, 0} A) M ↦
            g.comp (Assembly.terminalHom (⊤ : ElementarySubPCA A) (Assembly.nabla A Bool))))) :=
  ⟨⟨modestAdj A'⟩, inferInstance, inferInstance, isModest_iff_isIso_unit A',
    fun S T ↦ ⟨modestObjProdAsmIso A' S T⟩, fun _ _ hT ↦ hT.expAsm,
    modest_orthogonal_nabla.{u, v, w} A'⟩

end ModestSets

end PaperLib.Logic.Realizability.Assemblies
