/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.FiveLemma
public import PaperLib.AlgebraicTopology.Cohomology.ProjectiveSpaceRing
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.FiberwiseBasis
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Cup

import Mathlib.Topology.Compactness.Compact
import TauCeti.Algebra.Category.ModuleCat.Biproducts
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# Compact-Base Leray–Hirsch Theorem and Absolute Mayer–Vietoris Cup Derivation

Establishes two foundational singular-cohomology results over an arbitrary commutative ring `k`
under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Absolute Mayer–Vietoris Cup-Product Derivation (`\label{thm:sct-clh-mv-cup}`)**:
   for an open cover `{U, V}` of `X`, `a ∈ H^p(U ∩ V; k)`, and `b ∈ H^q(X; k)`,
   `δ(a ⌣ b|_{U∩V}) = δ(a) ⌣ b` in `H^{p+q+1}(X; k)`.
2. **Compact-Base Leray–Hirsch Theorem (`\label{thm:sct-clh-main}`)**:
   for a continuous map `π : E ⟶ B` locally trivial with fiber `F` over a compact space `B`,
   with `H_p(F; k)` projective for all `p` and finitely generated for `p ≤ n`, and global classes
   `c p : ι p → H^p(E; k)` restricting to a `k`-basis on every fiber, the Leray–Hirsch map
   `⨁_{p + q = n} ⨁_{i : ι p} H^q(B; k) ⟶ H^n(E; k)` sending `(a_{p,i})` to
   `∑ π^*(a_{p,i}) ⌣ c_{p,i}` is bijective; when `c 0 i₀ = 1`, `π^*` is injective.
3. **Ground Witness and Sharpness (`\label{prop:sct-clh-ground}`)**:
   verified on `PUnit × PUnit → PUnit` over `ℤ`, with a sharpness counterexample showing the
   fiberwise spanning hypothesis cannot be dropped.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN 978-0-521-79540-1,
  Theorem 4D.1 (Leray–Hirsch) and Section 3.2.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies **76**,
  Princeton University Press, 1974, ISBN 978-0-691-08122-9, §10.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open HomologicalComplex Set Topology TauCeti
open scoped DirectSum

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.CompactLerayHirsch

universe w

local notation "uM(" k ")" => 𝟙_ (ModuleCat k)

/-! ### 1. Absolute Mayer–Vietoris Cup-Product Derivation -/

section MayerVietorisCup

open TauCeti.ChainComplex (cupCochain cupCycles iCycles_cupCycles d_comp_cupCochain
  cupCochain_naturality iCycles_cyclesMap_linearYonedaFunctor_map_apply)

variable {k : Type w} [CommRing k] {X : TopCat.{w}}
  {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)

private lemma chainComplexMap_comp_subtypeVal {W₁ W₂ : Set X} (hW : W₁ ⊆ W₂) (m : ℕ)
    (z : ((TopCat.toSSet.obj X).chainComplex uM(k)).X m ⟶ uM(k)) :
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hW)))
        uM(k)).f m ≫
      ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal W₂)))
        uM(k)).f m ≫ z) =
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal W₁)))
        uM(k)).f m ≫ z := by
  rw [← Category.assoc, ← HomologicalComplex.comp_f, ← Functor.map_comp, ← Functor.map_comp]
  rfl

private lemma chainComplexMap_toSmall_comp {W : Set X} {i : Fin 2} (hWi : W ⊆ ![U, V] i) (m : ℕ)
    (z : ((TopCat.toSSet.obj X).chainComplex uM(k)).X m ⟶ uM(k)) :
    (SSet.chainComplexMap (TopCat.toSmallSingularSubcomplex ![U, V] hWi) uM(k)).f m ≫
      ((SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι uM(k)).f m ≫ z) =
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal W)))
        uM(k)).f m ≫ z := by
  rw [← Category.assoc, ← HomologicalComplex.comp_f, ← Functor.map_comp,
    TopCat.toSmallSingularSubcomplex_ι]

private lemma mv_abs_lift_component_d {W : Set X} {i : Fin 2} (hWi : W ⊆ ![U, V] i) {p : ℕ}
    (x₂ : ((TopCat.of ↥U).singularCochainComplex uM(k) k uM(k) ⊞
      (TopCat.of ↥V).singularCochainComplex uM(k) k uM(k)).X p)
    (π : (TopCat.of ↥U).singularCochainComplex uM(k) k uM(k) ⊞
        (TopCat.of ↥V).singularCochainComplex uM(k) k uM(k) ⟶
      (TopCat.of ↥W).singularCochainComplex uM(k) k uM(k))
    (z : ((TopCat.toSSet.obj X).chainComplex uM(k)).X (p + 1) ⟶ uM(k))
    (hd : ((TopCat.of ↥U).singularCochainComplex uM(k) k uM(k) ⊞
        (TopCat.of ↥V).singularCochainComplex uM(k) k uM(k)).d p (p + 1) x₂ =
      ((SSet.mayerVietorisCochainShortComplex uM(k) k uM(k)
        (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V).toCommSq).f.f (p + 1))
          ((SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι uM(k)).f (p + 1) ≫ z))
    (hπ : (SSet.mayerVietorisCochainShortComplex uM(k) k uM(k)
        (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V).toCommSq).f ≫ π =
      SSet.cochainComplexMap (TopCat.toSmallSingularSubcomplex ![U, V] hWi)) :
    ((TopCat.toSSet.obj (TopCat.of ↥W)).chainComplex uM(k)).d (p + 1) p ≫ π.f p x₂ =
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal W)))
        uM(k)).f (p + 1) ≫ z := by
  refine (HomologicalComplex.Hom.comm_apply π p (p + 1) x₂).trans
    ((congrArg (π.f _) hd).trans ?_)
  refine ((ModuleCat.comp_apply _ _ _).symm.trans
    (ConcreteCategory.congr_hom (congrArg (fun f ↦ f.f (p + 1)) hπ) _)).trans ?_
  exact (SSet.cochainComplexMap_f_apply _ _ _).trans (chainComplexMap_toSmall_comp hWi (p + 1) z)

private lemma mv_abs_cup_coboundary {W : Set X} {p q : ℕ} (h' : p + 1 + q = p + q + 1)
    (φ : ((TopCat.toSSet.obj (TopCat.of ↥W)).chainComplex uM(k)).X p ⟶ uM(k))
    (z : ((TopCat.toSSet.obj X).chainComplex uM(k)).X (p + 1) ⟶ uM(k))
    (ψ : ((TopCat.toSSet.obj X).chainComplex uM(k)).X q ⟶ uM(k))
    (hψ : ((TopCat.toSSet.obj X).chainComplex uM(k)).d (q + 1) q ≫ ψ = 0)
    (hφ : ((TopCat.toSSet.obj (TopCat.of ↥W)).chainComplex uM(k)).d (p + 1) p
        ≫ φ =
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal W)))
        uM(k)).f (p + 1) ≫ z) :
    ((TopCat.toSSet.obj (TopCat.of ↥W)).chainComplex uM(k)).d (p + q + 1) (p + q) ≫
        cupCochain k ((TopCat.of ↥W).alexanderWhitneyDiagonal (λ_ uM(k)).inv)
          (λ_ uM(k)).hom p q (p + q) rfl φ
        ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal W)))
          uM(k)).f q ≫ ψ) =
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal W)))
        uM(k)).f (p + q + 1) ≫ cupCochain k (X.alexanderWhitneyDiagonal (λ_ uM(k)).inv)
        (λ_ uM(k)).hom (p + 1) q (p + q + 1) h' z ψ := by
  have hψW :
      ((TopCat.toSSet.obj (TopCat.of ↥W)).chainComplex uM(k)).d (q + 1) q ≫
        ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal W)))
          uM(k)).f q ≫ ψ) = 0 := by
    rw [← Category.assoc, ← HomologicalComplex.Hom.comm, Category.assoc, hψ, Limits.comp_zero]
  rw [d_comp_cupCochain (k := k) ((TopCat.of ↥W).alexanderWhitneyDiagonal (λ_ uM(k)).inv)
    (λ_ uM(k)).hom p q (p + q) rfl φ _]
  rw [hφ, hψW, map_zero, smul_zero, add_zero]
  exact cupCochain_naturality (k := k) (X.alexanderWhitneyDiagonal (λ_ uM(k)).inv)
    (λ_ uM(k)).hom
    ((TopCat.of ↥W).alexanderWhitneyDiagonal (λ_ uM(k)).inv)
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal W))) _)
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal W))) _)
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal W))) _)
    (TopCat.alexanderWhitneyDiagonal_naturality (TopCat.ofHom (ContinuousMap.subtypeVal W))
      (λ_ uM(k)).inv) (p + 1) q (p + q + 1) h' z ψ

/-- **Absolute Mayer–Vietoris Cup-Product Derivation**: for open sets `U, V ⊆ X` covering `X`,
`a ∈ H^p(U ∩ V; k)`, and `b ∈ H^q(X; k)`, the Mayer–Vietoris connecting morphism satisfies
`δ(a ⌣ b|_{U ∩ V}) = δ(a) ⌣ b` (`\label{thm:sct-clh-mv-cup}`). -/
theorem singularCohomologyMayerVietorisδ_singularCup {p q n p' m : ℕ}
    (h : p + q = n) (hp : p + 1 = p') (hm : n + 1 = m) (h' : p' + q = m)
    (a : (TopCat.of ↥(U ∩ V)).singularCohomology uM(k) k uM(k) p)
    (b : X.singularCohomology uM(k) k uM(k) q) :
    TopCat.singularCohomologyMayerVietorisδ uM(k) k uM(k) hU hV hUV n m hm
        ((TopCat.of ↥(U ∩ V)).singularCup k (λ_ uM(k)).inv
          (λ_ uM(k)).hom p q n h a
          (TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal (U ∩ V))) q b)) =
      X.singularCup k (λ_ uM(k)).inv (λ_ uM(k)).hom
        p' q m h'
        (TopCat.singularCohomologyMayerVietorisδ uM(k) k uM(k) hU hV hUV p p' hp a) b := by
  subst hp hm h
  let CU := (TopCat.of ↥U).singularCochainComplex uM(k) k uM(k)
  let CV := (TopCat.of ↥V).singularCochainComplex uM(k) k uM(k)
  obtain ⟨β, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q b
  obtain ⟨ζ, hζ⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ (p + 1)
    (TopCat.singularCohomologyMayerVietorisδ uM(k) k uM(k) hU hV hUV p (p + 1) rfl a)
  have hS := SSet.shortExact_mayerVietorisCochainShortComplex uM(k) k uM(k)
    (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V)
  have hδ : (hS.δ p (p + 1) rfl).hom a = (((X.smallSingularSubcomplex ![U, V] : SSet).chainComplex
        uM(k)).linearYonedaObj k uM(k)).homologyπ
        (p + 1) (cyclesMap (SSet.cochainComplexMap (R := uM(k)) (k := k) (M := uM(k))
          (X.smallSingularSubcomplex ![U, V]).ι) (p + 1) ζ) := by
    have he := ConcreteCategory.congr_hom
      (TopCat.singularCohomologyMayerVietorisδ_comp_homologyMap uM(k) k uM(k)
        hU hV hUV p (p + 1) rfl) a
    rw [ConcreteCategory.comp_apply, ← hζ, moduleCat_homologyMap_homologyπ,
      SSet.mayerVietorisCochainδ_def uM(k) k uM(k)
        (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V) p (p + 1) rfl] at he
    exact he.symm
  obtain ⟨x₂, α, hd, hg, rfl⟩ := hS.moduleCat_exists_d_eq_of_δ_eq p (p + 1) rfl a _ hδ
  have _ : IsIso (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := uM(k)) (k := k) (M := uM(k))
        (X.smallSingularSubcomplex ![U, V]).ι) (p + q + 1)) := by
    have _ := TauCeti.quasiIso_cochainComplexMap_smallSingularSubcomplex_ι uM(k) k uM(k)
      ![U, V] (hU.vecCons hV) ((U.iUnion_vecCons_pair V).trans hUV)
    infer_instance
  apply (ModuleCat.mono_iff_injective (HomologicalComplex.homologyMap
    (SSet.cochainComplexMap (R := uM(k)) (k := k) (M := uM(k))
      (X.smallSingularSubcomplex ![U, V]).ι) (p + q + 1))).1 inferInstance
  rw [← ConcreteCategory.comp_apply,
    TopCat.singularCohomologyMayerVietorisδ_comp_homologyMap
      uM(k) k uM(k) hU hV hUV (p + q) (p + q + 1) rfl,
    SSet.mayerVietorisCochainδ_def uM(k) k uM(k)
      (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V) (p + q) (p + q + 1) rfl,
    ← hζ, TopCat.singularCohomologyMap, moduleCat_homologyMap_homologyπ,
    TopCat.singularCup_homologyπ, TopCat.singularCup_homologyπ, moduleCat_homologyMap_homologyπ]
  set yU : ((TopCat.toSSet.obj (TopCat.of ↥U)).chainComplex uM(k)).X p ⟶ uM(k) :=
    ((biprod.fst : CU ⊞ CV ⟶ CU).f p).hom x₂
  set yV : ((TopCat.toSSet.obj (TopCat.of ↥V)).chainComplex uM(k)).X p ⟶ uM(k) :=
    ((biprod.snd : CU ⊞ CV ⟶ CV).f p).hom x₂
  set b' : ((TopCat.toSSet.obj X).chainComplex uM(k)).X q ⟶ uM(k) :=
    (X.singularCochainComplex uM(k) k uM(k)).iCycles q β
  set z' : ((TopCat.toSSet.obj X).chainComplex uM(k)).X (p + 1) ⟶ uM(k) :=
    (X.singularCochainComplex uM(k) k uM(k)).iCycles (p + 1) ζ
  have hb'_d : ((TopCat.toSSet.obj X).chainComplex uM(k)).d (q + 1) q ≫ b' = 0 :=
    by
      rw [← TauCeti.ChainComplex.linearYonedaObj_d_apply]
      exact (X.singularCochainComplex uM(k) k uM(k)).moduleCat_d_iCycles_apply q (q + 1) β
  let cU : CU.X (p + q) := cupCochain k ((TopCat.of ↥U).alexanderWhitneyDiagonal (λ_ uM(k)).inv)
    (λ_ uM(k)).hom p q (p + q) rfl yU ((SSet.chainComplexMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.subtypeVal U))) uM(k)).f q ≫ b')
  let cV : CV.X (p + q) := cupCochain k ((TopCat.of ↥V).alexanderWhitneyDiagonal (λ_ uM(k)).inv)
    (λ_ uM(k)).hom p q (p + q) rfl yV ((SSet.chainComplexMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.subtypeVal V))) uM(k)).f q ≫ b')
  let liftCup : (CU ⊞ CV).X (p + q) :=
    ((biprod.inl : CU ⟶ CU ⊞ CV).f (p + q)).hom cU +
    ((biprod.inr : CV ⟶ CU ⊞ CV).f (p + q)).hom cV
  refine hS.moduleCat_δ_homologyπ (p + q) (p + q + 1) rfl _ liftCup ?_ _ ?_
  · have hg' : (SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left))) uM(k)).f p ≫ yU -
      (SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right))) uM(k)).f p ≫ yV =
      ((TopCat.of ↥(U ∩ V)).singularCochainComplex uM(k) k uM(k)).iCycles p α := by
      have h1 : x₂ = ((biprod.inl : CU ⟶ CU ⊞ CV).f p).hom yU +
          ((biprod.inr : CV ⟶ CU ⊞ CV).f p).hom yV := by
        have htot := ConcreteCategory.congr_hom
          (congrArg (fun f ↦ f.f p) (biprod.total (X := CU) (Y := CV))) x₂
        rw [HomologicalComplex.id_f] at htot; change _ = x₂ at htot
        simpa only [HomologicalComplex.add_f_apply, HomologicalComplex.comp_f,
          ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply,
          yU, yV] using htot.symm
      rw [h1, map_add] at hg
      have hL1 : ((SSet.mayerVietorisCochainShortComplex uM(k) k uM(k)
          (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V).toCommSq).g.f p).hom
          (((biprod.inl : CU ⟶ CU ⊞ CV).f p).hom yU) = (SSet.chainComplexMap (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left))) uM(k)).f p ≫ yU := by
        rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f]
        erw [biprod.inl_desc]; exact SSet.cochainComplexMap_f_apply _ _ _
      have hR1 : ((SSet.mayerVietorisCochainShortComplex uM(k) k uM(k)
          (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V).toCommSq).g.f p).hom
          (((biprod.inr : CV ⟶ CU ⊞ CV).f p).hom yV) = -((SSet.chainComplexMap
            (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)))
            uM(k)).f p ≫ yV) := by
        rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f]
        erw [biprod.inr_desc]; rw [HomologicalComplex.neg_f_apply]
        exact congrArg Neg.neg (SSet.cochainComplexMap_f_apply _ _ _)
      rw [hL1, hR1] at hg; exact (sub_eq_add_neg _ _).trans hg
    have hnatW : ∀ {W : Set X} (hW : U ∩ V ⊆ W)
        (yW : ((TopCat.toSSet.obj (TopCat.of ↥W)).chainComplex uM(k)).X p ⟶ uM(k)),
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hW)))
          uM(k)).f (p + q) ≫ cupCochain k ((TopCat.of ↥W).alexanderWhitneyDiagonal
          (λ_ uM(k)).inv) (λ_ uM(k)).hom p q (p + q) rfl yW ((SSet.chainComplexMap
          (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal W))) uM(k)).f q ≫ b') =
        cupCochain k ((TopCat.of ↥(U ∩ V)).alexanderWhitneyDiagonal (λ_ uM(k)).inv)
          (λ_ uM(k)).hom p q (p + q) rfl ((SSet.chainComplexMap (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion hW))) uM(k)).f p ≫ yW)
          ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom
            (ContinuousMap.subtypeVal (U ∩ V)))) uM(k)).f q ≫ b') := fun {W} hW yW ↦ by
      have hn := cupCochain_naturality (k := k)
        ((TopCat.of ↥W).alexanderWhitneyDiagonal (λ_ uM(k)).inv) (λ_ uM(k)).hom
        ((TopCat.of ↥(U ∩ V)).alexanderWhitneyDiagonal (λ_ uM(k)).inv)
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hW))) _)
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hW))) _)
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hW))) _)
        (TopCat.alexanderWhitneyDiagonal_naturality (TopCat.ofHom (ContinuousMap.inclusion hW))
          (λ_ uM(k)).inv) p q (p + q) rfl yW
        ((SSet.chainComplexMap (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.subtypeVal W))) uM(k)).f q ≫ b')
      rw [chainComplexMap_comp_subtypeVal hW q b'] at hn; exact hn.symm
    have hLhs : ((SSet.mayerVietorisCochainShortComplex uM(k) k uM(k)
        (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V).toCommSq).g.f (p + q)).hom
        liftCup = cupCochain k ((TopCat.of ↥(U ∩ V)).alexanderWhitneyDiagonal (λ_ uM(k)).inv)
        (λ_ uM(k)).hom p q (p + q) rfl
        ((SSet.chainComplexMap (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left))) uM(k)).f p ≫ yU -
         (SSet.chainComplexMap (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right))) uM(k)).f p ≫ yV)
        ((SSet.chainComplexMap (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.subtypeVal (U ∩ V)))) uM(k)).f q ≫ b') := by
      dsimp only [liftCup]; rw [map_add]
      have h1 : ((SSet.mayerVietorisCochainShortComplex uM(k) k uM(k)
          (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V).toCommSq).g.f (p + q)).hom
          (((biprod.inl : CU ⟶ CU ⊞ CV).f (p + q)).hom cU) =
          cupCochain k ((TopCat.of ↥(U ∩ V)).alexanderWhitneyDiagonal (λ_ uM(k)).inv)
            (λ_ uM(k)).hom p q (p + q) rfl ((SSet.chainComplexMap (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left))) uM(k)).f p ≫ yU)
            ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom
              (ContinuousMap.subtypeVal (U ∩ V)))) uM(k)).f q ≫ b') := by
        rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f]
        erw [biprod.inl_desc]; rw [SSet.cochainComplexMap_f_apply]
        exact hnatW Set.inter_subset_left yU
      have h2 : ((SSet.mayerVietorisCochainShortComplex uM(k) k uM(k)
          (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V).toCommSq).g.f (p + q)).hom
          (((biprod.inr : CV ⟶ CU ⊞ CV).f (p + q)).hom cV) =
          -(cupCochain k ((TopCat.of ↥(U ∩ V)).alexanderWhitneyDiagonal (λ_ uM(k)).inv)
            (λ_ uM(k)).hom p q (p + q) rfl ((SSet.chainComplexMap (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right))) uM(k)).f p ≫ yV)
            ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom
              (ContinuousMap.subtypeVal (U ∩ V)))) uM(k)).f q ≫ b')) := by
        rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f]
        erw [biprod.inr_desc]; rw [HomologicalComplex.neg_f_apply]
        exact congrArg Neg.neg ((SSet.cochainComplexMap_f_apply _ _ _).trans
          (hnatW Set.inter_subset_right yV))
      rw [h1, h2, map_sub, LinearMap.sub_apply]; exact (sub_eq_add_neg _ _).symm
    refine hLhs.trans ?_
    refine (congrArg (fun φ ↦ cupCochain k
      ((TopCat.of ↥(U ∩ V)).alexanderWhitneyDiagonal (λ_ uM(k)).inv) (λ_ uM(k)).hom
      p q (p + q) rfl φ ((SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal (U ∩ V)))) uM(k)).f q ≫ b')) hg').trans ?_
    rw [iCycles_cupCycles, iCycles_cyclesMap_linearYonedaFunctor_map_apply]
  · have hd' : (CU ⊞ CV).d p (p + 1) x₂ = ((SSet.mayerVietorisCochainShortComplex uM(k) k uM(k)
        (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V).toCommSq).f.f (p + 1))
          ((SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι uM(k)).f
            (p + 1) ≫ z') := by
      simpa only [iCycles_cyclesMap_linearYonedaFunctor_map_apply, z'] using hd
    have hdU : ((TopCat.toSSet.obj (TopCat.of ↥U)).chainComplex uM(k)).d (p + 1) p ≫ yU =
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
          uM(k)).f (p + 1) ≫ z' :=
      mv_abs_lift_component_d (i := 0) (Matrix.cons_val_zero U ![V]).superset x₂ biprod.fst z' hd'
        (by erw [biprod.lift_fst])
    have hdV : ((TopCat.toSSet.obj (TopCat.of ↥V)).chainComplex uM(k)).d (p + 1) p ≫ yV =
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V)))
          uM(k)).f (p + 1) ≫ z' :=
      mv_abs_lift_component_d (i := 1)
        ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset
        x₂ biprod.snd z' hd' (by erw [biprod.lift_snd])
    have hcbU := mv_abs_cup_coboundary h' yU z' b' hb'_d hdU
    have hcbV := mv_abs_cup_coboundary h' yV z' b' hb'_d hdV
    have hinj : ∀ a₁ a₂ : (CU ⊞ CV).X (p + q + 1),
        ((biprod.fst : CU ⊞ CV ⟶ CU).f (p + q + 1)).hom a₁ =
          ((biprod.fst : CU ⊞ CV ⟶ CU).f (p + q + 1)).hom a₂ →
        ((biprod.snd : CU ⊞ CV ⟶ CV).f (p + q + 1)).hom a₁ =
          ((biprod.snd : CU ⊞ CV ⟶ CV).f (p + q + 1)).hom a₂ → a₁ = a₂ :=
      fun a₁ a₂ hf hs ↦ by
        have ht := fun a ↦ ConcreteCategory.congr_hom
          (congrArg (fun f ↦ f.f (p + q + 1)) (biprod.total (X := CU) (Y := CV))) a
        have h1 := ht a₁; have h2 := ht a₂
        rw [HomologicalComplex.id_f] at h1 h2; change _ = a₁ at h1; change _ = a₂ at h2
        simp only [HomologicalComplex.add_f_apply, HomologicalComplex.comp_f,
          ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply] at h1 h2
        rw [← h1, ← h2, hf, hs]
    apply hinj
    · have hl : ((biprod.fst : CU ⊞ CV ⟶ CU).f (p + q + 1)).hom
          ((CU ⊞ CV).d (p + q) (p + q + 1) liftCup) =
          ((TopCat.toSSet.obj (TopCat.of ↥U)).chainComplex uM(k)).d (p + q + 1) (p + q)
            ≫ cU := by
        rw [← HomologicalComplex.Hom.comm_apply (biprod.fst : CU ⊞ CV ⟶ CU)]
        dsimp only [liftCup]; rw [map_add]
        have h1 : ((biprod.fst : CU ⊞ CV ⟶ CU).f (p + q)).hom
            (((biprod.inl : CU ⟶ CU ⊞ CV).f (p + q)).hom cU) = cU := by
          rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f,
            biprod.inl_fst]; rfl
        have h2 : ((biprod.fst : CU ⊞ CV ⟶ CU).f (p + q)).hom
            (((biprod.inr : CV ⟶ CU ⊞ CV).f (p + q)).hom cV) = 0 := by
          rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f,
            biprod.inr_fst]; rfl
        rw [h1, h2, add_zero]; rfl
      rw [hl, hcbU, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f]
      erw [biprod.lift_fst]; rw [SSet.cochainComplexMap_f_apply,
        iCycles_cyclesMap_linearYonedaFunctor_map_apply, iCycles_cupCycles]
      exact chainComplexMap_toSmall_comp (k := k) (i := 0) (Matrix.cons_val_zero U ![V]).superset
        (p + q + 1) _
    · have hr : ((biprod.snd : CU ⊞ CV ⟶ CV).f (p + q + 1)).hom
          ((CU ⊞ CV).d (p + q) (p + q + 1) liftCup) =
          ((TopCat.toSSet.obj (TopCat.of ↥V)).chainComplex uM(k)).d (p + q + 1) (p + q)
            ≫ cV := by
        rw [← HomologicalComplex.Hom.comm_apply (biprod.snd : CU ⊞ CV ⟶ CV)]
        dsimp only [liftCup]; rw [map_add]
        have h1 : ((biprod.snd : CU ⊞ CV ⟶ CV).f (p + q)).hom
            (((biprod.inl : CU ⟶ CU ⊞ CV).f (p + q)).hom cU) = 0 := by
          rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f,
            biprod.inl_snd]; rfl
        have h2 : ((biprod.snd : CU ⊞ CV ⟶ CV).f (p + q)).hom
            (((biprod.inr : CV ⟶ CU ⊞ CV).f (p + q)).hom cV) = cV := by
          rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f,
            biprod.inr_snd]; rfl
        rw [h1, h2, zero_add]; rfl
      rw [hr, hcbV, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f]
      erw [biprod.lift_snd]; rw [SSet.cochainComplexMap_f_apply,
        iCycles_cyclesMap_linearYonedaFunctor_map_apply, iCycles_cupCycles]
      exact chainComplexMap_toSmall_comp (k := k) (i := 1)
        ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset (p + q + 1) _

end MayerVietorisCup

/-! ### 2. Global Leray–Hirsch Map, Mayer–Vietoris Gluing, and Compact Bases -/

section CompactLerayHirsch

attribute [local instance high] ModuleCat.hasColimitsOfShape

variable {k : Type w} [CommRing k]

/-- Index type `Σ (p, q) with p + q = n, ι p` for the degree-`n` Leray–Hirsch direct sum
(`\label{def:sct-clh-map}`). -/
abbrev LHIdx (ι : ℕ → Type w) (n : ℕ) : Type w :=
  Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, ι pq.1.1

/-- Source module `⨁_{p + q = n} ⨁_{i : ι p} H^q(B; k)` of the degree-`n` Leray–Hirsch map
(`\label{def:sct-clh-map}`). -/
abbrev LHSource (R : Type w) [CommRing R] (B : TopCat.{w}) (ι : ℕ → Type w) (n : ℕ) :
    Type w :=
  ⨁ j : LHIdx ι n,
    B.singularCohomology uM(R) R uM(R) j.1.1.2

/-- **Global Leray–Hirsch Map** for any continuous map `π : E ⟶ B` and classes
`c p : ι p → H^p(E; k)`, sending `(a_{p,i})` to `∑ π^*(a_{p,i}) ⌣ c p i`
(`\label{def:sct-clh-map}`). -/
def lerayHirschMap {E B : TopCat.{w}} (π : E ⟶ B) (n : ℕ) {ι : ℕ → Type w}
    [∀ p, DecidableEq (ι p)]
    (c : ∀ p, ι p → E.singularCohomology uM(k) k uM(k) p) :
    LHSource k B ι n →ₗ[k]
      E.singularCohomology uM(k) k uM(k) n :=
  DirectSum.toModule k _ _ fun j ↦ (E.singularCup k (λ_ _).inv (λ_ _).hom j.1.1.2 j.1.1.1 n
        (by rw [add_comm]; exact j.1.2)).flip (c j.1.1.1 j.2) ∘ₗ
      (TopCat.singularCohomologyMap π j.1.1.2).hom

/-- Evaluation of `lerayHirschMap` on a single summand (`\label{def:sct-clh-map}`). -/
@[simp] theorem lerayHirschMap_lof {E B : TopCat.{w}} (π : E ⟶ B) (n : ℕ) {ι : ℕ → Type w}
    [∀ p, DecidableEq (ι p)]
    (c : ∀ p, ι p → E.singularCohomology uM(k) k uM(k) p)
    (p q : ℕ) (h : p + q = n) (i : ι p)
    (a : B.singularCohomology uM(k) k uM(k) q) :
    lerayHirschMap π n c (DirectSum.lof k _ (fun j : LHIdx ι n ↦
        B.singularCohomology uM(k) k uM(k) j.1.1.2)
        ⟨⟨(p, q), h⟩, i⟩ a) = E.singularCup k (λ_ _).inv (λ_ _).hom q p n (by omega)
        (TopCat.singularCohomologyMap π q a) (c p i) := by
  simp [lerayHirschMap]

/-- Functorial base pullback on `LHSource` along `f : B ⟶ B'` (`\label{def:sct-clh-map}`). -/
def lhSourceMap {B B' : TopCat.{w}} (f : B ⟶ B') {ι : ℕ → Type w} (n : ℕ) :
    LHSource k B' ι n →ₗ[k] LHSource k B ι n :=
  DirectSum.lmap fun j : LHIdx ι n ↦ (TopCat.singularCohomologyMap (R := uM(k)) (k := k)
      (M := uM(k)) f j.1.1.2).hom

/-- **Naturality of `lerayHirschMap`** under commutative squares `φ ≫ π' = π ≫ f`
(`\label{lem:sct-clh-nat}`). -/
theorem singularCohomologyMap_lerayHirschMap {E B E' B' : TopCat.{w}}
    (π : E ⟶ B) (π' : E' ⟶ B') (φ : E ⟶ E') (f : B ⟶ B') (hsq : φ ≫ π' = π ≫ f)
    (n : ℕ) {ι : ℕ → Type w} [∀ p, DecidableEq (ι p)]
    (c : ∀ p, ι p → E'.singularCohomology uM(k) k uM(k) p)
    (a : LHSource k B' ι n) :
    TopCat.singularCohomologyMap φ n (lerayHirschMap π' n c a) =
      lerayHirschMap π n (fun p i ↦ TopCat.singularCohomologyMap φ p (c p i))
        (lhSourceMap f n a) := by
  suffices h : (TopCat.singularCohomologyMap φ n).hom ∘ₗ lerayHirschMap π' n c =
      lerayHirschMap π n (fun p i ↦ TopCat.singularCohomologyMap φ p (c p i)) ∘ₗ
        lhSourceMap f n from LinearMap.congr_fun h a
  refine DirectSum.linearMap_ext k fun j ↦ LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, lhSourceMap, DirectSum.lmap_lof, lerayHirschMap,
    DirectSum.toModule_lof, LinearMap.flip_apply]
  change TopCat.singularCohomologyMap φ n _ = _
  rw [← TopCat.singularCup_naturality, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
    ← TopCat.singularCohomologyMap_comp, hsq]

/-- Restriction of `π : E ⟶ B` over a subset `S ⊆ B` (`\label{def:sct-clh-map}`). -/
def restrictProj {E B : TopCat.{w}} (π : E ⟶ B) (S : Set B) :
    TopCat.of ↥(π ⁻¹' S) ⟶ TopCat.of ↥S :=
  TopCat.ofHom (π.hom.restrictPreimage S)

/-- Inclusion of `π⁻¹(S)` into `E` (`\label{def:sct-clh-map}`). -/
def preimageIncl {E B : TopCat.{w}} (π : E ⟶ B) (S : Set B) : TopCat.of ↥(π ⁻¹' S) ⟶ E :=
  TopCat.ofHom (ContinuousMap.subtypeVal (π ⁻¹' S))

/-- Inclusion of `π⁻¹(S)` into `π⁻¹(T)` for `S ⊆ T` (`\label{def:sct-clh-map}`). -/
def preimageSubIncl {E B : TopCat.{w}} (π : E ⟶ B) {S T : Set B} (hST : S ⊆ T) :
    TopCat.of ↥(π ⁻¹' S) ⟶ TopCat.of ↥(π ⁻¹' T) :=
  TopCat.ofHom (ContinuousMap.inclusion (Set.preimage_mono hST))

/-- Local trivialization of `π : E ⟶ B` over a subset `U ⊆ B` with model fiber `F`
(`\label{def:sct-clh-triv}`). -/
structure LocalTrivOver {E B : TopCat.{w}} (π : E ⟶ B) (F : TopCat.{w}) (U : Set B) where
  /-- Homeomorphism `π⁻¹(U) ≃ₜ U × F`. -/
  homeo : ↥(π ⁻¹' U) ≃ₜ (↥U × F)
  /-- Compatibility with the projection `π`. -/
  fst_homeo : ∀ x : ↥(π ⁻¹' U), (homeo x).1.1 = π x.1

/-- Restriction of a local trivialization over `U` to any subset `W ⊆ U`
(`\label{def:sct-clh-triv}`). -/
def LocalTrivOver.restrict {E B : TopCat.{w}} {π : E ⟶ B} {F : TopCat.{w}} {U : Set B}
    (t : LocalTrivOver π F U) {W : Set B} (hWU : W ⊆ U) : LocalTrivOver π F W where
  homeo :=
    { toFun := fun x ↦
        let q := t.homeo ⟨x.1, hWU x.2⟩
        (⟨q.1.1, by rw [t.fst_homeo]; exact x.2⟩, q.2)
      invFun := fun p ↦
        let x := t.homeo.symm (⟨p.1.1, hWU p.1.2⟩, p.2)
        ⟨x.1, by
          have h := t.fst_homeo x
          rw [t.homeo.apply_symm_apply] at h
          change π x.1 ∈ W; rw [← h]; exact p.1.2⟩
      left_inv := fun x ↦ Subtype.ext <| by simp
      right_inv := fun p ↦ Prod.ext (Subtype.ext <| by simp) (by simp)
      continuous_toFun := ((continuous_subtype_val.comp (continuous_fst.comp
        (t.homeo.continuous.comp
          (ContinuousMap.inclusion (Set.preimage_mono hWU)).continuous))).subtype_mk
          _).prodMk (continuous_snd.comp
        (t.homeo.continuous.comp (ContinuousMap.inclusion (Set.preimage_mono hWU)).continuous))
      continuous_invFun := (continuous_subtype_val.comp (t.homeo.symm.continuous.comp
        (((ContinuousMap.inclusion hWU).continuous.comp continuous_fst).prodMk
          continuous_snd))).subtype_mk _ }
  fst_homeo := fun x ↦ t.fst_homeo ⟨x.1, hWU x.2⟩

/-- Fiber inclusion `F ⟶ E` induced by a local trivialization at `b ∈ U`
(`\label{def:sct-clh-triv}`). -/
def LocalTrivOver.fiberIncl {E B : TopCat.{w}} {π : E ⟶ B} {F : TopCat.{w}} {U : Set B}
    (t : LocalTrivOver π F U) (b : ↥U) : F ⟶ E :=
  TopCat.prodFiberInclusion (TopCat.of ↥U) F b ≫
    TopCat.ofHom ⟨t.homeo.symm, t.homeo.symm.continuous⟩ ≫ preimageIncl π U

@[simp] theorem LocalTrivOver.fiberIncl_apply {E B : TopCat.{w}} {π : E ⟶ B} {F : TopCat.{w}}
    {U : Set B} (t : LocalTrivOver π F U) (b : ↥U) (y : F) :
    t.fiberIncl b y = (t.homeo.symm (b, y)).1 := by
  dsimp only [fiberIncl]; rw [ConcreteCategory.comp_apply, TopCat.prodFiberInclusion_apply]; rfl

/-- **Local-Trivialization Base Case**: over a trivializing set `U`, `lerayHirschMap` is bijective
whenever `c` restricts to a basis on every fiber over `U` (`\label{lem:sct-clh-local}`). -/
theorem lerayHirschMap_bijective_of_localTriv {E B F : TopCat.{w}} (π : E ⟶ B)
    {U : Set B} (t : LocalTrivOver π F U) (n : ℕ) {ι : ℕ → Type w} [∀ p, DecidableEq (ι p)]
    [∀ p, Projective (((singularHomologyFunctor (ModuleCat.{w} k) p).obj uM(k)).obj F)]
    (c : ∀ p, ι p → E.singularCohomology uM(k) k uM(k) p) (hι : ∀ p ≤ n, Finite (ι p))
    (hF : ∀ p ≤ n, Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{w} k) p).obj uM(k)).obj F))
    (hc : ∀ (b : ↥U) (p : ℕ),
      LinearIndependent k (fun i ↦ TopCat.singularCohomologyMap (t.fiberIncl b) p (c p i)) ∧
      ⊤ ≤ Submodule.span k (Set.range fun i ↦
        TopCat.singularCohomologyMap (t.fiberIncl b) p (c p i))) :
    Function.Bijective (lerayHirschMap (restrictProj π U) n
      (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π U) p (c p i))) := by
  let ψ : TopCat.of ↥(π ⁻¹' U) ⟶ TopCat.of ↥U ⊗ F := TopCat.ofHom ⟨t.homeo, t.homeo.continuous⟩
  let ψInv : TopCat.of ↥U ⊗ F ⟶ TopCat.of ↥(π ⁻¹' U) :=
    TopCat.ofHom ⟨t.homeo.symm, t.homeo.symm.continuous⟩
  have hψInv : ψ ≫ ψInv = 𝟙 _ := TopCat.ext fun x ↦ t.homeo.left_inv x
  have hInvψ : ψInv ≫ ψ = 𝟙 _ := TopCat.ext fun x ↦ t.homeo.right_inv x
  have hsq : ψ ≫ fst (TopCat.of ↥U) F = restrictProj π U ≫ 𝟙 (TopCat.of ↥U) :=
    TopCat.ext fun x ↦ Subtype.ext (t.fst_homeo x)
  let cP : ∀ p, ι p → (TopCat.of ↥U ⊗ F).singularCohomology uM(k) k uM(k) p :=
    fun p i ↦ TopCat.singularCohomologyMap (ψInv ≫ preimageIncl π U) p (c p i)
  have hbijP : Function.Bijective (TopCat.lerayHirschProdOfClasses (TopCat.of ↥U) F n cP) := by
    refine TopCat.lerayHirschProdOfClasses_bijective (TopCat.of ↥U) n cP hι hF fun b p ↦ ?_
    have heq : (fun i ↦ TopCat.singularCohomologyMap
          (TopCat.prodFiberInclusion (TopCat.of ↥U) F b) p (cP p i)) =
        fun i ↦ TopCat.singularCohomologyMap (t.fiberIncl b) p (c p i) := by
      funext i; dsimp only [cP, LocalTrivOver.fiberIncl]
      rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
    rw [heq]; exact hc b p
  have hmap_eq : lerayHirschMap (restrictProj π U) n
      (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π U) p (c p i)) =
      (TopCat.singularCohomologyMap ψ n).hom ∘ₗ
        TopCat.lerayHirschProdOfClasses (TopCat.of ↥U) F n cP := by
    refine DirectSum.linearMap_ext k fun j ↦ LinearMap.ext fun a ↦ ?_
    obtain ⟨⟨⟨p, q⟩, hpq⟩, i⟩ := j
    have hL : lerayHirschMap (restrictProj π U) n
        (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π U) p (c p i))
        (DirectSum.lof k (LHIdx ι n) (fun j ↦ (TopCat.of ↥U).singularCohomology
          uM(k) k uM(k) j.1.1.2) ⟨⟨(p, q), hpq⟩, i⟩ a) =
        (TopCat.of ↥(π ⁻¹' U)).singularCup k (λ_ _).inv (λ_ _).hom q p n (by omega)
          (TopCat.singularCohomologyMap (restrictProj π U) q a)
          (TopCat.singularCohomologyMap (preimageIncl π U) p (c p i)) :=
      lerayHirschMap_lof _ n _ p q hpq i a
    have hR : TopCat.lerayHirschProdOfClasses (TopCat.of ↥U) F n cP
        (DirectSum.lof k (LHIdx ι n) (fun j ↦ (TopCat.of ↥U).singularCohomology
          uM(k) k uM(k) j.1.1.2) ⟨⟨(p, q), hpq⟩, i⟩ a) =
        (TopCat.of ↥U ⊗ F).singularCup k (λ_ _).inv (λ_ _).hom q p n (by omega)
          (TopCat.singularCohomologyMap (fst (TopCat.of ↥U) F) q a) (cP p i) :=
      TopCat.lerayHirschProdOfClasses_lof (TopCat.of ↥U) F n cP p q hpq i a
    rw [LinearMap.comp_apply, hL]
    change _ = TopCat.singularCohomologyMap ψ n
      (TopCat.lerayHirschProdOfClasses (TopCat.of ↥U) F n cP
        (DirectSum.lof k (LHIdx ι n) (fun j ↦ (TopCat.of ↥U).singularCohomology
          uM(k) k uM(k) j.1.1.2) ⟨⟨(p, q), hpq⟩, i⟩ a))
    rw [hR, ← TopCat.singularCup_naturality]
    congr 1
    · rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hsq,
        Category.comp_id]
    · dsimp only [cP]
      rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
        ← Category.assoc, hψInv, Category.id_comp]
  have hIsoψ : IsIso (TopCat.singularCohomologyMap (R := uM(k)) (k := k) (M := uM(k)) ψ n) :=
    ⟨⟨TopCat.singularCohomologyMap ψInv n,
      by rw [← TopCat.singularCohomologyMap_comp, hInvψ, TopCat.singularCohomologyMap_id],
      by rw [← TopCat.singularCohomologyMap_comp, hψInv, TopCat.singularCohomologyMap_id]⟩⟩
  rw [hmap_eq]
  exact ((ConcreteCategory.isIso_iff_bijective _).1 hIsoψ).comp hbijP

private lemma moduleCat_biprod_ext {M N : ModuleCat.{w} k} {x y : ↑(M ⊞ N)}
    (h1 : (biprod.fst : M ⊞ N ⟶ M) x = (biprod.fst : M ⊞ N ⟶ M) y)
    (h2 : (biprod.snd : M ⊞ N ⟶ N) x = (biprod.snd : M ⊞ N ⟶ N) y) : x = y := by
  rw [← ModuleCat.biprod_inl_fst_add_inr_snd_apply x,
    ← ModuleCat.biprod_inl_fst_add_inr_snd_apply y, h1, h2]

private lemma directSum_finset_sum_apply {ι : Type*} {β : ι → Type*}
    [∀ i, AddCommMonoid (β i)] {α : Type*} (s : Finset α) (f : α → ⨁ i, β i) (j : ι) :
    (∑ x ∈ s, f x) j = ∑ x ∈ s, f x j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private abbrev lhMod (R : Type w) [CommRing R] (S : TopCat.{w}) (ι : ℕ → Type w) (m : ℕ) :
    ModuleCat.{w} R :=
  ModuleCat.of R (LHSource R S ι m)

private def lhMvTo {B : TopCat.{w}} {U V : Set B} {ι : ℕ → Type w} (m : ℕ) :
    lhMod k B ι m ⟶ lhMod k (TopCat.of ↥U) ι m ⊞ lhMod k (TopCat.of ↥V) ι m :=
  biprod.lift
    (ModuleCat.ofHom (lhSourceMap (TopCat.ofHom (ContinuousMap.subtypeVal U)) m))
    (ModuleCat.ofHom (lhSourceMap (TopCat.ofHom (ContinuousMap.subtypeVal V)) m))

private def lhMvFrom {B : TopCat.{w}} {U V : Set B} {ι : ℕ → Type w} (m : ℕ) :
    lhMod k (TopCat.of ↥U) ι m ⊞ lhMod k (TopCat.of ↥V) ι m ⟶
      lhMod k (TopCat.of ↥(U ∩ V)) ι m :=
  biprod.desc
    (ModuleCat.ofHom (lhSourceMap (TopCat.ofHom (ContinuousMap.inclusion inter_subset_left)) m))
    (-ModuleCat.ofHom (lhSourceMap (TopCat.ofHom (ContinuousMap.inclusion inter_subset_right)) m))

private def lhMvDelta {B : TopCat.{w}} {U V : Set B} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) {ι : ℕ → Type w} [∀ p, DecidableEq (ι p)] (m : ℕ) :
    LHSource k (TopCat.of ↥(U ∩ V)) ι m →ₗ[k] LHSource k B ι (m + 1) :=
  DirectSum.toModule k _ _ fun j ↦ DirectSum.lof k _ (fun j' : LHIdx ι (m + 1) ↦
      B.singularCohomology uM(k) k uM(k) j'.1.1.2)
      ⟨⟨(j.1.1.1, j.1.1.2 + 1), by have := j.1.2; omega⟩, j.2⟩ ∘ₗ
      (TopCat.singularCohomologyMayerVietorisδ uM(k) k uM(k) hU hV hUV
        j.1.1.2 (j.1.1.2 + 1) rfl).hom

private abbrev lhIdxEmb {ι : ℕ → Type w} (m : ℕ) : LHIdx ι m ↪ LHIdx ι (m + 1) :=
  ⟨fun t ↦ ⟨⟨(t.1.1.1, t.1.1.2 + 1), by have := t.1.2; omega⟩, t.2⟩,
    fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨⟨⟨_, _⟩, _⟩, _⟩ h ↦ by cases h; rfl⟩

private lemma lhMvDelta_of {B : TopCat.{w}} {U V : Set B} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) {ι : ℕ → Type w} [∀ p, DecidableEq (ι p)]
    (m : ℕ) (j : LHIdx ι m)
    (v : (TopCat.of ↥(U ∩ V)).singularCohomology uM(k) k uM(k) j.1.1.2) :
    lhMvDelta hU hV hUV m (DirectSum.of (fun j' : LHIdx ι m ↦
        (TopCat.of ↥(U ∩ V)).singularCohomology uM(k) k uM(k) j'.1.1.2) j v) =
      DirectSum.of (fun j' : LHIdx ι (m + 1) ↦ B.singularCohomology uM(k) k uM(k) j'.1.1.2)
        (lhIdxEmb m j) (TopCat.singularCohomologyMayerVietorisδ uM(k) k uM(k) hU hV hUV
          j.1.1.2 (j.1.1.2 + 1) rfl v) := by
  rw [← DirectSum.lof_eq_of k]
  dsimp only [lhMvDelta]; rw [DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.lof_eq_of]
  rfl

private lemma lhMv_exact_two {B : TopCat.{w}} {U V : Set B} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) {ι : ℕ → Type w} (m : ℕ) :
    Function.Exact (lhMvTo (k := k) (U := U) (V := V) (ι := ι) m).hom
      (lhMvFrom (k := k) (U := U) (V := V) (ι := ι) m).hom := fun z ↦ by
  let iU : TopCat.of ↥U ⟶ B := TopCat.ofHom (ContinuousMap.subtypeVal U)
  let iV : TopCat.of ↥V ⟶ B := TopCat.ofHom (ContinuousMap.subtypeVal V)
  let iIL : TopCat.of ↥(U ∩ V) ⟶ TopCat.of ↥U :=
    TopCat.ofHom (ContinuousMap.inclusion inter_subset_left)
  let iIR : TopCat.of ↥(U ∩ V) ⟶ TopCat.of ↥V :=
    TopCat.ofHom (ContinuousMap.inclusion inter_subset_right)
  let aU : LHSource k (TopCat.of ↥U) ι m := (biprod.fst : _ ⟶ lhMod k (TopCat.of ↥U) ι m) z
  let aV : LHSource k (TopCat.of ↥V) ι m := (biprod.snd : _ ⟶ lhMod k (TopCat.of ↥V) ι m) z
  have hz_eq : z = (biprod.inl : lhMod k (TopCat.of ↥U) ι m ⟶ _) aU +
      (biprod.inr : lhMod k (TopCat.of ↥V) ι m ⟶ _) aV :=
    (ModuleCat.biprod_inl_fst_add_inr_snd_apply z).symm
  constructor
  · intro h0
    have hcomp (j : LHIdx ι m) :
        TopCat.singularCohomologyMayerVietorisFromBiprod uM(k) k uM(k) U V j.1.1.2
          ((biprod.inl : (TopCat.of ↥U).singularCohomology uM(k) k uM(k) j.1.1.2 ⟶ _) (aU j) +
           (biprod.inr : (TopCat.of ↥V).singularCohomology
              uM(k) k uM(k) j.1.1.2 ⟶ _) (aV j)) = 0 := by
      have hdiff : lhSourceMap iIL m aU - lhSourceMap iIR m aV = 0 := by
        rw [hz_eq, map_add] at h0
        have hL : (lhMvFrom m) ((biprod.inl : lhMod k (TopCat.of ↥U) ι m ⟶ _) aU) =
            lhSourceMap iIL m aU := by
          rw [← ConcreteCategory.comp_apply, lhMvFrom, biprod.inl_desc]; rfl
        have hR : (lhMvFrom m) ((biprod.inr : lhMod k (TopCat.of ↥V) ι m ⟶ _) aV) =
            -lhSourceMap iIR m aV := by
          rw [← ConcreteCategory.comp_apply, lhMvFrom, biprod.inr_desc]; rfl
        rw [hL, hR, ← sub_eq_add_neg] at h0; exact h0
      have hj := DFunLike.congr_fun hdiff j; simp only [lhSourceMap] at hj
      rw [map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        TopCat.inl_singularCohomologyMayerVietorisFromBiprod,
        TopCat.inr_singularCohomologyMayerVietorisFromBiprod]
      change TopCat.singularCohomologyMap iIL j.1.1.2 (aU j) +
        (-(TopCat.singularCohomologyMap iIR j.1.1.2 : _ ⟶ _)).hom (aV j) = 0
      rw [ModuleCat.hom_neg, LinearMap.neg_apply, ← sub_eq_add_neg]; exact hj
    have hLift (j : LHIdx ι m) : ∃ x : B.singularCohomology uM(k) k uM(k) j.1.1.2,
        TopCat.singularCohomologyMap iU j.1.1.2 x = aU j ∧
        TopCat.singularCohomologyMap iV j.1.1.2 x = aV j := by
      obtain ⟨x, hx⟩ := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (TopCat.singularCohomologyMayerVietoris_exact₂ uM(k) k uM(k)
          hU hV hUV j.1.1.2) _).1 (hcomp j)
      refine ⟨x, ?_, ?_⟩
      · have h1 := congrArg (biprod.fst : _ ⟶ (TopCat.of ↥U).singularCohomology
          uM(k) k uM(k) j.1.1.2) hx
        rw [← ConcreteCategory.comp_apply, TopCat.singularCohomologyMayerVietorisToBiprod_fst,
          map_add, ModuleCat.biprod_inl_fst_apply, ModuleCat.biprod_inr_fst_apply, add_zero] at h1
        exact h1
      · have h2 := congrArg (biprod.snd : _ ⟶ (TopCat.of ↥V).singularCohomology
          uM(k) k uM(k) j.1.1.2) hx
        rw [← ConcreteCategory.comp_apply, TopCat.singularCohomologyMayerVietorisToBiprod_snd,
          map_add, ModuleCat.biprod_inl_snd_apply, ModuleCat.biprod_inr_snd_apply, zero_add] at h2
        exact h2
    classical
    let S : Finset (LHIdx ι m) := aU.support ∪ aV.support
    refine ⟨∑ j ∈ S, DirectSum.of (fun j : LHIdx ι m ↦ B.singularCohomology
      uM(k) k uM(k) j.1.1.2) j (hLift j).choose, ?_⟩
    apply moduleCat_biprod_ext
    · rw [← ConcreteCategory.comp_apply, lhMvTo, biprod.lift_fst]
      apply DFinsupp.ext; intro j; change (lhSourceMap iU m _) j = aU j
      simp only [lhSourceMap, DirectSum.lmap_apply]; rw [directSum_finset_sum_apply]
      by_cases hj : j ∈ S
      · rw [Finset.sum_eq_single j (fun j' _ hne ↦ DirectSum.of_eq_of_ne _ _ _ hne.symm)
          (fun h ↦ absurd hj h), DirectSum.of_eq_same]; exact (hLift j).choose_spec.1
      · rw [Finset.sum_eq_zero fun j' hj' ↦
          DirectSum.of_eq_of_ne _ _ _ (fun h : j = j' ↦ hj (h ▸ hj')), map_zero]
        exact (DFinsupp.notMem_support_iff.1 (fun h ↦ hj (Finset.mem_union_left _ h))).symm
    · rw [← ConcreteCategory.comp_apply, lhMvTo, biprod.lift_snd]
      apply DFinsupp.ext; intro j; change (lhSourceMap iV m _) j = aV j
      simp only [lhSourceMap, DirectSum.lmap_apply]; rw [directSum_finset_sum_apply]
      by_cases hj : j ∈ S
      · rw [Finset.sum_eq_single j (fun j' _ hne ↦ DirectSum.of_eq_of_ne _ _ _ hne.symm)
          (fun h ↦ absurd hj h), DirectSum.of_eq_same]; exact (hLift j).choose_spec.2
      · rw [Finset.sum_eq_zero fun j' hj' ↦
          DirectSum.of_eq_of_ne _ _ _ (fun h : j = j' ↦ hj (h ▸ hj')), map_zero]
        exact (DFinsupp.notMem_support_iff.1 (fun h ↦ hj (Finset.mem_union_right _ h))).symm
  · rintro ⟨a, rfl⟩; rw [← ConcreteCategory.comp_apply]
    have hcomp0 : lhMvTo (k := k) (U := U) (V := V) (ι := ι) m ≫ lhMvFrom m = 0 := by
      dsimp only [lhMvTo, lhMvFrom]; rw [biprod.lift_desc, Preadditive.comp_neg]
      refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_; apply DFinsupp.ext; intro j
      simp only [ModuleCat.hom_add, ModuleCat.hom_neg, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
        ModuleCat.hom_zero, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
        LinearMap.zero_apply, lhSourceMap]
      change TopCat.singularCohomologyMap iIL j.1.1.2
          (TopCat.singularCohomologyMap iU j.1.1.2 (x j)) +
        -(TopCat.singularCohomologyMap iIR j.1.1.2
          (TopCat.singularCohomologyMap iV j.1.1.2 (x j))) = 0
      rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
        ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
      have hEq : iIL ≫ iU = iIR ≫ iV := TopCat.ext fun _ ↦ rfl
      rw [hEq, add_neg_cancel]
    rw [hcomp0]; rfl

private lemma lhMv_exact_three {B : TopCat.{w}} {U V : Set B} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) {ι : ℕ → Type w} [∀ p, DecidableEq (ι p)] (m : ℕ) :
    Function.Exact (lhMvFrom (k := k) (U := U) (V := V) (ι := ι) m).hom
      (lhMvDelta hU hV hUV m) := fun a ↦ by
  let iIL : TopCat.of ↥(U ∩ V) ⟶ TopCat.of ↥U :=
    TopCat.ofHom (ContinuousMap.inclusion inter_subset_left)
  let iIR : TopCat.of ↥(U ∩ V) ⟶ TopCat.of ↥V :=
    TopCat.ofHom (ContinuousMap.inclusion inter_subset_right)
  constructor
  · intro h0
    have hcomp (j : LHIdx ι m) :
        TopCat.singularCohomologyMayerVietorisδ uM(k) k uM(k) hU hV hUV
          j.1.1.2 (j.1.1.2 + 1) rfl (a j) = 0 := by
      have hj := DFunLike.congr_fun h0 (lhIdxEmb m j); rw [DirectSum.zero_apply] at hj
      have hev : ∀ x : LHSource k (TopCat.of ↥(U ∩ V)) ι m,
          (lhMvDelta hU hV hUV m x) (lhIdxEmb m j) =
            TopCat.singularCohomologyMayerVietorisδ uM(k) k uM(k) hU hV hUV
              j.1.1.2 (j.1.1.2 + 1) rfl (x j) := fun x ↦ by
        induction x using DirectSum.induction_on with
        | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
        | of j₁ v =>
          rw [lhMvDelta_of hU hV hUV m j₁ v]
          by_cases hjj : j₁ = j
          · subst hjj; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
          · have hne' : lhIdxEmb m j₁ ≠ lhIdxEmb m j := fun h ↦
              hjj ((lhIdxEmb m).injective h)
            rw [DirectSum.of_eq_of_ne _ _ _ hne'.symm,
              DirectSum.of_eq_of_ne _ _ _ (Ne.symm hjj), map_zero]
        | add x y hx hy =>
          rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hx, hy]
      exact (hev a).symm.trans hj
    have hLift (j : LHIdx ι m) :
        ∃ p : (TopCat.of ↥U).singularCohomology uM(k) k uM(k) j.1.1.2 ×
          (TopCat.of ↥V).singularCohomology uM(k) k uM(k) j.1.1.2,
          TopCat.singularCohomologyMap iIL j.1.1.2 p.1 -
            TopCat.singularCohomologyMap iIR j.1.1.2 p.2 = a j := by
      obtain ⟨z, hz⟩ := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (TopCat.singularCohomologyMayerVietoris_exact₃ uM(k) k uM(k) hU hV hUV
          j.1.1.2 (j.1.1.2 + 1) rfl) (a j)).1 (hcomp j)
      dsimp only at hz
      refine ⟨((biprod.fst : _ ⟶ (TopCat.of ↥U).singularCohomology uM(k) k uM(k) j.1.1.2) z,
        (biprod.snd : _ ⟶ (TopCat.of ↥V).singularCohomology uM(k) k uM(k) j.1.1.2) z), ?_⟩
      rw [← ModuleCat.biprod_inl_fst_add_inr_snd_apply z, map_add,
        ← ConcreteCategory.comp_apply biprod.inl,
        TopCat.inl_singularCohomologyMayerVietorisFromBiprod,
        ← ConcreteCategory.comp_apply biprod.inr,
        TopCat.inr_singularCohomologyMayerVietorisFromBiprod] at hz
      change TopCat.singularCohomologyMap iIL j.1.1.2 _ +
        (-(TopCat.singularCohomologyMap iIR j.1.1.2 : _ ⟶ _)).hom _ = a j at hz
      rw [ModuleCat.hom_neg, LinearMap.neg_apply, ← sub_eq_add_neg] at hz; exact hz
    classical
    let uS : LHSource k (TopCat.of ↥U) ι m := ∑ j ∈ a.support,
      DirectSum.of (fun j : LHIdx ι m ↦ (TopCat.of ↥U).singularCohomology
        uM(k) k uM(k) j.1.1.2) j (hLift j).choose.1
    let vS : LHSource k (TopCat.of ↥V) ι m := ∑ j ∈ a.support,
      DirectSum.of (fun j : LHIdx ι m ↦ (TopCat.of ↥V).singularCohomology
        uM(k) k uM(k) j.1.1.2) j (hLift j).choose.2
    refine ⟨(biprod.inl : lhMod k (TopCat.of ↥U) ι m ⟶ _) uS +
      (biprod.inr : lhMod k (TopCat.of ↥V) ι m ⟶ _) vS, ?_⟩
    rw [map_add]
    have hL : (lhMvFrom m) ((biprod.inl : lhMod k (TopCat.of ↥U) ι m ⟶ _) uS) =
        lhSourceMap iIL m uS := by
      rw [← ConcreteCategory.comp_apply, lhMvFrom, biprod.inl_desc]; rfl
    have hR : (lhMvFrom m) ((biprod.inr : lhMod k (TopCat.of ↥V) ι m ⟶ _) vS) =
        -lhSourceMap iIR m vS := by
      rw [← ConcreteCategory.comp_apply, lhMvFrom, biprod.inr_desc]; rfl
    rw [hL, hR, ← sub_eq_add_neg]; apply DFinsupp.ext; intro j
    simp only [uS, vS, lhSourceMap, DirectSum.sub_apply, DirectSum.lmap_apply,
      directSum_finset_sum_apply]
    by_cases hj : j ∈ a.support
    · rw [Finset.sum_eq_single j (fun j' _ hne ↦ DirectSum.of_eq_of_ne _ _ _ hne.symm)
          (fun h ↦ absurd hj h),
        Finset.sum_eq_single j (fun j' _ hne ↦ DirectSum.of_eq_of_ne _ _ _ hne.symm)
          (fun h ↦ absurd hj h), DirectSum.of_eq_same, DirectSum.of_eq_same]
      exact (hLift j).choose_spec
    · rw [Finset.sum_eq_zero fun j' hj' ↦
          DirectSum.of_eq_of_ne _ _ _ (fun h : j = j' ↦ hj (h ▸ hj')),
        Finset.sum_eq_zero fun j' hj' ↦
          DirectSum.of_eq_of_ne _ _ _ (fun h : j = j' ↦ hj (h ▸ hj')),
        map_zero, map_zero, sub_self]
      exact (DFinsupp.notMem_support_iff.1 hj).symm
  · rintro ⟨z, rfl⟩
    have hcomp : lhMvFrom (k := k) (U := U) (V := V) (ι := ι) m ≫
        ModuleCat.ofHom (lhMvDelta hU hV hUV m) = 0 := by
      apply biprod.hom_ext'
      · rw [lhMvFrom, biprod.inl_desc_assoc, comp_zero]
        refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
        change lhMvDelta hU hV hUV m (lhSourceMap iIL m x) = 0
        induction x using DirectSum.induction_on with
        | zero => simp
        | of j v =>
          rw [← DirectSum.lof_eq_of k]
          simp only [lhSourceMap, DirectSum.lmap_lof, lhMvDelta, DirectSum.toModule_lof,
            LinearMap.comp_apply]
          have h0 := TopCat.singularCohomologyMayerVietorisFromBiprod_δ uM(k) k uM(k) hU hV hUV
            j.1.1.2 (j.1.1.2 + 1) rfl
          have h1 : (biprod.inl ≫ TopCat.singularCohomologyMayerVietorisFromBiprod uM(k) k uM(k)
              U V j.1.1.2 ≫ TopCat.singularCohomologyMayerVietorisδ uM(k) k uM(k) hU hV hUV
              j.1.1.2 (j.1.1.2 + 1) rfl) v = 0 := by rw [h0, comp_zero]; rfl
          rw [← Category.assoc, TopCat.inl_singularCohomologyMayerVietorisFromBiprod,
            ConcreteCategory.comp_apply] at h1
          rw [h1, map_zero]
        | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
      · rw [lhMvFrom, biprod.inr_desc_assoc, Preadditive.neg_comp, comp_zero, neg_eq_zero]
        refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
        change lhMvDelta hU hV hUV m (lhSourceMap iIR m x) = 0
        induction x using DirectSum.induction_on with
        | zero => simp
        | of j v =>
          rw [← DirectSum.lof_eq_of k]
          simp only [lhSourceMap, DirectSum.lmap_lof, lhMvDelta, DirectSum.toModule_lof,
            LinearMap.comp_apply]
          have h0 := TopCat.singularCohomologyMayerVietorisFromBiprod_δ uM(k) k uM(k) hU hV hUV
            j.1.1.2 (j.1.1.2 + 1) rfl
          have h2 : (biprod.inr ≫ TopCat.singularCohomologyMayerVietorisFromBiprod uM(k) k uM(k)
              U V j.1.1.2 ≫ TopCat.singularCohomologyMayerVietorisδ uM(k) k uM(k) hU hV hUV
              j.1.1.2 (j.1.1.2 + 1) rfl) v = 0 := by rw [h0, comp_zero]; rfl
          rw [← Category.assoc, TopCat.inr_singularCohomologyMayerVietorisFromBiprod,
            Preadditive.neg_comp] at h2
          have h2' : -(TopCat.singularCohomologyMayerVietorisδ uM(k) k uM(k) hU hV hUV
              j.1.1.2 (j.1.1.2 + 1) rfl (TopCat.singularCohomologyMap iIR j.1.1.2 v)) = 0 := h2
          rw [neg_eq_zero.mp h2', map_zero]
        | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    exact ConcreteCategory.congr_hom hcomp z

private lemma lhMv_exact_one {B : TopCat.{w}} {U V : Set B} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) {ι : ℕ → Type w} [∀ p, DecidableEq (ι p)] (m : ℕ) :
    Function.Exact (lhMvDelta (k := k) (ι := ι) hU hV hUV m)
      (lhMvTo (k := k) (U := U) (V := V) (ι := ι) (m + 1)).hom := fun a ↦ by
  let iU : TopCat.of ↥U ⟶ B := TopCat.ofHom (ContinuousMap.subtypeVal U)
  let iV : TopCat.of ↥V ⟶ B := TopCat.ofHom (ContinuousMap.subtypeVal V)
  constructor
  · intro h0
    have hcomp (j : LHIdx ι (m + 1)) :
        TopCat.singularCohomologyMayerVietorisToBiprod uM(k) k uM(k) U V j.1.1.2 (a j) = 0 := by
      have hU0 : TopCat.singularCohomologyMap iU j.1.1.2 (a j) = 0 := by
        have hf := congrArg (biprod.fst : _ ⟶ lhMod k (TopCat.of ↥U) ι (m + 1)) h0
        rw [← ConcreteCategory.comp_apply, lhMvTo, biprod.lift_fst, map_zero] at hf
        exact DFunLike.congr_fun hf j
      have hV0 : TopCat.singularCohomologyMap iV j.1.1.2 (a j) = 0 := by
        have hs := congrArg (biprod.snd : _ ⟶ lhMod k (TopCat.of ↥V) ι (m + 1)) h0
        rw [← ConcreteCategory.comp_apply, lhMvTo, biprod.lift_snd, map_zero] at hs
        exact DFunLike.congr_fun hs j
      apply moduleCat_biprod_ext
      · rw [← ConcreteCategory.comp_apply,
          TopCat.singularCohomologyMayerVietorisToBiprod_fst, map_zero]; exact hU0
      · rw [← ConcreteCategory.comp_apply,
          TopCat.singularCohomologyMayerVietorisToBiprod_snd, map_zero]; exact hV0
    have hZero0 (j : LHIdx ι (m + 1)) (hq0 : j.1.1.2 = 0) : a j = 0 := by
      have hT := (ModuleCat.mono_iff_injective _).1
        (TopCat.mono_singularCohomologyMayerVietorisToBiprod_zero uM(k) k uM(k) hU hV hUV)
      obtain ⟨⟨⟨p, q⟩, hpq⟩, i⟩ := j; dsimp only at hq0; subst hq0
      exact hT ((hcomp ⟨⟨(p, 0), hpq⟩, i⟩).trans (map_zero _).symm)
    have hLift (j : LHIdx ι m) :
        ∃ w : (TopCat.of ↥(U ∩ V)).singularCohomology uM(k) k uM(k) j.1.1.2,
          TopCat.singularCohomologyMayerVietorisδ uM(k) k uM(k) hU hV hUV
            j.1.1.2 (j.1.1.2 + 1) rfl w = a (lhIdxEmb m j) :=
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (TopCat.singularCohomologyMayerVietoris_exact₁ uM(k) k uM(k) hU hV hUV
          j.1.1.2 (j.1.1.2 + 1) rfl) _).1 (hcomp (lhIdxEmb m j))
    classical
    let S : Finset (LHIdx ι m) := a.support.preimage (lhIdxEmb m) (lhIdxEmb m).injective.injOn
    refine ⟨∑ j ∈ S, DirectSum.of (fun j : LHIdx ι m ↦
      (TopCat.of ↥(U ∩ V)).singularCohomology uM(k) k uM(k) j.1.1.2) j (hLift j).choose, ?_⟩
    apply DFinsupp.ext; intro j'; obtain ⟨⟨⟨p, q⟩, hpq⟩, i⟩ := j'
    cases q with
    | zero =>
      rw [hZero0 ⟨⟨(p, 0), hpq⟩, i⟩ rfl, map_sum, directSum_finset_sum_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [lhMvDelta_of hU hV hUV m j]
      exact DirectSum.of_eq_of_ne _ _ _ fun heq ↦ by
        have h0' : (0 : ℕ) = j.1.1.2 + 1 := congrArg (fun t : LHIdx ι (m + 1) ↦ t.1.1.2) heq
        omega
    | succ q' =>
      let j : LHIdx ι m := ⟨⟨(p, q'), by omega⟩, i⟩
      rw [map_sum, directSum_finset_sum_apply]
      by_cases hj : j ∈ S
      · rw [Finset.sum_eq_single j (fun j₁ _ hne ↦ by
            rw [lhMvDelta_of hU hV hUV m j₁]
            exact DirectSum.of_eq_of_ne _ _ _ fun heq ↦ hne ((lhIdxEmb m).injective heq.symm))
          (fun h ↦ absurd hj h), lhMvDelta_of hU hV hUV m j]
        change (DirectSum.of (fun j' : LHIdx ι (m + 1) ↦ B.singularCohomology uM(k) k uM(k)
          j'.1.1.2) (lhIdxEmb m j) _) (lhIdxEmb m j) = a (lhIdxEmb m j)
        rw [DirectSum.of_eq_same]; exact (hLift j).choose_spec
      · rw [Finset.sum_eq_zero fun j₁ hj₁ ↦ by
          have hne : j₁ ≠ j := fun h ↦ hj (h ▸ hj₁)
          rw [lhMvDelta_of hU hV hUV m j₁]
          exact DirectSum.of_eq_of_ne _ _ _ fun heq ↦ hne ((lhIdxEmb m).injective heq.symm)]
        have hnot : lhIdxEmb m j ∉ a.support := fun h ↦ hj (Finset.mem_preimage.2 h)
        exact (DFinsupp.notMem_support_iff.1 hnot).symm
  · rintro ⟨x, rfl⟩
    induction x using DirectSum.induction_on with
    | zero => simp
    | of j v =>
      have h0 := TopCat.singularCohomologyMayerVietorisδ_toBiprod uM(k) k uM(k) hU hV hUV
        j.1.1.2 (j.1.1.2 + 1) rfl
      have h1 := ConcreteCategory.congr_hom (congrArg (· ≫ biprod.fst) h0) v
      have h2 := ConcreteCategory.congr_hom (congrArg (· ≫ biprod.snd) h0) v
      simp only [Category.assoc, TopCat.singularCohomologyMayerVietorisToBiprod_fst,
        TopCat.singularCohomologyMayerVietorisToBiprod_snd, zero_comp, ModuleCat.hom_zero,
        LinearMap.zero_apply, ConcreteCategory.comp_apply] at h1 h2
      rw [← DirectSum.lof_eq_of k]
      apply moduleCat_biprod_ext
      · rw [← ConcreteCategory.comp_apply, lhMvTo, biprod.lift_fst, map_zero]
        change lhSourceMap iU (m + 1) (lhMvDelta hU hV hUV m (DirectSum.lof k _ _ j v)) = 0
        dsimp only [lhMvDelta, lhSourceMap]
        rw [DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.lmap_lof]
        change DirectSum.lof k (LHIdx ι (m + 1)) (fun j' ↦ (TopCat.of ↥U).singularCohomology
          uM(k) k uM(k) j'.1.1.2) (lhIdxEmb m j)
          (TopCat.singularCohomologyMap iU (j.1.1.2 + 1) _) = 0
        rw [h1, map_zero]
      · rw [← ConcreteCategory.comp_apply, lhMvTo, biprod.lift_snd, map_zero]
        change lhSourceMap iV (m + 1) (lhMvDelta hU hV hUV m (DirectSum.lof k _ _ j v)) = 0
        dsimp only [lhMvDelta, lhSourceMap]
        rw [DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.lmap_lof]
        change DirectSum.lof k (LHIdx ι (m + 1)) (fun j' ↦ (TopCat.of ↥V).singularCohomology
          uM(k) k uM(k) j'.1.1.2) (lhIdxEmb m j)
          (TopCat.singularCohomologyMap iV (j.1.1.2 + 1) _) = 0
        rw [h2, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- **Two-Open-Set Mayer–Vietoris Gluing Step** for `lerayHirschMap`
(`\label{lem:sct-clh-mv-step}`). -/
theorem lerayHirschMap_bijective_union {E B : TopCat.{w}} (π : E ⟶ B)
    {U V : Set B} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n : ℕ) {ι : ℕ → Type w} [∀ p, DecidableEq (ι p)]
    (c : ∀ p, ι p → E.singularCohomology uM(k) k uM(k) p)
    (hΦU : ∀ m ≤ n, Function.Bijective (lerayHirschMap (restrictProj π U) m
      (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π U) p (c p i))))
    (hΦV : ∀ m ≤ n, Function.Bijective (lerayHirschMap (restrictProj π V) m
      (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π V) p (c p i))))
    (hΦI : ∀ m ≤ n, Function.Bijective (lerayHirschMap (restrictProj π (U ∩ V)) m
      (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π (U ∩ V)) p (c p i)))) :
    Function.Bijective (lerayHirschMap π n c) := by
  have hU' : IsOpen (π ⁻¹' U) := hU.preimage π.hom.continuous
  have hV' : IsOpen (π ⁻¹' V) := hV.preimage π.hom.continuous
  have hUV' : π ⁻¹' U ∪ π ⁻¹' V = Set.univ := by
    rw [← Set.preimage_union, hUV, Set.preimage_univ]
  let eI : TopCat.of ↥(π ⁻¹' U ∩ π ⁻¹' V) ⟶ TopCat.of ↥(π ⁻¹' (U ∩ V)) :=
    TopCat.ofHom ⟨fun x ↦ ⟨x.1, x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let eIInv : TopCat.of ↥(π ⁻¹' (U ∩ V)) ⟶ TopCat.of ↥(π ⁻¹' U ∩ π ⁻¹' V) :=
    TopCat.ofHom ⟨fun x ↦ ⟨x.1, x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hIsoEI : ∀ m, IsIso (TopCat.singularCohomologyMap (R := uM(k)) (k := k)
      (M := uM(k)) eI m) := fun m ↦
    ⟨⟨TopCat.singularCohomologyMap eIInv m,
      by rw [← TopCat.singularCohomologyMap_comp]; exact TopCat.singularCohomologyMap_id _ _,
      by rw [← TopCat.singularCohomologyMap_comp]; exact TopCat.singularCohomologyMap_id _ _⟩⟩
  let Φ (m : ℕ) : lhMod k B ι m ⟶ E.singularCohomology uM(k) k uM(k) m :=
    ModuleCat.ofHom (lerayHirschMap π m c)
  let ΦU (m : ℕ) : lhMod k (TopCat.of ↥U) ι m ⟶
        (TopCat.of ↥(π ⁻¹' U)).singularCohomology uM(k) k uM(k) m :=
    ModuleCat.ofHom (lerayHirschMap (restrictProj π U) m
      (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π U) p (c p i)))
  let ΦV (m : ℕ) : lhMod k (TopCat.of ↥V) ι m ⟶
        (TopCat.of ↥(π ⁻¹' V)).singularCohomology uM(k) k uM(k) m :=
    ModuleCat.ofHom (lerayHirschMap (restrictProj π V) m
      (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π V) p (c p i)))
  let ΦI (m : ℕ) : lhMod k (TopCat.of ↥(U ∩ V)) ι m ⟶
        (TopCat.of ↥(π ⁻¹' U ∩ π ⁻¹' V)).singularCohomology uM(k) k uM(k) m :=
    ModuleCat.ofHom (lerayHirschMap (restrictProj π (U ∩ V)) m
      (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π (U ∩ V)) p (c p i))) ≫
      TopCat.singularCohomologyMap eI m
  have hΦI_bij : ∀ m ≤ n, Function.Bijective (ΦI m).hom := fun m hm ↦ by
    have _ := hIsoEI m
    exact ((ConcreteCategory.isIso_iff_bijective _).1 (hIsoEI m)).comp (hΦI m hm)
  let ΦUV (m : ℕ) := biprod.map (ΦU m) (ΦV m)
  have hΦUV_bij : ∀ m ≤ n, Function.Bijective (ΦUV m).hom := fun m hm ↦
    ModuleCat.bijective_biprod_map (ΦU m) (ΦV m) (hΦU m hm) (hΦV m hm)
  let iU : TopCat.of ↥U ⟶ B := TopCat.ofHom (ContinuousMap.subtypeVal U)
  let iV : TopCat.of ↥V ⟶ B := TopCat.ofHom (ContinuousMap.subtypeVal V)
  let mvToE (m : ℕ) := TopCat.singularCohomologyMayerVietorisToBiprod
    uM(k) k uM(k) (π ⁻¹' U) (π ⁻¹' V) m
  let mvFromE (m : ℕ) := TopCat.singularCohomologyMayerVietorisFromBiprod
    uM(k) k uM(k) (π ⁻¹' U) (π ⁻¹' V) m
  have hTo_comm : ∀ m,
      (mvToE m).hom ∘ₗ (Φ m).hom = (ΦUV m).hom ∘ₗ (lhMvTo m).hom := fun m ↦ by
    change (Φ m ≫ mvToE m).hom = (lhMvTo m ≫ ΦUV m).hom; congr 1; apply biprod.hom_ext
    · rw [Category.assoc, Category.assoc, biprod.map_fst,
        TopCat.singularCohomologyMayerVietorisToBiprod_fst, lhMvTo, biprod.lift_fst_assoc]
      exact ModuleCat.hom_ext <| LinearMap.ext fun a ↦
        singularCohomologyMap_lerayHirschMap (restrictProj π U) π (preimageIncl π U) iU rfl m c a
    · rw [Category.assoc, Category.assoc, biprod.map_snd,
        TopCat.singularCohomologyMayerVietorisToBiprod_snd, lhMvTo, biprod.lift_snd_assoc]
      exact ModuleCat.hom_ext <| LinearMap.ext fun a ↦
        singularCohomologyMap_lerayHirschMap (restrictProj π V) π (preimageIncl π V) iV rfl m c a
  have hFromStep : ∀ {W : Set B} (hW : U ∩ V ⊆ W)
      (hW' : π ⁻¹' U ∩ π ⁻¹' V ⊆ π ⁻¹' W) (m : ℕ),
      ModuleCat.ofHom (lerayHirschMap (restrictProj π W) m
          (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π W) p (c p i))) ≫
        TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.inclusion hW')) m =
      ModuleCat.ofHom (lhSourceMap (TopCat.ofHom (ContinuousMap.inclusion hW)) m) ≫ ΦI m := by
    intro W hW hW' m
    refine ModuleCat.hom_ext <| LinearMap.ext fun a ↦ ?_
    have h1 := singularCohomologyMap_lerayHirschMap (eI ≫ restrictProj π (U ∩ V))
      (restrictProj π W) (TopCat.ofHom (ContinuousMap.inclusion hW'))
      (TopCat.ofHom (ContinuousMap.inclusion hW)) rfl m
      (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π W) p (c p i)) a
    have h2 := singularCohomologyMap_lerayHirschMap (eI ≫ restrictProj π (U ∩ V))
      (restrictProj π (U ∩ V)) eI (𝟙 _) rfl m
      (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π (U ∩ V)) p (c p i))
      (lhSourceMap (TopCat.ofHom (ContinuousMap.inclusion hW)) m a)
    have hcEq : (fun p i ↦ TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.inclusion hW')) p
          (TopCat.singularCohomologyMap (preimageIncl π W) p (c p i))) =
        fun p i ↦ TopCat.singularCohomologyMap eI p
          (TopCat.singularCohomologyMap (preimageIncl π (U ∩ V)) p (c p i)) := by
      funext p i
      rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
        ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]; rfl
    have hlhId : lhSourceMap (𝟙 (TopCat.of ↥(U ∩ V))) m
        (lhSourceMap (TopCat.ofHom (ContinuousMap.inclusion hW)) m a) =
        lhSourceMap (TopCat.ofHom (ContinuousMap.inclusion hW)) m a := by
      apply DFinsupp.ext; intro j
      simp only [lhSourceMap, DirectSum.lmap_apply, TopCat.singularCohomologyMap_id]; rfl
    rw [hcEq] at h1; rw [hlhId] at h2; exact h1.trans h2.symm
  have hFrom_comm : ∀ m,
      (mvFromE m).hom ∘ₗ (ΦUV m).hom = (ΦI m).hom ∘ₗ (lhMvFrom m).hom := fun m ↦ by
    change (ΦUV m ≫ mvFromE m).hom = (lhMvFrom m ≫ ΦI m).hom; congr 1; apply biprod.hom_ext'
    · rw [biprod.inl_map_assoc, TopCat.inl_singularCohomologyMayerVietorisFromBiprod,
        lhMvFrom, biprod.inl_desc_assoc]
      exact hFromStep inter_subset_left inter_subset_left m
    · rw [biprod.inr_map_assoc, TopCat.inr_singularCohomologyMayerVietorisFromBiprod,
        lhMvFrom, biprod.inr_desc_assoc, Preadditive.comp_neg, Preadditive.neg_comp]
      exact congrArg Neg.neg (hFromStep inter_subset_right inter_subset_right m)
  cases n with
  | zero =>
    have hInj0 : Function.Injective (lhMvTo (k := k) (U := U) (V := V) (ι := ι) 0).hom :=
      fun a₁ a₂ h ↦ by
        apply DFinsupp.ext; intro j
        have hj0 : j.1.1.2 = 0 := by have := j.1.2; omega
        have h1 : TopCat.singularCohomologyMap iU j.1.1.2 (a₁ j) =
            TopCat.singularCohomologyMap iU j.1.1.2 (a₂ j) := by
          have hf := congrArg (biprod.fst : _ ⟶ lhMod k (TopCat.of ↥U) ι 0) h
          rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
            lhMvTo, biprod.lift_fst] at hf
          exact DFunLike.congr_fun hf j
        have h2 : TopCat.singularCohomologyMap iV j.1.1.2 (a₁ j) =
            TopCat.singularCohomologyMap iV j.1.1.2 (a₂ j) := by
          have hs := congrArg (biprod.snd : _ ⟶ lhMod k (TopCat.of ↥V) ι 0) h
          rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
            lhMvTo, biprod.lift_snd] at hs
          exact DFunLike.congr_fun hs j
        have hT := (ModuleCat.mono_iff_injective _).1
          (TopCat.mono_singularCohomologyMayerVietorisToBiprod_zero uM(k) k uM(k) hU hV hUV)
        obtain ⟨⟨⟨p, q⟩, hpq⟩, i⟩ := j; dsimp only at hj0 h1 h2 ⊢; subst hj0
        refine hT (moduleCat_biprod_ext ?_ ?_)
        · rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
            TopCat.singularCohomologyMayerVietorisToBiprod_fst]; exact h1
        · rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
            TopCat.singularCohomologyMayerVietorisToBiprod_snd]; exact h2
    refine ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ hInj0 ?_, fun y ↦ ?_⟩
    · refine (hΦUV_bij 0 le_rfl).1 ?_
      rw [map_zero, ← LinearMap.comp_apply, ← hTo_comm 0, LinearMap.comp_apply]
      change (mvToE 0).hom (lerayHirschMap π 0 c a) = (ΦUV 0).hom 0
      rw [ha, map_zero, map_zero]
    · obtain ⟨z, hz⟩ := (hΦUV_bij 0 le_rfl).2 ((mvToE 0).hom y)
      obtain ⟨a, rfl⟩ := (lhMv_exact_two hU hV hUV 0 z).1 <| (hΦI_bij 0 le_rfl).1 <| by
        change ((ΦI 0).hom ∘ₗ (lhMvFrom 0).hom) z = (ΦI 0).hom 0
        rw [map_zero, ← hFrom_comm 0]; change (mvFromE 0).hom ((ΦUV 0).hom z) = 0; rw [hz]
        change (mvToE 0 ≫ mvFromE 0) y = 0
        rw [TopCat.singularCohomologyMayerVietorisToBiprod_fromBiprod]; rfl
      refine ⟨a, (sub_eq_zero.1 ?_).symm⟩
      have hTE := (ModuleCat.mono_iff_injective _).1
        (TopCat.mono_singularCohomologyMayerVietorisToBiprod_zero uM(k) k uM(k) hU' hV' hUV')
      refine hTE ?_; rw [map_sub, map_zero, sub_eq_zero, ← hz]
      exact (LinearMap.congr_fun (hTo_comm 0) a).symm
  | succ m =>
    let δE := (TopCat.singularCohomologyMayerVietorisδ uM(k) k uM(k)
      hU' hV' hUV' m (m + 1) rfl).hom
    have hδ_comm : δE ∘ₗ (ΦI m).hom = (Φ (m + 1)).hom ∘ₗ lhMvDelta hU hV hUV m := by
      refine DirectSum.linearMap_ext k fun j ↦ LinearMap.ext fun a ↦ ?_
      obtain ⟨⟨⟨p, q⟩, hpq⟩, i⟩ := j
      have hL : (ΦI m).hom (DirectSum.lof k (LHIdx ι m) (fun j ↦
            (TopCat.of ↥(U ∩ V)).singularCohomology uM(k) k uM(k) j.1.1.2)
            ⟨⟨(p, q), hpq⟩, i⟩ a) =
          (TopCat.of ↥(π ⁻¹' U ∩ π ⁻¹' V)).singularCup k (λ_ uM(k)).inv (λ_ uM(k)).hom
            q p m (by omega)
            (TopCat.singularCohomologyMap (eI ≫ restrictProj π (U ∩ V)) q a)
            (TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal
              (π ⁻¹' U ∩ π ⁻¹' V))) p (c p i)) := by
        have hstep := lerayHirschMap_lof (restrictProj π (U ∩ V)) m
          (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π (U ∩ V)) p (c p i))
          p q hpq i a
        have hEq : eI ≫ preimageIncl π (U ∩ V) = TopCat.ofHom (ContinuousMap.subtypeVal
            (π ⁻¹' U ∩ π ⁻¹' V)) := TopCat.ext fun _ ↦ rfl
        dsimp only [ΦI]
        rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, hstep,
          ← TopCat.singularCup_naturality, ← ConcreteCategory.comp_apply,
          ← TopCat.singularCohomologyMap_comp, ← ConcreteCategory.comp_apply,
          ← TopCat.singularCohomologyMap_comp, hEq]
      have hR : (Φ (m + 1)).hom (lhMvDelta hU hV hUV m (DirectSum.lof k (LHIdx ι m) (fun j ↦
            (TopCat.of ↥(U ∩ V)).singularCohomology uM(k) k uM(k) j.1.1.2)
            ⟨⟨(p, q), hpq⟩, i⟩ a)) =
          E.singularCup k (λ_ uM(k)).inv (λ_ uM(k)).hom (q + 1) p (m + 1) (by omega)
            (TopCat.singularCohomologyMap π (q + 1)
              (TopCat.singularCohomologyMayerVietorisδ uM(k) k uM(k) hU hV hUV q (q + 1) rfl a))
            (c p i) := by
        dsimp only [lhMvDelta]; rw [DirectSum.toModule_lof, LinearMap.comp_apply]
        exact lerayHirschMap_lof π (m + 1) c p (q + 1) (by omega) i _
      simp only [LinearMap.comp_apply]; rw [hL, hR]
      have h1 := singularCohomologyMayerVietorisδ_singularCup hU' hV' hUV'
        (p := q) (q := p) (n := m) (p' := q + 1) (m := m + 1) (by omega) rfl rfl (by omega)
        (TopCat.singularCohomologyMap (eI ≫ restrictProj π (U ∩ V)) q a) (c p i)
      refine h1.trans (congrArg (fun x ↦ E.singularCup k (λ_ uM(k)).inv (λ_ uM(k)).hom
        (q + 1) p (m + 1) (by omega) x (c p i)) ?_)
      have hnat := ConcreteCategory.congr_hom (TopCat.singularCohomologyMayerVietorisδ_naturality
        uM(k) k uM(k) hU' hV' hUV' hU hV hUV π
        (mapsTo_preimage π U) (mapsTo_preimage π V) q (q + 1) rfl) a
      have hRmap : eI ≫ restrictProj π (U ∩ V) =
          TopCat.ofHom ⟨((mapsTo_preimage π U).inter_inter (mapsTo_preimage π V)).restrict,
            π.hom.continuous.restrict
              ((mapsTo_preimage π U).inter_inter (mapsTo_preimage π V))⟩ :=
        TopCat.ext fun _ ↦ rfl
      rw [hRmap]; exact hnat.symm
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (lhMvFrom m).hom (lhMvDelta hU hV hUV m) (lhMvTo (m + 1)).hom (lhMvFrom (m + 1)).hom
      (mvFromE m).hom δE (mvToE (m + 1)).hom (mvFromE (m + 1)).hom
      (ΦUV m).hom (ΦI m).hom (Φ (m + 1)).hom (ΦUV (m + 1)).hom (ΦI (m + 1)).hom
      (hFrom_comm m) hδ_comm (hTo_comm (m + 1)) (hFrom_comm (m + 1))
      (lhMv_exact_three hU hV hUV m) (lhMv_exact_one hU hV hUV m) (lhMv_exact_two hU hV hUV (m + 1))
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (TopCat.singularCohomologyMayerVietoris_exact₃ uM(k) k uM(k) hU' hV' hUV' m (m + 1) rfl))
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (TopCat.singularCohomologyMayerVietoris_exact₁ uM(k) k uM(k) hU' hV' hUV' m (m + 1) rfl))
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (TopCat.singularCohomologyMayerVietoris_exact₂ uM(k) k uM(k) hU' hV' hUV' (m + 1)))
      (hΦUV_bij m (Nat.le_succ m)).2 (hΦI_bij m (Nat.le_succ m))
      (hΦUV_bij (m + 1) le_rfl) (hΦI_bij (m + 1) le_rfl).1

private lemma bijective_lhSourceMap_of_inv {B₁ B₂ : TopCat.{w}} {ι : ℕ → Type w}
    (f : B₁ ⟶ B₂) (g : B₂ ⟶ B₁)
    (hL : g ≫ f = 𝟙 B₂) (hR : f ≫ g = 𝟙 B₁) (m : ℕ) :
    Function.Bijective (lhSourceMap (k := k) (ι := ι) f m) :=
  ⟨Function.LeftInverse.injective (g := lhSourceMap g m) fun a ↦ DFinsupp.ext fun _ ↦ by
      simp only [lhSourceMap, DirectSum.lmap_apply, ← ConcreteCategory.comp_apply,
        ← TopCat.singularCohomologyMap_comp, hL, TopCat.singularCohomologyMap_id]; rfl,
    Function.RightInverse.surjective (g := lhSourceMap g m) fun a ↦ DFinsupp.ext fun _ ↦ by
      simp only [lhSourceMap, DirectSum.lmap_apply, ← ConcreteCategory.comp_apply,
        ← TopCat.singularCohomologyMap_comp, hR, TopCat.singularCohomologyMap_id]; rfl⟩

private lemma lerayHirschMap_bijective_subspace_transfer {E B : TopCat.{w}} (π : E ⟶ B)
    {W S : Set B} {S' : Set ↥W} (hSS : ∀ x : ↥S', x.1.1 ∈ S)
    (hSW : ∀ x : ↥S, x.1 ∈ W) (hS' : ∀ x : ↥S, (⟨x.1, hSW x⟩ : ↥W) ∈ S')
    (m : ℕ) {ι : ℕ → Type w} [∀ p, DecidableEq (ι p)]
    (c : ∀ p, ι p → E.singularCohomology uM(k) k uM(k) p)
    (hBij : Function.Bijective (lerayHirschMap (restrictProj π S) m
      (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π S) p (c p i)))) :
    Function.Bijective (lerayHirschMap (restrictProj (restrictProj π W) S') m
      (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl (restrictProj π W) S') p
        (TopCat.singularCohomologyMap (preimageIncl π W) p (c p i)))) := by
  let πW := restrictProj π W
  let eB : ↥S' ≃ₜ ↥S := ⟨⟨fun x ↦ ⟨x.1.1, hSS x⟩,
    fun x ↦ ⟨⟨x.1, hSW x⟩, hS' x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let eE : ↥(πW ⁻¹' S') ≃ₜ ↥(π ⁻¹' S) := ⟨⟨fun x ↦ ⟨x.1.1, hSS ⟨πW x.1, x.2⟩⟩,
    fun x ↦ ⟨⟨x.1, hSW ⟨π x.1, x.2⟩⟩, hS' ⟨π x.1, x.2⟩⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let φ : TopCat.of ↥(πW ⁻¹' S') ⟶ TopCat.of ↥(π ⁻¹' S) :=
    TopCat.ofHom ⟨eE, eE.continuous⟩
  let φInv : TopCat.of ↥(π ⁻¹' S) ⟶ TopCat.of ↥(πW ⁻¹' S') :=
    TopCat.ofHom ⟨eE.symm, eE.symm.continuous⟩
  let fB : TopCat.of ↥S' ⟶ TopCat.of ↥S := TopCat.ofHom ⟨eB, eB.continuous⟩
  let fBInv : TopCat.of ↥S ⟶ TopCat.of ↥S' := TopCat.ofHom ⟨eB.symm, eB.symm.continuous⟩
  have hEq : lerayHirschMap (restrictProj πW S') m
      (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl πW S') p
        (TopCat.singularCohomologyMap (preimageIncl π W) p (c p i))) ∘ₗ lhSourceMap fB m =
      (TopCat.singularCohomologyMap φ m).hom ∘ₗ lerayHirschMap (restrictProj π S) m
        (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π S) p (c p i)) := by
    refine LinearMap.ext fun a ↦ ?_
    have hsq : φ ≫ restrictProj π S = restrictProj πW S' ≫ fB := TopCat.ext fun _ ↦ rfl
    have hnat := singularCohomologyMap_lerayHirschMap (restrictProj πW S') (restrictProj π S)
      φ fB hsq m (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π S) p (c p i)) a
    have hcEq : (fun p i ↦ TopCat.singularCohomologyMap φ p
        (TopCat.singularCohomologyMap (preimageIncl π S) p (c p i))) =
        fun p i ↦ TopCat.singularCohomologyMap (preimageIncl πW S') p
          (TopCat.singularCohomologyMap (preimageIncl π W) p (c p i)) := funext₂ fun p i ↦ by
      have hcm : φ ≫ preimageIncl π S = preimageIncl πW S' ≫ preimageIncl π W :=
        TopCat.ext fun _ ↦ rfl
      rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
        ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hcm]
    rw [hcEq] at hnat; exact hnat.symm
  have hL : φInv ≫ φ = 𝟙 _ := TopCat.ext fun _ ↦ rfl
  have hR : φ ≫ φInv = 𝟙 _ := TopCat.ext fun _ ↦ rfl
  have hIsoE : IsIso (TopCat.singularCohomologyMap (R := uM(k)) (k := k) (M := uM(k)) φ m) :=
    ⟨⟨TopCat.singularCohomologyMap φInv m,
      by rw [← TopCat.singularCohomologyMap_comp, hL]
         exact TopCat.singularCohomologyMap_id _ _,
      by rw [← TopCat.singularCohomologyMap_comp, hR]
         exact TopCat.singularCohomologyMap_id _ _⟩⟩
  have hBijB := bijective_lhSourceMap_of_inv (k := k) (ι := ι) fB fBInv
    (TopCat.ext fun _ ↦ rfl) (TopCat.ext fun _ ↦ rfl) m
  have hCompBij : Function.Bijective
      (⇑(lerayHirschMap (restrictProj πW S') m
        (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl πW S') p
          (TopCat.singularCohomologyMap (preimageIncl π W) p (c p i)))) ∘
        ⇑(lhSourceMap fB m)) := by
    rw [← LinearMap.coe_comp, hEq, LinearMap.coe_comp]
    exact ((ConcreteCategory.isIso_iff_bijective _).1 hIsoE).comp hBij
  exact (Function.Bijective.of_comp_iff _ hBijB).mp hCompBij

private lemma lerayHirschMap_bijective_union_subset {E B : TopCat.{w}} (π : E ⟶ B)
    {U V : Set B} (hU : IsOpen U) (hV : IsOpen V)
    (n : ℕ) {ι : ℕ → Type w} [∀ p, DecidableEq (ι p)]
    (c : ∀ p, ι p → E.singularCohomology uM(k) k uM(k) p)
    (hΦU : ∀ m ≤ n, Function.Bijective (lerayHirschMap (restrictProj π U) m
      (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π U) p (c p i))))
    (hΦV : ∀ m ≤ n, Function.Bijective (lerayHirschMap (restrictProj π V) m
      (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π V) p (c p i))))
    (hΦI : ∀ m ≤ n, Function.Bijective (lerayHirschMap (restrictProj π (U ∩ V)) m
      (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π (U ∩ V)) p (c p i)))) :
    Function.Bijective (lerayHirschMap (restrictProj π (U ∪ V)) n
      (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π (U ∪ V)) p (c p i))) :=
  lerayHirschMap_bijective_union (restrictProj π (U ∪ V))
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    (Set.eq_univ_of_forall fun x ↦ x.2) n
    (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π (U ∪ V)) p (c p i))
    (fun m hm ↦ lerayHirschMap_bijective_subspace_transfer π (S := U)
      (fun x ↦ x.2) (fun x ↦ Or.inl x.2) (fun x ↦ x.2) m c (hΦU m hm))
    (fun m hm ↦ lerayHirschMap_bijective_subspace_transfer π (S := V)
      (fun x ↦ x.2) (fun x ↦ Or.inr x.2) (fun x ↦ x.2) m c (hΦV m hm))
    (fun m hm ↦ lerayHirschMap_bijective_subspace_transfer π (S := U ∩ V)
      (fun x ↦ x.2) (fun x ↦ Or.inl x.2.1) (fun x ↦ x.2) m c (hΦI m hm))

/-- **Compact-Base Leray–Hirsch Theorem**: if `π : E ⟶ B` is locally trivial with fiber `F`
around every point of a compact space `B`, `H_p(F; k)` is projective in every degree and finitely
generated for `p ≤ n`, and `c p : ι p → H^p(E; k)` (`ι p` finite for `p ≤ n`) restricts to a
`k`-basis on every fiber, then `lerayHirschMap π n c` is bijective
(`\label{thm:sct-clh-main}`). -/
theorem lerayHirschMap_bijective_of_compactSpace {E B F : TopCat.{w}} [CompactSpace B]
    (π : E ⟶ B) (n : ℕ) {ι : ℕ → Type w} [∀ p, DecidableEq (ι p)]
    [∀ p, Projective (((singularHomologyFunctor (ModuleCat.{w} k) p).obj uM(k)).obj F)]
    (c : ∀ p, ι p → E.singularCohomology uM(k) k uM(k) p)
    (hι : ∀ p ≤ n, Finite (ι p))
    (hF : ∀ p ≤ n, Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{w} k) p).obj uM(k)).obj F))
    (hCover : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ t : LocalTrivOver π F U, ∀ (x : ↥U) (p : ℕ),
        LinearIndependent k (fun i ↦ TopCat.singularCohomologyMap (t.fiberIncl x) p (c p i)) ∧
        ⊤ ≤ Submodule.span k (Set.range fun i ↦
          TopCat.singularCohomologyMap (t.fiberIncl x) p (c p i))) :
    Function.Bijective (lerayHirschMap π n c) := by
  classical
  choose U hUopen hUmem hTriv using hCover
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUopen
    fun b _ ↦ Set.mem_iUnion.mpr ⟨b, hUmem b⟩
  have hUnion : ∀ (t : Finset B), ∀ m ≤ n,
      Function.Bijective (lerayHirschMap (restrictProj π (⋃ b ∈ t, U b)) m
        (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π (⋃ b ∈ t, U b)) p
          (c p i))) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro m _
      have hEmpB : IsEmpty ↥(⋃ b ∈ (∅ : Finset B), U b) := by simp
      have hEmpE : IsEmpty ↥(π ⁻¹' (⋃ b ∈ (∅ : Finset B), U b)) := by simp
      have h0S (a : LHSource k (TopCat.of ↥(⋃ b ∈ (∅ : Finset B), U b)) ι m) : a = 0 := by
        apply DFinsupp.ext; intro j
        exact (ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularCohomology_of_isEmpty
          uM(k) k uM(k) _ j.1.1.2)).elim (a j) 0
      have _ := ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularCohomology_of_isEmpty
        uM(k) k uM(k) (TopCat.of ↥(π ⁻¹' (⋃ b ∈ (∅ : Finset B), U b))) m)
      exact ⟨fun a₁ a₂ _ ↦ (h0S a₁).trans (h0S a₂).symm,
        fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    | insert b₀ s' _ ih =>
      intro m hm
      have hEq : (⋃ b ∈ insert b₀ s', U b) = U b₀ ∪ (⋃ b ∈ s', U b) := by
        ext x; simp
      obtain ⟨tr, htr⟩ := hTriv b₀
      have hU0 : ∀ r ≤ m, Function.Bijective (lerayHirschMap (restrictProj π (U b₀)) r
          (fun p i ↦ TopCat.singularCohomologyMap (preimageIncl π (U b₀)) p (c p i))) :=
        fun r hr ↦ lerayHirschMap_bijective_of_localTriv π tr r c
          (fun p hp ↦ hι p (hp.trans (hr.trans hm)))
          (fun p hp ↦ hF p (hp.trans (hr.trans hm))) htr
      have hInter : ∀ r ≤ m,
          Function.Bijective (lerayHirschMap (restrictProj π (U b₀ ∩ (⋃ b ∈ s', U b))) r
            (fun p i ↦ TopCat.singularCohomologyMap
              (preimageIncl π (U b₀ ∩ (⋃ b ∈ s', U b))) p (c p i))) := fun r hr ↦ by
        let trI := tr.restrict (W := U b₀ ∩ (⋃ b ∈ s', U b)) Set.inter_subset_left
        refine lerayHirschMap_bijective_of_localTriv π trI r c
          (fun p hp ↦ hι p (hp.trans (hr.trans hm)))
          (fun p hp ↦ hF p (hp.trans (hr.trans hm))) fun x p ↦ ?_
        have hfib : trI.fiberIncl x = tr.fiberIncl ⟨x.1, x.2.1⟩ := TopCat.ext fun f ↦ by
          dsimp only [LocalTrivOver.fiberIncl]
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
            TopCat.prodFiberInclusion_apply, TopCat.prodFiberInclusion_apply]; rfl
        rw [hfib]; exact htr ⟨x.1, x.2.1⟩ p
      have hRes := lerayHirschMap_bijective_union_subset π (hUopen b₀)
        (isOpen_biUnion fun b _ ↦ hUopen b) m c hU0 (fun r hr ↦ ih r (hr.trans hm)) hInter
      rw [hEq]; exact hRes
  have hUniv : (⋃ b ∈ s, U b) = Set.univ := Set.eq_univ_of_subset hs rfl
  let eB : ↥(⋃ b ∈ s, U b) ≃ₜ B :=
    ⟨⟨Subtype.val, fun b ↦ ⟨b, hUniv.symm ▸ Set.mem_univ b⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      continuous_subtype_val, continuous_id.subtype_mk _⟩
  let eE : ↥(π ⁻¹' (⋃ b ∈ s, U b)) ≃ₜ E :=
    ⟨⟨Subtype.val, fun e ↦ ⟨e, by rw [hUniv]; trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      continuous_subtype_val, continuous_id.subtype_mk fun e ↦ by rw [hUniv]; trivial⟩
  let φ : TopCat.of ↥(π ⁻¹' (⋃ b ∈ s, U b)) ⟶ E := preimageIncl π (⋃ b ∈ s, U b)
  let φInv : E ⟶ TopCat.of ↥(π ⁻¹' (⋃ b ∈ s, U b)) := TopCat.ofHom ⟨eE.symm, eE.symm.continuous⟩
  let fB : TopCat.of ↥(⋃ b ∈ s, U b) ⟶ B := TopCat.ofHom ⟨eB, eB.continuous⟩
  let fBInv : B ⟶ TopCat.of ↥(⋃ b ∈ s, U b) := TopCat.ofHom ⟨eB.symm, eB.symm.continuous⟩
  have hEq : (TopCat.singularCohomologyMap φ n).hom ∘ₗ lerayHirschMap π n c =
      lerayHirschMap (restrictProj π (⋃ b ∈ s, U b)) n
        (fun p i ↦ TopCat.singularCohomologyMap φ p (c p i)) ∘ₗ lhSourceMap fB n :=
    LinearMap.ext fun a ↦ singularCohomologyMap_lerayHirschMap _ π φ fB rfl n c a
  have hL : φInv ≫ φ = 𝟙 _ := TopCat.ext fun _ ↦ rfl
  have hR : φ ≫ φInv = 𝟙 _ := TopCat.ext fun _ ↦ rfl
  have hIsoE : IsIso (TopCat.singularCohomologyMap
      (R := uM(k)) (k := k) (M := uM(k)) φ n) :=
    ⟨⟨TopCat.singularCohomologyMap φInv n,
      by rw [← TopCat.singularCohomologyMap_comp, hL]
         exact TopCat.singularCohomologyMap_id _ _,
      by rw [← TopCat.singularCohomologyMap_comp, hR]
         exact TopCat.singularCohomologyMap_id _ _⟩⟩
  have hBijB := bijective_lhSourceMap_of_inv (k := k) (ι := ι) fB fBInv
    (TopCat.ext fun _ ↦ rfl) (TopCat.ext fun _ ↦ rfl) n
  have hComp : Function.Bijective
      (⇑(TopCat.singularCohomologyMap (R := uM(k)) (k := k)
        (M := uM(k)) φ n) ∘ ⇑(lerayHirschMap π n c)) := by
    change Function.Bijective
      (⇑(TopCat.singularCohomologyMap φ n).hom ∘ ⇑(lerayHirschMap π n c))
    rw [← LinearMap.coe_comp, hEq, LinearMap.coe_comp]
    exact (hUnion s n le_rfl).comp hBijB
  exact (Function.Bijective.of_comp_iff'
    ((ConcreteCategory.isIso_iff_bijective _).1 hIsoE) _).mp hComp

/-- **Pullback Injectivity from Leray–Hirsch**: if `lerayHirschMap π n c` is injective and
`c 0 i₀ = 1` (`singularCohomologyOne k`), then `π^* : H^n(B; k) ⟶ H^n(E; k)` is injective
(`\label{cor:sct-clh-inj}`). -/
theorem injective_singularCohomologyMap_of_lerayHirsch {E B : TopCat.{w}} (π : E ⟶ B) (n : ℕ)
    {ι : ℕ → Type w} [∀ p, DecidableEq (ι p)]
    (c : ∀ p, ι p → E.singularCohomology uM(k) k uM(k) p)
    (hInj : Function.Injective (lerayHirschMap π n c))
    (i₀ : ι 0) (hc0 : c 0 i₀ = E.singularCohomologyOne k) :
    Function.Injective (TopCat.singularCohomologyMap (R := uM(k)) (k := k)
      (M := uM(k)) π n) := fun a₁ a₂ h ↦ by
  let j₀ : LHIdx ι n := ⟨⟨(0, n), zero_add n⟩, i₀⟩
  let lof0 := DirectSum.lof k (LHIdx ι n) (fun j : LHIdx ι n ↦
    B.singularCohomology uM(k) k uM(k) j.1.1.2) j₀
  have hev (a : B.singularCohomology uM(k) k uM(k) n) :
      lerayHirschMap π n c (lof0 a) = TopCat.singularCohomologyMap π n a := by
    rw [lerayHirschMap_lof, hc0]
    have hr := E.singularCup_singularCohomologyOne_right k (add_zero n)
      (TopCat.singularCohomologyMap π n a)
    simpa only [eqToHom_refl, ModuleCat.id_apply] using hr
  have h1 : lof0 a₁ = lof0 a₂ := hInj ((hev a₁).trans (h.trans (hev a₂).symm))
  have h2 := DFunLike.congr_fun h1 j₀
  dsimp only [lof0] at h2
  rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.of_eq_same] at h2
  exact h2

end CompactLerayHirsch

/-! ### 3. Ground Witness and Sharpness -/

section GroundAndSharpness

/-- Degree-zero singleton index family used for the ground witness of `lerayHirschMap`
(`\label{prop:sct-clh-ground}`). -/
@[expose] def zeroOnlyIdx : ℕ → Type
  | 0 => PUnit.{1}
  | _ + 1 => PEmpty.{1}

instance instDecidableEqZeroOnlyIdx : ∀ p, DecidableEq (zeroOnlyIdx p)
  | 0 => inferInstanceAs (DecidableEq PUnit.{1})
  | _ + 1 => inferInstanceAs (DecidableEq PEmpty.{1})

private theorem ground_and_sharpness_aux (k : Type) [CommRing k] [Nontrivial k] :
    let X := TopCat.of PUnit.{1}
    let cGood : ∀ p, zeroOnlyIdx p → (X ⊗ X).singularCohomology uM(k) k uM(k) p :=
      fun p i ↦ match p, i with
        | 0, _ => (X ⊗ X).singularCohomologyOne k
        | _ + 1, i => PEmpty.elim i
    let cBad : ∀ p, zeroOnlyIdx p → (X ⊗ X).singularCohomology uM(k) k uM(k) p :=
      fun _ _ ↦ 0
    Function.Bijective (lerayHirschMap (k := k) (fst X X) 0 cGood) ∧
      ¬ Function.Bijective (lerayHirschMap (k := k) (fst X X) 0 cBad) := by
  intro X cGood cBad
  have hOneX : X.singularCohomologyOne k ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (TopCat.singularCohomologyPointEval k X 0) h0
    rw [TopCat.singularCohomologyPointEval_zero_one, map_zero] at h1; exact one_ne_zero h1
  have hOneXX : (X ⊗ X).singularCohomologyOne k ≠ 0 := fun h0 ↦ by
    let pt : X ⟶ X ⊗ X := TopCat.ofHom (ContinuousMap.const PUnit.{1} (PUnit.unit, PUnit.unit))
    have h1 := congrArg (TopCat.singularCohomologyMap
      (R := 𝟙_ (ModuleCat.{0} k)) (k := k) (M := 𝟙_ (ModuleCat.{0} k)) pt 0) h0
    rw [TopCat.singularCohomologyMap_singularCohomologyOne, map_zero] at h1; exact hOneX h1
  have hBij : Function.Bijective (lerayHirschMap (k := k) (fst X X) 0 cGood) := by
    have _ : ∀ p, Projective (((singularHomologyFunctor (ModuleCat.{0} k) p).obj
        (𝟙_ (ModuleCat.{0} k))).obj X) := fun p ↦ by
      have _ := ModuleCat.free_singularHomology_of_contractibleSpace (𝟙_ (ModuleCat.{0} k)) X p
      exact ModuleCat.projective_of_categoryTheory_projective _
    have hFin : ∀ p ≤ 0, Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) p).obj
        (𝟙_ (ModuleCat.{0} k))).obj X) := fun p _ ↦
      ModuleCat.finite_singularHomology_of_contractibleSpace (𝟙_ (ModuleCat.{0} k)) X p
    have htr : LocalTrivOver (fst X X) X Set.univ :=
      ⟨(Homeomorph.Set.univ (X × X)).trans ((Homeomorph.Set.univ X).symm.prodCongr
        (Homeomorph.refl X)), fun _ ↦ rfl⟩
    refine lerayHirschMap_bijective_of_compactSpace (k := k) (fst X X) 0 cGood
      (fun p hp ↦ by
        obtain rfl : p = 0 := Nat.le_zero.mp hp; exact inferInstanceAs (Finite PUnit.{1}))
      hFin fun _ ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ _, htr, fun x p ↦ by
        cases p with
        | zero =>
          dsimp only [zeroOnlyIdx]
          refine ⟨?_, fun y _ ↦ ?_⟩
          · rw [Fintype.linearIndependent_iff]; intro g hg i; cases i
            have h2 := congrArg (TopCat.singularCohomologyPointEval k X 0) hg
            rw [Fintype.sum_unique, map_smul, map_zero] at h2
            dsimp only [cGood] at h2
            rw [TopCat.singularCohomologyMap_singularCohomologyOne,
              TopCat.singularCohomologyPointEval_zero_one, smul_eq_mul, mul_one] at h2
            exact h2
          · refine (Submodule.mem_span_range_iff_exists_fun k).2 ⟨fun _ ↦
              TopCat.singularCohomologyPointEval k X 0 y, ?_⟩
            rw [Fintype.sum_unique]; dsimp only [cGood]
            rw [TopCat.singularCohomologyMap_singularCohomologyOne]
            exact (TopCat.singularCohomologyPointEval_zero_eq_smul k X y).symm
        | succ p =>
          dsimp only [zeroOnlyIdx]; refine ⟨linearIndependent_empty_type, fun y _ ↦ ?_⟩
          have hz := TauCeti.isZero_singularCohomology_of_contractibleSpace
            (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) X (Nat.succ_ne_zero p)
          rw [(ModuleCat.subsingleton_of_isZero hz).elim y 0]; exact Submodule.zero_mem _⟩
  refine ⟨hBij, fun hBad ↦ ?_⟩
  obtain ⟨a, ha⟩ := hBad.2 ((X ⊗ X).singularCohomologyOne k)
  have hzero : ∀ b, lerayHirschMap (k := k) (fst X X) 0 cBad b = 0 := fun b ↦ by
    induction b using DirectSum.induction_on with
    | zero => exact map_zero _
    | of j x =>
      rw [← DirectSum.lof_eq_of k]
      simp only [lerayHirschMap, DirectSum.toModule_lof, LinearMap.comp_apply, cBad]
      rw [LinearMap.flip_apply, map_zero]
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
  exact hOneXX (ha.symm.trans (hzero a))

/-- Ground witness and sharpness counterexample for `lerayHirschMap` over `ℤ`:
`PUnit × PUnit → PUnit` is bijective with `c 0 () = 1` and fails with `c 0 () = 0`
(`\label{prop:sct-clh-ground}`). -/
theorem ground_and_sharpness_compactLerayHirsch :
    let X := TopCat.of PUnit.{1}
    let cGood : ∀ p, zeroOnlyIdx p → (X ⊗ X).singularCohomology uM(ℤ) ℤ uM(ℤ) p :=
      fun p i ↦ match p, i with
        | 0, _ => (X ⊗ X).singularCohomologyOne ℤ
        | _ + 1, i => PEmpty.elim i
    let cBad : ∀ p, zeroOnlyIdx p → (X ⊗ X).singularCohomology uM(ℤ) ℤ uM(ℤ) p :=
      fun _ _ ↦ 0
    Function.Bijective (lerayHirschMap (k := ℤ) (fst X X) 0 cGood) ∧
      ¬ Function.Bijective (lerayHirschMap (k := ℤ) (fst X X) 0 cBad) :=
  ground_and_sharpness_aux ℤ

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.CompactLerayHirsch
