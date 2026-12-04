/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
public import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreShuffleEval
public import TauCeti.Algebra.Homology.Monoidal.Homology.Connecting
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Projective
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.Singular.EilenbergZilber
public import TauCeti.AlgebraicTopology.Singular.Fibration.Disk
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Relative

import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Relative Dold–Kan Normalization, Relative Alexander–Whitney, and Cross Products

This module builds on `SerreShuffleEval` to provide
the relative singular chain and cross-product machinery needed for identifying the first
differential of the homological Serre spectral sequence:

1. **Dold–Kan `P_∞` on relative singular chains**: Transporting `AlgebraicTopology.DoldKan.PInfty`
   to `P.singularChainComplex (ModuleCat.of R R)` yields a chain endomorphism `relPInfty` homotopic
   to the identity that annihilates all degenerate singular simplices, and hence a
   degeneracy-vanishing homotopy equivalence from the relative singular chains of a punctured open
   ball `(B, B \ {0})` to a zero-differential complex concentrated in degree `dim V`
   (`exists_degeneracyVanishing_ballChainMap`).
2. **Relative Alexander–Whitney splitting and shuffle agreement**: Descending the natural
   Eilenberg–Zilber homotopies to the relative short exact sequence yields chain homotopies
   `TopCat.shuffleRel ≫ awRel ≃ 𝟙` and `localTopShuffleRel ≫ awRel ≃ 𝟙` for every topological pair
   `(X, A)` and space `Y`, showing that `localTopShuffleRel` induces the same homology map as
   `TopCat.shuffleRel`
   (`homologyMap_localTopShuffleRel_eq_shuffleRel`).
3. **Right-tensor connecting morphisms and single-degree relative Künneth isomorphism**: The
   connecting morphism of a right-tensored short exact sequence satisfies `δ (a × b) = (δ a) × b`
   with sign `+1` (`homologyCross_comp_delta_right`,
   `singularHomologyCrossRel_comp_delta`), and taking
   relative cross product with a relative homology generator induces an isomorphism
   `H_q(Y; R) ≅ H_{q + r}(X × Y, A × Y; R)`
   (`singularHomologyCrossRelIsoOfSingleDegree`).

## References

* S. Eilenberg and J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953), 200–204.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 2.2 and 3.B.
* C. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Sections 3.6 and 8.4–8.5.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex
  AlgebraicTopology Opposite Metric Set Topology
open scoped Simplicial

universe u

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz

/-! ### Section 1: Dold–Kan `P_∞` on relative singular chains -/

section RelPInfty

private abbrev singSimplicialObj (R : Type u) [CommRing R] (X : TopCat.{u}) :
    SimplicialObject (ModuleCat.{u} R) :=
  ((SimplicialObject.whiskering _ _).obj (sigmaConst.obj (ModuleCat.of R R))).obj
    (TopCat.toSSet.obj X)

private abbrev singPairSimplicialMap (R : Type u) [CommRing R] (P : TopPair.{u}) :
    singSimplicialObj R P.snd ⟶ singSimplicialObj R P.fst :=
  ((SimplicialObject.whiskering _ _).obj (sigmaConst.obj (ModuleCat.of R R))).map
    (TopCat.toSSet.map P.map)

private abbrev relSingSimplicialObj (R : Type u) [CommRing R] (P : TopPair.{u}) :
    SimplicialObject (ModuleCat.{u} R) :=
  cokernel (singPairSimplicialMap R P)

private def relSingAlternatingIsoComponent {R : Type u} [CommRing R] (P : TopPair.{u}) (n : ℕ) :
    ((alternatingFaceMapComplex (ModuleCat.{u} R)).obj (relSingSimplicialObj R P)).X n ≅
      (P.singularChainComplex (ModuleCat.of R R)).X n :=
  (CokernelCofork.mapIsColimit _ (cokernelIsCokernel (singPairSimplicialMap R P))
      ((evaluation SimplexCategoryᵒᵖ (ModuleCat.{u} R)).obj (op ⦋n⦌))).coconePointUniqueUpToIso
    ((TopPair.toSSetPair.obj P).isColimitCokernelCoforkChainComplexX (ModuleCat.of R R) n)

private theorem π_relSingAlternatingIsoComponent_hom {R : Type u} [CommRing R] (P : TopPair.{u})
    (n : ℕ) :
    ((alternatingFaceMapComplex (ModuleCat.{u} R)).map
        (cokernel.π (singPairSimplicialMap R P))).f n ≫
      (relSingAlternatingIsoComponent (R := R) P n).hom =
      (P.singularChainComplexπ (ModuleCat.of R R)).f n :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (CokernelCofork.mapIsColimit _ (cokernelIsCokernel (singPairSimplicialMap R P))
      ((evaluation SimplexCategoryᵒᵖ (ModuleCat.{u} R)).obj (op ⦋n⦌)))
    ((TopPair.toSSetPair.obj P).isColimitCokernelCoforkChainComplexX (ModuleCat.of R R) n)
    WalkingParallelPair.one

private def relSingAlternatingIso {R : Type u} [CommRing R] (P : TopPair.{u}) :
    (alternatingFaceMapComplex (ModuleCat.{u} R)).obj (relSingSimplicialObj R P) ≅
      P.singularChainComplex (ModuleCat.of R R) :=
  HomologicalComplex.Hom.isoOfComponents (relSingAlternatingIsoComponent (R := R) P) fun i j _ ↦ by
    have : Epi (((alternatingFaceMapComplex (ModuleCat.{u} R)).map
        (cokernel.π (singPairSimplicialMap R P))).f i) := by
      change Epi ((cokernel.π (singPairSimplicialMap R P)).app (op ⦋i⦌))
      exact ((evaluation SimplexCategoryᵒᵖ (ModuleCat.{u} R)).obj (op ⦋i⦌)).map_epi _
    rw [← cancel_epi (((alternatingFaceMapComplex (ModuleCat.{u} R)).map
        (cokernel.π (singPairSimplicialMap R P))).f i),
      reassoc_of% (π_relSingAlternatingIsoComponent_hom (R := R) P i)]
    have hcomm := ((alternatingFaceMapComplex (ModuleCat.{u} R)).map
      (cokernel.π (singPairSimplicialMap R P))).comm i j
    refine ((P.singularChainComplexπ (ModuleCat.of R R)).comm i j).trans ?_
    refine (congrArg (_ ≫ ·) (π_relSingAlternatingIsoComponent_hom (R := R) P j).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ (relSingAlternatingIsoComponent (R := R) P j).hom) hcomm.symm).trans
        (Category.assoc _ _ _)

private theorem π_relSingAlternatingIso_hom {R : Type u} [CommRing R] (P : TopPair.{u}) :
    (alternatingFaceMapComplex (ModuleCat.{u} R)).map (cokernel.π (singPairSimplicialMap R P)) ≫
      (relSingAlternatingIso (R := R) P).hom = P.singularChainComplexπ (ModuleCat.of R R) :=
  HomologicalComplex.hom_ext _ _ fun n ↦ π_relSingAlternatingIsoComponent_hom (R := R) P n

/-- **The Dold–Kan `P_∞` idempotent on relative singular chains**: a chain endomorphism of
`P.singularChainComplex (ModuleCat.of R R)` chain-homotopic to the identity that kills all
degenerate singular simplices of `P.fst`. -/
def relPInfty (R : Type u) [CommRing R] (P : TopPair.{u}) :
    P.singularChainComplex (ModuleCat.of R R) ⟶ P.singularChainComplex (ModuleCat.of R R) :=
  (relSingAlternatingIso (R := R) P).inv ≫
    DoldKan.PInfty (X := relSingSimplicialObj R P) ≫
    (relSingAlternatingIso (R := R) P).hom

/-- `relPInfty` is chain homotopic to the identity on relative singular chains. -/
def homotopyRelPInftyToId (R : Type u) [CommRing R] (P : TopPair.{u}) :
    _root_.Homotopy (relPInfty R P) (𝟙 (P.singularChainComplex (ModuleCat.of R R))) :=
  (((DoldKan.homotopyPInftyToId (relSingSimplicialObj R P)).compLeft
      (relSingAlternatingIso (R := R) P).inv).compRight
      (relSingAlternatingIso (R := R) P).hom).trans
    (_root_.Homotopy.ofEq (by simp))

/-- `relPInfty` induces the identity on relative singular homology in every degree. -/
@[simp]
theorem homologyMap_relPInfty (R : Type u) [CommRing R] (P : TopPair.{u}) (n : ℕ) :
    HomologicalComplex.homologyMap (relPInfty R P) n = 𝟙 _ := by
  rw [← HomologicalComplex.homologyMap_id]
  exact (homotopyRelPInftyToId R P).homologyMap_eq n

/-- `relPInfty` vanishes on every degenerate singular simplex of the ambient space `P.fst`. -/
theorem iotaChainComplex_pi_relPInfty_eq_zero_of_not_mono (R : Type u) [CommRing R]
    (P : TopPair.{u})
    (n : ℕ) {Δ' : SimplexCategory} (θ : ⦋n⦌ ⟶ Δ') (hθ : ¬Mono θ)
    (σ : (TopCat.toSSet.obj P.fst).obj (op Δ')) :
    (TopCat.toSSet.obj P.fst).ιChainComplex (R := ModuleCat.of R R)
        ((TopCat.toSSet.obj P.fst).map θ.op σ) ≫
      (P.singularChainComplexπ (ModuleCat.of R R)).f n ≫ (relPInfty R P).f n = 0 := by
  have hπ := congrArg (fun φ ↦ φ.f n) (π_relSingAlternatingIso_hom (R := R) P)
  simp only [HomologicalComplex.comp_f] at hπ
  have hhi := congrArg (fun φ ↦ φ.f n) (relSingAlternatingIso (R := R) P).hom_inv_id
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at hhi
  rw [relPInfty, HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← hπ,
    Category.assoc, reassoc_of% hhi]
  have hmap :
      (TopCat.toSSet.obj P.fst).ιChainComplex (R := ModuleCat.of R R)
          ((TopCat.toSSet.obj P.fst).map θ.op σ) =
        (TopCat.toSSet.obj P.fst).ιChainComplex (R := ModuleCat.of R R) σ ≫
          (singSimplicialObj R P.fst).map θ.op := by
    simp [SSet.ιChainComplex, sigmaConst, Sigma.ι_comp_map']
  rw [hmap, Category.assoc]
  have hnat : (singSimplicialObj R P.fst).map θ.op ≫
      (cokernel.π (singPairSimplicialMap R P)).app (op ⦋n⦌) =
      (cokernel.π (singPairSimplicialMap R P)).app (op Δ') ≫
        (relSingSimplicialObj R P).map θ.op :=
    (cokernel.π (singPairSimplicialMap R P)).naturality θ.op
  change (TopCat.toSSet.obj P.fst).ιChainComplex (R := ModuleCat.of R R) σ ≫
    ((singSimplicialObj R P.fst).map θ.op ≫
      (cokernel.π (singPairSimplicialMap R P)).app (op ⦋n⦌)) ≫
      (DoldKan.PInfty (X := relSingSimplicialObj R P)).f n ≫
      (relSingAlternatingIso (R := R) P).hom.f n = 0
  rw [hnat, Category.assoc, DoldKan.degeneracy_comp_PInfty_assoc _ n θ hθ, zero_comp, comp_zero,
    comp_zero]

/-- **Existence of a degeneracy-vanishing quasi-isomorphism for a punctured open ball.** Let
`U = ball (0 : V) ε` be an open ball in a finite-dimensional real normed space `V` of dimension
`p`, and `P = (U, U \ {0})`. There exists a chain complex `K'` with zero differentials,
`IsZero (K'.X a)` for all `a ≠ p`, and a chain homotopy equivalence `e : C_*(P; R) ≃ K'` whose
forward map `e.hom` kills all degenerate `p`-simplices of `U`. -/
theorem exists_degeneracyVanishing_ballChainMap (R : Type u) [CommRing R]
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ε : ℝ} (hε : 0 < ε) :
    let P := TopPair.ofSubset (X := TopCat.of (ball (0 : V) ε)) {x | (x : V) ≠ 0}
    ∃ (K' : ChainComplex (ModuleCat.{u} R) ℕ)
      (e : HomotopyEquiv (P.singularChainComplex (ModuleCat.of R R)) K'),
      (∀ i j, K'.d i j = 0) ∧
      (∀ a, a ≠ Module.finrank ℝ V → IsZero (K'.X a)) ∧
      (∀ (Δ' : SimplexCategory) (θ : ⦋Module.finrank ℝ V⦌ ⟶ Δ'), ¬Mono θ →
        ∀ (σ : (TopCat.toSSet.obj P.fst).obj (op Δ')),
          (TopCat.toSSet.obj P.fst).ιChainComplex (R := ModuleCat.of R R)
              ((TopCat.toSSet.obj P.fst).map θ.op σ) ≫
            (P.singularChainComplexπ (ModuleCat.of R R)).f (Module.finrank ℝ V) ≫
            e.hom.f (Module.finrank ℝ V) = 0) := by
  intro P
  let K := P.singularChainComplex (ModuleCat.of R R)
  have hprojX : ∀ n, Projective (K.X n) := fun n ↦ by
    have : Projective (((TopPair.toSSetPair.obj P).right.chainComplex (ModuleCat.of R R)).X n) := by
      dsimp [SSet.chainComplex, SSet.chainComplexFunctor, sigmaConst]
      infer_instance
    exact SSetPair.projective_chainComplex_X (ModuleCat.of R R) (TopPair.toSSetPair.obj P) n
  have hprojModX : ∀ n, Module.Projective R (K.X n) := fun n ↦
    have := hprojX n
    ModuleCat.projective_of_module_projective (K.X n)
  have hpid : TauCeti.TopCat.serreFibrations (𝟙 (TopCat.of (ball (0 : V) ε))) :=
    TauCeti.TopCat.serreFibrations.of_isIso _
  have hfib_sub : Subsingleton (𝟙 (TopCat.of (ball (0 : V) ε)) ⁻¹' {x | (x : V) = 0}) :=
    ⟨fun x y ↦ Subtype.ext (Subtype.ext (x.2.trans y.2.symm))⟩
  have hfib_ne : Nonempty (𝟙 (TopCat.of (ball (0 : V) ε)) ⁻¹' {x | (x : V) = 0}) :=
    ⟨⟨⟨0, mem_ball_self hε⟩, rfl⟩⟩
  have hfib_contr : ContractibleSpace (𝟙 (TopCat.of (ball (0 : V) ε)) ⁻¹' {x | (x : V) = 0}) :=
    inferInstance
  have hzeroH : ∀ a, a ≠ Module.finrank ℝ V → IsZero (K.homology a) := by
    intro a ha
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · exact TauCeti.TopCat.isZero_singularHomology_preimage_ne_zero (ModuleCat.of R R) hpid
        (convex_ball 0 ε) (ball_mem_nhds 0 hε) hlt
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
      have hiso := TauCeti.TopCat.singularHomologyPreimageNeZeroIso (ModuleCat.of R R) hpid
        (convex_ball 0 ε) (ball_mem_nhds 0 hε) (k + 1) a (by omega)
      have hz0 : IsZero (((singularHomologyFunctor (ModuleCat.{u} R) (k + 1)).obj
          (ModuleCat.of R R)).obj
          (TopCat.of (𝟙 (TopCat.of (ball (0 : V) ε)) ⁻¹' {x | (x : V) = 0}))) :=
        TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of R R) _
          (Nat.succ_ne_zero k)
      exact hz0.of_iso hiso
  have hprojH : ∀ n, Module.Projective R (K.homology n) := by
    intro n
    by_cases hn : n = Module.finrank ℝ V
    · subst hn
      have hiso := TauCeti.TopCat.singularHomologyPreimageNeZeroIso (ModuleCat.of R R) hpid
        (convex_ball 0 ε) (ball_mem_nhds 0 hε) 0 (Module.finrank ℝ V) (zero_add _)
      have hisoR : K.homology (Module.finrank ℝ V) ≅ ModuleCat.of R R :=
        hiso ≪≫ asIso ((TopCat.of _).singularHomology₀ε (ModuleCat.of R R))
      exact Module.Projective.of_equiv hisoR.symm.toLinearEquiv
    · have hz := hzeroH n hn
      have hsub : Subsingleton (K.homology n) := ModuleCat.isZero_iff_subsingleton.1 hz
      exact Module.Projective.of_equiv (LinearEquiv.ofSubsingleton (PUnit.{u + 1}) (K.homology n))
  have : ∀ n, Module.Projective R (K.X n) := hprojModX
  have : ∀ n, Module.Projective R (K.homology n) := hprojH
  have : ∀ n, IsSplitMono (K.iCycles n) := K.isSplitMono_iCycles_of_projective_homology
  obtain ⟨K', hK', ⟨e₀⟩⟩ := K.exists_homotopyEquiv_d_eq_zero
  let e : HomotopyEquiv K K' :=
    { hom := relPInfty R P ≫ e₀.hom
      inv := e₀.inv
      homotopyHomInvId :=
        ((homotopyRelPInftyToId R P).compRight (e₀.hom ≫ e₀.inv)).trans
          ((_root_.Homotopy.ofEq (Category.id_comp _)).trans e₀.homotopyHomInvId)
      homotopyInvHomId :=
        (((homotopyRelPInftyToId R P).compLeft e₀.inv).compRight e₀.hom).trans
          ((_root_.Homotopy.ofEq (by simp)).trans e₀.homotopyInvHomId) }
  refine ⟨K', e, hK', fun a ha ↦ ?_, fun Δ' θ hθ σ ↦ ?_⟩
  · exact (hzeroH a ha).of_iso
      ((K'.XIsoHomologyOfDEqZero a (hK' _ _) (hK' _ _)) ≪≫ (e₀.toHomologyIso a).symm)
  · have hkill := iotaChainComplex_pi_relPInfty_eq_zero_of_not_mono R P (Module.finrank ℝ V) θ hθ σ
    change ((TopCat.toSSet.obj P.fst).ιChainComplex (R := ModuleCat.of R R)
        ((TopCat.toSSet.obj P.fst).map θ.op σ) ≫
      (P.singularChainComplexπ (ModuleCat.of R R)).f (Module.finrank ℝ V) ≫
      (relPInfty R P).f (Module.finrank ℝ V) ≫ e₀.hom.f (Module.finrank ℝ V)) = 0
    exact (Category.assoc _ _ _).symm.trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ e₀.hom.f (Module.finrank ℝ V))
        ((Category.assoc _ _ _).trans hkill)).trans zero_comp

end RelPInfty

/-! ### Section 2: Relative Alexander–Whitney and explicit relative shuffle -/

section RelAW

private theorem awRel_cokernel_condition (R : Type u) [CommRing R] (X Y : TopCat.{u}) (A : Set X) :
    SSet.chainComplexMap
        (TopPair.toSSetPair.obj (TopPair.ofSubset (CartesianMonoidalCategory.fst X Y ⁻¹' A))).hom
        (ModuleCat.of R R ⊗ ModuleCat.of R R) ≫
      TopCat.alexanderWhitney X Y (ModuleCat.of R R) (ModuleCat.of R R) ≫
      ((TopPair.ofSubset A).singularChainComplexπ (ModuleCat.of R R) ▷
        (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R)) = 0 := by
  let p₁ : (TopPair.ofSubset (CartesianMonoidalCategory.fst X Y ⁻¹' A)).snd ⟶
      (TopPair.ofSubset A).snd :=
    TopCat.ofHom ⟨fun z ↦ ⟨CartesianMonoidalCategory.fst X Y z.1, z.2⟩,
      ((CartesianMonoidalCategory.fst X Y).hom.continuous.comp
        continuous_subtype_val).subtype_mk _⟩
  let p₂ : (TopPair.ofSubset (CartesianMonoidalCategory.fst X Y ⁻¹' A)).snd ⟶ Y :=
    TopCat.ofHom ⟨fun z ↦ CartesianMonoidalCategory.snd X Y z.1,
      (CartesianMonoidalCategory.snd X Y).hom.continuous.comp continuous_subtype_val⟩
  have hmap :
      CartesianMonoidalCategory.lift p₁ p₂ ≫ ((TopPair.ofSubset A).map ⊗ₘ 𝟙 Y) =
        (TopPair.ofSubset (CartesianMonoidalCategory.fst X Y ⁻¹' A)).map := by
    apply CartesianMonoidalCategory.hom_ext
    · ext z
      rfl
    · ext z
      rfl
  have hnat :
      SSet.chainComplexMap (TopCat.toSSet.map ((TopPair.ofSubset A).map ⊗ₘ 𝟙 Y))
          (ModuleCat.of R R ⊗ ModuleCat.of R R) ≫
        TopCat.alexanderWhitney X Y (ModuleCat.of R R) (ModuleCat.of R R) =
      TopCat.alexanderWhitney (TopPair.ofSubset A).snd Y (ModuleCat.of R R) (ModuleCat.of R R) ≫
        (SSet.chainComplexMap (TopCat.toSSet.map (TopPair.ofSubset A).map) (ModuleCat.of R R) ▷
          (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R)) := by
    have h := TopCat.alexanderWhitney_naturality (TopPair.ofSubset A).map (𝟙 Y)
      (ModuleCat.of R R) (ModuleCat.of R R)
    rw [CategoryTheory.Functor.map_id,
      show SSet.chainComplexMap (𝟙 (TopCat.toSSet.obj Y)) (ModuleCat.of R R) = 𝟙 _ from
        CategoryTheory.Functor.map_id ((SSet.chainComplexFunctor _).obj _) _,
      tensorHom_id] at h
    exact h
  have hfst :
      SSet.chainComplexMap
          (TopCat.toSSet.map
            (TopPair.ofSubset (CartesianMonoidalCategory.fst X Y ⁻¹' A)).map)
          (ModuleCat.of R R ⊗ ModuleCat.of R R) ≫
        TopCat.alexanderWhitney X Y (ModuleCat.of R R) (ModuleCat.of R R) =
      SSet.chainComplexMap (TopCat.toSSet.map (CartesianMonoidalCategory.lift p₁ p₂))
          (ModuleCat.of R R ⊗ ModuleCat.of R R) ≫
        TopCat.alexanderWhitney (TopPair.ofSubset A).snd Y
          (ModuleCat.of R R) (ModuleCat.of R R) ≫
        (SSet.chainComplexMap (TopCat.toSSet.map (TopPair.ofSubset A).map)
          (ModuleCat.of R R) ▷ (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R)) := by
    have hcomp1 :
        SSet.chainComplexMap
            (TopCat.toSSet.map
              (TopPair.ofSubset (CartesianMonoidalCategory.fst X Y ⁻¹' A)).map)
            (ModuleCat.of R R ⊗ ModuleCat.of R R) =
          SSet.chainComplexMap (TopCat.toSSet.map (CartesianMonoidalCategory.lift p₁ p₂))
            (ModuleCat.of R R ⊗ ModuleCat.of R R) ≫
          SSet.chainComplexMap (TopCat.toSSet.map ((TopPair.ofSubset A).map ⊗ₘ 𝟙 Y))
            (ModuleCat.of R R ⊗ ModuleCat.of R R) := by
      have hm := congrArg (fun g ↦ SSet.chainComplexMap (TopCat.toSSet.map g)
        (ModuleCat.of R R ⊗ ModuleCat.of R R)) hmap.symm
      refine hm.trans ?_
      have hfm : TopCat.toSSet.map (CartesianMonoidalCategory.lift p₁ p₂ ≫
            ((TopPair.ofSubset A).map ⊗ₘ 𝟙 Y)) =
          TopCat.toSSet.map (CartesianMonoidalCategory.lift p₁ p₂) ≫
            TopCat.toSSet.map ((TopPair.ofSubset A).map ⊗ₘ 𝟙 Y) :=
        Functor.map_comp TopCat.toSSet _ _
      exact (congrArg (fun f ↦ SSet.chainComplexMap f (ModuleCat.of R R ⊗ ModuleCat.of R R))
          hfm).trans (Functor.map_comp ((SSet.chainComplexFunctor _).obj _) _ _)
    exact (congrArg (· ≫ TopCat.alexanderWhitney X Y (ModuleCat.of R R) (ModuleCat.of R R))
        hcomp1).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hnat))
  have hzero :
      (SSet.chainComplexMap (TopCat.toSSet.map (TopPair.ofSubset A).map) (ModuleCat.of R R) ▷
          (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R)) ≫
        ((TopPair.ofSubset A).singularChainComplexπ (ModuleCat.of R R) ▷
          (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R)) = 0 := by
    erw [← comp_whiskerRight, TopPair.chainComplexMap_comp_singularChainComplexπ]
    rw [← tensorHom_id]
    exact HomologicalComplex.zero_tensorHom _
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ ((TopPair.ofSubset A).singularChainComplexπ (ModuleCat.of R R) ▷
        (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R))) hfst).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) <| (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) hzero).trans comp_zero).trans comp_zero

/-- The relative Alexander–Whitney map
`C_*(X × Y, fst⁻¹(A); R ⊗ R) ⟶ C_*(X, A; R) ⊗ C_*(Y; R)`. -/
def awRel (R : Type u) [CommRing R] (X Y : TopCat.{u}) (A : Set X) :
    (TopPair.ofSubset (CartesianMonoidalCategory.fst X Y ⁻¹' A)).singularChainComplex
        (ModuleCat.of R R ⊗ ModuleCat.of R R) ⟶
      (TopPair.ofSubset A).singularChainComplex (ModuleCat.of R R) ⊗
        (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R) :=
  (CokernelCofork.IsColimit.desc'
    ((TopPair.ofSubset
        (CartesianMonoidalCategory.fst X Y ⁻¹' A)).isColimitCokernelCoforkSingularChainComplex
      (ModuleCat.of R R ⊗ ModuleCat.of R R))
    (TopCat.alexanderWhitney X Y (ModuleCat.of R R) (ModuleCat.of R R) ≫
      ((TopPair.ofSubset A).singularChainComplexπ (ModuleCat.of R R) ▷
        (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R)))
    (awRel_cokernel_condition R X Y A)).1

@[reassoc (attr := simp)]
theorem singularChainComplexPi_awRel (R : Type u) [CommRing R] (X Y : TopCat.{u}) (A : Set X) :
    (TopPair.ofSubset (CartesianMonoidalCategory.fst X Y ⁻¹' A)).singularChainComplexπ
        (ModuleCat.of R R ⊗ ModuleCat.of R R) ≫ awRel R X Y A =
      TopCat.alexanderWhitney X Y (ModuleCat.of R R) (ModuleCat.of R R) ≫
        ((TopPair.ofSubset A).singularChainComplexπ (ModuleCat.of R R) ▷
          (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R)) :=
  (CokernelCofork.IsColimit.desc'
    ((TopPair.ofSubset
        (CartesianMonoidalCategory.fst X Y ⁻¹' A)).isColimitCokernelCoforkSingularChainComplex
      (ModuleCat.of R R ⊗ ModuleCat.of R R))
    (TopCat.alexanderWhitney X Y (ModuleCat.of R R) (ModuleCat.of R R) ≫
      ((TopPair.ofSubset A).singularChainComplexπ (ModuleCat.of R R) ▷
        (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R)))
    (awRel_cokernel_condition R X Y A)).2

/-- Singular-chain version of `localShuffle`. -/
def localTopShuffle (R : Type u) [CommRing R] (X Y : TopCat.{u}) :
    (TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R) ⊗
        (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R) ⟶
      (TopCat.toSSet.obj (X ⊗ Y)).chainComplex (ModuleCat.of R R ⊗ ModuleCat.of R R) :=
  localShuffle (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y)
      (ModuleCat.of R R) (ModuleCat.of R R) ≫
    SSet.chainComplexMap (Functor.LaxMonoidal.μ TopCat.toSSet X Y)
      (ModuleCat.of R R ⊗ ModuleCat.of R R)

theorem localTopShuffle_def (R : Type u) [CommRing R] (X Y : TopCat.{u}) :
    localTopShuffle R X Y =
      localShuffle (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y)
          (ModuleCat.of R R) (ModuleCat.of R R) ≫
        SSet.chainComplexMap (Functor.LaxMonoidal.μ TopCat.toSSet X Y)
          (ModuleCat.of R R ⊗ ModuleCat.of R R) := (rfl)

@[reassoc]
theorem localTopShuffle_naturality (R : Type u) [CommRing R] {X X' Y Y' : TopCat.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R) ⊗ₘ
        SSet.chainComplexMap (TopCat.toSSet.map g) (ModuleCat.of R R)) ≫
        localTopShuffle R X' Y' =
      localTopShuffle R X Y ≫
        SSet.chainComplexMap (TopCat.toSSet.map (f ⊗ₘ g))
          (ModuleCat.of R R ⊗ ModuleCat.of R R) := by
  rw [localTopShuffle, localTopShuffle, localShuffle_naturality_assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, Functor.LaxMonoidal.μ_natural]

theorem localTopShuffle_alexanderWhitney (R : Type u) [CommRing R] (X Y : TopCat.{u}) :
    localTopShuffle R X Y ≫ TopCat.alexanderWhitney X Y (ModuleCat.of R R) (ModuleCat.of R R) =
      localShuffle (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y)
          (ModuleCat.of R R) (ModuleCat.of R R) ≫
        SSet.alexanderWhitney (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y)
          (ModuleCat.of R R) (ModuleCat.of R R) := by
  rw [localTopShuffle, Category.assoc, TopCat.alexanderWhitney_def,
    ← Functor.map_comp_assoc, ← Functor.OplaxMonoidal.δ_of_cartesianMonoidalCategory,
    Functor.Monoidal.μ_δ, CategoryTheory.Functor.map_id, Category.id_comp]

private theorem localTopShuffleRel_cokernel_condition (R : Type u) [CommRing R]
    (X Y : TopCat.{u}) (A : Set X) :
    (HomologicalComplex.tensorRightShortComplex
      ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R))
      ((TopPair.ofSubset A).singularChainComplexShortComplex (ModuleCat.of R R))).f ≫
      localTopShuffle R X Y ≫
      (TopPair.ofSubset (CartesianMonoidalCategory.fst X Y ⁻¹' A)).singularChainComplexπ
        (ModuleCat.of R R ⊗ ModuleCat.of R R) = 0 := by
  have h := localTopShuffle_naturality R (TopPair.ofSubset A).map (𝟙 Y)
  simp only [CategoryTheory.Functor.map_id] at h
  have h1 :
      (SSet.chainComplexMap (TopCat.toSSet.map (TopPair.ofSubset A).map) (ModuleCat.of R R) ⊗ₘ
          𝟙 ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R))) ≫
        localTopShuffle R X Y =
      localTopShuffle R (TopPair.ofSubset A).snd Y ≫
        SSet.chainComplexMap (TopCat.toSSet.map (TopCat.prodPreimageFstIso X Y A).hom)
          (ModuleCat.of R R ⊗ ModuleCat.of R R) ≫
        SSet.chainComplexMap
          (TopCat.toSSet.map (TopPair.ofSubset (CartesianMonoidalCategory.fst X Y ⁻¹' A)).map)
          (ModuleCat.of R R ⊗ ModuleCat.of R R) := by
    refine h.trans (congrArg (_ ≫ ·) ?_)
    simp only [← CategoryTheory.Functor.map_comp, TopCat.prodPreimageFstIso_hom_comp_map]
    rfl
  exact (Category.assoc _ _ _).symm.trans <|
    (h1 =≫ _).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) <| (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (TopPair.chainComplexMap_comp_singularChainComplexπ _ _)).trans
        comp_zero).trans comp_zero

/-- Explicit relative shuffle map `C_*(X, A; R) ⊗ C_*(Y; R) ⟶ C_*(X × Y, fst⁻¹(A); R ⊗ R)`. -/
def localTopShuffleRel (R : Type u) [CommRing R] (X Y : TopCat.{u}) (A : Set X) :
    (TopPair.ofSubset A).singularChainComplex (ModuleCat.of R R) ⊗
        (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R) ⟶
      (TopPair.ofSubset (CartesianMonoidalCategory.fst X Y ⁻¹' A)).singularChainComplex
        (ModuleCat.of R R ⊗ ModuleCat.of R R) :=
  (CokernelCofork.IsColimit.desc'
    (TopCat.shortExact_tensorRightShortComplex_singularChainComplexShortComplex X Y A
      (ModuleCat.of R R) (ModuleCat.of R R)).gIsCokernel
    (localTopShuffle R X Y ≫
      (TopPair.ofSubset (CartesianMonoidalCategory.fst X Y ⁻¹' A)).singularChainComplexπ
        (ModuleCat.of R R ⊗ ModuleCat.of R R))
    (localTopShuffleRel_cokernel_condition R X Y A)).1

@[reassoc (attr := simp)]
theorem singularChainComplexPi_whiskerRight_localTopShuffleRel (R : Type u) [CommRing R]
    (X Y : TopCat.{u}) (A : Set X) :
    ((TopPair.ofSubset A).singularChainComplexπ (ModuleCat.of R R) ⊗ₘ
        𝟙 ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R))) ≫
      localTopShuffleRel R X Y A =
    localTopShuffle R X Y ≫
      (TopPair.ofSubset (CartesianMonoidalCategory.fst X Y ⁻¹' A)).singularChainComplexπ
        (ModuleCat.of R R ⊗ ModuleCat.of R R) :=
  (CokernelCofork.IsColimit.desc'
    (TopCat.shortExact_tensorRightShortComplex_singularChainComplexShortComplex X Y A
      (ModuleCat.of R R) (ModuleCat.of R R)).gIsCokernel
    (localTopShuffle R X Y ≫
      (TopPair.ofSubset (CartesianMonoidalCategory.fst X Y ⁻¹' A)).singularChainComplexπ
        (ModuleCat.of R R ⊗ ModuleCat.of R R))
    (localTopShuffleRel_cokernel_condition R X Y A)).2

private def homotopyDescOfShortExact {R : Type u} [CommRing R]
    {S : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ)}
    (hS : S.ShortExact) {u v : S.X₂ ⟶ S.X₂} {u' v' : S.X₃ ⟶ S.X₃}
    (hu : u ≫ S.g = S.g ≫ u') (hv : v ≫ S.g = S.g ≫ v')
    (H : _root_.Homotopy u v)
    (hH : ∀ i j, ∃ h₁ : S.X₁.X i ⟶ S.X₁.X j, S.f.f i ≫ H.hom i j = h₁ ≫ S.f.f j) :
    _root_.Homotopy u' v' := by
  have hS_deg := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS
  let h_rel (i j : ℕ) : S.X₃.X i ⟶ S.X₃.X j :=
    (CokernelCofork.IsColimit.desc' (hS_deg i).gIsCokernel (H.hom i j ≫ S.g.f j) (by
      obtain ⟨h₁, hh₁⟩ := hH i j
      dsimp
      rw [← Category.assoc, hh₁, Category.assoc,
        show S.f.f j ≫ S.g.f j = 0 from congrArg (fun φ ↦ φ.f j) S.zero, comp_zero])).1
  have h_fac (i j : ℕ) : S.g.f i ≫ h_rel i j = H.hom i j ≫ S.g.f j :=
    (CokernelCofork.IsColimit.desc' (hS_deg i).gIsCokernel _ _).2
  refine
    { hom := h_rel
      zero := fun i j hij ↦ by
        have : Epi (S.g.f i) := (hS_deg i).epi_g
        rw [← cancel_epi (S.g.f i), h_fac, H.zero i j hij, zero_comp, comp_zero]
      comm := fun i ↦ by
        have : Epi (S.g.f i) := (hS_deg i).epi_g
        rw [← cancel_epi (S.g.f i), Preadditive.comp_add, Preadditive.comp_add]
        have hu' : S.g.f i ≫ u'.f i = u.f i ≫ S.g.f i :=
          (congrArg (fun φ ↦ φ.f i) hu).symm
        have hv' : S.g.f i ≫ v'.f i = v.f i ≫ S.g.f i :=
          (congrArg (fun φ ↦ φ.f i) hv).symm
        have hcomm := congrArg (· ≫ S.g.f i) (H.comm i)
        simp only [Preadditive.add_comp] at hcomm
        rw [hu', hcomm, hv']
        cases i with
        | zero =>
          simp only [_root_.Homotopy.dNext_zero_chainComplex, _root_.Homotopy.prevD_chainComplex,
            zero_comp, comp_zero, zero_add, Category.assoc]
          rw [← Category.assoc (S.g.f 0), h_fac, Category.assoc, S.g.comm]
        | succ n =>
          simp only [_root_.Homotopy.dNext_succ_chainComplex, _root_.Homotopy.prevD_chainComplex,
            Category.assoc]
          rw [← Category.assoc (S.g.f (n + 1)), S.g.comm, Category.assoc, h_fac,
            ← Category.assoc (S.g.f (n + 1)), h_fac, Category.assoc, S.g.comm] }

/-- **Relative Eilenberg–Zilber splitting**: for every topological pair `(X, A)` and space `Y`, the
composite `TopCat.shuffleRel ≫ awRel` is chain homotopic to the identity. -/
def homotopyShuffleRelCompAwRel (R : Type u) [CommRing R] (X Y : TopCat.{u}) (A : Set X) :
    _root_.Homotopy
      (TopCat.shuffleRel X Y A (ModuleCat.of R R) (ModuleCat.of R R) ≫ awRel R X Y A)
      (𝟙 _) := by
  let S := HomologicalComplex.tensorRightShortComplex
    ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R))
    ((TopPair.ofSubset A).singularChainComplexShortComplex (ModuleCat.of R R))
  have hS : S.ShortExact :=
    TopCat.shortExact_tensorRightShortComplex_singularChainComplexShortComplex X Y A
      (ModuleCat.of R R) (ModuleCat.of R R)
  refine homotopyDescOfShortExact hS
    (u := TopCat.shuffle X Y (ModuleCat.of R R) (ModuleCat.of R R) ≫
      TopCat.alexanderWhitney X Y (ModuleCat.of R R) (ModuleCat.of R R))
    (v := 𝟙 _) ?_ ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((_root_.Homotopy.ofEq (TopCat.shuffle_alexanderWhitney X Y
        (ModuleCat.of R R) (ModuleCat.of R R))).trans
      (SSet.shuffleAlexanderWhitneyHomotopy (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y)
        (ModuleCat.of R R) (ModuleCat.of R R))) fun i j ↦ ?_
  · have haw :
        TopCat.alexanderWhitney X Y (ModuleCat.of R R) (ModuleCat.of R R) ≫
          ((TopPair.ofSubset A).singularChainComplexπ (ModuleCat.of R R) ⊗ₘ
            𝟙 ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R))) =
        (TopPair.ofSubset (CartesianMonoidalCategory.fst X Y ⁻¹' A)).singularChainComplexπ
            (ModuleCat.of R R ⊗ ModuleCat.of R R) ≫ awRel R X Y A := by
      have h := (singularChainComplexPi_awRel R X Y A).symm
      rw [← tensorHom_id] at h
      exact h
    exact (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) haw).trans <|
      (TopCat.singularChainComplexπ_tensorHom_id_shuffleRel_assoc X Y A
        (ModuleCat.of R R) (ModuleCat.of R R) (awRel R X Y A)).symm
  · refine ⟨(SSet.shuffleAlexanderWhitneyHomotopy (TopCat.toSSet.obj (TopPair.ofSubset A).snd)
      (TopCat.toSSet.obj Y) (ModuleCat.of R R) (ModuleCat.of R R)).hom i j, ?_⟩
    have hnat := SSet.shuffleAlexanderWhitneyHomotopy_hom_naturality
      (ModuleCat.of R R) (ModuleCat.of R R)
      (TopCat.toSSet.map (TopPair.ofSubset A).map) (𝟙 (TopCat.toSSet.obj Y)) i j
    rw [show SSet.chainComplexMap (𝟙 (TopCat.toSSet.obj Y)) (ModuleCat.of R R) = 𝟙 _ from
      CategoryTheory.Functor.map_id ((SSet.chainComplexFunctor _).obj _) _] at hnat
    change S.f.f i ≫ (0 + (SSet.shuffleAlexanderWhitneyHomotopy _ _ _ _).hom i j) =
      (SSet.shuffleAlexanderWhitneyHomotopy _ _ _ _).hom i j ≫ S.f.f j
    rw [zero_add]
    exact hnat

/-- On homology, `TopCat.shuffleRel ≫ awRel` induces the identity for every pair `(X, A)` and
every space `Y`. -/
@[simp]
theorem homologyMap_shuffleRel_comp_awRel (R : Type u) [CommRing R]
    (X Y : TopCat.{u}) (A : Set X) (n : ℕ) :
    HomologicalComplex.homologyMap
      (TopCat.shuffleRel X Y A (ModuleCat.of R R) (ModuleCat.of R R) ≫ awRel R X Y A) n =
      𝟙 _ := by
  rw [← HomologicalComplex.homologyMap_id]
  exact (homotopyShuffleRelCompAwRel R X Y A).homologyMap_eq n

/-- Chain homotopy `localTopShuffleRel ≫ awRel ≃ 𝟙` for every pair `(X, A)` and space `Y`. -/
def homotopyLocalTopShuffleRelCompAwRel (R : Type u) [CommRing R]
    (X Y : TopCat.{u}) (A : Set X) :
    _root_.Homotopy (localTopShuffleRel R X Y A ≫ awRel R X Y A) (𝟙 _) := by
  let S := HomologicalComplex.tensorRightShortComplex
    ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R))
    ((TopPair.ofSubset A).singularChainComplexShortComplex (ModuleCat.of R R))
  have hS : S.ShortExact :=
    TopCat.shortExact_tensorRightShortComplex_singularChainComplexShortComplex X Y A
      (ModuleCat.of R R) (ModuleCat.of R R)
  refine homotopyDescOfShortExact hS
    (u := localTopShuffle R X Y ≫ TopCat.alexanderWhitney X Y (ModuleCat.of R R) (ModuleCat.of R R))
    (v := 𝟙 _) ?_ ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((_root_.Homotopy.ofEq (localTopShuffle_alexanderWhitney R X Y)).trans
      (localShuffleAlexanderWhitneyHomotopy (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y)
        (ModuleCat.of R R) (ModuleCat.of R R))) fun i j ↦ ?_
  · have haw :
        TopCat.alexanderWhitney X Y (ModuleCat.of R R) (ModuleCat.of R R) ≫
          ((TopPair.ofSubset A).singularChainComplexπ (ModuleCat.of R R) ⊗ₘ
            𝟙 ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R))) =
        (TopPair.ofSubset (CartesianMonoidalCategory.fst X Y ⁻¹' A)).singularChainComplexπ
            (ModuleCat.of R R ⊗ ModuleCat.of R R) ≫ awRel R X Y A := by
      have h := (singularChainComplexPi_awRel R X Y A).symm
      rw [← tensorHom_id] at h
      exact h
    exact (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) haw).trans <|
      (singularChainComplexPi_whiskerRight_localTopShuffleRel_assoc R X Y A
        (awRel R X Y A)).symm
  · refine ⟨(localShuffleAlexanderWhitneyHomotopy (TopCat.toSSet.obj (TopPair.ofSubset A).snd)
      (TopCat.toSSet.obj Y) (ModuleCat.of R R) (ModuleCat.of R R)).hom i j, ?_⟩
    have hnat := localShuffleAlexanderWhitneyHomotopy_hom_naturality
      (TopCat.toSSet.map (TopPair.ofSubset A).map) (𝟙 (TopCat.toSSet.obj Y))
      (ModuleCat.of R R) (ModuleCat.of R R) i j
    rw [show SSet.chainComplexMap (𝟙 (TopCat.toSSet.obj Y)) (ModuleCat.of R R) = 𝟙 _ from
      CategoryTheory.Functor.map_id ((SSet.chainComplexFunctor _).obj _) _] at hnat
    change S.f.f i ≫ (0 + (localShuffleAlexanderWhitneyHomotopy _ _ _ _).hom i j) =
      (localShuffleAlexanderWhitneyHomotopy _ _ _ _).hom i j ≫ S.f.f j
    rw [zero_add]
    exact hnat

/-- On homology, `localTopShuffleRel` agrees with `TopCat.shuffleRel` in every degree. -/
theorem homologyMap_localTopShuffleRel_eq_shuffleRel (R : Type u) [CommRing R]
    (X Y : TopCat.{u}) (A : Set X) (n : ℕ) :
    HomologicalComplex.homologyMap (localTopShuffleRel R X Y A) n =
      HomologicalComplex.homologyMap
        (TopCat.shuffleRel X Y A (ModuleCat.of R R) (ModuleCat.of R R)) n := by
  have h1 : HomologicalComplex.homologyMap (localTopShuffleRel R X Y A) n ≫
      HomologicalComplex.homologyMap (awRel R X Y A) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_id]
    exact (homotopyLocalTopShuffleRelCompAwRel R X Y A).homologyMap_eq n
  have h2 : HomologicalComplex.homologyMap
        (TopCat.shuffleRel X Y A (ModuleCat.of R R) (ModuleCat.of R R)) n ≫
      HomologicalComplex.homologyMap (awRel R X Y A) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp]
    exact homologyMap_shuffleRel_comp_awRel R X Y A n
  have : IsIso (HomologicalComplex.homologyMap
      (TopCat.shuffleRel X Y A (ModuleCat.of R R) (ModuleCat.of R R)) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance
  have : IsIso (HomologicalComplex.homologyMap
        (TopCat.shuffleRel X Y A (ModuleCat.of R R) (ModuleCat.of R R)) n ≫
      HomologicalComplex.homologyMap (awRel R X Y A) n) := by
    rw [h2]
    infer_instance
  have : IsIso (HomologicalComplex.homologyMap (awRel R X Y A) n) :=
    IsIso.of_isIso_comp_left
      (HomologicalComplex.homologyMap
        (TopCat.shuffleRel X Y A (ModuleCat.of R R) (ModuleCat.of R R)) n)
      (HomologicalComplex.homologyMap (awRel R X Y A) n)
  rw [← cancel_mono (HomologicalComplex.homologyMap (awRel R X Y A) n), h1, h2]

end RelAW

/-! ### Section 3: Right-tensor connecting morphisms and cross-product isomorphisms -/

section ProductCross

/-- **Right-tensor connecting morphism formula**: if `S : 0 → K₁ → K₂ → K₃ → 0` is a short exact
sequence of chain complexes of `R`-modules and `S ⊗ L` is short exact, then the connecting
morphism of `S ⊗ L` sends `a × b` to `(δ a) × b` with sign `+1`. -/
theorem homologyCross_comp_delta_right {R : Type u} [CommRing R]
    {S : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ)}
    (L : ChainComplex (ModuleCat.{u} R) ℕ)
    (hS : S.ShortExact) (hSL : (HomologicalComplex.tensorRightShortComplex L S).ShortExact)
    {p p' : ℕ} (hp : (ComplexShape.down ℕ).Rel p p') (q n n' : ℕ)
    (h : p + q = n) (h' : p' + q = n') :
    HomologicalComplex.homologyCross S.X₃ L p q n h ≫
        hSL.δ n n' (by
          simp at hp ⊢
          omega) =
      (hS.δ p p' hp ▷ L.homology q) ≫ HomologicalComplex.homologyCross S.X₁ L p' q n' h' := by
  have hp₁ := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS p
  have hp₂ := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS p'
  have : Epi (S.g.f p) := hp₁.epi_g
  have := hp₂.mono_f
  have : Mono (S.f.f ((ComplexShape.down ℕ).next p')) :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS _).mono_f
  let a₃ := pullback.snd (S.g.f p) (S.X₃.iCycles p)
  let a₂ := pullback.fst (S.g.f p) (S.X₃.iCycles p)
  have h₂ : a₂ ≫ S.g.f p = a₃ ≫ S.X₃.iCycles p := pullback.condition
  let a₁ := hp₂.exact.lift (a₂ ≫ S.X₂.d p p') (by
    simp only [Category.assoc]
    dsimp
    rw [← S.g.comm, reassoc_of% h₂, iCycles_d, comp_zero])
  have h₁ : a₁ ≫ S.f.f p' = a₂ ≫ S.X₂.d p p' := hp₂.exact.lift_f _ _
  have ha₁ : a₁ ≫ S.X₁.d p' ((ComplexShape.down ℕ).next p') = 0 := by
    rw [← cancel_mono (S.f.f ((ComplexShape.down ℕ).next p')), Category.assoc, ← S.f.comm,
      reassoc_of% h₁]
    simp
  have hδS : a₃ ≫ S.X₃.homologyπ p ≫ hS.δ p p' hp =
      S.X₁.liftCycles a₁ ((ComplexShape.down ℕ).next p') rfl ha₁ ≫ S.X₁.homologyπ p' := by
    have e₃ : S.X₃.liftCycles (a₃ ≫ S.X₃.iCycles p) p' ((ComplexShape.down ℕ).next_eq' hp)
        (by simp) = a₃ := by
      simp [← cancel_mono (S.X₃.iCycles p)]
    have := hS.δ_eq p p' hp (a₃ ≫ S.X₃.iCycles p) (by simp) a₂ h₂ a₁ h₁ _ rfl
    rwa [e₃] at this
  have hn : (ComplexShape.down ℕ).Rel n n' := by
    simp at hp ⊢
    omega
  have hx₂ : ((a₂ ⊗ₘ L.iCycles q) ≫ ιTensorObj S.X₂ L p q n h) ≫
        (HomologicalComplex.tensorHom S.g (𝟙 L)).f n =
      ((a₃ ▷ L.cycles q) ≫ cyclesCross S.X₃ L p q n h) ≫
        (HomologicalComplex.tensorObj S.X₃ L).iCycles n := by
    simp [tensorHom_comp_whiskerRight_assoc, whiskerRight_comp_tensorHom_assoc, h₂]
  have hx₁ : ((a₁ ⊗ₘ L.iCycles q) ≫ ιTensorObj S.X₁ L p' q n' h') ≫
        (HomologicalComplex.tensorHom S.f (𝟙 L)).f n' =
      ((a₂ ⊗ₘ L.iCycles q) ≫ ιTensorObj S.X₂ L p q n h) ≫
        (HomologicalComplex.tensorObj S.X₂ L).d n n' := by
    have hd₂ :
        (S.X₂.X p ◁ L.iCycles q) ≫
          mapBifunctor.d₂ S.X₂ L (curriedTensor _) (ComplexShape.down ℕ) p q n' = 0 := by
      by_cases hq : (ComplexShape.down ℕ).Rel q ((ComplexShape.down ℕ).next q)
      · simp [mapBifunctor.d₂_eq' _ _ _ _ _ hq, ← whiskerLeft_comp_assoc]
      · simp [mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ hq]
    rw [Category.assoc, mapBifunctor.d_eq, Preadditive.comp_add, Category.assoc, Category.assoc,
      mapBifunctor.ι_D₁, mapBifunctor.ι_D₂, mapBifunctor.d₁_eq _ _ _ _ hp _ _ h']
    have hd₂' : (a₂ ⊗ₘ L.iCycles q) ≫
        mapBifunctor.d₂ S.X₂ L (curriedTensor _) (ComplexShape.down ℕ) p q n' = 0 := by
      rw [tensorHom_def, Category.assoc, hd₂, comp_zero]
    rw [hd₂', add_zero, HomologicalComplex.ι_tensorHom, HomologicalComplex.id_f]
    simp only [ComplexShape.ε₁_def, one_smul]
    dsimp [curriedTensor]
    rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, h₁,
      tensorHom_comp_whiskerRight]
    rfl
  have hδ := hSL.δ_eq n n' hn
    (((a₃ ▷ L.cycles q) ≫ cyclesCross S.X₃ L p q n h) ≫
      (HomologicalComplex.tensorObj S.X₃ L).iCycles n)
    (by simp only [Category.assoc, iCycles_d, comp_zero])
    ((a₂ ⊗ₘ L.iCycles q) ≫ ιTensorObj S.X₂ L p q n h) hx₂
    ((a₁ ⊗ₘ L.iCycles q) ≫ ιTensorObj S.X₁ L p' q n' h') hx₁ _ rfl
  have e₃ : ∀ hx, (HomologicalComplex.tensorObj S.X₃ L).liftCycles
      (((a₃ ▷ L.cycles q) ≫ cyclesCross S.X₃ L p q n h) ≫
        (HomologicalComplex.tensorObj S.X₃ L).iCycles n) n'
        ((ComplexShape.down ℕ).next_eq' hn) hx =
      (a₃ ▷ L.cycles q) ≫ cyclesCross S.X₃ L p q n h := fun _ ↦ by
    simp [← cancel_mono ((HomologicalComplex.tensorObj S.X₃ L).iCycles n)]
  have e₁ : ∀ hx, (HomologicalComplex.tensorObj S.X₁ L).liftCycles
      ((a₁ ⊗ₘ L.iCycles q) ≫ ιTensorObj S.X₁ L p' q n' h')
        ((ComplexShape.down ℕ).next n') rfl hx =
        (S.X₁.liftCycles a₁ ((ComplexShape.down ℕ).next p') rfl ha₁ ▷ L.cycles q) ≫
          cyclesCross S.X₁ L p' q n' h' := fun _ ↦ by
    simp [← cancel_mono ((HomologicalComplex.tensorObj S.X₁ L).iCycles n'),
      whiskerRight_comp_tensorHom_assoc]
  rw [e₃, e₁] at hδ
  have : Epi (a₃ ▷ L.cycles q) := by
    rw [ModuleCat.epi_iff_surjective]
    exact LinearMap.rTensor_surjective (L.cycles q)
      ((ModuleCat.epi_iff_surjective a₃).1 inferInstance)
  refine homology_tensor_homology_hom_ext S.X₃ L p q ?_
  rw [← cancel_epi (a₃ ▷ L.cycles q)]
  have hl : (a₃ ▷ L.cycles q) ≫ (S.X₃.homologyπ p ⊗ₘ L.homologyπ q) ≫
      homologyCross S.X₃ L p q n h ≫ hSL.δ n n' hn =
      ((S.X₁.liftCycles a₁ ((ComplexShape.down ℕ).next p') rfl ha₁ ▷ L.cycles q) ≫
        cyclesCross S.X₁ L p' q n' h') ≫
        (HomologicalComplex.tensorObj S.X₁ L).homologyπ n' := by
    rw [homologyπ_tensorHom_homologyCross_assoc, ← Category.assoc]
    exact hδ
  have hr : (a₃ ▷ L.cycles q) ≫ (S.X₃.homologyπ p ⊗ₘ L.homologyπ q) ≫
      (hS.δ p p' hp ▷ L.homology q) =
      (S.X₁.liftCycles a₁ ((ComplexShape.down ℕ).next p') rfl ha₁ ▷ L.cycles q) ≫
        (S.X₁.homologyπ p' ⊗ₘ L.homologyπ q) := by
    rw [whiskerRight_comp_tensorHom_assoc, tensorHom_comp_whiskerRight, Category.assoc, hδS,
      whiskerRight_comp_tensorHom]
  rw [hl, reassoc_of% hr, homologyπ_tensorHom_homologyCross, Category.assoc]

/-- **Pair connecting morphism on a relative cross product**: `δ (a × b) = (δ a) × b` for a pair
`(X, B)`, a space `Y`, and coefficient modules `R` and `S`. -/
theorem singularHomologyCrossRel_comp_delta (R : Type u) [CommRing R]
    (X Y : TopCat.{u}) (B : Set X) (S : ModuleCat.{u} R) {p p' : ℕ} (hp : p' + 1 = p)
    (q n n' : ℕ) (h : p + q = n) (h' : p' + q = n') :
    TopCat.singularHomologyCrossRel X Y B (ModuleCat.of R R) S p q n h ≫
        (TopPair.ofSubset (CartesianMonoidalCategory.fst X Y ⁻¹' B)).singularHomologyδ
          (ModuleCat.of R R ⊗ S) n n' (by omega) =
      ((TopPair.ofSubset B).singularHomologyδ (ModuleCat.of R R) p p' hp ▷
          ((singularHomologyFunctor (ModuleCat.{u} R) q).obj S).obj Y) ≫
        TopCat.singularHomologyCross (TopPair.ofSubset B).snd Y
          (ModuleCat.of R R) S p' q n' h' ≫
        SSet.homologyMap (TopCat.toSSet.map (TopCat.prodPreimageFstIso X Y B).hom)
          (ModuleCat.of R R ⊗ S) n' := by
  have hnat := HomologicalComplex.HomologySequence.δ_naturality
    (TopCat.shuffleShortComplexMap X Y B (ModuleCat.of R R) S)
    (TopCat.shortExact_tensorRightShortComplex_singularChainComplexShortComplex X Y B
      (ModuleCat.of R R) S)
    ((TopPair.ofSubset
        (CartesianMonoidalCategory.fst X Y ⁻¹' B)).shortExact_singularChainComplexShortComplex
      (ModuleCat.of R R ⊗ S))
    n n' (by
      simp
      omega)
  rw [TopCat.shuffleShortComplexMap_τ₃] at hnat
  have hcross := homologyCross_comp_delta_right (R := R)
    (S := (TopPair.ofSubset B).singularChainComplexShortComplex (ModuleCat.of R R))
    ((TopCat.toSSet.obj Y).chainComplex S)
    ((TopPair.ofSubset B).shortExact_singularChainComplexShortComplex (ModuleCat.of R R))
    (TopCat.shortExact_tensorRightShortComplex_singularChainComplexShortComplex X Y B
      (ModuleCat.of R R) S)
    hp q n n' h h'
  refine (congrArg (· ≫ _) (TopCat.singularHomologyCrossRel_def X Y B
    (ModuleCat.of R R) S p q n h)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) hnat.symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) hcross).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  rw [TopCat.shuffleShortComplexMap_τ₁]
  erw [HomologicalComplex.homologyMap_comp, ← Category.assoc, TopCat.singularHomologyCross_def]
  rfl

/-- **Single-degree relative Künneth isomorphism.** If a topological pair `(X, A)` has relative
singular homology concentrated in degree `p` and isomorphic to `R` (via `e : H_p(X, A; R) ≅ R`),
then for every space `Y`, coefficient module `S`, and `q : ℕ`, taking the relative cross product
with `e.inv` induces an isomorphism `H_q(Y; S) ≅ H_{p+q}(X × Y, fst⁻¹(A); R ⊗ S)`. -/
def singularHomologyCrossRelIsoOfSingleDegree (R : Type u) [CommRing R]
    (X Y : TopCat.{u}) (A : Set X) (S : ModuleCat.{u} R) (p q n : ℕ) (h : p + q = n)
    (hzero : ∀ a, a ≠ p → IsZero ((TopPair.ofSubset A).singularHomology (ModuleCat.of R R) a))
    (e : (TopPair.ofSubset A).singularHomology (ModuleCat.of R R) p ≅ ModuleCat.of R R) :
    ((singularHomologyFunctor (ModuleCat.{u} R) q).obj S).obj Y ≅
      (TopPair.ofSubset (CartesianMonoidalCategory.fst X Y ⁻¹' A)).singularHomology
        (ModuleCat.of R R ⊗ S) n := by
  let K := (TopPair.ofSubset A).singularChainComplex (ModuleCat.of R R)
  let L := (TopCat.toSSet.obj Y).chainComplex S
  have hprojX : ∀ k, Module.Projective R (K.X k) := fun k ↦ by
    have : Projective (((TopPair.toSSetPair.obj (TopPair.ofSubset A)).right.chainComplex
        (ModuleCat.of R R)).X k) := by
      dsimp [SSet.chainComplex, SSet.chainComplexFunctor, sigmaConst]
      infer_instance
    have : Projective (K.X k) :=
      SSetPair.projective_chainComplex_X (ModuleCat.of R R) _ k
    exact ModuleCat.projective_of_module_projective (K.X k)
  have hprojH : ∀ k, Module.Projective R (K.homology k) := fun k ↦ by
    by_cases hk : k = p
    · subst hk
      exact Module.Projective.of_equiv e.symm.toLinearEquiv
    · have : Subsingleton (K.homology k) := ModuleCat.isZero_iff_subsingleton.1 (hzero k hk)
      exact Module.Projective.of_equiv (LinearEquiv.ofSubsingleton PUnit.{u + 1} (K.homology k))
  have : ∀ k, Module.Projective R (K.X k) := hprojX
  have : ∀ k, Module.Projective R (K.homology k) := hprojH
  have : IsIso (TopCat.singularHomologyKunnethRel X Y A (ModuleCat.of R R) S n) :=
    (TopCat.isIso_singularHomologyKunnethRel_iff X Y A
      (ModuleCat.of R R) S n).2
      (HomologicalComplex.isIso_homologyKunneth_of_projective K L n)
  let ιpq := GradedObject.Monoidal.ιTensorObj
    (fun a ↦ (TopPair.ofSubset A).singularHomology (ModuleCat.of R R) a)
    (fun b ↦ ((singularHomologyFunctor (ModuleCat.{u} R) b).obj S).obj Y)
    p q n h
  have : IsIso ιpq :=
    GradedObject.Monoidal.isIso_ιTensorObj_of_isZero_left _ _ hzero q n h
  exact (λ_ _).symm ≪≫
    whiskerRightIso e.symm _ ≪≫
    asIso ιpq ≪≫
    asIso (TopCat.singularHomologyKunnethRel X Y A (ModuleCat.of R R) S n)

@[simp]
theorem singularHomologyCrossRelIsoOfSingleDegree_hom (R : Type u) [CommRing R]
    (X Y : TopCat.{u}) (A : Set X) (S : ModuleCat.{u} R) (p q n : ℕ) (h : p + q = n)
    (hzero : ∀ a, a ≠ p → IsZero ((TopPair.ofSubset A).singularHomology (ModuleCat.of R R) a))
    (e : (TopPair.ofSubset A).singularHomology (ModuleCat.of R R) p ≅ ModuleCat.of R R) :
    (singularHomologyCrossRelIsoOfSingleDegree R X Y A S p q n h hzero e).hom =
      (λ_ _).inv ≫ (e.inv ▷ _) ≫
        TopCat.singularHomologyCrossRel X Y A (ModuleCat.of R R) S p q n h := by
  simp [singularHomologyCrossRelIsoOfSingleDegree]

end ProductCross

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
