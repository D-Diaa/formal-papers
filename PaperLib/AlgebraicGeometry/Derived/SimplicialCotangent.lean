module

public import PaperLib.AlgebraicGeometry.Derived.AugmentedKaehler
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.RingTheory.Extension.Cotangent.Basic

import PaperLib.RingTheory.Syntomic.Cotangent
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# The Quillen–Illusie Simplicial Cotangent Complex and Degree-Zero Homology

Building on `PaperLib.AlgebraicGeometry.Derived.AugmentedKaehler`, this module specializes the
augmented slice Kähler differential complex to the comonadic polynomial simplicial resolution
`P_•(B) = (CommAlgCat.polynomialSimplicialResolution R).obj B`, establishing termwise freeness and
projectivity, Dold–Kan homology comparison, functorial base change, degree-zero homology
identification with `Ω[B⁄R]`, and characteristic-`2` separation witnesses

1. **The Quillen–Illusie simplicial cotangent complex, freeness, Dold–Kan, and base change**
   (`CommAlgCat.simplicialCotangentModule`, `CommAlgCat.simplicialCotangentComplex`,
   `CommAlgCat.normalizedSimplicialCotangentComplex`, `CommAlgCat.quillenCotangentHomology`,
   `CommAlgCat.simplicialCotangentTermBasis`, `CommAlgCat.simplicialCotangentTermEquivFinsupp`,
   `CommAlgCat.quillenCotangentToNormalizedHomologyEquiv`,
   `CommAlgCat.simplicialCotangentBaseChange`, `CommAlgCat.quillenCotangentHomologyMap`):
   constructs `𝕃^Δ_{B/R}` and `𝕃^N_{B/R}`, proves every `n`-th term is `Module.Free` and
   `Module.Projective` over `B` on the `n`-th polynomial stage, packages
   `H_k(𝕃^Δ_{B/R}) ≃ₗ[B] H_k(𝕃^N_{B/R})`, and proves identity and composition functoriality along
   `R`-algebra morphisms `g : B ⟶ B'`.
2. **Degree-zero homology `H₀(𝕃^Δ_{B/R}) ≃ₗ[B] Ω[B⁄R]` and characteristic-`2` witnesses**
   (`CommAlgCat.simplicialCotangentAugmentationZero`,
   `CommAlgCat.exact_simplicialCotangent_d_one_zero_augmentationZero`,
   `CommAlgCat.quillenCotangentHomologyZeroEquiv`,
   `CommAlgCat.normalizedQuillenCotangentHomologyZeroEquiv`,
   `CommAlgCat.quillenCotangentHomologyZeroEquiv_naturality`,
   `CommAlgCat.quillenCotangentHomologyZeroPolynomialEquiv`,
   `CommAlgCat.quillenCotangentHomologyZeroZModTwoQuotXSqEquiv`,
   `CommAlgCat.zmodTwoQuotientXSq_cotangent_witnesses`):
   proves exactness of `(𝕃^Δ_{B/R})₁ → (𝕃^Δ_{B/R})₀ → Ω[B⁄R] → 0`, deduces natural `B`-linear
   isomorphisms `H₀(𝕃^Δ_{B/R}) ≃ₗ[B] Ω[B⁄R]` and `H₀(𝕃^N_{B/R}) ≃ₗ[B] Ω[B⁄R]`, and establishes
   vanishing on `R/R`, free rank-one nontriviality on `R[T]/R`, and simultaneous rank-one
   nontriviality of `H₀(𝕃^Δ_{B/𝔽₂}) ≃ₗ[B] B` and `H₁(L_{B/𝔽₂}) ≃ₗ[B] B` on `B = 𝔽₂[T]/(T²)`.

## Main declarations

* `CommAlgCat.polynomialOverResolution`, `CommAlgCat.simplicialCotangentModule`,
  `CommAlgCat.simplicialCotangentComplex`, `CommAlgCat.normalizedSimplicialCotangentComplex`,
  `CommAlgCat.quillenCotangentHomology`
* `CommAlgCat.simplicialCotangentTermBasis`, `CommAlgCat.simplicialCotangentTermEquivFinsupp`,
  `CommAlgCat.quillenCotangentToNormalizedHomologyEquiv`
* `CommAlgCat.simplicialCotangentBaseChange`, `CommAlgCat.simplicialCotangentBaseChange_id`,
  `CommAlgCat.simplicialCotangentBaseChange_comp`, `CommAlgCat.quillenCotangentHomologyMap`
* `CommAlgCat.simplicialCotangentAugmentationZero`,
  `CommAlgCat.exact_simplicialCotangent_d_one_zero_augmentationZero`,
  `CommAlgCat.quillenCotangentHomologyZeroEquiv`,
  `CommAlgCat.normalizedQuillenCotangentHomologyZeroEquiv`,
  `CommAlgCat.quillenCotangentHomologyZeroEquiv_naturality`
* `CommAlgCat.quillenCotangentHomologyZeroPolynomialEquiv`,
  `CommAlgCat.quillenCotangentHomologyZeroZModTwoQuotXSqEquiv`,
  `CommAlgCat.zmodTwoQuotientXSq_cotangent_witnesses`
-/

public section

open CategoryTheory Opposite Simplicial AlgebraicTopology MvPolynomial TensorProduct
  KaehlerDifferential
open scoped ChangeOfRings

namespace CommAlgCat

universe u v

/-! ### 1. The Quillen–Illusie simplicial cotangent complex, freeness, Dold–Kan, and base change -/

section SimplicialCotangent

attribute [local instance] overLeftAlgebra

variable (R : Type u) [CommRing R]

/-- The canonical polynomial simplicial resolution `P_•(B)` viewed in `Over B`. -/
@[expose] noncomputable def polynomialOverResolution (B : CommAlgCat.{max u v} R) :
    SimplicialObject (Over B) :=
  simplicialToOver ((polynomialSimplicialResolution R).obj B)
    ((polynomialComonad R).simplicialResolutionAugmentation B)

/-- Unfolding lemma for `CommAlgCat.polynomialOverResolution`. -/
theorem polynomialOverResolution_def (B : CommAlgCat.{max u v} R) :
    polynomialOverResolution R B = simplicialToOver ((polynomialSimplicialResolution R).obj B)
      ((polynomialComonad R).simplicialResolutionAugmentation B) := rfl

/-- The simplicial `B`-module `B ⊗_{P_•(B)} Ω^1_{P_•(B)/R}` underlying `𝕃^Δ_{B/R}`. -/
@[expose] noncomputable def simplicialCotangentModule (B : CommAlgCat.{max u v} R) :
    SimplicialObject (ModuleCat.{max u v} B) :=
  augmentedSimplicialKaehler B (polynomialOverResolution R B)

/-- Unfolding lemma for `CommAlgCat.simplicialCotangentModule`. -/
theorem simplicialCotangentModule_def (B : CommAlgCat.{max u v} R) :
    simplicialCotangentModule R B = augmentedSimplicialKaehler B (polynomialOverResolution R B) :=
  rfl

/-- The **unnormalized simplicial cotangent complex** `𝕃^Δ_{B/R}` of `B` over `R`. -/
@[expose] noncomputable def simplicialCotangentComplex (B : CommAlgCat.{max u v} R) :
    ChainComplex (ModuleCat.{max u v} B) ℕ :=
  augmentedKaehlerComplex B (polynomialOverResolution R B)

/-- Unfolding lemma for `CommAlgCat.simplicialCotangentComplex`. -/
theorem simplicialCotangentComplex_def (B : CommAlgCat.{max u v} R) :
    simplicialCotangentComplex R B =
      (alternatingFaceMapComplex (ModuleCat.{max u v} B)).obj (simplicialCotangentModule R B) := rfl

/-- The **normalized simplicial cotangent complex** `𝕃^N_{B/R}` of `B` over `R`. -/
@[expose] noncomputable def normalizedSimplicialCotangentComplex (B : CommAlgCat.{max u v} R) :
    ChainComplex (ModuleCat.{max u v} B) ℕ :=
  normalizedAugmentedKaehlerComplex B (polynomialOverResolution R B)

/-- Unfolding lemma for `CommAlgCat.normalizedSimplicialCotangentComplex`. -/
theorem normalizedSimplicialCotangentComplex_def (B : CommAlgCat.{max u v} R) :
    normalizedSimplicialCotangentComplex R B =
      (normalizedMooreComplex (ModuleCat.{max u v} B)).obj (simplicialCotangentModule R B) := rfl

/-- The `k`-th **Quillen cotangent homology** `H_k(𝕃^Δ_{B/R})` of `B` over `R`. -/
@[expose] noncomputable def quillenCotangentHomology (B : CommAlgCat.{max u v} R) (k : ℕ) :
    ModuleCat.{max u v} B := (simplicialCotangentComplex R B).homology k

/-- Unfolding lemma for `CommAlgCat.quillenCotangentHomology`. -/
theorem quillenCotangentHomology_def (B : CommAlgCat.{max u v} R) (k : ℕ) :
    quillenCotangentHomology R B k = (simplicialCotangentComplex R B).homology k := rfl

/-- Canonical `B`-basis `{1 ⊗ d X_s}` of `(𝕃^Δ_{B/R})_n` indexed by the `n`-th polynomial stage. -/
@[expose] noncomputable def simplicialCotangentTermBasis (B : CommAlgCat.{max u v} R) (n : ℕ) :
    Module.Basis (((polynomialComonad R).resolutionStage n).obj B) B
      ((simplicialCotangentComplex R B).X n) := by
  let S := ((polynomialComonad R).resolutionStage n).obj B
  let _ : Algebra (MvPolynomial S R) B :=
    overLeftAlgebra ((polynomialOverResolution R B).obj (op ⦋n⦌))
  exact Module.Basis.baseChange B (KaehlerDifferential.mvPolynomialBasis R S)

/-- Evaluation of the basis `simplicialCotangentTermBasis R B n` on a basis index `s`. -/
@[simp, grind =] theorem simplicialCotangentTermBasis_apply (B : CommAlgCat.{max u v} R) (n : ℕ)
    (s : ((polynomialComonad R).resolutionStage n).obj B) :
    simplicialCotangentTermBasis R B n s =
      overKaehlerGen ((polynomialOverResolution R B).obj (op ⦋n⦌)) 1 (MvPolynomial.X s) := by
  let S := ((polynomialComonad R).resolutionStage n).obj B
  let _ : Algebra (MvPolynomial S R) B :=
    overLeftAlgebra ((polynomialOverResolution R B).obj (op ⦋n⦌))
  exact (Module.Basis.baseChange_apply B (KaehlerDifferential.mvPolynomialBasis R S) s).trans
    (congrArg ((1 : B) ⊗ₜ[MvPolynomial S R] ·) (KaehlerDifferential.mvPolynomialBasis_apply R S s))

/-- Canonical `B`-linear isomorphism identifying `(𝕃^Δ_{B/R})_n` with the free `B`-module
`(((polynomialComonad R).resolutionStage n).obj B →₀ B)`. -/
@[expose] noncomputable def simplicialCotangentTermEquivFinsupp
    (B : CommAlgCat.{max u v} R) (n : ℕ) :
    ((simplicialCotangentComplex R B).X n) ≃ₗ[B]
      ((((polynomialComonad R).resolutionStage n).obj B) →₀ B) :=
  (simplicialCotangentTermBasis R B n).repr

/-- Evaluation of `simplicialCotangentTermEquivFinsupp R B n` on a basis generator `b ⊗ d X_s`. -/
@[simp, grind =] theorem simplicialCotangentTermEquivFinsupp_gen_X
    (B : CommAlgCat.{max u v} R) (n : ℕ) (b : B)
    (s : ((polynomialComonad R).resolutionStage n).obj B) :
    simplicialCotangentTermEquivFinsupp R B n
      (overKaehlerGen ((polynomialOverResolution R B).obj (op ⦋n⦌)) b (MvPolynomial.X s)) =
      Finsupp.single s b := by
  have hsmul : (overKaehlerGen ((polynomialOverResolution R B).obj (op ⦋n⦌)) b
      (MvPolynomial.X s) : (simplicialCotangentComplex R B).X n) =
      b • simplicialCotangentTermBasis R B n s := by
    rw [simplicialCotangentTermBasis_apply]
    change (b ⊗ₜ[((polynomialOverResolution R B).obj (op ⦋n⦌)).left] _ :
      B ⊗[((polynomialOverResolution R B).obj (op ⦋n⦌)).left] _) =
      b • ((1 : B) ⊗ₜ[((polynomialOverResolution R B).obj (op ⦋n⦌)).left] _)
    rw [smul_tmul', smul_eq_mul, mul_one]
  rw [hsmul, LinearEquiv.map_smul, simplicialCotangentTermEquivFinsupp,
    Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Evaluation of `(simplicialCotangentTermEquivFinsupp R B n).symm` on `Finsupp.single s b`. -/
@[simp, grind =] theorem simplicialCotangentTermEquivFinsupp_symm_single
    (B : CommAlgCat.{max u v} R) (n : ℕ)
    (s : ((polynomialComonad R).resolutionStage n).obj B) (b : B) :
    (simplicialCotangentTermEquivFinsupp R B n).symm (Finsupp.single s b) =
      overKaehlerGen ((polynomialOverResolution R B).obj (op ⦋n⦌)) b (MvPolynomial.X s) := by
  apply (simplicialCotangentTermEquivFinsupp R B n).injective
  rw [LinearEquiv.apply_symm_apply, simplicialCotangentTermEquivFinsupp_gen_X]

/-- Every term `(𝕃^Δ_{B/R})_n` of the simplicial cotangent complex is a free `B`-module. -/
instance instFreeSimplicialCotangentTerm (B : CommAlgCat.{max u v} R) (n : ℕ) :
    Module.Free B ((simplicialCotangentComplex R B).X n) :=
  Module.Free.of_basis (simplicialCotangentTermBasis R B n)

/-- Every term `(𝕃^Δ_{B/R})_n` of the simplicial cotangent complex is a projective `B`-module. -/
instance instProjectiveSimplicialCotangentTerm (B : CommAlgCat.{max u v} R) (n : ℕ) :
    Module.Projective B ((simplicialCotangentComplex R B).X n) :=
  Module.Projective.of_basis (simplicialCotangentTermBasis R B n)

/-- Canonical `B`-linear isomorphism `H_k(𝕃^Δ_{B/R}) ≃ₗ[B] H_k(𝕃^N_{B/R})` from Dold–Kan. -/
@[expose] noncomputable def quillenCotangentToNormalizedHomologyEquiv
    (B : CommAlgCat.{max u v} R) (k : ℕ) :
    quillenCotangentHomology R B k ≃ₗ[B] ((normalizedSimplicialCotangentComplex R B).homology k) :=
  SimplicialObject.toNormalizedMooreComplexHomology (simplicialCotangentModule R B) k

/-- Unfolding lemma for `CommAlgCat.quillenCotangentToNormalizedHomologyEquiv`. -/
theorem quillenCotangentToNormalizedHomologyEquiv_def (B : CommAlgCat.{max u v} R) (k : ℕ) :
    quillenCotangentToNormalizedHomologyEquiv R B k =
      SimplicialObject.toNormalizedMooreComplexHomology (simplicialCotangentModule R B) k := rfl

variable {R}

/-- Morphism `(Over.map g) (P_•(B)) ⟶ P_•(B')` of augmented polynomial simplicial resolutions. -/
@[expose] noncomputable def polynomialOverResolutionMap {B B' : CommAlgCat.{max u v} R}
    (g : B ⟶ B') :
    polynomialOverResolution R B ⋙ Over.map g ⟶ polynomialOverResolution R B' where
  app m := Over.homMk (((polynomialSimplicialResolution R).map g).app m)
    (congr_app ((polynomialComonad R).simplicialResolution_map_comp_augmentation g) m)
  naturality _ _ φ :=
    Over.OverMorphism.ext (((polynomialSimplicialResolution R).map g).naturality φ)

/-- Underlying morphism in `CommAlgCat R` of `(polynomialOverResolutionMap g).app m`. -/
@[simp, grind =] lemma polynomialOverResolutionMap_app_left {B B' : CommAlgCat.{max u v} R}
    (g : B ⟶ B') (m : SimplexCategoryᵒᵖ) :
    ((polynomialOverResolutionMap g).app m).left =
      ((polynomialSimplicialResolution R).map g).app m := rfl

/-- Simplicial `B`-module morphism into `restrictScalars g` induced by `g : B ⟶ B'`. -/
@[expose] noncomputable def simplicialCotangentModuleRestrict {B B' : CommAlgCat.{max u v} R}
    (g : B ⟶ B') :
    simplicialCotangentModule R B ⟶
      ((SimplicialObject.whiskering _ _).obj (ModuleCat.restrictScalars g.hom.toRingHom)).obj
        (simplicialCotangentModule R B') :=
  Functor.whiskerLeft (polynomialOverResolution R B) (overKaehlerRestrictNatTrans g) ≫
    Functor.whiskerRight (polynomialOverResolutionMap g)
      (overKaehlerFunctor B' ⋙ ModuleCat.restrictScalars g.hom.toRingHom)

/-- Simplicial `B'`-module base-change morphism induced by `g : B ⟶ B'`. -/
@[expose] noncomputable def simplicialCotangentModuleBaseChange {B B' : CommAlgCat.{max u v} R}
    (g : B ⟶ B') :
    ((SimplicialObject.whiskering _ _).obj (ModuleCat.extendScalars g.hom.toRingHom)).obj
      (simplicialCotangentModule R B) ⟶ simplicialCotangentModule R B' :=
  Functor.whiskerLeft (polynomialOverResolution R B) (overKaehlerExtendScalarsNatTrans g) ≫
    Functor.whiskerRight (polynomialOverResolutionMap g) (overKaehlerFunctor B')

/-- Functorial base-change chain map `B' ⊗_B 𝕃^Δ_{B/R} ⟶ 𝕃^Δ_{B'/R}` along `g : B ⟶ B'`. -/
@[expose] noncomputable def simplicialCotangentBaseChange {B B' : CommAlgCat.{max u v} R}
    (g : B ⟶ B') :
    ((ModuleCat.extendScalars g.hom.toRingHom).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (simplicialCotangentComplex R B) ⟶ simplicialCotangentComplex R B' :=
  ((alternatingFaceMapComplexCompMapHomologicalComplexIso
    (ModuleCat.extendScalars g.hom.toRingHom)).hom.app (simplicialCotangentModule R B)) ≫
    (alternatingFaceMapComplex (ModuleCat.{max u v} B')).map
      (simplicialCotangentModuleBaseChange g)

/-- Underlying chain map `𝕃^Δ_{B/R} ⟶ restrictScalars g (𝕃^Δ_{B'/R})` adjoint to base change. -/
@[expose] noncomputable def simplicialCotangentRestrictMap {B B' : CommAlgCat.{max u v} R}
    (g : B ⟶ B') :
    simplicialCotangentComplex R B ⟶
      ((ModuleCat.restrictScalars g.hom.toRingHom).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (simplicialCotangentComplex R B') :=
  (alternatingFaceMapComplex (ModuleCat.{max u v} B)).map (simplicialCotangentModuleRestrict g) ≫
    (alternatingFaceMapComplexCompMapHomologicalComplexIso
      (ModuleCat.restrictScalars g.hom.toRingHom)).inv.app (simplicialCotangentModule R B')

/-- Adjunction mate formula relating `simplicialCotangentRestrictMap` and base change. -/
theorem simplicialCotangentRestrictMap_f_eq_homEquiv {B B' : CommAlgCat.{max u v} R}
    (g : B ⟶ B') (n : ℕ) :
    (simplicialCotangentRestrictMap g).f n =
      ((ModuleCat.extendRestrictScalarsAdj g.hom.toRingHom).homEquiv _ _)
        ((simplicialCotangentBaseChange g).f n) := by
  let U := (polynomialOverResolution R B).obj (op ⦋n⦌)
  let adj := ModuleCat.extendRestrictScalarsAdj g.hom.toRingHom
  have h1 : (simplicialCotangentBaseChange g).f n =
      overKaehlerExtendScalarsApp g U ≫
        overKaehlerMap ((polynomialOverResolutionMap g).app (op ⦋n⦌)) := Category.id_comp _
  have h2 : (simplicialCotangentRestrictMap g).f n =
      overKaehlerRestrictApp g U ≫
        (ModuleCat.restrictScalars g.hom.toRingHom).map
          (overKaehlerMap ((polynomialOverResolutionMap g).app (op ⦋n⦌))) := Category.comp_id _
  rw [h1, h2]
  have hnat := Adjunction.homEquiv_naturality_right adj
    (overKaehlerExtendScalarsApp g U)
    (overKaehlerMap ((polynomialOverResolutionMap g).app (op ⦋n⦌)))
  have hsymm := homEquiv_overKaehlerExtendScalarsApp g U
  exact (congrArg (· ≫ (ModuleCat.restrictScalars g.hom.toRingHom).map
    (overKaehlerMap ((polynomialOverResolutionMap g).app (op ⦋n⦌)))) hsymm.symm).trans hnat.symm

/-- Evaluation of `(simplicialCotangentRestrictMap g).f n` on pure differential generators. -/
theorem simplicialCotangentRestrictMap_f_gen {B B' : CommAlgCat.{max u v} R}
    (g : B ⟶ B') (n : ℕ) (b : B) (p : ((polynomialOverResolution R B).obj (op ⦋n⦌)).left) :
    (((simplicialCotangentRestrictMap g).f n).hom.toAddHom.toFun
      (overKaehlerGen ((polynomialOverResolution R B).obj (op ⦋n⦌)) b p) :
        (simplicialCotangentComplex R B').X n) =
      overKaehlerGen ((polynomialOverResolution R B').obj (op ⦋n⦌)) (g b)
        (((polynomialOverResolutionMap g).app (op ⦋n⦌)).left p) := by
  let U := (polynomialOverResolution R B).obj (op ⦋n⦌)
  have h2 : (simplicialCotangentRestrictMap g).f n =
      overKaehlerRestrictApp g U ≫
        (ModuleCat.restrictScalars g.hom.toRingHom).map
          (overKaehlerMap ((polynomialOverResolutionMap g).app (op ⦋n⦌))) := Category.comp_id _
  have hcomp := congrArg (fun ψ ↦ (ψ.hom.toAddHom.toFun (overKaehlerGen U b p) :
      (simplicialCotangentComplex R B').X n)) h2
  refine hcomp.trans ?_
  exact (congrArg (overKaehlerMap ((polynomialOverResolutionMap g).app (op ⦋n⦌))).hom
    (overKaehlerRestrictApp_gen g U b p)).trans
    (overKaehlerMap_gen ((polynomialOverResolutionMap g).app (op ⦋n⦌)) (g b) p)

/-- **Identity functoriality of `𝕃^Δ_{B/R}`**: base change along `𝟙 B` equals `extendScalarsId`. -/
theorem simplicialCotangentBaseChange_id (B : CommAlgCat.{max u v} R) :
    simplicialCotangentBaseChange (𝟙 B) =
      (NatTrans.mapHomologicalComplex (ModuleCat.extendScalarsId B).hom
        (ComplexShape.down ℕ)).app (simplicialCotangentComplex R B) := by
  apply HomologicalComplex.hom_ext; intro n
  let φid : B →+* B := (Hom.hom (𝟙 B)).toRingHom
  let adj := ModuleCat.extendRestrictScalarsAdj φid
  apply (adj.homEquiv ((simplicialCotangentComplex R B).X n)
    ((simplicialCotangentComplex R B).X n)).injective
  have hL := (simplicialCotangentRestrictMap_f_eq_homEquiv (𝟙 B) n).symm
  have hR : (adj.homEquiv ((simplicialCotangentComplex R B).X n)
      ((simplicialCotangentComplex R B).X n))
      (((NatTrans.mapHomologicalComplex (ModuleCat.extendScalarsId B).hom
        (ComplexShape.down ℕ)).app (simplicialCotangentComplex R B)).f n) =
      (ModuleCat.restrictScalarsId B).inv.app ((simplicialCotangentComplex R B).X n) :=
    ModuleCat.homEquiv_extendScalarsId ((simplicialCotangentComplex R B).X n)
  refine hL.trans (Eq.trans ?_ hR.symm)
  apply overKaehlerObj_hom_ext
  intro b p
  have h := simplicialCotangentRestrictMap_f_gen (𝟙 B) n b p
  have hid : ((polynomialOverResolutionMap (𝟙 B)).app (op ⦋n⦌)).left p = p := by
    have heq : ((polynomialSimplicialResolution R).map (𝟙 B)).app (op ⦋n⦌) = 𝟙 _ := by
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
    exact congrArg (fun ψ ↦ ψ p) heq
  rw [hid] at h; exact h

private lemma unit_comp_restrict_extend_apply.{w} {B₀ B₁ B₂ : Type w}
    [CommRing B₀] [CommRing B₁] [CommRing B₂] (φg : B₀ →+* B₁) (φg' : B₁ →+* B₂)
    (M₀ : ModuleCat.{w} B₀) (M₁ : ModuleCat.{w} B₁) (M₂ : ModuleCat.{w} B₂)
    (ψ₁ : (ModuleCat.extendScalars φg).obj M₀ ⟶ M₁)
    (ψ₂ : (ModuleCat.extendScalars φg').obj M₁ ⟶ M₂) (u₀ : M₀) :
    ((((ModuleCat.extendRestrictScalarsAdj φg).unit.app M₀ ≫
      (ModuleCat.restrictScalars φg).map
        ((ModuleCat.extendRestrictScalarsAdj φg').unit.app
          ((ModuleCat.extendScalars φg).obj M₀)) ≫
      (ModuleCat.restrictScalarsComp φg φg').inv.app _) ≫
      (ModuleCat.restrictScalars (φg'.comp φg)).map
        ((ModuleCat.extendScalars φg').map ψ₁ ≫ ψ₂)).hom u₀ : M₂) =
      ψ₂.hom ((1 : B₂) ⊗ₜ[B₁, φg'] (ψ₁.hom ((1 : B₁) ⊗ₜ[B₀, φg] u₀))) :=
  rfl

/-- **Composition functoriality of `𝕃^Δ_{B/R}`** along `g : B ⟶ B'` and `g' : B' ⟶ B''`. -/
theorem simplicialCotangentBaseChange_comp {B B' B'' : CommAlgCat.{max u v} R}
    (g : B ⟶ B') (g' : B' ⟶ B'') :
    simplicialCotangentBaseChange (g ≫ g') =
      (NatTrans.mapHomologicalComplex
        (ModuleCat.extendScalarsComp g.hom.toRingHom g'.hom.toRingHom).hom
        (ComplexShape.down ℕ)).app (simplicialCotangentComplex R B) ≫
      ((ModuleCat.extendScalars g'.hom.toRingHom).mapHomologicalComplex
        (ComplexShape.down ℕ)).map (simplicialCotangentBaseChange g) ≫
      simplicialCotangentBaseChange g' := by
  apply HomologicalComplex.hom_ext; intro n
  let φg := g.hom.toRingHom
  let φg' := g'.hom.toRingHom
  let adjg := ModuleCat.extendRestrictScalarsAdj φg
  let adjg' := ModuleCat.extendRestrictScalarsAdj φg'
  let adjgg' := ModuleCat.extendRestrictScalarsAdj (Hom.hom (g ≫ g')).toRingHom
  apply (adjgg'.homEquiv ((simplicialCotangentComplex R B).X n)
    ((simplicialCotangentComplex R B'').X n)).injective
  have hL₀ := (simplicialCotangentRestrictMap_f_eq_homEquiv (g ≫ g') n).symm
  have hR₀ : (adjgg'.homEquiv ((simplicialCotangentComplex R B).X n)
      ((simplicialCotangentComplex R B'').X n))
      ((((NatTrans.mapHomologicalComplex (ModuleCat.extendScalarsComp φg φg').hom
        (ComplexShape.down ℕ)).app (simplicialCotangentComplex R B)) ≫
        ((ModuleCat.extendScalars φg').mapHomologicalComplex (ComplexShape.down ℕ)).map
          (simplicialCotangentBaseChange g) ≫
        simplicialCotangentBaseChange g').f n) =
      (adjg.unit.app ((simplicialCotangentComplex R B).X n) ≫
        (ModuleCat.restrictScalars φg).map
          (adjg'.unit.app
            ((ModuleCat.extendScalars φg).obj ((simplicialCotangentComplex R B).X n))) ≫
        (ModuleCat.restrictScalarsComp φg φg').inv.app _) ≫
      (ModuleCat.restrictScalars (φg'.comp φg)).map
        ((ModuleCat.extendScalars φg').map ((simplicialCotangentBaseChange g).f n) ≫
          (simplicialCotangentBaseChange g').f n) :=
    (Adjunction.homEquiv_naturality_right adjgg'
      ((ModuleCat.extendScalarsComp φg φg').hom.app ((simplicialCotangentComplex R B).X n))
      ((ModuleCat.extendScalars φg').map ((simplicialCotangentBaseChange g).f n) ≫
        (simplicialCotangentBaseChange g').f n)).trans <|
      congrArg (· ≫ _) (ModuleCat.homEquiv_extendScalarsComp φg φg'
        ((simplicialCotangentComplex R B).X n))
  refine hL₀.trans (Eq.trans ?_ hR₀.symm)
  apply overKaehlerObj_hom_ext
  intro b p
  have hL := simplicialCotangentRestrictMap_f_gen (g ≫ g') n b p
  have hfun : ((polynomialOverResolutionMap (g ≫ g')).app (op ⦋n⦌)).left p =
      ((polynomialOverResolutionMap g').app (op ⦋n⦌)).left
        (((polynomialOverResolutionMap g).app (op ⦋n⦌)).left p) := by
    have heq : ((polynomialSimplicialResolution R).map (g ≫ g')).app (op ⦋n⦌) =
        ((polynomialSimplicialResolution R).map g).app (op ⦋n⦌) ≫
          ((polynomialSimplicialResolution R).map g').app (op ⦋n⦌) := by
      rw [CategoryTheory.Functor.map_comp, NatTrans.comp_app]
    exact congrArg (fun ψ ↦ ψ p) heq
  rw [hfun] at hL
  let u₀ := overKaehlerGen ((polynomialOverResolution R B).obj (op ⦋n⦌)) b p
  let u₁ : (simplicialCotangentComplex R B').X n :=
    ((simplicialCotangentRestrictMap g).f n).hom.toAddHom.toFun u₀
  have hu₁ : u₁ = overKaehlerGen ((polynomialOverResolution R B').obj (op ⦋n⦌)) (g b)
      (((polynomialOverResolutionMap g).app (op ⦋n⦌)).left p) :=
    simplicialCotangentRestrictMap_f_gen g n b p
  have h1 := unit_comp_restrict_extend_apply φg φg'
    ((simplicialCotangentComplex R B).X n) ((simplicialCotangentComplex R B').X n)
    ((simplicialCotangentComplex R B'').X n)
    ((simplicialCotangentBaseChange g).f n) ((simplicialCotangentBaseChange g').f n) u₀
  have h2 : (((simplicialCotangentBaseChange g).f n).hom ((1 : B') ⊗ₜ[B, φg] u₀) :
      (simplicialCotangentComplex R B').X n) = u₁ :=
    congrArg (fun ψ ↦ ψ.hom.toAddHom.toFun u₀)
      (simplicialCotangentRestrictMap_f_eq_homEquiv g n).symm
  have h3 : (((simplicialCotangentBaseChange g').f n).hom ((1 : B'') ⊗ₜ[B', φg'] u₁) :
      (simplicialCotangentComplex R B'').X n) =
      (((simplicialCotangentRestrictMap g').f n).hom.toAddHom.toFun u₁ :
        (simplicialCotangentComplex R B'').X n) :=
    congrArg (fun ψ ↦ ψ.hom.toAddHom.toFun u₁)
      (simplicialCotangentRestrictMap_f_eq_homEquiv g' n).symm
  have hR : (((((adjg.unit.app ((simplicialCotangentComplex R B).X n) ≫
      (ModuleCat.restrictScalars φg).map
        (adjg'.unit.app
          ((ModuleCat.extendScalars φg).obj ((simplicialCotangentComplex R B).X n))) ≫
      (ModuleCat.restrictScalarsComp φg φg').inv.app _) ≫
      (ModuleCat.restrictScalars (φg'.comp φg)).map
        ((ModuleCat.extendScalars φg').map ((simplicialCotangentBaseChange g).f n) ≫
          (simplicialCotangentBaseChange g').f n)).hom) u₀ :
      (simplicialCotangentComplex R B'').X n)) =
      overKaehlerGen ((polynomialOverResolution R B'').obj (op ⦋n⦌)) (g' (g b))
        (((polynomialOverResolutionMap g').app (op ⦋n⦌)).left
          (((polynomialOverResolutionMap g).app (op ⦋n⦌)).left p)) := by
    rw [h1, h2, h3, hu₁]
    exact simplicialCotangentRestrictMap_f_gen g' n (g b)
      (((polynomialOverResolutionMap g).app (op ⦋n⦌)).left p)
  exact hL.trans hR.symm

/-- Induced morphism `H_k(𝕃^Δ_{B/R}) ⟶ restrictScalars g (H_k(𝕃^Δ_{B'/R}))` on Quillen cotangent
homology along `g : B ⟶ B'`. -/
@[expose] noncomputable def quillenCotangentHomologyMap {B B' : CommAlgCat.{max u v} R}
    (g : B ⟶ B') (k : ℕ) :
    quillenCotangentHomology R B k ⟶
      (ModuleCat.restrictScalars g.hom.toRingHom).obj (quillenCotangentHomology R B' k) :=
  HomologicalComplex.homologyMap (simplicialCotangentRestrictMap g) k ≫
    (((simplicialCotangentComplex R B').sc k).mapHomologyIso
      (ModuleCat.restrictScalars g.hom.toRingHom)).hom

end SimplicialCotangent

/-! ### 2. Degree-zero homology `H₀(𝕃^Δ_{B/R}) ≃ₗ[B] Ω[B⁄R]` and cotangent witnesses -/

section DegreeZeroHomology

attribute [local instance] overLeftAlgebra

variable (R : Type u) [CommRing R] (B : CommAlgCat.{max u v} R)

/-- Canonical degree-zero augmentation map `π₀ : (𝕃^Δ_{B/R})_0 = B ⊗_{R[B]} Ω[R[B]⁄R] →ₗ[B] Ω[B⁄R]`
sending `b ⊗ d_{R[B]/R}(f)` to `b • d_{B/R}(aeval id f)`. -/
@[expose] noncomputable def simplicialCotangentAugmentationZero :
    ((simplicialCotangentComplex R B).X 0) →ₗ[B] Ω[B⁄R] :=
  have : IsScalarTower R (((polynomialOverResolution R B).obj (op ⦋0⦌)).left) B :=
    IsScalarTower.of_algHom (((polynomialOverResolution R B).obj (op ⦋0⦌)).hom).hom
  (ModuleCat.ofHom (Y := ModuleCat.of B Ω[B⁄R])
    (KaehlerDifferential.mapBaseChange R (((polynomialOverResolution R B).obj (op ⦋0⦌)).left) B) :
      ((simplicialCotangentComplex R B).X 0) ⟶ ModuleCat.of B Ω[B⁄R]).hom

/-- Unfolding lemma for `CommAlgCat.simplicialCotangentAugmentationZero`. -/
theorem simplicialCotangentAugmentationZero_def :
    simplicialCotangentAugmentationZero R B =
      have : IsScalarTower R (((polynomialOverResolution R B).obj (op ⦋0⦌)).left) B :=
        IsScalarTower.of_algHom (((polynomialOverResolution R B).obj (op ⦋0⦌)).hom).hom
      (ModuleCat.ofHom (Y := ModuleCat.of B Ω[B⁄R])
        (KaehlerDifferential.mapBaseChange R
          (((polynomialOverResolution R B).obj (op ⦋0⦌)).left) B) :
          ((simplicialCotangentComplex R B).X 0) ⟶ ModuleCat.of B Ω[B⁄R]).hom := rfl

private lemma polynomialOverResolution_zero_hom_apply (f : MvPolynomial B R) :
    (((polynomialOverResolution R B).obj (op ⦋0⦌)).hom.hom : MvPolynomial B R →ₐ[R] B) f =
      MvPolynomial.aeval (id : B → B) f := by
  have hhom : ((polynomialOverResolution R B).obj (op ⦋0⦌)).hom = (polynomialComonad R).ε.app B :=
    (polynomialComonad R).simplicialResolutionAugmentation_app_op_mk B 0 |>.trans
      ((polynomialComonad R).resolutionAugmentationNatTrans_one_app B)
  exact DFunLike.congr_fun ((congrArg Hom.hom hhom).trans (polynomialComonad_ε_app_hom R B)) f

/-- Evaluation of `simplicialCotangentAugmentationZero R B` on pure differential generators. -/
@[simp, grind =] theorem simplicialCotangentAugmentationZero_gen (b : B)
    (f : ((polynomialOverResolution R B).obj (op ⦋0⦌)).left) :
    simplicialCotangentAugmentationZero R B
      (overKaehlerGen ((polynomialOverResolution R B).obj (op ⦋0⦌)) b f) =
      b • D R B (MvPolynomial.aeval (id : B → B) f) := by
  let U₀ : Over B := (polynomialOverResolution R B).obj (op ⦋0⦌)
  have : IsScalarTower R U₀.left B := IsScalarTower.of_algHom U₀.hom.hom
  have h := (KaehlerDifferential.mapBaseChange_tmul R U₀.left B b (D R U₀.left f)).trans
    (congrArg (b • ·) (KaehlerDifferential.map_D R R U₀.left B f))
  exact h.trans (congrArg (fun x ↦ b • D R B x) (polynomialOverResolution_zero_hom_apply R B f))

/-- Surjectivity of the degree-zero augmentation `π₀ : (𝕃^Δ_{B/R})_0 →ₗ[B] Ω[B⁄R]`. -/
theorem surjective_simplicialCotangentAugmentationZero :
    Function.Surjective (simplicialCotangentAugmentationZero R B) := by
  let U₀ : Over B := (polynomialOverResolution R B).obj (op ⦋0⦌)
  have : IsScalarTower R U₀.left B := IsScalarTower.of_algHom U₀.hom.hom
  have hsurj := KaehlerDifferential.mapBaseChange_surjective R U₀.left B fun b ↦
    ⟨MvPolynomial.X b, (polynomialOverResolution_zero_hom_apply R B (MvPolynomial.X b)).trans
      (MvPolynomial.aeval_X (id : B → B) b)⟩
  intro ω
  obtain ⟨z, hz⟩ := hsurj ω
  exact ⟨(z : (simplicialCotangentComplex R B).X 0), hz⟩

/-- Formula for the degree-`1` boundary `∂₁ : (𝕃^Δ_{B/R})_1 → (𝕃^Δ_{B/R})_0` on pure generators. -/
theorem simplicialCotangent_d_one_zero_gen (b : B)
    (p : ((polynomialOverResolution R B).obj (op ⦋1⦌)).left) :
    ((simplicialCotangentComplex R B).d 1 0).hom
      (overKaehlerGen ((polynomialOverResolution R B).obj (op ⦋1⦌)) b p) =
      overKaehlerGen ((polynomialOverResolution R B).obj (op ⦋0⦌)) b
        (MvPolynomial.aeval (id : MvPolynomial B R → MvPolynomial B R) p) -
      overKaehlerGen ((polynomialOverResolution R B).obj (op ⦋0⦌)) b
        (MvPolynomial.rename (R := R) (MvPolynomial.aeval (id : B → B)) p) := by
  let U₁ : Over B := (polynomialOverResolution R B).obj (op ⦋1⦌)
  let U₀ : Over B := (polynomialOverResolution R B).obj (op ⦋0⦌)
  let x₁ : (simplicialCotangentModule R B) _⦋0 + 1⦌ := overKaehlerGen U₁ b p
  have hd := SimplicialObject.alternatingFaceMapComplex_d_apply
    (simplicialCotangentModule R B) (n := 0) x₁
  rw [Fin.sum_univ_two] at hd
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    ← sub_eq_add_neg] at hd
  have hδ0 : ((simplicialCotangentModule R B).δ (0 : Fin 2)).hom x₁ =
      overKaehlerGen U₀ b (MvPolynomial.aeval (id : MvPolynomial B R → MvPolynomial B R) p) :=
    (overKaehlerMap_gen ((polynomialOverResolution R B).δ (0 : Fin 2)) b p).trans
      (congrArg (fun φ : U₁.left →ₐ[R] U₀.left ↦ overKaehlerGen U₀ b (φ p))
        (polynomialSimplicialResolution_δ_zero_hom R B))
  have hδ1 : ((simplicialCotangentModule R B).δ (1 : Fin 2)).hom x₁ =
      overKaehlerGen U₀ b (MvPolynomial.rename (R := R) (MvPolynomial.aeval (id : B → B)) p) :=
    (overKaehlerMap_gen ((polynomialOverResolution R B).δ (1 : Fin 2)) b p).trans
      (congrArg (fun φ : U₁.left →ₐ[R] U₀.left ↦ overKaehlerGen U₀ b (φ p))
        (polynomialSimplicialResolution_δ_one_hom R B))
  exact hd.trans (congrArg₂ (· - ·) hδ0 hδ1)

/-- The composite `π₀ ∘ ∂₁ : (𝕃^Δ_{B/R})_1 →ₗ[B] Ω[B⁄R]` vanishes identically. -/
@[simp] theorem simplicialCotangentAugmentationZero_comp_d_one_zero :
    (simplicialCotangentAugmentationZero R B).comp ((simplicialCotangentComplex R B).d 1 0).hom =
      0 := by
  have h : (((simplicialCotangentComplex R B).d 1 0) ≫
      ModuleCat.ofHom (Y := ModuleCat.of B Ω[B⁄R]) (simplicialCotangentAugmentationZero R B)) =
      0 := overKaehlerObj_hom_ext fun b p ↦ by
      let p₀ : MvPolynomial (MvPolynomial B R) R := p
      let u₀a : ((polynomialOverResolution R B).obj (op ⦋0⦌)).left :=
        MvPolynomial.aeval (id : MvPolynomial B R → MvPolynomial B R) p₀
      let u₀b : ((polynomialOverResolution R B).obj (op ⦋0⦌)).left :=
        MvPolynomial.rename (R := R) (MvPolynomial.aeval (id : B → B)) p₀
      have hd := congrArg (simplicialCotangentAugmentationZero R B)
        (simplicialCotangent_d_one_zero_gen R B b p₀)
      have hsub := (simplicialCotangentAugmentationZero R B).map_sub
        (overKaehlerGen ((polynomialOverResolution R B).obj (op ⦋0⦌)) b u₀a)
        (overKaehlerGen ((polynomialOverResolution R B).obj (op ⦋0⦌)) b u₀b)
      have ha := simplicialCotangentAugmentationZero_gen R B b u₀a
      have hb := simplicialCotangentAugmentationZero_gen R B b u₀b
      have heq := DFunLike.congr_fun
        (MvPolynomial.aeval_id_comp_rename_aeval_id (R := R) (S := B)) p₀
      dsimp only [AlgHom.comp_apply] at heq
      have hab : b • D R B (MvPolynomial.aeval (id : B → B) u₀a) -
          b • D R B (MvPolynomial.aeval (id : B → B) u₀b) = 0 := by
        dsimp only [u₀a, u₀b]; rw [heq, sub_self]
      exact hd.trans (hsub.trans ((congrArg₂ (· - ·) ha hb).trans hab))
  exact congrArg ModuleCat.Hom.hom h

/-- Exactness at degree `0`: `LinearMap.range ∂₁ = LinearMap.ker π₀`. -/
theorem range_simplicialCotangent_d_one_zero :
    LinearMap.range ((simplicialCotangentComplex R B).d 1 0).hom =
      LinearMap.ker (simplicialCotangentAugmentationZero R B) := by
  let U₁ : Over B := (polynomialOverResolution R B).obj (op ⦋1⦌)
  let U₀ : Over B := (polynomialOverResolution R B).obj (op ⦋0⦌)
  have : IsScalarTower R U₀.left B := IsScalarTower.of_algHom U₀.hom.hom
  have hsurj : Function.Surjective (algebraMap U₀.left B) := fun b ↦
    ⟨MvPolynomial.X b, (polynomialOverResolution_zero_hom_apply R B (MvPolynomial.X b)).trans
      (MvPolynomial.aeval_X (id : B → B) b)⟩
  apply le_antisymm
    (LinearMap.range_le_ker_iff.mpr (simplicialCotangentAugmentationZero_comp_d_one_zero R B))
  intro z hz
  let z₀ : B ⊗[U₀.left] Ω[U₀.left⁄R] := z
  have hz' : z₀ ∈ (LinearMap.ker
      (KaehlerDifferential.mapBaseChange R U₀.left B)).restrictScalars U₀.left := hz
  rw [← KaehlerDifferential.range_kerCotangentToTensor R U₀.left B hsurj] at hz'
  obtain ⟨c, hcz⟩ := hz'
  obtain ⟨⟨f, hf⟩, rfl⟩ := Ideal.toCotangent_surjective (RingHom.ker (algebraMap U₀.left B)) c
  rw [KaehlerDifferential.kerCotangentToTensor_toCotangent] at hcz
  let f₀ : MvPolynomial B R := f
  have hf0 : MvPolynomial.aeval (id : B → B) f₀ = 0 :=
    (polynomialOverResolution_zero_hom_apply R B f₀).symm.trans (RingHom.mem_ker.mp hf)
  let pf : MvPolynomial (MvPolynomial B R) R :=
    MvPolynomial.X f₀ - MvPolynomial.X (0 : MvPolynomial B R)
  refine ⟨overKaehlerGen U₁ 1 pf, ?_⟩
  have hbd := simplicialCotangent_d_one_zero_gen R B 1 pf
  have hd0 : MvPolynomial.aeval (id : MvPolynomial B R → MvPolynomial B R) pf = f₀ := by
    change MvPolynomial.aeval id (MvPolynomial.X f₀ - MvPolynomial.X 0) = f₀
    rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; exact sub_zero f₀
  have hd1 : MvPolynomial.rename (R := R) (MvPolynomial.aeval (id : B → B)) pf =
      (0 : MvPolynomial B R) := by
    change MvPolynomial.rename (MvPolynomial.aeval id) (MvPolynomial.X f₀ - MvPolynomial.X 0) = 0
    rw [map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X, hf0, map_zero, sub_self]
  have hzero : overKaehlerGen U₀ 1 (0 : MvPolynomial B R) = 0 := by
    have h0 : ((1 : B) ⊗ₜ[U₀.left] D R U₀.left (0 : U₀.left) : B ⊗[U₀.left] Ω[U₀.left⁄R]) = 0 := by
      rw [map_zero, tmul_zero]
    exact h0
  rw [hd0, hd1, hzero, sub_zero] at hbd
  exact hbd.trans hcz

/-- Exactness `Function.Exact ∂₁ π₀` of `(𝕃^Δ_{B/R})_1 → (𝕃^Δ_{B/R})_0 → Ω[B⁄R]`. -/
theorem exact_simplicialCotangent_d_one_zero_augmentationZero :
    Function.Exact ((simplicialCotangentComplex R B).d 1 0).hom
      (simplicialCotangentAugmentationZero R B) :=
  LinearMap.exact_iff.mpr (range_simplicialCotangent_d_one_zero R B).symm

/-- Canonical `B`-linear isomorphism `H₀(𝕃^Δ_{B/R}) ≃ₗ[B] Ω[B⁄R]`. -/
noncomputable def quillenCotangentHomologyZeroEquiv :
    quillenCotangentHomology R B 0 ≃ₗ[B] Ω[B⁄R] := by
  let K := simplicialCotangentComplex R B
  let π₀ := ModuleCat.ofHom (simplicialCotangentAugmentationZero R B)
  have hd : K.d 1 0 ≫ π₀ = 0 :=
    ModuleCat.hom_ext (simplicialCotangentAugmentationZero_comp_d_one_zero R B)
  have : Epi π₀ :=
    (ModuleCat.epi_iff_surjective _).mpr (surjective_simplicialCotangentAugmentationZero R B)
  have hsc : (ShortComplex.mk (K.d 1 0) π₀ hd).Exact :=
    ModuleCat.shortComplex_exact _ (exact_simplicialCotangent_d_one_zero_augmentationZero R B)
  have : IsIso (K.descOpcycles π₀ 1 (by simp) hd) :=
    (ChainComplex.isIso_descOpcycles_iff K π₀ hd).mpr ⟨hsc, inferInstance⟩
  exact (asIso (K.homologyι 0 ≫ K.descOpcycles π₀ 1 (by simp) hd)).toLinearEquiv

/-- Evaluation of `quillenCotangentHomologyZeroEquiv R B` on homology classes of `0`-cycles. -/
@[simp, grind =] theorem quillenCotangentHomologyZeroEquiv_homologyπ
    (z : (simplicialCotangentComplex R B).cycles 0) :
    quillenCotangentHomologyZeroEquiv R B
      ((simplicialCotangentComplex R B).homologyπ 0 z) =
      simplicialCotangentAugmentationZero R B
        ((simplicialCotangentComplex R B).iCycles 0 z) := by
  let K := simplicialCotangentComplex R B
  let π₀ := ModuleCat.ofHom (simplicialCotangentAugmentationZero R B)
  have hd : K.d 1 0 ≫ π₀ = 0 :=
    ModuleCat.hom_ext (simplicialCotangentAugmentationZero_comp_d_one_zero R B)
  change ((K.homologyπ 0 ≫ K.homologyι 0) ≫ K.descOpcycles π₀ 1 (by simp) hd) z = _
  rw [HomologicalComplex.homology_π_ι, Category.assoc, HomologicalComplex.p_descOpcycles]; rfl

/-- Canonical `B`-linear isomorphism `H₀(𝕃^N_{B/R}) ≃ₗ[B] Ω[B⁄R]` on the normalized complex. -/
@[expose] noncomputable def normalizedQuillenCotangentHomologyZeroEquiv :
    ((normalizedSimplicialCotangentComplex R B).homology 0) ≃ₗ[B] Ω[B⁄R] :=
  (quillenCotangentToNormalizedHomologyEquiv R B 0).symm ≪≫ₗ
    quillenCotangentHomologyZeroEquiv R B

/-- Evaluation formula for `normalizedQuillenCotangentHomologyZeroEquiv R B`. -/
@[simp, grind =] theorem normalizedQuillenCotangentHomologyZeroEquiv_apply
    (x : (normalizedSimplicialCotangentComplex R B).homology 0) :
    normalizedQuillenCotangentHomologyZeroEquiv R B x =
      quillenCotangentHomologyZeroEquiv R B
        ((quillenCotangentToNormalizedHomologyEquiv R B 0).symm x) := rfl

/-- Inverse evaluation formula for `(normalizedQuillenCotangentHomologyZeroEquiv R B).symm`. -/
@[simp, grind =] theorem normalizedQuillenCotangentHomologyZeroEquiv_symm_apply (ω : Ω[B⁄R]) :
    (normalizedQuillenCotangentHomologyZeroEquiv R B).symm ω =
      quillenCotangentToNormalizedHomologyEquiv R B 0
        ((quillenCotangentHomologyZeroEquiv R B).symm ω) := rfl

variable {R B}

/-- **Naturality of `H₀(𝕃^Δ_{B/R}) ≃ₗ[B] Ω[B⁄R]`** along any `R`-algebra morphism `g : B ⟶ B'`. -/
theorem quillenCotangentHomologyZeroEquiv_naturality {B' : CommAlgCat.{max u v} R} (g : B ⟶ B')
    (x : quillenCotangentHomology R B 0) :
    let _ : Algebra B B' := g.hom.toRingHom.toAlgebra
    have : IsScalarTower R B B' := IsScalarTower.of_algHom g.hom
    quillenCotangentHomologyZeroEquiv R B'
      (show quillenCotangentHomology R B' 0 from quillenCotangentHomologyMap g 0 x) =
      KaehlerDifferential.map R R B B' (quillenCotangentHomologyZeroEquiv R B x) := by
  let _ : Algebra B B' := g.hom.toRingHom.toAlgebra
  have : IsScalarTower R B B' := IsScalarTower.of_algHom g.hom
  let K := simplicialCotangentComplex R B
  let K' := simplicialCotangentComplex R B'
  let F := ModuleCat.restrictScalars.{max u v} g.hom.toRingHom
  let S' := K'.sc 0
  let f := simplicialCotangentRestrictMap g
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 0)).mp inferInstance x
  have hcomp : K.homologyπ 0 ≫ quillenCotangentHomologyMap g 0 =
      HomologicalComplex.cyclesMap f 0 ≫ (S'.mapCyclesIso F).hom ≫ F.map (K'.homologyπ 0) :=
    (Category.assoc (K.homologyπ 0) (HomologicalComplex.homologyMap f 0) _).symm.trans <|
      (congrArg (· ≫ _) (HomologicalComplex.homologyπ_naturality f 0)).trans <|
      (Category.assoc _ _ _).trans <|
      congrArg (HomologicalComplex.cyclesMap f 0 ≫ ·)
        (ShortComplex.homologyπ_comp_mapHomologyIso_hom S' F)
  let c' : K'.cycles 0 := ((S'.mapCyclesIso F).hom) (HomologicalComplex.cyclesMap f 0 z)
  have hz : (show quillenCotangentHomology R B' 0 from
      quillenCotangentHomologyMap g 0 (K.homologyπ 0 z)) = K'.homologyπ 0 c' :=
    congrArg (fun φ ↦ φ z) hcomp
  let w' : K'.X 0 := (f.f 0).hom (K.iCycles 0 z)
  have h45 : K'.iCycles 0 c' = w' :=
    (congrArg (fun φ ↦ φ z) <|
      (Category.assoc (HomologicalComplex.cyclesMap f 0)
        (S'.mapCyclesIso F).hom (F.map S'.iCycles)).trans
        (congrArg (HomologicalComplex.cyclesMap f 0 ≫ ·)
          (ShortComplex.mapCyclesIso_hom_iCycles S' F))).trans
      (congrArg (fun φ ↦ φ z) (HomologicalComplex.cyclesMap_i f 0))
  have hLHS : quillenCotangentHomologyZeroEquiv R B'
      (show quillenCotangentHomology R B' 0 from
        quillenCotangentHomologyMap g 0 (K.homologyπ 0 z)) =
      simplicialCotangentAugmentationZero R B' w' :=
    (congrArg (quillenCotangentHomologyZeroEquiv R B') hz).trans <|
      (quillenCotangentHomologyZeroEquiv_homologyπ R B' c').trans <|
      congrArg (simplicialCotangentAugmentationZero R B') h45
  have hRHS := congrArg (KaehlerDifferential.map R R B B')
    (quillenCotangentHomologyZeroEquiv_homologyπ R B z)
  refine hLHS.trans (Eq.trans ?_ hRHS.symm)
  let M_target : ModuleCat.{max u v} B :=
    (ModuleCat.restrictScalars g.hom.toRingHom).obj (ModuleCat.of B' Ω[B'⁄R])
  let lhsMor : overKaehlerObj ((polynomialOverResolution R B).obj (op ⦋0⦌)) ⟶ M_target :=
    f.f 0 ≫ F.map (ModuleCat.ofHom (simplicialCotangentAugmentationZero R B'))
  let mapK_semilin : Ω[B⁄R] →ₛₗ[g.hom.toRingHom] Ω[B'⁄R] :=
    { toFun := KaehlerDifferential.map R R B B'
      map_add' := map_add _
      map_smul' b ω :=
        LinearMap.CompatibleSMul.map_smul (KaehlerDifferential.map R R B B') b ω }
  let rhsMor : overKaehlerObj ((polynomialOverResolution R B).obj (op ⦋0⦌)) ⟶ M_target :=
    ModuleCat.ofHom (simplicialCotangentAugmentationZero R B) ≫
      ModuleCat.semilinearMapAddEquiv g.hom.toRingHom
        (ModuleCat.of B Ω[B⁄R]) (ModuleCat.of B' Ω[B'⁄R]) mapK_semilin
  have heqMor : lhsMor = rhsMor := by
    apply overKaehlerObj_hom_ext
    intro b q
    let q₀ : MvPolynomial B R := q
    have hL' : (lhsMor.hom.toAddHom.toFun
        (overKaehlerGen ((polynomialOverResolution R B).obj (op ⦋0⦌)) b q₀) : Ω[B'⁄R]) =
        g b • D R B' (MvPolynomial.aeval (id : B' → B') (MvPolynomial.rename g q₀)) := by
      have h1 := congrArg (simplicialCotangentAugmentationZero R B')
        (simplicialCotangentRestrictMap_f_gen g 0 b q₀)
      exact h1.trans (simplicialCotangentAugmentationZero_gen R B' (g b) _)
    have hR' : (rhsMor.hom.toAddHom.toFun
        (overKaehlerGen ((polynomialOverResolution R B).obj (op ⦋0⦌)) b q₀) : Ω[B'⁄R]) =
        g b • D R B' (g (MvPolynomial.aeval (id : B → B) q₀)) := by
      have h1 := congrArg (KaehlerDifferential.map R R B B')
        (simplicialCotangentAugmentationZero_gen R B b q₀)
      refine h1.trans ?_
      rw [LinearMap.CompatibleSMul.map_smul (KaehlerDifferential.map R R B B') b,
        KaehlerDifferential.map_D]
      rfl
    have haeval : MvPolynomial.aeval (id : B' → B') (MvPolynomial.rename g q₀) =
        g (MvPolynomial.aeval (id : B → B) q₀) := by
      induction q₀ using MvPolynomial.induction_on with
      | C r => simp
      | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | mul_X p₁ c ih => simp [ih]
    rw [haeval] at hL'
    exact hL'.trans hR'.symm
  exact congrArg (fun ψ ↦ (ψ.hom (K.iCycles 0 z) : Ω[B'⁄R])) heqMor

end DegreeZeroHomology

/-! ### 3. Separation and non-vacuity witnesses -/

section Witnesses

/-- Over `B = R` (with `CommAlgCat.of R R`), `H₀(𝕃^Δ_{R/R}) = 0` is a subsingleton. -/
instance instSubsingletonQuillenCotangentHomologyZeroSelf (R : Type u) [CommRing R] :
    Subsingleton (quillenCotangentHomology R (CommAlgCat.of R R) 0) := by
  have : Subsingleton Ω[R⁄R] :=
    KaehlerDifferential.subsingleton_of_surjective R R Function.surjective_id
  exact (quillenCotangentHomologyZeroEquiv R (CommAlgCat.of R R)).toEquiv.subsingleton

/-- For the univariate polynomial algebra `B = Polynomial R`, `H₀(𝕃^Δ_{R[T]/R}) ≃ₗ[R[T]] R[T]` is
canonically free of rank `1`. -/
noncomputable def quillenCotangentHomologyZeroPolynomialEquiv (R : Type u) [CommRing R] :
    quillenCotangentHomology R (CommAlgCat.of R (Polynomial R)) 0 ≃ₗ[Polynomial R] Polynomial R :=
  quillenCotangentHomologyZeroEquiv R (CommAlgCat.of R (Polynomial R)) ≪≫ₗ
    KaehlerDifferential.polynomialEquiv R

/-- Over any nontrivial commutative ring `R`, `H₀(𝕃^Δ_{R[T]/R})` is nontrivial. -/
instance instNontrivialQuillenCotangentHomologyZeroPolynomial (R : Type u) [CommRing R]
    [Nontrivial R] :
    Nontrivial (quillenCotangentHomology R (CommAlgCat.of R (Polynomial R)) 0) :=
  (quillenCotangentHomologyZeroPolynomialEquiv R).toEquiv.nontrivial

end Witnesses

open Polynomial

/-- Explicit `B`-linear isomorphism `H₀(𝕃^Δ_{B/𝔽₂}) ≃ₗ[B] B` of rank `1` for
`B = (ZMod 2)[T] ⧸ (T²)`. -/
noncomputable def quillenCotangentHomologyZeroZModTwoQuotXSqEquiv :
    let B := Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial (ZMod 2))}
    quillenCotangentHomology (ZMod 2) (CommAlgCat.of (ZMod 2) B) 0 ≃ₗ[B] B :=
  let B := Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial (ZMod 2))}
  quillenCotangentHomologyZeroEquiv (ZMod 2) (CommAlgCat.of (ZMod 2) B) ≪≫ₗ
    Algebra.kaehlerDifferentialZModTwoQuotientXSqEquiv

/-- Over `ZMod 2`, `H₀(𝕃^Δ_{B/𝔽₂})` is nontrivial for `B = (ZMod 2)[T] ⧸ (T²)`. -/
scoped instance instNontrivialQuillenCotangentHomologyZeroZModTwoQuotXSq :
    let B := Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial (ZMod 2))}
    Nontrivial (quillenCotangentHomology (ZMod 2) (CommAlgCat.of (ZMod 2) B) 0) := by
  have := Algebra.nontrivial_zmod_two_quotient_X_sq
  exact quillenCotangentHomologyZeroZModTwoQuotXSqEquiv.toEquiv.nontrivial

/-- Combined characteristic-`2` cotangent witness on `B = (ZMod 2)[T] ⧸ (T²)`: both
`H₀(𝕃^Δ_{B/𝔽₂}) ≃ₗ[B] B` and `H₁(L_{B/𝔽₂}) ≃ₗ[B] B` are nontrivial of rank `1`. -/
theorem zmodTwoQuotientXSq_cotangent_witnesses :
    let B := Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial (ZMod 2))}
    Nontrivial B ∧
      Nonempty (quillenCotangentHomology (ZMod 2) (CommAlgCat.of (ZMod 2) B) 0 ≃ₗ[B] B) ∧
      Nonempty (Algebra.H1Cotangent (ZMod 2) B ≃ₗ[B] B) ∧
      Nontrivial (quillenCotangentHomology (ZMod 2) (CommAlgCat.of (ZMod 2) B) 0) ∧
      Nontrivial (Algebra.H1Cotangent (ZMod 2) B) :=
  ⟨Algebra.nontrivial_zmod_two_quotient_X_sq,
    ⟨quillenCotangentHomologyZeroZModTwoQuotXSqEquiv⟩,
    ⟨Algebra.h1CotangentZModTwoQuotientXSqEquiv⟩,
    instNontrivialQuillenCotangentHomologyZeroZModTwoQuotXSq,
    Algebra.nontrivial_h1Cotangent_zmod_two_quotient_X_sq⟩

end CommAlgCat
