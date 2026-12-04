module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.KnotTheory.Khovanov.EulerCharacteristic
public import TauCeti.KnotTheory.Khovanov.Mark
public import TauCeti.KnotTheory.Khovanov.Resolution.BaseChange

import Mathlib.Algebra.Field.ZMod

/-!
# Scalar Extension, Flat Base Change, and Field-Characteristic Invariance of Khovanov Cohomology

Scalar extension along any commutative ring homomorphism $f : R \to S$ commutes naturally with
forming the Khovanov cube of resolutions, its signed bracket totalization, and the normalized
Khovanov cochain complex across arbitrary universes. When $S$ is flat over $R$, scalar extension is
exact and induces an $S$-linear isomorphism $S \otimes_R \mathrm{Kh}^{i, j}(D; R) \cong
\mathrm{Kh}^{i, j}(D; S)$ in every bidegree $(i, j) \in \mathbb{Z}^2$. Consequently, Khovanov Betti
numbers over a field depend only on its characteristic and equal integral ranks in characteristic
zero, while $\chi_q \mathrm{Kh}(D; R) = \chi_q \mathrm{Kh}(D; \mathbb{Z})$ over every Noetherian
commutative ring satisfying rank-nullity.

## Main declarations

* `TauCeti.PDCode.resolutionCubeExtendScalarsIso`, `TauCeti.PDCode.khovanovBracketExtendScalarsIso`,
  `TauCeti.PDCode.khovanovBracketBaseChangeIso`: universe-polymorphic and same-universe scalar
  extension isomorphisms for resolution cubes and unnormalized Khovanov brackets, with `id`/`comp`
  coherence and marked $X$-action naturality.
* `TauCeti.OrientedPDCode.khovanovComplexExtendScalarsIso`,
  `TauCeti.OrientedPDCode.khovanovComplexBaseChangeIso`,
  `TauCeti.OrientedPDCode.khovanovComplexXBaseChangeEquiv`: universe-polymorphic and same-universe
  scalar extension isomorphisms for the normalized Khovanov cochain complex, with state-summand
  characterization, `id`/`comp` coherence, and marked $X$-action naturality.
* `TauCeti.OrientedPDCode.khovanovHomologyExtendScalarsUliftIso`,
  `TauCeti.OrientedPDCode.khovanovHomologyExtendScalarsEquiv`,
  `TauCeti.OrientedPDCode.khovanovHomologyExtendScalarsIso`,
  `TauCeti.OrientedPDCode.khovanovHomologyBaseChangeEquiv`: categorical and `S`-linear flat base
  change for Khovanov cohomology.
* `TauCeti.OrientedPDCode.finrank_khovanovHomology_eq_of_fieldHom`,
  `TauCeti.OrientedPDCode.finrank_khovanovHomology_charZero`,
  `TauCeti.OrientedPDCode.finrank_khovanovHomology_rat_eq_int`,
  `TauCeti.OrientedPDCode.finrank_khovanovHomology_charZero_eq_int`,
  `TauCeti.OrientedPDCode.finrank_khovanovHomology_charP`,
  `TauCeti.OrientedPDCode.khovanovEulerChar_eq_int`: field-characteristic invariance of Khovanov
  Betti numbers and integral universality of $\chi_q \mathrm{Kh}$.
-/

public section

noncomputable section

open CategoryTheory Limits Finset TensorProduct HomologicalComplex
open scoped ChangeOfRings

section HomologicalHelpers

universe u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{v₁} C] {D' : Type u₂} [Category.{v₂} D']
  [Preadditive C] [HasFiniteBiproducts C] [Preadditive D'] [HasFiniteBiproducts D']
  (F : C ⥤ D') [F.Additive] {ι : Type*} [Fintype ι] [LinearOrder ι]

private def mapCubeComplexXIso (G : Finset ι ⥤ C) (r : ℤ) :
    F.obj (G.cubeComplex.X r) ≅ (G ⋙ F).cubeComplex.X r where
  hom := (G ⋙ F).cubeComplexLift fun S ↦ F.map (G.cubeComplexπ S)
  inv := (G ⋙ F).cubeComplexDesc fun S ↦ F.map (G.cubeComplexι S)
  hom_inv_id := by
    have hsum : ((G ⋙ F).cubeComplexLift fun S ↦ F.map (G.cubeComplexπ S)) ≫
        (G ⋙ F).cubeComplexDesc (fun S ↦ F.map (G.cubeComplexι S)) =
      ∑ S : {S : Finset ι // (#S : ℤ) = r},
        F.map (G.cubeComplexπ S) ≫ F.map (G.cubeComplexι S) := by
      rw [← Category.id_comp ((G ⋙ F).cubeComplexDesc _), ← (G ⋙ F).cubeComplex_total r,
        Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← Category.assoc, ← Category.assoc, Functor.cubeComplexLift_π, Category.assoc,
        Functor.ι_cubeComplexDesc]
    rw [hsum]; simp only [← F.map_comp, ← F.map_sum, Functor.cubeComplex_total, F.map_id]
  inv_hom_id := by
    refine (G ⋙ F).cubeComplex_hom_ext fun S ↦ (G ⋙ F).cubeComplex_hom_ext' fun T ↦ ?_
    simp only [Category.assoc, Functor.ι_cubeComplexDesc_assoc, Functor.cubeComplexLift_π,
      Category.id_comp, ← F.map_comp]
    by_cases h : S = T; · subst h; simp
    · simp [Functor.cubeComplexι_π_of_ne _ h]

@[reassoc]
private lemma map_cubeComplexι_comp_mapCubeComplexXIso_hom (G : Finset ι ⥤ C) {r : ℤ}
    (S : {S : Finset ι // (#S : ℤ) = r}) :
    F.map (G.cubeComplexι S) ≫ (mapCubeComplexXIso F G r).hom = (G ⋙ F).cubeComplexι S := by
  refine (G ⋙ F).cubeComplex_hom_ext' fun T ↦ ?_
  simp only [mapCubeComplexXIso, Category.assoc, Functor.cubeComplexLift_π, ← F.map_comp]
  by_cases h : S = T; · subst h; simp
  · simp [Functor.cubeComplexι_π_of_ne _ h]

@[reassoc]
private lemma cubeComplexι_comp_mapCubeComplexXIso_inv (G : Finset ι ⥤ C) {r : ℤ}
    (S : {S : Finset ι // (#S : ℤ) = r}) :
    (G ⋙ F).cubeComplexι S ≫ (mapCubeComplexXIso F G r).inv = F.map (G.cubeComplexι S) :=
  (G ⋙ F).ι_cubeComplexDesc _ S

private def mapCubeComplexIso (G : Finset ι ⥤ C) :
    (F.mapHomologicalComplex (.up ℤ)).obj G.cubeComplex ≅ (G ⋙ F).cubeComplex :=
  HomologicalComplex.Hom.isoOfComponents (mapCubeComplexXIso F G) (by
    rintro i _ rfl; rw [← Iso.cancel_iso_hom_left (mapCubeComplexXIso F G i).symm]
    refine (G ⋙ F).cubeComplex_hom_ext fun S ↦ ?_
    simp only [Iso.symm_hom, Functor.mapHomologicalComplex_obj_d, Iso.inv_hom_id_assoc,
      cubeComplexι_comp_mapCubeComplexXIso_inv_assoc, ← F.map_comp_assoc, G.ι_cubeComplex_d,
      F.map_sum, Preadditive.sum_comp, (G ⋙ F).ι_cubeComplex_d]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Functor.map_zsmul, Preadditive.zsmul_comp, F.map_comp, Category.assoc,
      map_cubeComplexι_comp_mapCubeComplexXIso_hom]; rfl)

end HomologicalHelpers

section CircleAndFlatHelpers

universe u v w

private lemma circleBaseChange_circleX {R : Type u} {S : Type v}
    [CommSemiring R] [CommSemiring S] [Algebra R S] {ι : Type w} [Finite ι] [DecidableEq ι]
    (c : ι) (x : S ⊗[R] TauCeti.Khovanov.CircleTensor R ι) :
    TauCeti.Khovanov.circleBaseChange R S ι ((TauCeti.Khovanov.circleX R c).baseChange S x) =
      TauCeti.Khovanov.circleX S c (TauCeti.Khovanov.circleBaseChange R S ι x) := by
  have := Fintype.ofFinite ι
  have heq : (TauCeti.Khovanov.circleBaseChange R S ι).toLinearMap ∘ₗ
      (TauCeti.Khovanov.circleX R c).baseChange S =
      TauCeti.Khovanov.circleX S c ∘ₗ (TauCeti.Khovanov.circleBaseChange R S ι).toLinearMap := by
    refine ((TauCeti.Khovanov.circleBasis R ι).baseChange S).ext fun l ↦ ?_
    simp only [Module.Basis.baseChange_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul,
      LinearEquiv.coe_coe, TauCeti.Khovanov.circleBaseChange_one_tmul_circleBasis,
      TauCeti.Khovanov.circleX_circleBasis]
    split_ifs <;>
      simp only [TauCeti.Khovanov.circleBaseChange_one_tmul_circleBasis, tmul_zero, map_zero]
  exact LinearMap.congr_fun heq x

private lemma circleBaseChange_comp_one_tmul {R : Type u} {S : Type v} {W : Type w}
    [CommSemiring R] [CommSemiring S] [CommSemiring W] (f : R →+* S) (g : S →+* W)
    {ι : Type*} [Finite ι] (y : TauCeti.Khovanov.CircleTensor R ι) :
    (let _ : Algebra R W := (g.comp f).toAlgebra
     TauCeti.Khovanov.circleBaseChange R W ι ((1 : W) ⊗ₜ[R] y)) =
    (let _ : Algebra R S := f.toAlgebra; let _ : Algebra S W := g.toAlgebra
     TauCeti.Khovanov.circleBaseChange S W ι
       ((1 : W) ⊗ₜ[S] TauCeti.Khovanov.circleBaseChange R S ι ((1 : S) ⊗ₜ[R] y))) := by
  have hRW : ∀ l, (let _ : Algebra R W := (g.comp f).toAlgebra
      (TauCeti.Khovanov.circleBasis W ι).repr
        (TauCeti.Khovanov.circleBaseChange R W ι ((1 : W) ⊗ₜ[R] y)) l) =
      g (f ((TauCeti.Khovanov.circleBasis R ι).repr y l)) := fun l ↦ by
    let _ : Algebra R W := (g.comp f).toAlgebra; simp [RingHom.algebraMap_toAlgebra]
  refine (TauCeti.Khovanov.circleBasis W ι).ext_elem fun l ↦ (hRW l).trans (Eq.symm ?_)
  let _ : Algebra R S := f.toAlgebra
  have hRS : (TauCeti.Khovanov.circleBasis S ι).repr
      (TauCeti.Khovanov.circleBaseChange R S ι ((1 : S) ⊗ₜ[R] y)) l =
      f ((TauCeti.Khovanov.circleBasis R ι).repr y l) := by simp [RingHom.algebraMap_toAlgebra]
  let _ : Algebra S W := g.toAlgebra
  rw [TauCeti.Khovanov.circleBasis_repr_circleBaseChange_tmul, mul_one,
    RingHom.algebraMap_toAlgebra, hRS]

private lemma preservesHomology_extendScalars_of_flat {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (f : R →+* S) (hf : f.Flat) :
    (ModuleCat.extendScalars.{u, v, w} f).PreservesHomology := by
  have hex_sc : ∀ (C : ShortComplex (ModuleCat.{w} R)), C.Exact →
      (C.map (ModuleCat.extendScalars.{u, v, w} f)).Exact := fun C hC ↦ by
    let Q := (ModuleCat.restrictScalars.{v, u, v} f).obj (ModuleCat.of S S)
    have : Module.Flat R Q := by algebraize [f]; exact hf
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hC ⊢
    exact Module.Flat.lTensor_exact (R := R) Q hC
  have hex := ((Functor.exact_tfae (ModuleCat.extendScalars.{u, v, w} f)).out 2 4).mp hex_sc
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, v, w} f) := hex.1
  have : PreservesFiniteColimits (ModuleCat.extendScalars.{u, v, w} f) := hex.2
  exact Functor.preservesHomologyOfExact (ModuleCat.extendScalars.{u, v, w} f)

end CircleAndFlatHelpers

namespace TauCeti.PDCode

universe u v

section UniversePolymorphicCubeAndBracket

variable {n : ℕ} (D : PDCode n) (hD : D.IsPlanar) {R : Type u} {S : Type v}
  [CommRing R] [CommRing S] (f : R →+* S)

private def resolutionCubeExtendScalarsApp (j : ℤ) (T : Finset (Fin n)) :
    (D.resolutionCube hD R j ⋙ ModuleCat.extendScalars f).obj T ≅
      (D.resolutionCube hD S j ⋙ ModuleCat.uliftFunctor.{u} S).obj T :=
  let _ : Algebra R S := f.toAlgebra
  ModuleCat.extendScalarsAlgebraMapIso ((D.resolutionCube hD R j).obj T) ≪≫
    ((D.resolutionCubeVertexEquiv hD R j T).baseChange R S ≪≫ₗ
      Khovanov.circlePieceBaseChange R S (D.ResolvedCircle (cubeState T)) (j - #T) ≪≫ₗ
      (D.resolutionCubeVertexEquiv hD S j T).symm ≪≫ₗ
      ULift.moduleEquiv.{v, v, u}.symm).toModuleIso

private theorem resolutionCubeι_down_resolutionCubeExtendScalarsApp_tmul (j : ℤ)
    (T : Finset (Fin n)) (a : S) (x : (D.resolutionCube hD R j).obj T) :
    let _ : Algebra R S := f.toAlgebra
    D.resolutionCubeι hD S j T
        (ULift.down ((resolutionCubeExtendScalarsApp D hD f j T).hom (a ⊗ₜ[R, f] x))) =
      Khovanov.circleBaseChange R S _ (a ⊗ₜ[R] D.resolutionCubeι hD R j T x) := by
  intro; let _ : Algebra R S := f.toAlgebra
  have happ : ULift.down ((resolutionCubeExtendScalarsApp D hD f j T).hom (a ⊗ₜ[R, f] x)) =
      (D.resolutionCubeVertexEquiv hD S j T).symm (Khovanov.circlePieceBaseChange R S _ _
        (a ⊗ₜ[R] D.resolutionCubeVertexEquiv hD R j T x)) :=
    congrArg (fun z ↦ ULift.down.{u, v} ((((D.resolutionCubeVertexEquiv hD R j T).baseChange R S ≪≫ₗ
      Khovanov.circlePieceBaseChange R S (D.ResolvedCircle (cubeState T)) (j - #T) ≪≫ₗ
      (D.resolutionCubeVertexEquiv hD S j T).symm ≪≫ₗ
      ULift.moduleEquiv.{v, v, u}.symm) : _ ≃ₗ[S] _) z))
      (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul (R := R) (S := S)
        ((D.resolutionCube hD R j).obj T) a x)
  rw [happ, ← coe_resolutionCubeVertexEquiv]; simp [coe_resolutionCubeVertexEquiv]

private theorem resolutionCubeExtendScalarsApp_naturality (j : ℤ) {T U : Finset (Fin n)}
    (h : T ⋖ U) :
    (D.resolutionCube hD R j ⋙ ModuleCat.extendScalars f).map (homOfLE h.le) ≫
        (resolutionCubeExtendScalarsApp D hD f j U).hom =
      (resolutionCubeExtendScalarsApp D hD f j T).hom ≫
        (D.resolutionCube hD S j ⋙ ModuleCat.uliftFunctor.{u} S).map (homOfLE h.le) := by
  let _ : Algebra R S := f.toAlgebra; obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.mp h
  refine ModuleCat.ExtendScalars.hom_ext fun x ↦ ?_
  apply ULift.ext; apply D.resolutionCubeι_injective hD S j (insert a T)
  have hR := congr($(D.resolutionCube_map_homOfLE_insert_comp_resolutionCubeι hD R j ha) x)
  have hS := congr($(D.resolutionCube_map_homOfLE_insert_comp_resolutionCubeι hD S j ha)
    (ULift.down ((resolutionCubeExtendScalarsApp D hD f j T).hom ((1 : S) ⊗ₜ[R, f] x))))
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.ofHom_apply] at hR hS
  have he := circleBaseChange_resolutionEdgeMap D
    (cubeState_eq_of_covBy h ha (mem_insert_self a T))
    (cubeState_ne_of_notMem_of_mem ha (mem_insert_self a T))
    (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two
      (cubeState_eq_of_covBy h ha (mem_insert_self a T))
      (cubeState_ne_of_notMem_of_mem ha (mem_insert_self a T)))
    ((1 : S) ⊗ₜ[R] D.resolutionCubeι hD R j T x)
  rw [LinearMap.baseChange_tmul] at he
  exact (resolutionCubeι_down_resolutionCubeExtendScalarsApp_tmul D hD f j (insert a T) 1 _).trans
    ((congrArg (fun z ↦ Khovanov.circleBaseChange R S _ ((1 : S) ⊗ₜ[R] z)) hR).trans
      (he.trans ((congrArg _ (resolutionCubeι_down_resolutionCubeExtendScalarsApp_tmul
        D hD f j T 1 x).symm).trans hS.symm)))

/-- Universe-polymorphic scalar extension of the degree-`j` Khovanov cube of resolutions of `D`
along `f : R →+* S` (`\label{thm:khovanov-complex-base-change}`(i)). -/
def resolutionCubeExtendScalarsIso (j : ℤ) :
    D.resolutionCube hD R j ⋙ ModuleCat.extendScalars f ≅
      D.resolutionCube hD S j ⋙ ModuleCat.uliftFunctor.{u} S :=
  NatIso.ofComponents (resolutionCubeExtendScalarsApp D hD f j) fun g ↦ by
    simpa only [NatTrans.ofCubeEdges_app] using
      (NatTrans.ofCubeEdges (fun T ↦ (resolutionCubeExtendScalarsApp D hD f j T).hom)
        fun _ _ h ↦ resolutionCubeExtendScalarsApp_naturality D hD f j h).naturality g

/-- On each cube vertex `T`, `resolutionCubeExtendScalarsIso` acts on `a ⊗ₜ x` via
`TauCeti.Khovanov.circleBaseChange` (`\label{thm:khovanov-complex-base-change}`(ii)). -/
theorem resolutionCubeι_down_resolutionCubeExtendScalarsIso_hom_app_tmul (j : ℤ)
    (T : Finset (Fin n)) (a : S) (x : (D.resolutionCube hD R j).obj T) :
    let _ : Algebra R S := f.toAlgebra
    D.resolutionCubeι hD S j T
        (ULift.down ((D.resolutionCubeExtendScalarsIso hD f j).hom.app T (a ⊗ₜ[R, f] x))) =
      Khovanov.circleBaseChange R S _ (a ⊗ₜ[R] D.resolutionCubeι hD R j T x) :=
  resolutionCubeι_down_resolutionCubeExtendScalarsApp_tmul D hD f j T a x

/-- Universe-polymorphic cube scalar extension commutes with `resolutionCubeMarkX`
(`\label{thm:khovanov-complex-base-change}`(ii)). -/
theorem resolutionCubeMarkX_extendScalars_naturality (p : D.Mark) {j j' : ℤ} (hj : j' = j - 2) :
    Functor.whiskerRight (D.resolutionCubeMarkX p hD R hj) (ModuleCat.extendScalars f) ≫
        (D.resolutionCubeExtendScalarsIso hD f j').hom =
      (D.resolutionCubeExtendScalarsIso hD f j).hom ≫
        Functor.whiskerRight (D.resolutionCubeMarkX p hD S hj) (ModuleCat.uliftFunctor.{u} S) := by
  let _ : Algebra R S := f.toAlgebra; ext T : 2
  refine ModuleCat.ExtendScalars.hom_ext fun x ↦ ?_
  apply ULift.ext; apply D.resolutionCubeι_injective hD S j' T
  have hR := congr($(D.resolutionCubeMarkX_app_comp_resolutionCubeι p hD R hj T) x)
  have hS := congr($(D.resolutionCubeMarkX_app_comp_resolutionCubeι p hD S hj T)
    (ULift.down ((D.resolutionCubeExtendScalarsIso hD f j).hom.app T ((1 : S) ⊗ₜ[R, f] x))))
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.ofHom_apply] at hR hS
  have h2 := D.resolutionCubeι_down_resolutionCubeExtendScalarsIso_hom_app_tmul hD f j T 1 x
  have hX := circleBaseChange_circleX (R := R) (S := S) (p.resolvedCircle (cubeState T))
    ((1 : S) ⊗ₜ[R] D.resolutionCubeι hD R j T x)
  rw [LinearMap.baseChange_tmul] at hX
  exact (D.resolutionCubeι_down_resolutionCubeExtendScalarsIso_hom_app_tmul hD f j' T 1 _).trans
    ((congrArg (fun z ↦ Khovanov.circleBaseChange R S _ ((1 : S) ⊗ₜ[R] z)) hR).trans
      (hX.trans ((congrArg (Khovanov.circleX S _) h2.symm).trans hS.symm)))

/-- Universe-polymorphic scalar extension isomorphism for the unnormalized Khovanov bracket
cochain complex `⟦D⟧` in quantum degree `j` (`\label{thm:khovanov-complex-base-change}`(i)). -/
def khovanovBracketExtendScalarsIso (j : ℤ) :
    ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj (D.khovanovBracket hD R j) ≅
      ((ModuleCat.uliftFunctor.{u} S).mapHomologicalComplex (.up ℤ)).obj
        (D.khovanovBracket hD S j) :=
  ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).mapIso
      (eqToIso (D.khovanovBracket_apply hD R j)) ≪≫
    mapCubeComplexIso (ModuleCat.extendScalars f) (D.resolutionCube hD R j) ≪≫
    (cubeComplexFunctor _ _).mapIso (D.resolutionCubeExtendScalarsIso hD f j) ≪≫
    (mapCubeComplexIso (ModuleCat.uliftFunctor.{u} S) (D.resolutionCube hD S j)).symm ≪≫
    ((ModuleCat.uliftFunctor.{u} S).mapHomologicalComplex (.up ℤ)).mapIso
      (eqToIso (D.khovanovBracket_apply hD S j).symm)

end UniversePolymorphicCubeAndBracket

section SameUniverseCubeAndBracket

variable {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)

/-- Scalar extension of the cube of resolutions along `RingHom.id R` agrees with
`ModuleCat.extendScalarsId R` (`\label{thm:khovanov-complex-base-change}`(ii)). -/
theorem resolutionCubeBaseChangeIso_id (R : Type u) [CommRing R] (j : ℤ) :
    (D.resolutionCubeBaseChangeIso hD (RingHom.id R) j).hom =
      Functor.whiskerLeft (D.resolutionCube hD R j) (ModuleCat.extendScalarsId R).hom ≫
        (Functor.rightUnitor _).hom := by
  ext T : 2; rw [← cancel_mono (D.resolutionCubeι hD R j T)]
  refine ModuleCat.ExtendScalars.hom_ext fun x ↦ ?_
  have hc : Khovanov.circleBaseChange R R _ ((1 : R) ⊗ₜ[R] D.resolutionCubeι hD R j T x) =
      D.resolutionCubeι hD R j T x := (Khovanov.circleBasis R _).ext_elem fun l ↦ by simp
  exact (D.resolutionCubeι_resolutionCubeBaseChangeIso_hom_app_tmul hD (RingHom.id R) j T 1 x).trans
    (hc.trans (congrArg (D.resolutionCubeι hD R j T)
      (ModuleCat.extendScalarsId_hom_app_one_tmul ((D.resolutionCube hD R j).obj T) x).symm))

/-- Scalar extension of the cube of resolutions along `g.comp f` agrees with composing the two
scalar extensions via `ModuleCat.extendScalarsComp f g`
(`\label{thm:khovanov-complex-base-change}`(ii)). -/
theorem resolutionCubeBaseChangeIso_comp {R S W : Type u} [CommRing R] [CommRing S] [CommRing W]
    (f : R →+* S) (g : S →+* W) (j : ℤ) :
    (D.resolutionCubeBaseChangeIso hD (g.comp f) j).hom =
      Functor.whiskerLeft (D.resolutionCube hD R j) (ModuleCat.extendScalarsComp f g).hom ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (D.resolutionCubeBaseChangeIso hD f j).hom
          (ModuleCat.extendScalars g) ≫
        (D.resolutionCubeBaseChangeIso hD g j).hom := by
  ext T : 2; simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
    Functor.whiskerRight_app, Category.id_comp]; rw [← cancel_mono (D.resolutionCubeι hD W j T)]
  refine ModuleCat.ExtendScalars.hom_ext fun x ↦ ?_
  have hf := D.resolutionCubeι_resolutionCubeBaseChangeIso_hom_app_tmul hD f j T 1 x
  have hg := D.resolutionCubeι_resolutionCubeBaseChangeIso_hom_app_tmul hD g j T 1
    ((D.resolutionCubeBaseChangeIso hD f j).hom.app T ((1 : S) ⊗ₜ[R, f] x))
  have hfg : (let _ : Algebra R S := f.toAlgebra; let _ : Algebra S W := g.toAlgebra
      Khovanov.circleBaseChange S W _ ((1 : W) ⊗ₜ[S] Khovanov.circleBaseChange R S _
        ((1 : S) ⊗ₜ[R] D.resolutionCubeι hD R j T x))) =
      D.resolutionCubeι hD W j T ((D.resolutionCubeBaseChangeIso hD g j).hom.app T
        ((1 : W) ⊗ₜ[S, g] ((D.resolutionCubeBaseChangeIso hD f j).hom.app T
          ((1 : S) ⊗ₜ[R, f] x)))) := by
    refine Eq.trans ?_ hg.symm; let _ : Algebra S W := g.toAlgebra
    exact congrArg (fun z ↦ Khovanov.circleBaseChange S W _ ((1 : W) ⊗ₜ[S] z)) hf.symm
  have hmap := congrArg
    ((ModuleCat.extendScalars g).map ((D.resolutionCubeBaseChangeIso hD f j).hom.app T))
    (ModuleCat.extendScalarsComp_hom_app_one_tmul f g ((D.resolutionCube hD R j).obj T) x)
  exact (D.resolutionCubeι_resolutionCubeBaseChangeIso_hom_app_tmul hD (g.comp f) j T 1 x).trans
    ((circleBaseChange_comp_one_tmul f g (D.resolutionCubeι hD R j T x)).trans
      (hfg.trans (congrArg (fun z ↦ D.resolutionCubeι hD W j T
        ((D.resolutionCubeBaseChangeIso hD g j).hom.app T z)) hmap.symm)))

/-- Scalar extension of the cube of resolutions commutes with `resolutionCubeMarkX`
(`\label{thm:khovanov-complex-base-change}`(ii)). -/
theorem resolutionCubeMarkX_baseChange_naturality {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (p : D.Mark) {j j' : ℤ} (hj : j' = j - 2) :
    Functor.whiskerRight (D.resolutionCubeMarkX p hD R hj) (ModuleCat.extendScalars f) ≫
        (D.resolutionCubeBaseChangeIso hD f j').hom =
      (D.resolutionCubeBaseChangeIso hD f j).hom ≫ D.resolutionCubeMarkX p hD S hj := by
  let _ : Algebra R S := f.toAlgebra; ext T : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app,
    ← cancel_mono (D.resolutionCubeι hD S j' T)]
  refine ModuleCat.ExtendScalars.hom_ext fun x ↦ ?_
  have hR := congr($(D.resolutionCubeMarkX_app_comp_resolutionCubeι p hD R hj T) x)
  have hS := congr($(D.resolutionCubeMarkX_app_comp_resolutionCubeι p hD S hj T)
    ((D.resolutionCubeBaseChangeIso hD f j).hom.app T ((1 : S) ⊗ₜ[R, f] x)))
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.ofHom_apply] at hR hS
  have h2 := D.resolutionCubeι_resolutionCubeBaseChangeIso_hom_app_tmul hD f j T 1 x
  have hX := circleBaseChange_circleX (R := R) (S := S) (p.resolvedCircle (cubeState T))
    ((1 : S) ⊗ₜ[R] D.resolutionCubeι hD R j T x)
  rw [LinearMap.baseChange_tmul] at hX
  exact (D.resolutionCubeι_resolutionCubeBaseChangeIso_hom_app_tmul hD f j' T 1 _).trans
    ((congrArg (fun z ↦ Khovanov.circleBaseChange R S _ ((1 : S) ⊗ₜ[R] z)) hR).trans
      (hX.trans ((congrArg (Khovanov.circleX S _) h2.symm).trans hS.symm)))

/-- Scalar extension isomorphism for the unnormalized Khovanov bracket cochain complex `⟦D⟧` in
quantum degree `j` along `f : R →+* S` (`\label{thm:khovanov-complex-base-change}`(i)). -/
def khovanovBracketBaseChangeIso {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (j : ℤ) :
    ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj (D.khovanovBracket hD R j) ≅
      D.khovanovBracket hD S j :=
  ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).mapIso
      (eqToIso (D.khovanovBracket_apply hD R j)) ≪≫
    mapCubeComplexIso (ModuleCat.extendScalars f) (D.resolutionCube hD R j) ≪≫
    (cubeComplexFunctor _ _).mapIso (D.resolutionCubeBaseChangeIso hD f j) ≪≫
    eqToIso (D.khovanovBracket_apply hD S j).symm

/-- Coherence of `khovanovBracketBaseChangeIso` under `RingHom.id R`
(`\label{thm:khovanov-complex-base-change}`(ii)). -/
theorem khovanovBracketBaseChangeIso_id (R : Type u) [CommRing R] (j r : ℤ) :
    (D.khovanovBracketBaseChangeIso hD (RingHom.id R) j).hom.f r =
      (ModuleCat.extendScalarsId R).hom.app ((D.khovanovBracket hD R j).X r) := by
  have hc : (mapCubeComplexIso (ModuleCat.extendScalars (RingHom.id R))
        (D.resolutionCube hD R j)).hom.f r ≫
      (NatTrans.cubeComplexMap (D.resolutionCubeBaseChangeIso hD (RingHom.id R) j).hom).f r =
      (ModuleCat.extendScalarsId R).hom.app ((D.resolutionCube hD R j).cubeComplex.X r) := by
    rw [← Iso.cancel_iso_hom_left (mapCubeComplexXIso (ModuleCat.extendScalars (RingHom.id R))
      (D.resolutionCube hD R j) r).symm]
    refine (D.resolutionCube hD R j ⋙ ModuleCat.extendScalars (RingHom.id R)).cubeComplex_hom_ext
      fun T ↦ ?_
    simp only [Iso.symm_hom, mapCubeComplexIso, Hom.isoOfComponents_hom_f,
      cubeComplexι_comp_mapCubeComplexXIso_inv_assoc,
      map_cubeComplexι_comp_mapCubeComplexXIso_hom_assoc, NatTrans.ι_cubeComplexMap_f,
      D.resolutionCubeBaseChangeIso_id hD R j, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.rightUnitor_hom_app]
    exact ((ModuleCat.extendScalarsId R).hom.naturality
      ((D.resolutionCube hD R j).cubeComplexι T)).symm
  have hc' := congrArg (fun φ ↦ (ModuleCat.extendScalars (RingHom.id R)).map
      (eqToHom (congrArg (fun K ↦ K.X r) (D.khovanovBracket_apply hD R j))) ≫ φ ≫
      eqToHom (congrArg (fun K ↦ K.X r) (D.khovanovBracket_apply hD R j).symm)) hc
  simp only [Category.assoc] at hc'
  refine Eq.trans (by
    dsimp only [khovanovBracketBaseChangeIso, cubeComplexFunctor, Functor.mapIso]
    simp) (hc'.trans ?_)
  rw [NatTrans.naturality_assoc, CategoryTheory.Functor.id_map, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

/-- Coherence of `khovanovBracketBaseChangeIso` under composition `g.comp f`
(`\label{thm:khovanov-complex-base-change}`(ii)). -/
theorem khovanovBracketBaseChangeIso_comp {R S W : Type u} [CommRing R] [CommRing S] [CommRing W]
    (f : R →+* S) (g : S →+* W) (j r : ℤ) :
    (D.khovanovBracketBaseChangeIso hD (g.comp f) j).hom.f r =
      (ModuleCat.extendScalarsComp f g).hom.app ((D.khovanovBracket hD R j).X r) ≫
        (ModuleCat.extendScalars g).map ((D.khovanovBracketBaseChangeIso hD f j).hom.f r) ≫
        (D.khovanovBracketBaseChangeIso hD g j).hom.f r := by
  have hc : (mapCubeComplexIso (ModuleCat.extendScalars (g.comp f))
        (D.resolutionCube hD R j)).hom.f r ≫
      (NatTrans.cubeComplexMap (D.resolutionCubeBaseChangeIso hD (g.comp f) j).hom).f r =
      (ModuleCat.extendScalarsComp f g).hom.app ((D.resolutionCube hD R j).cubeComplex.X r) ≫
        (ModuleCat.extendScalars g).map
          ((mapCubeComplexIso (ModuleCat.extendScalars f) (D.resolutionCube hD R j)).hom.f r ≫
            (NatTrans.cubeComplexMap (D.resolutionCubeBaseChangeIso hD f j).hom).f r) ≫
        (mapCubeComplexIso (ModuleCat.extendScalars g) (D.resolutionCube hD S j)).hom.f r ≫
          (NatTrans.cubeComplexMap (D.resolutionCubeBaseChangeIso hD g j).hom).f r := by
    rw [← Iso.cancel_iso_hom_left
      (mapCubeComplexXIso (ModuleCat.extendScalars (g.comp f)) (D.resolutionCube hD R j) r).symm]
    refine (D.resolutionCube hD R j ⋙ ModuleCat.extendScalars (g.comp f)).cubeComplex_hom_ext
      fun T ↦ ?_
    simp only [Iso.symm_hom, mapCubeComplexIso, Hom.isoOfComponents_hom_f,
      cubeComplexι_comp_mapCubeComplexXIso_inv_assoc,
      map_cubeComplexι_comp_mapCubeComplexXIso_hom_assoc, NatTrans.ι_cubeComplexMap_f,
      D.resolutionCubeBaseChangeIso_comp hD f g j, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.associator_inv_app, Functor.whiskerRight_app, Category.id_comp, Category.assoc]
    have hnat := NatTrans.naturality ((ModuleCat.extendScalarsComp f g).hom)
      ((D.resolutionCube hD R j).cubeComplexι T)
    rw [CategoryTheory.Functor.comp_map] at hnat; rw [reassoc_of% hnat]; congr 1
    rw [← CategoryTheory.Functor.map_comp_assoc, map_cubeComplexι_comp_mapCubeComplexXIso_hom_assoc,
      NatTrans.ι_cubeComplexMap_f, CategoryTheory.Functor.map_comp, Category.assoc,
      map_cubeComplexι_comp_mapCubeComplexXIso_hom_assoc, NatTrans.ι_cubeComplexMap_f]
  have hc' := congrArg (fun φ ↦ (ModuleCat.extendScalars (g.comp f)).map
      (eqToHom (congrArg (fun K ↦ K.X r) (D.khovanovBracket_apply hD R j))) ≫ φ ≫
      eqToHom (congrArg (fun K ↦ K.X r) (D.khovanovBracket_apply hD W j).symm)) hc
  simp only [Category.assoc] at hc'
  refine Eq.trans (by
    dsimp only [khovanovBracketBaseChangeIso, cubeComplexFunctor, Functor.mapIso]
    simp) (hc'.trans ?_)
  rw [NatTrans.naturality_assoc]; congr 1
  dsimp only [khovanovBracketBaseChangeIso, cubeComplexFunctor, Functor.mapIso]
  simp only [Iso.trans_hom, eqToIso.hom, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f, HomologicalComplex.eqToHom_f,
    CategoryTheory.Functor.comp_map, CategoryTheory.Functor.map_comp, Category.assoc]; congr 3
  rw [← CategoryTheory.Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id, Category.id_comp]

end SameUniverseCubeAndBracket

end TauCeti.PDCode

namespace TauCeti.OrientedPDCode

universe u v

private lemma map_eqToHom_symm_comp {C D' : Type*} [Category* C] [Category* D'] (F : C ⥤ D')
    {X Y : C} (h : X = Y) : F.map (eqToHom h.symm) ≫ F.map (eqToHom h) = 𝟙 _ := by
  rw [← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]

section UniversePolymorphicComplex

variable {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar)
  {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S)

/-- Universe-polymorphic scalar extension isomorphism for the normalized Khovanov cochain complex
`C^{•, j}(D; R)` in quantum degree `j` along `f : R →+* S`
(`\label{thm:khovanov-complex-base-change}`(i)). -/
def khovanovComplexExtendScalarsIso (j : ℤ) :
    ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj (D.khovanovComplex hD R j) ≅
      ((ModuleCat.uliftFunctor.{u} S).mapHomologicalComplex (.up ℤ)).obj
        (D.khovanovComplex hD S j) :=
  let q := j - D.positiveCrossingCount + 2 * D.negativeCrossingCount
  let eCube := mapCubeComplexIso (ModuleCat.extendScalars f) (D.toPDCode.resolutionCube hD R q) ≪≫
    (cubeComplexFunctor _ _).mapIso (D.toPDCode.resolutionCubeExtendScalarsIso hD f q) ≪≫
    (mapCubeComplexIso (ModuleCat.uliftFunctor.{u} S) (D.toPDCode.resolutionCube hD S q)).symm
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (ModuleCat.extendScalars f).mapIso (eqToIso (D.khovanovComplex_X hD R j i)) ≪≫
      (HomologicalComplex.eval _ _ (i + D.negativeCrossingCount)).mapIso eCube ≪≫
      (ModuleCat.uliftFunctor.{u} S).mapIso (eqToIso (D.khovanovComplex_X hD S j i).symm))
    (by
      rintro i _ rfl
      have hcomm := eCube.hom.comm (i + D.negativeCrossingCount) (i + 1 + D.negativeCrossingCount)
      simp only [Functor.mapHomologicalComplex_obj_d, khovanovComplex_d,
        CategoryTheory.Functor.map_comp, Iso.trans_hom, Functor.mapIso_hom, eval_map, eqToIso.hom,
        Category.assoc]
      rw [reassoc_of% (map_eqToHom_symm_comp (ModuleCat.uliftFunctor.{u} S)
          (D.khovanovComplex_X hD S j i)),
        reassoc_of% (map_eqToHom_symm_comp (ModuleCat.extendScalars f)
          (D.khovanovComplex_X hD R j (i + 1)))]
      simp only [Functor.mapHomologicalComplex_obj_d] at hcomm
      simpa only [Category.assoc] using congrArg (fun φ ↦
        (ModuleCat.extendScalars f).map (eqToHom (D.khovanovComplex_X hD R j i)) ≫ φ ≫
          (ModuleCat.uliftFunctor.{u} S).map
            (eqToHom (D.khovanovComplex_X hD S j (i + 1)).symm)) hcomm)

/-- Explicit action of `khovanovComplexExtendScalarsIso` on `khovanovComplexι`
(`\label{thm:khovanov-complex-base-change}`(ii)). -/
@[reassoc (attr := simp)]
theorem map_khovanovComplexι_comp_khovanovComplexExtendScalarsIso_hom_f (j : ℤ) {i : ℤ}
    (T : {T : Finset (Fin n) // (#T : ℤ) = i + D.negativeCrossingCount}) :
    (ModuleCat.extendScalars f).map (D.khovanovComplexι hD R j T) ≫
        (D.khovanovComplexExtendScalarsIso hD f j).hom.f i =
      (D.toPDCode.resolutionCubeExtendScalarsIso hD f
        (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).hom.app T.1 ≫
        (ModuleCat.uliftFunctor.{u} S).map (D.khovanovComplexι hD S j T) := by
  dsimp only [khovanovComplexExtendScalarsIso, cubeComplexFunctor, Functor.mapIso]
  simp only [khovanovComplexι_def, Hom.isoOfComponents_hom_f, mapCubeComplexIso,
    CategoryTheory.Functor.map_comp, Iso.trans_hom, Iso.symm_hom, eval_map,
    HomologicalComplex.comp_f, Hom.isoOfComponents_inv_f, eqToIso.hom, Category.assoc]
  rw [reassoc_of% (map_eqToHom_symm_comp (ModuleCat.extendScalars f)
      (D.khovanovComplex_X hD R j i)), map_cubeComplexι_comp_mapCubeComplexXIso_hom_assoc,
    NatTrans.ι_cubeComplexMap_f_assoc, cubeComplexι_comp_mapCubeComplexXIso_inv_assoc]

/-- Universe-polymorphic scalar extension of the normalized Khovanov complex intertwines
`khovanovComplexMarkX` (`\label{thm:khovanov-complex-base-change}`(ii)). -/
theorem khovanovComplexMarkX_extendScalars_naturality (p : D.toPDCode.Mark) {j j' : ℤ}
    (hj : j' = j - 2) :
    ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map
        (D.khovanovComplexMarkX p hD R hj) ≫
      (D.khovanovComplexExtendScalarsIso hD f j').hom =
    (D.khovanovComplexExtendScalarsIso hD f j).hom ≫
      ((ModuleCat.uliftFunctor.{u} S).mapHomologicalComplex (.up ℤ)).map
        (D.khovanovComplexMarkX p hD S hj) := by
  ext i : 1; let q := j - D.positiveCrossingCount + 2 * D.negativeCrossingCount
  rw [← Iso.cancel_iso_hom_left ((ModuleCat.extendScalars f).mapIso
      (eqToIso (D.khovanovComplex_X hD R j i).symm)),
    ← Iso.cancel_iso_hom_left (mapCubeComplexXIso (ModuleCat.extendScalars f)
      (D.toPDCode.resolutionCube hD R q) (i + D.negativeCrossingCount)).symm]
  refine (D.toPDCode.resolutionCube hD R q ⋙ ModuleCat.extendScalars f).cubeComplex_hom_ext
    fun T ↦ ?_
  simp only [Iso.symm_hom, Functor.mapIso_hom, eqToIso.hom, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f]
  rw [cubeComplexι_comp_mapCubeComplexXIso_inv_assoc, ← CategoryTheory.Functor.map_comp_assoc,
    ← khovanovComplexι_def, ← CategoryTheory.Functor.map_comp_assoc,
    khovanovComplexι_khovanovComplexMarkX_f, CategoryTheory.Functor.map_comp, Category.assoc,
    map_khovanovComplexι_comp_khovanovComplexExtendScalarsIso_hom_f,
    cubeComplexι_comp_mapCubeComplexXIso_inv_assoc, ← CategoryTheory.Functor.map_comp_assoc,
    ← khovanovComplexι_def, map_khovanovComplexι_comp_khovanovComplexExtendScalarsIso_hom_f_assoc,
    ← CategoryTheory.Functor.map_comp, khovanovComplexι_khovanovComplexMarkX_f,
    CategoryTheory.Functor.map_comp]
  have hnat := congrArg (fun α ↦ α.app T.1)
    (D.toPDCode.resolutionCubeMarkX_extendScalars_naturality hD f p
      (j := q) (j' := j' - D.positiveCrossingCount + 2 * D.negativeCrossingCount) (by omega))
  simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Category.assoc] using
    congrArg (· ≫ (ModuleCat.uliftFunctor.{u} S).map (D.khovanovComplexι hD S j' T)) hnat

end UniversePolymorphicComplex

section SameUniverseComplex

variable {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar)

/-- Scalar extension isomorphism for the normalized Khovanov cochain complex `C^{•, j}(D; R)` in
quantum degree `j` along `f : R →+* S` (`\label{thm:khovanov-complex-base-change}`(i)). -/
def khovanovComplexBaseChangeIso {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (j : ℤ) :
    ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj (D.khovanovComplex hD R j) ≅
      D.khovanovComplex hD S j :=
  let q := j - D.positiveCrossingCount + 2 * D.negativeCrossingCount
  let eCube : _ ≅ (D.toPDCode.resolutionCube hD S q).cubeComplex :=
    mapCubeComplexIso (ModuleCat.extendScalars f) (D.toPDCode.resolutionCube hD R q) ≪≫
      (cubeComplexFunctor _ _).mapIso (D.toPDCode.resolutionCubeBaseChangeIso hD f q)
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (ModuleCat.extendScalars f).mapIso (eqToIso (D.khovanovComplex_X hD R j i)) ≪≫
      (HomologicalComplex.eval _ _ (i + D.negativeCrossingCount)).mapIso eCube ≪≫
      eqToIso (D.khovanovComplex_X hD S j i).symm)
    (by
      rintro i _ rfl
      have hcomm := eCube.hom.comm (i + D.negativeCrossingCount) (i + 1 + D.negativeCrossingCount)
      simp only [Functor.mapHomologicalComplex_obj_d, khovanovComplex_d,
        CategoryTheory.Functor.map_comp, Iso.trans_hom, Functor.mapIso_hom, eval_map, eqToIso.hom,
        Category.assoc]
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        reassoc_of% (map_eqToHom_symm_comp (ModuleCat.extendScalars f)
          (D.khovanovComplex_X hD R j (i + 1)))]
      simp only [Functor.mapHomologicalComplex_obj_d] at hcomm
      simpa only [Category.assoc] using congrArg (fun φ ↦
        (ModuleCat.extendScalars f).map (eqToHom (D.khovanovComplex_X hD R j i)) ≫ φ ≫
          eqToHom (D.khovanovComplex_X hD S j (i + 1)).symm) hcomm)

/-- Explicit action of `khovanovComplexBaseChangeIso` on `khovanovComplexι`
(`\label{thm:khovanov-complex-base-change}`(ii)). -/
@[reassoc (attr := simp)]
theorem map_khovanovComplexι_comp_khovanovComplexBaseChangeIso_hom_f {R S : Type u}
    [CommRing R] [CommRing S] (f : R →+* S) (j : ℤ) {i : ℤ}
    (T : {T : Finset (Fin n) // (#T : ℤ) = i + D.negativeCrossingCount}) :
    (ModuleCat.extendScalars f).map (D.khovanovComplexι hD R j T) ≫
        (D.khovanovComplexBaseChangeIso hD f j).hom.f i =
      (D.toPDCode.resolutionCubeBaseChangeIso hD f
        (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).hom.app T.1 ≫
        D.khovanovComplexι hD S j T := by
  dsimp only [khovanovComplexBaseChangeIso, cubeComplexFunctor, Functor.mapIso]
  simp only [khovanovComplexι_def, Hom.isoOfComponents_hom_f, mapCubeComplexIso,
    CategoryTheory.Functor.map_comp, Iso.trans_hom, eval_map, HomologicalComplex.comp_f,
    eqToIso.hom, Category.assoc]
  rw [reassoc_of% (map_eqToHom_symm_comp (ModuleCat.extendScalars f)
      (D.khovanovComplex_X hD R j i)),
    map_cubeComplexι_comp_mapCubeComplexXIso_hom_assoc, NatTrans.ι_cubeComplexMap_f_assoc]

/-- Explicit action of the inverse of `khovanovComplexBaseChangeIso` on `khovanovComplexι`
(`\label{thm:khovanov-complex-base-change}`(ii)). -/
@[reassoc (attr := simp)]
theorem khovanovComplexIota_comp_khovanovComplexBaseChangeIso_inv_f {R S : Type u}
    [CommRing R] [CommRing S] (f : R →+* S) (j : ℤ) {i : ℤ}
    (T : {T : Finset (Fin n) // (#T : ℤ) = i + D.negativeCrossingCount}) :
    D.khovanovComplexι hD S j T ≫ (D.khovanovComplexBaseChangeIso hD f j).inv.f i =
      (D.toPDCode.resolutionCubeBaseChangeIso hD f
        (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).inv.app T.1 ≫
        (ModuleCat.extendScalars f).map (D.khovanovComplexι hD R j T) := by
  rw [← cancel_mono ((D.khovanovComplexBaseChangeIso hD f j).hom.f i), Category.assoc,
    ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f, Category.assoc,
    map_khovanovComplexι_comp_khovanovComplexBaseChangeIso_hom_f, ← NatTrans.comp_app_assoc,
    Iso.inv_hom_id, NatTrans.id_app, Category.id_comp, Category.comp_id]

/-- Coherence of `khovanovComplexBaseChangeIso` under `RingHom.id R`
(`\label{thm:khovanov-complex-base-change}`(ii)). -/
theorem khovanovComplexBaseChangeIso_id (R : Type u) [CommRing R] (j i : ℤ) :
    (D.khovanovComplexBaseChangeIso hD (RingHom.id R) j).hom.f i =
      (ModuleCat.extendScalarsId R).hom.app ((D.khovanovComplex hD R j).X i) := by
  rw [← cancel_epi ((D.khovanovComplexBaseChangeIso hD (RingHom.id R) j).inv.f i)]
  refine D.khovanovComplex_hom_ext hD R j fun T ↦ ?_
  rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f, Category.comp_id,
    khovanovComplexIota_comp_khovanovComplexBaseChangeIso_inv_f_assoc]
  have hnat := NatTrans.naturality ((ModuleCat.extendScalarsId R).hom)
    (D.khovanovComplexι hD R j T)
  rw [CategoryTheory.Functor.id_map] at hnat
  have hid := congrArg (fun α ↦ α.app T.1) (D.toPDCode.resolutionCubeBaseChangeIso_id hD R
    (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount))
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at hid
  replace hid := hid.trans (Category.comp_id _); rw [hnat, ← hid, Iso.inv_hom_id_app_assoc]

/-- Coherence of `khovanovComplexBaseChangeIso` under composition `g.comp f`
(`\label{thm:khovanov-complex-base-change}`(ii)). -/
theorem khovanovComplexBaseChangeIso_comp {R S W : Type u} [CommRing R] [CommRing S] [CommRing W]
    (f : R →+* S) (g : S →+* W) (j i : ℤ) :
    (D.khovanovComplexBaseChangeIso hD (g.comp f) j).hom.f i =
      (ModuleCat.extendScalarsComp f g).hom.app ((D.khovanovComplex hD R j).X i) ≫
        (ModuleCat.extendScalars g).map ((D.khovanovComplexBaseChangeIso hD f j).hom.f i) ≫
        (D.khovanovComplexBaseChangeIso hD g j).hom.f i := by
  rw [← cancel_epi ((D.khovanovComplexBaseChangeIso hD (g.comp f) j).inv.f i)]
  refine D.khovanovComplex_hom_ext hD W j fun T ↦ ?_
  rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f, Category.comp_id,
    khovanovComplexIota_comp_khovanovComplexBaseChangeIso_inv_f_assoc]
  have hnat := NatTrans.naturality ((ModuleCat.extendScalarsComp f g).hom)
    (D.khovanovComplexι hD R j T)
  rw [CategoryTheory.Functor.comp_map] at hnat
  have hcomp := congrArg (fun α ↦ α.app T.1) (D.toPDCode.resolutionCubeBaseChangeIso_comp hD f g
    (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount))
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
    Functor.whiskerRight_app, Category.id_comp] at hcomp
  rw [reassoc_of% hnat, ← CategoryTheory.Functor.map_comp_assoc,
    map_khovanovComplexι_comp_khovanovComplexBaseChangeIso_hom_f,
    CategoryTheory.Functor.map_comp_assoc,
    map_khovanovComplexι_comp_khovanovComplexBaseChangeIso_hom_f, ← reassoc_of% hcomp,
    Iso.inv_hom_id_app_assoc]

/-- Scalar extension of the normalized Khovanov complex intertwines `khovanovComplexMarkX`
(`\label{thm:khovanov-complex-base-change}`(ii)). -/
theorem khovanovComplexMarkX_baseChange_naturality {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (p : D.toPDCode.Mark) {j j' : ℤ} (hj : j' = j - 2) :
    ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map
        (D.khovanovComplexMarkX p hD R hj) ≫
      (D.khovanovComplexBaseChangeIso hD f j').hom =
    (D.khovanovComplexBaseChangeIso hD f j).hom ≫ D.khovanovComplexMarkX p hD S hj := by
  ext i : 1; rw [← cancel_epi ((D.khovanovComplexBaseChangeIso hD f j).inv.f i)]
  refine D.khovanovComplex_hom_ext hD S j fun T ↦ ?_
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    khovanovComplexIota_comp_khovanovComplexBaseChangeIso_inv_f_assoc,
    ← CategoryTheory.Functor.map_comp_assoc, khovanovComplexι_khovanovComplexMarkX_f,
    CategoryTheory.Functor.map_comp, Category.assoc,
    map_khovanovComplexι_comp_khovanovComplexBaseChangeIso_hom_f,
    ← HomologicalComplex.comp_f_assoc, Iso.inv_hom_id, HomologicalComplex.id_f, Category.id_comp]
  have hnat := congrArg (fun α ↦ α.app T.1)
    (D.toPDCode.resolutionCubeMarkX_baseChange_naturality hD f p
      (j := j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)
      (j' := j' - D.positiveCrossingCount + 2 * D.negativeCrossingCount) (by omega))
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at hnat
  rw [reassoc_of% hnat, Iso.inv_hom_id_app_assoc]

end SameUniverseComplex

section TermwiseComplexEquiv

variable {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar)
  (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- Universe-polymorphic `S`-linear equivalence identifying `S ⊗[R] C^{i, j}(D; R)` with
`C^{i, j}(D; S)` without universe lift (`\label{thm:khovanov-complex-base-change}`(i)). -/
def khovanovComplexXBaseChangeEquiv (i j : ℤ) :
    S ⊗[R] ((D.khovanovComplex hD R j).X i) ≃ₗ[S] (D.khovanovComplex hD S j).X i :=
  (ModuleCat.extendScalarsAlgebraMapIso ((D.khovanovComplex hD R j).X i)).symm.toLinearEquiv ≪≫ₗ
    ((HomologicalComplex.eval _ _ i).mapIso
      (D.khovanovComplexExtendScalarsIso hD (algebraMap R S) j)).toLinearEquiv ≪≫ₗ
    ULift.moduleEquiv.{v, v, u}

private lemma khovanovComplexXBaseChangeEquiv_tmul (i j : ℤ) (s : S)
    (m : (D.khovanovComplex hD R j).X i) :
    D.khovanovComplexXBaseChangeEquiv hD R S i j (s ⊗ₜ[R] m) =
      ULift.down.{u, v} (((D.khovanovComplexExtendScalarsIso hD (algebraMap R S) j).hom.f i)
        (s ⊗ₜ[R, algebraMap R S] m)) :=
  congrArg (fun z ↦ ULift.down.{u, v}
    (((D.khovanovComplexExtendScalarsIso hD (algebraMap R S) j).hom.f i) z))
    (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul (R := R) (S := S)
      ((D.khovanovComplex hD R j).X i) s m)

/-- Explicit action of `khovanovComplexXBaseChangeEquiv` on `s ⊗ₜ x` supported on a state summand
`T` via `khovanovComplexι` (`\label{thm:khovanov-complex-base-change}`(ii)). -/
theorem khovanovComplexXBaseChangeEquiv_tmul_khovanovComplexι (i j : ℤ)
    (T : {T : Finset (Fin n) // (#T : ℤ) = i + D.negativeCrossingCount}) (s : S)
    (x : (D.toPDCode.resolutionCube hD R
      (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).obj T.1) :
    D.khovanovComplexXBaseChangeEquiv hD R S i j (s ⊗ₜ[R] D.khovanovComplexι hD R j T x) =
    D.khovanovComplexι hD S j T
      (ULift.down ((D.toPDCode.resolutionCubeExtendScalarsIso hD (algebraMap R S)
        (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).hom.app T.1
          (s ⊗ₜ[R, algebraMap R S] x))) :=
  (khovanovComplexXBaseChangeEquiv_tmul D hD R S i j s _).trans (congrArg ULift.down
    (congr($(D.map_khovanovComplexι_comp_khovanovComplexExtendScalarsIso_hom_f
      hD (algebraMap R S) j T) (s ⊗ₜ[R, algebraMap R S] x))))

/-- The termwise `S`-linear equivalences `khovanovComplexXBaseChangeEquiv` intertwine the cochain
differentials of `D.khovanovComplex` (`\label{thm:khovanov-complex-base-change}`(i)). -/
theorem khovanovComplexXBaseChangeEquiv_comm_d (i k j : ℤ)
    (x : S ⊗[R] ((D.khovanovComplex hD R j).X i)) :
    D.khovanovComplexXBaseChangeEquiv hD R S k j
      (((D.khovanovComplex hD R j).d i k).hom.baseChange S x) =
    ((D.khovanovComplex hD S j).d i k).hom (D.khovanovComplexXBaseChangeEquiv hD R S i j x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
    rw [LinearMap.baseChange_tmul, khovanovComplexXBaseChangeEquiv_tmul,
      khovanovComplexXBaseChangeEquiv_tmul]
    exact (congrArg ULift.down (congr($((D.khovanovComplexExtendScalarsIso hD (algebraMap R S)
      j).hom.comm i k) (s ⊗ₜ[R, algebraMap R S] m)))).symm
  | add x y hx hy => simp [map_add, hx, hy]

/-- The termwise `S`-linear equivalences `khovanovComplexXBaseChangeEquiv` intertwine
`khovanovComplexMarkX` (`\label{thm:khovanov-complex-base-change}`(ii)). -/
theorem khovanovComplexXBaseChangeEquiv_comm_khovanovComplexMarkX (p : D.toPDCode.Mark)
    {j j' : ℤ} (hj : j' = j - 2) (i : ℤ) (x : S ⊗[R] ((D.khovanovComplex hD R j).X i)) :
    D.khovanovComplexXBaseChangeEquiv hD R S i j'
      (((D.khovanovComplexMarkX p hD R hj).f i).hom.baseChange S x) =
    ((D.khovanovComplexMarkX p hD S hj).f i).hom
      (D.khovanovComplexXBaseChangeEquiv hD R S i j x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
    rw [LinearMap.baseChange_tmul, khovanovComplexXBaseChangeEquiv_tmul,
      khovanovComplexXBaseChangeEquiv_tmul]
    have hnat_f := congrArg (fun φ :
        ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex (.up ℤ)).obj
          (D.khovanovComplex hD R j) ⟶
        ((ModuleCat.uliftFunctor.{u} S).mapHomologicalComplex (.up ℤ)).obj
          (D.khovanovComplex hD S j') ↦ φ.f i)
      (D.khovanovComplexMarkX_extendScalars_naturality hD (algebraMap R S) p hj)
    exact congrArg ULift.down (congr($hnat_f (s ⊗ₜ[R, algebraMap R S] m)))
  | add x y hx hy => simp [map_add, hx, hy]

end TermwiseComplexEquiv

section FlatBaseChange

variable {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar)

/-- Universe-polymorphic categorical flat base-change isomorphism for Khovanov cohomology along a
flat ring homomorphism `f : R →+* S` (`\label{thm:khovanov-flat-base-change}`). -/
def khovanovHomologyExtendScalarsUliftIso {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (f : R →+* S) (hf : f.Flat) (i j : ℤ) :
    (ModuleCat.extendScalars f).obj (D.khovanovHomology hD R i j) ≅
      (ModuleCat.uliftFunctor.{u} S).obj (D.khovanovHomology hD S i j) := by
  have : (ModuleCat.extendScalars.{u, v, u} f).PreservesHomology :=
    preservesHomology_extendScalars_of_flat f hf
  exact (((D.khovanovComplex hD R j).sc i).mapHomologyIso (ModuleCat.extendScalars f)).symm ≪≫
    (homologyFunctor (ModuleCat.{max v u} S) (.up ℤ) i).mapIso
      (D.khovanovComplexExtendScalarsIso hD f j) ≪≫
    ((D.khovanovComplex hD S j).sc i).mapHomologyIso (ModuleCat.uliftFunctor.{u} S)

/-- Universe-polymorphic `S`-linear equivalence identifying `(ModuleCat.extendScalars f).obj` of
Khovanov cohomology over `R` with Khovanov cohomology over `S` whenever `f : R →+* S` is flat
(`\label{thm:khovanov-flat-base-change}`). -/
def khovanovHomologyExtendScalarsEquiv {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (f : R →+* S) (hf : f.Flat) (i j : ℤ) :
    (ModuleCat.extendScalars f).obj (D.khovanovHomology hD R i j) ≃ₗ[S]
      D.khovanovHomology hD S i j :=
  (D.khovanovHomologyExtendScalarsUliftIso hD f hf i j).toLinearEquiv ≪≫ₗ
    ULift.moduleEquiv.{v, v, u}

/-- Categorical flat base-change isomorphism for Khovanov cohomology along a flat ring homomorphism
`f : R →+* S` in a common universe (`\label{thm:khovanov-flat-base-change}`). -/
def khovanovHomologyExtendScalarsIso {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.Flat) (i j : ℤ) :
    (ModuleCat.extendScalars f).obj (D.khovanovHomology hD R i j) ≅
      D.khovanovHomology hD S i j := by
  have : (ModuleCat.extendScalars.{u, u, u} f).PreservesHomology :=
    preservesHomology_extendScalars_of_flat f hf
  exact (((D.khovanovComplex hD R j).sc i).mapHomologyIso (ModuleCat.extendScalars f)).symm ≪≫
    (homologyFunctor (ModuleCat.{u} S) (.up ℤ) i).mapIso (D.khovanovComplexBaseChangeIso hD f j)

/-- **Flat base change of Khovanov cohomology** (`\label{thm:khovanov-flat-base-change}`). For any
commutative `R`-algebra `S` that is flat as an `R`-module and every bidegree `(i, j) ∈ ℤ²`, scalar
extension induces a canonical `S`-linear isomorphism
`S ⊗[R] Kh^{i, j}(D; R) ≃ₗ[S] Kh^{i, j}(D; S)`. -/
def khovanovHomologyBaseChangeEquiv (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (i j : ℤ) :
    S ⊗[R] D.khovanovHomology hD R i j ≃ₗ[S] D.khovanovHomology hD S i j :=
  (ModuleCat.extendScalarsAlgebraMapIso (D.khovanovHomology hD R i j)).symm.toLinearEquiv ≪≫ₗ
    D.khovanovHomologyExtendScalarsEquiv hD (algebraMap R S)
      (RingHom.flat_algebraMap_iff.mpr inferInstance) i j

/-- Evaluation of `khovanovHomologyBaseChangeEquiv` on a pure tensor `s ⊗ₜ[R] c` via
`khovanovHomologyExtendScalarsEquiv`. -/
@[simp]
theorem khovanovHomologyBaseChangeEquiv_apply (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (i j : ℤ) (s : S) (c : D.khovanovHomology hD R i j) :
    D.khovanovHomologyBaseChangeEquiv hD R S i j (s ⊗ₜ[R] c) =
      D.khovanovHomologyExtendScalarsEquiv hD (algebraMap R S)
        (RingHom.flat_algebraMap_iff.mpr inferInstance) i j (s ⊗ₜ[R, algebraMap R S] c) :=
  congrArg (D.khovanovHomologyExtendScalarsEquiv hD (algebraMap R S)
    (RingHom.flat_algebraMap_iff.mpr inferInstance) i j)
    (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul (R := R) (S := S)
      (D.khovanovHomology hD R i j) s c)

end FlatBaseChange

section FieldCharacteristicInvariance

variable {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar)

/-- Every homomorphism of fields `φ : K →+* L` (across arbitrary universes) preserves Khovanov
Betti numbers (`\label{cor:khovanov-field-characteristic-invariance}`(i)). -/
theorem finrank_khovanovHomology_eq_of_fieldHom {K : Type u} {L : Type v}
    [Field K] [Field L] (φ : K →+* L) (i j : ℤ) :
    Module.finrank L (D.khovanovHomology hD L i j) =
      Module.finrank K (D.khovanovHomology hD K i j) := by
  let _ : Algebra K L := φ.toAlgebra
  have : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).mpr φ.injective
  exact (D.khovanovHomologyBaseChangeEquiv hD K L i j).symm.finrank_eq.trans
    (IsBaseChange.finrank_eq (TensorProduct.isBaseChange K ↥(D.khovanovHomology hD K i j) L))

/-- Over any field `K` of characteristic zero, `dim_K Kh^{i, j}(D; K) = dim_ℚ Kh^{i, j}(D; ℚ)`
(`\label{cor:khovanov-field-characteristic-invariance}`(ii)). -/
theorem finrank_khovanovHomology_charZero {K : Type u} [Field K] [CharZero K] (i j : ℤ) :
    Module.finrank K (D.khovanovHomology hD K i j) =
      Module.finrank ℚ (D.khovanovHomology hD ℚ i j) :=
  D.finrank_khovanovHomology_eq_of_fieldHom hD (Rat.castHom K) i j

/-- Rational Khovanov Betti numbers equal integral Khovanov ranks:
`dim_ℚ Kh^{i, j}(D; ℚ) = rk_ℤ Kh^{i, j}(D; ℤ)`
(`\label{cor:khovanov-field-characteristic-invariance}`(ii)). -/
theorem finrank_khovanovHomology_rat_eq_int (i j : ℤ) :
    Module.finrank ℚ (D.khovanovHomology hD ℚ i j) =
      Module.finrank ℤ (D.khovanovHomology hD ℤ i j) := by
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  exact (D.khovanovHomologyBaseChangeEquiv hD ℤ ℚ i j).symm.finrank_eq.trans
    (IsBaseChange.finrank_eq (TensorProduct.isBaseChange ℤ ↥(D.khovanovHomology hD ℤ i j) ℚ))

/-- Over any field `K` of characteristic zero, `dim_K Kh^{i, j}(D; K) = rk_ℤ Kh^{i, j}(D; ℤ)`
(`\label{cor:khovanov-field-characteristic-invariance}`(ii)). -/
theorem finrank_khovanovHomology_charZero_eq_int {K : Type u} [Field K] [CharZero K] (i j : ℤ) :
    Module.finrank K (D.khovanovHomology hD K i j) =
      Module.finrank ℤ (D.khovanovHomology hD ℤ i j) :=
  (D.finrank_khovanovHomology_charZero hD i j).trans (D.finrank_khovanovHomology_rat_eq_int hD i j)

/-- For every prime `p` and every field `K` of characteristic `p`, `dim_K Kh^{i, j}(D; K)` equals
`dim_{𝔽_p} Kh^{i, j}(D; 𝔽_p)` (`\label{cor:khovanov-field-characteristic-invariance}`(iii)). -/
theorem finrank_khovanovHomology_charP (p : ℕ) [Fact p.Prime] {K : Type u}
    [Field K] [CharP K p] (i j : ℤ) :
    Module.finrank K (D.khovanovHomology hD K i j) =
      Module.finrank (ZMod p) (D.khovanovHomology hD (ZMod p) i j) :=
  D.finrank_khovanovHomology_eq_of_fieldHom hD (ZMod.castHom (dvd_refl p) K) i j

/-- Over every Noetherian commutative ring `R` satisfying rank-nullity,
`χ_q Kh(D; R) = χ_q Kh(D; ℤ)` (`\label{cor:khovanov-field-characteristic-invariance}`(iv)). -/
theorem khovanovEulerChar_eq_int {R : Type u} [CommRing R]
    [IsNoetherianRing R] [HasRankNullity.{u} R] :
    D.khovanovEulerChar hD R = D.khovanovEulerChar hD ℤ := by
  rw [D.khovanovEulerChar_eq_enhancedStateSum hD R, D.khovanovEulerChar_eq_enhancedStateSum hD ℤ]

end FieldCharacteristicInvariance

section Witness

/-- Over every nontrivial commutative ring `R`, the Khovanov cohomology of `OrientedPDCode.unknot o`
has rank `1` in bidegrees `(0, 1)` and `(0, -1)` and rank `0` in bidegree `(0, 0)`. -/
theorem finrank_khovanovHomology_unknot (R : Type u) [CommRing R] [Nontrivial R]
    (o : Bool) (hD : (unknot o).toPDCode.IsPlanar) :
    Module.finrank R ((unknot o).khovanovHomology hD R 0 1) = 1 ∧
      Module.finrank R ((unknot o).khovanovHomology hD R 0 (-1)) = 1 ∧
      Module.finrank R ((unknot o).khovanovHomology hD R 0 0) = 0 :=
  ⟨by rw [khovanovHomology_def,
        (khovanovComplexHomologyUnknotIso R o hD (.inl rfl)).toLinearEquiv.finrank_eq]
      exact Module.finrank_self R,
   by rw [khovanovHomology_def,
        (khovanovComplexHomologyUnknotIso R o hD (.inr rfl)).toLinearEquiv.finrank_eq]
      exact Module.finrank_self R,
   by rw [khovanovHomology_def]
      exact ModuleCat.finrank_eq_zero_of_isZero
        (isZero_homology_khovanovComplex_unknot R o hD (.inr ⟨by omega, by omega⟩))⟩

/-- Active non-vacuity witness instantiating planarity of `OrientedPDCode.unknot o` together with
its nontrivial Khovanov ranks across `ℤ`, `ℚ`, and `ZMod 2`. -/
theorem exists_isPlanar_unknot_finrank_khovanovHomology (o : Bool) :
    ∃ hD : (unknot o).toPDCode.IsPlanar,
      Module.finrank ℤ ((unknot o).khovanovHomology hD ℤ 0 1) = 1 ∧
      Module.finrank ℚ ((unknot o).khovanovHomology hD ℚ 0 1) = 1 ∧
      Module.finrank (ZMod 2) ((unknot o).khovanovHomology hD (ZMod 2) 0 1) = 1 ∧
      Module.finrank ℤ ((unknot o).khovanovHomology hD ℤ 0 (-1)) = 1 ∧
      Module.finrank ℤ ((unknot o).khovanovHomology hD ℤ 0 0) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : ∀ hD : (unknot o).toPDCode.IsPlanar,
      Module.finrank ℤ ((unknot o).khovanovHomology hD ℤ 0 1) = 1 ∧
      Module.finrank ℚ ((unknot o).khovanovHomology hD ℚ 0 1) = 1 ∧
      Module.finrank (ZMod 2) ((unknot o).khovanovHomology hD (ZMod 2) 0 1) = 1 ∧
      Module.finrank ℤ ((unknot o).khovanovHomology hD ℤ 0 (-1)) = 1 ∧
      Module.finrank ℤ ((unknot o).khovanovHomology hD ℤ 0 0) = 0 := fun hD ↦ by
    obtain ⟨hZ1, hZm1, hZ0⟩ := finrank_khovanovHomology_unknot ℤ o hD
    exact ⟨hZ1, (finrank_khovanovHomology_unknot ℚ o hD).1,
      (finrank_khovanovHomology_unknot (ZMod 2) o hD).1, hZm1, hZ0⟩
  exact ⟨PDCode.isPlanar_of_zero _, h _⟩

end Witness

end TauCeti.OrientedPDCode
