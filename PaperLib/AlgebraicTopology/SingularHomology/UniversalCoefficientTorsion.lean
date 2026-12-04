module

public import PaperLib.AlgebraicTopology.SingularHomology.UniversalCoefficient
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Topology.Category.TopCat.Sphere
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic

import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Homology.Linear
import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Pairing

/-!
# Universal Coefficient Scalar Extension, Field Dimension Formula, and Torsion Witnesses

When `S` is a commutative `k`-algebra over a hereditary commutative ring `k`, naturality of the
singular universal coefficient sequence
(`PaperLib.AlgebraicTopology.SingularHomology.UniversalCoefficient`)
along scalar multiplication `Algebra.lsmul k k S s : S ⟶ S` upgrades the `k`-linear sequence to an
`S`-linear short exact sequence in `ModuleCat.{u} S`:
`0 ⟶ H_{m+1}(X; k) ⊗_k S ⟶ H_{m+1}(X; S) ⟶ Tor_1^k(S, H_m(X; k)) ⟶ 0`.

Specializing to `k = ℤ` and a field `F` yields:

1. **Field dimension formula and lower bound**
   (`TopCat.finite_intTensorFieldObj_and_intTorFieldObj`,
   `TopCat.finrank_singularHomology_field_eq_add`,
   `TopCat.finrank_singularHomology_field_eq_finrank_tensor_add`,
   `TopCat.finrank_intTensorFieldObj_le_singularHomology`): when `H_{m+1}(X; F)` is
   finite-dimensional over `F`, both `H_{m+1}(X; ℤ) ⊗_ℤ F` and `Tor_1^ℤ(F, H_m(X; ℤ))` are
   finite-dimensional `F`-vector spaces whose `F`-dimensions sum to `dim_F H_{m+1}(X; F)`, giving in
   particular `dim_F (H_{m+1}(X; ℤ) ⊗_ℤ F) ≤ dim_F H_{m+1}(X; F)`.
2. **Positive witness on `S^2` vs. negative torsion witness on `ℝP^2`**
   (`TopCat.isIso_singularUniversalCoefficientUnitMap_sphere_two_modTwo`,
   `TopCat.nontrivial_singularHomology_sphere_two_modTwo`,
   `RealProjectiveSpace.isZero_singularHomology_two_tensor_modTwo`,
   `RealProjectiveSpace.nontrivial_singularHomology_two_modTwo`,
   `RealProjectiveSpace.not_surjective_singularUniversalCoefficientUnitMap_two_modTwo`,
   `RealProjectiveSpace.nontrivial_tor_one_singularHomology_one_modTwo`): with `ℤ/2ℤ`
   coefficients in degree `2`, `κ_2` is an isomorphism onto a nontrivial group on `S^2`, whereas on
   `ℝP^2` its source vanishes, its target is nontrivial, `κ_2` fails to be surjective, and the
   `Tor_1^ℤ(ℤ/2ℤ, H_1(ℝP^2; ℤ))` summand is nontrivial.

## Main declarations

* `TopCat.singularHomologyAlgebraRestrictIso`: comparison isomorphism
  `H_n(X; ModuleCat.of k S) ≅ restrictScalars (H_n(X; ModuleCat.of S S))` compatible with
  `S`-scalar multiplication.
* `TopCat.singularUniversalCoefficientAlgebraMap`,
  `TopCat.singularUniversalCoefficientAlgebraToTor`,
  `TopCat.singularUniversalCoefficientAlgebraShortComplex`,
  `TopCat.singularUniversalCoefficientAlgebraShortComplex_shortExact`: the `S`-linear universal
  coefficient short exact sequence in `ModuleCat.{u} S`.
* `TopCat.intTensorFieldObj`, `TopCat.intTorFieldObj`, `TopCat.intTensorFieldLinearEquiv`,
  `TopCat.finite_intTensorFieldObj_and_intTorFieldObj`,
  `TopCat.finrank_singularHomology_field_eq_add`,
  `TopCat.finrank_singularHomology_field_eq_finrank_tensor_add`,
  `TopCat.finrank_intTensorFieldObj_le_singularHomology`: `F`-vector space structures, finiteness
  guards, exact `Module.finrank` decomposition, and lower bound.
* `TopCat.isIso_singularUniversalCoefficientUnitMap_sphere_two_modTwo`,
  `TopCat.nontrivial_singularHomology_sphere_two_modTwo`,
  `RealProjectiveSpace.isZero_singularHomology_two_tensor_modTwo`,
  `RealProjectiveSpace.nontrivial_singularHomology_two_modTwo`,
  `RealProjectiveSpace.not_surjective_singularUniversalCoefficientUnitMap_two_modTwo`,
  `RealProjectiveSpace.nontrivial_tor_one_singularHomology_one_modTwo`: positive and
  negative universal coefficient witnesses.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex
open scoped TensorProduct

universe u

namespace ModuleCat

/-- Canonical additive equivalence `(restrictScalars f).obj M ≃+ M` (identity on underlying
elements). -/
def restrictScalarsAddEquiv {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (M : ModuleCat.{u} S) :
    (ModuleCat.restrictScalars f).obj M ≃+ M :=
  AddEquiv.refl M

end ModuleCat

namespace TopCat

section AlgebraShortExact

variable (k : Type u) [CommRing k] (X : TopCat.{u}) (S : Type u) [CommRing S] [Algebra k S]

/-- Comparison `H_n(X; ModuleCat.of k S) ≅ restrictScalars (H_n(X; ModuleCat.of S S))` in
`ModuleCat.{u} k`. -/
def singularHomologyAlgebraRestrictIso (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k S)).obj X ≅
      (ModuleCat.restrictScalars (algebraMap k S)).obj
        (((singularHomologyFunctor (ModuleCat.{u} S) n).obj (ModuleCat.of S S)).obj X) :=
  ((singularHomologyFunctor (ModuleCat.{u} k) n).mapIso
      (ModuleCat.restrictScalarsAlgebraMapIso (R := k) (S := S) S).symm).app X ≪≫
    (homologyMapIso
      ((SSet.chainComplexFunctorObjCompMapIso
        (ModuleCat.restrictScalars.{u} (algebraMap k S)) (ModuleCat.of S S)).app
        (toSSet.obj X)) n).symm ≪≫
    ((ModuleCat.restrictScalars.{u} (algebraMap k S)).mapHomologicalComplexCompHomologyFunctorIso
      (.down ℕ) n).app ((toSSet.obj X).chainComplex (ModuleCat.of S S))

private lemma singularHomologyAlgebraRestrictIso_inv (n : ℕ) :
    (singularHomologyAlgebraRestrictIso k X S n).inv =
      ((ModuleCat.restrictScalars.{u} (algebraMap k S)).mapHomologicalComplexCompHomologyFunctorIso
          (.down ℕ) n).inv.app ((toSSet.obj X).chainComplex (ModuleCat.of S S)) ≫
        (homologyMap
            ((SSet.chainComplexFunctorObjCompMapIso
              (ModuleCat.restrictScalars.{u} (algebraMap k S)) (ModuleCat.of S S)).hom.app
              (toSSet.obj X)) n ≫
          ((singularHomologyFunctor (ModuleCat.{u} k) n).map
            (ModuleCat.restrictScalarsAlgebraMapIso (R := k) (S := S) S).hom).app X) := by
  simp only [singularHomologyAlgebraRestrictIso, Iso.trans_inv, Iso.app_inv, Iso.symm_inv,
    Functor.mapIso_inv]
  rfl

private lemma singularHomologyAlgebraRestrictIso_smul (n : ℕ) (s : S)
    (z : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k S)).obj X) :
    ModuleCat.restrictScalarsAddEquiv (algebraMap k S)
        (((singularHomologyFunctor (ModuleCat.{u} S) n).obj (ModuleCat.of S S)).obj X)
        ((singularHomologyAlgebraRestrictIso k X S n).hom
          ((((singularHomologyFunctor (ModuleCat.{u} k) n).map
            (ModuleCat.ofHom (Algebra.lsmul k k S s))).app X) z)) =
      s • ModuleCat.restrictScalarsAddEquiv (algebraMap k S)
        (((singularHomologyFunctor (ModuleCat.{u} S) n).obj (ModuleCat.of S S)).obj X)
        ((singularHomologyAlgebraRestrictIso k X S n).hom z) := by
  let R := ModuleCat.restrictScalars.{u} (algebraMap k S)
  let H_S := ((singularHomologyFunctor (ModuleCat.{u} S) n).obj (ModuleCat.of S S)).obj X
  let fromRestr := ModuleCat.restrictScalarsAddEquiv (algebraMap k S) H_S
  let e := singularHomologyAlgebraRestrictIso k X S n
  apply fromRestr.symm.injective
  apply (ConcreteCategory.bijective_of_isIso e.inv).1
  have hsymm : fromRestr.symm
      (fromRestr (e.hom ((((singularHomologyFunctor (ModuleCat.{u} k) n).map
        (ModuleCat.ofHom (Algebra.lsmul k k S s))).app X) z))) =
      e.hom ((((singularHomologyFunctor (ModuleCat.{u} k) n).map
        (ModuleCat.ofHom (Algebra.lsmul k k S s))).app X) z) :=
    fromRestr.symm_apply_apply _
  have hlhs : e.inv
      (e.hom ((((singularHomologyFunctor (ModuleCat.{u} k) n).map
        (ModuleCat.ofHom (Algebra.lsmul k k S s))).app X) z)) =
      (((singularHomologyFunctor (ModuleCat.{u} k) n).map
        (ModuleCat.ofHom (Algebra.lsmul k k S s))).app X) z :=
    ConcreteCategory.congr_hom e.hom_inv_id _
  change e.inv (fromRestr.symm (fromRestr _)) = e.inv (fromRestr.symm _)
  rw [hsymm, hlhs]
  let Y := toSSet.obj X
  let K_S : ChainComplex (ModuleCat.{u} S) ℕ := Y.chainComplex (ModuleCat.of S S)
  let μ_S : K_S ⟶ K_S := s • 𝟙 K_S
  have hw : fromRestr.symm (s • fromRestr (e.hom z)) = R.map (homologyMap μ_S n) (e.hom z) := by
    change s • (e.hom z : K_S.homology n) = homologyMap μ_S n (e.hom z)
    rw [homologyMap_smul, homologyMap_id]
    rfl
  have hnatR : R.map (homologyMap μ_S n) ≫
      (R.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.app K_S =
    (R.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.app K_S ≫
      homologyMap ((R.mapHomologicalComplex (.down ℕ)).map μ_S) n :=
    (R.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.naturality μ_S
  let f1 :
      (R.mapHomologicalComplex (.down ℕ)).obj K_S ⟶ Y.chainComplex (R.obj (ModuleCat.of S S)) :=
    (SSet.chainComplexFunctorObjCompMapIso R (ModuleCat.of S S)).hom.app Y
  let f2 : Y.chainComplex (R.obj (ModuleCat.of S S)) ⟶ Y.chainComplex (ModuleCat.of k S) :=
    ((SSet.chainComplexFunctor (ModuleCat.{u} k)).map
      (ModuleCat.restrictScalarsAlgebraMapIso (R := k) (S := S) S).hom).app Y
  have hchain : (R.mapHomologicalComplex (.down ℕ)).map μ_S ≫ f1 ≫ f2 =
      (f1 ≫ f2) ≫ ((SSet.chainComplexFunctor (ModuleCat.{u} k)).map
        (ModuleCat.ofHom (Algebra.lsmul k k S s))).app Y := by
    ext q : 1
    rw [← cancel_epi (((SSet.chainComplexFunctorObjCompMapIso R
      (ModuleCat.of S S)).inv.app Y).f q)]
    refine SSet.chainComplex_hom_ext fun σ ↦ ?_
    simp only [comp_f, Category.assoc]
    change (Y.ιChainComplex σ ≫ ((SSet.chainComplexFunctorObjCompMapIso R
        (ModuleCat.of S S)).inv.app Y).f q) ≫
      R.map (μ_S.f q) ≫ f1.f q ≫ f2.f q =
      (Y.ιChainComplex σ ≫ ((SSet.chainComplexFunctorObjCompMapIso R
        (ModuleCat.of S S)).inv.app Y).f q) ≫
      f1.f q ≫ f2.f q ≫
        (((SSet.chainComplexFunctor (ModuleCat.{u} k)).map
          (ModuleCat.ofHom (Algebra.lsmul k k S s))).app Y).f q
    rw [SSet.ιChainComplex_chainComplexFunctorObjCompMapIso_inv_app_f Y R]
    dsimp only [f1, f2, μ_S]
    rw [← R.map_comp_assoc, smul_f_apply, id_f, Linear.comp_smul, Category.comp_id,
      SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f_assoc Y R,
      SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc,
      SSet.ιChainComplex_chainComplexFunctor_map_app_f]
    have hsmul_ι : R.map (s • Y.ιChainComplex (R := ModuleCat.of S S) σ) =
        R.map (ModuleCat.ofHom (LinearMap.lsmul S S s)) ≫
          R.map (Y.ιChainComplex (R := ModuleCat.of S S) σ) := by
      rw [← R.map_comp]
      congr 1
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun a ↦ ?_
      change s • (Y.ιChainComplex (R := ModuleCat.of S S) σ).hom a =
        (Y.ιChainComplex (R := ModuleCat.of S S) σ).hom (s * a)
      rw [← smul_eq_mul, map_smul]
    have hcomm : R.map (ModuleCat.ofHom (LinearMap.lsmul S S s)) ≫
        (ModuleCat.restrictScalarsAlgebraMapIso (R := k) (S := S) S).hom =
      (ModuleCat.restrictScalarsAlgebraMapIso (R := k) (S := S) S).hom ≫
        ModuleCat.ofHom (Algebra.lsmul k k S s) := by
      ext (a : S)
      have h1 := ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := k) (S := S) S
        (R.map (ModuleCat.ofHom (LinearMap.lsmul S S s)) a)
      have h2 := ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := k) (S := S) S a
      exact h1.trans (congrArg (ModuleCat.ofHom (Algebra.lsmul k k S s)) h2.symm)
    rw [hsmul_ι, Category.assoc,
      SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f_assoc Y R,
      SSet.ιChainComplex_chainComplexFunctor_map_app_f, reassoc_of% hcomm]
  have hhom : homologyMap ((R.mapHomologicalComplex (.down ℕ)).map μ_S) n ≫
      (homologyMap f1 n ≫ homologyMap f2 n) =
    (homologyMap f1 n ≫ homologyMap f2 n) ≫
      homologyMap (((SSet.chainComplexFunctor (ModuleCat.{u} k)).map
        (ModuleCat.ofHom (Algebra.lsmul k k S s))).app Y) n := by
    rw [← homologyMap_comp f1 f2, ← homologyMap_comp, hchain, homologyMap_comp]
  have he_inv : e.inv =
      (R.mapHomologicalComplexCompHomologyFunctorIso (.down ℕ) n).inv.app K_S ≫
        (homologyMap f1 n ≫ homologyMap f2 n) :=
    singularHomologyAlgebraRestrictIso_inv k X S n
  have hcomp : R.map (homologyMap μ_S n) ≫ e.inv =
      e.inv ≫ ((singularHomologyFunctor (ModuleCat.{u} k) n).map
        (ModuleCat.ofHom (Algebra.lsmul k k S s))).app X := by
    change R.map (homologyMap μ_S n) ≫ e.inv =
      e.inv ≫ homologyMap (((SSet.chainComplexFunctor (ModuleCat.{u} k)).map
        (ModuleCat.ofHom (Algebra.lsmul k k S s))).app Y) n
    rw [he_inv]
    exact (Category.assoc _ _ _).symm.trans ((hnatR =≫ _).trans
      ((Category.assoc _ _ _).trans ((_ ≫= hhom).trans (Category.assoc _ _ _).symm)))
  have hval := ConcreteCategory.congr_hom hcomp (e.hom z)
  have hzeq : e.inv (e.hom z) = z := ConcreteCategory.congr_hom e.hom_inv_id z
  calc ((((singularHomologyFunctor (ModuleCat.{u} k) n).map
        (ModuleCat.ofHom (Algebra.lsmul k k S s))).app X) z)
      = (e.inv ≫ ((singularHomologyFunctor (ModuleCat.{u} k) n).map
          (ModuleCat.ofHom (Algebra.lsmul k k S s))).app X) (e.hom z) := by
          rw [CategoryTheory.comp_apply, hzeq]
    _ = (R.map (homologyMap μ_S n) ≫ e.inv) (e.hom z) := hval.symm
    _ = e.inv (R.map (homologyMap μ_S n) (e.hom z)) := rfl
    _ = e.inv (fromRestr.symm (s • fromRestr (e.hom z))) := congrArg e.inv hw.symm

/-- `S`-linear universal coefficient comparison map
`H_n(X; k) ⊗_k S ⟶ H_n(X; S)` in `ModuleCat.{u} S`. -/
def singularUniversalCoefficientAlgebraMap (n : ℕ) :
    ModuleCat.algebraTensorRightObj S
        (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ (ModuleCat.{u} k))).obj X) ⟶
      ((singularHomologyFunctor (ModuleCat.{u} S) n).obj (ModuleCat.of S S)).obj X :=
  let A := ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ (ModuleCat.{u} k))).obj X
  let H_S := ((singularHomologyFunctor (ModuleCat.{u} S) n).obj (ModuleCat.of S S)).obj X
  let fromRestr := ModuleCat.restrictScalarsAddEquiv (algebraMap k S) H_S
  let φ : ModuleCat.algebraTensorRightObj S A →+ H_S :=
    fromRestr.toAddMonoidHom.comp
      ((singularHomologyAlgebraRestrictIso k X S n).hom.hom.toAddMonoidHom.comp
        ((singularUniversalCoefficientUnitMap X (ModuleCat.of k S) n).hom.toAddMonoidHom.comp
          (ModuleCat.algebraTensorRightObjAddEquiv S A).toAddMonoidHom))
  ModuleCat.ofHom
    { toAddHom := φ.toAddHom
      map_smul' s x := by
        change φ (s • x) = s • φ x
        dsimp only [φ, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
          LinearMap.toAddMonoidHom_coe]
        rw [ModuleCat.algebraTensorRightObjAddEquiv_smul]
        have hnat := singularUniversalCoefficientUnitMap_naturality (𝟙 X)
          (ModuleCat.ofHom (Algebra.lsmul k k S s)) n
        simp only [CategoryTheory.Functor.map_id, id_tensorHom, Category.comp_id] at hnat
        have hx := ConcreteCategory.congr_hom hnat (ModuleCat.algebraTensorRightObjAddEquiv S A x)
        rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at hx
        exact (congrArg (fun u ↦ fromRestr ((singularHomologyAlgebraRestrictIso k X S n).hom u))
          hx).trans (singularHomologyAlgebraRestrictIso_smul k X S n s _) }

/-- Elementwise evaluation of `TopCat.singularUniversalCoefficientAlgebraMap`. -/
lemma singularUniversalCoefficientAlgebraMap_apply (n : ℕ)
    (x : ModuleCat.algebraTensorRightObj S
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ (ModuleCat.{u} k))).obj X)) :
    singularUniversalCoefficientAlgebraMap k X S n x =
      ModuleCat.restrictScalarsAddEquiv (algebraMap k S)
        (((singularHomologyFunctor (ModuleCat.{u} S) n).obj (ModuleCat.of S S)).obj X)
        ((singularHomologyAlgebraRestrictIso k X S n).hom
          (singularUniversalCoefficientUnitMap X (ModuleCat.of k S) n
            (ModuleCat.algebraTensorRightObjAddEquiv S _ x))) :=
  (rfl)

end AlgebraShortExact

section HereditaryAlgebraShortExact

variable (k : Type u) [CommRing k] [∀ N : ModuleCat.{u} k, HasProjectiveDimensionLE N 1]
  (X : TopCat.{u}) (S : Type u) [CommRing S] [Algebra k S]

/-- `S`-linear universal coefficient `Tor_1` map
`H_{m+1}(X; S) ⟶ Tor_1^k(S, H_m(X; k))` in `ModuleCat.{u} S`. -/
def singularUniversalCoefficientAlgebraToTor (m : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} S) (m + 1)).obj (ModuleCat.of S S)).obj X ⟶
      ModuleCat.algebraTorObj S
        (((singularHomologyFunctor (ModuleCat.{u} k) m).obj (𝟙_ (ModuleCat.{u} k))).obj X) 1 :=
  let A := ((singularHomologyFunctor (ModuleCat.{u} k) m).obj (𝟙_ (ModuleCat.{u} k))).obj X
  let H_S := ((singularHomologyFunctor (ModuleCat.{u} S) (m + 1)).obj (ModuleCat.of S S)).obj X
  let fromRestr := ModuleCat.restrictScalarsAddEquiv (algebraMap k S) H_S
  let ψ : H_S →+ ModuleCat.algebraTorObj S A 1 :=
    (ModuleCat.algebraTorObjAddEquiv S A 1).toAddMonoidHom.comp
      ((singularUniversalCoefficientUnitToTor X (ModuleCat.of k S) m).hom.toAddMonoidHom.comp
        ((singularHomologyAlgebraRestrictIso k X S (m + 1)).inv.hom.toAddMonoidHom.comp
          fromRestr.symm.toAddMonoidHom))
  ModuleCat.ofHom
    { toAddHom := ψ.toAddHom
      map_smul' s (w : H_S) := by
        change ψ (s • w) = s • ψ w
        dsimp only [ψ, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
          LinearMap.toAddMonoidHom_coe]
        rw [ModuleCat.algebraTorObjAddEquiv_smul]
        congr 1
        have hsmul :
            (singularHomologyAlgebraRestrictIso k X S (m + 1)).inv (fromRestr.symm (s • w)) =
              (((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).map
                (ModuleCat.ofHom (Algebra.lsmul k k S s))).app X)
                ((singularHomologyAlgebraRestrictIso k X S (m + 1)).inv (fromRestr.symm w)) := by
          apply (ConcreteCategory.bijective_of_isIso
            (singularHomologyAlgebraRestrictIso k X S (m + 1)).hom).1
          apply fromRestr.injective
          have h1 := singularHomologyAlgebraRestrictIso_smul k X S (m + 1) s
            ((singularHomologyAlgebraRestrictIso k X S (m + 1)).inv (fromRestr.symm w))
          have hw : (singularHomologyAlgebraRestrictIso k X S (m + 1)).hom
              ((singularHomologyAlgebraRestrictIso k X S (m + 1)).inv (fromRestr.symm w)) =
              fromRestr.symm w :=
            ConcreteCategory.congr_hom
              (singularHomologyAlgebraRestrictIso k X S (m + 1)).inv_hom_id (fromRestr.symm w)
          have hsw : (singularHomologyAlgebraRestrictIso k X S (m + 1)).hom
              ((singularHomologyAlgebraRestrictIso k X S (m + 1)).inv (fromRestr.symm (s • w))) =
              fromRestr.symm (s • w) :=
            ConcreteCategory.congr_hom
              (singularHomologyAlgebraRestrictIso k X S (m + 1)).inv_hom_id
              (fromRestr.symm (s • w))
          change fromRestr _ = fromRestr _
          rw [hsw, fromRestr.apply_symm_apply]
          exact (h1.trans (by rw [hw, fromRestr.apply_symm_apply])).symm
        change (singularUniversalCoefficientUnitToTor X (ModuleCat.of k S) m)
            ((singularHomologyAlgebraRestrictIso k X S (m + 1)).inv (fromRestr.symm (s • w))) = _
        rw [hsmul]
        have hnat := singularUniversalCoefficientUnitToTor_naturality (𝟙 X)
          (ModuleCat.ofHom (Algebra.lsmul k k S s)) m
        simp only [CategoryTheory.Functor.map_id, Category.comp_id] at hnat
        have hw_nat := ConcreteCategory.congr_hom hnat
          ((singularHomologyAlgebraRestrictIso k X S (m + 1)).inv (fromRestr.symm w))
        rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at hw_nat
        exact hw_nat }

/-- Elementwise evaluation of `TopCat.singularUniversalCoefficientAlgebraToTor`. -/
lemma singularUniversalCoefficientAlgebraToTor_apply (m : ℕ)
    (w : ((singularHomologyFunctor (ModuleCat.{u} S) (m + 1)).obj (ModuleCat.of S S)).obj X) :
    singularUniversalCoefficientAlgebraToTor k X S m w =
      ModuleCat.algebraTorObjAddEquiv S _ 1
        (singularUniversalCoefficientUnitToTor X (ModuleCat.of k S) m
          ((singularHomologyAlgebraRestrictIso k X S (m + 1)).inv
            ((ModuleCat.restrictScalarsAddEquiv (algebraMap k S)
              (((singularHomologyFunctor (ModuleCat.{u} S) (m + 1)).obj
                (ModuleCat.of S S)).obj X)).symm w))) :=
  (rfl)

/-- The `S`-linear universal coefficient comparison map followed by the `S`-linear `Tor_1`
projection vanishes. -/
@[reassoc (attr := simp), grind =]
lemma singularUniversalCoefficientAlgebraMap_comp_toTor (m : ℕ) :
    singularUniversalCoefficientAlgebraMap k X S (m + 1) ≫
      singularUniversalCoefficientAlgebraToTor k X S m = 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x ↦ ?_
  change singularUniversalCoefficientAlgebraToTor k X S m
    (singularUniversalCoefficientAlgebraMap k X S (m + 1) x) = 0
  rw [singularUniversalCoefficientAlgebraMap_apply,
    singularUniversalCoefficientAlgebraToTor_apply, AddEquiv.symm_apply_apply]
  have hinv := ConcreteCategory.congr_hom
    (singularHomologyAlgebraRestrictIso k X S (m + 1)).hom_inv_id
    (singularUniversalCoefficientUnitMap X (ModuleCat.of k S) (m + 1)
      (ModuleCat.algebraTensorRightObjAddEquiv S _ x))
  rw [CategoryTheory.comp_apply, CategoryTheory.id_apply] at hinv
  rw [hinv]
  have hz := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom
      (singularUniversalCoefficientUnitMap_comp_toTor X (ModuleCat.of k S) m))
    (ModuleCat.algebraTensorRightObjAddEquiv S _ x)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at hz
  rw [hz, map_zero]

/-- Short complex of `S`-modules
`0 ⟶ H_{m+1}(X; k) ⊗_k S ⟶ H_{m+1}(X; S) ⟶ Tor_1^k(S, H_m(X; k)) ⟶ 0` in `ModuleCat.{u} S`. -/
abbrev singularUniversalCoefficientAlgebraShortComplex (m : ℕ) : ShortComplex (ModuleCat.{u} S) :=
  ShortComplex.mk (singularUniversalCoefficientAlgebraMap k X S (m + 1))
    (singularUniversalCoefficientAlgebraToTor k X S m)
    (singularUniversalCoefficientAlgebraMap_comp_toTor k X S m)

/-- **Exactness of the `S`-linear singular universal coefficient sequence** in `ModuleCat.{u} S`
for any `k`-algebra `S` over a hereditary commutative ring `k`. -/
theorem singularUniversalCoefficientAlgebraShortComplex_shortExact (m : ℕ) :
    (singularUniversalCoefficientAlgebraShortComplex k X S m).ShortExact := by
  have hSE := singularUniversalCoefficientUnitShortComplex_shortExact X (ModuleCat.of k S) m
  have hinj_k : Function.Injective (singularUniversalCoefficientUnitMap X (ModuleCat.of k S)
      (m + 1)).hom :=
    (ModuleCat.mono_iff_injective _).mp hSE.mono_f
  have hsurj_k : Function.Surjective (singularUniversalCoefficientUnitToTor X (ModuleCat.of k S)
      m).hom :=
    (ModuleCat.epi_iff_surjective _).mp hSE.epi_g
  have hex_k : Function.Exact
      (singularUniversalCoefficientUnitMap X (ModuleCat.of k S) (m + 1)).hom
      (singularUniversalCoefficientUnitToTor X (ModuleCat.of k S) m).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSE.exact
  let e := singularHomologyAlgebraRestrictIso k X S (m + 1)
  let H_S := ((singularHomologyFunctor (ModuleCat.{u} S) (m + 1)).obj (ModuleCat.of S S)).obj X
  let fromRestr := ModuleCat.restrictScalarsAddEquiv (algebraMap k S) H_S
  let A1 := ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).obj (𝟙_ (ModuleCat.{u} k))).obj X
  let A0 := ((singularHomologyFunctor (ModuleCat.{u} k) m).obj (𝟙_ (ModuleCat.{u} k))).obj X
  let eT := ModuleCat.algebraTensorRightObjAddEquiv S A1
  let eTor := ModuleCat.algebraTorObjAddEquiv S A0 1
  have he_bij := ConcreteCategory.bijective_of_isIso e.hom
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro (w : H_S)
    change singularUniversalCoefficientAlgebraToTor k X S m w = 0 ↔
      ∃ x, singularUniversalCoefficientAlgebraMap k X S (m + 1) x = w
    rw [singularUniversalCoefficientAlgebraToTor_apply, AddEquiv.map_eq_zero_iff]
    change (singularUniversalCoefficientUnitToTor X (ModuleCat.of k S) m).hom
        (e.inv (fromRestr.symm w)) = 0 ↔ _
    rw [hex_k (e.inv (fromRestr.symm w))]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨eT.symm y, ?_⟩
      rw [singularUniversalCoefficientAlgebraMap_apply, eT.apply_symm_apply]
      change fromRestr (e.hom
        ((singularUniversalCoefficientUnitMap X (ModuleCat.of k S) (m + 1)).hom y)) = w
      rw [hy]
      have hw : e.hom (e.inv (fromRestr.symm w)) = fromRestr.symm w := by
        have h := ConcreteCategory.congr_hom e.inv_hom_id (fromRestr.symm w)
        rwa [CategoryTheory.comp_apply, CategoryTheory.id_apply] at h
      rw [hw, fromRestr.apply_symm_apply]
    · rintro ⟨x, rfl⟩
      refine ⟨eT x, ?_⟩
      rw [singularUniversalCoefficientAlgebraMap_apply, AddEquiv.symm_apply_apply]
      have h := ConcreteCategory.congr_hom e.hom_inv_id
        (singularUniversalCoefficientUnitMap X (ModuleCat.of k S) (m + 1) (eT x))
      rw [CategoryTheory.comp_apply, CategoryTheory.id_apply] at h
      exact h.symm
  · rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    change singularUniversalCoefficientAlgebraMap k X S (m + 1) x =
      singularUniversalCoefficientAlgebraMap k X S (m + 1) y at hxy
    rw [singularUniversalCoefficientAlgebraMap_apply,
      singularUniversalCoefficientAlgebraMap_apply] at hxy
    exact eT.injective (hinj_k (he_bij.1 (fromRestr.injective hxy)))
  · rw [ModuleCat.epi_iff_surjective]
    intro t
    obtain ⟨u, hu⟩ := hsurj_k (eTor.symm t)
    refine ⟨fromRestr (e.hom u), ?_⟩
    change singularUniversalCoefficientAlgebraToTor k X S m (fromRestr (e.hom u)) = t
    rw [singularUniversalCoefficientAlgebraToTor_apply, AddEquiv.symm_apply_apply]
    have hu' : e.inv (e.hom u) = u := by
      have h := ConcreteCategory.congr_hom e.hom_inv_id u
      rwa [CategoryTheory.comp_apply, CategoryTheory.id_apply] at h
    rw [hu']
    change eTor ((singularUniversalCoefficientUnitToTor X (ModuleCat.of k S) m).hom u) = t
    rw [hu, eTor.apply_symm_apply]

end HereditaryAlgebraShortExact

section FieldDimension

/-- Over a field `F`, for any topological space `X : TopCat.{0}` and degree `n : ℕ`, write
`H_n(X; ℤ) ⊗_ℤ F` with its right `F`-vector space structure as `TopCat.intTensorFieldObj X F n`. -/
abbrev intTensorFieldObj (X : TopCat.{0}) (F : Type 0) [Field F] (n : ℕ) : ModuleCat.{0} F :=
  ModuleCat.algebraTensorRightObj F
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).obj X)

/-- `Tor_1^ℤ(F, H_m(X; ℤ))` equipped with its canonical `F`-vector space structure. -/
abbrev intTorFieldObj (X : TopCat.{0}) (F : Type 0) [Field F] (m : ℕ) : ModuleCat.{0} F :=
  ModuleCat.algebraTorObj F
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (𝟙_ (ModuleCat.{0} ℤ))).obj X) 1

/-- Canonical `F`-linear equivalence `intTensorFieldObj X F n ≃ₗ[F] F ⊗[ℤ] H_n(X; ℤ)` identifying
the right `F`-vector space `H_n(X; ℤ) ⊗_ℤ F` with the standard left scalar extension
`F ⊗[ℤ] H_n(X; ℤ)`. -/
def intTensorFieldLinearEquiv (X : TopCat.{0}) (F : Type 0) [Field F] (n : ℕ) :
    intTensorFieldObj X F n ≃ₗ[F]
      (F ⊗[ℤ] (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).obj X)) :=
  let A := ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))).obj X
  let eB : ↑(A ⊗ ModuleCat.of ℤ F) ≃+ (F ⊗[ℤ] A) :=
    (β_ A (ModuleCat.of ℤ F)).toLinearEquiv.toAddEquiv
  AddEquiv.toLinearEquiv
    ((ModuleCat.algebraTensorRightObjAddEquiv F A).trans eB)
    fun s v ↦ by
      simp only [AddEquiv.trans_apply, ModuleCat.algebraTensorRightObjAddEquiv_smul]
      let u : ↑(A ⊗ ModuleCat.of ℤ F) := ModuleCat.algebraTensorRightObjAddEquiv F A v
      have h := ConcreteCategory.congr_hom
        (BraidedCategory.braiding_naturality_right A (ModuleCat.ofHom (Algebra.lsmul ℤ ℤ F s))) u
      rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at h
      have hlhs : eB ((A ◁ ModuleCat.ofHom (Algebra.lsmul ℤ ℤ F s)) u) =
          ((ModuleCat.ofHom (Algebra.lsmul ℤ ℤ F s) ▷ A) (eB u) : F ⊗[ℤ] A) := h
      rw [hlhs]
      generalize eB u = w
      refine TensorProduct.inductionOn w ?_ ?_
      · intro b a
        change LinearMap.rTensor A (Algebra.lsmul ℤ ℤ F s) (b ⊗ₜ[ℤ] a) =
          s • (b ⊗ₜ[ℤ] a)
        rw [LinearMap.rTensor_tmul, TensorProduct.smul_tmul', smul_eq_mul]
        rfl
      · intro x y hx hy
        rw [map_add, smul_add, hx, hy]

/-- When `H_{m+1}(X; F)` is finite-dimensional over a field `F`, both summands
`H_{m+1}(X; ℤ) ⊗_ℤ F` and `Tor_1^ℤ(F, H_m(X; ℤ))` are finite-dimensional `F`-vector spaces. -/
theorem finite_intTensorFieldObj_and_intTorFieldObj (X : TopCat.{0}) (F : Type 0) [Field F]
    (m : ℕ)
    (hfin : Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) (m + 1)).obj (ModuleCat.of F F)).obj X)) :
    Module.Finite F (intTensorFieldObj X F (m + 1)) ∧
      Module.Finite F (intTorFieldObj X F m) := by
  have hSE := singularUniversalCoefficientAlgebraShortComplex_shortExact ℤ X F m
  have hinj :
      Function.Injective (singularUniversalCoefficientAlgebraMap ℤ X F (m + 1)).hom :=
    (ModuleCat.mono_iff_injective _).mp hSE.mono_f
  have hsurj :
      Function.Surjective (singularUniversalCoefficientAlgebraToTor ℤ X F m).hom :=
    (ModuleCat.epi_iff_surjective _).mp hSE.epi_g
  have : Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) (m + 1)).obj (ModuleCat.of F F)).obj X) := hfin
  exact ⟨Module.Finite.of_injective _ hinj, Module.Finite.of_surjective _ hsurj⟩

/-- **Universal Coefficient field dimension formula**: for any field `F`, if `H_{m+1}(X; F)` is
finite-dimensional over `F`, then
`dim_F H_{m+1}(X; F) = dim_F (H_{m+1}(X; ℤ) ⊗_ℤ F) + dim_F Tor_1^ℤ(F, H_m(X; ℤ))`. -/
theorem finrank_singularHomology_field_eq_add (X : TopCat.{0}) (F : Type 0) [Field F] (m : ℕ)
    (hfin : Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) (m + 1)).obj (ModuleCat.of F F)).obj X)) :
    Module.finrank F
        (((singularHomologyFunctor (ModuleCat.{0} F) (m + 1)).obj (ModuleCat.of F F)).obj X) =
      Module.finrank F (intTensorFieldObj X F (m + 1)) +
        Module.finrank F (intTorFieldObj X F m) := by
  have hS := singularUniversalCoefficientAlgebraShortComplex_shortExact ℤ X F m
  let f := (singularUniversalCoefficientAlgebraMap ℤ X F (m + 1)).hom
  let g := (singularUniversalCoefficientAlgebraToTor ℤ X F m).hom
  have hinj : Function.Injective f := (ModuleCat.mono_iff_injective _).mp hS.mono_f
  have hsurj : Function.Surjective g := (ModuleCat.epi_iff_surjective _).mp hS.epi_g
  have hex : Function.Exact f g :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS.exact
  have hker : LinearMap.ker g = LinearMap.range f := LinearMap.exact_iff.mp hex
  have hrange : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr hsurj
  let e₁ : intTensorFieldObj X F (m + 1) ≃ₗ[F] LinearMap.ker g :=
    LinearEquiv.ofInjective f hinj ≪≫ₗ LinearEquiv.ofEq _ _ hker.symm
  let e₃ : LinearMap.range g ≃ₗ[F] intTorFieldObj X F m := LinearEquiv.ofTop _ hrange
  have : Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) (m + 1)).obj (ModuleCat.of F F)).obj X) := hfin
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [e₃.finrank_eq, e₁.symm.finrank_eq, add_comm] at hrn
  exact hrn.symm

/-- Equivalent field dimension identity written with standard left tensor extension
`F ⊗[ℤ] H_{m+1}(X; ℤ)`. -/
theorem finrank_singularHomology_field_eq_finrank_tensor_add (X : TopCat.{0}) (F : Type 0)
    [Field F] (m : ℕ)
    (hfin : Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) (m + 1)).obj (ModuleCat.of F F)).obj X)) :
    Module.finrank F
        (((singularHomologyFunctor (ModuleCat.{0} F) (m + 1)).obj (ModuleCat.of F F)).obj X) =
      Module.finrank F
        (F ⊗[ℤ] (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
          (𝟙_ (ModuleCat.{0} ℤ))).obj X)) +
        Module.finrank F (intTorFieldObj X F m) := by
  rw [finrank_singularHomology_field_eq_add X F m hfin,
    (intTensorFieldLinearEquiv X F (m + 1)).finrank_eq]

/-- **Universal Coefficient field dimension lower bound**: when `H_{m+1}(X; F)` is
finite-dimensional over a field `F`, `dim_F (H_{m+1}(X; ℤ) ⊗_ℤ F) ≤ dim_F H_{m+1}(X; F)`. -/
theorem finrank_intTensorFieldObj_le_singularHomology (X : TopCat.{0}) (F : Type 0) [Field F]
    (m : ℕ)
    (hfin : Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) (m + 1)).obj (ModuleCat.of F F)).obj X)) :
    Module.finrank F (intTensorFieldObj X F (m + 1)) ≤
      Module.finrank F
        (((singularHomologyFunctor (ModuleCat.{0} F) (m + 1)).obj (ModuleCat.of F F)).obj X) := by
  rw [finrank_singularHomology_field_eq_add X F m hfin]
  exact Nat.le_add_right _ _

end FieldDimension

/-! ### Non-Vacuity Witnesses (`S^2` Positive Witness vs. `ℝP^2` Negative Witness) -/

section SphereWitness

/-- **Positive UCT witness (`S^2` with `ℤ/2ℤ` coefficients)**: because `H_1(S^2; ℤ) = 0`,
`κ_2 : H_2(S^2; ℤ) ⊗_ℤ (ℤ/2ℤ) ⟶ H_2(S^2; ℤ/2ℤ)` is an isomorphism. -/
theorem isIso_singularUniversalCoefficientUnitMap_sphere_two_modTwo :
    IsIso (singularUniversalCoefficientUnitMap (TopCat.sphere.{0} 2)
      (ModuleCat.of ℤ (ZMod 2)) 2) := by
  have hZ : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.sphere.{0} 2)) :=
    TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne (𝟙_ (ModuleCat.{0} ℤ))
      (n := 2) (q := 0) (by decide)
  have : Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.sphere.{0} 2)) := hZ.projective
  exact isIso_singularUniversalCoefficientUnitMap_succ_of_projective
    (TopCat.sphere.{0} 2) (ModuleCat.of ℤ (ZMod 2)) 1

/-- The target `H_2(S^2; ℤ/2ℤ)` of the positive `S^2` witness is nontrivial (`≅ ℤ/2ℤ`). -/
theorem nontrivial_singularHomology_sphere_two_modTwo :
    Nontrivial (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ZMod 2))).obj (TopCat.sphere.{0} 2)) := by
  let eSphere := ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ (ZMod 2)) 1).app
      (TopCat.sphere.{0} 2)).symm ≪≫
    TauCeti.reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ (ZMod 2)) 2
  exact @Equiv.nontrivial _ (ZMod 2) eSphere.toLinearEquiv.toEquiv inferInstance

end SphereWitness

end TopCat

namespace RealProjectiveSpace

open TopCat TauCeti

/-- On the real projective plane `ℝP^2`, `H_2(ℝP^2; ℤ) ⊗_ℤ (ℤ/2ℤ) = 0` since `H_2(ℝP^2; ℤ) = 0`. -/
theorem isZero_singularHomology_two_tensor_modTwo :
    IsZero ((tensorRight (ModuleCat.of ℤ (ZMod 2))).obj
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
        (TopCat.of (RealProjectiveSpace 2)))) :=
  (tensorRight (ModuleCat.of ℤ (ZMod 2))).map_isZero
    (TauCeti.RealProjectiveSpace.isZero_singularHomology_int_of_even (N := 2)
      (by decide) (by decide))

/-- On the real projective plane `ℝP^2`, `H_2(ℝP^2; ℤ/2ℤ) ≅ ℤ/2ℤ` is nontrivial. -/
theorem nontrivial_singularHomology_two_modTwo :
    Nontrivial (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ZMod 2))).obj (TopCat.of (RealProjectiveSpace 2))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  have hraw := TauCeti.RealProjectiveSpace.finrank_singularHomology_of_two_eq_zero
    (N := 2) (R := ZMod 2) h2 2
  have hite : (if (2 : ℕ) ≤ 2 then (1 : ℕ) else 0) = 1 := by simp
  have hfin : Module.finrank (ZMod 2)
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (RealProjectiveSpace 2))) = 1 :=
    hraw.trans hite
  have hnt : Nontrivial (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (RealProjectiveSpace 2))) :=
    Module.nontrivial_of_finrank_eq_succ hfin
  let e := singularHomologyAlgebraRestrictIso ℤ (TopCat.of (RealProjectiveSpace 2)) (ZMod 2) 2
  exact @Equiv.nontrivial _ _ e.toLinearEquiv.toEquiv hnt

/-- **Negative UCT witness (`ℝP^2` with `ℤ/2ℤ` coefficients)**: the comparison map
`κ_2 : H_2(ℝP^2; ℤ) ⊗_ℤ (ℤ/2ℤ) ⟶ H_2(ℝP^2; ℤ/2ℤ)` is **not** surjective. -/
theorem not_surjective_singularUniversalCoefficientUnitMap_two_modTwo :
    ¬ Function.Surjective (singularUniversalCoefficientUnitMap
      (TopCat.of (RealProjectiveSpace 2)) (ModuleCat.of ℤ (ZMod 2)) 2) := by
  intro hsurj
  have hsub : Subsingleton ↑(((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (𝟙_ (ModuleCat.{0} ℤ))).obj (TopCat.of (RealProjectiveSpace 2)) ⊗
        ModuleCat.of ℤ (ZMod 2)) :=
    ModuleCat.isZero_iff_subsingleton.mp isZero_singularHomology_two_tensor_modTwo
  have hsub_tgt : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ZMod 2))).obj (TopCat.of (RealProjectiveSpace 2))) :=
    @Function.Surjective.subsingleton _ _ _ hsub hsurj
  exact @false_of_nontrivial_of_subsingleton _ nontrivial_singularHomology_two_modTwo hsub_tgt

/-- On `ℝP^2`, the torsion summand `Tor_1^ℤ(ℤ/2ℤ, H_1(ℝP^2; ℤ))` is nontrivial. -/
theorem nontrivial_tor_one_singularHomology_one_modTwo :
    Nontrivial (((Tor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ZMod 2))).obj
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
        (TopCat.of (RealProjectiveSpace 2)))) := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have hZero : IsZero (((Tor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ZMod 2))).obj
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
        (TopCat.of (RealProjectiveSpace 2)))) :=
    ModuleCat.isZero_of_subsingleton _
  have hiso : IsIso (singularUniversalCoefficientUnitMap
      (TopCat.of (RealProjectiveSpace 2)) (ModuleCat.of ℤ (ZMod 2)) 2) :=
    isIso_singularUniversalCoefficientUnitMap_succ_of_isZero_tor
      (TopCat.of (RealProjectiveSpace 2)) (ModuleCat.of ℤ (ZMod 2)) 1 hZero
  exact not_surjective_singularUniversalCoefficientUnitMap_two_modTwo
    (ConcreteCategory.bijective_of_isIso
      (singularUniversalCoefficientUnitMap
        (TopCat.of (RealProjectiveSpace 2)) (ModuleCat.of ℤ (ZMod 2)) 2)).2

end RealProjectiveSpace
