module

public import PaperLib.AlgebraicGeometry.DerivedCategory.DualizingComplex
public import PaperLib.AlgebraicGeometry.Scheme.CompleteIntersection
public import PaperLib.AlgebraicGeometry.Variety.Basic
public import PaperLib.CategoryTheory.Triangulated.Level
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Stalk
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Scheme.CohenMacaulay
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Functor
import TauCeti.Algebra.Homology.DerivedCategory.Equivalence
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Tilde.Monoidal
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.LinearAlgebra.Dimension.Localization
import TauCeti.Topology.Sheaves.Exact

/-!
# Locally Complete Intersection Varieties, Retract Rigidity, and Derived Stalk Conservativity

This module develops (under standard Lean axioms) rank-`1` torsion-free retract rigidity over
integral domains, mutual
biproduct-retract generation of invertible sheaves on affine schemes, the smooth-variety bridge
into `Scheme.IsLocallyCompleteIntersection`
(`PaperLib.AlgebraicGeometry.Scheme.CompleteIntersection`),
exact derived stalk functors `stalkDerivedFunctor` with stalkwise isomorphism conservativity,
ring-level Grothendieck duality retract rigidity, and preservation of bounded coherent complexes
under derived stalks on locally Noetherian schemes.

## Main declarations

* **Section 1 — Rank-`1` torsion-free retract rigidity**:
  `PaperLib.LinearMap.bijective_of_leftInverse_of_rank_one_torsionFree`,
  `PaperLib.ModuleCat.isIso_of_retract_of_rank_one_torsionFree`,
  `PaperLib.finrank_baseChange_fractionRing_eq_one_of_rank_eq_one`.
* **Section 2 — Affine invertible-sheaf mutual generation**
  (`PaperLib.AlgebraicGeometry.Scheme.Modules`):
  `exists_retract_biproduct_unit_of_isFiniteLocallyFree_affine`,
  `exists_retract_biproduct_of_isInvertible_affine`.
* **Section 3 — Smooth-variety LCI bridge and derived stalk conservativity**:
  `PaperLib.AlgebraicGeometry.Scheme.IsSmoothVarietyOver.isLocallyCompleteIntersection`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.stalkFunctor`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.stalkDerivedFunctor`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.isIso_of_forall_stalk_homology_isIso`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.isIso_of_forall_stalkDerivedFunctor_isIso`.
* **Section 4 — Ring-level duality rigidity and Noetherian stalk coherent preservation**:
  `PaperLib.DerivedCategory.isLocalRing_end_single_localRing`,
  `PaperLib.DerivedCategory.isLocalRing_end_derivedRingObj`,
  `PaperLib.DerivedCategory.retract_of_dual_single_shift_of_thickening_one_ring`,
  `PaperLib.DerivedCategory.iso_of_dual_single_shift_of_rank_one_torsionFree_ring`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.finite_stalk_of_isFiniteType`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.finite_stalk_of_isFinitePresentation`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.derivedFiniteBounded_stalkDerivedFunctor_obj`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ZeroObject
open AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct nonZeroDivisors

universe w w' v u

namespace PaperLib

/-! ### Section 1: standard Lean axioms Rank-1 Torsion-Free Retract Rigidity -/

section RankOneRetractRigidity
/-- **Rank-`1` torsion-free retract rigidity (`LinearMap` form)**: over an integral domain `R` with
fraction field `K = FractionRing R`, if `M` is nontrivial, `N` is torsion-free over `R` with generic
rank `finrank K (K ⊗[R] N) = 1`, and `i : M →ₗ[R] N`, `r : N →ₗ[R] M` satisfy `r ∘ₗ i = id`, then
both `i` and `r` are bijective. -/
theorem LinearMap.bijective_of_leftInverse_of_rank_one_torsionFree {R : Type u} [CommRing R]
    [IsDomain R] {M N : Type*} [AddCommGroup M] [Module R M] [Nontrivial M]
    [AddCommGroup N] [Module R N] [Module.IsTorsionFree R N]
    (hrank : Module.finrank (FractionRing R) (TensorProduct R (FractionRing R) N) = 1)
    {i : M →ₗ[R] N} {r : N →ₗ[R] M} (hri : r.comp i = LinearMap.id) :
    Function.Bijective i ∧ Function.Bijective r := by
  have hleft : Function.LeftInverse r i := fun m ↦ LinearMap.congr_fun hri m
  have hi_inj : Function.Injective i := hleft.injective
  suffices hr_inj : Function.Injective r by
    have hright : Function.RightInverse r i := fun n ↦ hr_inj (hleft (r n))
    exact ⟨⟨hi_inj, hright.surjective⟩, ⟨hr_inj, hleft.surjective⟩⟩
  have htmul_inj : Function.Injective (fun n : N ↦ (1 : FractionRing R) ⊗ₜ[R] n) := fun n₁ n₂ h12 ↦
    TauCeti.IsFractionRing.tmul_one_injective (FractionRing R)
      (by simpa using congrArg (TensorProduct.comm R (FractionRing R) N) h12)
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  have him₀ : (1 : FractionRing R) ⊗ₜ[R] i m₀ ≠ 0 := fun h0 ↦ hm₀ (hi_inj (by
    rw [map_zero]
    exact htmul_inj (h0.trans (TensorProduct.tmul_zero (R := R) N (1 : FractionRing R)).symm)))
  let iK := i.baseChange (FractionRing R); let rK := r.baseChange (FractionRing R)
  have hrKiK : rK.comp iK = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hri, LinearMap.baseChange_id]
  have hposN : 0 < Module.finrank (FractionRing R) (FractionRing R ⊗[R] N) := by
    rw [hrank]; exact Nat.zero_lt_one
  have : FiniteDimensional (FractionRing R) (FractionRing R ⊗[R] N) :=
    Module.finite_of_finrank_pos hposN
  have hpos : 0 < Module.finrank (FractionRing R) (LinearMap.range iK) := by
    have : Nontrivial (LinearMap.range iK) :=
      ⟨⟨0, ⟨(1 : FractionRing R) ⊗ₜ[R] i m₀, ⟨(1 : FractionRing R) ⊗ₜ[R] m₀,
          i.baseChange_tmul 1 m₀⟩⟩, fun h0 ↦ him₀ (congrArg Subtype.val h0.symm)⟩⟩
    exact Module.finrank_pos (R := FractionRing R) (M := LinearMap.range iK)
  have hiK_surj : Function.Surjective iK := LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le (LinearMap.range iK)) (hrank ▸ hpos)))
  intro n₁ n₂ hn; apply htmul_inj; dsimp only
  obtain ⟨u₁, hu₁⟩ := hiK_surj ((1 : FractionRing R) ⊗ₜ[R] n₁)
  obtain ⟨u₂, hu₂⟩ := hiK_surj ((1 : FractionRing R) ⊗ₜ[R] n₂)
  have hru : rK (iK u₁) = rK (iK u₂) := by
    rw [hu₁, hu₂, r.baseChange_tmul 1 n₁, r.baseChange_tmul 1 n₂, hn]
  have hu : u₁ = u₂ := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
      (LinearMap.congr_fun hrKiK u₁).symm.trans (hru.trans (LinearMap.congr_fun hrKiK u₂))
  rw [← hu₁, ← hu₂, hu]

/-- **Rank-`1` torsion-free retract rigidity (`ModuleCat` form)**: in `ModuleCat.{v} R` over an
integral domain `R`, any retract `ret : Retract M N` of a torsion-free generically rank-`1` module
`N` onto a nontrivial module `M` consists of mutually inverse isomorphisms. -/
theorem ModuleCat.isIso_of_retract_of_rank_one_torsionFree {R : Type u} [CommRing R] [IsDomain R]
    {M N : ModuleCat.{v} R} [Nontrivial M] [Module.IsTorsionFree R N]
    (hrank : Module.finrank (FractionRing R) (TensorProduct R (FractionRing R) N) = 1)
    (ret : Retract M N) : IsIso ret.i ∧ IsIso ret.r := by
  have hcomp : ret.r.hom.comp ret.i.hom = LinearMap.id :=
    LinearMap.ext fun m ↦ ConcreteCategory.congr_hom ret.retract m
  obtain ⟨hi, hr⟩ := LinearMap.bijective_of_leftInverse_of_rank_one_torsionFree hrank hcomp
  exact ⟨(ConcreteCategory.isIso_iff_bijective ret.i).2 hi,
    (ConcreteCategory.isIso_iff_bijective ret.r).2 hr⟩
end RankOneRetractRigidity

/-! ### Section 2: Affine Invertible-Sheaf Mutual Generation -/

namespace AlgebraicGeometry.Scheme.Modules
open _root_.AlgebraicGeometry.Scheme.Modules hiding pullback
section AffineInvertibleGeneration
/-- The abelian category `X.Modules` of `𝒪_X`-modules admits finite biproducts. -/
noncomputable instance instHasFiniteBiproductsModules (X : Scheme.{u}) :
    HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts

private def retractOfIso {C : Type*} [Category* C] {A A' B B' : C}
    (r : Retract A B) (eA : A ≅ A') (eB : B ≅ B') : Retract A' B' where
  i := eA.inv ≫ r.i ≫ eB.hom
  r := eB.inv ≫ r.r ≫ eA.hom
  retract := by simp [r.retract_assoc]

/-- On an affine scheme `X`, every finite locally free `𝒪_X`-module `E` is a retract of a finite
biproduct `⨁ fun _ : Fin m ↦ 𝟙_ X.Modules` of copies of the structure sheaf. -/
theorem exists_retract_biproduct_unit_of_isFiniteLocallyFree_affine {X : Scheme.{u}} [IsAffine X]
    {E : X.Modules} (hE : isFiniteLocallyFree X E) :
    ∃ m : ℕ, Nonempty (Retract E (⨁ fun _ : Fin m ↦ 𝟙_ X.Modules)) := by
  let R : CommRingCat.{u} := Γ(X, ⊤)
  let E' : (Spec R).Modules := (Scheme.Modules.pullback X.isoSpec.inv).obj E
  have := hE.1; have := hE.2
  let Evb : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec R) :=
    ⟨E', isLocallyFree_pullback X.isoSpec.inv E, isFinitePresentation_pullback X.isoSpec.inv E⟩
  obtain ⟨P, hPe⟩ : ∃ P : ModuleCat.{u} R, P = moduleSpecΓFunctor.obj Evb.obj := ⟨_, rfl⟩
  have hfp_pair : Module.Finite R P ∧ Module.Projective R P := by
    rw [hPe]
    exact TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ Evb
  have : Module.Finite R P := hfp_pair.1
  have : Module.Projective R P := hfp_pair.2
  obtain ⟨m, πlin, hπsurj⟩ := Module.Finite.exists_fin' R P
  obtain ⟨σlin, hπσ⟩ := Module.projective_lifting_property πlin LinearMap.id hπsurj
  let Fmod : ModuleCat.{u} R := ModuleCat.of R (Fin m → R)
  let retMod : Retract P Fmod :=
    { i := ModuleCat.ofHom σlin, r := ModuleCat.ofHom πlin
      retract := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ LinearMap.congr_fun hπσ x }
  let eFmodBiprod : Fmod ≅ ⨁ fun _ : Fin m ↦ ModuleCat.of R R :=
    { hom := biproduct.lift (fun j : Fin m ↦ ModuleCat.ofHom (LinearMap.proj j))
      inv := biproduct.desc (fun j : Fin m ↦ ModuleCat.ofHom (LinearMap.single R (fun _ ↦ R) j))
      hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext fun f ↦ funext fun j ↦ by
        have hsum : biproduct.lift (fun j' : Fin m ↦ ModuleCat.ofHom (LinearMap.proj j')) ≫
            biproduct.desc (fun j' : Fin m ↦ ModuleCat.ofHom (LinearMap.single R (fun _ ↦ R) j')) =
            ∑ j' : Fin m, ModuleCat.ofHom (LinearMap.proj j') ≫
              ModuleCat.ofHom (LinearMap.single R (fun _ ↦ R) j') := by
          rw [← Category.comp_id (biproduct.lift _), ← biproduct.total,
            Preadditive.comp_sum, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun j' _ ↦ ?_
          rw [Category.assoc, Category.assoc, biproduct.ι_desc, ← Category.assoc, biproduct.lift_π]
        have hf := ConcreteCategory.congr_hom hsum f
        simpa [ModuleCat.hom_sum, Finset.sum_apply, Pi.single_apply] using congrFun hf j
      inv_hom_id := by
        apply biproduct.hom_ext'; intro j; apply biproduct.hom_ext; intro j'
        simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
        by_cases hjj : j = j'
        · subst hjj; rw [biproduct.ι_π_self]
          exact ModuleCat.hom_ext <| LinearMap.ext fun r ↦
            Pi.single_eq_same (M := fun _ : Fin m ↦ R) j r
        · rw [biproduct.ι_π_ne _ hjj]
          exact ModuleCat.hom_ext <| LinearMap.ext fun r ↦
            Pi.single_eq_of_ne (M := fun _ : Fin m ↦ R) (Ne.symm hjj) r }
  let retSpecTilde := (retractOfIso retMod (eqToIso hPe) eFmodBiprod).map (tilde.functor R)
  have : E'.IsFinitePresentation := Evb.property.2
  have : E'.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation E'
  have hIsoE' : IsIso E'.fromTildeΓ := isIso_fromTildeΓ_of_isQuasicoherent E'
  let eTildeBiprod : (tilde.functor R).obj (⨁ fun _ : Fin m ↦ ModuleCat.of R R) ≅
      ⨁ fun _ : Fin m ↦ 𝟙_ (Spec R).Modules :=
    Functor.mapBiproduct (tilde.functor R) _ ≪≫
      biproduct.mapIso (fun _ : Fin m ↦ AlgebraicGeometry.tildeSelf)
  let retSpec := retractOfIso retSpecTilde (@asIso _ _ _ _ E'.fromTildeΓ hIsoE') eTildeBiprod
  let eE : (Scheme.Modules.pullback X.isoSpec.hom).obj E' ≅ E :=
    (pullbackComp X.isoSpec.hom X.isoSpec.inv).app E ≪≫
      (pullbackCongr X.isoSpec.hom_inv_id).app E ≪≫ (pullbackId X).app E
  let ePullBiprod :
      (Scheme.Modules.pullback X.isoSpec.hom).obj (⨁ fun _ : Fin m ↦ 𝟙_ (Spec R).Modules) ≅
        ⨁ fun _ : Fin m ↦ 𝟙_ X.Modules :=
    Functor.mapBiproduct (Scheme.Modules.pullback X.isoSpec.hom) _ ≪≫
      biproduct.mapIso (fun _ : Fin m ↦ pullbackObjUnitIso X.isoSpec.hom)
  exact ⟨m, ⟨retractOfIso (retSpec.map (Scheme.Modules.pullback X.isoSpec.hom)) eE ePullBiprod⟩⟩

/-- **Affine invertible-sheaf mutual generation**: on any affine scheme `X`, any invertible sheaf
`L : InvertibleSheaf X` and the structure sheaf `𝟙_ X.Modules` each embed as a retract of a finite
biproduct of copies of the other. -/
theorem exists_retract_biproduct_of_isInvertible_affine {X : Scheme.{u}} [IsAffine X]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) :
    (∃ n : ℕ, Nonempty (Retract (𝟙_ X.Modules) (⨁ fun _ : Fin n ↦ L.obj))) ∧
      (∃ m : ℕ, Nonempty (Retract L.obj (⨁ fun _ : Fin m ↦ 𝟙_ X.Modules))) := by
  have : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  have hL : isFiniteLocallyFree X L.obj :=
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree X).obj L).property
  have hLdual : isFiniteLocallyFree X L.obj.dual :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj L ▸
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree X).obj
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual L)).property
  obtain ⟨m, ⟨retL⟩⟩ := exists_retract_biproduct_unit_of_isFiniteLocallyFree_affine hL
  obtain ⟨n, ⟨retDual⟩⟩ := exists_retract_biproduct_unit_of_isFiniteLocallyFree_affine hLdual
  let eEval : (tensorLeft L.obj).obj L.obj.dual ≅ 𝟙_ X.Modules :=
    isoOfSheafIso X (TauCeti.AlgebraicGeometry.InvertibleSheaf.evaluationDualIsoSheaf L)
  let eTensorBiprod : (tensorLeft L.obj).obj (⨁ fun _ : Fin n ↦ 𝟙_ X.Modules) ≅
      ⨁ fun _ : Fin n ↦ L.obj :=
    Functor.mapBiproduct (tensorLeft L.obj) _ ≪≫ biproduct.mapIso (fun _ : Fin n ↦ ρ_ L.obj)
  exact ⟨⟨n, ⟨retractOfIso (retDual.map (tensorLeft L.obj)) eEval eTensorBiprod⟩⟩, ⟨m, ⟨retL⟩⟩⟩
end AffineInvertibleGeneration
end AlgebraicGeometry.Scheme.Modules

/-! ### Section 3: Smooth-Variety LCI Bridge and Derived Stalk Conservativity -/

namespace AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme
section LocallyCompleteIntersection
/-- Every smooth variety over a field `K` is a locally complete intersection scheme. -/
theorem IsSmoothVarietyOver.isLocallyCompleteIntersection {X : Scheme.{u}} (K : Type u) [Field K]
    [X.Over (Spec (.of K))] [X.IsSmoothVarietyOver K] : X.IsLocallyCompleteIntersection := by
  have := IsSmoothVarietyOver.isRegular (X := X) K; infer_instance
end LocallyCompleteIntersection
end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Modules
open _root_.AlgebraicGeometry.Scheme.Modules
section StalkFunctorAndConservativity
/-- The stalk functor `X.Modules ⥤ ModuleCat.{u} (X.presheaf.stalk x)` sending `M` to `M_x`. -/
@[expose] noncomputable def stalkFunctor (X : Scheme.{u}) (x : X) :
    X.Modules ⥤ ModuleCat.{u} (X.presheaf.stalk x) where
  obj M := ModuleCat.of (X.presheaf.stalk x) (M.presheaf.stalk x)
  map φ := ModuleCat.ofHom (_root_.PresheafOfModules.stalkMapCommRing (S := X.presheaf) x φ.val)
  map_id M := ModuleCat.hom_ext <| LinearMap.ext fun s ↦ by
    obtain ⟨U, hx, m, rfl⟩ := M.presheaf.exists_germ_eq s
    exact _root_.PresheafOfModules.stalkMapCommRing_germ (S := X.presheaf) x
      (𝟙 M : M ⟶ M).val U hx m
  map_comp φ ψ := ModuleCat.hom_ext <| LinearMap.ext fun s ↦ by
    obtain ⟨U, hx, m, rfl⟩ := (_ : X.Modules).presheaf.exists_germ_eq s
    exact (_root_.PresheafOfModules.stalkMapCommRing_germ (S := X.presheaf) x
      (φ.val ≫ ψ.val) U hx m).trans
      ((_root_.PresheafOfModules.stalkMapCommRing_germ (S := X.presheaf) x ψ.val U hx _).symm.trans
        (congrArg _ (_root_.PresheafOfModules.stalkMapCommRing_germ (S := X.presheaf) x
          φ.val U hx m).symm))

/-- Definitional unfolding of `(stalkFunctor X x).obj M`. -/
@[grind =] lemma stalkFunctor_obj (X : Scheme.{u}) (x : X) (M : X.Modules) :
    (stalkFunctor X x).obj M = ModuleCat.of (X.presheaf.stalk x) (M.presheaf.stalk x) := rfl

/-- `(stalkFunctor X x).map φ` sends the germ of `m ∈ Γ(M, U)` at `x ∈ U` to the germ of
`φ.app U m`. -/
@[simp, grind =] lemma stalkFunctor_map_germ {X : Scheme.{u}} {M N : X.Modules} (x : X) (φ : M ⟶ N)
    (U : X.Opens) (hx : x ∈ U) (m : Γ(M, U)) :
    (stalkFunctor X x).map φ (M.presheaf.germ U x hx m) = N.presheaf.germ U x hx (φ.app U m) :=
  _root_.PresheafOfModules.stalkMapCommRing_germ (S := X.presheaf) x φ.val U hx m

/-- `stalkFunctor X x` is an additive functor. -/
noncomputable instance instAdditiveStalkFunctor (X : Scheme.{u}) (x : X) :
    (stalkFunctor X x).Additive where
  map_add {M N φ ψ} := ModuleCat.hom_ext <| LinearMap.ext fun s ↦ by
    obtain ⟨U, hx, m, rfl⟩ := M.presheaf.exists_germ_eq s
    change (stalkFunctor X x).map (φ + ψ) (M.presheaf.germ U x hx m) =
      (stalkFunctor X x).map φ (M.presheaf.germ U x hx m) +
        (stalkFunctor X x).map ψ (M.presheaf.germ U x hx m)
    rw [stalkFunctor_map_germ, stalkFunctor_map_germ, stalkFunctor_map_germ]
    exact map_add (N.presheaf.germ U x hx).hom (φ.app U m) (ψ.app U m)

private lemma toSheaf_stalk_germ_eq {X : Scheme.{u}} {M N : X.Modules} (x : X)
    (φ : M ⟶ N) (s : M.presheaf.stalk x) :
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).map φ).hom) s =
      (stalkFunctor X x).map φ s := by
  obtain ⟨U, hx, m, rfl⟩ := M.presheaf.exists_germ_eq s
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).map φ).hom m).trans
    (stalkFunctor_map_germ x φ U hx m).symm

private lemma stalkFunctor_mono_iff {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) :
    Mono φ ↔ ∀ x : X, Mono ((stalkFunctor X x).map φ) := by
  refine ⟨fun _ x ↦ ?_, fun h ↦ ?_⟩
  · have hm_sh := (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).map_mono φ
    have hinj := (AddCommGrpCat.mono_iff_injective _).1
      ((TopCat.Presheaf.mono_iff_stalk_mono _).1 hm_sh x)
    exact (ModuleCat.mono_iff_injective _).2 fun s₁ s₂ hs ↦
      hinj ((toSheaf_stalk_germ_eq x φ s₁).trans (hs.trans (toSheaf_stalk_germ_eq x φ s₂).symm))
  · refine (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).mono_of_mono_map ?_
    rw [TopCat.Presheaf.mono_iff_stalk_mono]; intro x; have := h x
    have hinj := (ModuleCat.mono_iff_injective ((stalkFunctor X x).map φ)).1 inferInstance
    exact (AddCommGrpCat.mono_iff_injective _).2 fun s₁ s₂ hs ↦
      hinj ((toSheaf_stalk_germ_eq x φ s₁).symm.trans (hs.trans (toSheaf_stalk_germ_eq x φ s₂)))

private lemma stalkFunctor_epi_iff {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) :
    Epi φ ↔ ∀ x : X, Epi ((stalkFunctor X x).map φ) := by
  let S : ShortComplex X.Modules := ShortComplex.mk φ (0 : N ⟶ 0) comp_zero
  rw [← S.exact_iff_epi rfl]; refine ⟨fun hEx x ↦ ?_, fun h ↦ ?_⟩
  · have hExStalk := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact (C := AddCommGrpCat.{u})
      (X := X) (S.map (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X))).1
      (hEx.map (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X)) x
    refine (ModuleCat.epi_iff_surjective _).2 fun t ↦ ?_
    obtain ⟨s, hs⟩ := (ShortComplex.ab_exact_iff _).1 hExStalk t (by
      have hZ := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map_isZero
        ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).map_isZero
          ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).map_isZero (isZero_zero _)))
      exact AddCommGrpCat.isZero_iff_subsingleton.1 hZ |>.elim _ _)
    exact ⟨s, (toSheaf_stalk_germ_eq x φ s).symm.trans hs⟩
  · refine (ShortComplex.exact_map_iff_of_faithful S
      (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X)).1
      ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact (C := AddCommGrpCat.{u}) (X := X)
        (S.map (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X))).2 fun x ↦ ?_)
    rw [ShortComplex.ab_exact_iff]; intro t _; have := h x
    obtain ⟨s, rfl⟩ := (ModuleCat.epi_iff_surjective ((stalkFunctor X x).map φ)).1 inferInstance t
    exact ⟨s, toSheaf_stalk_germ_eq x φ s⟩

private lemma stalkFunctor_shortExact {X : Scheme.{u}} (x : X) {S : ShortComplex X.Modules}
    (hS : S.ShortExact) : (S.map (stalkFunctor X x)).ShortExact := by
  have hExAb := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact (C := AddCommGrpCat.{u}) (X := X)
    (S.map (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X))).1
    (TauCeti.AlgebraicGeometry.Scheme.Modules.shortExact_map_toSheaf hS).exact x
  have := hS.mono_f; have := hS.epi_g
  refine { exact := ?_, mono_f := (stalkFunctor_mono_iff S.f).1 inferInstance x,
           epi_g := (stalkFunctor_epi_iff S.g).1 inferInstance x }
  rw [ShortComplex.moduleCat_exact_iff]; intro s hs
  obtain ⟨t, ht⟩ :=
    (ShortComplex.ab_exact_iff _).1 hExAb s ((toSheaf_stalk_germ_eq x S.g s).trans hs)
  exact ⟨t, (toSheaf_stalk_germ_eq x S.f t).symm.trans ht⟩

/-- `stalkFunctor X x` preserves finite limits (left exactness of module stalks). -/
noncomputable instance instPreservesFiniteLimitsStalkFunctor (X : Scheme.{u}) (x : X) :
    PreservesFiniteLimits (stalkFunctor X x) := by
  rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
  exact fun S hS ↦ ⟨(stalkFunctor_shortExact x hS).exact, (stalkFunctor_shortExact x hS).mono_f⟩

/-- `stalkFunctor X x` preserves finite colimits (right exactness of module stalks). -/
noncomputable instance instPreservesFiniteColimitsStalkFunctor (X : Scheme.{u}) (x : X) :
    PreservesFiniteColimits (stalkFunctor X x) := by
  rw [Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi]
  exact fun S hS ↦ ⟨(stalkFunctor_shortExact x hS).exact, (stalkFunctor_shortExact x hS).epi_g⟩

/-- **Stalkwise isomorphism criterion in `X.Modules`**: `f : M ⟶ N` is an isomorphism iff
`(stalkFunctor X x).map f` is an isomorphism at every point `x : X`. -/
@[grind =] theorem isIso_iff_forall_stalkFunctor_isIso {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) : IsIso f ↔ ∀ x : X, IsIso ((stalkFunctor X x).map f) := by
  refine ⟨fun h x ↦ by have := h; infer_instance, fun h ↦ ?_⟩
  have : Mono f := (stalkFunctor_mono_iff f).2 fun x ↦ by have := h x; infer_instance
  have : Epi f := (stalkFunctor_epi_iff f).2 fun x ↦ by have := h x; infer_instance
  exact isIso_of_mono_of_epi f

/-- The exact derived stalk functor
`stalkDerivedFunctor X x : DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} 𝒪_{X, x})`. -/
@[expose] noncomputable def stalkDerivedFunctor (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]
    (x : X) [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk x))] :
    DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} (X.presheaf.stalk x)) :=
  (stalkFunctor X x).mapDerivedCategory

/-- Definitional unfolding of `stalkDerivedFunctor X x`. -/
lemma stalkDerivedFunctor_def (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules] (x : X)
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk x))] :
    stalkDerivedFunctor X x = (stalkFunctor X x).mapDerivedCategory := rfl

/-- `stalkDerivedFunctor X x` commutes with `ℤ`-shifts. -/
noncomputable instance instCommShiftStalkDerivedFunctor (X : Scheme.{u})
    [HasDerivedCategory.{w} X.Modules] (x : X)
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk x))] :
    (stalkDerivedFunctor X x).CommShift ℤ :=
  inferInstanceAs ((stalkFunctor X x).mapDerivedCategory.CommShift ℤ)

/-- `stalkDerivedFunctor X x` is a triangulated functor. -/
instance instIsTriangulatedStalkDerivedFunctor (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]
    (x : X) [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk x))] :
    (stalkDerivedFunctor X x).IsTriangulated :=
  inferInstanceAs ((stalkFunctor X x).mapDerivedCategory.IsTriangulated)

/-- `stalkDerivedFunctor X x` commutes with `DerivedCategory.singleFunctor` in every degree `n`. -/
@[expose] noncomputable def stalkDerivedFunctorSingleIso (X : Scheme.{u})
    [HasDerivedCategory.{w} X.Modules] (x : X)
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk x))] (n : ℤ) :
    DerivedCategory.singleFunctor X.Modules n ⋙ stalkDerivedFunctor X x ≅
      stalkFunctor X x ⋙ DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) n :=
  (stalkFunctor X x).mapDerivedCategorySingleFunctor n

/-- Natural isomorphism identifying degree-`n` cohomology of `stalkDerivedFunctor X x` with the
stalk of degree-`n` cohomology. -/
noncomputable def stalkDerivedFunctorHomologyNatIso (X : Scheme.{u})
    [HasDerivedCategory.{w} X.Modules] (x : X)
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk x))] (n : ℤ) :
    stalkDerivedFunctor X x ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} (X.presheaf.stalk x)) n ≅
      DerivedCategory.homologyFunctor X.Modules n ⋙ stalkFunctor X x := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (X.presheaf.stalk x)) n
  have : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso X.Modules (.up ℤ))
      (((stalkFunctor X x).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) ⋙ H)
      (stalkDerivedFunctor X x ⋙ H) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (stalkFunctor X x).mapDerivedCategoryFactors H⟩
  have : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso X.Modules (.up ℤ))
      (HomologicalComplex.homologyFunctor X.Modules (.up ℤ) n ⋙ stalkFunctor X x)
      (DerivedCategory.homologyFunctor X.Modules n ⋙ stalkFunctor X x) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors X.Modules n)
        (stalkFunctor X x)⟩
  exact Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso X.Modules (.up ℤ))
    (((stalkFunctor X x).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) ⋙ H)
    (HomologicalComplex.homologyFunctor X.Modules (.up ℤ) n ⋙ stalkFunctor X x)
    (stalkDerivedFunctor X x ⋙ H) (DerivedCategory.homologyFunctor X.Modules n ⋙ stalkFunctor X x)
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors _ n) ≪≫
      (stalkFunctor X x).mapHomologicalComplexCompHomologyFunctorIso (.up ℤ) n)

/-- **Stalkwise cohomology conservativity in `DerivedCategory X.Modules`**: a morphism `φ : K ⟶ L`
in `DerivedCategory X.Modules` is an isomorphism whenever `(stalkFunctor X x).map` of its degree-`n`
cohomology map is an isomorphism for all `x : X` and `n : ℤ`. -/
theorem isIso_of_forall_stalk_homology_isIso {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    {K L : DerivedCategory X.Modules} (φ : K ⟶ L)
    (h : ∀ (x : X) (n : ℤ),
      IsIso ((stalkFunctor X x).map ((DerivedCategory.homologyFunctor X.Modules n).map φ))) :
    IsIso φ :=
  (DerivedCategory.isIso_iff (C := X.Modules) φ).2 fun n ↦
    (isIso_iff_forall_stalkFunctor_isIso ((DerivedCategory.homologyFunctor X.Modules n).map φ)).2
      fun x ↦ h x n

/-- Companion `iff` characterization of isomorphisms in `DerivedCategory X.Modules` via stalks of
cohomology sheaves. -/
@[grind =] theorem isIso_iff_forall_stalk_homology_isIso {X : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules] {K L : DerivedCategory X.Modules} (φ : K ⟶ L) :
    IsIso φ ↔ ∀ (x : X) (n : ℤ),
      IsIso ((stalkFunctor X x).map ((DerivedCategory.homologyFunctor X.Modules n).map φ)) :=
  ⟨fun h _ _ ↦ by have := h; infer_instance, isIso_of_forall_stalk_homology_isIso φ⟩

/-- **Derived stalk conservativity**: a morphism `φ : K ⟶ L` in `DerivedCategory X.Modules` is an
isomorphism whenever `(stalkDerivedFunctor X x).map φ` is an isomorphism in
`DerivedCategory (ModuleCat.{u} 𝒪_{X, x})` for every point `x : X`. -/
theorem isIso_of_forall_stalkDerivedFunctor_isIso {X : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules]
    [∀ x : X, HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk x))]
    {K L : DerivedCategory X.Modules} (φ : K ⟶ L)
    (h : ∀ x : X, IsIso ((stalkDerivedFunctor X x).map φ)) : IsIso φ := by
  refine isIso_of_forall_stalk_homology_isIso φ fun x n ↦ ?_
  have := h x
  have hHn : IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} (X.presheaf.stalk x)) n).map
      ((stalkDerivedFunctor X x).map φ)) := inferInstance
  exact (NatIso.isIso_map_iff (stalkDerivedFunctorHomologyNatIso X x n) φ).1 hHn

/-- Companion `iff` characterization of isomorphisms in `DerivedCategory X.Modules` via
`stalkDerivedFunctor X x` across all points `x : X`. -/
@[grind =] theorem isIso_iff_forall_stalkDerivedFunctor_isIso {X : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules]
    [∀ x : X, HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk x))]
    {K L : DerivedCategory X.Modules} (φ : K ⟶ L) :
    IsIso φ ↔ ∀ x : X, IsIso ((stalkDerivedFunctor X x).map φ) :=
  ⟨fun h x ↦ by have := h; exact (stalkDerivedFunctor X x).map_isIso φ,
    isIso_of_forall_stalkDerivedFunctor_isIso φ⟩
end StalkFunctorAndConservativity
end AlgebraicGeometry.Scheme.Modules

/-! ### Section 4: Ring-Level Duality Rigidity and Noetherian Stalk Coherent Preservation -/

section RingDualityRigidity

/-- For any `R`-module `N` over a commutative ring `R` of `Module.rank R N = 1`, the generic
fiber `FractionRing R ⊗[R] N` has
`Module.finrank (FractionRing R) (FractionRing R ⊗[R] N) = 1`. -/
theorem finrank_baseChange_fractionRing_eq_one_of_rank_eq_one {R : Type u} [CommRing R]
    {N : Type*} [AddCommGroup N] [Module R N] (hr : Module.rank R N = 1) :
    Module.finrank (FractionRing R) (TensorProduct R (FractionRing R) N) = 1 := by
  have h1 : Module.finrank R N = 1 := by simp [Module.finrank, hr]
  rw [IsFractionRing.finrank_right_eq R (FractionRing R) (FractionRing R ⊗[R] N),
    (TensorProduct.comm R (FractionRing R) N).finrank_eq,
    TauCeti.IsLocalization.finrank_tensorProduct (R⁰) (FractionRing R) le_rfl N, h1]

namespace DerivedCategory

private def retractOfIsoRing {C : Type*} [Category* C] {A A' B B' : C}
    (r : Retract A B) (eA : A ≅ A') (eB : B ≅ B') : Retract A' B' where
  i := eA.inv ≫ r.i ≫ eB.hom
  r := eB.inv ≫ r.r ≫ eA.hom
  retract := by simp [r.retract_assoc]

/-- For any commutative local ring `R`, the endomorphism ring of `R[0]` in
`DerivedCategory (ModuleCat.{u} R)` is a local ring. -/
theorem isLocalRing_end_single_localRing (R : Type u) [CommRing R] [IsLocalRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    IsLocalRing (End ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
      (ModuleCat.of R R))) := by
  let S := End ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))
  let _ : Nontrivial S := ⟨⟨1, 0, fun h10 ↦ by
    have hZ : (𝟙 (ModuleCat.of R R)) = 0 :=
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map_injective
        (by simpa [Functor.map_id, Functor.map_zero] using congrArg End.asHom h10)
    exact one_ne_zero (ConcreteCategory.congr_hom hZ (1 : R))⟩⟩
  let f : R →+* S :=
    { toFun := fun r ↦
        End.of ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map
          (ModuleCat.ofHom (LinearMap.lsmul R R r)))
      map_one' := by
        apply End.ext
        have h1 : ModuleCat.ofHom (LinearMap.lsmul R R (1 : R)) = 𝟙 (ModuleCat.of R R) := by
          apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ ?_; simp
        change (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map
          (ModuleCat.ofHom (LinearMap.lsmul R R 1)) = 𝟙 _
        rw [h1]; exact CategoryTheory.Functor.map_id _ _
      map_mul' := fun r s ↦ by
        apply End.ext
        have hm : ModuleCat.ofHom (LinearMap.lsmul R R (r * s)) =
            ModuleCat.ofHom (LinearMap.lsmul R R s) ≫
              ModuleCat.ofHom (LinearMap.lsmul R R r) := by
          apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ ?_
          simp [mul_left_comm, mul_comm]
        change (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map
            (ModuleCat.ofHom (LinearMap.lsmul R R (r * s))) =
          (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map
              (ModuleCat.ofHom (LinearMap.lsmul R R s)) ≫
            (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map
              (ModuleCat.ofHom (LinearMap.lsmul R R r))
        rw [hm, Functor.map_comp]
      map_zero' := by
        apply End.ext
        have h0 : ModuleCat.ofHom (LinearMap.lsmul R R (0 : R)) = 0 := by
          apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ ?_; simp
        change (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map
          (ModuleCat.ofHom (LinearMap.lsmul R R 0)) = 0
        rw [h0, Functor.map_zero]
      map_add' := fun r s ↦ by
        apply End.ext
        have ha : ModuleCat.ofHom (LinearMap.lsmul R R (r + s)) =
            ModuleCat.ofHom (LinearMap.lsmul R R r) +
              ModuleCat.ofHom (LinearMap.lsmul R R s) := by
          apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ ?_; simp
        change (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map
            (ModuleCat.ofHom (LinearMap.lsmul R R (r + s))) =
          (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map
              (ModuleCat.ofHom (LinearMap.lsmul R R r)) +
            (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map
              (ModuleCat.ofHom (LinearMap.lsmul R R s))
        rw [ha, Functor.map_add] }
  refine IsLocalRing.of_surjective' f fun φ ↦ ?_
  obtain ⟨ψ, hψ⟩ := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map_surjective φ.asHom
  refine ⟨ψ.hom (1 : R), End.ext ?_⟩
  change (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map
      (ModuleCat.ofHom (LinearMap.lsmul R R (ψ.hom 1))) = φ.asHom
  rw [← hψ]; congr 1
  apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ ?_
  have hsm := ψ.hom.map_smul x (1 : R)
  simp only [smul_eq_mul, mul_one] at hsm
  change ψ.hom 1 * x = ψ.hom x
  rw [mul_comm, ← hsm]

/-- For any commutative local ring object `R : CommRingCat.{u}`, `End (derivedRingObj R)` in
`Dᵇ_fg(R)` is a local ring. -/
theorem isLocalRing_end_derivedRingObj (R : CommRingCat.{u}) [IsLocalRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    IsLocalRing (End (derivedRingObj R)) := by
  have := isLocalRing_end_single_localRing.{w, u} R
  let e : End (derivedRingObj R) ≃+*
      End ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) :=
    { toFun := fun φ ↦ End.of φ.asHom.hom
      invFun := fun ψ ↦ End.of (ObjectProperty.homMk ψ.asHom)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact e.symm.isLocalRing

/-- `1`-thickening membership in `Dᵇ_fg(R)` agrees with `1`-thickening membership in
`DerivedCategory (ModuleCat.{u} R)` whenever `R` is Noetherian. -/
theorem thickening_one_derivedFiniteBounded_iff (R : CommRingCat.{u}) [IsNoetherianRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (A B : (derivedFiniteBounded R).FullSubcategory) :
    (ObjectProperty.singleton B).thickening 1 A ↔
      (ObjectProperty.singleton B.obj).thickening 1 A.obj := by
  let Q := derivedFiniteBounded R
  rw [ObjectProperty.thickening_fullSubcategory_iff Q (ObjectProperty.singleton B) 1 A]
  have hmap :
      (ObjectProperty.singleton B).map Q.ι = (ObjectProperty.singleton B.obj).isoClosure := by
    ext Y
    simpa [ObjectProperty.prop_map_iff, ObjectProperty.prop_isoClosure_iff] using
      ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩
  rw [hmap, ObjectProperty.thickening_isoClosure]

/-- **standard Lean axioms Ring Duality + Shift-Forcing Retract Theorem**:
Given a `RingDualizingEquiv` `D` over a Noetherian ring `R`, objects `A, B ∈ Dᵇ_fg(R)` with
`IsLocalRing (End A)` and `A ∈ ⟨B⟩_1`, if `D.dualObj A ≅ M[-d]` and `D.dualObj B ≅ N[-d]`
(concentrated in the same shift `-d`) with `¬ IsZero M`, then `A` is a retract of `B` in
`Dᵇ_fg(R)` and `M` is a retract of `N` in `ModuleCat.{u} R`. -/
theorem retract_of_dual_single_shift_of_thickening_one_ring {R : CommRingCat.{u}}
    [IsNoetherianRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {ωD : (derivedFiniteBounded R).FullSubcategory} (D : RingDualizingEquiv R ωD)
    {A B : (derivedFiniteBounded R).FullSubcategory} [IsLocalRing (End A)]
    (hAB : (ObjectProperty.singleton B).thickening 1 A) {M N : ModuleCat.{u} R} (d : ℤ)
    (eA : (D.dualObj A).obj ≅ ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M)⟦-d⟧)
    (eB : (D.dualObj B).obj ≅ ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)⟦-d⟧)
    (hM : ¬ IsZero M) :
    Nonempty (Retract A B) ∧ Nonempty (Retract M N) := by
  let Q := derivedFiniteBounded R
  obtain ⟨n, ⟨rAn⟩⟩ :=
    CategoryTheory.Triangulated.exists_retract_shift_singleton_of_isLocalRing_end hAB
  have hn0 : n = 0 := by
    by_contra hne
    let rD := D.dualRetract rAn
    let eSh : (D.dualObj (B⟦n⟧)).obj ≅
        (DerivedCategory.singleFunctor (ModuleCat.{u} R) (d + n)).obj N :=
      Q.ι.mapIso (D.dualObjShiftIso B n) ≪≫
        (Q.ι.commShiftIso (-n)).app (D.dualObj B) ≪≫
        (shiftFunctor _ (-n)).mapIso eB ≪≫
        (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} R)) (-d) (-n) (-(d + n))
          (by lia)).symm.app ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N) ≪≫
        ((DerivedCategory.singleFunctors (ModuleCat.{u} R)).shiftIso (-(d + n)) (d + n) 0
          (by lia)).app N
    let eA' : (D.dualObj A).obj ≅
        (DerivedCategory.singleFunctor (ModuleCat.{u} R) d).obj M :=
      eA ≪≫ ((DerivedCategory.singleFunctors (ModuleCat.{u} R)).shiftIso (-d) d 0
        (neg_add_cancel d)).app M
    let rSin := retractOfIsoRing (rD.map Q.ι) eA' eSh
    let rHom := rSin.map (DerivedCategory.homologyFunctor (ModuleCat.{u} R) d)
    let rM := retractOfIsoRing rHom
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) d).app M)
      (Iso.refl _)
    have hZ : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) d).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) (d + n)).obj N)) := by
      rcases lt_or_gt_of_ne (show d ≠ d + n by lia) with hlt | hgt
      · exact DerivedCategory.isZero_of_isGE _ (d + n) d hlt
      · exact DerivedCategory.isZero_of_isLE _ (d + n) d hgt
    have hid : (𝟙 M : M ⟶ M) = 0 := by
      have h := rM.retract
      rw [hZ.eq_of_src rM.r 0, comp_zero] at h
      exact h.symm
    exact hM ⟨fun Z ↦ ⟨⟨0⟩, fun f ↦ by
        rw [← Category.id_comp f, hid, zero_comp]; rfl⟩,
      fun Z ↦ ⟨⟨0⟩, fun f ↦ by rw [← Category.comp_id f, hid, comp_zero]; rfl⟩⟩
  subst hn0
  let rAB : Retract A B := retractOfIsoRing rAn (Iso.refl A) ((shiftFunctorZero _ ℤ).app B)
  let eA' : (D.dualObj A).obj ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} R) d).obj M :=
    eA ≪≫ ((DerivedCategory.singleFunctors (ModuleCat.{u} R)).shiftIso (-d) d 0
      (neg_add_cancel d)).app M
  let eB' : (D.dualObj B).obj ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} R) d).obj N :=
    eB ≪≫ ((DerivedCategory.singleFunctors (ModuleCat.{u} R)).shiftIso (-d) d 0
      (neg_add_cancel d)).app N
  let rD := (D.dualRetract rAB).map Q.ι
  let rMN := retractOfIsoRing
    ((retractOfIsoRing rD eA' eB').map (DerivedCategory.homologyFunctor (ModuleCat.{u} R) d))
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) d).app M)
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) d).app N)
  exact ⟨⟨rAB⟩, ⟨rMN⟩⟩

/-- **standard Lean axioms Ring Duality + Rank-`1` Torsion-Free Rigidity Theorem**:
Over a Noetherian integral domain `R` with a `RingDualizingEquiv` `D`, if `A, B ∈ Dᵇ_fg(R)`
satisfy `IsLocalRing (End A)` and `A.obj ∈ ⟨B.obj⟩_1`, with `D.dualObj A ≅ M[-d]` and
`D.dualObj B ≅ N[-d]` where `M` is nontrivial and `N` is torsion-free of rank `1`, then `M ≅ N`,
`D.dualObj A ≅ D.dualObj B`, and `A ≅ B` in `Dᵇ_fg(R)`. -/
theorem iso_of_dual_single_shift_of_rank_one_torsionFree_ring {R : CommRingCat.{u}}
    [IsDomain R] [IsNoetherianRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {ωD : (derivedFiniteBounded R).FullSubcategory} (D : RingDualizingEquiv R ωD)
    {A B : (derivedFiniteBounded R).FullSubcategory} [IsLocalRing (End A)]
    (hAB : (ObjectProperty.singleton B.obj).thickening 1 A.obj)
    {M N : ModuleCat.{u} R} (d : ℤ)
    (eA : (D.dualObj A).obj ≅ ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M)⟦-d⟧)
    (eB : (D.dualObj B).obj ≅ ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)⟦-d⟧)
    [Nontrivial M] [Module.IsTorsionFree R N] (hrank : Module.rank R N = 1) :
    Nonempty (M ≅ N) ∧ Nonempty (D.dualObj A ≅ D.dualObj B) ∧ Nonempty (A ≅ B) := by
  let Q := derivedFiniteBounded R
  have hAB' : (ObjectProperty.singleton B).thickening 1 A :=
    (thickening_one_derivedFiniteBounded_iff R A B).mpr hAB
  have hnotZ : ¬ IsZero M := fun hZ ↦ by
    obtain ⟨m₁, m₂, hne⟩ := exists_pair_ne M
    exact hne ((ModuleCat.isZero_iff_subsingleton.1 hZ).elim m₁ m₂)
  obtain ⟨⟨rAB⟩, -⟩ :=
    retract_of_dual_single_shift_of_thickening_one_ring D hAB' d eA eB hnotZ
  let rD := D.dualRetract rAB
  let eA' : (D.dualObj A).obj ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} R) d).obj M :=
    eA ≪≫ ((DerivedCategory.singleFunctors (ModuleCat.{u} R)).shiftIso (-d) d 0
      (neg_add_cancel d)).app M
  let eB' : (D.dualObj B).obj ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} R) d).obj N :=
    eB ≪≫ ((DerivedCategory.singleFunctors (ModuleCat.{u} R)).shiftIso (-d) d 0
      (neg_add_cancel d)).app N
  let eHA := (DerivedCategory.homologyFunctor (ModuleCat.{u} R) d).mapIso eA'
  let eHB := (DerivedCategory.homologyFunctor (ModuleCat.{u} R) d).mapIso eB'
  let retH := retractOfIsoRing
    ((rD.map Q.ι).map (DerivedCategory.homologyFunctor (ModuleCat.{u} R) d)) eHA eHB
  let retMN := retractOfIsoRing retH
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) d).app M)
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) d).app N)
  have hfin := finrank_baseChange_fractionRing_eq_one_of_rank_eq_one hrank
  obtain ⟨hiMN, _⟩ := ModuleCat.isIso_of_retract_of_rank_one_torsionFree hfin retMN
  have hiH : IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) d).map (Q.ι.map rD.i)) := by
    have hretH : IsIso retH.i := by
      have h1 : IsIso (((DerivedCategory.singleFunctorCompHomologyFunctorIso
            (ModuleCat.{u} R) d).inv.app M ≫ retH.i) ≫
          (DerivedCategory.singleFunctorCompHomologyFunctorIso
            (ModuleCat.{u} R) d).hom.app N) := hiMN
      have h2 := IsIso.of_isIso_comp_right
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso
          (ModuleCat.{u} R) d).inv.app M ≫ retH.i)
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso
          (ModuleCat.{u} R) d).hom.app N)
      exact IsIso.of_isIso_comp_left
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso
          (ModuleCat.{u} R) d).inv.app M) retH.i
    have h1 : IsIso (eHA.inv ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) d).map (Q.ι.map rD.i) ≫ eHB.hom) :=
      hretH
    have h2 := IsIso.of_isIso_comp_left eHA.inv
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) d).map (Q.ι.map rD.i) ≫ eHB.hom)
    exact IsIso.of_isIso_comp_right
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) d).map (Q.ι.map rD.i)) eHB.hom
  have hiDerived : IsIso (Q.ι.map rD.i) := by
    rw [DerivedCategory.isIso_iff]
    intro n
    by_cases hnd : n = d
    · subst hnd; exact hiH
    · have hZA : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj
          (D.dualObj A).obj) := by
        have h1 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj
            ((DerivedCategory.singleFunctor (ModuleCat.{u} R) d).obj M)) := by
          rcases lt_or_gt_of_ne hnd with hlt | hgt
          · exact DerivedCategory.isZero_of_isGE _ d n hlt
          · exact DerivedCategory.isZero_of_isLE _ d n hgt
        exact h1.of_iso ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).mapIso eA')
      have hZB : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj
          (D.dualObj B).obj) := by
        have h1 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj
            ((DerivedCategory.singleFunctor (ModuleCat.{u} R) d).obj N)) := by
          rcases lt_or_gt_of_ne hnd with hlt | hgt
          · exact DerivedCategory.isZero_of_isGE _ d n hlt
          · exact DerivedCategory.isZero_of_isLE _ d n hgt
        exact h1.of_iso ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).mapIso eB')
      exact ⟨0, hZA.eq_of_src _ _, hZB.eq_of_tgt _ _⟩
  have hiD : IsIso rD.i := isIso_of_fully_faithful Q.ι rD.i
  have hrAB : IsIso rAB.r := (D.isIso_iff_dual rAB.r).mp hiD
  exact ⟨⟨@asIso _ _ _ _ retMN.i hiMN⟩, ⟨@asIso _ _ _ _ rD.i hiD⟩,
    ⟨(@asIso _ _ _ _ rAB.r hrAB).symm⟩⟩

end DerivedCategory

end RingDualityRigidity

namespace AlgebraicGeometry.Scheme.Modules
open _root_.AlgebraicGeometry.Scheme.Modules
section NoetherianStalkPreservation

/-- On any scheme `X`, the stalk `M_x` of any quasi-coherent `𝒪_X`-module `M` of finite type is
finitely generated as an `𝒪_{X, x}`-module. -/
theorem finite_stalk_of_isFiniteType {X : Scheme.{u}}
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (x : X) :
    Module.Finite (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let R := Γ(X, U)
  let A := X.presheaf.stalk x
  let N := M.presheaf.stalk x
  let p := hU.primeIdealOf ⟨x, hxU⟩
  let _ : Algebra R A := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  let _ : Module R N := M.moduleSectionStalk ⟨x, hxU⟩
  have _ : IsScalarTower R A N := M.isScalarTower_sectionStalk ⟨x, hxU⟩
  have _ : IsLocalization.AtPrime A p.asIdeal := hU.isLocalization_stalk ⟨x, hxU⟩
  have hMfin : Module.Finite R Γ(M, U) := finite_sections_of_isAffineOpen M U hU
  have hloc : IsLocalizedModule p.asIdeal.primeCompl (M.germₗ ⟨x, hxU⟩) :=
    M.isLocalizedModule_germₗ ⟨x, hxU⟩ hU
  let _ := Classical.decEq N
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := Γ(M, U))
  refine ⟨⟨s.image (M.germₗ ⟨x, hxU⟩), eq_top_iff.mpr fun n _ ↦ ?_⟩⟩
  obtain ⟨⟨m, t⟩, hm⟩ := hloc.surj n
  obtain ⟨u, hu⟩ := IsLocalization.map_units A t
  have hsm : m ∈ Submodule.span R (s : Set Γ(M, U)) := hs.symm ▸ Submodule.mem_top
  have hgm : M.germₗ ⟨x, hxU⟩ m ∈ Submodule.span A (s.image (M.germₗ ⟨x, hxU⟩) : Set N) := by
    refine Submodule.span_induction ?_
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun r _ _ ha ↦ ?_) hsm
    · intro b hb
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hb))
    · rw [LinearMap.map_smul, ← algebraMap_smul A r]
      exact Submodule.smul_mem _ _ ha
  have hn_eq : n = (u⁻¹ : Aˣ) • M.germₗ ⟨x, hxU⟩ m := by
    have h1 : (algebraMap R A t.1) • n = M.germₗ ⟨x, hxU⟩ m := by
      rw [algebraMap_smul]; exact hm
    rw [← hu] at h1
    calc n = u⁻¹ • (u • n) := by rw [inv_smul_smul]
      _ = u⁻¹ • M.germₗ ⟨x, hxU⟩ m := congrArg (u⁻¹ • ·) ((Units.smul_def u n).trans h1)
  rw [hn_eq]
  exact Submodule.smul_mem _ _ hgm

/-- On any scheme `X`, the stalk `M_x` of any finitely presented `𝒪_X`-module `M` is finitely
generated over `𝒪_{X, x}`. -/
theorem finite_stalk_of_isFinitePresentation {X : Scheme.{u}}
    (M : X.Modules) [M.IsFinitePresentation] (x : X) :
    Module.Finite (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  have : M.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M
  have : M.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation M
  exact finite_stalk_of_isFiniteType M x

/-- On any scheme `X`, `stalkDerivedFunctor X x` maps `Dᵇ_fp(X)` (and hence `Dᵇ_coh(X)` on locally
Noetherian `X`) into `Dᵇ_fg(𝒪_{X, x})`. -/
theorem derivedFiniteBounded_stalkDerivedFunctor_obj {X : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
    (hK : _root_.AlgebraicGeometry.Scheme.Modules.derivedFinitePresentationBounded X K) (x : X)
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk x))] :
    PaperLib.DerivedCategory.derivedFiniteBounded (X.presheaf.stalk x)
      ((stalkDerivedFunctor X x).obj K) := by
  refine DerivedCategory.cohomologicalBounded_mapDerivedCategory (stalkFunctor X x)
    (fun M hM ↦ ?_) hK
  have : M.IsFinitePresentation := hM
  exact (ModuleCat.isFG_iff _).2 (finite_stalk_of_isFinitePresentation M x)

end NoetherianStalkPreservation
end AlgebraicGeometry.Scheme.Modules
end PaperLib
