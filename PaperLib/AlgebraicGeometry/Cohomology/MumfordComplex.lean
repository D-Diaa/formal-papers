module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Basic

import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.LinearAlgebra.Exact
import TauCeti.RingTheory.Flat.Extensions
import TauCeti.RingTheory.Flat.Pi

/-!
# Mumford's Finite Projective Complex Approximation

This module constructs Mumford's bounded finite projective complex approximation for bounded
`ℕ`-indexed cochain complexes of flat modules over a Noetherian commutative ring `R` with
finitely generated cohomology, together with the canonical homology base-change map along any
`R`-algebra `R'`. Using descending induction from the amplitude bound `r` to build a partial
finite free approximation in positive degrees and closing off degree `0` via a finite projective
fibre product whose mapping cone is exact and universally acyclic after scalar extension, the
module produces a universal quasi-isomorphism `φ : K ⟶ C` from a bounded complex `K` of finite
projective `R`-modules.

## Main declarations

* `AlgebraicGeometry.extendScalarsComplex`:
  scalar extension functor `CochainComplex (ModuleCat R) ℕ ⥤ CochainComplex (ModuleCat R') ℕ`
  along `algebraMap R R'`.
* `AlgebraicGeometry.homologyExtendScalars`:
  canonical `R'`-linear base-change map `R' ⊗[R] H^q(C) →ₗ[R'] H^q(R' ⊗_R C)`.
* `AlgebraicGeometry.homologyExtendScalars_tmul_homologyπ`,
  `AlgebraicGeometry.homologyExtendScalars_naturality`,
  `AlgebraicGeometry.bijective_homologyExtendScalars_iff_of_isIso`:
  characterization on pure tensors, naturality in the complex, and transfer of bijectivity along
  universal quasi-isomorphisms.
* `AlgebraicGeometry.exists_finite_projective_universal_quasiIso`:
  Mumford's finite projective approximation theorem for bounded flat complexes with finitely
  generated cohomology over a Noetherian ring `R`.
-/

public section

noncomputable section

open CategoryTheory Limits Module TensorProduct
open scoped ChangeOfRings

namespace AlgebraicGeometry

universe u

section ExtendScalars

variable {R : Type u} [CommRing R]

/-- Scalar extension of `ℕ`-indexed cochain complexes of `R`-modules along `algebraMap R R'`. -/
abbrev extendScalarsComplex (R' : Type u) [CommRing R'] [Algebra R R'] :
    CochainComplex (ModuleCat.{u} R) ℕ ⥤ CochainComplex (ModuleCat.{u} R') ℕ :=
  (ModuleCat.extendScalars (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℕ)

private lemma extendScalarsAlgebraMapIso_naturality
    {R' : Type u} [CommRing R'] [Algebra R R']
    {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    (ModuleCat.extendScalars (algebraMap R R')).map f ≫
        (ModuleCat.extendScalarsAlgebraMapIso (S := R') N).hom =
      (ModuleCat.extendScalarsAlgebraMapIso (S := R') M).hom ≫
        ModuleCat.ofHom (f.hom.baseChange R') := by
  rw [← Iso.inv_comp_eq]
  refine ModuleCat.hom_ext (TensorProduct.AlgebraTensorModule.ext fun s m ↦ ?_)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    ModuleCat.hom_ofHom, LinearMap.baseChange_tmul]
  have h1 : (ModuleCat.extendScalarsAlgebraMapIso (S := R') M).inv (s ⊗ₜ[R] m) =
      s ⊗ₜ[R,algebraMap R R'] m :=
    ModuleCat.extendScalarsAlgebraMapIso_inv_tmul M s m
  have h2 : ((ModuleCat.extendScalars (algebraMap R R')).map f) (s ⊗ₜ[R,algebraMap R R'] m) =
      s ⊗ₜ[R,algebraMap R R'] (f m) :=
    ModuleCat.ExtendScalars.map_tmul (algebraMap R R') f s m
  have h3 : (ModuleCat.extendScalarsAlgebraMapIso (S := R') N).hom
      (s ⊗ₜ[R,algebraMap R R'] (f m)) = s ⊗ₜ[R] (f m) :=
    ModuleCat.extendScalarsAlgebraMapIso_hom_tmul N s (f m)
  exact (congrArg (fun x ↦ (ModuleCat.extendScalarsAlgebraMapIso (S := R') N).hom
    (((ModuleCat.extendScalars (algebraMap R R')).map f) x)) h1).trans
    ((congrArg (ModuleCat.extendScalarsAlgebraMapIso (S := R') N).hom h2).trans h3)

private def extendScalarsXEquiv (R' : Type u) [CommRing R'] [Algebra R R']
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (i : ℕ) :
    (((extendScalarsComplex R').obj C).X i : Type u) ≃ₗ[R'] R' ⊗[R] (C.X i : Type u) :=
  (ModuleCat.extendScalarsAlgebraMapIso (S := R') (C.X i)).toLinearEquiv

private lemma extendScalarsXEquiv_d (R' : Type u) [CommRing R'] [Algebra R R']
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (i j : ℕ)
    (z : ((extendScalarsComplex R').obj C).X i) :
    extendScalarsXEquiv R' C j ((((extendScalarsComplex R').obj C).d i j) z) =
      (C.d i j).hom.baseChange R' (extendScalarsXEquiv R' C i z) :=
  congrArg (fun φ ↦ φ z) (extendScalarsAlgebraMapIso_naturality (R' := R') (C.d i j))

private def shortComplexHomologyBaseChange (R' : Type u) [CommRing R'] [Algebra R R']
    (S : ShortComplex (ModuleCat.{u} R)) :
    R' ⊗[R] (S.homology : Type u) →ₗ[R']
      (((ModuleCat.extendScalars (algebraMap R R')).mapShortComplex.obj S).homology : Type u) := by
  let F := ModuleCat.extendScalars (algebraMap R R')
  let S' := F.mapShortComplex.obj S
  let _ : Module R (S'.homology : Type u) := Module.compHom _ (algebraMap R R')
  have _ : IsScalarTower R R' (S'.homology : Type u) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let mkVal (x : S.X₂) : S'.X₂ := (1 : R') ⊗ₜ[R,algebraMap R R'] x
  let mkCycle (z : LinearMap.ker S.g.hom) : S'.moduleCatLeftHomologyData.K :=
    (⟨mkVal z.1, by
      change (F.map S.g) ((1 : R') ⊗ₜ[R,algebraMap R R'] z.1) = 0
      rw [ModuleCat.ExtendScalars.map_tmul]
      have hz : S.g z.1 = 0 := LinearMap.mem_ker.mp z.2
      rw [hz, TensorProduct.tmul_zero]
      rfl⟩ : LinearMap.ker S'.g.hom)
  let toKerToHom : LinearMap.ker S.g.hom →ₗ[R] (S'.homology : Type u) :=
    { toFun := fun z ↦ S'.moduleCatHomologyIso.inv (S'.moduleCatLeftHomologyData.π (mkCycle z))
      map_add' := fun z₁ z₂ ↦ by
        have hadd : mkCycle (z₁ + z₂) = mkCycle z₁ + mkCycle z₂ := by
          apply Subtype.ext
          exact TensorProduct.tmul_add _ _ _
        rw [hadd, map_add, map_add]
      map_smul' := fun r z ↦ by
        have hsmul : mkCycle (r • z) = (algebraMap R R' r) • mkCycle z := by
          apply Subtype.ext
          apply (ModuleCat.extendScalarsAlgebraMapIso (S := R') S.X₂).toLinearEquiv.injective
          have h1 : (ModuleCat.extendScalarsAlgebraMapIso (S := R') S.X₂).hom (mkVal (r • z.1)) =
              (1 : R') ⊗ₜ[R] (r • z.1) :=
            ModuleCat.extendScalarsAlgebraMapIso_hom_tmul S.X₂ 1 (r • z.1)
          have h2 : (ModuleCat.extendScalarsAlgebraMapIso (S := R') S.X₂).hom (mkVal z.1) =
              (1 : R') ⊗ₜ[R] z.1 :=
            ModuleCat.extendScalarsAlgebraMapIso_hom_tmul S.X₂ 1 z.1
          have h3 : (ModuleCat.extendScalarsAlgebraMapIso (S := R') S.X₂).hom
              ((algebraMap R R' r) • mkVal z.1) =
              (algebraMap R R' r) • ((1 : R') ⊗ₜ[R] z.1) :=
            (map_smul (ModuleCat.extendScalarsAlgebraMapIso (S := R') S.X₂).hom.hom
              (algebraMap R R' r) (mkVal z.1)).trans (congrArg _ h2)
          refine h1.trans (Eq.trans ?_ h3.symm)
          rw [TensorProduct.smul_tmul', smul_eq_mul, ← Algebra.smul_def, TensorProduct.smul_tmul]
        change S'.moduleCatHomologyIso.inv (S'.moduleCatLeftHomologyData.π (mkCycle (r • z))) =
          (algebraMap R R' r) •
            S'.moduleCatHomologyIso.inv (S'.moduleCatLeftHomologyData.π (mkCycle z))
        rw [hsmul, map_smul, map_smul] }
  let toHom : (S.moduleCatLeftHomologyData.H : Type u) →ₗ[R] (S'.homology : Type u) :=
    (LinearMap.range S.moduleCatToCycles).liftQ toKerToHom (by
      intro z hz
      rw [LinearMap.mem_ker]
      obtain ⟨x, rfl⟩ := hz
      have hmem : (mkCycle (S.moduleCatToCycles x) : LinearMap.ker S'.g.hom) ∈
          LinearMap.range S'.moduleCatToCycles := by
        refine ⟨(1 : R') ⊗ₜ[R,algebraMap R R'] x, ?_⟩
        apply Subtype.ext
        change (F.map S.f) ((1 : R') ⊗ₜ[R,algebraMap R R'] x) =
          (1 : R') ⊗ₜ[R,algebraMap R R'] (S.f x)
        exact ModuleCat.ExtendScalars.map_tmul (algebraMap R R') S.f 1 x
      have hq : S'.moduleCatLeftHomologyData.π (mkCycle (S.moduleCatToCycles x)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hmem
      change S'.moduleCatHomologyIso.inv (S'.moduleCatLeftHomologyData.π _) = 0
      rw [hq, map_zero])
  let baseR : (S.homology : Type u) →ₗ[R] (S'.homology : Type u) :=
    { toFun := fun x ↦ toHom (S.moduleCatHomologyIso.hom x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun r x ↦ by rw [map_smul, map_smul]; rfl }
  exact LinearMap.liftBaseChange R' baseR

private lemma shortComplexHomologyBaseChange_tmul_homologyπ
    (R' : Type u) [CommRing R'] [Algebra R R']
    (S : ShortComplex (ModuleCat.{u} R))
    (z : S.cycles)
    (z' : ((ModuleCat.extendScalars (algebraMap R R')).mapShortComplex.obj S).cycles)
    (hz : (((ModuleCat.extendScalars (algebraMap R R')).mapShortComplex.obj S).iCycles) z' =
      (1 : R') ⊗ₜ[R,algebraMap R R'] (S.iCycles z)) (s : R') :
    shortComplexHomologyBaseChange R' S (s ⊗ₜ[R] S.homologyπ z) =
      s • ((ModuleCat.extendScalars (algebraMap R R')).mapShortComplex.obj S).homologyπ z' := by
  let F := ModuleCat.extendScalars (algebraMap R R')
  let S' := F.mapShortComplex.obj S
  have hπS : S.moduleCatHomologyIso.hom (S.homologyπ z) =
      S.moduleCatLeftHomologyData.π (S.moduleCatCyclesIso.hom z) :=
    S.π_moduleCatCyclesIso_hom_apply z
  have hval : S.moduleCatLeftHomologyData.i (S.moduleCatCyclesIso.hom z) = S.iCycles z :=
    S.moduleCatCyclesIso_hom_i_apply z
  have hz'val : S'.moduleCatLeftHomologyData.i (S'.moduleCatCyclesIso.hom z') = S'.iCycles z' :=
    S'.moduleCatCyclesIso_hom_i_apply z'
  have hkerEq :
      ((⟨(1 : R') ⊗ₜ[R,algebraMap R R']
          (S.moduleCatLeftHomologyData.i (S.moduleCatCyclesIso.hom z)),
        by
          change (F.map S.g) ((1 : R') ⊗ₜ[R,algebraMap R R'] _) = 0
          rw [ModuleCat.ExtendScalars.map_tmul]
          have h0 : S.g (S.moduleCatLeftHomologyData.i (S.moduleCatCyclesIso.hom z)) = 0 := by
            rw [hval]
            exact congrArg (fun ψ ↦ ψ z) S.iCycles_g
          rw [h0, TensorProduct.tmul_zero]
          rfl⟩ : LinearMap.ker S'.g.hom) :
          S'.moduleCatLeftHomologyData.K) =
      S'.moduleCatCyclesIso.hom z' := by
    apply Subtype.ext
    change ((1 : R') ⊗ₜ[R,algebraMap R R']
        (S.moduleCatLeftHomologyData.i (S.moduleCatCyclesIso.hom z)) : S'.X₂) =
      S'.moduleCatLeftHomologyData.i (S'.moduleCatCyclesIso.hom z')
    rw [hval, hz'val, hz]
    rfl
  have hπS' : S'.moduleCatHomologyIso.inv
      (S'.moduleCatLeftHomologyData.π (S'.moduleCatCyclesIso.hom z')) = S'.homologyπ z' := by
    have h1 := (S'.moduleCatCyclesIso_inv_π_apply (S'.moduleCatCyclesIso.hom z')).symm
    simpa using h1
  unfold shortComplexHomologyBaseChange
  dsimp only
  rw [LinearMap.liftBaseChange_tmul]
  congr 1
  exact (congrArg _ hπS).trans
    ((congrArg (fun k ↦ S'.moduleCatHomologyIso.inv (S'.moduleCatLeftHomologyData.π k))
      hkerEq).trans hπS')

/-- Canonical `R'`-linear base-change map on degree-`q` homology of a cochain complex of
`R`-modules: `R' ⊗[R] H^q(C) →ₗ[R'] H^q(R' ⊗_R C)`. -/
def homologyExtendScalars (R' : Type u) [CommRing R'] [Algebra R R']
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (q : ℕ) :
    R' ⊗[R] (C.homology q : Type u) →ₗ[R']
      ((((extendScalarsComplex R').obj C).homology q) : Type u) :=
  shortComplexHomologyBaseChange R' (C.sc q)

/-- Characterization of `homologyExtendScalars` on pure tensors `s ⊗ₜ [z]`. -/
lemma homologyExtendScalars_tmul_homologyπ
    (R' : Type u) [CommRing R'] [Algebra R R']
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (q : ℕ)
    (z : (C.sc q).cycles)
    (z' : (((extendScalarsComplex R').obj C).sc q).cycles)
    (hz : (((extendScalarsComplex R').obj C).sc q).iCycles z' =
      (1 : R') ⊗ₜ[R,algebraMap R R'] ((C.sc q).iCycles z)) (s : R') :
    homologyExtendScalars R' C q (s ⊗ₜ[R] (C.sc q).homologyπ z) =
      s • (((extendScalarsComplex R').obj C).sc q).homologyπ z' :=
  shortComplexHomologyBaseChange_tmul_homologyπ R' (C.sc q) z z' hz s

/-- Naturality of `homologyExtendScalars` with respect to morphisms of cochain complexes. -/
lemma homologyExtendScalars_naturality
    (R' : Type u) [CommRing R'] [Algebra R R']
    {K C : CochainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ C) (q : ℕ) :
    (HomologicalComplex.homologyMap ((extendScalarsComplex R').map φ) q).hom ∘ₗ
        homologyExtendScalars R' K q =
      homologyExtendScalars R' C q ∘ₗ
        (HomologicalComplex.homologyMap φ q).hom.baseChange R' := by
  let F := ModuleCat.extendScalars (algebraMap R R')
  let K' := (extendScalarsComplex R').obj K
  let C' := (extendScalarsComplex R').obj C
  let φ' := (extendScalarsComplex R').map φ
  refine LinearMap.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul s h =>
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul]
    have hsurj : Function.Surjective (K.sc q).homologyπ :=
      (ModuleCat.epi_iff_surjective _).mp inferInstance
    obtain ⟨z, rfl⟩ := hsurj h
    let zK'Val : (K'.sc q).moduleCatLeftHomologyData.K :=
      (⟨((1 : R') ⊗ₜ[R,algebraMap R R'] ((K.sc q).iCycles z) : (K'.sc q).X₂), by
        change (F.map ((K.sc q).g)) ((1 : R') ⊗ₜ[R,algebraMap R R'] ((K.sc q).iCycles z)) = 0
        rw [ModuleCat.ExtendScalars.map_tmul]
        have h0 : (K.sc q).g ((K.sc q).iCycles z) = 0 :=
          congrArg (fun ψ ↦ ψ z) (K.sc q).iCycles_g
        rw [h0, TensorProduct.tmul_zero]
        rfl⟩ : LinearMap.ker (K'.sc q).g.hom)
    let zK' : (K'.sc q).cycles := (K'.sc q).moduleCatCyclesIso.inv zK'Val
    have hzK' : (K'.sc q).iCycles zK' =
        (1 : R') ⊗ₜ[R,algebraMap R R'] ((K.sc q).iCycles z) :=
      (K'.sc q).moduleCatCyclesIso_inv_iCycles_apply zK'Val
    let zC : (C.sc q).cycles :=
      ShortComplex.cyclesMap ((HomologicalComplex.shortComplexFunctor _ _ q).map φ) z
    let zC' : (C'.sc q).cycles :=
      ShortComplex.cyclesMap ((HomologicalComplex.shortComplexFunctor _ _ q).map φ') zK'
    have hzC' : (C'.sc q).iCycles zC' =
        (1 : R') ⊗ₜ[R,algebraMap R R'] ((C.sc q).iCycles zC) := by
      have h1 : (C'.sc q).iCycles zC' = φ'.f q ((K'.sc q).iCycles zK') :=
        congrArg (fun ψ ↦ ψ zK')
          (ShortComplex.cyclesMap_i ((HomologicalComplex.shortComplexFunctor _ _ q).map φ'))
      have h2 : (C.sc q).iCycles zC = φ.f q ((K.sc q).iCycles z) :=
        congrArg (fun ψ ↦ ψ z)
          (ShortComplex.cyclesMap_i ((HomologicalComplex.shortComplexFunctor _ _ q).map φ))
      rw [h1, hzK', h2]
      exact ModuleCat.ExtendScalars.map_tmul (algebraMap R R') (φ.f q) 1 ((K.sc q).iCycles z)
    have hKtmul := homologyExtendScalars_tmul_homologyπ R' K q z zK' hzK' s
    have hmapK : (HomologicalComplex.homologyMap φ q).hom ((K.sc q).homologyπ z) =
        (C.sc q).homologyπ zC :=
      congrArg (fun ψ ↦ ψ z)
        (ShortComplex.homologyπ_naturality ((HomologicalComplex.shortComplexFunctor _ _ q).map φ))
    have hmapK' : (HomologicalComplex.homologyMap φ' q).hom ((K'.sc q).homologyπ zK') =
        (C'.sc q).homologyπ zC' :=
      congrArg (fun ψ ↦ ψ zK')
        (ShortComplex.homologyπ_naturality ((HomologicalComplex.shortComplexFunctor _ _ q).map φ'))
    have hsmul : (HomologicalComplex.homologyMap φ' q).hom (s • (K'.sc q).homologyπ zK') =
        s • (HomologicalComplex.homologyMap φ' q).hom ((K'.sc q).homologyπ zK') :=
      map_smul (HomologicalComplex.homologyMap φ' q).hom s _
    exact (congrArg (HomologicalComplex.homologyMap φ' q).hom hKtmul).trans
      (hsmul.trans ((congrArg (s • ·) hmapK').trans
        ((homologyExtendScalars_tmul_homologyπ R' C q zC zC' hzC' s).symm.trans
          (congrArg (fun y ↦ homologyExtendScalars R' C q (s ⊗ₜ[R] y)) hmapK.symm))))

/-- Bijectivity of `homologyExtendScalars` transfers along a morphism of complexes inducing
isomorphisms on `H^q` before and after scalar extension. -/
lemma bijective_homologyExtendScalars_iff_of_isIso
    (R' : Type u) [CommRing R'] [Algebra R R']
    {K C : CochainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ C) (q : ℕ)
    [IsIso (HomologicalComplex.homologyMap φ q)]
    [IsIso (HomologicalComplex.homologyMap ((extendScalarsComplex R').map φ) q)] :
    Function.Bijective (homologyExtendScalars R' C q) ↔
      Function.Bijective (homologyExtendScalars R' K q) := by
  have hnat := homologyExtendScalars_naturality R' φ q
  have hφ' : Function.Bijective
      (HomologicalComplex.homologyMap ((extendScalarsComplex R').map φ) q).hom :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hφ : Function.Bijective ((HomologicalComplex.homologyMap φ q).hom.baseChange R') := by
    let e : (K.homology q : Type u) ≃ₗ[R] (C.homology q : Type u) :=
      (asIso (HomologicalComplex.homologyMap φ q)).toLinearEquiv
    have he : (HomologicalComplex.homologyMap φ q).hom.baseChange R' =
        (e.baseChange R R' _ _).toLinearMap := rfl
    rw [he]
    exact (e.baseChange R R' _ _).bijective
  constructor
  · intro hC
    have hcomp : Function.Bijective
        (homologyExtendScalars R' C q ∘ₗ
          (HomologicalComplex.homologyMap φ q).hom.baseChange R') :=
      hC.comp hφ
    rw [← hnat] at hcomp
    exact Function.Bijective.of_comp_iff' hφ' _ |>.mp hcomp
  · intro hK
    have hcomp : Function.Bijective
        ((HomologicalComplex.homologyMap ((extendScalarsComplex R').map φ) q).hom ∘ₗ
          homologyExtendScalars R' K q) :=
      hφ'.comp hK
    rw [hnat] at hcomp
    exact Function.Bijective.of_comp_iff _ hφ |>.mp hcomp

end ExtendScalars

section QuotHomology

variable {R : Type u} [CommRing R]

private def prevObj (C : CochainComplex (ModuleCat.{u} R) ℕ) : ℕ → Type u
  | 0 => PUnit
  | m + 1 => C.X m

private instance instAddCommGroupPrevObj (C : CochainComplex (ModuleCat.{u} R) ℕ) (q : ℕ) :
    AddCommGroup (prevObj C q) := by
  cases q with
  | zero => exact inferInstanceAs (AddCommGroup PUnit)
  | succ m => exact (C.X m).isAddCommGroup

private instance instModulePrevObj (C : CochainComplex (ModuleCat.{u} R) ℕ) (q : ℕ) :
    Module R (prevObj C q) := by
  cases q with
  | zero => exact inferInstanceAs (Module R PUnit)
  | succ m => exact (C.X m).isModule

private def prevDiff (C : CochainComplex (ModuleCat.{u} R) ℕ) :
    ∀ q : ℕ, prevObj C q →ₗ[R] (C.X q : Type u)
  | 0 => 0
  | m + 1 => (C.d m (m + 1)).hom

private lemma nextDiff_comp_prevDiff (C : CochainComplex (ModuleCat.{u} R) ℕ) (q : ℕ) :
    (C.d q (q + 1)).hom ∘ₗ prevDiff C q = 0 := by
  cases q with
  | zero => simp [prevDiff]
  | succ m => exact ModuleCat.hom_ext_iff.mp (C.d_comp_d m (m + 1) (m + 2))

private lemma prev_up_zero : (ComplexShape.up ℕ).prev 0 = 0 := by
  simp [ComplexShape.prev]

private lemma prev_up_succ (m : ℕ) : (ComplexShape.up ℕ).prev (m + 1) = m :=
  (ComplexShape.up ℕ).prev_eq' (show m + 1 = m + 1 from rfl)

private lemma next_up (q : ℕ) : (ComplexShape.up ℕ).next q = q + 1 :=
  (ComplexShape.up ℕ).next_eq' rfl

private def homologyLinearEquivQuot (C : CochainComplex (ModuleCat.{u} R) ℕ) (q : ℕ) :
    (C.homology q : Type u) ≃ₗ[R]
      LinearMap.ker (C.d q (q + 1)).hom ⧸
        LinearMap.range ((prevDiff C q).codRestrict (LinearMap.ker (C.d q (q + 1)).hom)
          fun x ↦ LinearMap.mem_ker.mpr (by
            simpa using LinearMap.congr_fun (nextDiff_comp_prevDiff C q) x)) := by
  cases q with
  | zero =>
    let eSc : C.sc 0 ≅ C.sc' 0 0 1 := C.isoSc' 0 0 1 prev_up_zero (next_up 0)
    let eH : C.homology 0 ≅ (C.sc' 0 0 1).homology := ShortComplex.homologyMapIso eSc
    let eMod : (C.sc' 0 0 1).homology ≅ (C.sc' 0 0 1).moduleCatLeftHomologyData.H :=
      (C.sc' 0 0 1).moduleCatHomologyIso
    have h0 : (C.sc' 0 0 1).f = 0 := C.shape 0 0 (by simp)
    have hr : LinearMap.range (C.sc' 0 0 1).moduleCatToCycles =
        LinearMap.range ((prevDiff C 0).codRestrict (LinearMap.ker (C.d 0 1).hom)
          fun x ↦ LinearMap.mem_ker.mpr (by simp [prevDiff])) := by
      ext z
      simp only [LinearMap.mem_range, Subtype.ext_iff, ShortComplex.moduleCatToCycles,
        LinearMap.codRestrict_apply, prevDiff, LinearMap.zero_apply]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨PUnit.unit, ?_⟩
        rw [← hx]
        change (0 : C.X 0) = (C.sc' 0 0 1).f x
        rw [h0]
        rfl
      · rintro ⟨_, hx⟩
        refine ⟨0, ?_⟩
        rw [← hx]
        change (C.sc' 0 0 1).f 0 = 0
        exact map_zero _
    exact (eH ≪≫ eMod).toLinearEquiv.trans (Submodule.quotEquivOfEq _ _ hr)
  | succ m =>
    let eSc : C.sc (m + 1) ≅ C.sc' m (m + 1) (m + 2) :=
      C.isoSc' m (m + 1) (m + 2) (prev_up_succ m) (next_up (m + 1))
    let eH : C.homology (m + 1) ≅ (C.sc' m (m + 1) (m + 2)).homology :=
      ShortComplex.homologyMapIso eSc
    let eMod : (C.sc' m (m + 1) (m + 2)).homology ≅
        (C.sc' m (m + 1) (m + 2)).moduleCatLeftHomologyData.H :=
      (C.sc' m (m + 1) (m + 2)).moduleCatHomologyIso
    exact (eH ≪≫ eMod).toLinearEquiv

end QuotHomology

section MappingCone

variable {R : Type u} [CommRing R]

private abbrev coneObj (K C : CochainComplex (ModuleCat.{u} R) ℕ) : ℕ → Type u
  | 0 => K.X 0
  | n + 1 => Prod (C.X n : Type u) (K.X (n + 1) : Type u)

private instance instAddCommGroupConeObj (K C : CochainComplex (ModuleCat.{u} R) ℕ) :
    ∀ n : ℕ, AddCommGroup (coneObj K C n)
  | 0 => (K.X 0).isAddCommGroup
  | m + 1 => inferInstanceAs (AddCommGroup (Prod (C.X m : Type u) (K.X (m + 1) : Type u)))

private instance instModuleConeObj (K C : CochainComplex (ModuleCat.{u} R) ℕ) :
    ∀ n : ℕ, Module R (coneObj K C n)
  | 0 => (K.X 0).isModule
  | m + 1 => inferInstanceAs (Module R (Prod (C.X m : Type u) (K.X (m + 1) : Type u)))

private def coneDiff {K C : CochainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ C) :
    ∀ n : ℕ, coneObj K C n →ₗ[R] coneObj K C (n + 1)
  | 0 => (φ.f 0).hom.prod (K.d 0 1).hom
  | n + 1 =>
    (((C.d n (n + 1)).hom.coprod (-(φ.f (n + 1)).hom))).prod
      ((-((K.d (n + 1) (n + 2)).hom)) ∘ₗ LinearMap.snd R (C.X n) (K.X (n + 1)))

private lemma coneDiff_zero_apply {K C : CochainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ C)
    (x : K.X 0) :
    coneDiff φ 0 x = (φ.f 0 x, K.d 0 1 x) := rfl

private lemma coneDiff_succ_apply {K C : CochainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ C)
    (n : ℕ) (p : Prod (C.X n : Type u) (K.X (n + 1) : Type u)) :
    coneDiff φ (n + 1) p = (C.d n (n + 1) p.1 - φ.f (n + 1) p.2, -(K.d (n + 1) (n + 2) p.2)) := by
  apply Prod.ext <;> simp [coneDiff, sub_eq_add_neg]

private lemma coneDiff_comp_coneDiff {K C : CochainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ C)
    (n : ℕ) :
    coneDiff φ (n + 1) ∘ₗ coneDiff φ n = 0 := by
  cases n with
  | zero =>
    apply LinearMap.ext
    intro x
    change coneDiff φ 1 (coneDiff φ 0 x) = (0, 0)
    rw [coneDiff_zero_apply, coneDiff_succ_apply]
    apply Prod.ext
    · rw [sub_eq_zero]
      exact congrArg (fun ψ ↦ ψ x) (φ.comm 0 1)
    · rw [neg_eq_zero]
      exact congrArg (fun ψ ↦ ψ x) (K.d_comp_d 0 1 2)
  | succ m =>
    apply LinearMap.ext
    rintro ⟨c, x⟩
    change coneDiff φ (m + 2) (coneDiff φ (m + 1) (c, x)) = (0, 0)
    rw [coneDiff_succ_apply, coneDiff_succ_apply]
    apply Prod.ext
    · simp only [map_sub, map_neg, sub_neg_eq_add]
      have hC : C.d (m + 1) (m + 2) (C.d m (m + 1) c) = 0 :=
        congrArg (fun ψ ↦ ψ c) (C.d_comp_d m (m + 1) (m + 2))
      have hφ : C.d (m + 1) (m + 2) (φ.f (m + 1) x) = φ.f (m + 2) (K.d (m + 1) (m + 2) x) :=
        congrArg (fun ψ ↦ ψ x) (φ.comm (m + 1) (m + 2))
      rw [hC, zero_sub, hφ, neg_add_cancel]
    · simp only [map_neg, neg_neg]
      exact congrArg (fun ψ ↦ ψ x) (K.d_comp_d (m + 1) (m + 2) (m + 3))

private lemma isIso_homologyMap_of_cone_exact
    {K C : CochainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ C)
    (hinj : Function.Injective (coneDiff φ 0))
    (hex : ∀ n, Function.Exact (coneDiff φ n) (coneDiff φ (n + 1))) (q : ℕ) :
    IsIso (HomologicalComplex.homologyMap φ q) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have hsurjK : Function.Surjective (K.sc q).homologyπ :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hsurjC : Function.Surjective (C.sc q).homologyπ :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hcomm_π (z : (K.sc q).cycles) :
      HomologicalComplex.homologyMap φ q ((K.sc q).homologyπ z) =
        (C.sc q).homologyπ
          (ShortComplex.cyclesMap ((HomologicalComplex.shortComplexFunctor _ _ q).map φ) z) :=
    congrArg (fun ψ ↦ ψ z)
      (ShortComplex.homologyπ_naturality ((HomologicalComplex.shortComplexFunctor _ _ q).map φ))
  have hi_map (z : (K.sc q).cycles) :
      (C.sc q).iCycles
          (ShortComplex.cyclesMap ((HomologicalComplex.shortComplexFunctor _ _ q).map φ) z) =
        φ.f q ((K.sc q).iCycles z) :=
    congrArg (fun ψ ↦ ψ z)
      (ShortComplex.cyclesMap_i ((HomologicalComplex.shortComplexFunctor _ _ q).map φ))
  have hmem_zero {D : CochainComplex (ModuleCat.{u} R) ℕ} (z : (D.sc q).cycles) :
      (D.sc q).homologyπ z = 0 ↔
        ∃ u : D.X ((ComplexShape.up ℕ).prev q),
          D.d ((ComplexShape.up ℕ).prev q) q u = (D.sc q).iCycles z := by
    have h1 : (D.sc q).homologyπ z = 0 ↔
        Submodule.Quotient.mk (p := LinearMap.range (D.sc q).moduleCatToCycles)
          ((D.sc q).moduleCatCyclesIso.hom z) = 0 := by
      rw [← (D.sc q).π_moduleCatCyclesIso_hom_apply z]
      exact ((ModuleCat.mono_iff_injective (D.sc q).moduleCatHomologyIso.hom).mp inferInstance
        |>.eq_iff' (map_zero _)).symm
    rw [h1, Submodule.Quotient.mk_eq_zero]
    have hval : (D.sc q).moduleCatLeftHomologyData.i ((D.sc q).moduleCatCyclesIso.hom z) =
        (D.sc q).iCycles z :=
      (D.sc q).moduleCatCyclesIso_hom_i_apply z
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, (congrArg Subtype.val hu).trans hval⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, Subtype.ext (hu.trans hval.symm)⟩
  have hmem_zero_succ {D : CochainComplex (ModuleCat.{u} R) ℕ} {m : ℕ} (hq : q = m + 1)
      (z : (D.sc (m + 1)).cycles) :
      (D.sc (m + 1)).homologyπ z = 0 ↔
        ∃ u : D.X m, D.d m (m + 1) u = (D.sc (m + 1)).iCycles z := by
    subst hq
    rw [hmem_zero]
    generalize hp : (ComplexShape.up ℕ).prev (m + 1) = j
    have hjm : j = m := hp.symm.trans (prev_up_succ m)
    subst hjm
    rfl
  have hd_iCycles {D : CochainComplex (ModuleCat.{u} R) ℕ} (z : (D.sc q).cycles) :
      D.d q (q + 1) ((D.sc q).iCycles z) = 0 := by
    have h0 : D.d q ((ComplexShape.up ℕ).next q) ((D.sc q).iCycles z) = 0 :=
      congrArg (fun ψ ↦ ψ z) (D.sc q).iCycles_g
    rw [← next_up q]
    exact h0
  constructor
  · rw [injective_iff_map_eq_zero]
    intro h hh
    obtain ⟨z, rfl⟩ := hsurjK h
    change HomologicalComplex.homologyMap φ q ((K.sc q).homologyπ z) = 0 at hh
    rw [hcomm_π] at hh
    change (C.sc q).homologyπ _ = 0 at hh
    cases q with
    | zero =>
      rw [hmem_zero, hi_map] at hh
      change (K.sc 0).homologyπ z = 0
      rw [hmem_zero]
      obtain ⟨u, hu⟩ := hh
      have hu0 : C.d ((ComplexShape.up ℕ).prev 0) 0 u = 0 := by
        rw [C.shape _ _ (by rw [prev_up_zero]; simp)]
        rfl
      rw [hu0] at hu
      let x : K.X 0 := (K.sc 0).iCycles z
      have hcone0 : coneDiff φ 0 x = 0 := by
        rw [coneDiff_zero_apply]
        exact Prod.ext hu.symm (hd_iCycles z)
      have hz0 : x = 0 := hinj (hcone0.trans (map_zero _).symm)
      refine ⟨0, ?_⟩
      change K.d ((ComplexShape.up ℕ).prev 0) 0 0 = x
      rw [map_zero, hz0]
    | succ m =>
      rw [hmem_zero_succ rfl, hi_map] at hh
      change (K.sc (m + 1)).homologyπ z = 0
      rw [hmem_zero_succ rfl]
      obtain ⟨u, hu⟩ := hh
      let x : K.X (m + 1) := (K.sc (m + 1)).iCycles z
      have hcone : coneDiff φ (m + 1) (u, x) = 0 := by
        rw [coneDiff_succ_apply]
        exact Prod.ext (sub_eq_zero.mpr hu) (by dsimp only; rw [hd_iCycles z, neg_zero]; rfl)
      obtain ⟨w, hw⟩ := (hex m _).mp hcone
      cases m with
      | zero => exact ⟨w, congrArg Prod.snd hw⟩
      | succ k =>
        rcases w with ⟨w₁, w₂⟩
        refine ⟨-w₂, ?_⟩
        rw [coneDiff_succ_apply] at hw
        rw [map_neg]
        exact congrArg Prod.snd hw
  · intro h
    obtain ⟨z, rfl⟩ := hsurjC h
    let x : C.X q := (C.sc q).iCycles z
    have hcone : coneDiff φ (q + 1) (x, 0) = 0 := by
      rw [coneDiff_succ_apply]
      exact Prod.ext (by dsimp only; rw [hd_iCycles z, map_zero, sub_zero]; rfl)
        (by dsimp only; rw [map_zero, neg_zero]; rfl)
    obtain ⟨w, hw⟩ := (hex q _).mp hcone
    cases q with
    | zero =>
      let w0 : K.X 0 := w
      have hw' : (φ.f 0 w0, K.d 0 1 w0) = (x, 0) := hw
      have hw1 : φ.f 0 w0 = x := congrArg Prod.fst hw'
      have hw2 : K.d 0 1 w0 = 0 := congrArg Prod.snd hw'
      let wKer : (K.sc 0).moduleCatLeftHomologyData.K :=
        (⟨w0, by
          change K.d 0 ((ComplexShape.up ℕ).next 0) w0 = 0
          rw [next_up 0]
          exact hw2⟩ : LinearMap.ker (K.sc 0).g.hom)
      let zK : (K.sc 0).cycles := (K.sc 0).moduleCatCyclesIso.inv wKer
      have hzK : (K.sc 0).iCycles zK = w0 := (K.sc 0).moduleCatCyclesIso_inv_iCycles_apply wKer
      refine ⟨(K.sc 0).homologyπ zK, ?_⟩
      refine (hcomm_π zK).trans ?_
      change (C.sc 0).homologyπ _ = (C.sc 0).homologyπ z
      rw [← sub_eq_zero, ← map_sub, hmem_zero]
      refine ⟨0, ?_⟩
      rw [map_zero, map_sub, hi_map, hzK, hw1, sub_self]
    | succ m =>
      rcases w with ⟨w₁, w₂⟩
      have hw' : (C.d m (m + 1) w₁ - φ.f (m + 1) w₂, -(K.d (m + 1) (m + 2) w₂)) =
          (x, 0) := by
        rw [coneDiff_succ_apply] at hw
        exact hw
      have hw1 : C.d m (m + 1) w₁ - φ.f (m + 1) w₂ = x := congrArg Prod.fst hw'
      have hw2 : K.d (m + 1) (m + 2) (-w₂) = 0 := by
        rw [map_neg]
        exact congrArg Prod.snd hw'
      let wKer : (K.sc (m + 1)).moduleCatLeftHomologyData.K :=
        (⟨-w₂, by
          change K.d (m + 1) ((ComplexShape.up ℕ).next (m + 1)) (-w₂) = 0
          rw [next_up (m + 1)]
          exact hw2⟩ : LinearMap.ker (K.sc (m + 1)).g.hom)
      let zK : (K.sc (m + 1)).cycles := (K.sc (m + 1)).moduleCatCyclesIso.inv wKer
      have hzK : (K.sc (m + 1)).iCycles zK = -w₂ :=
        (K.sc (m + 1)).moduleCatCyclesIso_inv_iCycles_apply wKer
      refine ⟨(K.sc (m + 1)).homologyπ zK, ?_⟩
      refine (hcomm_π zK).trans ?_
      change (C.sc (m + 1)).homologyπ _ = (C.sc (m + 1)).homologyπ z
      rw [← sub_eq_zero, ← map_sub, hmem_zero_succ rfl]
      refine ⟨-w₁, ?_⟩
      rw [map_sub, hi_map, hzK, map_neg, map_neg]
      change -(C.d m (m + 1) w₁) = -(φ.f (m + 1) w₂) - x
      rw [← hw1]
      abel

private lemma flat_and_exact_baseChange_of_bounded_exact
    (E : ℕ → Type u) [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)]
    (δ : ∀ n, E n →ₗ[R] E (n + 1))
    (r : ℕ) (hZero : ∀ n, r < n → Subsingleton (E n))
    (hFlat : ∀ n, 1 ≤ n → Module.Flat R (E n))
    (hinj : Function.Injective (δ 0))
    (hex : ∀ n, Function.Exact (δ n) (δ (n + 1))) :
    Module.Flat R (E 0) ∧
      ∀ (R' : Type u) [CommRing R'] [Algebra R R'],
        Function.Injective ((δ 0).baseChange R') ∧
          ∀ n, Function.Exact ((δ n).baseChange R') ((δ (n + 1)).baseChange R') := by
  let cod (m : ℕ) : E m →ₗ[R] LinearMap.ker (δ (m + 1)) :=
    (δ m).codRestrict (LinearMap.ker (δ (m + 1))) fun x ↦
      LinearMap.mem_ker.mpr ((hex m (δ m x)).mpr ⟨x, rfl⟩)
  have hkerExact (m : ℕ) :
      Function.Exact (LinearMap.ker (δ m)).subtype (cod m) ∧ Function.Surjective (cod m) := by
    refine ⟨fun x ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · simp only [Set.mem_range, Submodule.coe_subtype, Subtype.exists, LinearMap.mem_ker,
        Subtype.ext_iff, ZeroMemClass.coe_zero, LinearMap.codRestrict_apply, cod]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨_, hx, h⟩ ↦ h ▸ hx⟩
    · obtain ⟨x, hx⟩ := (hex m y).mp (LinearMap.mem_ker.mp hy)
      exact ⟨x, Subtype.ext hx⟩
  have hkerFlat : ∀ n, 1 ≤ n → Module.Flat R (LinearMap.ker (δ n)) := by
    intro n hn
    suffices ∀ k, 1 ≤ (r + 1 - k) → Module.Flat R (LinearMap.ker (δ (r + 1 - k))) by
      rcases le_or_gt n (r + 1) with hle | hgt
      · have hk : r + 1 - (r + 1 - n) = n := by omega
        rw [← hk]
        exact this (r + 1 - n) (by omega)
      · have _ : Subsingleton (E n) := hZero n (by omega)
        have _ : Subsingleton (LinearMap.ker (δ n)) := inferInstance
        infer_instance
    intro k
    induction k with
    | zero =>
      intro _
      have _ : Subsingleton (E (r + 1)) := hZero (r + 1) (by omega)
      have _ : Subsingleton (LinearMap.ker (δ (r + 1))) := inferInstance
      infer_instance
    | succ k ih =>
      intro hk
      set m := r + 1 - (k + 1) with hm
      have hsucc : m + 1 = r + 1 - k := by omega
      have hFlatNext : Module.Flat R (LinearMap.ker (δ (m + 1))) := by
        rw [hsucc]
        exact ih (by omega)
      have hFlatEm : Module.Flat R (E m) := hFlat m hk
      exact Function.Exact.flat_left_of_injective_of_surjective (hkerExact m).1
        (LinearMap.ker (δ m)).injective_subtype (hkerExact m).2
  have hg0bij : Function.Bijective (cod 0) :=
    ⟨fun _ _ hxy ↦ hinj (congrArg Subtype.val hxy), (hkerExact 0).2⟩
  have hE0Flat : Module.Flat R (E 0) := by
    have _ : Module.Flat R (LinearMap.ker (δ 1)) := hkerFlat 1 le_rfl
    exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective (cod 0) hg0bij)
  refine ⟨hE0Flat, fun R' _ _ ↦ ?_⟩
  have hstep (n : ℕ) (hn : 1 ≤ n) :
      Function.Injective ((LinearMap.ker (δ n)).subtype.baseChange R') ∧
        Function.Exact ((LinearMap.ker (δ n)).subtype.baseChange R') ((cod n).baseChange R') ∧
        Function.Surjective ((cod n).baseChange R') := by
    have _ : Module.Flat R (LinearMap.ker (δ (n + 1))) := hkerFlat (n + 1) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [LinearMap.baseChange_eq_lTensor]
      exact LinearMap.lTensor_injective_of_exact_of_flat (cod n) (hkerExact n).2
        (LinearMap.ker (δ n)).subtype (LinearMap.ker (δ n)).injective_subtype (hkerExact n).1 R'
    · rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
      exact lTensor_exact R' (hkerExact n).1 (hkerExact n).2
    · rw [LinearMap.baseChange_eq_lTensor]
      exact LinearMap.lTensor_surjective R' (hkerExact n).2
  have hg0'bij : Function.Bijective ((cod 0).baseChange R') := by
    have he : (cod 0).baseChange R' =
        ((LinearEquiv.ofBijective (cod 0) hg0bij).baseChange R R' _ _).toLinearMap := rfl
    rw [he]
    exact ((LinearEquiv.ofBijective (cod 0) hg0bij).baseChange R R' _ _).bijective
  have hfac (n : ℕ) :
      (δ n).baseChange R' =
        (LinearMap.ker (δ (n + 1))).subtype.baseChange R' ∘ₗ (cod n).baseChange R' := by
    rw [← LinearMap.baseChange_comp]
    rfl
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [hfac 0, LinearMap.coe_comp]
    exact (hstep 1 le_rfl).1.comp hg0'bij.1
  · intro y
    rw [hfac (n + 1), LinearMap.comp_apply]
    have hinjNext := (hstep (n + 2) (by omega)).1
    have hkerEq :
        (LinearMap.ker (δ (n + 2))).subtype.baseChange R' (((cod (n + 1)).baseChange R') y) = 0 ↔
          ((cod (n + 1)).baseChange R') y = 0 :=
      hinjNext.eq_iff' (map_zero _)
    rw [hkerEq, (hstep (n + 1) (by omega)).2.1 y]
    cases n with
    | zero =>
      rw [hfac 0]
      constructor
      · rintro ⟨z, rfl⟩
        obtain ⟨x, rfl⟩ := hg0'bij.2 z
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨(cod 0).baseChange R' x, rfl⟩
    | succ m =>
      rw [hfac (m + 1)]
      constructor
      · rintro ⟨z, rfl⟩
        obtain ⟨x, rfl⟩ := (hstep (m + 1) (by omega)).2.2 z
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨(cod (m + 1)).baseChange R' x, rfl⟩

private lemma isIso_homologyMap_extendScalars_of_cone_exact
    {K C : CochainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ C)
    (r : ℕ) (hKZero : ∀ n, r ≤ n → IsZero (K.X n)) (hCZero : ∀ n, r ≤ n → IsZero (C.X n))
    (hCFlat : ∀ n, Module.Flat R (C.X n))
    (hKFlatPos : ∀ n, 1 ≤ n → Module.Flat R (K.X n))
    (hinj : Function.Injective (coneDiff φ 0))
    (hex : ∀ n, Function.Exact (coneDiff φ n) (coneDiff φ (n + 1))) :
    Module.Flat R (K.X 0) ∧
      ∀ (R' : Type u) [CommRing R'] [Algebra R R'] (n : ℕ),
        IsIso (HomologicalComplex.homologyMap ((extendScalarsComplex R').map φ) n) := by
  have hConeZero : ∀ n, r < n → Subsingleton (coneObj K C n) := by
    intro n hn
    cases n with
    | zero => omega
    | succ m =>
      have _ : Subsingleton (C.X m) := ModuleCat.isZero_iff_subsingleton.mp (hCZero m (by omega))
      have _ : Subsingleton (K.X (m + 1)) :=
        ModuleCat.isZero_iff_subsingleton.mp (hKZero (m + 1) (by omega))
      exact inferInstanceAs (Subsingleton (Prod (C.X m : Type u) (K.X (m + 1) : Type u)))
  have hConeFlat : ∀ n, 1 ≤ n → Module.Flat R (coneObj K C n) := by
    intro n hn
    cases n with
    | zero => omega
    | succ m =>
      have _ : Module.Flat R (C.X m) := hCFlat m
      have _ : Module.Flat R (K.X (m + 1)) := hKFlatPos (m + 1) (by omega)
      exact inferInstanceAs (Module.Flat R (Prod (C.X m : Type u) (K.X (m + 1) : Type u)))
  obtain ⟨hK0Flat, hBC⟩ := flat_and_exact_baseChange_of_bounded_exact
    (coneObj K C) (coneDiff φ) r hConeZero hConeFlat hinj hex
  refine ⟨hK0Flat, fun R' _ _ n ↦ ?_⟩
  obtain ⟨hinj', hex'⟩ := hBC R'
  let K' := (extendScalarsComplex R').obj K
  let C' := (extendScalarsComplex R').obj C
  let φ' := (extendScalarsComplex R').map φ
  let e : ∀ m, coneObj K' C' m ≃ₗ[R'] R' ⊗[R] coneObj K C m
    | 0 => extendScalarsXEquiv R' K 0
    | m + 1 =>
      ((extendScalarsXEquiv R' C m).prodCongr (extendScalarsXEquiv R' K (m + 1))).trans
        (TensorProduct.prodRight R R' R' (C.X m) (K.X (m + 1))).symm
  have hcomm (m : ℕ) :
      (e (m + 1)).toLinearMap ∘ₗ coneDiff φ' m =
        (coneDiff φ m).baseChange R' ∘ₗ (e m).toLinearMap := by
    cases m with
    | zero =>
      apply LinearMap.ext
      intro z
      apply (TensorProduct.prodRight R R' R' (C.X 0) (K.X 1)).injective
      change (TensorProduct.prodRight R R' R' (C.X 0) (K.X 1))
          ((TensorProduct.prodRight R R' R' (C.X 0) (K.X 1)).symm
            (extendScalarsXEquiv R' C 0 (φ'.f 0 z), extendScalarsXEquiv R' K 1 (K'.d 0 1 z))) =
        (TensorProduct.prodRight R R' R' (C.X 0) (K.X 1))
          (((coneDiff φ 0).baseChange R') (extendScalarsXEquiv R' K 0 z))
      rw [LinearEquiv.apply_symm_apply]
      have hφ0 : extendScalarsXEquiv R' C 0 (φ'.f 0 z) =
          (φ.f 0).hom.baseChange R' (extendScalarsXEquiv R' K 0 z) :=
        congrArg (fun ψ ↦ ψ z) (extendScalarsAlgebraMapIso_naturality (R' := R') (φ.f 0))
      have hd0 : extendScalarsXEquiv R' K 1 (K'.d 0 1 z) =
          (K.d 0 1).hom.baseChange R' (extendScalarsXEquiv R' K 0 z) :=
        extendScalarsXEquiv_d R' K 0 1 z
      rw [hφ0, hd0]
      generalize extendScalarsXEquiv R' K 0 z = t
      induction t using TensorProduct.inductionOn with
      | tmul s x =>
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
          coneDiff_zero_apply]
        rfl
      | add a b ha hb =>
        rw [map_add, map_add, map_add, map_add, ← Prod.mk_add_mk, ha, hb]
    | succ k =>
      apply LinearMap.ext
      rintro ⟨p1, p2⟩
      apply (TensorProduct.prodRight R R' R' (C.X (k + 1)) (K.X (k + 2))).injective
      have hLHS : (TensorProduct.prodRight R R' R' (C.X (k + 1)) (K.X (k + 2)))
          (e (k + 2) (coneDiff φ' (k + 1) (p1, p2))) =
          (extendScalarsXEquiv R' C (k + 1) (C'.d k (k + 1) p1 - φ'.f (k + 1) p2),
            extendScalarsXEquiv R' K (k + 2) (-(K'.d (k + 1) (k + 2) p2))) := by
        rw [coneDiff_succ_apply]
        change (TensorProduct.prodRight R R' R' (C.X (k + 1)) (K.X (k + 2)))
          ((TensorProduct.prodRight R R' R' (C.X (k + 1)) (K.X (k + 2))).symm _) = _
        rw [LinearEquiv.apply_symm_apply]
        rfl
      change (TensorProduct.prodRight R R' R' (C.X (k + 1)) (K.X (k + 2)))
          (e (k + 2) (coneDiff φ' (k + 1) (p1, p2))) = _
      rw [hLHS]
      have h1 : extendScalarsXEquiv R' C (k + 1) (C'.d k (k + 1) p1 - φ'.f (k + 1) p2) =
          (C.d k (k + 1)).hom.baseChange R' (extendScalarsXEquiv R' C k p1) -
            (φ.f (k + 1)).hom.baseChange R' (extendScalarsXEquiv R' K (k + 1) p2) := by
        rw [map_sub, extendScalarsXEquiv_d]
        congr 1
        exact congrArg (fun ψ ↦ ψ p2)
          (extendScalarsAlgebraMapIso_naturality (R' := R') (φ.f (k + 1)))
      have h2 : extendScalarsXEquiv R' K (k + 2) (-(K'.d (k + 1) (k + 2) p2)) =
          -((K.d (k + 1) (k + 2)).hom.baseChange R' (extendScalarsXEquiv R' K (k + 1) p2)) := by
        rw [map_neg, extendScalarsXEquiv_d]
      rw [h1, h2]
      change _ = (TensorProduct.prodRight R R' R' (C.X (k + 1)) (K.X (k + 2)))
          (((coneDiff φ (k + 1)).baseChange R')
            ((TensorProduct.prodRight R R' R' (C.X k) (K.X (k + 1))).symm
              (extendScalarsXEquiv R' C k p1, extendScalarsXEquiv R' K (k + 1) p2)))
      generalize extendScalarsXEquiv R' C k p1 = t₁
      generalize extendScalarsXEquiv R' K (k + 1) p2 = t₂
      have hpair (a : R' ⊗[R] (C.X k : Type u)) (b : R' ⊗[R] (K.X (k + 1) : Type u)) :
          (TensorProduct.prodRight R R' R' (C.X (k + 1)) (K.X (k + 2)))
            (((coneDiff φ (k + 1)).baseChange R')
              ((TensorProduct.prodRight R R' R' (C.X k) (K.X (k + 1))).symm (a, b))) =
            ((C.d k (k + 1)).hom.baseChange R' a - (φ.f (k + 1)).hom.baseChange R' b,
              -((K.d (k + 1) (k + 2)).hom.baseChange R' b)) := by
        have hleft :
            (TensorProduct.prodRight R R' R' (C.X (k + 1)) (K.X (k + 2)))
              (((coneDiff φ (k + 1)).baseChange R')
                ((TensorProduct.prodRight R R' R' (C.X k) (K.X (k + 1))).symm (a, 0))) =
              ((C.d k (k + 1)).hom.baseChange R' a, 0) := by
          induction a using TensorProduct.inductionOn with
          | tmul s c =>
            have hsym : (TensorProduct.prodRight R R' R' (C.X k) (K.X (k + 1))).symm
                (s ⊗ₜ[R] c, 0) = s ⊗ₜ[R] (c, (0 : K.X (k + 1))) := by
              apply (TensorProduct.prodRight R R' R' (C.X k) (K.X (k + 1))).injective
              simp
            rw [hsym, LinearMap.baseChange_tmul, coneDiff_succ_apply]
            simp [LinearMap.baseChange_tmul]
          | add x y hx hy =>
            have hsum : (x + y, (0 : R' ⊗[R] (K.X (k + 1) : Type u))) = (x, 0) + (y, 0) := by
              ext <;> simp
            rw [hsum, map_add, map_add, map_add, hx, hy, map_add]
            ext <;> simp
        have hright :
            (TensorProduct.prodRight R R' R' (C.X (k + 1)) (K.X (k + 2)))
              (((coneDiff φ (k + 1)).baseChange R')
                ((TensorProduct.prodRight R R' R' (C.X k) (K.X (k + 1))).symm (0, b))) =
              (-((φ.f (k + 1)).hom.baseChange R' b),
                -((K.d (k + 1) (k + 2)).hom.baseChange R' b)) := by
          induction b using TensorProduct.inductionOn with
          | tmul s x =>
            have hsym : (TensorProduct.prodRight R R' R' (C.X k) (K.X (k + 1))).symm
                (0, s ⊗ₜ[R] x) = s ⊗ₜ[R] ((0 : C.X k), x) := by
              apply (TensorProduct.prodRight R R' R' (C.X k) (K.X (k + 1))).injective
              simp
            rw [hsym, LinearMap.baseChange_tmul, coneDiff_succ_apply]
            simp [LinearMap.baseChange_tmul, TensorProduct.tmul_neg]
          | add x y hx hy =>
            have hsum : ((0 : R' ⊗[R] (C.X k : Type u)), x + y) = (0, x) + (0, y) := by
              ext <;> simp
            rw [hsum, map_add, map_add, map_add, hx, hy, map_add, map_add, Prod.mk_add_mk]
            exact Prod.ext (by dsimp only; abel) (by dsimp only; abel)
        have ha : (a, b) = (a, 0) + (0, b) := by ext <;> simp
        rw [ha, map_add, map_add, map_add, hleft, hright]
        ext <;> simp [sub_eq_add_neg]
      exact (hpair t₁ t₂).symm
  have hinjCone : Function.Injective (coneDiff φ' 0) := by
    intro x y hxy
    apply (e 0).injective
    apply hinj'
    have hx := LinearMap.congr_fun (hcomm 0) x
    have hy := LinearMap.congr_fun (hcomm 0) y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hx hy
    rw [← hx, ← hy, hxy]
  have hexCone (m : ℕ) : Function.Exact (coneDiff φ' m) (coneDiff φ' (m + 1)) := by
    intro y
    have hy := LinearMap.congr_fun (hcomm (m + 1)) y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hy
    constructor
    · intro hdy
      have h0 : ((coneDiff φ (m + 1)).baseChange R') (e (m + 1) y) = 0 := by
        rw [← hy, hdy, map_zero]
      obtain ⟨u, hu⟩ := (hex' m (e (m + 1) y)).mp h0
      refine ⟨(e m).symm u, ?_⟩
      apply (e (m + 1)).injective
      have hx := LinearMap.congr_fun (hcomm m) ((e m).symm u)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hx
      rw [hx, hu]
    · rintro ⟨x, rfl⟩
      exact LinearMap.congr_fun (coneDiff_comp_coneDiff φ' m) x
  exact isIso_homologyMap_of_cone_exact φ' hinjCone hexCone n

end MappingCone

section MumfordConstruction

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

private structure PartialApprox (C : CochainComplex (ModuleCat.{u} R) ℕ) (r k : ℕ) where
  rank : ℕ → ℕ
  rank_lt : ∀ n, n < k → rank n = 0
  rank_ge : ∀ n, r ≤ n → rank n = 0
  d : ∀ n, (Fin (rank n) → R) →ₗ[R] (Fin (rank (n + 1)) → R)
  d_comp_d : ∀ n, d (n + 1) ∘ₗ d n = 0
  φ : ∀ n, (Fin (rank n) → R) →ₗ[R] (C.X n : Type u)
  comm : ∀ n, (C.d n (n + 1)).hom ∘ₗ φ n = φ (n + 1) ∘ₗ d n
  surj_k : ∀ z : C.X k, C.d k (k + 1) z = 0 →
    ∃ (x : Fin (rank k) → R), d k x = 0 ∧
      ∃ u : prevObj C k, φ k x - z = prevDiff C k u
  exact_gt : ∀ m, k ≤ m →
    (∀ z : C.X (m + 1), C.d (m + 1) (m + 2) z = 0 →
      ∃ (x : Fin (rank (m + 1)) → R), d (m + 1) x = 0 ∧
        ∃ u : C.X m, φ (m + 1) x - z = C.d m (m + 1) u) ∧
    (∀ x : Fin (rank (m + 1)) → R, d (m + 1) x = 0 →
      (∃ u : C.X m, φ (m + 1) x = C.d m (m + 1) u) →
        ∃ y : Fin (rank m) → R, d m y = x)

private def partialApproxBase (C : CochainComplex (ModuleCat.{u} R) ℕ) (r : ℕ)
    (hBound : ∀ n, r ≤ n → IsZero (C.X n)) :
    PartialApprox C r r where
  rank _ := 0
  rank_lt _ _ := rfl
  rank_ge _ _ := rfl
  d _ := 0
  d_comp_d _ := by simp
  φ _ := 0
  comm n := by
    ext x
    exact Fin.elim0 x
  surj_k z _ := by
    have _ : Subsingleton (C.X r) := ModuleCat.isZero_iff_subsingleton.mp (hBound r le_rfl)
    exact ⟨0, rfl, 0, Subsingleton.elim _ _⟩
  exact_gt m hm := by
    have _ : Subsingleton (C.X (m + 1)) :=
      ModuleCat.isZero_iff_subsingleton.mp (hBound (m + 1) (by omega))
    refine ⟨fun z _ ↦ ⟨0, rfl, 0, Subsingleton.elim _ _⟩, fun x _ _ ↦ ⟨0, ?_⟩⟩
    ext i
    exact Fin.elim0 i

private def partialApproxStep (C : CochainComplex (ModuleCat.{u} R) ℕ) (r k : ℕ)
    (hkr : k < r) (hFin : ∀ n, Module.Finite R (C.homology n))
    (P : PartialApprox C r (k + 1)) :
    PartialApprox C r k := by
  let Z₁ : Submodule R (Fin (P.rank (k + 1)) → R) := LinearMap.ker (P.d (k + 1))
  let N : Submodule R (Fin (P.rank (k + 1)) → R) :=
    Z₁ ⊓ (LinearMap.range (C.d k (k + 1)).hom).comap (P.φ (k + 1))
  have _ : Module.Finite R N := inferInstance
  let a := (Module.Finite.exists_fin' R N).choose
  let p₁ : (Fin a → R) →ₗ[R] N := (Module.Finite.exists_fin' R N).choose_spec.choose
  have hp₁ : Function.Surjective p₁ := (Module.Finite.exists_fin' R N).choose_spec.choose_spec
  have hc_ex (i : Fin a) :
      ∃ c : C.X k, C.d k (k + 1) c = P.φ (k + 1) (p₁ (Pi.single i 1) : _) :=
    (p₁ (Pi.single i 1)).2.2
  let c : Fin a → (C.X k : Type u) := fun i ↦ (hc_ex i).choose
  have hc (i : Fin a) : C.d k (k + 1) (c i) = P.φ (k + 1) (p₁ (Pi.single i 1) : _) :=
    (hc_ex i).choose_spec
  let q₁ : (Fin a → R) →ₗ[R] (C.X k : Type u) := (Pi.basisFun R (Fin a)).constr R c
  have hq₁_single (i : Fin a) : q₁ (Pi.single i 1) = c i := by
    simp [q₁]
  have hq₁_comm (u : Fin a → R) :
      C.d k (k + 1) (q₁ u) = P.φ (k + 1) (p₁ u : _) := by
    have hu : u = ∑ i : Fin a, u i • Pi.single i (1 : R) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    conv_rhs => rw [hu]
    simp only [map_sum, Submodule.coe_sum, map_smul, SetLike.val_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hq₁_single i, hc i]
  have _ : Module.Finite R (C.homology k) := hFin k
  let b := (Module.Finite.exists_fin' R (C.homology k)).choose
  let s : (Fin b → R) →ₗ[R] (C.homology k : Type u) :=
    (Module.Finite.exists_fin' R (C.homology k)).choose_spec.choose
  have hs : Function.Surjective s :=
    (Module.Finite.exists_fin' R (C.homology k)).choose_spec.choose_spec
  have hz_ex (j : Fin b) : ∃ z : LinearMap.ker (C.d k (k + 1)).hom,
      (homologyLinearEquivQuot C k).symm (Submodule.Quotient.mk z) = s (Pi.single j 1) := by
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
      (homologyLinearEquivQuot C k (s (Pi.single j 1)))
    exact ⟨z, by rw [hz, LinearEquiv.symm_apply_apply]⟩
  let zvec : Fin b → LinearMap.ker (C.d k (k + 1)).hom := fun j ↦ (hz_ex j).choose
  have hzvec (j : Fin b) :
      (homologyLinearEquivQuot C k).symm (Submodule.Quotient.mk (zvec j)) = s (Pi.single j 1) :=
    (hz_ex j).choose_spec
  let q₂ : (Fin b → R) →ₗ[R] (C.X k : Type u) :=
    (Pi.basisFun R (Fin b)).constr R fun j ↦ (zvec j : C.X k)
  have hq₂_single (j : Fin b) : q₂ (Pi.single j 1) = (zvec j : C.X k) := by
    simp [q₂]
  have hq₂_cycle (v : Fin b → R) : C.d k (k + 1) (q₂ v) = 0 := by
    have hv : v = ∑ j : Fin b, v j • Pi.single j (1 : R) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    simp only [map_sum, map_smul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hq₂_single j, LinearMap.mem_ker.mp (zvec j).2, smul_zero]
  let splitEquiv : (Fin (a + b) → R) ≃ₗ[R] (Fin a → R) × (Fin b → R) :=
    (LinearEquiv.funCongrLeft R R finSumFinEquiv).trans
      (LinearEquiv.sumArrowLequivProdArrow _ _ _ _)
  let dK_k : (Fin (a + b) → R) →ₗ[R] (Fin (P.rank (k + 1)) → R) :=
    (N.subtype.comp p₁).comp (LinearMap.fst R (Fin a → R) (Fin b → R) ∘ₗ splitEquiv.toLinearMap)
  let φ_k : (Fin (a + b) → R) →ₗ[R] (C.X k : Type u) :=
    (q₁.coprod q₂).comp splitEquiv.toLinearMap
  have hdK_k_comp : P.d (k + 1) ∘ₗ dK_k = 0 := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, dK_k, Submodule.coe_subtype]
    exact LinearMap.mem_ker.mp ((p₁ _).2).1
  have hφ_k_comm : (C.d k (k + 1)).hom ∘ₗ φ_k = P.φ (k + 1) ∘ₗ dK_k := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, φ_k, dK_k, LinearMap.coprod_apply, LinearMap.fst_apply,
      Submodule.coe_subtype, map_add, hq₂_cycle, add_zero]
    exact hq₁_comm (splitEquiv x).1
  let newRank : ℕ → ℕ := fun n ↦ if n = k then a + b else P.rank n
  have hnewRank_k : newRank k = a + b := by simp [newRank]
  have hnewRank_ne {n : ℕ} (hn : n ≠ k) : newRank n = P.rank n := by simp [newRank, hn]
  let toOld {n : ℕ} (hn : n ≠ k) : (Fin (newRank n) → R) ≃ₗ[R] (Fin (P.rank n) → R) :=
    LinearEquiv.funCongrLeft R R (finCongr (hnewRank_ne hn).symm)
  let toK : (Fin (newRank k) → R) ≃ₗ[R] (Fin (a + b) → R) :=
    LinearEquiv.funCongrLeft R R (finCongr hnewRank_k.symm)
  let newD (n : ℕ) : (Fin (newRank n) → R) →ₗ[R] (Fin (newRank (n + 1)) → R) :=
    if h : n = k then
      (LinearEquiv.funCongrLeft R R (finCongr (by subst h; rfl))).toLinearMap ∘ₗ
        (toOld (by omega : k + 1 ≠ k)).symm.toLinearMap ∘ₗ dK_k ∘ₗ
        toK.toLinearMap ∘ₗ (LinearEquiv.funCongrLeft R R (finCongr (by subst h; rfl))).toLinearMap
    else if h' : n + 1 = k then
      0
    else
      (toOld h').symm.toLinearMap ∘ₗ P.d n ∘ₗ (toOld h).toLinearMap
  let newφ (n : ℕ) : (Fin (newRank n) → R) →ₗ[R] (C.X n : Type u) :=
    if h : n = k then
      h ▸ (φ_k ∘ₗ toK.toLinearMap)
    else
      P.φ n ∘ₗ (toOld h).toLinearMap
  have hnewD_k :
      newD k = (toOld (by omega : k + 1 ≠ k)).symm.toLinearMap ∘ₗ dK_k ∘ₗ toK.toLinearMap := by
    simp [newD]
  have hnewD_gt {n : ℕ} (hn : k < n) :
      newD n = (toOld (by omega : n + 1 ≠ k)).symm.toLinearMap ∘ₗ P.d n ∘ₗ
        (toOld (by omega : n ≠ k)).toLinearMap := by
    have h1 : n ≠ k := by omega
    have h2 : n + 1 ≠ k := by omega
    simp [newD, h1, h2]
  have hnewD_lt {n : ℕ} (hn : n < k) : newD n = 0 := by
    have h1 : n ≠ k := by omega
    by_cases h2 : n + 1 = k
    · simp [newD, h1, h2]
    · simp only [newD, h1, h2, ↓reduceDIte]
      apply LinearMap.ext
      intro x
      have hr0 : P.rank n = 0 := P.rank_lt n (by omega)
      have h0 : toOld h1 x = 0 := by
        ext j
        exact Fin.elim0 (hr0 ▸ j)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h0, map_zero, LinearMap.zero_apply]
  have hnewφ_k : newφ k = φ_k ∘ₗ toK.toLinearMap := by simp [newφ]
  have hnewφ_ne {n : ℕ} (hn : n ≠ k) : newφ n = P.φ n ∘ₗ (toOld hn).toLinearMap := by
    simp [newφ, hn]
  refine
    { rank := newRank
      rank_lt := fun n hn ↦ by
        rw [hnewRank_ne (by omega)]
        exact P.rank_lt n (by omega)
      rank_ge := fun n hn ↦ by
        rw [hnewRank_ne (by omega)]
        exact P.rank_ge n hn
      d := newD
      d_comp_d := fun n ↦ ?_
      φ := newφ
      comm := fun n ↦ ?_
      surj_k := fun z hz ↦ ?_
      exact_gt := fun m hm ↦ ?_ }
  · rcases lt_trichotomy n k with hlt | hnk | hgt
    · rw [hnewD_lt hlt, LinearMap.comp_zero]
    · subst hnk
      rw [hnewD_k, hnewD_gt (Nat.lt_succ_self n)]
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        LinearMap.zero_apply]
      have h0 := LinearMap.congr_fun hdK_k_comp (toK x)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
      rw [h0, map_zero]
    · rw [hnewD_gt hgt, hnewD_gt (by omega)]
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        LinearMap.zero_apply]
      have h0 := LinearMap.congr_fun (P.d_comp_d n) (toOld (by omega) x)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
      rw [h0, map_zero]
  · rcases lt_trichotomy n k with hlt | hnk | hgt
    · rw [hnewD_lt hlt, LinearMap.comp_zero, hnewφ_ne (by omega)]
      apply LinearMap.ext
      intro x
      have hr0 : P.rank n = 0 := P.rank_lt n (by omega)
      have h0 : toOld (by omega) x = 0 := by
        ext j
        exact Fin.elim0 (hr0 ▸ j)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h0, map_zero, LinearMap.zero_apply]
    · subst hnk
      rw [hnewφ_k, hnewφ_ne (Nat.succ_ne_self n), hnewD_k]
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      exact LinearMap.congr_fun hφ_k_comm (toK x)
    · rw [hnewφ_ne (by omega), hnewφ_ne (by omega), hnewD_gt hgt]
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      exact LinearMap.congr_fun (P.comm n) (toOld (by omega) x)
  · let hclass : C.homology k :=
      (homologyLinearEquivQuot C k).symm (Submodule.Quotient.mk ⟨z, LinearMap.mem_ker.mpr hz⟩)
    obtain ⟨v, hv⟩ := hs hclass
    let x : Fin (newRank k) → R := toK.symm (splitEquiv.symm (0, v))
    refine ⟨x, ?_, ?_⟩
    · rw [hnewD_k]
      simp [x, dK_k]
    · have hq2_class :
          (homologyLinearEquivQuot C k).symm
            (Submodule.Quotient.mk ⟨q₂ v, LinearMap.mem_ker.mpr (hq₂_cycle v)⟩) = s v := by
        have hv' : v = ∑ j : Fin b, v j • Pi.single j (1 : R) := by
          ext i
          simp [Finset.sum_apply, Pi.single_apply]
        have hsum_el : (⟨q₂ v, LinearMap.mem_ker.mpr (hq₂_cycle v)⟩ :
            LinearMap.ker (C.d k (k + 1)).hom) =
            ∑ j : Fin b, v j • zvec j := by
          apply Subtype.ext
          rw [Submodule.coe_sum]
          conv_lhs => rw [hv']
          simp only [map_sum, map_smul, SetLike.val_smul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hq₂_single j]
        rw [hsum_el]
        have hmkSum : (Submodule.Quotient.mk (∑ j : Fin b, v j • zvec j) :
            LinearMap.ker (C.d k (k + 1)).hom ⧸
              LinearMap.range ((prevDiff C k).codRestrict (LinearMap.ker (C.d k (k + 1)).hom)
                fun u ↦ LinearMap.mem_ker.mpr (by
                  simpa using LinearMap.congr_fun (nextDiff_comp_prevDiff C k) u))) =
            ∑ j : Fin b, v j • Submodule.Quotient.mk (zvec j) := by
          rw [← Submodule.mkQ_apply, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, Submodule.mkQ_apply]
        rw [hmkSum, map_sum]
        conv_rhs => rw [hv', map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, map_smul, hzvec j]
      have hdiff_zero :
          (Submodule.Quotient.mk
              (p := LinearMap.range ((prevDiff C k).codRestrict (LinearMap.ker (C.d k (k + 1)).hom)
                fun u ↦ LinearMap.mem_ker.mpr (by
                  simpa using LinearMap.congr_fun (nextDiff_comp_prevDiff C k) u)))
              (⟨q₂ v, LinearMap.mem_ker.mpr (hq₂_cycle v)⟩ -
                ⟨z, LinearMap.mem_ker.mpr hz⟩)) = 0 := by
        apply (homologyLinearEquivQuot C k).symm.injective
        rw [map_zero, ← Submodule.mkQ_apply, map_sub, Submodule.mkQ_apply, Submodule.mkQ_apply,
          map_sub, hq2_class, hv, sub_self]
      rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hdiff_zero
      obtain ⟨u, hu⟩ := hdiff_zero
      refine ⟨u, ?_⟩
      have hφx : newφ k x = q₂ v := by
        rw [hnewφ_k]
        simp [x, φ_k]
      rw [hφx]
      exact (congrArg Subtype.val hu).symm
  · rcases eq_or_lt_of_le hm with hmk | hgt
    · subst hmk
      refine ⟨fun z hz ↦ ?_, fun x hx hcob ↦ ?_⟩
      · obtain ⟨x₀, hx₀, u, hu⟩ := P.surj_k z hz
        refine ⟨(toOld (Nat.succ_ne_self k)).symm x₀, ?_, u, ?_⟩
        · rw [hnewD_gt (Nat.lt_succ_self k)]
          simp [hx₀]
        · rw [hnewφ_ne (Nat.succ_ne_self k)]
          exact hu
      · obtain ⟨u, hu⟩ := hcob
        have hmem : toOld (Nat.succ_ne_self k) x ∈ N := by
          refine ⟨LinearMap.mem_ker.mpr ?_, ?_⟩
          · rw [hnewD_gt (Nat.lt_succ_self k)] at hx
            have hx' := congrArg (toOld (by omega : k + 1 + 1 ≠ k)) hx
            simpa using hx'
          · refine ⟨u, ?_⟩
            rw [hnewφ_ne (Nat.succ_ne_self k)] at hu
            exact hu.symm
        obtain ⟨w, hw⟩ := hp₁ ⟨toOld (Nat.succ_ne_self k) x, hmem⟩
        refine ⟨toK.symm (splitEquiv.symm (w, 0)), ?_⟩
        simp only [hnewD_k, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply, dK_k, LinearMap.fst_apply, Submodule.coe_subtype]
        have hw' : (p₁ w : Fin (P.rank (k + 1)) → R) = toOld (Nat.succ_ne_self k) x :=
          congrArg Subtype.val hw
        rw [hw', LinearEquiv.symm_apply_apply]
    · obtain ⟨hsurj, hinj⟩ := P.exact_gt m (Nat.succ_le_of_lt hgt)
      refine ⟨fun z hz ↦ ?_, fun x hx hcob ↦ ?_⟩
      · obtain ⟨x₀, hx₀, u, hu⟩ := hsurj z hz
        refine ⟨(toOld (by omega : m + 1 ≠ k)).symm x₀, ?_, u, ?_⟩
        · rw [hnewD_gt (by omega)]
          simp [hx₀]
        · rw [hnewφ_ne (by omega : m + 1 ≠ k)]
          simpa using hu
      · have hx₀ : P.d (m + 1) (toOld (by omega : m + 1 ≠ k) x) = 0 := by
          rw [hnewD_gt (by omega)] at hx
          have hx' := congrArg (toOld (by omega : m + 2 ≠ k)) hx
          simpa using hx'
        have hcob₀ :
            ∃ u : C.X m, P.φ (m + 1) (toOld (by omega : m + 1 ≠ k) x) = C.d m (m + 1) u := by
          rw [hnewφ_ne (by omega : m + 1 ≠ k)] at hcob
          exact hcob
        obtain ⟨y₀, hy₀⟩ := hinj _ hx₀ hcob₀
        refine ⟨(toOld (by omega : m ≠ k)).symm y₀, ?_⟩
        rw [hnewD_gt hgt]
        simp [hy₀]

private def partialApproxOne (C : CochainComplex (ModuleCat.{u} R) ℕ) (r : ℕ) (hr : 1 ≤ r)
    (hBound : ∀ n, r ≤ n → IsZero (C.X n))
    (hFin : ∀ n, Module.Finite R (C.homology n)) :
    PartialApprox C r 1 := by
  suffices ∀ j, 1 ≤ r - j → PartialApprox C r (r - j) by
    have h1 : r - (r - 1) = 1 := by omega
    exact h1 ▸ this (r - 1) (by omega)
  intro j
  induction j with
  | zero =>
    intro _
    simpa using partialApproxBase C r hBound
  | succ j ih =>
    intro hj
    have hstep : r - (j + 1) + 1 = r - j := by omega
    have hlt : r - (j + 1) < r := by omega
    exact partialApproxStep C r (r - (j + 1)) hlt hFin (hstep ▸ ih (by omega))

/-- **Mumford's finite projective complex approximation**: for a bounded cochain complex `C` of
flat modules over a Noetherian commutative ring `R` with finitely generated cohomology, there exist
a bounded cochain complex `K` of finite projective `R`-modules and a morphism `φ : K ⟶ C` that is a
quasi-isomorphism before and after extension of scalars along every `R`-algebra `R'`. -/
theorem exists_finite_projective_universal_quasiIso
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (r : ℕ)
    (hBound : ∀ n, r ≤ n → IsZero (C.X n))
    (hFlat : ∀ n, Module.Flat R (C.X n))
    (hFin : ∀ n, Module.Finite R (C.homology n)) :
    ∃ (K : CochainComplex (ModuleCat.{u} R) ℕ) (φ : K ⟶ C),
      (∀ n, r ≤ n → IsZero (K.X n)) ∧
      (∀ n, Module.Finite R (K.X n)) ∧
      (∀ n, Module.Projective R (K.X n)) ∧
      (∀ n, IsIso (HomologicalComplex.homologyMap φ n)) ∧
      (∀ (R' : Type u) [CommRing R'] [Algebra R R'] (n : ℕ),
        IsIso (HomologicalComplex.homologyMap ((extendScalarsComplex R').map φ) n)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · let K : CochainComplex (ModuleCat.{u} R) ℕ :=
      CochainComplex.of (fun _ ↦ ModuleCat.of R (Fin 0 → R)) (fun _ ↦ 0) (fun _ ↦ by simp)
    let φ : K ⟶ C := CochainComplex.ofHom (fun _ ↦ 0) (fun _ ↦ by simp)
    have hKZero : ∀ n, 0 ≤ n → IsZero (K.X n) := fun _ _ ↦
      ModuleCat.isZero_iff_subsingleton.mpr inferInstance
    have hKFin : ∀ n, Module.Finite R (K.X n) := fun _ ↦ inferInstance
    have hKProj : ∀ n, Module.Projective R (K.X n) := fun _ ↦ inferInstance
    have hKFlatPos : ∀ n, 1 ≤ n → Module.Flat R (K.X n) := fun _ _ ↦ inferInstance
    have hCSub : ∀ n, Subsingleton (C.X n) := fun n ↦
      ModuleCat.isZero_iff_subsingleton.mp (hBound n (Nat.zero_le n))
    have hConeSub : ∀ n, Subsingleton (coneObj K C n) := fun n ↦ by
      cases n with
      | zero => exact inferInstanceAs (Subsingleton (Fin 0 → R))
      | succ m =>
        have _ := hCSub m
        exact inferInstanceAs (Subsingleton (Prod (C.X m : Type u) (Fin 0 → R)))
    have hinj : Function.Injective (coneDiff φ 0) :=
      fun x y _ ↦ (hConeSub 0).elim x y
    have hex : ∀ n, Function.Exact (coneDiff φ n) (coneDiff φ (n + 1)) := fun n y ↦
      ⟨fun _ ↦ ⟨0, (hConeSub (n + 1)).elim _ _⟩, fun _ ↦ (hConeSub (n + 2)).elim _ _⟩
    have hIso := fun n ↦ isIso_homologyMap_of_cone_exact φ hinj hex n
    have hBC := (isIso_homologyMap_extendScalars_of_cone_exact φ 0 hKZero hBound hFlat hKFlatPos
      hinj hex).2
    exact ⟨K, φ, hKZero, hKFin, hKProj, hIso, hBC⟩
  · let P := partialApproxOne C r hr hBound hFin
    let Z₁ : Submodule R (Fin (P.rank 1) → R) := LinearMap.ker (P.d 1)
    let K₀ : Submodule R (Prod (C.X 0 : Type u) (Z₁ : Type u)) :=
      LinearMap.ker ((C.d 0 1).hom.coprod (-(P.φ 1 ∘ₗ Z₁.subtype)))
    let φ₀ : K₀ →ₗ[R] (C.X 0 : Type u) :=
      LinearMap.fst R (C.X 0 : Type u) (Z₁ : Type u) ∘ₗ K₀.subtype
    let d₀ : K₀ →ₗ[R] (Fin (P.rank 1) → R) :=
      Z₁.subtype ∘ₗ LinearMap.snd R (C.X 0 : Type u) (Z₁ : Type u) ∘ₗ K₀.subtype
    let X : ℕ → ModuleCat.{u} R
      | 0 => ModuleCat.of R K₀
      | n + 1 => ModuleCat.of R (Fin (P.rank (n + 1)) → R)
    let d : ∀ n, X n ⟶ X (n + 1)
      | 0 => ModuleCat.ofHom d₀
      | n + 1 => ModuleCat.ofHom (P.d (n + 1))
    have hsq : ∀ n, d n ≫ d (n + 1) = 0 := by
      intro n
      cases n with
      | zero =>
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        rintro ⟨⟨c, ⟨x, hx⟩⟩, _⟩
        exact LinearMap.mem_ker.mp hx
      | succ m => exact ModuleCat.hom_ext (P.d_comp_d (m + 1))
    let K : CochainComplex (ModuleCat.{u} R) ℕ := CochainComplex.of X d hsq
    let f : ∀ n, K.X n ⟶ C.X n
      | 0 => ModuleCat.ofHom φ₀
      | n + 1 => ModuleCat.ofHom (P.φ (n + 1))
    have hK_d (n : ℕ) : K.d n (n + 1) = d n := by simp [K]
    have hcomm : ∀ n, f n ≫ C.d n (n + 1) = K.d n (n + 1) ≫ f (n + 1) := by
      intro n
      rw [hK_d n]
      cases n with
      | zero =>
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        rintro ⟨⟨c, ⟨x, hx⟩⟩, hcx⟩
        have hmem : C.d 0 1 c - P.φ 1 x = 0 := by
          simpa [K₀, sub_eq_add_neg] using LinearMap.mem_ker.mp hcx
        exact sub_eq_zero.mp hmem
      | succ m => exact ModuleCat.hom_ext (P.comm (m + 1))
    let φ : K ⟶ C := CochainComplex.ofHom f hcomm
    have hK₀Fin : Module.Finite R K₀ := by
      let i : LinearMap.ker (C.d 0 1).hom →ₗ[R] K₀ :=
        (LinearMap.inl R (C.X 0 : Type u) (Z₁ : Type u) ∘ₗ
            (LinearMap.ker (C.d 0 1).hom).subtype).codRestrict K₀ fun c ↦ by
          simp [K₀, LinearMap.mem_ker.mp c.2]
      let p : K₀ →ₗ[R] Z₁ := LinearMap.snd R (C.X 0 : Type u) (Z₁ : Type u) ∘ₗ K₀.subtype
      have _ : Module.Finite R (C.homology 0) := hFin 0
      have hker0Fin : Module.Finite R (LinearMap.ker (C.d 0 1).hom) := by
        let e0 : LinearMap.ker (C.d 0 1).hom ≃ₗ[R] (C.homology 0 : Type u) :=
          (Submodule.quotEquivOfEqBot _ (by
            ext z
            simp only [Submodule.mem_bot, LinearMap.mem_range, Subtype.ext_iff,
              LinearMap.codRestrict_apply, prevDiff, LinearMap.zero_apply,
              ZeroMemClass.coe_zero, exists_const, eq_comm])).symm.trans
            (homologyLinearEquivQuot C 0).symm
        exact Module.Finite.equiv e0.symm
      have _ : Module.Finite R (LinearMap.range p) := inferInstance
      refine Module.Finite.of_exact (f := i) (g := p.rangeRestrict) (fun y ↦ ?_)
        p.surjective_rangeRestrict
      obtain ⟨⟨c, x⟩, hy⟩ := y
      constructor
      · intro hpx
        have hx0 : x = 0 := congrArg Subtype.val hpx
        subst hx0
        have hc0 : C.d 0 1 c = 0 := by
          simpa [K₀] using LinearMap.mem_ker.mp hy
        exact ⟨⟨c, LinearMap.mem_ker.mpr hc0⟩, Subtype.ext rfl⟩
      · rintro ⟨c', hc'⟩
        rw [← hc']
        exact Subtype.ext rfl
    have hφ_f (n : ℕ) : φ.f n = f n := rfl
    have hinj : Function.Injective (coneDiff φ 0) := by
      intro y₁ y₂ hy
      rw [coneDiff_zero_apply, coneDiff_zero_apply, hφ_f 0, hK_d 0] at hy
      have h1 := congrArg (Prod.fst : (C.X 0 : Type u) × (Fin (P.rank 1) → R) → _) hy
      have h2 := congrArg (Prod.snd : (C.X 0 : Type u) × (Fin (P.rank 1) → R) → _) hy
      apply Subtype.ext
      apply Prod.ext
      · exact h1
      · apply Subtype.ext
        exact h2
    have hex : ∀ n, Function.Exact (coneDiff φ n) (coneDiff φ (n + 1)) := by
      intro n p
      refine ⟨fun hp ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ LinearMap.congr_fun (coneDiff_comp_coneDiff φ n) u⟩
      rcases p with ⟨c, x⟩
      rw [coneDiff_succ_apply, hφ_f (n + 1), hK_d (n + 1)] at hp
      have hp1 : C.d n (n + 1) c - P.φ (n + 1) x = 0 := congrArg Prod.fst hp
      have hp2 : -(P.d (n + 1) x) = 0 := congrArg Prod.snd hp
      have hx_cyc : P.d (n + 1) x = 0 := neg_eq_zero.mp hp2
      cases n with
      | zero =>
        have hmem : (c, (⟨x, LinearMap.mem_ker.mpr hx_cyc⟩ : Z₁)) ∈ K₀ := by
          rw [LinearMap.mem_ker]
          simpa [sub_eq_add_neg] using hp1
        refine ⟨⟨(c, ⟨x, LinearMap.mem_ker.mpr hx_cyc⟩), hmem⟩, ?_⟩
        rw [coneDiff_zero_apply, hφ_f 0, hK_d 0]
        rfl
      | succ m =>
        obtain ⟨hsurj₂, hinj₂⟩ := P.exact_gt (m + 1) (by omega)
        have hφx : P.φ (m + 2) x = C.d (m + 1) (m + 2) c := (sub_eq_zero.mp hp1).symm
        obtain ⟨y, hy⟩ := hinj₂ x hx_cyc ⟨c, hφx⟩
        have hc' : C.d (m + 1) (m + 2) (c - P.φ (m + 1) y) = 0 := by
          rw [map_sub]
          have hcm : C.d (m + 1) (m + 2) (P.φ (m + 1) y) = P.φ (m + 2) (P.d (m + 1) y) :=
            LinearMap.congr_fun (P.comm (m + 1)) y
          rw [hcm, hy, hφx, sub_self]
        have hlift : ∃ (w : Fin (P.rank (m + 1)) → R), P.d (m + 1) w = 0 ∧
            ∃ b : C.X m, P.φ (m + 1) w - (c - P.φ (m + 1) y) = C.d m (m + 1) b := by
          cases m with
          | zero =>
            obtain ⟨w, hw, b, hb⟩ := P.surj_k (c - P.φ 1 y) hc'
            exact ⟨w, hw, b, hb⟩
          | succ k =>
            obtain ⟨w, hw, b, hb⟩ := (P.exact_gt (k + 1) (by omega)).1 (c - P.φ (k + 2) y) hc'
            exact ⟨w, hw, b, hb⟩
        obtain ⟨w, hw, b, hb⟩ := hlift
        refine ⟨(-b, -(y + w)), ?_⟩
        rw [coneDiff_succ_apply, hφ_f (m + 1), hK_d (m + 1)]
        apply Prod.ext
        · change C.d m (m + 1) (-b) - P.φ (m + 1) (-(y + w)) = c
          rw [map_neg, map_neg, sub_neg_eq_add, map_add, ← hb]
          abel
        · change -(P.d (m + 1) (-(y + w))) = x
          rw [map_neg, neg_neg, map_add, hy, hw, add_zero]
    have hKZero : ∀ n, r ≤ n → IsZero (K.X n) := by
      rintro (_ | m) hn
      · omega
      · have hr0 : P.rank (m + 1) = 0 := P.rank_ge (m + 1) hn
        have _ : Subsingleton (Fin (P.rank (m + 1)) → R) := by rw [hr0]; infer_instance
        exact ModuleCat.isZero_iff_subsingleton.mpr inferInstance
    have hKFin : ∀ n, Module.Finite R (K.X n)
      | 0 => hK₀Fin
      | m + 1 => inferInstanceAs (Module.Finite R (Fin (P.rank (m + 1)) → R))
    have hKFlatPos : ∀ n, 1 ≤ n → Module.Flat R (K.X n)
      | 0, hn => by omega
      | m + 1, _ => inferInstanceAs (Module.Flat R (Fin (P.rank (m + 1)) → R))
    obtain ⟨hK₀Flat, hBC⟩ := isIso_homologyMap_extendScalars_of_cone_exact φ r hKZero hBound hFlat
      hKFlatPos hinj hex
    have hKProj : ∀ n, Module.Projective R (K.X n)
      | 0 =>
        have _ : Module.FinitePresentation R (K.X 0) := Module.finitePresentation_of_finite R _
        Module.Flat.projective_of_finitePresentation
      | m + 1 => inferInstanceAs (Module.Projective R (Fin (P.rank (m + 1)) → R))
    exact ⟨K, φ, hKZero, hKFin, hKProj, fun n ↦ isIso_homologyMap_of_cone_exact φ hinj hex n, hBC⟩

end MumfordConstruction

end AlgebraicGeometry
