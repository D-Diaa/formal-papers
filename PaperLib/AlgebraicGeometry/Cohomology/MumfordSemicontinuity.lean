module

public import PaperLib.AlgebraicGeometry.Cohomology.MumfordComplex
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Flat.Extensions
import TauCeti.RingTheory.Flat.Reduced
import TauCeti.RingTheory.Spectrum.Prime.Semicontinuity

/-!
# Algebraic Semicontinuity, Euler Characteristic, and Grauert's Theorem

This module deduces the algebraic cohomology-and-base-change theorems for a bounded `ℕ`-indexed
cochain complex `C` of flat modules with finitely generated cohomology over a Noetherian
commutative ring `R`, directly from Mumford's finite projective approximation
(`AlgebraicGeometry.exists_finite_projective_universal_quasiIso`). Passing to a universal
quasi-isomorphic bounded finite projective complex `K` reduces fibrewise homology dimensions,
Euler characteristics, base-change bijectivity, and vanishing to linear algebra of finitely
presented modules and projective cokernels over `Spec R`.

## Main declarations

* `AlgebraicGeometry.subsingleton_homology_extendScalars_of_le`:
  uniform amplitude bound `H^q(R' ⊗_R C) = 0` for all `R`-algebras `R'` and all `q ≥ r`.
* `AlgebraicGeometry.finiteDimensional_homology_extendScalars`:
  fibrewise finite-dimensionality of `H^q(k ⊗_R C)` over every field `k` with `[Algebra R k]`.
* `AlgebraicGeometry.upperSemicontinuous_finrank_homology_fiber`:
  upper semicontinuity of `p ↦ dim_{κ(p)} H^q(κ(p) ⊗_R C)` on `Spec R`.
* `AlgebraicGeometry.isLocallyConstant_eulerChar_homology_fiber`:
  local constancy of the truncated fibrewise Euler characteristic on `Spec R` above a uniform
  fibrewise vanishing degree `N`.
* `AlgebraicGeometry.grauert_of_isLocallyConstant_finrank_homology_fiber`:
  Grauert's theorem over reduced Noetherian rings: local constancy of `p ↦ dim_{κ(p)} H^q`
  implies `H^q(C)` is flat and projective and `homologyExtendScalars R' C q` is bijective for
  every `R`-algebra `R'`.
* `AlgebraicGeometry.vanishing_and_baseChange_of_forall_fiber_subsingleton`:
  fibrewise vanishing of `H^q(κ(p) ⊗_R C)` at all `p ∈ Spec R` implies `H^q(C) = 0` and
  universal base-change bijectivity in degree `q - 1` (for `0 < q`), without reducedness.
-/

public section

noncomputable section

open CategoryTheory Limits Module TensorProduct
open scoped ChangeOfRings

namespace AlgebraicGeometry

universe u

section ConcreteHomology

variable {R : Type u} [CommRing R]

private lemma extendScalars_hom_comm {R' : Type u} [CommRing R'] [Algebra R R']
    {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    (ModuleCat.extendScalarsAlgebraMapIso (S := R') N).toLinearEquiv.toLinearMap ∘ₗ
        ((ModuleCat.extendScalars (algebraMap R R')).map f).hom =
      f.hom.baseChange R' ∘ₗ
        (ModuleCat.extendScalarsAlgebraMapIso (S := R') M).toLinearEquiv.toLinearMap := by
  have h : (ModuleCat.extendScalars (algebraMap R R')).map f ≫
      (ModuleCat.extendScalarsAlgebraMapIso (S := R') N).hom =
      (ModuleCat.extendScalarsAlgebraMapIso (S := R') M).hom ≫
        ModuleCat.ofHom (f.hom.baseChange R') := by
    rw [← Iso.inv_comp_eq]
    refine ModuleCat.hom_ext (AlgebraTensorModule.ext fun s m ↦ ?_)
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      ModuleCat.hom_ofHom, LinearMap.baseChange_tmul]
    exact (congrArg (fun x ↦ (ModuleCat.extendScalarsAlgebraMapIso (S := R') N).hom
        (((ModuleCat.extendScalars (algebraMap R R')).map f) x))
        (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul M s m)).trans
      ((congrArg (ModuleCat.extendScalarsAlgebraMapIso (S := R') N).hom
        (ModuleCat.ExtendScalars.map_tmul (algebraMap R R') f s m)).trans
        (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul N s (f m)))
  exact ModuleCat.hom_ext_iff.mp h

private abbrev scInduced (S : ShortComplex (ModuleCat.{u} R)) :
    ((S.X₂ : Type u) ⧸ LinearMap.range S.f.hom) →ₗ[R] (S.X₃ : Type u) :=
  (LinearMap.range S.f.hom).liftQ S.g.hom
    (LinearMap.range_le_ker_iff.mpr <| ModuleCat.hom_ext_iff.mp S.zero)

private def scHomologyLift (S : ShortComplex (ModuleCat.{u} R)) :
    (S.moduleCatLeftHomologyData.H : Type u) →ₗ[R] LinearMap.ker (scInduced S) :=
  (LinearMap.range S.moduleCatToCycles).liftQ
    (((LinearMap.range S.f.hom).mkQ.comp (LinearMap.ker S.g.hom).subtype).codRestrict _
      fun z ↦ LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp z.2))
    (by
      rintro _ ⟨x, rfl⟩
      exact LinearMap.mem_ker.mpr (Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)))

private def scHomologyEquiv (S : ShortComplex (ModuleCat.{u} R)) :
    (S.homology : Type u) ≃ₗ[R] LinearMap.ker (scInduced S) :=
  S.moduleCatHomologyIso.toLinearEquiv.trans <| LinearEquiv.ofBijective (scHomologyLift S)
    ⟨(injective_iff_map_eq_zero _).mpr fun q hq ↦ by
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val hq)
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, Subtype.ext hy⟩,
    fun ⟨y, hy⟩ ↦ by
      rw [Submodule.ker_liftQ] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, Subtype.ext rfl⟩⟩

private lemma scHomologyEquiv_homologyπ (S : ShortComplex (ModuleCat.{u} R)) (z : S.cycles) :
    ((scHomologyEquiv S (S.homologyπ z) : LinearMap.ker (scInduced S)) :
        (S.X₂ : Type u) ⧸ LinearMap.range S.f.hom) =
      (LinearMap.range S.f.hom).mkQ (S.iCycles z) := by
  change ((scHomologyLift S (S.moduleCatHomologyIso.hom (S.homologyπ z)) :
      LinearMap.ker (scInduced S)) : (S.X₂ : Type u) ⧸ LinearMap.range S.f.hom) = _
  rw [S.π_moduleCatCyclesIso_hom_apply]
  exact congrArg (LinearMap.range S.f.hom).mkQ (S.moduleCatCyclesIso_hom_i_apply z)

private def scExtendCokEquiv (R' : Type u) [CommRing R'] [Algebra R R']
    (S : ShortComplex (ModuleCat.{u} R)) :
    ((((ModuleCat.extendScalars (algebraMap R R')).mapShortComplex.obj S).X₂ : Type u) ⧸
        LinearMap.range ((ModuleCat.extendScalars (algebraMap R R')).mapShortComplex.obj S).f.hom)
      ≃ₗ[R'] R' ⊗[R] ((S.X₂ : Type u) ⧸ LinearMap.range S.f.hom) := by
  let e₁ := (ModuleCat.extendScalarsAlgebraMapIso (S := R') S.X₁).toLinearEquiv
  let e₂ := (ModuleCat.extendScalarsAlgebraMapIso (S := R') S.X₂).toLinearEquiv
  have hrange : (LinearMap.range ((ModuleCat.extendScalars (algebraMap R R')).map S.f).hom).map
      e₂.toLinearMap = LinearMap.range (S.f.hom.baseChange R') := by
    rw [← LinearMap.range_comp, extendScalars_hom_comm,
      LinearMap.range_comp_of_range_eq_top _ e₁.range]
  exact (Submodule.Quotient.equiv _ _ e₂ hrange).trans
    (S.f.hom.cokernelBaseChangeEquiv (S := R')).symm

private lemma scExtendCokEquiv_mkQ (R' : Type u) [CommRing R'] [Algebra R R']
    (S : ShortComplex (ModuleCat.{u} R))
    (x : ((ModuleCat.extendScalars (algebraMap R R')).mapShortComplex.obj S).X₂) :
    scExtendCokEquiv R' S ((LinearMap.range _).mkQ x) =
      (LinearMap.range S.f.hom).mkQ.baseChange R'
        ((ModuleCat.extendScalarsAlgebraMapIso (S := R') S.X₂).hom x) := by
  apply (S.f.hom.cokernelBaseChangeEquiv (S := R')).injective
  simpa [scExtendCokEquiv] using
    (LinearMap.congr_fun (S.f.hom.cokernel_baseChange_square (S := R')) _).symm

private def scExtendHomologyEquiv (R' : Type u) [CommRing R'] [Algebra R R']
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (q : ℕ) :
    ((((extendScalarsComplex R').obj C).homology q) : Type u)
      ≃ₗ[R'] LinearMap.ker ((scInduced (C.sc q)).baseChange R') := by
  let S := C.sc q
  let S' := (ModuleCat.extendScalars (algebraMap R R')).mapShortComplex.obj S
  let e₃ := (ModuleCat.extendScalarsAlgebraMapIso (S := R') S.X₃).toLinearEquiv
  have hcomm : e₃.toLinearMap ∘ₗ scInduced S' =
      (scInduced S).baseChange R' ∘ₗ (scExtendCokEquiv R' S).toLinearMap := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    have h1 := LinearMap.congr_fun (extendScalars_hom_comm (R' := R') S.g) x
    have h2 := LinearMap.congr_fun
      (LinearMap.baseChange_comp (A := R') (LinearMap.range S.f.hom).mkQ (scInduced S))
      ((ModuleCat.extendScalarsAlgebraMapIso (S := R') S.X₂).hom x)
    change e₃ (S'.g x) = (scInduced S).baseChange R'
      (scExtendCokEquiv R' S ((LinearMap.range S'.f.hom).mkQ x))
    rw [scExtendCokEquiv_mkQ]
    exact h1.trans h2
  have hkerEq : LinearMap.ker (scInduced S') =
      (LinearMap.ker ((scInduced S).baseChange R')).comap (scExtendCokEquiv R' S).toLinearMap := by
    rw [← LinearMap.ker_comp, ← hcomm, LinearMap.ker_comp_of_ker_eq_bot _ e₃.ker]
  exact (scHomologyEquiv S').trans
    ((LinearEquiv.ofEq _ _ hkerEq).trans ((scExtendCokEquiv R' S).ofSubmodule' _))

private def kerBaseChangeMap (R' : Type u) [CommRing R'] [Algebra R R']
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (u : M →ₗ[R] N) :
    R' ⊗[R] LinearMap.ker u →ₗ[R'] LinearMap.ker (u.baseChange R') :=
  (u.ker.subtype.baseChange R').codRestrict (LinearMap.ker (u.baseChange R')) fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul s x =>
      rw [LinearMap.mem_ker, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        Submodule.coe_subtype, LinearMap.mem_ker.mp x.2, TensorProduct.tmul_zero]
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

private lemma homologyExtendScalars_compat_kerBaseChangeMap
    (R' : Type u) [CommRing R'] [Algebra R R']
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (q : ℕ) :
    (scExtendHomologyEquiv R' C q).toLinearMap ∘ₗ homologyExtendScalars R' C q =
      kerBaseChangeMap R' (scInduced (C.sc q)) ∘ₗ
        (scHomologyEquiv (C.sc q)).toLinearMap.baseChange R' := by
  let C' := (extendScalarsComplex R').obj C
  refine AlgebraTensorModule.ext fun s h ↦ ?_
  obtain ⟨z, rfl⟩ := ((ModuleCat.epi_iff_surjective (C.sc q).homologyπ).mp inferInstance) h
  let z'ker : LinearMap.ker (C'.sc q).g.hom :=
    ⟨(1 : R') ⊗ₜ[R,algebraMap R R'] ((C.sc q).iCycles z), by
      change ((ModuleCat.extendScalars (algebraMap R R')).map (C.sc q).g)
        ((1 : R') ⊗ₜ[R,algebraMap R R'] ((C.sc q).iCycles z)) = 0
      have h0 : (C.sc q).g ((C.sc q).iCycles z) = 0 := congrArg (fun ψ ↦ ψ z) (C.sc q).iCycles_g
      rw [ModuleCat.ExtendScalars.map_tmul, h0, TensorProduct.tmul_zero]
      rfl⟩
  let z' := (C'.sc q).moduleCatCyclesIso.inv z'ker
  have hz' : (C'.sc q).iCycles z' = (1 : R') ⊗ₜ[R,algebraMap R R'] ((C.sc q).iCycles z) :=
    congrArg (fun ψ ↦ ψ z'ker) (C'.sc q).moduleCatCyclesIso_inv_iCycles
  let y' : (C'.homology q : Type u) := (C'.sc q).homologyπ z'
  change scExtendHomologyEquiv R' C q
      (homologyExtendScalars R' C q (s ⊗ₜ[R] (C.sc q).homologyπ z)) =
    kerBaseChangeMap R' _ (((scHomologyEquiv (C.sc q)).toLinearMap.baseChange R')
      (s ⊗ₜ[R] (C.sc q).homologyπ z))
  have hhe : homologyExtendScalars R' C q (s ⊗ₜ[R] (C.sc q).homologyπ z) = s • y' :=
    homologyExtendScalars_tmul_homologyπ R' C q z z' hz' s
  rw [hhe, map_smul, LinearMap.baseChange_tmul]
  apply Subtype.ext
  change s • scExtendCokEquiv R' (C.sc q) ((scHomologyEquiv (C'.sc q) ((C'.sc q).homologyπ z')).1) =
    s ⊗ₜ[R] ((scHomologyEquiv (C.sc q) ((C.sc q).homologyπ z)).1)
  rw [scHomologyEquiv_homologyπ, scHomologyEquiv_homologyπ]
  have hcok : scExtendCokEquiv R' (C.sc q)
        ((LinearMap.range (C'.sc q).f.hom).mkQ ((C'.sc q).iCycles z')) =
      (LinearMap.range (C.sc q).f.hom).mkQ.baseChange R'
        ((ModuleCat.extendScalarsAlgebraMapIso (S := R') (C.sc q).X₂).hom
          ((C'.sc q).iCycles z')) := scExtendCokEquiv_mkQ R' (C.sc q) _
  rw [hcok, hz', ModuleCat.extendScalarsAlgebraMapIso_hom_tmul, LinearMap.baseChange_tmul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private lemma bijective_kerBaseChangeMap_of_flat
    (R' : Type u) [CommRing R'] [Algebra R R']
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (u : M →ₗ[R] N) [Module.Flat R (LinearMap.range u)] [Module.Flat R (N ⧸ LinearMap.range u)] :
    Function.Bijective (kerBaseChangeMap R' u) := by
  have hex₁ := LinearMap.exact_subtype_rangeRestrict u
  have hinj₁ : Function.Injective ((LinearMap.ker u).subtype.baseChange R') := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact LinearMap.lTensor_injective_of_exact_of_flat u.rangeRestrict u.surjective_rangeRestrict
      _ (Submodule.injective_subtype _) hex₁ R'
  have hex₁' : Function.Exact ((LinearMap.ker u).subtype.baseChange R')
      (u.rangeRestrict.baseChange R') := by
    rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
    exact lTensor_exact R' hex₁ u.surjective_rangeRestrict
  have hinj₂ : Function.Injective ((LinearMap.range u).subtype.baseChange R') := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact LinearMap.lTensor_injective_of_exact_of_flat (LinearMap.range u).mkQ
      (Submodule.mkQ_surjective _) _ (Submodule.injective_subtype _)
      (LinearMap.exact_subtype_mkQ _) R'
  refine ⟨fun x y hxy ↦ hinj₁ (congrArg Subtype.val hxy), fun ⟨y, hy⟩ ↦ ?_⟩
  have hcomp : u.baseChange R' =
      (LinearMap.range u).subtype.baseChange R' ∘ₗ u.rangeRestrict.baseChange R' := by
    rw [← LinearMap.baseChange_comp]; rfl
  rw [LinearMap.mem_ker, hcomp, LinearMap.comp_apply] at hy
  obtain ⟨x, hx⟩ := (hex₁' y).mp (hinj₂ (hy.trans (map_zero _).symm))
  exact ⟨x, Subtype.ext hx⟩

private lemma bijective_homologyExtendScalars_of_flat_coker
    (R' : Type u) [CommRing R'] [Algebra R R']
    {K C : CochainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ C) (q : ℕ)
    [IsIso (HomologicalComplex.homologyMap φ q)]
    [IsIso (HomologicalComplex.homologyMap ((extendScalarsComplex R').map φ) q)]
    [Module.Flat R (K.sc q).X₃]
    [Module.Flat R ((K.sc q).X₃ ⧸ LinearMap.range (K.sc q).g.hom)] :
    Function.Bijective (homologyExtendScalars R' C q) := by
  rw [bijective_homologyExtendScalars_iff_of_isIso R' φ q]
  have _ : Module.Flat R ((K.sc q).X₃ ⧸ LinearMap.range (scInduced (K.sc q))) := by
    rwa [Submodule.range_liftQ]
  have _ : Module.Flat R (LinearMap.range (scInduced (K.sc q))) :=
    Function.Exact.flat_left_of_injective_of_surjective (LinearMap.exact_subtype_mkQ _)
      (Submodule.injective_subtype _) (Submodule.mkQ_surjective _)
  have hcomp : Function.Bijective (kerBaseChangeMap R' (scInduced (K.sc q)) ∘ₗ
      (scHomologyEquiv (K.sc q)).toLinearMap.baseChange R') :=
    (bijective_kerBaseChangeMap_of_flat R' (scInduced (K.sc q))).comp
      ((scHomologyEquiv (K.sc q)).baseChange R R' _ _).bijective
  rw [← homologyExtendScalars_compat_kerBaseChangeMap R' K q] at hcomp
  exact (Function.Bijective.of_comp_iff' (scExtendHomologyEquiv R' K q).bijective _).mp hcomp

private lemma finrank_homology_extendScalars_eq
    (κ : Type u) [Field κ] [Algebra R κ]
    {K C : CochainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ C) (q : ℕ)
    [IsIso (HomologicalComplex.homologyMap ((extendScalarsComplex κ).map φ) q)] :
    Module.finrank κ ((((extendScalarsComplex κ).obj C).homology q) : Type u) =
      Module.finrank κ ((LinearMap.ker ((K.sc q).g.hom.baseChange κ)).map
        (LinearMap.range ((K.sc q).f.hom.baseChange κ)).mkQ) := by
  let S := K.sc q
  let d' := (LinearMap.range (S.f.hom.baseChange κ)).liftQ (S.g.hom.baseChange κ)
    (LinearMap.range_le_ker_iff.mpr <| by
      rw [← LinearMap.baseChange_comp, ← ModuleCat.hom_comp, S.zero, ModuleCat.hom_zero,
        LinearMap.baseChange_zero])
  have hcomm : (scInduced S).baseChange κ =
      d' ∘ₗ (S.f.hom.cokernelBaseChangeEquiv (S := κ)).toLinearMap := by
    refine AlgebraTensorModule.ext fun s y ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    simp [d', scInduced]
  rw [(asIso (HomologicalComplex.homologyMap
        ((extendScalarsComplex κ).map φ) q)).toLinearEquiv.finrank_eq.symm,
    (scExtendHomologyEquiv κ K q).finrank_eq, ← Submodule.ker_liftQ _ _ _, hcomm,
    LinearMap.ker_comp]
  exact ((S.f.hom.cokernelBaseChangeEquiv (S := κ)).ofSubmodule' _).finrank_eq

private lemma sc_succ_f_eq_sc_g_equiv (C : CochainComplex (ModuleCat.{u} R) ℕ) (m : ℕ) :
    ∃ e : ((C.sc m).X₃ : Type u) ≃ₗ[R] ((C.sc (m + 1)).X₂ : Type u),
      (LinearMap.range (C.sc m).g.hom).map e.toLinearMap =
        LinearMap.range (C.sc (m + 1)).f.hom := by
  have hp : (ComplexShape.up ℕ).prev (m + 1) = m := (ComplexShape.up ℕ).prev_eq' rfl
  have hn : (ComplexShape.up ℕ).next m = m + 1 := (ComplexShape.up ℕ).next_eq' rfl
  change ∃ e : (C.X ((ComplexShape.up ℕ).next m) : Type u) ≃ₗ[R] (C.X (m + 1) : Type u),
    (LinearMap.range (C.d m ((ComplexShape.up ℕ).next m)).hom).map e.toLinearMap =
      LinearMap.range (C.d ((ComplexShape.up ℕ).prev (m + 1)) (m + 1)).hom
  generalize (ComplexShape.up ℕ).prev (m + 1) = a at hp ⊢
  generalize (ComplexShape.up ℕ).next m = b at hn ⊢
  subst hp hn
  exact ⟨LinearEquiv.refl R _, by simp⟩

end ConcreteHomology

section LocalSplitting

private lemma injective_and_flat_of_forall_injective_baseChange_residueField
    {R : Type u} [CommRing R]
    {W P : Type u} [AddCommGroup W] [Module R W] [Module.Finite R W]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (u : W →ₗ[R] P)
    (h : ∀ p : PrimeSpectrum R, Function.Injective (u.baseChange p.asIdeal.ResidueField)) :
    Function.Injective u ∧ Module.Flat R W := by
  have hloc (m : Ideal R) [hm : m.IsMaximal] :
      Function.Injective (u.baseChange (Localization.AtPrime m)) ∧
        Module.Flat (Localization.AtPrime m) (Localization.AtPrime m ⊗[R] W) := by
    let A := Localization.AtPrime m
    let k := IsLocalRing.ResidueField A
    have _ : Module.Free A (A ⊗[R] P) := Module.free_of_flat_of_isLocalRing
    have huA_inj : Function.Injective ((u.baseChange A).lTensor k) := by
      change Function.Injective
        (AlgebraTensorModule.lTensor k k (AlgebraTensorModule.lTensor A A u))
      rw [← EquivLike.comp_injective _ (AlgebraTensorModule.cancelBaseChange R A k k P),
        ← LinearEquiv.coe_coe, ← LinearMap.coe_comp,
        ← AlgebraTensorModule.lTensor_comp_cancelBaseChange,
        LinearMap.coe_comp, LinearEquiv.coe_coe, EquivLike.injective_comp]
      exact h ⟨m, hm.isPrime⟩
    obtain ⟨l', hl'⟩ :=
      (IsLocalRing.split_injective_iff_lTensor_residueField_injective (u.baseChange A)).mpr huA_inj
    have _ := Module.Projective.of_split (u.baseChange A) l' hl'
    exact ⟨Function.HasLeftInverse.injective ⟨l', LinearMap.congr_fun hl'⟩, inferInstance⟩
  refine ⟨fun x y hxy ↦ Module.eq_of_localization_maximal
      (fun m _ ↦ Localization.AtPrime m ⊗[R] W) (fun m _ ↦ TensorProduct.mk R _ W 1) x y
      fun m _ ↦ (hloc m).1 (by simp [hxy]),
    Module.flat_of_isLocalized_maximal R W (fun m _ ↦ Localization.AtPrime m ⊗[R] W)
      (fun m _ ↦ TensorProduct.mk R _ W 1) fun m _ ↦ ?_⟩
  have _ := (hloc m).2
  exact Module.Flat.trans R (Localization.AtPrime m) _

end LocalSplitting

section Consequences

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (C : CochainComplex (ModuleCat.{u} R) ℕ) (r : ℕ)
  (hBound : ∀ n, r ≤ n → IsZero (C.X n))
  (hFlat : ∀ n, Module.Flat R (C.X n))
  (hFin : ∀ n, Module.Finite R (C.homology n))

include hBound in
omit [IsNoetherianRing R] in
/-- **(1a) Uniform amplitude bound**: for every `R`-algebra `R'` and every `q ≥ r`,
`H^q(R' ⊗_R C)` vanishes. -/
theorem subsingleton_homology_extendScalars_of_le
    (R' : Type u) [CommRing R'] [Algebra R R']
    {q : ℕ} (hq : r ≤ q) :
    Subsingleton ((((extendScalarsComplex R').obj C).homology q) : Type u) := by
  have _ : Subsingleton ((((extendScalarsComplex R').obj C).sc q).X₂ : Type u) :=
    ModuleCat.isZero_iff_subsingleton.mp
      ((ModuleCat.extendScalars (algebraMap R R')).map_isZero (hBound q hq))
  exact (scHomologyEquiv (((extendScalarsComplex R').obj C).sc q)).toEquiv.subsingleton

include hBound hFlat hFin in
/-- **(1b) Fibrewise finite-dimensionality**: for every field `k` with `[Algebra R k]` and every
`q : ℕ`, `H^q(k ⊗_R C)` is finite-dimensional over `k`. -/
theorem finiteDimensional_homology_extendScalars
    (k : Type u) [Field k] [Algebra R k] (q : ℕ) :
    FiniteDimensional k ((((extendScalarsComplex k).obj C).homology q) : Type u) := by
  obtain ⟨K, φ, _, hKFin, _, _, hBC⟩ :=
    exists_finite_projective_universal_quasiIso C r hBound hFlat hFin
  have _ := hBC k q
  have _ := hKFin q
  have _ : FiniteDimensional k ((((extendScalarsComplex k).obj K).sc q).X₂ : Type u) :=
    Module.Finite.equiv (ModuleCat.extendScalarsAlgebraMapIso (S := k) (K.X q)).toLinearEquiv.symm
  have _ : FiniteDimensional k ((((extendScalarsComplex k).obj K).homology q) : Type u) :=
    Module.Finite.equiv (scHomologyEquiv (((extendScalarsComplex k).obj K).sc q)).symm
  exact Module.Finite.equiv
    (asIso (HomologicalComplex.homologyMap ((extendScalarsComplex k).map φ) q)).toLinearEquiv

include hBound hFlat hFin in
/-- **(2) Upper semicontinuity**: `p ↦ dim_{κ(p)} H^q(κ(p) ⊗_R C)` is upper semicontinuous on
`Spec R`. -/
theorem upperSemicontinuous_finrank_homology_fiber (q : ℕ) :
    UpperSemicontinuous fun p : PrimeSpectrum R ↦
      Module.finrank p.asIdeal.ResidueField
        ((((extendScalarsComplex p.asIdeal.ResidueField).obj C).homology q) : Type u) := by
  obtain ⟨K, φ, _, hKFin, hKProj, _, hBC⟩ :=
    exists_finite_projective_universal_quasiIso C r hBound hFlat hFin
  have _ : Module.Finite R (K.sc q).X₂ := hKFin q
  have _ : Module.Finite R (K.sc q).X₃ := hKFin _
  have _ : Module.Projective R (K.sc q).X₃ := hKProj _
  convert LinearMap.upperSemicontinuous_finrank_fiber_homology (K.sc q).f.hom (K.sc q).g.hom
    (ModuleCat.hom_ext_iff.mp (K.sc q).zero) using 1
  ext p
  have _ := hBC p.asIdeal.ResidueField q
  exact finrank_homology_extendScalars_eq p.asIdeal.ResidueField φ q

include hBound hFlat hFin in
/-- **(3) Local constancy of fibrewise Euler characteristic**: if `H^q(κ(p) ⊗_R C) = 0` for all
`p` and all `q ≥ N`, then `p ↦ ∑_{q < N} (-1)^q dim_{κ(p)} H^q(κ(p) ⊗_R C)` is locally constant on
`Spec R`. -/
theorem isLocallyConstant_eulerChar_homology_fiber (N : ℕ)
    (hN : ∀ (p : PrimeSpectrum R) (q : ℕ), N ≤ q →
      Subsingleton ((((extendScalarsComplex p.asIdeal.ResidueField).obj C).homology q) : Type u)) :
    IsLocallyConstant fun p : PrimeSpectrum R ↦
      ∑ q ∈ Finset.range N,
        (-1 : ℤ) ^ q *
          (Module.finrank p.asIdeal.ResidueField
            ((((extendScalarsComplex p.asIdeal.ResidueField).obj C).homology q) : Type u) : ℤ) := by
  obtain ⟨K, φ, hKZero, hKFin, hKProj, _, hBC⟩ :=
    exists_finite_projective_universal_quasiIso C r hBound hFlat hFin
  let M : ℕ := max N r
  have hlcSum : IsLocallyConstant fun p : PrimeSpectrum R ↦
      ∑ q ∈ Finset.range M, (-1 : ℤ) ^ q * (Module.rankAtStalk (K.X q) p : ℤ) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    have hq (q : ℕ) : ∀ᶠ p' in nhds p,
        Module.rankAtStalk (K.X q) p' = Module.rankAtStalk (K.X q) p := by
      have _ := hKFin q
      have _ := hKProj q
      have _ := Module.finitePresentation_of_projective R (K.X q)
      exact (Module.isLocallyConstant_rankAtStalk (R := R) (M := K.X q)).eventually_eq p
    filter_upwards [(Filter.eventually_all_finset (Finset.range M)).mpr fun q _ ↦ hq q] with p' hp'
    exact Finset.sum_congr rfl fun q hqM ↦ by rw [hp' q hqM]
  convert hlcSum using 1
  ext p
  let κ := p.asIdeal.ResidueField
  let K' := (extendScalarsComplex κ).obj K
  have hfd (n : ℕ) : FiniteDimensional κ (K'.X n : Type u) := by
    have _ := hKFin n
    exact Module.Finite.equiv
      (ModuleCat.extendScalarsAlgebraMapIso (S := κ) (K.X n)).toLinearEquiv.symm
  have hsumNM :
      ∑ q ∈ Finset.range N, (-1 : ℤ) ^ q *
          (Module.finrank κ ((((extendScalarsComplex κ).obj C).homology q) : Type u) : ℤ) =
        ∑ q ∈ Finset.range M, (-1 : ℤ) ^ q * (Module.finrank κ (K'.homology q : Type u) : ℤ) := by
    rw [Finset.sum_subset (Finset.range_mono (le_max_left N r)) fun q _ hqN ↦ by
      have _ := hN p q (by simpa [Finset.mem_range] using hqN)
      simp [Module.finrank_zero_of_subsingleton]]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have _ := hBC κ q
    rw [(asIso (HomologicalComplex.homologyMap
      ((extendScalarsComplex κ).map φ) q)).toLinearEquiv.finrank_eq]
  have htele : ∀ m : ℕ,
      ∑ q ∈ Finset.range m, (-1 : ℤ) ^ q * (Module.finrank κ (K'.homology q : Type u) : ℤ) =
        (∑ q ∈ Finset.range m, (-1 : ℤ) ^ q * (Module.finrank κ (K'.X q : Type u) : ℤ)) +
          (-1 : ℤ) ^ m * (Module.finrank κ (LinearMap.range (K'.sc m).f.hom) : ℤ) := by
    intro m
    induction m with
    | zero =>
      have h0 : (K'.sc 0).f = 0 := K'.shape _ 0 (by simp)
      simp only [Finset.sum_range_zero, pow_zero, one_mul, zero_add]
      rw [h0, ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot, Nat.cast_zero]
    | succ m ih =>
      have _ : FiniteDimensional κ (K'.sc m).X₂ := hfd m
      have _ : FiniteDimensional κ (K'.sc m).X₃ := hfd _
      obtain ⟨e, he⟩ := sc_succ_f_eq_sc_g_equiv K' m
      have hHm : Module.finrank κ (K'.homology m : Type u) =
          Module.finrank κ ((LinearMap.ker (K'.sc m).g.hom).map
            (LinearMap.range (K'.sc m).f.hom).mkQ) := by
        rw [← Submodule.ker_liftQ]
        exact (scHomologyEquiv (K'.sc m)).finrank_eq
      have h1 := LinearMap.finrank_map_mkQ_ker_add_finrank (K'.sc m).f.hom (K'.sc m).g.hom
        (ModuleCat.hom_ext_iff.mp (K'.sc m).zero)
      have h2 : Module.finrank κ ((K'.sc m).X₂ ⧸ LinearMap.range (K'.sc m).f.hom) +
          Module.finrank κ (LinearMap.range (K'.sc m).f.hom) =
          Module.finrank κ (K'.X m : Type u) :=
        Submodule.finrank_quotient_add_finrank (LinearMap.range (K'.sc m).f.hom)
      have h3 := Submodule.finrank_quotient_add_finrank (LinearMap.range (K'.sc m).g.hom)
      have h4 : Module.finrank κ (LinearMap.range (K'.sc (m + 1)).f.hom) =
          Module.finrank κ (LinearMap.range (K'.sc m).g.hom) := by
        rw [← he, (e.submoduleMap _).finrank_eq]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ]
      have hHmZ : (Module.finrank κ (K'.homology m : Type u) : ℤ) =
          (Module.finrank κ (K'.X m : Type u) : ℤ) -
            (Module.finrank κ (LinearMap.range (K'.sc (m + 1)).f.hom) : ℤ) -
            (Module.finrank κ (LinearMap.range (K'.sc m).f.hom) : ℤ) := by omega
      rw [hHmZ]; ring
  rw [hsumNM, htele M]
  have _ : Subsingleton ((K'.sc M).X₂ : Type u) := ModuleCat.isZero_iff_subsingleton.mp
    ((ModuleCat.extendScalars (algebraMap R κ)).map_isZero (hKZero M (le_max_right N r)))
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have _ := hKFin q
  have _ := hKProj q
  have _ := Module.finitePresentation_of_projective R (K.X q)
  have hX : Module.finrank κ (K'.X q : Type u) = Module.finrank κ (κ ⊗[R] (K.X q : Type u)) :=
    (ModuleCat.extendScalarsAlgebraMapIso (S := κ) (K.X q)).toLinearEquiv.finrank_eq
  rw [hX, Module.rankAtStalk_eq]

include hBound hFlat hFin in
/-- **(4) Grauert's theorem over reduced Noetherian rings**: if `R` is reduced and
`p ↦ dim_{κ(p)} H^q(κ(p) ⊗_R C)` is locally constant on `Spec R`, then `H^q(C)` is flat and
projective over `R`, and `homologyExtendScalars R' C q` is bijective for every `R`-algebra `R'`. -/
theorem grauert_of_isLocallyConstant_finrank_homology_fiber
    [_root_.IsReduced R] (q : ℕ)
    (hlc : IsLocallyConstant fun p : PrimeSpectrum R ↦
      Module.finrank p.asIdeal.ResidueField
        ((((extendScalarsComplex p.asIdeal.ResidueField).obj C).homology q) : Type u)) :
    Module.Flat R (C.homology q) ∧ Module.Projective R (C.homology q) ∧
      ∀ (R' : Type u) [CommRing R'] [Algebra R R'],
        Function.Bijective (homologyExtendScalars R' C q) := by
  obtain ⟨K, φ, _, hKFin, hKProj, hIso, hBC⟩ :=
    exists_finite_projective_universal_quasiIso C r hBound hFlat hFin
  have _ : Module.Finite R (K.sc q).X₂ := hKFin q
  have _ : Module.Finite R (K.sc q).X₃ := hKFin _
  have _ : Module.Projective R (K.sc q).X₃ := hKProj _
  have _ := Module.finitePresentation_of_projective R (K.sc q).X₃
  let dbar := scInduced (K.sc q)
  let W := ((K.sc q).X₂ : Type u) ⧸ LinearMap.range (K.sc q).f.hom
  let Q := ((K.sc q).X₃ : Type u) ⧸ LinearMap.range (K.sc q).g.hom
  have hkey (p : PrimeSpectrum R) :
      Module.finrank p.asIdeal.ResidueField
          ((((extendScalarsComplex p.asIdeal.ResidueField).obj C).homology q) : Type u) +
        Module.rankAtStalk (K.sc q).X₃ p =
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber W) +
        Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber Q) := by
    let κ := p.asIdeal.ResidueField
    have _ := hBC κ q
    rw [finrank_homology_extendScalars_eq κ φ q, Module.rankAtStalk_eq,
      ((K.sc q).f.hom.cokernelBaseChangeEquiv (S := κ)).finrank_eq,
      ((K.sc q).g.hom.cokernelBaseChangeEquiv (S := κ)).finrank_eq]
    exact LinearMap.finrank_map_mkQ_ker_add_finrank _ _ (by
      rw [← LinearMap.baseChange_comp, ← ModuleCat.hom_comp, (K.sc q).zero,
        ModuleCat.hom_zero, LinearMap.baseChange_zero])
  have hWQ (p : PrimeSpectrum R) : ∀ᶠ p' in nhds p,
      Module.finrank p'.asIdeal.ResidueField (p'.asIdeal.Fiber W) =
        Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber W) ∧
      Module.finrank p'.asIdeal.ResidueField (p'.asIdeal.Fiber Q) =
        Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber Q) := by
    filter_upwards [hlc.eventually_eq p,
      (Module.isLocallyConstant_rankAtStalk (R := R) (M := (K.sc q).X₃)).eventually_eq p,
      Module.upperSemicontinuous_finrank_fiber W p _ (Nat.lt_succ_self _),
      Module.upperSemicontinuous_finrank_fiber Q p _ (Nat.lt_succ_self _)] with p' hH hR hW hQ
    have h1 := hkey p
    have h2 := hkey p'
    omega
  have _ := Module.finitePresentation_of_finite R W
  have _ := Module.finitePresentation_of_finite R Q
  have _ := Module.projective_of_isLocallyConstant_finrank_fiber W
    ((IsLocallyConstant.iff_eventually_eq _).mpr fun p ↦ (hWQ p).mono fun _ h ↦ h.1)
  have _ := Module.projective_of_isLocallyConstant_finrank_fiber Q
    ((IsLocallyConstant.iff_eventually_eq _).mpr fun p ↦ (hWQ p).mono fun _ h ↦ h.2)
  have _ : Module.Flat R ((K.sc q).X₃ ⧸ LinearMap.range dbar) := by
    rw [Submodule.range_liftQ]; exact inferInstanceAs (Module.Flat R Q)
  have _ : Module.Flat R (LinearMap.range dbar) :=
    Function.Exact.flat_left_of_injective_of_surjective (LinearMap.exact_subtype_mkQ _)
      (Submodule.injective_subtype _) (Submodule.mkQ_surjective _)
  have _ : Module.Flat R (LinearMap.ker dbar) :=
    Function.Exact.flat_left_of_injective_of_surjective (LinearMap.exact_subtype_rangeRestrict dbar)
      (Submodule.injective_subtype _) dbar.surjective_rangeRestrict
  have _ := Module.finitePresentation_of_finite R (LinearMap.ker dbar)
  have _ : Module.Projective R (LinearMap.ker dbar) := Module.Flat.projective_of_finitePresentation
  have _ := hIso q
  let eHC := (asIso (HomologicalComplex.homologyMap φ q)).symm.toLinearEquiv.trans
    (scHomologyEquiv (K.sc q))
  refine ⟨Module.Flat.of_linearEquiv eHC, Module.Projective.of_equiv eHC.symm, fun R' _ _ ↦ ?_⟩
  have _ := hBC R' q
  exact bijective_homologyExtendScalars_of_flat_coker R' φ q

include hBound hFlat hFin in
/-- **(5) Fibrewise vanishing and shifted base change (without reducedness)**: if `H^q(κ(p) ⊗_R C)`
vanishes at every `p ∈ Spec R`, then `H^q(C) = 0`, and if `0 < q` then
`homologyExtendScalars R' C (q - 1)` is bijective for every `R`-algebra `R'`. -/
theorem vanishing_and_baseChange_of_forall_fiber_subsingleton (q : ℕ)
    (hvan : ∀ p : PrimeSpectrum R,
      Subsingleton ((((extendScalarsComplex p.asIdeal.ResidueField).obj C).homology q) : Type u)) :
    Subsingleton (C.homology q : Type u) ∧
      (0 < q → ∀ (R' : Type u) [CommRing R'] [Algebra R R'],
        Function.Bijective (homologyExtendScalars R' C (q - 1))) := by
  obtain ⟨K, φ, _, hKFin, hKProj, hIso, hBC⟩ :=
    exists_finite_projective_universal_quasiIso C r hBound hFlat hFin
  have _ : Module.Finite R (K.sc q).X₂ := hKFin q
  have _ : Module.Finite R (K.sc q).X₃ := hKFin _
  have _ : Module.Projective R (K.sc q).X₃ := hKProj _
  let dbar := scInduced (K.sc q)
  obtain ⟨hdbar_inj, hW_flat⟩ :=
    injective_and_flat_of_forall_injective_baseChange_residueField dbar fun p ↦ by
      let κ := p.asIdeal.ResidueField
      have _ := hBC κ q
      have _ := hvan p
      have _ := (asIso (HomologicalComplex.homologyMap
        ((extendScalarsComplex κ).map φ) q)).toLinearEquiv.toEquiv.subsingleton
      have _ := (scExtendHomologyEquiv κ K q).toEquiv.symm.subsingleton
      exact (injective_iff_map_eq_zero _).mpr fun x hx ↦
        congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker (dbar.baseChange κ)) 0)
  have _ := hIso q
  have _ : Subsingleton (LinearMap.ker dbar) :=
    ⟨fun x y ↦ Subtype.ext (hdbar_inj (by rw [LinearMap.mem_ker.mp x.2, LinearMap.mem_ker.mp y.2]))⟩
  refine ⟨((asIso (HomologicalComplex.homologyMap φ q)).symm.toLinearEquiv.trans
    (scHomologyEquiv (K.sc q))).toEquiv.subsingleton, fun hq R' _ _ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  rw [Nat.succ_sub_one]
  have _ := hIso m
  have _ := hBC R' m
  have _ : Module.Projective R (K.sc m).X₃ := hKProj _
  obtain ⟨e, he⟩ := sc_succ_f_eq_sc_g_equiv K m
  have _ : Module.Flat R ((K.sc m).X₃ ⧸ LinearMap.range (K.sc m).g.hom) :=
    Module.Flat.of_linearEquiv (Submodule.Quotient.equiv _ _ e he)
  exact bijective_homologyExtendScalars_of_flat_coker R' φ m

end Consequences

end AlgebraicGeometry
