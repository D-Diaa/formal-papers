module

public import PaperLib.Algebra.KTheory.Devissage.Core
public import PaperLib.Algebra.KTheory.ReducedK0.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.ProjectiveDimension

import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.Category.ModuleCat.Finrank

/-!
# Finite Projective Resolutions and the Cartan–Poincaré Isomorphism `K₀(R) ≃+ G₀(R)`

For a commutative ring `R`, the Cartan map
`TauCeti.cartanMap R : K₀(proj R) →+ G₀(mod R)` compares the Grothendieck group of finitely
generated projective `R`-modules with the Grothendieck group of finitely generated `R`-modules.
Following Quillen's resolution theorem on `K₀` (Quillen 1973, §4, Theorem 3 Corollaries; Srinivas
1996, Ch. 3; Weibel 2013, Ch. II, §7 and Ch. V, §3), this module proves the unconditional
Cartan–Poincaré isomorphism `K₀(R) ≃+ G₀(R)` over principal ideal domains and arbitrary Dedekind
domains, together with generic-rank invariants, Steinitz–Kaplansky projectivity, torsion vanishing,
and concrete Euler-characteristic evaluations on `ℤ` and `ℤ/6ℤ`:

1. **Generic rank on `G₀(R)` and length-`1` syzygy resolutions**:
   * Over any commutative integral domain `R`, `Module.finrank R` is additive across short exact
     sequences of finitely generated `R`-modules and descends to
     `fgModuleRankHom R : G₀(R) →+ ℤ`, pulling back along `TauCeti.cartanMap R` to
     `projectiveGenericRankHom R : K₀(R) →+ ℤ`.
   * Any surjective presentation `π : (Fin n → R) →ₗ[R] M` with finitely generated projective
     syzygy `LinearMap.ker π` assembles into `lengthOneProjectiveResolution π` of length `1`.
2. **Principal ideal domains (`cartanEquivOfPID` and `fgModuleG0EquivIntOfPID`)**:
   * Over a principal ideal domain `R`, every submodule `K ≤ (Fin n → R)` is finitely generated
     and free (`submodule_fin_free_of_pid`), giving length-`1` finite projective resolutions for
     all finitely generated `R`-modules (`exists_length_one_resolution_of_pid`) and the Cartan
     isomorphism `cartanEquivOfPID R : K₀(R) ≃+ G₀(R)`.
   * Composing with `projectiveFinrankEquivOfPID R : K₀(R) ≃+ ℤ` yields
     `fgModuleG0EquivIntOfPID R : G₀(R) ≃+ ℤ` sending `[M] ↦ (Module.finrank R M : ℤ)` with
     inverse `m ↦ m[R]`, annihilating every finitely generated torsion `R`-module
     (`fgModuleClass_eq_zero_of_isTorsion_of_pid`) and every torsion-filtered object
     (`fgModuleClass_eq_zero_of_torsion_filtration_of_pid`).
3. **Arbitrary Dedekind domains (`cartanEquivOfDedekindDomain`)**:
   * Every nonzero ideal `I : Ideal R` of a Dedekind domain `R` is an invertible `R`-module
     (`ideal_invertible_of_ne_bot`), hence every ideal of `R` is projective
     (`ideal_projective_of_isDedekindDomain`). Coordinate-projection induction on `n : ℕ` proves
     that every submodule `K ≤ (Fin n → R)` is finitely generated and projective
     (`submodule_fin_projective_of_isDedekindDomain`), yielding the Steinitz–Kaplansky equivalence
     `projective_iff_isTorsionFree_of_isDedekindDomain` and the torsion splitting
     `torsionProdQuotientEquivOfDedekindDomain`.
   * Plugging length-`1` syzygy resolutions into `TauCeti.cartanEquiv` establishes
     `cartanEquivOfDedekindDomain R : K₀(R) ≃+ G₀(R)`, evaluates its inverse on short exact
     presentations (`cartanEquivOfDedekindDomain_symm_eq_sub`), and proves
     `[R ⧸ Ideal.span {r}] = 0` for every nonzero `r : R`.
4. **Concrete Euler characteristic on `ℤ` and `ℤ/6ℤ`**:
   * Evaluates `(cartanEquivOfDedekindDomain ℤ).symm` on `[ZMod 6] ∈ G₀(ℤ)` via
     `0 → ℤ →[×6] ℤ → ℤ/6ℤ → 0` as `[ℤ] - [ℤ] = 0`, while `fgModuleG0EquivIntOfPID ℤ [ℤ] = 1`
     certifies `[ℤ] ≠ 0` and nontriviality of `G₀(ℤ)` and `K₀(ℤ)`.

## Main declarations

* `Algebra.KTheory.ProjectiveResolution.fgModuleRankHom`,
  `Algebra.KTheory.ProjectiveResolution.projectiveGenericRankHom`,
  `Algebra.KTheory.ProjectiveResolution.lengthOneProjectiveResolution`
* `Algebra.KTheory.ProjectiveResolution.submodule_fin_free_of_pid`,
  `Algebra.KTheory.ProjectiveResolution.exists_length_one_resolution_of_pid`,
  `Algebra.KTheory.ProjectiveResolution.cartanEquivOfPID`,
  `Algebra.KTheory.ProjectiveResolution.projectiveFinrankEquivOfPID`,
  `Algebra.KTheory.ProjectiveResolution.fgModuleG0EquivIntOfPID`,
  `Algebra.KTheory.ProjectiveResolution.fgModuleClass_eq_zero_of_isTorsion_of_pid`,
  `Algebra.KTheory.ProjectiveResolution.fgModuleClass_eq_zero_of_torsion_filtration_of_pid`
* `Algebra.KTheory.ProjectiveResolution.ideal_invertible_of_ne_bot`,
  `Algebra.KTheory.ProjectiveResolution.ideal_projective_of_isDedekindDomain`,
  `Algebra.KTheory.ProjectiveResolution.submodule_fin_projective_of_isDedekindDomain`,
  `Algebra.KTheory.ProjectiveResolution.projective_iff_isTorsionFree_of_isDedekindDomain`,
  `Algebra.KTheory.ProjectiveResolution.torsionProdQuotientEquivOfDedekindDomain`
* `Algebra.KTheory.ProjectiveResolution.cartanEquivOfDedekindDomain`,
  `Algebra.KTheory.ProjectiveResolution.cartanMap_bijective_of_dedekindDomain`,
  `Algebra.KTheory.ProjectiveResolution.cartanEquivOfDedekindDomain_symm_eq_sub`,
  `Algebra.KTheory.ProjectiveResolution.cartanEquivOfDedekindDomain_symm_quotient_span_singleton`,
  `Algebra.KTheory.ProjectiveResolution.fgModuleClass_quotient_span_singleton_eq_zero`
* `Algebra.KTheory.ProjectiveResolution.cartanEquivInt_symm_zmod_six_eq_sub`,
  `Algebra.KTheory.ProjectiveResolution.cartanEquivInt_symm_zmod_six`,
  `Algebra.KTheory.ProjectiveResolution.fgModuleClass_zmod_six_eq_zero`,
  `Algebra.KTheory.ProjectiveResolution.fgModuleG0EquivIntOfPID_int_self`,
  `Algebra.KTheory.ProjectiveResolution.fgModuleClass_int_ne_zero`,
  `Algebra.KTheory.ProjectiveResolution.nontrivial_fgModuleG0_int`
-/

public section

noncomputable section

namespace PaperLib.Algebra.KTheory.ProjectiveResolution

open CategoryTheory CategoryTheory.Limits Algebra.KTheory
open scoped nonZeroDivisors

universe u

/-! ### 1. Generic Rank Homomorphism and Length-`1` Syzygy Resolutions -/

section GenericRankAndSyzygy

/-- Generic rank homomorphism `ρ_R : G₀(R) →+ ℤ` over a commutative integral domain `R`,
characterizing `[M] ↦ (Module.finrank R M : ℤ)` via rank-nullity additivity on short exact
sequences of finitely generated `R`-modules. -/
def fgModuleRankHom (R : Type u) [CommRing R] [IsDomain R] :
    TauCeti.ExactK0.{u} (TauCeti.finiteModulesExactStructure R) →+ ℤ :=
  TauCeti.ExactK0.lift.{u, u, u + 1, 0}
    { obj := fun X ↦ (Module.finrank R X.obj : ℤ)
      map_conflation := fun S hS ↦ by
        rw [TauCeti.finiteModulesExactStructure_conflation_iff] at hS
        have hfin₂ : Module.Finite R (S.map (ModuleCat.isFG R).ι).X₂ :=
          (ModuleCat.isFG_iff S.X₂.obj).mp S.X₂.property
        have hadd :
            Module.finrank R (S.map (ModuleCat.isFG R).ι).X₂ =
              Module.finrank R (S.map (ModuleCat.isFG R).ι).X₁ +
                Module.finrank R (S.map (ModuleCat.isFG R).ι).X₃ :=
          hS.moduleCat_finrank_eq_add
        exact_mod_cast hadd }

@[simp]
theorem fgModuleRankHom_of (R : Type u) [CommRing R] [IsDomain R] (X : FGModuleCat.{u} R) :
    fgModuleRankHom R (TauCeti.ExactK0.of.{u, u, u + 1} X) = (Module.finrank R X.obj : ℤ) :=
  TauCeti.ExactK0.lift_of _ _

/-- Projective generic rank homomorphism `ρ_R ∘ c_R : K₀(R) →+ ℤ` over an integral domain `R`,
obtained by precomposing `fgModuleRankHom R` with `TauCeti.cartanMap R`. -/
def projectiveGenericRankHom (R : Type u) [CommRing R] [IsDomain R] :
    TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R) →+ ℤ :=
  (fgModuleRankHom R).comp (TauCeti.cartanMap R)

@[simp]
theorem projectiveGenericRankHom_apply (R : Type u) [CommRing R] [IsDomain R]
    (x : TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R)) :
    projectiveGenericRankHom R x = fgModuleRankHom R (TauCeti.cartanMap R x) := by
  rfl

/-- Evaluating `projectiveGenericRankHom R` on a projective generator `[P]` gives
`(Module.finrank R P.obj : ℤ)`. -/
theorem projectiveGenericRankHom_of (R : Type u) [CommRing R] [IsDomain R]
    (P : (TauCeti.finiteProjectiveModules R).FullSubcategory) :
    projectiveGenericRankHom R (TauCeti.ExactK0.of.{u, u, u + 1} P) =
      (Module.finrank R P.obj : ℤ) := by
  simp [projectiveGenericRankHom]

/-- Evaluating `projectiveGenericRankHom R` on the regular module `[R]` yields `1`. -/
theorem projectiveGenericRankHom_freeUnitObj (R : Type u) [CommRing R] [IsDomain R] :
    projectiveGenericRankHom R (TauCeti.ExactK0.of.{u, u, u + 1} (TauCeti.freeUnitObj R)) = 1 := by
  rw [projectiveGenericRankHom_of, TauCeti.freeUnitObj_obj, ModuleCat.finrank_of_self R,
    Nat.cast_one]

/-- Every torsion module over a commutative integral domain `R` has vanishing `Module.finrank`. -/
theorem finrank_eq_zero_of_isTorsion {R : Type u} [CommRing R] [IsDomain R]
    {M : Type u} [AddCommGroup M] [Module R M] (hM : Module.IsTorsion R M) :
    Module.finrank R M = 0 := by
  obtain ⟨s, hs_card, hs_indep⟩ := exists_set_linearIndependent R M
  have hempty : s = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨a, ha⟩ := @hM x
    have ha_coe : (a : R) • (⟨x, hx⟩ : s).1 = 0 := ha
    have hzero_a : (a : R) = 0 := by
      have hlin := linearIndependent_iff'.mp hs_indep
        ({⟨x, hx⟩} : Finset s) (fun _ ↦ (a : R))
      refine hlin ?_ ⟨x, hx⟩ (Finset.mem_singleton_self _)
      simpa using ha_coe
    exact nonZeroDivisors.coe_ne_zero a hzero_a
  subst hempty
  simp [Module.finrank, ← hs_card]

/-- Given a surjective `R`-linear map `π : (Fin n → R) →ₗ[R] M` whose kernel is finitely
generated and projective over `R`, the short exact sequence `0 → ker π → (Fin n → R) → M → 0`
defines a length-`1` finite projective resolution of `ModuleCat.of R M`. -/
def lengthOneProjectiveResolution {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]
    {n : ℕ} (π : (Fin n → R) →ₗ[R] M) (hπ : Function.Surjective π)
    (hfin : Module.Finite R (LinearMap.ker π))
    (hproj : Module.Projective R (LinearMap.ker π)) :
    (TauCeti.ExactStructure.abelian (ModuleCat.{u} R)).FiniteResolution
      (TauCeti.finiteProjectiveModules R) (ModuleCat.of R M) :=
  let S := π.shortComplexKer
  have hS : S.ShortExact := π.shortExact_shortComplexKer hπ
  have hfree : TauCeti.finiteProjectiveModules R S.X₂ :=
    TauCeti.finiteProjectiveModules_iff.mpr
      ⟨inferInstanceAs (Module.Finite R (Fin n → R)),
        inferInstanceAs (Module.Projective R (Fin n → R))⟩
  have hker : TauCeti.finiteProjectiveModules R S.X₁ :=
    TauCeti.finiteProjectiveModules_iff.mpr ⟨hfin, hproj⟩
  .step hfree S.f S.g S.zero ((TauCeti.ExactStructure.abelian_conflation S).mpr hS) (.base hker)

/-- `lengthOneProjectiveResolution` has resolution length `1`. -/
@[simp]
theorem lengthOneProjectiveResolution_length {R : Type u} [Ring R] {M : Type u} [AddCommGroup M]
    [Module R M] {n : ℕ} (π : (Fin n → R) →ₗ[R] M) (hπ : Function.Surjective π)
    (hfin : Module.Finite R (LinearMap.ker π))
    (hproj : Module.Projective R (LinearMap.ker π)) :
    (lengthOneProjectiveResolution π hπ hfin hproj).length = 1 := by
  simp [lengthOneProjectiveResolution]

/-- The module Euler class of `lengthOneProjectiveResolution π` in `K₀(R)` is
`[Fin n → R] - [ker π]`. -/
@[simp]
theorem moduleEulerClass_lengthOneProjectiveResolution {R : Type u} [Ring R] {M : Type u}
    [AddCommGroup M] [Module R M] {n : ℕ} (π : (Fin n → R) →ₗ[R] M) (hπ : Function.Surjective π)
    (hfin : Module.Finite R (LinearMap.ker π))
    (hproj : Module.Projective R (LinearMap.ker π)) :
    TauCeti.moduleEulerClass R (lengthOneProjectiveResolution π hπ hfin hproj) =
      TauCeti.ExactK0.of.{u, u, u + 1}
        ⟨ModuleCat.of R (Fin n → R),
          TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩ -
      TauCeti.ExactK0.of.{u, u, u + 1}
        ⟨ModuleCat.of R (LinearMap.ker π),
          TauCeti.finiteProjectiveModules_iff.mpr ⟨hfin, hproj⟩⟩ := by
  simp [lengthOneProjectiveResolution]

end GenericRankAndSyzygy

/-! ### 2. Principal Ideal Domains: Length-`1` Free Resolutions, `K₀(R) ≃+ G₀(R) ≃+ ℤ` -/

section PrincipalIdealDomains

/-- Over a principal ideal domain `R`, every submodule `K` of a finite free module `Fin n → R`
is finitely generated and free over `R`. -/
theorem submodule_fin_free_of_pid {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (n : ℕ) (K : Submodule R (Fin n → R)) :
    Module.Finite R K ∧ Module.Free R K := by
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun R (Fin n)) K
  exact ⟨Module.Finite.of_basis b, Module.Free.of_basis b⟩

/-- Over a principal ideal domain `R`, every finitely generated `R`-module `M` admits a finite
resolution of length `1` by finitely generated projective `R`-modules. -/
theorem exists_length_one_resolution_of_pid {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ r : (TauCeti.ExactStructure.abelian (ModuleCat.{u} R)).FiniteResolution
      (TauCeti.finiteProjectiveModules R) M, r.length = 1 := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R M
  obtain ⟨hfin, hfree⟩ := submodule_fin_free_of_pid n (LinearMap.ker π)
  have hproj : Module.Projective R (LinearMap.ker π) := Module.Projective.of_free
  exact ⟨lengthOneProjectiveResolution π hπ hfin hproj,
    lengthOneProjectiveResolution_length π hπ hfin hproj⟩

/-- Over a principal ideal domain `R`, every finitely generated `R`-module admits a finite
resolution by finitely generated projective `R`-modules. -/
theorem finiteModules_le_admitsFiniteResolution_of_pid (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] :
    ModuleCat.isFG R ≤
      (TauCeti.ExactStructure.abelian (ModuleCat.{u} R)).admitsFiniteResolution
        (TauCeti.finiteProjectiveModules R) := by
  intro M hM
  have hfin : Module.Finite R M := (ModuleCat.isFG_iff M).mp hM
  obtain ⟨r, _⟩ := exists_length_one_resolution_of_pid M
  exact (TauCeti.ExactStructure.admitsFiniteResolution_iff _ _).mpr ⟨r⟩

/-- **Cartan–Poincaré isomorphism for principal ideal domains**: over any PID `R`, the Cartan map
`K₀(R) →+ G₀(R)` is an additive equivalence. -/
def cartanEquivOfPID (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R) ≃+
      TauCeti.ExactK0.{u} (TauCeti.finiteModulesExactStructure R) :=
  TauCeti.cartanEquiv R (finiteModules_le_admitsFiniteResolution_of_pid R)

@[simp]
theorem cartanEquivOfPID_apply (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (x : TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R)) :
    cartanEquivOfPID R x = TauCeti.cartanMap R x :=
  TauCeti.cartanEquiv_apply R (finiteModules_le_admitsFiniteResolution_of_pid R) x

@[simp]
theorem cartanEquivOfPID_symm_of (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (X : FGModuleCat.{u} R) :
    (cartanEquivOfPID R).symm (TauCeti.ExactK0.of.{u, u, u + 1} X) =
      TauCeti.moduleEulerClassOf R
        (finiteModules_le_admitsFiniteResolution_of_pid R X.obj X.property) := by
  simp [cartanEquivOfPID]

/-- Bijectivity of `TauCeti.cartanMap R` over any principal ideal domain `R`. -/
theorem cartanMap_bijective_of_pid (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    Function.Bijective (TauCeti.cartanMap R) :=
  TauCeti.cartanMap_bijective R (finiteModules_le_admitsFiniteResolution_of_pid R)

/-- Over any principal ideal domain `R`, every finitely generated projective `R`-module is free,
and module rank induces `K₀(R) ≃+ ℤ` inverse to `TauCeti.freeClassHom R`. -/
def projectiveFinrankEquivOfPID (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R) ≃+ ℤ :=
  TauCeti.projectiveFinrankEquiv R

@[simp]
theorem projectiveFinrankEquivOfPID_of (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (P : (TauCeti.finiteProjectiveModules R).FullSubcategory) :
    projectiveFinrankEquivOfPID R (TauCeti.ExactK0.of.{u, u, u + 1} P) =
      (Module.finrank R P.obj : ℤ) :=
  TauCeti.projectiveFinrankEquiv_of R P

@[simp]
theorem projectiveFinrankEquivOfPID_symm_apply (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (m : ℤ) :
    (projectiveFinrankEquivOfPID R).symm m = TauCeti.freeClassHom R m :=
  TauCeti.projectiveFinrankEquiv_symm_apply R m

private theorem projectiveFinrankEquivOfPID_eq_projectiveGenericRankHom (R : Type u) [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] :
    (projectiveFinrankEquivOfPID R).toAddMonoidHom = projectiveGenericRankHom R :=
  TauCeti.ExactK0.hom_ext fun P ↦ by simp

/-- **Grothendieck group `G₀(R) ≃+ ℤ` over a principal ideal domain `R`**: composing the inverse
Cartan–Poincaré equivalence `(cartanEquivOfPID R).symm` with `projectiveFinrankEquivOfPID R`
identifies `G₀(R)` canonically with `ℤ` via generic rank `[M] ↦ (Module.finrank R M : ℤ)`. -/
def fgModuleG0EquivIntOfPID (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    TauCeti.ExactK0.{u} (TauCeti.finiteModulesExactStructure R) ≃+ ℤ :=
  (cartanEquivOfPID R).symm.trans (projectiveFinrankEquivOfPID R)

/-- `fgModuleG0EquivIntOfPID R` agrees pointwise with `fgModuleRankHom R`. -/
theorem fgModuleG0EquivIntOfPID_apply (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (y : TauCeti.ExactK0.{u} (TauCeti.finiteModulesExactStructure R)) :
    fgModuleG0EquivIntOfPID R y = fgModuleRankHom R y := by
  obtain ⟨x, rfl⟩ := (cartanEquivOfPID R).surjective y
  change projectiveFinrankEquivOfPID R ((cartanEquivOfPID R).symm (cartanEquivOfPID R x)) =
    fgModuleRankHom R (cartanEquivOfPID R x)
  rw [AddEquiv.symm_apply_apply, cartanEquivOfPID_apply]
  exact DFunLike.congr_fun (projectiveFinrankEquivOfPID_eq_projectiveGenericRankHom R) x

/-- Evaluating `fgModuleG0EquivIntOfPID R` on `[X]` gives `(Module.finrank R X.obj : ℤ)`. -/
@[simp]
theorem fgModuleG0EquivIntOfPID_of (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (X : FGModuleCat.{u} R) :
    fgModuleG0EquivIntOfPID R (TauCeti.ExactK0.of.{u, u, u + 1} X) =
      (Module.finrank R X.obj : ℤ) := by
  rw [fgModuleG0EquivIntOfPID_apply, fgModuleRankHom_of]

/-- The inverse of `fgModuleG0EquivIntOfPID R` sends `m : ℤ` to `m • [R]` in `G₀(R)`. -/
@[simp]
theorem fgModuleG0EquivIntOfPID_symm_apply (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (m : ℤ) :
    (fgModuleG0EquivIntOfPID R).symm m =
      TauCeti.cartanMap R (TauCeti.freeClassHom R m) := by
  simp [fgModuleG0EquivIntOfPID]

/-- Over any principal ideal domain `R`, every finitely generated torsion `R`-module `T` has
vanishing class `[T] = 0` in `G₀(R)`. -/
theorem fgModuleClass_eq_zero_of_isTorsion_of_pid {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {T : Type u} [AddCommGroup T] [Module R T] [Module.Finite R T]
    (hT : Module.IsTorsion R T) :
    (TauCeti.ExactK0.of.{u, u, u + 1} (FGModuleCat.of R T) :
        TauCeti.ExactK0.{u} (TauCeti.finiteModulesExactStructure R)) = 0 := by
  refine (fgModuleG0EquivIntOfPID R).injective ?_
  rw [map_zero, fgModuleG0EquivIntOfPID_of]
  change (Module.finrank R T : ℤ) = 0
  rw [finrank_eq_zero_of_isTorsion hT, Nat.cast_zero]

/-- Over any principal ideal domain `R` and any object property `P` on `FGModuleCat R` consisting
of torsion modules, every object `X : FGModuleCat R` admitting a finite `P`-filtration
(`HasFiniteSubcatFiltration P X`) has vanishing class `[X] = 0` in `G₀(R)`. -/
theorem fgModuleClass_eq_zero_of_torsion_filtration_of_pid {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {P : ObjectProperty (FGModuleCat.{u} R)}
    (hP : ∀ Y : FGModuleCat.{u} R, P Y → Module.IsTorsion R Y.obj)
    {X : FGModuleCat.{u} R} (hX : HasFiniteSubcatFiltration P X) :
    (TauCeti.ExactK0.of.{u, u, u + 1} X :
        TauCeti.ExactK0.{u} (TauCeti.finiteModulesExactStructure R)) = 0 := by
  induction hX with
  | of_isZero hz =>
    rw [TauCeti.ExactK0.of_congr hz.isoZero]
    exact TauCeti.ExactK0.of_zero
  | @of_prop Y hp =>
    have hfin : Module.Finite R Y.obj := (ModuleCat.isFG_iff Y.obj).mp Y.property
    exact fgModuleClass_eq_zero_of_isTorsion_of_pid (T := Y.obj) (hP Y hp)
  | of_iso e _ ih =>
    rw [← TauCeti.ExactK0.of_congr e]
    exact ih
  | @of_shortExact S hS _ _ ih₁ ih₃ =>
    have hconf : (TauCeti.finiteModulesExactStructure R).Conflation S := by
      rw [TauCeti.finiteModulesExactStructure_eq_abelian R,
        TauCeti.ExactStructure.abelian_conflation]
      exact hS
    rw [TauCeti.ExactK0.of_conflation hconf, ih₁, ih₃, add_zero]

end PrincipalIdealDomains

/-! ### 3. Dedekind Domains: Invertible Ideals, Coordinate Induction, and Steinitz–Kaplansky -/

section DedekindSubmodules

/-- Every nonzero ideal `I` of a Dedekind domain `R` is an invertible `R`-module
(`Module.Invertible R I`), witnessed by `I * I⁻¹ = 1` in the fractional ideals of
`FractionRing R`. -/
theorem ideal_invertible_of_ne_bot {R : Type u} [CommRing R] [IsDedekindDomain R]
    {I : Ideal R} (hI : I ≠ ⊥) :
    Module.Invertible R I := by
  have hI0 : (I : FractionalIdeal R⁰ (FractionRing R)) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr hI
  let uFrac : (FractionalIdeal R⁰ (FractionRing R))ˣ := hI0.isUnit.unit
  let uSub : (Submodule R (FractionRing R))ˣ :=
    Units.map (FractionalIdeal.coeSubmoduleHom R⁰ (FractionRing R)).toMonoidHom uFrac
  have huVal : (uSub : Submodule R (FractionRing R)) =
      Submodule.map (Algebra.linearMap R (FractionRing R)) I := by
    change ((I : FractionalIdeal R⁰ (FractionRing R)) : Submodule R (FractionRing R)) = _
    exact FractionalIdeal.coeToSubmodule_coeIdeal I
  let e : (uSub : Submodule R (FractionRing R)) ≃ₗ[R] I :=
    (LinearEquiv.ofEq _ _ huVal).trans
      (I.equivMapOfInjective (Algebra.linearMap R (FractionRing R))
        (IsFractionRing.injective R (FractionRing R))).symm
  exact Module.Invertible.congr e

/-- Every ideal `I` (zero or nonzero) of a Dedekind domain `R` is a projective `R`-module. -/
theorem ideal_projective_of_isDedekindDomain {R : Type u} [CommRing R] [IsDedekindDomain R]
    (I : Ideal R) :
    Module.Projective R I := by
  by_cases hI : I = ⊥
  · subst hI
    exact Module.Projective.of_split (0 : (⊥ : Ideal R) →ₗ[R] R) (0 : R →ₗ[R] (⊥ : Ideal R))
      (LinearMap.ext fun x ↦ Subsingleton.elim _ _)
  · have hinv : Module.Invertible R I := ideal_invertible_of_ne_bot hI
    exact inferInstance

/-- **Coordinate-projection induction over Dedekind domains**: for any Dedekind domain `R` and any
`n : ℕ`, every `R`-submodule `K ≤ (Fin n → R)` is finitely generated and projective over `R`. -/
theorem submodule_fin_projective_of_isDedekindDomain {R : Type u} [CommRing R]
    [IsDedekindDomain R] :
    ∀ (n : ℕ) (K : Submodule R (Fin n → R)), Module.Finite R K ∧ Module.Projective R K
  | 0, K =>
    ⟨inferInstance,
      Module.Projective.of_split (0 : K →ₗ[R] R) (0 : R →ₗ[R] K)
        (LinearMap.ext fun x ↦ Subsingleton.elim _ _)⟩
  | n + 1, K => by
    refine ⟨inferInstance, ?_⟩
    let p : K →ₗ[R] R := (LinearMap.proj (Fin.last n)).comp K.subtype
    let I : Ideal R := LinearMap.range p
    have hprojI : Module.Projective R I := ideal_projective_of_isDedekindDomain I
    obtain ⟨s, hs⟩ :=
      Module.projective_lifting_property p.rangeRestrict LinearMap.id p.surjective_rangeRestrict
    let kerQ : Submodule R K := LinearMap.ker p.rangeRestrict
    let res : kerQ →ₗ[R] (Fin n → R) :=
      { toFun := fun y i ↦ y.1.1 i.castSucc
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hres_inj : Function.Injective res := by
      intro y₁ y₂ hy
      apply Subtype.ext
      apply Subtype.ext
      funext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · have hy₁ : p y₁.1 = 0 := by
          have hm : p.rangeRestrict y₁.1 = 0 := y₁.2
          exact congrArg Subtype.val hm
        have hy₂ : p y₂.1 = 0 := by
          have hm : p.rangeRestrict y₂.1 = 0 := y₂.2
          exact congrArg Subtype.val hm
        exact hy₁.trans hy₂.symm
      · exact congrFun hy i
    have hprojRange : Module.Projective R (LinearMap.range res) :=
      (submodule_fin_projective_of_isDedekindDomain n (LinearMap.range res)).2
    have hprojKer : Module.Projective R kerQ :=
      Module.Projective.of_equiv (LinearEquiv.ofInjective res hres_inj).symm
    let πKer : K →ₗ[R] kerQ :=
      { toFun := fun x ↦
          ⟨x - s (p.rangeRestrict x), by
            rw [LinearMap.mem_ker, map_sub]
            have hsec : p.rangeRestrict (s (p.rangeRestrict x)) = p.rangeRestrict x :=
              congr($hs (p.rangeRestrict x))
            rw [hsec, sub_self]⟩
        map_add' := fun x₁ x₂ ↦ by
          ext
          simp [sub_add_sub_comm]
        map_smul' := fun r x ↦ by
          ext
          simp [smul_sub] }
    let φ : K →ₗ[R] kerQ × I := πKer.prod p.rangeRestrict
    let ψ : kerQ × I →ₗ[R] K := kerQ.subtype.coprod s
    have hsplit : ψ.comp φ = LinearMap.id := by
      ext x
      simp [φ, ψ, πKer]
    exact Module.Projective.of_split φ ψ hsplit

/-- Over any commutative integral domain `R`, every finitely generated torsion-free `R`-module `M`
embeds `R`-linearly into a finite free module `Fin n → R` for some `n : ℕ`. -/
theorem exists_injective_fin_of_torsionFree {R : Type u} [CommRing R] [IsDomain R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsTorsionFree R M] :
    ∃ (n : ℕ) (f : M →ₗ[R] (Fin n → R)), Function.Injective f := by
  classical
  obtain ⟨m, v, hv⟩ := Module.Finite.exists_fin' R M
  have hspan : Submodule.span R (Set.range fun i : Fin m ↦ v (Pi.single i 1)) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
    obtain ⟨c, rfl⟩ := hv x
    have hc : c = ∑ i : Fin m, c i • Pi.single i (1 : R) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hc, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨I, hI_indep, a, ha0, ha_mem⟩ := exists_linearIndepOn_smul_mem_span hspan
  have hfinI : Finite I := Set.toFinite I
  cases nonempty_fintype I
  let N : Submodule R M := Submodule.span R ((fun i : Fin m ↦ v (Pi.single i 1)) '' I)
  have heq_img : ((fun i : Fin m ↦ v (Pi.single i 1)) '' I) =
      Set.range (fun j : I ↦ v (Pi.single j.1 1)) :=
    Set.image_eq_range _ I
  let bI : Module.Basis I R N :=
    (Module.Basis.span hI_indep).map
      (LinearEquiv.ofEq _ _ (congrArg (Submodule.span R) heq_img.symm))
  let eFin : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let bFin : Module.Basis (Fin (Fintype.card I)) R N := bI.reindex eFin
  let mulA : M →ₗ[R] N :=
    { toFun := fun x ↦ ⟨a • x, ha_mem x⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext (smul_add a x₁ x₂)
      map_smul' := fun r x ↦ Subtype.ext (smul_comm a r x) }
  have hmulA_inj : Function.Injective mulA := by
    intro x₁ x₂ hx
    have hval : a • x₁ = a • x₂ := congrArg Subtype.val hx
    exact smul_right_injective M ha0 hval
  refine ⟨Fintype.card I, bFin.equivFun.toLinearMap.comp mulA, ?_⟩
  exact bFin.equivFun.injective.comp hmulA_inj

/-- **Steinitz–Kaplansky theorem (sufficiency)**: over a Dedekind domain `R`, every finitely
generated torsion-free `R`-module `M` is projective over `R`. -/
theorem projective_of_torsionFree_of_isDedekindDomain {R : Type u} [CommRing R]
    [IsDedekindDomain R] (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.IsTorsionFree R M] :
    Module.Projective R M := by
  obtain ⟨n, f, hf⟩ := exists_injective_fin_of_torsionFree (R := R) M
  have hprojRange : Module.Projective R (LinearMap.range f) :=
    (submodule_fin_projective_of_isDedekindDomain n (LinearMap.range f)).2
  exact Module.Projective.of_equiv (LinearEquiv.ofInjective f hf).symm

/-- **Steinitz–Kaplansky theorem**: over a Dedekind domain `R`, a finitely generated `R`-module
`M` is projective over `R` if and only if it is torsion-free (`Module.IsTorsionFree R M`). -/
theorem projective_iff_isTorsionFree_of_isDedekindDomain {R : Type u} [CommRing R]
    [IsDedekindDomain R] (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.Projective R M ↔ Module.IsTorsionFree R M := by
  refine ⟨fun hproj ↦ ?_, fun htf ↦ projective_of_torsionFree_of_isDedekindDomain (R := R) M⟩
  obtain ⟨s, hs⟩ :=
    Module.projective_lifting_property (Finsupp.linearCombination R (_root_.id : M → M))
      LinearMap.id (Finsupp.linearCombination_id_surjective R M)
  refine Module.IsTorsionFree.of_smul_eq_zero fun r m hrm ↦ ?_
  by_cases hr : r = 0
  · exact Or.inl hr
  · refine Or.inr ?_
    have hsm : s m = 0 := by
      ext y
      have hry : r * (s m y) = 0 := by
        change (r • s m) y = 0
        rw [← map_smul, hrm, map_zero, Finsupp.zero_apply]
      exact (mul_eq_zero.mp hry).resolve_left hr
    have hm : (Finsupp.linearCombination R (_root_.id : M → M)).comp s m = m :=
      congr($hs m)
    rw [LinearMap.comp_apply, hsm, map_zero] at hm
    exact hm.symm

/-- Over a Dedekind domain `R`, the torsion submodule of any finitely generated `R`-module `M`
splits off as a direct summand: `M ≃ₗ[R] Submodule.torsion R M × (M ⧸ Submodule.torsion R M)`. -/
def torsionProdQuotientEquivOfDedekindDomain {R : Type u} [CommRing R] [IsDedekindDomain R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    M ≃ₗ[R] Submodule.torsion R M × (M ⧸ Submodule.torsion R M) := by
  let T : Submodule R M := Submodule.torsion R M
  have hprojQ : Module.Projective R (M ⧸ T) :=
    projective_of_torsionFree_of_isDedekindDomain (R := R) (M ⧸ T)
  have hlift := Module.projective_lifting_property T.mkQ LinearMap.id T.mkQ_surjective
  let s : (M ⧸ T) →ₗ[R] M := hlift.choose
  have hs : T.mkQ.comp s = LinearMap.id := hlift.choose_spec
  let πT : M →ₗ[R] T :=
    { toFun := fun m ↦
        ⟨m - s (T.mkQ m), by
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
          have hsec : T.mkQ (s (T.mkQ m)) = T.mkQ m := congr($hs (T.mkQ m))
          rw [hsec, sub_self]⟩
      map_add' := fun m₁ m₂ ↦ by
        ext
        simp [sub_add_sub_comm]
      map_smul' := fun r m ↦ by
        ext
        simp [smul_sub] }
  refine LinearEquiv.ofLinearMap (πT.prod T.mkQ) (T.subtype.coprod s) ?_ ?_
  · refine LinearMap.ext fun ⟨t, q⟩ ↦ Prod.ext ?_ ?_
    · apply Subtype.ext
      have ht0 : T.mkQ t.1 = 0 := (Submodule.Quotient.mk_eq_zero T).mpr t.2
      have hsq : T.mkQ (s q) = q := congr($hs q)
      change (t.1 + s q) - s (T.mkQ (t.1 + s q)) = t.1
      rw [map_add, ht0, zero_add, hsq, add_sub_cancel_right]
    · have ht0 : T.mkQ t.1 = 0 := (Submodule.Quotient.mk_eq_zero T).mpr t.2
      have hsq : T.mkQ (s q) = q := congr($hs q)
      change T.mkQ (t.1 + s q) = q
      rw [map_add, ht0, zero_add, hsq]
  · refine LinearMap.ext fun m ↦ ?_
    change (m - s (T.mkQ m)) + s (T.mkQ m) = m
    exact sub_add_cancel m (s (T.mkQ m))

end DedekindSubmodules

/-! ### 4. The Cartan–Poincaré Isomorphism `K₀(R) ≃+ G₀(R)` for Arbitrary Dedekind Domains -/

section DedekindCartan

/-- Over any Dedekind domain `R`, every finitely generated `R`-module `M` admits a finite
resolution of length `1` by finitely generated projective `R`-modules. -/
theorem exists_length_one_resolution_of_dedekindDomain {R : Type u} [CommRing R]
    [IsDedekindDomain R] (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ r : (TauCeti.ExactStructure.abelian (ModuleCat.{u} R)).FiniteResolution
      (TauCeti.finiteProjectiveModules R) M, r.length = 1 := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R M
  obtain ⟨hfin, hproj⟩ := submodule_fin_projective_of_isDedekindDomain n (LinearMap.ker π)
  exact ⟨lengthOneProjectiveResolution π hπ hfin hproj,
    lengthOneProjectiveResolution_length π hπ hfin hproj⟩

/-- Over any Dedekind domain `R`, every finitely generated `R`-module `M` has projective dimension
at most `1` (`HasProjectiveDimensionLE M 1`) in `ModuleCat R`. -/
theorem hasProjectiveDimensionLE_one_of_dedekindDomain {R : Type u} [CommRing R]
    [IsDedekindDomain R] (M : ModuleCat.{u} R) [Module.Finite R M] :
    HasProjectiveDimensionLE M 1 := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R M
  let S := π.shortComplexKer
  have hS : S.ShortExact := π.shortExact_shortComplexKer hπ
  have hprojKer : Module.Projective R S.X₁ :=
    (submodule_fin_projective_of_isDedekindDomain n (LinearMap.ker π)).2
  have hcatKer : Projective S.X₁ := ModuleCat.projective_of_categoryTheory_projective S.X₁
  have hcatFree : Projective S.X₂ := ModuleCat.projective_of_categoryTheory_projective S.X₂
  have hle0 : HasProjectiveDimensionLE S.X₁ 0 :=
    (projective_iff_hasProjectiveDimensionLE_zero S.X₁).mp hcatKer
  exact (hS.hasProjectiveDimensionLT_X₃_iff 0 hcatFree).mpr hle0

/-- Over any Dedekind domain `R`, every finitely generated `R`-module admits a finite resolution by
finitely generated projective `R`-modules. -/
theorem finiteModules_le_admitsFiniteResolution_of_dedekind (R : Type u) [CommRing R]
    [IsDedekindDomain R] :
    ModuleCat.isFG R ≤
      (TauCeti.ExactStructure.abelian (ModuleCat.{u} R)).admitsFiniteResolution
        (TauCeti.finiteProjectiveModules R) := by
  intro M hM
  have hfin : Module.Finite R M := (ModuleCat.isFG_iff M).mp hM
  obtain ⟨r, _⟩ := exists_length_one_resolution_of_dedekindDomain M
  exact (TauCeti.ExactStructure.admitsFiniteResolution_iff _ _).mpr ⟨r⟩

/-- **The Cartan–Poincaré isomorphism `K₀(R) ≃+ G₀(R)` for arbitrary Dedekind domains**: over any
Dedekind domain `R`, the Cartan map `TauCeti.cartanMap R` is an isomorphism of abelian groups
whose inverse sends `[M] ∈ G₀(R)` to the alternating projective Euler class of any finite
projective resolution of `M`. -/
def cartanEquivOfDedekindDomain (R : Type u) [CommRing R] [IsDedekindDomain R] :
    TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R) ≃+
      TauCeti.ExactK0.{u} (TauCeti.finiteModulesExactStructure R) :=
  TauCeti.cartanEquiv R (finiteModules_le_admitsFiniteResolution_of_dedekind R)

@[simp]
theorem cartanEquivOfDedekindDomain_apply (R : Type u) [CommRing R] [IsDedekindDomain R]
    (x : TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R)) :
    cartanEquivOfDedekindDomain R x = TauCeti.cartanMap R x :=
  TauCeti.cartanEquiv_apply R (finiteModules_le_admitsFiniteResolution_of_dedekind R) x

@[simp]
theorem cartanEquivOfDedekindDomain_symm_of (R : Type u) [CommRing R] [IsDedekindDomain R]
    (X : FGModuleCat.{u} R) :
    (cartanEquivOfDedekindDomain R).symm (TauCeti.ExactK0.of.{u, u, u + 1} X) =
      TauCeti.moduleEulerClassOf R
        (finiteModules_le_admitsFiniteResolution_of_dedekind R X.obj X.property) := by
  simp [cartanEquivOfDedekindDomain]

/-- Bijectivity of `TauCeti.cartanMap R` over any Dedekind domain `R`. -/
theorem cartanMap_bijective_of_dedekindDomain (R : Type u) [CommRing R] [IsDedekindDomain R] :
    Function.Bijective (TauCeti.cartanMap R) :=
  TauCeti.cartanMap_bijective R (finiteModules_le_admitsFiniteResolution_of_dedekind R)

/-- Given any short exact sequence `0 → K → P → M → 0` over a Dedekind domain `R` with `K` and `P`
finitely generated projective and `M` finitely generated, `(cartanEquivOfDedekindDomain R).symm`
sends `[M] ∈ G₀(R)` to `[P] - [K] ∈ K₀(R)`. -/
theorem cartanEquivOfDedekindDomain_symm_eq_sub {R : Type u} [CommRing R] [IsDedekindDomain R]
    {K P M : Type u} [AddCommGroup K] [Module R K] [Module.Finite R K] [Module.Projective R K]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    {i : K →ₗ[R] P} {p : P →ₗ[R] M}
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : Function.Exact i p) :
    (cartanEquivOfDedekindDomain R).symm (TauCeti.ExactK0.of.{u, u, u + 1} (FGModuleCat.of R M)) =
      TauCeti.ExactK0.of.{u, u, u + 1}
        ⟨ModuleCat.of R P, TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩ -
      TauCeti.ExactK0.of.{u, u, u + 1}
        ⟨ModuleCat.of R K,
          TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩ := by
  have hP : TauCeti.finiteProjectiveModules R (ModuleCat.of R P) :=
    TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩
  have hK : TauCeti.finiteProjectiveModules R (ModuleCat.of R K) :=
    TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩
  have hzero : ModuleCat.ofHom i ≫ ModuleCat.ofHom p = 0 := by
    ext x
    exact hex.apply_apply_eq_zero x
  let S : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (ModuleCat.ofHom i) (ModuleCat.ofHom p) hzero
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hex hi hp
  have hconf : (TauCeti.ExactStructure.abelian (ModuleCat.{u} R)).Conflation S :=
    (TauCeti.ExactStructure.abelian_conflation S).mpr hS
  let res : (TauCeti.ExactStructure.abelian (ModuleCat.{u} R)).FiniteResolution
      (TauCeti.finiteProjectiveModules R) (ModuleCat.of R M) :=
    .step hP (ModuleCat.ofHom i) (ModuleCat.ofHom p) hzero hconf (.base hK)
  rw [cartanEquivOfDedekindDomain_symm_of,
    TauCeti.moduleEulerClassOf_eq R _ res,
    TauCeti.moduleEulerClass_step, TauCeti.moduleEulerClass_base]

/-- Compatibility of `fgModuleRankHom R` with `cartanEquivOfDedekindDomain R`. -/
theorem fgModuleRankHom_cartanEquivOfDedekindDomain (R : Type u) [CommRing R]
    [IsDedekindDomain R]
    (x : TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R)) :
    fgModuleRankHom R (cartanEquivOfDedekindDomain R x) = projectiveGenericRankHom R x := by
  rw [cartanEquivOfDedekindDomain_apply, projectiveGenericRankHom_apply]

/-- `fgModuleRankHom R` splits `TauCeti.cartanMap R ∘ TauCeti.freeClassHom R`, sending `m[R]` in
`G₀(R)` back to `m : ℤ`. -/
theorem fgModuleRankHom_cartanMap_freeClassHom (R : Type u) [CommRing R] [IsDomain R] (m : ℤ) :
    fgModuleRankHom R (TauCeti.cartanMap R (TauCeti.freeClassHom R m)) = m := by
  change projectiveGenericRankHom R (TauCeti.freeClassHom R m) = m
  simp [TauCeti.freeClassHom_apply]

/-- Over a Dedekind domain `R`, for any nonzero scalar `r ≠ 0`, the principal resolution
`0 → R →[×r] R → R ⧸ Ideal.span {r} → 0` evaluates `(cartanEquivOfDedekindDomain R).symm` on
`[R ⧸ Ideal.span {r}]` as `[R] - [R] = 0` in `K₀(R)`. -/
theorem cartanEquivOfDedekindDomain_symm_quotient_span_singleton {R : Type u} [CommRing R]
    [IsDedekindDomain R] {r : R} (hr : r ≠ 0) :
    (cartanEquivOfDedekindDomain R).symm
        (TauCeti.ExactK0.of.{u, u, u + 1} (FGModuleCat.of R (R ⧸ Ideal.span {r}))) = 0 := by
  let f : R →ₗ[R] R := LinearMap.lsmul R R r
  let g : R →ₗ[R] R ⧸ Ideal.span {r} := (Ideal.span {r}).mkQ
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hm : r * a = r * b := hab
    exact mul_left_cancel₀ hr hm
  have hg_surj : Function.Surjective g := Submodule.mkQ_surjective (Ideal.span {r})
  have hex : Function.Exact f g := by
    intro x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton,
      Set.mem_range]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
    · change r * c = x
      exact hc.symm
    · change x = r * c
      exact hc.symm
  rw [cartanEquivOfDedekindDomain_symm_eq_sub (i := f) (p := g) hf_inj hg_surj hex, sub_self]

/-- Over any Dedekind domain `R` and any nonzero `r ≠ 0`, the cyclic torsion quotient
`R ⧸ Ideal.span {r}` has vanishing class `[R ⧸ Ideal.span {r}] = 0` in `G₀(R)`. -/
theorem fgModuleClass_quotient_span_singleton_eq_zero {R : Type u} [CommRing R]
    [IsDedekindDomain R] {r : R} (hr : r ≠ 0) :
    (TauCeti.ExactK0.of.{u, u, u + 1} (FGModuleCat.of R (R ⧸ Ideal.span {r})) :
        TauCeti.ExactK0.{u} (TauCeti.finiteModulesExactStructure R)) = 0 := by
  refine (cartanEquivOfDedekindDomain R).symm.injective ?_
  rw [map_zero]
  exact cartanEquivOfDedekindDomain_symm_quotient_span_singleton hr

end DedekindCartan

/-! ### 5. Concrete Euler Characteristic on `ℤ` and `ℤ/6ℤ` (`[Nontrivial]`) -/

section ConcreteIntZModSix

/-- Canonical `ℤ`-linear equivalence `(ℤ ⧸ Ideal.span {(6 : ℤ)}) ≃ₗ[ℤ] ZMod 6`. -/
private def intQuotSixLinearEquivZModSix :
    (ℤ ⧸ Ideal.span {(6 : ℤ)}) ≃ₗ[ℤ] ZMod 6 :=
  (Int.quotientSpanNatEquivZMod 6).toAddEquiv.toIntLinearEquiv

/-- Evaluating `(cartanEquivOfDedekindDomain ℤ).symm` on `[ZMod 6] ∈ G₀(ℤ)` along the length-`1`
free resolution `0 → ℤ →[×6] ℤ → ZMod 6 → 0` yields the explicit difference `[ℤ] - [ℤ]` in
`K₀(ℤ)`. -/
theorem cartanEquivInt_symm_zmod_six_eq_sub :
    (cartanEquivOfDedekindDomain ℤ).symm
        (TauCeti.ExactK0.of.{0, 0, 1} (FGModuleCat.of ℤ (ZMod 6))) =
      TauCeti.ExactK0.of.{0, 0, 1} (TauCeti.freeUnitObj ℤ) -
        TauCeti.ExactK0.of.{0, 0, 1} (TauCeti.freeUnitObj ℤ) := by
  let f : ℤ →ₗ[ℤ] ℤ := LinearMap.lsmul ℤ ℤ (6 : ℤ)
  let g : ℤ →ₗ[ℤ] ZMod 6 :=
    intQuotSixLinearEquivZModSix.toLinearMap.comp (Ideal.span {(6 : ℤ)}).mkQ
  have h6 : (6 : ℤ) ≠ 0 := by decide
  have hf_inj : Function.Injective f := fun a b hab ↦ mul_left_cancel₀ h6 hab
  have hg_surj : Function.Surjective g :=
    intQuotSixLinearEquivZModSix.surjective.comp (Submodule.mkQ_surjective _)
  have hex : Function.Exact f g := by
    intro x
    change intQuotSixLinearEquivZModSix ((Ideal.span {(6 : ℤ)}).mkQ x) = 0 ↔
      ∃ y : ℤ, (6 : ℤ) * y = x
    rw [map_eq_zero_iff intQuotSixLinearEquivZModSix intQuotSixLinearEquivZModSix.injective,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
  have hsub :=
    cartanEquivOfDedekindDomain_symm_eq_sub (R := ℤ) (K := ℤ) (P := ℤ) (M := ZMod 6)
      (i := f) (p := g) hf_inj hg_surj hex
  have hunit :
      (TauCeti.ExactK0.of.{0, 0, 1}
        ⟨ModuleCat.of ℤ ℤ,
          TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩ :
        TauCeti.ExactK0.{0} (TauCeti.finiteProjectiveModulesExactStructure ℤ)) =
        TauCeti.ExactK0.of.{0, 0, 1} (TauCeti.freeUnitObj ℤ) :=
    TauCeti.ExactK0.of_congr
      (ObjectProperty.isoMk _ (eqToIso (TauCeti.freeUnitObj_obj ℤ).symm))
  rw [hsub, hunit]

/-- Evaluating `(cartanEquivOfDedekindDomain ℤ).symm` on `[ZMod 6] ∈ G₀(ℤ)` gives `0` in `K₀(ℤ)`. -/
theorem cartanEquivInt_symm_zmod_six :
    (cartanEquivOfDedekindDomain ℤ).symm
        (TauCeti.ExactK0.of.{0, 0, 1} (FGModuleCat.of ℤ (ZMod 6))) = 0 := by
  rw [cartanEquivInt_symm_zmod_six_eq_sub, sub_self]

/-- In `G₀(ℤ)`, the torsion module `ℤ/6ℤ` (`ZMod 6`) has vanishing Grothendieck class
`[ZMod 6] = 0`. -/
theorem fgModuleClass_zmod_six_eq_zero :
    (TauCeti.ExactK0.of.{0, 0, 1} (FGModuleCat.of ℤ (ZMod 6)) :
        TauCeti.ExactK0.{0} (TauCeti.finiteModulesExactStructure ℤ)) = 0 := by
  refine (cartanEquivOfDedekindDomain ℤ).symm.injective ?_
  rw [map_zero, cartanEquivInt_symm_zmod_six]

/-- Under `fgModuleG0EquivIntOfPID ℤ : G₀(ℤ) ≃+ ℤ`, the regular module `[ℤ]` maps to `1`. -/
theorem fgModuleG0EquivIntOfPID_int_self :
    fgModuleG0EquivIntOfPID ℤ (TauCeti.ExactK0.of.{0, 0, 1} (FGModuleCat.of ℤ ℤ)) = 1 := by
  rw [fgModuleG0EquivIntOfPID_of]
  change (Module.finrank ℤ (ModuleCat.of ℤ ℤ) : ℤ) = 1
  rw [ModuleCat.finrank_of_self ℤ, Nat.cast_one]

/-- In `G₀(ℤ)`, the class `[ℤ]` of the regular module is nonzero (`[ℤ] ≠ 0`) and in particular
distinct from `[ZMod 6]`. -/
theorem fgModuleClass_int_ne_zero :
    (TauCeti.ExactK0.of.{0, 0, 1} (FGModuleCat.of ℤ ℤ) :
        TauCeti.ExactK0.{0} (TauCeti.finiteModulesExactStructure ℤ)) ≠ 0 ∧
      (TauCeti.ExactK0.of.{0, 0, 1} (FGModuleCat.of ℤ ℤ) :
          TauCeti.ExactK0.{0} (TauCeti.finiteModulesExactStructure ℤ)) ≠
        TauCeti.ExactK0.of.{0, 0, 1} (FGModuleCat.of ℤ (ZMod 6)) := by
  have hne :
      (TauCeti.ExactK0.of.{0, 0, 1} (FGModuleCat.of ℤ ℤ) :
          TauCeti.ExactK0.{0} (TauCeti.finiteModulesExactStructure ℤ)) ≠ 0 := by
    intro h0
    have h10 : (1 : ℤ) = 0 := by
      rw [← fgModuleG0EquivIntOfPID_int_self, h0, map_zero]
    exact one_ne_zero h10
  refine ⟨hne, ?_⟩
  rw [fgModuleClass_zmod_six_eq_zero]
  exact hne

/-- Concrete `[Nontrivial]` witness for both `G₀(ℤ)` and `K₀(ℤ)` alongside the Cartan–Poincaré
evaluation on `ℤ` and `ZMod 6`. -/
theorem nontrivial_fgModuleG0_int :
    Nontrivial (TauCeti.ExactK0.{0} (TauCeti.finiteModulesExactStructure ℤ)) ∧
      Nontrivial (TauCeti.ExactK0.{0} (TauCeti.finiteProjectiveModulesExactStructure ℤ)) ∧
      fgModuleG0EquivIntOfPID ℤ (TauCeti.ExactK0.of.{0, 0, 1} (FGModuleCat.of ℤ (ZMod 6))) = 0 := by
  refine ⟨⟨_, 0, fgModuleClass_int_ne_zero.1⟩, ?_, ?_⟩
  · refine ⟨TauCeti.ExactK0.of.{0, 0, 1} (TauCeti.freeUnitObj ℤ), 0, fun h0 ↦ ?_⟩
    have h10 : (1 : ℤ) = 0 := by
      rw [← projectiveGenericRankHom_freeUnitObj ℤ, h0, map_zero]
    exact one_ne_zero h10
  · rw [fgModuleClass_zmod_six_eq_zero, map_zero]

end ConcreteIntZModSix

end PaperLib.Algebra.KTheory.ProjectiveResolution
